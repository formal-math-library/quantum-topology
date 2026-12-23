import Canon.CategoryTheory.Bicategory.GradedBim
import Canon.Models.GradedMonoidRing
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Tests for the bicategory `Bim`

* Objects: the Laurent polynomials `ℤ[t, t⁻¹]` with `t` in degree `1` and the ring `ℤ` in
  degree `0` are graded rings; a graded ring may be non-zero in negative degrees, and its unit
  lies in degree `0`.
* 1-morphisms and 2-morphisms: bimodule objects and their homomorphisms, which are families of
  maps of abelian groups, one for each degree.
* Composition: `N ≫ M` is the coequalizer `N ⊗_S M` of the two actions of `S` on `N ⊗ M`; the
  unitors are induced by the actions, and the associator by that of graded abelian groups.
* Additivity: 2-morphisms are added degree by degree, direct sums are taken degree by degree,
  and composition with a fixed 1-morphism is an additive functor.
* A value: the endomorphisms of the identity 1-morphism of `ℤ[t, t⁻¹]` are the integer
  multiples of the identity, so multiplication by `t` is no 2-morphism.
* The actions matter: over the zero ring every bimodule is zero, so all 1-morphisms out of the
  zero ring are zero objects.
-/

namespace CategoryTheory.GradedBim.Sanity

open CategoryTheory Limits MonoidalCategory

variable {R S T U : GradedBim}

section Objects

/-- The ring `ℤ[t, t⁻¹]` of Laurent polynomials, graded with `t` in degree `1`. -/
noncomputable def laurent : GradedBim :=
  GradedModuleObject.monoidRing ℤ

/-- The Laurent polynomials have the group `ℤ` in every degree. -/
theorem laurent_X (n : ℤ) : laurent.X n = ModuleCat.of ℤ ℤ :=
  rfl

/-- In the Laurent polynomials `(a t^i) (b t^j) = a b t^(i + j)`. -/
theorem laurent_mul (i j : ℤ) (a b : ℤ) :
    (GradedObject.Monoidal.ιTensorObj laurent.X laurent.X i j (i + j) rfl ≫
      laurent.mon.mul (i + j)).hom (a ⊗ₜ[ℤ] b) = a * b := by
  have h := GradedModuleObject.ι_monoidRingMul ℤ i j (i + j) rfl
  erw [h]
  rfl

/-- The unit of the Laurent polynomials is `1` in degree `0`. -/
theorem laurent_one :
    GradedObject.Monoidal.tensorUnit₀.inv ≫ laurent.mon.one 0 = 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) := by
  change GradedObject.Monoidal.tensorUnit₀.inv ≫ GradedModuleObject.monoidRingOne ℤ 0 = _
  rw [GradedModuleObject.monoidRingOne_zero]
  exact Iso.inv_hom_id _

/-- A graded ring may be non-zero in a negative degree: the grading is by `ℤ`, and the Laurent
polynomials are not zero in degree `-1`. -/
theorem exists_not_isZero_of_neg : ∃ (R : GradedBim) (n : _), ¬ IsZero (R.X n) ∧ n < 0 := by
  refine ⟨laurent, -1, fun h => ?_, by norm_num⟩
  have h2 := congrArg (fun f => f.hom (1 : ℤ)) (h.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0)
  exact one_ne_zero h2

/-- The ring `ℤ`, in degree `0`: the unit object of graded abelian groups. -/
noncomputable def integers : GradedBim :=
  Mon.trivial (GradedModuleCat.{0, 0} ℤ)

/-- The graded ring `ℤ` is `ℤ` in degree `0`. -/
theorem integers_X_zero : Nonempty (integers.X 0 ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(GradedObject.Monoidal.tensorUnit₀ :
    (GradedObject.Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{0} ℤ)) 0 ≅ 𝟙_ _)⟩

/-- The graded ring `ℤ` is zero in the other degrees. -/
theorem integers_X_of_ne {n : ℤ} (h : n ≠ 0) : IsZero (integers.X n) :=
  IsZero.of_iso (isZero_zero _)
    ((GradedObject.Monoidal.isInitialTensorUnitApply n h).uniqueUpToIso
      HasZeroObject.zeroIsInitial)

/-- The unit of a graded ring lies in degree `0`. -/
theorem one_of_ne (R : GradedBim) {n : ℤ} (h : n ≠ 0) : R.mon.one n = 0 :=
  (IsZero.of_iso (isZero_zero _)
    ((GradedObject.Monoidal.isInitialTensorUnitApply n h).uniqueUpToIso
      HasZeroObject.zeroIsInitial)).eq_of_src _ _

end Objects

section Morphisms

/-- A 1-morphism `R ⟶ S` of `Bim` is a bimodule object over `R` and `S` in graded abelian
groups. -/
theorem hom_eq (R S : GradedBim) : (R ⟶ S) = Bimod (C := GradedModuleCat.{0, 0} ℤ) R S :=
  rfl

/-- A 2-morphism is a homomorphism of bimodule objects. -/
theorem twoHom_eq (N N' : R ⟶ S) :
    (N ⟶ N') = Bimod.Hom (C := GradedModuleCat.{0, 0} ℤ) N N' :=
  rfl

/-- A 2-morphism commutes with the left actions. -/
theorem twoHom_actLeft {N N' : R ⟶ S} (f : N ⟶ N') :
    N.actLeft ≫ f.hom = R.X ◁ f.hom ≫ N'.actLeft :=
  f.left_act_hom

/-- A 2-morphism commutes with the right actions. -/
theorem twoHom_actRight {N N' : R ⟶ S} (f : N ⟶ N') :
    N.actRight ≫ f.hom = f.hom ▷ S.X ≫ N'.actRight :=
  f.right_act_hom

/-- 2-morphisms are composed degree by degree. -/
theorem twoHom_comp {N N' N'' : R ⟶ S} (f : N ⟶ N') (g : N' ⟶ N'') (n : ℤ) :
    (f ≫ g).hom n = f.hom n ≫ g.hom n :=
  rfl

/-- Two 2-morphisms that agree in every degree are equal. -/
theorem twoHom_ext {N N' : R ⟶ S} (f g : N ⟶ N') (h : ∀ n : ℤ, f.hom n = g.hom n) : f = g :=
  Bimod.hom_ext _ _ (funext h)

/-- The identity 1-morphism of `R` has the graded abelian group of `R`. -/
theorem id_X (R : GradedBim) : (𝟙 R : R ⟶ R).X = R.X :=
  rfl

/-- The left action of `R` on its identity 1-morphism is the product of `R`. -/
theorem id_actLeft (R : GradedBim) : (𝟙 R : R ⟶ R).actLeft = R.mon.mul :=
  rfl

/-- The right action of `R` on its identity 1-morphism is the product of `R`. -/
theorem id_actRight (R : GradedBim) : (𝟙 R : R ⟶ R).actRight = R.mon.mul :=
  rfl

/-- The group of degree `n` of a graded bimodule, as a functor. -/
def component (R S : GradedBim) (n : ℤ) : (R ⟶ S) ⥤ ModuleCat.{0} ℤ where
  obj N := N.X n
  map f := f.hom n
  map_id _ := rfl
  map_comp _ _ := rfl

end Morphisms

section Composition

/-- The canonical projection `N ⊗ M ⟶ N ⊗_S M` onto the composite of two 1-morphisms. -/
noncomputable def proj (N : R ⟶ S) (M : S ⟶ T) : N.X ⊗ M.X ⟶ (N ≫ M).X :=
  coequalizer.π (N.actRight ▷ M.X) ((α_ N.X S.X M.X).hom ≫ N.X ◁ M.actLeft)

/-- The projection is balanced: `(n s) ⊗ m` and `n ⊗ (s m)` have the same image. -/
theorem proj_balanced (N : R ⟶ S) (M : S ⟶ T) :
    N.actRight ▷ M.X ≫ proj N M = ((α_ N.X S.X M.X).hom ≫ N.X ◁ M.actLeft) ≫ proj N M :=
  coequalizer.condition _ _

/-- The composite `N ≫ M` is the tensor product `N ⊗_S M`: the coequalizer of the two maps
`N ⊗ S ⊗ M ⟶ N ⊗ M` given by the actions of `S`. -/
theorem comp_isCoequalizer (N : R ⟶ S) (M : S ⟶ T) :
    Nonempty (IsColimit (Cofork.ofπ (proj N M) (proj_balanced N M))) :=
  ⟨coequalizerIsCoequalizer _ _⟩

/-- The left unitor `R ⊗_R N ≅ N` is induced by the left action of `R`. -/
theorem proj_leftUnitor (N : R ⟶ S) :
    proj (𝟙 R) N ≫ (Bicategory.leftUnitor N).hom.hom = N.actLeft :=
  coequalizer.π_desc _ _

/-- The right unitor `N ⊗_S S ≅ N` is induced by the right action of `S`. -/
theorem proj_rightUnitor (N : R ⟶ S) :
    proj N (𝟙 S) ≫ (Bicategory.rightUnitor N).hom.hom = N.actRight :=
  coequalizer.π_desc _ _

/-- The associator sends `(n ⊗ m) ⊗ p` to `n ⊗ (m ⊗ p)`. -/
theorem proj_associator (N : R ⟶ S) (M : S ⟶ T) (P : T ⟶ U) :
    proj N M ▷ P.X ≫ proj (N ≫ M) P ≫ (Bicategory.associator N M P).hom.hom =
      (α_ N.X M.X P.X).hom ≫ N.X ◁ proj M P ≫ proj N (M ≫ P) := by
  have h : proj (N ≫ M) P ≫ (Bicategory.associator N M P).hom.hom =
      Bimod.AssociatorBimod.homAux N M P := coequalizer.π_desc _ _
  rw [h]
  exact π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _

/-- Composition sends a 2-morphism `f` of the second factor to `N ⊗_S f`. -/
theorem proj_whiskerLeft (N : R ⟶ S) {M M' : S ⟶ T} (f : M ⟶ M') :
    proj N M ≫ (Bicategory.whiskerLeft N f).hom = N.X ◁ f.hom ≫ proj N M' :=
  Bimod.π_whiskerLeft_hom N f

/-- Composition sends a 2-morphism `f` of the first factor to `f ⊗_S M`. -/
theorem proj_whiskerRight {N N' : R ⟶ S} (f : N ⟶ N') (M : S ⟶ T) :
    proj N M ≫ (Bicategory.whiskerRight f M).hom = f.hom ▷ M.X ≫ proj N' M :=
  Bimod.π_whiskerRight_hom f M

/-- `ℤ[t, t⁻¹] ⊗_{ℤ[t, t⁻¹]} ℤ[t, t⁻¹]` is `ℤ` in every degree. -/
theorem laurent_comp_id (n : ℤ) :
    Nonempty ((𝟙 laurent ≫ 𝟙 laurent : laurent ⟶ laurent).X n ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(component laurent laurent n).mapIso (Bicategory.leftUnitor (𝟙 laurent))⟩

end Composition

section Additivity

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- 2-morphisms are added degree by degree. -/
theorem add_hom {N N' : R ⟶ S} (f g : N ⟶ N') (n : ℤ) : (f + g).hom n = f.hom n + g.hom n :=
  rfl

/-- The zero 2-morphism is zero in every degree. -/
theorem zero_hom {N N' : R ⟶ S} (n : ℤ) : (0 : N ⟶ N').hom n = 0 :=
  rfl

/-- Composing with a fixed 1-morphism on the left is an additive functor. -/
theorem precomp_additive (N : R ⟶ S) (T : GradedBim) : (Bicategory.precomp T N).Additive :=
  ⟨whiskerLeft_add N _ _⟩

/-- Composing with a fixed 1-morphism on the right is an additive functor. -/
theorem postcomp_additive (R : GradedBim) (M : S ⟶ T) : (Bicategory.postcomp R M).Additive :=
  ⟨add_whiskerRight _ _ M⟩

/-- The graded `(R, S)`-bimodules have a zero object. -/
theorem hom_hasZeroObject (R S : GradedBim) : HasZeroObject (R ⟶ S) :=
  hasZeroObject_of_hasFiniteBiproducts _

/-- Taking the group of degree `n` is an additive functor. -/
theorem component_additive (R S : GradedBim) (n : ℤ) : (component R S n).Additive :=
  ⟨rfl⟩

/-- The direct sum of two graded bimodules is the direct sum of the groups in each degree. -/
theorem biprod_X (N N' : R ⟶ S) (n : ℤ) : Nonempty ((N ⊞ N').X n ≅ N.X n ⊞ N'.X n) := by
  have := component_additive R S n
  have := preservesBinaryBiproducts_of_preservesBiproducts (component R S n)
  exact ⟨(component R S n).mapBiprod N N'⟩

end Additivity

section Endomorphisms

/-- A 2-morphism of the bimodule `ℤ[t, t⁻¹]` to itself is the same map `ℤ ⟶ ℤ` in all
degrees. -/
theorem laurent_end_hom (f : (𝟙 laurent : laurent ⟶ laurent) ⟶ 𝟙 laurent) (n : ℤ) :
    f.hom n = f.hom 0 :=
  GradedModuleObject.monoidRing_hom_eq ℤ f.hom f.left_act_hom n 0 n (add_zero n)

/-- The endomorphisms of the identity 1-morphism of `ℤ[t, t⁻¹]` are the integer multiples of
the identity. Multiplication by `t` commutes with both actions and raises the degree by `1`: it
is not among them. -/
theorem laurent_end (f : (𝟙 laurent : laurent ⟶ laurent) ⟶ 𝟙 laurent) :
    ∃! k : ℤ, f = k • 𝟙 (𝟙 laurent : laurent ⟶ laurent) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (f.hom 0).hom (1 : ℤ) := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · apply Bimod.hom_ext
    funext n
    rw [laurent_end_hom f n]
    change f.hom 0 = k • 𝟙 (ModuleCat.of ℤ ℤ)
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (f.hom 0).hom (1 : ℤ) = k • (1 : ℤ)
    rw [← hk]
    exact (mul_one k).symm
  · intro k' hk'
    rw [hk, hk']
    exact (mul_one k').symm

/-- The identity 2-morphism of the identity of `ℤ[t, t⁻¹]` is not zero, and its multiples by
different integers are different. -/
theorem laurent_zsmul_id_injective :
    Function.Injective fun k : ℤ => k • 𝟙 (𝟙 laurent : laurent ⟶ laurent) := by
  intro k k' h
  have h2 := congrArg (fun f : (𝟙 laurent : laurent ⟶ laurent) ⟶ 𝟙 laurent =>
    ((f.hom 0).hom (1 : ℤ) : ℤ)) h
  exact (mul_one k).symm.trans (h2.trans (mul_one k'))

/-- Some identity 2-morphism is not killed by `2`: the graded rings are not algebras over a
field of characteristic `2`, and the integers are among the ground rings. -/
theorem exists_two_zsmul_id_ne_zero :
    ∃ (R S : GradedBim) (N : R ⟶ S), (2 : ℤ) • 𝟙 N ≠ 0 := by
  refine ⟨laurent, laurent, 𝟙 laurent, fun h => ?_⟩
  have h2 : (2 : ℤ) • 𝟙 (𝟙 laurent : laurent ⟶ laurent) = (0 : ℤ) • 𝟙 (𝟙 laurent) := by
    rw [h, zero_smul]
  exact two_ne_zero (laurent_zsmul_id_injective h2)

end Endomorphisms

section ZeroRing

open ZeroObject

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

/-- The zero ring: the graded ring with the zero group in every degree. -/
noncomputable def zeroRing : GradedBim :=
  { X := 0
    mon :=
      { one := 0
        mul := 0
        one_mul := (isZero_zero _).eq_of_tgt _ _
        mul_one := (isZero_zero _).eq_of_tgt _ _
        mul_assoc := (isZero_zero _).eq_of_tgt _ _ } }

/-- Some graded ring has only zero 1-morphisms out of it: over the zero ring `1 = 0` acts as
the identity, so every bimodule is zero. A 1-morphism of `Bim` is thus more than a graded
abelian group, which may be non-zero whatever the rings are. -/
theorem exists_forall_isZero_hom : ∃ R : GradedBim, ∀ (S : GradedBim) (N : R ⟶ S), IsZero N := by
  refine ⟨zeroRing, fun S N => ?_⟩
  have := GradedModuleObject.monoidalPreadditive (k := ℤ) (I := ℤ)
  have h1 : (λ_ N.X).hom = 0 := by
    rw [← N.one_actLeft]
    have : (zeroRing.mon.one : _ ⟶ zeroRing.X) = 0 := (isZero_zero _).eq_of_tgt _ _
    rw [this, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have h2 : 𝟙 N.X = 0 := by
    rw [← (λ_ N.X).inv_hom_id, h1, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  apply Bimod.hom_ext
  exact h2

end ZeroRing

end CategoryTheory.GradedBim.Sanity
