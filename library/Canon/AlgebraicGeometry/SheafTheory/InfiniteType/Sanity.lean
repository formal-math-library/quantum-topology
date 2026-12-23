import Canon.AlgebraicGeometry.SheafTheory.InfiniteType
import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.OpenSubset
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

universe w v u

open CategoryTheory Limits Opposite TensorProduct

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {C : Type u} [SmallCategory C]
  (ι : C ⥤ Over (Spec (CommRingCat.of k)))

/-- Degenerate case: if the `k`-scheme `X` has no `k`-morphism to a finite type test scheme, the
left Kan extension at `X` is the
colimit of the empty diagram, an initial object (a right Kan extension would give a terminal one).
Catalogue: rt-con-sheaf-theory-infinite-type-objects-via-left-kan-extension. -/
theorem leftKanSheafTheory_isInitial {𝒞 : Type w} [Category.{v} 𝒞] [HasColimitsOfSize.{u, u} 𝒞]
    (SHV : Cᵒᵖ ⥤ 𝒞) (X : Over (Spec (CommRingCat.of k))) (h : ∀ c : C, IsEmpty (X ⟶ ι.obj c)) :
    Nonempty (IsInitial ((leftKanSheafTheory ι SHV).obj (op X))) := by
  have : IsEmpty (CostructuredArrow ι.op (op X)) := ⟨fun j => (h (unop j.left)).false j.hom.unop⟩
  exact ⟨(isColimitEquivIsInitialOfIsEmpty ..)
    (colimit.isColimit (CostructuredArrow.proj ι.op (op X) ⋙ SHV))⟩

/-- On a finite type test scheme `ι c` (`ι` fully faithful) the extension returns `SHV(c)`.
Catalogue: rt-con-sheaf-theory-infinite-type-objects-via-left-kan-extension. -/
theorem leftKanSheafTheory_obj_finiteType {𝒞 : Type w} [Category.{v} 𝒞]
    [HasColimitsOfSize.{u, u} 𝒞] [ι.Full] [ι.Faithful] (SHV : Cᵒᵖ ⥤ 𝒞) (c : C) :
    Nonempty (SHV.obj (op c) ≅ (leftKanSheafTheory ι SHV).obj (op (ι.obj c))) := by
  have := (ι.op.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension SHV
    (ι.op.obj (op c))).isIso_hom_app (X := op c)
  exact ⟨@asIso _ _ _ _ ((ι.op.pointwiseLeftKanExtensionUnit SHV).app (op c)) this⟩

/-- Degenerate case: with no map from `X` to a finite type scheme, `SHV^!(X)` is initial.
Catalogue: rt-def-sheaves-scheme-infinite-type. -/
theorem shriekSheaves_isInitial {𝒞 : Type w} [Category.{v} 𝒞] [HasColimitsOfSize.{u, u} 𝒞]
    (SHV : Cᵒᵖ ⥤ 𝒞) (X : Over (Spec (CommRingCat.of k))) (h : ∀ c : C, IsEmpty (X ⟶ ι.obj c)) :
    Nonempty (IsInitial (shriekSheaves ι SHV X)) := by
  have : IsEmpty (CostructuredArrow ι.op (op X)) := ⟨fun j => (h (unop j.left)).false j.hom.unop⟩
  exact ⟨(isColimitEquivIsInitialOfIsEmpty ..)
    (colimit.isColimit (CostructuredArrow.proj ι.op (op X) ⋙ SHV))⟩

/-- The insertions `SHV(U) → SHV^!(X)` are `!`-pullbacks: pulling back along `g : U → U'` and then
along `f : X → U` is pulling back along `g ∘ f`.
Catalogue: rt-def-sheaves-scheme-infinite-type. -/
theorem shriekSheaves_pullback_comp {𝒞 : Type w} [Category.{v} 𝒞] [HasColimitsOfSize.{u, u} 𝒞]
    (SHV : Cᵒᵖ ⥤ 𝒞) {X : Over (Spec (CommRingCat.of k))} {c c' : C} (f : X ⟶ ι.obj c) (g : c ⟶ c') :
    (SHV.map g.op ≫ colimit.ι (CostructuredArrow.proj ι.op (op X) ⋙ SHV)
      (CostructuredArrow.mk (S := ι.op) (Y := op c) f.op) :
        SHV.obj (op c') ⟶ shriekSheaves ι SHV X) =
      colimit.ι (CostructuredArrow.proj ι.op (op X) ⋙ SHV)
        (CostructuredArrow.mk (S := ι.op) (Y := op c') (f ≫ ι.map g).op) :=
  colimit.w (CostructuredArrow.proj ι.op (op X) ⋙ SHV)
    (CostructuredArrow.homMk (S := ι.op) (f := CostructuredArrow.mk (S := ι.op) (Y := op c')
      (f ≫ ι.map g).op) (f' := CostructuredArrow.mk (S := ι.op) (Y := op c) f.op) g.op rfl)

/-- The `!`-pullback of a finite object is a finite `!`-sheaf.
Catalogue: rt-def-finite-sheaves-shv. -/
theorem finiteShriekSheaves_pullback (SHV : Cᵒᵖ ⥤ Cat.{u, u})
    (fin : ∀ c : C, ObjectProperty (SHV.obj (op c))) {X : Over (Spec (CommRingCat.of k))} {c : C}
    (f : X ⟶ ι.obj c)
    (M : SHV.obj (op c)) (hM : fin c M) :
    finiteShriekSheaves ι SHV fin X ((colimit.ι (CostructuredArrow.proj ι.op (op X) ⋙ SHV)
      (CostructuredArrow.mk (S := ι.op) (Y := op c) f.op)).toFunctor.obj M) :=
  ⟨c, f, M, hM, ⟨Iso.refl _⟩⟩

/-- Non-instance: when no object of any `SHV(U)` is finite, `Shv^!(X)` is empty.
Catalogue: rt-def-finite-sheaves-shv. -/
theorem finiteShriekSheaves_bot (SHV : Cᵒᵖ ⥤ Cat.{u, u}) (X : Over (Spec (CommRingCat.of k)))
    (N : (colimit (CostructuredArrow.proj ι.op (op X) ⋙ SHV) : Cat.{u, u})) :
    ¬ finiteShriekSheaves ι SHV (fun _ _ => False) X N :=
  fun ⟨_, _, _, h, _⟩ => h

end AlgebraicGeometry.Scheme

namespace LieAlgebra

variable {k : Type u} [CommRing k] {𝔤 𝔤' : Type u} [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔤']
  [LieAlgebra k 𝔤']

attribute [local instance] LieRing.ofAssociativeRing

/-- `U(α)` extends `α`: `U(α)(x) = α(x)` on `𝔤' ⊆ U(𝔤')` (so `𝔤'` acts on `f_α^! M` through `α`).
Catalogue: rt-def-pullback-functor. -/
theorem envelopingMap_ι (α : 𝔤' →ₗ⁅k⁆ 𝔤) (x : 𝔤') :
    envelopingMap α (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k (α x) := by
  simp [envelopingMap]

/-- On a module placed in degree `0`, `f_α^!` is the restriction of `M` to `𝔤'`, in degree `0`
(no shift).
Catalogue: rt-def-pullback-functor. -/
theorem shriekPullback_single (α : 𝔤' →ₗ⁅k⁆ 𝔤)
    [HasDerivedCategory.{w} (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤))]
    [HasDerivedCategory.{v} (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤'))]
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) :
    Nonempty ((shriekPullback α).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤')) 0).obj
        ((ModuleCat.restrictScalars (envelopingMap α).toRingHom).obj M)) := by
  let F := ModuleCat.restrictScalars.{u} (envelopingMap α).toRingHom
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (F.exact_tfae.out 1 3).mp
    fun S hS => by rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢; exact hS
  have := h.1
  have := h.2
  exact ⟨(F.mapDerivedCategorySingleFunctor 0).app M⟩

/-- Degenerate case `α = id`: `U(id) = id`.
Catalogue: rt-def-pullback-functor. -/
theorem envelopingMap_id : envelopingMap (LieHom.id : 𝔤 →ₗ⁅k⁆ 𝔤) = AlgHom.id k _ := by
  ext x; simp [envelopingMap]

/-- Degenerate case `α = id`: `f_id^!` is the identity on a module placed in degree `0`.
Catalogue: rt-def-pullback-functor. -/
theorem shriekPullback_id_single
    [HasDerivedCategory.{w} (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤))]
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) :
    Nonempty ((shriekPullback (LieHom.id : 𝔤 →ₗ⁅k⁆ 𝔤)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) 0).obj
        M) := by
  obtain ⟨e⟩ := shriekPullback_single (LieHom.id : 𝔤 →ₗ⁅k⁆ 𝔤) M
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    ((ModuleCat.restrictScalarsId' _ (congrArg AlgHom.toRingHom envelopingMap_id)).app M)⟩

end LieAlgebra

namespace Algebra

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The `*`-forgetful functor sends `O_X` (with `D_X` acting by operators) to `O_X`: functions act
by multiplication.
Catalogue: rt-def-d-modules-2. -/
theorem oblvLeft_structureSheaf (a x : A) :
    (a • (show (DModule.oblvLeft k A).obj (ModuleCat.of (diffOp k A) A) from x) : A) = a * x :=
  rfl

/-- The `!`-forgetful functor on the right `D_X`-module `D_X`: a function `a` acts by right
multiplication `P ↦ P · a`.
Catalogue: rt-def-d-modules-2. -/
theorem oblvRight_diffOp (a : A) (P : diffOp k A) :
    (a • (show (DModule.oblvRight k A).obj
      (ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ) from MulOpposite.op P) : (diffOp k A)ᵐᵒᵖ) =
      MulOpposite.op (P * mulDiffOp k A a) :=
  rfl

/-- Over a point (`A = k`) every differential operator is multiplication by a scalar.
Catalogue: rt-def-d-modules-2. -/
theorem mulDiffOp_self_bijective : Function.Bijective (mulDiffOp k k) := by
  refine ⟨fun a b h => ?_, fun P => ⟨(P : Module.End k k) 1, ?_⟩⟩
  · simpa using congrArg (fun P : diffOp k k => (P : Module.End k k) 1) h
  · refine Subtype.ext <| LinearMap.ext fun x => ?_
    rw [mulDiffOp_apply, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- Degenerate case `X = pt` (`A = k`): `D_{pt} = k`, and `oblvLeft` is an equivalence
`D-mod(pt) ≃ Vect`.
Catalogue: rt-def-d-modules-2. -/
theorem oblvLeft_point_isEquivalence : (DModule.oblvLeft k k).IsEquivalence := by
  unfold DModule.oblvLeft
  exact (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (R := k) (S := diffOp k k)
    (AlgEquiv.ofBijective (mulDiffOp k k) (mulDiffOp_self_bijective k)).toRingEquiv
    ).isEquivalence_functor

/-- Degenerate case `X = pt` (`A = k`): `oblvRight` is an equivalence `D-mod(pt) ≃ Vect`.
Catalogue: rt-def-d-modules-2. -/
theorem oblvRight_point_isEquivalence : (DModule.oblvRight k k).IsEquivalence := by
  unfold DModule.oblvRight
  let e : k ≃+* diffOp k k :=
    (AlgEquiv.ofBijective (mulDiffOp k k) (mulDiffOp_self_bijective k)).toRingEquiv
  exact (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (R := k) (S := (diffOp k k)ᵐᵒᵖ)
    ((RingEquiv.toOpposite k).trans (RingEquiv.op e))).isEquivalence_functor

/-- `oblvLeft` is conservative.
Catalogue: rt-def-d-modules-2. -/
theorem oblvLeft_reflectsIsomorphisms : (DModule.oblvLeft k A).ReflectsIsomorphisms := by
  unfold DModule.oblvLeft; infer_instance

/-- `oblvRight` is conservative.
Catalogue: rt-def-d-modules-2. -/
theorem oblvRight_reflectsIsomorphisms : (DModule.oblvRight k A).ReflectsIsomorphisms := by
  unfold DModule.oblvRight; infer_instance

/-- A subsingleton `T ⊗_D M`.
Catalogue: rt-def-holonomic-d-modules-regular-singularities. -/
theorem balancedTensor_subsingleton {D E : Type u} [Ring D] [Ring E] (T : Type u)
    [AddCommGroup T] [Module E T] [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T] (M : ModuleCat.{u} D)
    [hM : Subsingleton M] :
    Subsingleton ((ModuleCat.balancedTensor (D := D) (E := E) T).obj M) := by
  have h : ∀ z : T ⊗[ℤ] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul t m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [h x, h y]

/-- Every element of a subsingleton module lies in every submodule.
Catalogue: rt-def-holonomic-d-modules-regular-singularities. -/
theorem mem_of_subsingleton {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [hM : Subsingleton M] (p : Submodule R M) (x : M) : x ∈ p := by
  rw [Subsingleton.elim x 0]; exact p.zero_mem

/-- Degenerate case: the zero D-module is regular holonomic.
Catalogue: rt-def-holonomic-d-modules-regular-singularities. -/
theorem regularHolonomic_zero [hB : IsDedekindDomain B] [hk : Algebra.FiniteType k B] :
    regularHolonomic k B (ModuleCat.of (diffOp k B) PUnit) := by
  unfold regularHolonomic IsRegularHolonomicOn
  refine ⟨hB, hk, ⟨⟨∅, Submodule.eq_top_iff'.2 fun x =>
    mem_of_subsingleton (hM := inferInstanceAs (Subsingleton PUnit)) _ x⟩⟩, 1, one_mem _,
    fun R _ _ φ hφ => ?_⟩
  have h1 := balancedTensor_subsingleton (D := diffOp k B) (E := diffOp k R) (diffOpAlong φ)
    (ModuleCat.of (diffOp k B) PUnit) (hM := inferInstanceAs (Subsingleton PUnit))
  unfold IsRegularSingularAtInfinity IsOCoherentAway
  refine ⟨ComplementaryLemmas.RegularSingularity.isDedekindDomain_away φ (one_mem _) hφ,
    ComplementaryLemmas.RegularSingularity.finiteType_away φ hφ,
    ⟨∅, fun m => ⟨0, mem_of_subsingleton _ _⟩⟩, fun R' _ _ φ' _ _ S t _ _ _ => ?_⟩
  have := balancedTensor_subsingleton (D := diffOp k R) (E := diffOp k R') (diffOpAlong φ')
    ((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R) (diffOpAlong φ)).obj
      (ModuleCat.of (diffOp k B) PUnit)) (hM := h1)
  unfold HasRegularSingularitiesAlong HasRegularSingularities IsLogLattice
  exact fun m => ⟨∅, mem_of_subsingleton _ _, fun Q _ x _ => mem_of_subsingleton _ _⟩

/-- Every object of `D-mod^RS(C)` is finitely generated over `D_C` (regularity alone is not enough:
infinite direct sums of regular modules are regular).
Catalogue: rt-def-holonomic-d-modules-regular-singularities. -/
theorem regularHolonomic_finite [IsDedekindDomain B] [Algebra.FiniteType k B]
    (F : ModuleCat.{u} (diffOp k B))
    (h : regularHolonomic k B F) :
    Module.Finite (diffOp k B) F := by
  unfold regularHolonomic IsRegularHolonomicOn at h
  exact h.2.2.1

/-- Over `Z = Y` the relative D-modules are the `O_Y`-modules: a `Y`-linear operator acts on any
relative D-module as multiplication by the function `P(1)`.
Catalogue: rt-not-relative-flat-connections-relative-d-modules. -/
theorem relativeDModule_self (M : RelativeDModuleCat A A) (P : diffOp A A) (m : M) :
    P • m = mulDiffOp A A ((P : Module.End A A) 1) • m := by
  have hP : P = mulDiffOp A A ((P : Module.End A A) 1) := Subtype.ext <| LinearMap.ext fun x => by
    rw [mulDiffOp_apply, mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  rw [← hP]

/-- Over `Z = Spec k` (a point) the relative D-modules are the D-modules `D-mod(Y)`.
Catalogue: rt-not-relative-flat-connections-relative-d-modules. -/
theorem relativeDModuleCat_point : RelativeDModuleCat k A = ModuleCat.{u} (diffOp k A) := rfl

/-- `p^{dR,*}V = O_X ⊗ V` is horizontal: vector fields kill `1 ⊗ v`.
Catalogue: rt-def-lie-algebra-2. -/
theorem pullbackFromPoint_horizontal (V : ModuleCat.{u} k) (δ : Derivation k A A) (v : V) :
    derivationDiffOp δ • (show (DModule.pullbackFromPoint k A).obj V from (1 : A) ⊗ₜ[k] v) = 0 := by
  change derivationDiffOp δ • ((1 : A) ⊗ₜ[k] v) = 0
  have h : derivationDiffOp δ • (1 : A) = 0 := δ.map_one_eq_zero
  exact (TensorProduct.smul_tmul' _ _ _).trans
    ((congrArg (· ⊗ₜ[k] v) h).trans (TensorProduct.zero_tmul ..))

/-- Functions act on `p^{dR,*}V = O_X ⊗ V` through the factor `O_X`.
Catalogue: rt-def-lie-algebra-2. -/
theorem pullbackFromPoint_mul (V : ModuleCat.{u} k) (a b : A) (v : V) :
    mulDiffOp k A a • (show (DModule.pullbackFromPoint k A).obj V from b ⊗ₜ[k] v) =
      (show (DModule.pullbackFromPoint k A).obj V from (a * b) ⊗ₜ[k] v) := by
  exact TensorProduct.smul_tmul' _ _ _

end Algebra

namespace ComplementaryLemmas

variable {k a b c d a' b' c' d' : Type u} [CommRing k] [AddCommGroup a] [AddCommGroup b]
  [AddCommGroup c] [AddCommGroup d] [AddCommGroup a'] [AddCommGroup b'] [AddCommGroup c']
  [AddCommGroup d'] [Module k a] [Module k b] [Module k c] [Module k d] [Module k a'] [Module k b']
  [Module k c'] [Module k d']

/-- The composite `h(φ(f(-), g(-)))` of a bilinear map with linear maps, additive in `φ`.
Catalogue: rt-def-lie-algebra-2. -/
def bilinearMap (f : a' →ₗ[k] a) (g : b' →ₗ[k] b) (h : c →ₗ[k] c') :
    (a →ₗ[k] b →ₗ[k] c) →+ (a' →ₗ[k] b' →ₗ[k] c') where
  toFun φ := (φ.compl₁₂ f g).compr₂ h
  map_zero' := LinearMap.ext₂ fun _ _ => map_zero h
  map_add' _ _ := LinearMap.ext₂ fun _ _ => map_add h _ _

/-- The composite `i(φ(f(-), g(-), h(-)))` of a trilinear map with linear maps, additive in `φ`.
Catalogue: rt-def-lie-algebra-2. -/
def trilinearMap (f : a' →ₗ[k] a) (g : b' →ₗ[k] b) (h : c' →ₗ[k] c) (i : d →ₗ[k] d') :
    (a →ₗ[k] b →ₗ[k] c →ₗ[k] d) →+ (a' →ₗ[k] b' →ₗ[k] c' →ₗ[k] d') :=
  bilinearMap f g (LinearMap.llcomp k c' d d' i ∘ₗ LinearMap.lcomp k d h)

end ComplementaryLemmas

section Point

open ComplementaryLemmas

/-- The cyclic permutation of inputs of a trilinear map, `(y, z, x) ↦ φ(x, y, z)`.
Catalogue: rt-def-lie-algebra-2. -/
def trilinearCycle {k : Type u} [CommRing k] {a b c d : ModuleCat.{u} k}
    (φ : a →ₗ[k] b →ₗ[k] c →ₗ[k] d) : b →ₗ[k] c →ₗ[k] a →ₗ[k] d :=
  LinearMap.lflip.toLinearMap ∘ₗ φ.flip

/-- The `*`-operations of `Vect = M(pt)^*` (BD §1.1.6, the pseudo-tensor structure of a tensor
category, at a point): `P₂(a, b; c)` the `k`-bilinear maps, `P₃(a, b, c; d)` the `k`-trilinear
maps, permutations permuting the arguments, and `φ(ψ(-, -), -)` by composition.
Catalogue: rt-def-lie-algebra-2. -/
def linearOps (k : Type u) [CommRing k] : StarPseudoTensor.{u} (ModuleCat.{u} k) where
  P₂ a b c := a →ₗ[k] b →ₗ[k] c
  P₃ a b c d := a →ₗ[k] b →ₗ[k] c →ₗ[k] d
  map₂ f g h := bilinearMap f.hom g.hom h.hom
  map₃ f g h i := trilinearMap f.hom g.hom h.hom i.hom
  swap := { toFun := LinearMap.flip, invFun := LinearMap.flip,
            left_inv := fun f => f.flip_flip, right_inv := fun f => f.flip_flip,
            map_add' := fun _ _ => rfl }
  swap₃ := { toFun := LinearMap.flip, invFun := LinearMap.flip,
             left_inv := fun f => f.flip_flip, right_inv := fun f => f.flip_flip,
             map_add' := fun _ _ => rfl }
  cycle := { toFun := trilinearCycle, invFun := fun g => trilinearCycle (trilinearCycle g),
             left_inv := fun _ => LinearMap.ext₂ fun _ _ => LinearMap.ext fun _ => rfl,
             right_inv := fun _ => LinearMap.ext₂ fun _ _ => LinearMap.ext fun _ => rfl,
             map_add' := fun _ _ => rfl }
  comp φ ψ := ψ.compr₂ φ
  map₂_id _ := rfl
  map₂_comp _ _ _ _ _ _ _ := rfl
  map₂_add_left _ _ _ h φ := LinearMap.ext₂ fun _ _ =>
    (congrArg h.hom (LinearMap.map_add₂ φ _ _ _)).trans (map_add h.hom _ _)
  map₂_add_right _ _ _ _ _ := rfl
  map₃_id _ := rfl
  map₃_comp _ _ _ _ _ _ _ _ _ := rfl
  map₃_add_left _ _ _ h i φ := LinearMap.ext₂ fun _ _ =>
    (congrArg (LinearMap.llcomp k _ _ _ i.hom ∘ₗ LinearMap.lcomp k _ h.hom)
      (LinearMap.map_add₂ φ _ _ _)).trans (map_add _ _ _)
  map₃_add_right _ _ _ _ _ _ := rfl
  swap_swap φ := φ.flip_flip
  swap_map₂ _ _ _ _ := rfl
  swap₃_swap₃ φ := φ.flip_flip
  swap₃_map₃ _ _ _ _ _ := rfl
  cycle_cycle_cycle _ := rfl
  cycle_map₃ _ _ _ _ _ := rfl
  swap₃_cycle_swap₃_cycle _ := rfl
  add_comp _ _ _ := rfl
  comp_add φ _ _ := LinearMap.ext₂ fun _ _ => map_add φ _ _
  comp_map₂ _ _ _ _ _ _ := rfl
  comp_map₂_right _ _ _ := rfl
  comp_swap _ _ := rfl

/-- The `*`-operations of `M(pt)^* = Vect_ℚ`: `P₂(a, b; c)` the `ℚ`-bilinear maps (the point
case).
Catalogue: rt-def-lie-algebra-2. -/
def linearOpsRat : StarPseudoTensor.{0} (ModuleCat.{0} ℚ) := linearOps ℚ

/-- A Lie algebra `L` in `Vect` (`p_{pt}^{dR,*} L = L`) as a Lie-* algebra over a point: the
`*`-bracket is the bilinear Lie bracket.
Catalogue: rt-def-lie-algebra-2. -/
def lieStarOfLieAlgebra (k : Type u) [CommRing k] (L : Type u) [LieRing L] [LieAlgebra k L] :
    LieStarAlgebra (linearOps k) where
  carrier := ModuleCat.of k L
  bracket := show L →ₗ[k] L →ₗ[k] L from
    LinearMap.mk₂ k (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  antisymm := by
    refine LinearMap.ext₂ fun x y => ?_
    show ⁅y, x⁆ = -⁅x, y⁆
    rw [← lie_skew x y, neg_neg]
  jacobi := by
    refine LinearMap.ext₂ fun x y => LinearMap.ext fun z => ?_
    show ⁅⁅x, y⁆, z⁆ + ⁅⁅z, x⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅y, z⁆ x, ← neg_add, ← neg_add,
      neg_eq_zero, ← lie_jacobi x y z]
    abel

/-- Over a point, the morphisms of Lie-* algebras `lieStarOfLieAlgebra k L → lieStarOfLieAlgebra
k M` are the Lie algebra maps `L →ₗ⁅k⁆ M`: a `k`-linear map underlies a (unique) `Hom` iff it
underlies a Lie algebra map.
Catalogue: rt-def-lie-algebra-2. -/
theorem lieStarOfLieAlgebra_hom_iff (k : Type u) [CommRing k] (L M : Type u) [LieRing L]
    [LieAlgebra k L] [LieRing M] [LieAlgebra k M] (φ : L →ₗ[k] M) :
    (∃! f : LieStarAlgebra.Hom (lieStarOfLieAlgebra k L) (lieStarOfLieAlgebra k M),
        f.hom.hom = φ) ↔ ∃ g : L →ₗ⁅k⁆ M, (g : L →ₗ[k] M) = φ := by
  constructor
  · rintro ⟨f, rfl, -⟩
    exact ⟨{ toLinearMap := f.hom.hom, map_lie' := fun {x y} =>
      LinearMap.congr_fun (LinearMap.congr_fun f.map_bracket x) y }, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨ModuleCat.ofHom (g : L →ₗ[k] M), LinearMap.ext fun x => LinearMap.ext fun y =>
      g.map_lie x y⟩, rfl, fun f hf => LieStarAlgebra.Hom.ext (ModuleCat.hom_ext hf)⟩

section SlTwo

attribute [local instance] LieRing.ofAssociativeRing

/-- `𝔰𝔩₂(ℚ)` (trace-zero `2 × 2` rational matrices, bracket the commutator), i.e.
`p_{pt}^{dR,*}𝔰𝔩₂`, as a Lie-* algebra over a point (the point case).
Catalogue: rt-def-lie-algebra-2. -/
def slTwoLieStar : LieStarAlgebra linearOpsRat :=
  lieStarOfLieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)

open LieAlgebra.SpecialLinear in
/-- The `*`-bracket of `slTwoLieStar` is the matrix commutator.
Catalogue: rt-def-lie-algebra-2. -/
theorem slTwoLieStar_bracket (x y : sl (Fin 2) ℚ) :
    (((show sl (Fin 2) ℚ →ₗ[ℚ] sl (Fin 2) ℚ →ₗ[ℚ] sl (Fin 2) ℚ from slTwoLieStar.bracket) x y :
        sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (x : Matrix (Fin 2) (Fin 2) ℚ) * y - y * x :=
  Ring.lie_def (x : Matrix (Fin 2) (Fin 2) ℚ) y

open LieAlgebra.SpecialLinear in
/-- Non-example: `𝔰𝔩₂(ℚ) = [𝔰𝔩₂(ℚ), 𝔰𝔩₂(ℚ)]`, so a nonzero `ℚ`-linear map `𝔰𝔩₂(ℚ) → ℚ` into the
abelian Lie algebra `ℚ` underlies no morphism of Lie-* algebras out of `slTwoLieStar`.
Catalogue: rt-def-lie-algebra-2. -/
theorem not_lieStarHom_slTwoLieStar (φ : sl (Fin 2) ℚ →ₗ[ℚ] ℚ) (hφ : φ ≠ 0) :
    ¬ ∃ f : LieStarAlgebra.Hom slTwoLieStar (lieStarOfLieAlgebra ℚ ℚ), f.hom.hom = φ := by
  rintro ⟨f, hf⟩
  have hb : ∀ x y : sl (Fin 2) ℚ, φ ⁅x, y⁆ = 0 := fun x y => by
    have h : φ ⁅x, y⁆ = φ x * φ y - φ y * φ x := by
      rw [← hf]; exact LinearMap.congr_fun (LinearMap.congr_fun f.map_bracket x) y
    rw [h, mul_comm, sub_self]
  let E : sl (Fin 2) ℚ := ⟨!![0, 1; 0, 0], LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩
  let F : sl (Fin 2) ℚ := ⟨!![0, 0; 1, 0], LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩
  let H : sl (Fin 2) ℚ :=
    ⟨!![1 / 2, 0; 0, -(1 / 2)], LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩
  refine hφ (LinearMap.ext fun x => ?_)
  have ht : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by
    have : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 := LinearMap.mem_ker.1 x.2
    rw [Matrix.trace_fin_two] at this
    linarith
  have hx : x = ⁅E, (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • F⁆ +
      ⁅H, (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 • E⁆ +
      ⁅(x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 • F, H⁆ := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [E, F, H, Ring.lie_def, ht] <;> ring
  rw [hx, map_add, map_add, hb, hb, hb, add_zero, add_zero]
  rfl

end SlTwo

/-- The transposition is its own inverse (`S₂` acts).
Catalogue: rt-def-lie-algebra-2. -/
theorem StarPseudoTensor.swap_symm {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟]
    (P : StarPseudoTensor.{w} 𝒟) (a b c : 𝒟) : (P.swap (a := a) (b := b) (c := c)).symm = P.swap :=
  AddEquiv.ext fun φ => (AddEquiv.symm_apply_eq _).2 (P.swap_swap φ).symm

/-- The inverse of the cyclic permutation is its square (the cyclic permutation has order three).
Catalogue: rt-def-lie-algebra-2. -/
theorem StarPseudoTensor.cycle_symm {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟]
    (P : StarPseudoTensor.{w} 𝒟) (a b c d : 𝒟) :
    (P.cycle (a := a) (b := b) (c := c) (d := d)).symm = P.cycle.trans P.cycle :=
  AddEquiv.ext fun φ => (AddEquiv.symm_apply_eq _).2 (P.cycle_cycle_cycle φ).symm

end Point

namespace ComplementaryLemmas

variable {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟]

/-- Every object is a Lie-* algebra with the zero bracket.
Catalogue: rt-def-lie-algebra-2. -/
theorem exists_lieStar_bracket_zero (P : StarPseudoTensor.{w} 𝒟) (X : 𝒟) :
    ∃ L : LieStarAlgebra P, L.carrier = X ∧ L.bracket = 0 := by
  have h : P.comp (0 : P.P₂ X X X) (0 : P.P₂ X X X) = 0 := by simpa using P.comp_add 0 0 0
  exact ⟨⟨X, 0, by simp, by simp [h]⟩, rfl, rfl⟩

/-- The double bracket `[[x, y], z]` is antisymmetric in `x` and `y`.
Catalogue: rt-def-lie-algebra-2. -/
theorem swap₃_comp_bracket {P : StarPseudoTensor.{w} 𝒟} (L : LieStarAlgebra P) :
    P.swap₃ (P.comp L.bracket L.bracket) = -P.comp L.bracket L.bracket := by
  rw [← P.comp_swap, L.antisymm]
  exact map_neg (AddMonoidHom.mk' (P.comp L.bracket) (P.comp_add _)) L.bracket

/-- The structure of a Lie-* algebra is carried along an isomorphism of the underlying objects.
Catalogue: rt-def-lie-algebra-2. -/
theorem exists_lieStar_iso {P : StarPseudoTensor.{w} 𝒟} (L : LieStarAlgebra P) {X : 𝒟}
    (e : X ≅ L.carrier) :
    ∃ (M : LieStarAlgebra P) (i : M ≅ L), M.carrier = X ∧ HEq i.hom.hom e.hom := by
  have hc : P.comp (P.map₂ e.hom e.hom e.inv L.bracket) (P.map₂ e.hom e.hom e.inv L.bracket) =
      P.map₃ e.hom e.hom e.hom e.inv (P.comp L.bracket L.bracket) := by
    have h₁ := P.map₂_comp e.hom (𝟙 X) (𝟙 L.carrier) e.hom (𝟙 L.carrier) e.inv L.bracket
    have h₂ := P.map₂_comp (𝟙 L.carrier) e.hom (𝟙 L.carrier) e.hom e.inv (𝟙 X) L.bracket
    have h₃ := P.map₂_comp e.hom e.inv (𝟙 L.carrier) (𝟙 _) (𝟙 L.carrier) (𝟙 _) L.bracket
    simp only [Category.id_comp, Category.comp_id, Iso.inv_hom_id, P.map₂_id] at h₁ h₂ h₃
    nth_rewrite 1 [h₁]
    rw [h₂, P.comp_map₂, P.comp_map₂_right, ← h₃]
  refine ⟨⟨X, P.map₂ e.hom e.hom e.inv L.bracket, ?_, ?_⟩, ⟨⟨e.hom, ?_⟩, ⟨e.inv, ?_⟩, ?_, ?_⟩,
    rfl, HEq.rfl⟩
  · rw [P.swap_map₂, L.antisymm, map_neg]
  · rw [hc, P.cycle_map₃, P.cycle_map₃, ← map_add, ← map_add, L.jacobi, map_zero]
  · have h := P.map₂_comp e.hom (𝟙 X) e.hom (𝟙 X) e.inv e.hom L.bracket
    rw [← h]; simp
  · have h := P.map₂_comp e.hom e.inv e.hom e.inv e.inv (𝟙 X) L.bracket
    rw [← h]; simp
  · exact LieStarAlgebra.Hom.ext e.hom_inv_id
  · exact LieStarAlgebra.Hom.ext e.inv_hom_id

/-- Over `ℚ` and at a point, every Lie-* bracket is alternating.
Catalogue: rt-def-lie-algebra-2. -/
theorem lieStar_bracket_self (L : LieStarAlgebra (linearOps ℚ)) (x : L.carrier) :
    (show L.carrier →ₗ[ℚ] L.carrier →ₗ[ℚ] L.carrier from L.bracket) x x = 0 :=
  have := IsAddTorsionFree.of_module_rat L.carrier
  self_eq_neg.1 (LinearMap.congr_fun₂ L.antisymm x x)

end ComplementaryLemmas

section NonExample

/-- An antisymmetric bilinear bracket on `ℚ³` failing Jacobi: `[e₀, e₁] = e₁`, `[e₁, e₂] = e₀`,
`[e₀, e₂] = 0`, so `[[e₀, e₁], e₂] + [[e₂, e₀], e₁] + [[e₁, e₂], e₀] = e₀`.
Catalogue: rt-def-lie-algebra-2. -/
def nonJacobiBracket : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => ![x 1 * y 2 - x 2 * y 1, x 0 * y 1 - x 1 * y 0, 0])
    (fun _ _ _ => by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ => by funext i; fin_cases i <;> simp <;> ring)

/-- Non-example: the antisymmetric bracket `nonJacobiBracket` on `ℚ³`, which fails Jacobi, is the
bracket of no Lie-* algebra in `Vect_ℚ`.
Catalogue: rt-def-lie-algebra-2. -/
theorem not_lieStarAlgebra_nonJacobiBracket :
    ¬ ∃ L : LieStarAlgebra (linearOps ℚ), L.carrier = ModuleCat.of ℚ (Fin 3 → ℚ) ∧
      HEq L.bracket nonJacobiBracket :=
  fun ⟨⟨c, β, _, hj⟩, hc, hβ⟩ => by
  subst hc
  obtain rfl : β = nonJacobiBracket := eq_of_heq hβ
  let e : Fin 3 → Fin 3 → ℚ := fun i => Pi.single i 1
  have h3 : nonJacobiBracket (nonJacobiBracket (e 0) (e 1)) (e 2) +
      nonJacobiBracket (nonJacobiBracket (e 2) (e 0)) (e 1) +
      nonJacobiBracket (nonJacobiBracket (e 1) (e 2)) (e 0) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hj (e 0)) (e 1)) (e 2)
  have h0 := congrFun h3 0
  simp [e, nonJacobiBracket] at h0

end NonExample

namespace Algebra.DModule

section Order

variable {G G' G'' S S' S'' A : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G'']

/-- `OrderLE ad n g`: every `n`-fold iterated commutator `ad iₙ (⋯ (ad i₁ g))` vanishes
(Grothendieck's order `< n`; `OrderLE ad 0 g` is `g = 0`). Here `ad (s, f)` is the commutator with
multiplication by the function `f` in the slot `s`.
Catalogue: rt-def-lie-algebra-2. -/
def OrderLE (ad : S × A → G →+ G) : ℕ → G → Prop
  | 0, g => g = 0
  | n + 1, g => ∀ i, OrderLE ad n (ad i g)

variable {ad : S × A → G →+ G} {ad' : S' × A → G' →+ G'} {ad'' : S'' × A → G'' →+ G''}

/-- `0` has every order.
Catalogue: rt-def-lie-algebra-2. -/
theorem orderLE_zero : ∀ n, OrderLE ad n 0
  | 0 => rfl
  | n + 1 => fun i => by rw [map_zero]; exact orderLE_zero n

/-- Sums.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.add : ∀ n {g h : G}, OrderLE ad n g → OrderLE ad n h → OrderLE ad n (g + h)
  | 0, g, h, hg, hh => by
      change g + h = 0; rw [show g = 0 from hg, show h = 0 from hh, add_zero]
  | n + 1, _, _, hg, hh => fun i => by rw [map_add]; exact OrderLE.add n (hg i) (hh i)

/-- Negatives.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.neg : ∀ n {g : G}, OrderLE ad n g → OrderLE ad n (-g)
  | 0, g, hg => by change -g = 0; rw [show g = 0 from hg, neg_zero]
  | n + 1, _, hg => fun i => by rw [map_neg]; exact OrderLE.neg n (hg i)

/-- Order `< n` implies order `< n + 1`.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.succ : ∀ n {g : G}, OrderLE ad n g → OrderLE ad (n + 1) g
  | 0, g, hg => fun i => by change ad i g = 0; rw [show g = 0 from hg, map_zero]
  | n + 1, _, hg => fun i => OrderLE.succ n (hg i)

/-- Monotonicity.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.mono {n m : ℕ} {g : G} (h : OrderLE ad n g) (hnm : n ≤ m) : OrderLE ad m g := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact OrderLE.succ m ih

/-- An additive map intertwining the commutators (slot by slot) preserves the order.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.map (T : G →+ G') (hT : ∀ s f g, ∃ s', ad' (s, f) (T g) = T (ad (s', f) g)) :
    ∀ n {g : G}, OrderLE ad n g → OrderLE ad' n (T g)
  | 0, g, hg => by change T g = 0; rw [show g = 0 from hg, map_zero]
  | n + 1, g, hg => fun ⟨s, f⟩ => by
      obtain ⟨s', h⟩ := hT s f g
      rw [h]; exact OrderLE.map T hT n (hg (s', f))

/-- A biadditive composition satisfying the Leibniz rule adds orders.
Catalogue: rt-def-lie-algebra-2. -/
theorem OrderLE.comp (μ : G →+ G' →+ G'')
    (hμ : ∀ s f g g', ∃ (s₁ : S) (o : Option S'), ad'' (s, f) (μ g g') =
      μ (ad (s₁, f) g) g' + o.elim 0 fun s₂ => μ g (ad' (s₂, f) g')) :
    ∀ n m {g : G} {g' : G'}, OrderLE ad n g → OrderLE ad' m g' → OrderLE ad'' (n + m) (μ g g')
  | 0, m, g, g', hg, _ => by
      rw [show g = 0 from hg, map_zero, AddMonoidHom.zero_apply]; exact orderLE_zero _
  | n + 1, 0, g, g', _, hg' => by rw [show g' = 0 from hg', map_zero]; exact orderLE_zero _
  | n + 1, m + 1, g, g', hg, hg' => fun ⟨s, f⟩ => by
      obtain ⟨s₁, o, h⟩ := hμ s f g g'
      rw [h]
      refine OrderLE.add _ ?_ ?_
      · have := OrderLE.comp μ hμ n (m + 1) (hg (s₁, f)) hg'
        rwa [show n + (m + 1) = n + 1 + m by omega] at this
      · cases o with
        | none => exact orderLE_zero _
        | some s₂ => exact OrderLE.comp μ hμ (n + 1) m hg (hg' (s₂, f))

variable (k : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The `k`-linear differential elements: killed by the commutators with scalars of `k` in every
slot, and of finite order.
Catalogue: rt-def-lie-algebra-2. -/
def diffSubgroup (ad : S × A → G →+ G) : AddSubgroup G where
  carrier := {g | (∀ s (c : k), ad (s, algebraMap k A c) g = 0) ∧ ∃ n, OrderLE ad n g}
  zero_mem' := ⟨fun _ _ => map_zero _, 0, rfl⟩
  add_mem' := fun {g h} ⟨hg, n, hn⟩ ⟨hh, m, hm⟩ =>
    ⟨fun s c => by rw [map_add, hg, hh, add_zero],
      max n m, OrderLE.add _ (hn.mono (le_max_left _ _)) (hm.mono (le_max_right _ _))⟩
  neg_mem' := fun {g} ⟨hg, n, hn⟩ => ⟨fun s c => by rw [map_neg, hg, neg_zero], n, hn.neg _⟩

variable {k}

/-- Transport of differential elements.
Catalogue: rt-def-lie-algebra-2. -/
theorem map_mem_diffSubgroup (T : G →+ G')
    (hT : ∀ s f g, ∃ s', ad' (s, f) (T g) = T (ad (s', f) g)) {g : G}
    (hg : g ∈ diffSubgroup k ad) : T g ∈ diffSubgroup k ad' :=
  ⟨fun s c => by obtain ⟨s', h⟩ := hT s _ g; rw [h, hg.1 s' c, map_zero],
    hg.2.imp fun n => OrderLE.map T hT n⟩

/-- Composition of differential elements.
Catalogue: rt-def-lie-algebra-2. -/
theorem comp_mem_diffSubgroup (μ : G →+ G' →+ G'')
    (hμ : ∀ s f g g', ∃ (s₁ : S) (o : Option S'), ad'' (s, f) (μ g g') =
      μ (ad (s₁, f) g) g' + o.elim 0 fun s₂ => μ g (ad' (s₂, f) g')) {g : G} {g' : G'}
    (hg : g ∈ diffSubgroup k ad) (hg' : g' ∈ diffSubgroup k ad') :
    μ g g' ∈ diffSubgroup k ad'' := by
  refine ⟨fun s c => ?_, ?_⟩
  · obtain ⟨s₁, o, h⟩ := hμ s _ g g'
    rw [h, hg.1 s₁ c, map_zero, AddMonoidHom.zero_apply, zero_add]
    cases o with
    | none => rfl
    | some s₂ => exact (congrArg (μ g) (hg'.1 s₂ c)).trans (map_zero _)
  · obtain ⟨n, hn⟩ := hg.2
    obtain ⟨m, hm⟩ := hg'.2
    exact ⟨n + m, OrderLE.comp μ hμ n m hn hm⟩

end Order

section Bidifferential

variable {A : Type u} [CommRing A] {M N R : Type u} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup R] [Module A R]

/-- The commutator with multiplication by `f` in the first argument: `φ ↦ f • φ - φ(f • -)`.
Catalogue: rt-def-lie-algebra-2. -/
def adFst (f : A) : (M →+ R) →+ (M →+ R) :=
  f • AddMonoidHom.id _ - AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom M f)

/-- The commutator with multiplication by `f` in the second argument.
Catalogue: rt-def-lie-algebra-2. -/
def adSnd (f : A) : (M →+ N →+ R) →+ (M →+ N →+ R) :=
  AddMonoidHom.flipHom.comp ((adFst f).comp AddMonoidHom.flipHom)

/-- The commutator with multiplication by `f` in the third argument.
Catalogue: rt-def-lie-algebra-2. -/
def adThd {P : Type u} [AddCommGroup P] [Module A P] (f : A) :
    (M →+ N →+ P →+ R) →+ (M →+ N →+ P →+ R) :=
  AddMonoidHom.compHom (adSnd f)

omit [Module A N] in
theorem adFst_apply (f : A) (φ : M →+ R) (x : M) : adFst f φ x = f • φ x - φ (f • x) := rfl

omit [Module A M] in
theorem adSnd_apply (f : A) (φ : M →+ N →+ R) (x : M) (y : N) :
    adSnd f φ x y = f • φ x y - φ x (f • y) := rfl

omit [Module A M] [Module A N] in
theorem adThd_apply {P : Type u} [AddCommGroup P] [Module A P] (f : A) (φ : M →+ N →+ P →+ R)
    (x : M) (y : N) (z : P) : adThd f φ x y z = f • φ x y z - φ x y (f • z) := rfl

variable {P P' : Type u} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']

/-- The commutators of a biadditive map: `(false, f)` in the first, `(true, f)` in the second
argument.
Catalogue: rt-def-lie-algebra-2. -/
def adBi (i : Bool × A) : (M →+ N →+ R) →+ (M →+ N →+ R) := cond i.1 (adSnd i.2) (adFst i.2)

/-- The commutators of a triadditive map: `(none, f)`, `(some false, f)`, `(some true, f)` in the
first, second and third argument.
Catalogue: rt-def-lie-algebra-2. -/
def adTri (i : Option Bool × A) : (M →+ N →+ P →+ R) →+ (M →+ N →+ P →+ R) :=
  i.1.elim (adFst i.2) fun b => cond b (adThd i.2) (adSnd i.2)

theorem adBi_false_apply (f : A) (φ : M →+ N →+ R) (x : M) (y : N) :
    adBi (false, f) φ x y = f • φ x y - φ (f • x) y := rfl

theorem adBi_true_apply (f : A) (φ : M →+ N →+ R) (x : M) (y : N) :
    adBi (true, f) φ x y = f • φ x y - φ x (f • y) := rfl

theorem adTri_none_apply (f : A) (φ : M →+ N →+ P →+ R) (x : M) (y : N) (z : P) :
    adTri (none, f) φ x y z = f • φ x y z - φ (f • x) y z := rfl

theorem adTri_some_false_apply (f : A) (φ : M →+ N →+ P →+ R) (x : M) (y : N) (z : P) :
    adTri (some false, f) φ x y z = f • φ x y z - φ x (f • y) z := rfl

theorem adTri_some_true_apply (f : A) (φ : M →+ N →+ P →+ R) (x : M) (y : N) (z : P) :
    adTri (some true, f) φ x y z = f • φ x y z - φ x y (f • z) := rfl

/-- The composition `(φ, ψ) ↦ φ(ψ(-, -), -)` of biadditive maps.
Catalogue: rt-def-lie-algebra-2. -/
def biComp : (P →+ N →+ R) →+ (M →+ P' →+ P) →+ (M →+ P' →+ N →+ R) :=
  AddMonoidHom.compHom.comp AddMonoidHom.compHom

theorem biComp_apply (φ : P →+ N →+ R) (ψ : M →+ P' →+ P) (x : M) (y : P') (z : N) :
    biComp φ ψ x y z = φ (ψ x y) z := rfl

/-- The cyclic permutation `(cycle φ)(y, z, x) = φ(x, y, z)` of a triadditive map.
Catalogue: rt-def-lie-algebra-2. -/
def cycHom : (M →+ N →+ P →+ R) →+ (N →+ P →+ M →+ R) :=
  (AddMonoidHom.compHom AddMonoidHom.flipHom).comp AddMonoidHom.flipHom

theorem adBi_flip (s : Bool) (f : A) (φ : M →+ N →+ R) :
    adBi (s, f) (AddMonoidHom.flipHom φ) = AddMonoidHom.flipHom (adBi (!s, f) φ) := by
  cases s <;> rfl

theorem adTri_cycHom (s : Option Bool) (f : A) (φ : M →+ N →+ P →+ R) :
    adTri (s, f) (cycHom φ) =
      cycHom (adTri (s.elim (some false) fun b => cond b none (some true), f) φ) := by
  rcases s with _ | _ | _ <;> rfl

theorem adTri_biComp (s : Option Bool) (f : A) (φ : P →+ N →+ R) (ψ : M →+ P' →+ P) :
    ∃ (s₁ : Bool) (o : Option Bool), adTri (s, f) (biComp φ ψ) =
      biComp (adBi (s₁, f) φ) ψ + o.elim 0 fun s₂ => biComp φ (adBi (s₂, f) ψ) := by
  rcases s with _ | _ | _
  · refine ⟨false, some false, ?_⟩
    ext x y z
    simp only [adTri_none_apply, adBi_false_apply, biComp_apply, AddMonoidHom.add_apply,
      Option.elim, map_sub, AddMonoidHom.sub_apply]
    abel
  · refine ⟨false, some true, ?_⟩
    ext x y z
    simp only [adTri_some_false_apply, adBi_false_apply, adBi_true_apply, biComp_apply,
      AddMonoidHom.add_apply, Option.elim, map_sub, AddMonoidHom.sub_apply]
    abel
  · refine ⟨true, none, ?_⟩
    ext x y z
    simp only [adTri_some_true_apply, adBi_true_apply, biComp_apply, Option.elim, add_zero]

end Bidifferential

end Algebra.DModule

namespace Algebra.DModule

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The action `φ ↦ h ∘ φ(f(-), g(-))` of `A`-linear maps on biadditive maps.
Catalogue: rt-def-lie-algebra-2. -/
def biMap {a a' b b' c c' : ModuleCat.{u} A} (f : a' ⟶ a) (g : b' ⟶ b) (h : c ⟶ c') :
    (a →+ b →+ c) →+ (a' →+ b' →+ c') :=
  (AddMonoidHom.compHom (AddMonoidHom.compHom h.hom.toAddMonoidHom)).comp
    ((AddMonoidHom.compHom (AddMonoidHom.compHom' g.hom.toAddMonoidHom)).comp
      (AddMonoidHom.compHom' f.hom.toAddMonoidHom))

variable {k A} in
theorem adBi_biMap {a a' b b' c c' : ModuleCat.{u} A} (f : a' ⟶ a) (g : b' ⟶ b) (h : c ⟶ c')
    (s : Bool) (e : A) (φ : a →+ b →+ c) :
    adBi (s, e) (biMap A f g h φ) = biMap A f g h (adBi (s, e) φ) := by
  ext x y
  cases s
  · change e • h.hom (φ (f.hom x) (g.hom y)) - h.hom (φ (f.hom (e • x)) (g.hom y)) =
      h.hom (e • φ (f.hom x) (g.hom y) - φ (e • f.hom x) (g.hom y))
    simp only [map_sub, map_smul]
  · change e • h.hom (φ (f.hom x) (g.hom y)) - h.hom (φ (f.hom x) (g.hom (e • y))) =
      h.hom (e • φ (f.hom x) (g.hom y) - φ (f.hom x) (e • g.hom y))
    simp only [map_sub, map_smul]

end Algebra.DModule

namespace ComplementaryLemmas

open Algebra.DModule

variable (A : Type u) [CommRing A]

variable {A} in
theorem adTri_flip {M N P R : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [AddCommGroup R] [Module A R] (s : Option Bool) (f : A)
    (φ : M →+ N →+ P →+ R) :
    adTri (s, f) (AddMonoidHom.flipHom φ) =
      AddMonoidHom.flipHom (adTri (s.elim (some false) fun b => cond b (some true) none, f) φ) := by
  rcases s with _ | _ | _ <;> rfl

/-- The action `φ ↦ i ∘ φ(f(-), g(-), h(-))` of `A`-linear maps on triadditive maps.
Catalogue: rt-def-lie-algebra-2. -/
def triMap {a a' b b' c c' d d' : ModuleCat.{u} A} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c)
    (i : d ⟶ d') : (a →+ b →+ c →+ d) →+ (a' →+ b' →+ c' →+ d') :=
  (AddMonoidHom.compHom (biMap A g h i)).comp (AddMonoidHom.compHom' f.hom.toAddMonoidHom)

variable {A} in
theorem adTri_triMap {a a' b b' c c' d d' : ModuleCat.{u} A} (f : a' ⟶ a) (g : b' ⟶ b)
    (h : c' ⟶ c) (i : d ⟶ d') (s : Option Bool) (e : A) (φ : a →+ b →+ c →+ d) :
    adTri (s, e) (triMap A f g h i φ) = triMap A f g h i (adTri (s, e) φ) := by
  ext x y z
  rcases s with _ | _ | _
  · change e • i.hom (φ (f.hom x) (g.hom y) (h.hom z)) -
        i.hom (φ (f.hom (e • x)) (g.hom y) (h.hom z)) =
      i.hom (e • φ (f.hom x) (g.hom y) (h.hom z) - φ (e • f.hom x) (g.hom y) (h.hom z))
    simp only [map_sub, map_smul]
  · change e • i.hom (φ (f.hom x) (g.hom y) (h.hom z)) -
        i.hom (φ (f.hom x) (g.hom (e • y)) (h.hom z)) =
      i.hom (e • φ (f.hom x) (g.hom y) (h.hom z) - φ (f.hom x) (e • g.hom y) (h.hom z))
    simp only [map_sub, map_smul]
  · change e • i.hom (φ (f.hom x) (g.hom y) (h.hom z)) -
        i.hom (φ (f.hom x) (g.hom y) (h.hom (e • z))) =
      i.hom (e • φ (f.hom x) (g.hom y) (h.hom z) - φ (f.hom x) (g.hom y) (e • h.hom z))
    simp only [map_sub, map_smul]

end ComplementaryLemmas

namespace Algebra.DModule

open ComplementaryLemmas

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The `*`-operations of `M(X)^*` on induced D-modules (BD: `Hom(M ⊗ D_X ⊠ N ⊗ D_X, Δ_!(R ⊗ D_X))`
is the space of bidifferential operators `M × N → R`), for `X = Spec A` over `k`: objects are
`O_X`-modules `M` (standing for `M ⊗ D_X`); `P₂(a, b; c)` and `P₃(a, b, c; d)` are the
`k`-multilinear maps which are differential operators of finite (Grothendieck) order, composition
being composition of operators. For `X` a curve (e.g. `A = ℚ[x]`) this is a non-degenerate
pseudo-tensor structure: the operations are not `O`-multilinear.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.3.2 (p. 70).
Catalogue: rt-def-lie-algebra-2. -/
def polyDiffOps : StarPseudoTensor.{u} (ModuleCat.{u} A) where
  P₂ a b c := diffSubgroup k (adBi (A := A) (M := a) (N := b) (R := c))
  P₃ a b c d := diffSubgroup k (adTri (A := A) (M := a) (N := b) (P := c) (R := d))
  map₂ f g h :=
    { toFun := fun φ => ⟨biMap A f g h φ.1, map_mem_diffSubgroup _
        (fun s e φ => ⟨s, adBi_biMap f g h s e φ⟩) φ.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  map₃ f g h i :=
    { toFun := fun φ => ⟨triMap A f g h i φ.1, map_mem_diffSubgroup _
        (fun s e φ => ⟨s, adTri_triMap f g h i s e φ⟩) φ.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  swap :=
    { toFun := fun φ => ⟨AddMonoidHom.flipHom φ.1,
        map_mem_diffSubgroup _ (fun s e φ => ⟨!s, adBi_flip s e φ⟩) φ.2⟩
      invFun := fun φ => ⟨AddMonoidHom.flipHom φ.1,
        map_mem_diffSubgroup _ (fun s e φ => ⟨!s, adBi_flip s e φ⟩) φ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  swap₃ :=
    { toFun := fun φ => ⟨AddMonoidHom.flipHom φ.1,
        map_mem_diffSubgroup _ (fun s e φ => ⟨_, adTri_flip s e φ⟩) φ.2⟩
      invFun := fun φ => ⟨AddMonoidHom.flipHom φ.1,
        map_mem_diffSubgroup _ (fun s e φ => ⟨_, adTri_flip s e φ⟩) φ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  cycle :=
    { toFun := fun φ => ⟨cycHom φ.1, map_mem_diffSubgroup _ (fun s e φ => ⟨_, adTri_cycHom s e φ⟩)
        φ.2⟩
      invFun := fun φ => ⟨cycHom (cycHom φ.1), map_mem_diffSubgroup _
        (fun s e φ => ⟨_, adTri_cycHom s e φ⟩) (map_mem_diffSubgroup _
          (fun s e φ => ⟨_, adTri_cycHom s e φ⟩) φ.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  comp φ ψ := ⟨biComp φ.1 ψ.1, comp_mem_diffSubgroup biComp
    (fun s f φ ψ => adTri_biComp s f φ ψ) φ.2 ψ.2⟩
  map₂_id _ := rfl
  map₂_comp _ _ _ _ _ _ _ := rfl
  map₂_add_left f f' g h φ := Subtype.ext <| AddMonoidHom.ext fun x => AddMonoidHom.ext fun y =>
    (congrArg (fun ω => h.hom (ω (g.hom y))) (map_add φ.1 (f.hom x) (f'.hom x))).trans
      (map_add h.hom _ _)
  map₂_add_right _ _ _ _ _ := rfl
  map₃_id _ := rfl
  map₃_comp _ _ _ _ _ _ _ _ _ := rfl
  map₃_add_left f f' g h i φ := Subtype.ext <| AddMonoidHom.ext fun x => AddMonoidHom.ext fun y =>
    AddMonoidHom.ext fun z => (congrArg (fun ω => i.hom (ω (g.hom y) (h.hom z)))
      (map_add φ.1 (f.hom x) (f'.hom x))).trans (map_add i.hom _ _)
  map₃_add_right _ _ _ _ _ _ := rfl
  swap_swap _ := rfl
  swap_map₂ _ _ _ _ := rfl
  swap₃_swap₃ _ := rfl
  swap₃_map₃ _ _ _ _ _ := rfl
  cycle_cycle_cycle _ := rfl
  cycle_map₃ _ _ _ _ _ := rfl
  swap₃_cycle_swap₃_cycle _ := rfl
  add_comp _ _ _ := rfl
  comp_add _ _ _ := Subtype.ext (map_add _ _ _)
  comp_map₂ _ _ _ _ _ _ := rfl
  comp_map₂_right _ _ _ := rfl
  comp_swap _ _ := rfl

/-- The Lie bracket of vector fields `(ξ, η) ↦ [ξ, η]` on `X = Spec A`, as a biadditive map.
Catalogue: rt-def-lie-algebra-2. -/
def vectorFieldBracket : Derivation k A A →+ Derivation k A A →+ Derivation k A A :=
  AddMonoidHom.mk' (fun ξ => AddMonoidHom.mk' (fun η => ⁅ξ, η⁆) (lie_add ξ))
    fun ξ ξ' => AddMonoidHom.ext fun η => add_lie ξ ξ' η

theorem vectorFieldBracket_apply (ξ η : Derivation k A A) :
    vectorFieldBracket k A ξ η = ⁅ξ, η⁆ := rfl

/-- The bracket of vector fields is not `O`-bilinear: `f • [ξ, η] - [f • ξ, η] = η(f) • ξ`, so it
is a bidifferential operator of order `1`, not an operation of the point case.
Catalogue: rt-def-lie-algebra-2. -/
theorem adBi_vectorFieldBracket (f : A) (ξ η : Derivation k A A) :
    adBi (false, f) (vectorFieldBracket k A) ξ η = η f • ξ := by
  rw [adBi_false_apply, vectorFieldBracket_apply, vectorFieldBracket_apply]
  ext a
  simp only [Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply,
    Derivation.commutator_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- The bracket of vector fields is a `k`-bilinear bidifferential operator (of order `1`).
Catalogue: rt-def-lie-algebra-2. -/
theorem vectorFieldBracket_mem : vectorFieldBracket k A ∈ diffSubgroup k
    (adBi (A := A) (M := Derivation k A A) (N := Derivation k A A) (R := Derivation k A A)) := by
  refine ⟨fun s c => ?_, 2, ?_⟩
  · refine AddMonoidHom.ext fun ξ => AddMonoidHom.ext fun η => ?_
    cases s
    · rw [adBi_false_apply]
      change algebraMap k A c • ⁅ξ, η⁆ - ⁅algebraMap k A c • ξ, η⁆ = 0
      rw [algebraMap_smul, algebraMap_smul, smul_lie, sub_self]
    · rw [adBi_true_apply]
      change algebraMap k A c • ⁅ξ, η⁆ - ⁅ξ, algebraMap k A c • η⁆ = 0
      rw [algebraMap_smul, algebraMap_smul, lie_smul, sub_self]
  · rintro ⟨s, f⟩ ⟨s', g⟩
    change adBi (s', g) (adBi (s, f) (vectorFieldBracket k A)) = 0
    cases s <;> cases s' <;> ext ξ η a <;>
      simp [adBi_false_apply, adBi_true_apply, vectorFieldBracket_apply,
        Derivation.commutator_apply, Derivation.leibniz] <;> ring

/-- The Lie-* algebra of vector fields `Θ_X` (induced: `Θ_X ⊗ D_X`) on `X = Spec A`, with the Lie
bracket of vector fields as its `*`-bracket, a bidifferential operator of order `1`.
See more: Gaitsgory, Contractibility of the space of rational maps, §5.3.2 (p. 70).
Catalogue: rt-def-lie-algebra-2. -/
def vectorFieldsLieStar : LieStarAlgebra (polyDiffOps k A) where
  carrier := ModuleCat.of A (Derivation k A A)
  bracket := ⟨vectorFieldBracket k A, vectorFieldBracket_mem k A⟩
  antisymm := Subtype.ext <| AddMonoidHom.ext fun (ξ : Derivation k A A) =>
    AddMonoidHom.ext fun (η : Derivation k A A) => (lie_skew η ξ).symm
  jacobi := Subtype.ext <| AddMonoidHom.ext fun (ξ : Derivation k A A) =>
    AddMonoidHom.ext fun (η : Derivation k A A) => AddMonoidHom.ext fun (ζ : Derivation k A A) => by
      change ⁅⁅ξ, η⁆, ζ⁆ + ⁅⁅ζ, ξ⁆, η⁆ + ⁅⁅η, ζ⁆, ξ⁆ = 0
      rw [← lie_skew ⁅ξ, η⁆ ζ, ← lie_skew ⁅ζ, ξ⁆ η, ← lie_skew ⁅η, ζ⁆ ξ, ← neg_add, ← neg_add,
        neg_eq_zero, ← lie_jacobi ξ η ζ]
      abel

end Algebra.DModule

section AffineLine

/-- The `*`-operations of `M(𝔸¹)^*` over `ℚ` on induced D-modules: `P₂(a, b; c)` the `ℚ`-bilinear
bidifferential operators on the affine line `𝔸¹ = Spec ℚ[x]`, a curve.
Catalogue: rt-def-lie-algebra-2. -/
def polyDiffOpsLine : StarPseudoTensor.{0} (ModuleCat.{0} (Polynomial ℚ)) :=
  Algebra.DModule.polyDiffOps ℚ (Polynomial ℚ)

/-- The Lie-* algebra `Θ_{𝔸¹}` of vector fields on the affine line `𝔸¹ = Spec ℚ[x]`.
Catalogue: rt-def-lie-algebra-2. -/
def vectorFieldsLine : LieStarAlgebra polyDiffOpsLine :=
  Algebra.DModule.vectorFieldsLieStar ℚ (Polynomial ℚ)

end AffineLine
