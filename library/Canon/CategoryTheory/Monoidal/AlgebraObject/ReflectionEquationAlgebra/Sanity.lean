import Canon.CategoryTheory.Monoidal.AlgebraObject.ReflectionEquationAlgebra
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.Evaluation
import Canon.Lemmas.CoendAlgebra.CrossedValues
import Canon.Lemmas.CoendAlgebra.GroupFunctions
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.IndCompletion.Sanity
import Canon.PrTensor.TensorCategory.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Tests for the reflection equation algebra of a braided category

* The maps `ι_V` are jointly epimorphic; two reflection equation algebras of `A` in `Â` are
  isomorphic by a unique isomorphism that respects the maps `ι_V`, and it respects the units;
  when `Â` is braided and closed it respects the products.
* For the finite-dimensional vector spaces, whose ind-completion is all vector spaces, the field
  `k` with the evaluations `ε_V : V* ⊗ V ⟶ k` is the reflection equation algebra, and the unit
  `𝟙 ⟶ F_A` of every one is an isomorphism; the zero space is not one.
* For a finite group `G`, the reflection equation algebra of the representations of finite
  dimension is the functions on `G`, with conjugation and the pointwise product.
* For the identity functor of a closed braided category the algebras `CoendAlgebraAlong` are its coend
  algebras, with the same object, coend maps, product and unit.
* A braided category that is not symmetric: the crossed sets of a group `G`, with relations as
  morphisms.  The pairs `(s, c)` of elements of `G`, with an explicit product, are the coend
  algebra along its identity functor; for the symmetric group `S₃` it is not commutative, and
  the product formula fails for the braid with the inverse braiding.
-/

namespace ReflectionEquationAlgebraSanity

universe u

open CategoryTheory MonoidalCategory BraidedCategory MonObj

section General

variable {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A]
  {D : Type*} [Category D] [MonoidalCategory D] {I : A ⥤ D} [I.Monoidal]
  (R : CoendAlgebraAlong I)

/-- The maps `ι_V` of a reflection equation algebra are jointly epimorphic. -/
theorem hom_ext {M : D} {f g : R.X ⟶ M}
    (h : ∀ (V : A) [HasRightDual V], R.ι V ≫ f = R.ι V ≫ g) : f = g := by
  obtain ⟨k, -, hk⟩ := R.universal M (fun V _ => R.ι V ≫ f) fun V W _ _ φ => by
    rw [← Category.assoc, R.dinatural, Category.assoc]
  exact (hk f fun V _ => rfl).trans (hk g fun V _ => (h V).symm).symm

/-- Two reflection equation algebras of `A` in `Â` are isomorphic by a unique isomorphism that
respects the maps `ι_V`. -/
theorem existsUnique_iso (R' : CoendAlgebraAlong I) :
    ∃! e : R.X ≅ R'.X, ∀ (V : A) [HasRightDual V], R.ι V ≫ e.hom = R'.ι V := by
  obtain ⟨f, hf, -⟩ := R.universal R'.X (fun V _ => R'.ι V) R'.dinatural
  obtain ⟨g, hg, -⟩ := R'.universal R.X (fun V _ => R.ι V) R.dinatural
  refine ⟨⟨f, g, hom_ext R fun V _ => ?_, hom_ext R' fun V _ => ?_⟩, hf, fun e he => ?_⟩
  · rw [← Category.assoc, hf, hg, Category.comp_id]
  · rw [← Category.assoc, hg, hf, Category.comp_id]
  · exact Iso.ext (hom_ext R fun V _ => (he V).trans (hf V).symm)

/-- The isomorphism between two reflection equation algebras respects the units. -/
theorem one_comp_iso (R' : CoendAlgebraAlong I) (e : R.X ≅ R'.X)
    (he : ∀ (V : A) [HasRightDual V], R.ι V ≫ e.hom = R'.ι V) :
    η[R.X] ≫ e.hom = η[R'.X] := by
  rw [R.one_eq, R'.one_eq, Category.assoc, Category.assoc, he]

section Closed

variable [BraidedCategory D] [MonoidalClosed D]

/-- When `Â` is braided and closed, maps out of `F ⊗ F` are determined by their restrictions
along the maps `ι_V ⊗ ι_W`. -/
theorem tensor_hom_ext {M : D} {f g : R.X ⊗ R.X ⟶ M}
    (h : ∀ (V W : A) [HasRightDual V] [HasRightDual W],
      (R.ι V ⊗ₘ R.ι W) ≫ f = (R.ι V ⊗ₘ R.ι W) ≫ g) : f = g := by
  rw [← cancel_epi (β_ R.X R.X).hom]
  apply MonoidalClosed.curry_injective
  refine hom_ext R fun W _ => ?_
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [braiding_naturality_right_assoc, braiding_naturality_right_assoc,
    cancel_epi (β_ R.X (I.obj (Wᘁ ⊗ W))).hom]
  apply MonoidalClosed.curry_injective
  refine hom_ext R fun V _ => ?_
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  congr 1
  simpa only [tensorHom_def', Category.assoc] using h W V

/-- When `Â` is braided and closed, the isomorphism between two reflection equation algebras
respects the products: the reflection equation algebra is unique up to a unique isomorphism of
algebras, and its product is determined by the formula on the maps `ι_V`. -/
theorem mul_comp_iso (R' : CoendAlgebraAlong I) (e : R.X ≅ R'.X)
    (he : ∀ (V : A) [HasRightDual V], R.ι V ≫ e.hom = R'.ι V) :
    μ[R.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[R'.X] := by
  refine tensor_hom_ext R fun V W _ _ => ?_
  have h := @he (V ⊗ W) hasRightDualTensor
  rw [tensorHom_comp_tensorHom_assoc, he, he, R'.mul_ι, ← Category.assoc, R.mul_ι]
  erw [Category.assoc, Category.assoc, h]

end Closed

end General

section Unique

universe w

variable {k : Type w} [Field k]
  {A : Type (w + 1)} [Category.{w} A] [EssentiallySmall.{w} A] [Preadditive A] [Linear k A]
  [Limits.HasFiniteColimits A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RightRigidCategory A]
  {D : Type (w + 1)} [Category.{w} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] [I.Additive] [I.Linear k] {hI : PrTensor.IsIndCompletion I}
  {hD : PrTensor.IsTensorCategory k D}

/-- A reflection equation algebra is determined up to a unique isomorphism that respects the
maps `ι_V`, and this isomorphism respects the units. -/
theorem reflectionEquationAlgebra_existsUnique_iso
    (R R' : ReflectionEquationAlgebra k I hI hD) :
    ∃! e : R.X ≅ R'.X, ∀ (V : A) [HasRightDual V], R.ι V ≫ e.hom = R'.ι V :=
  existsUnique_iso R.toCoendAlgebraAlong R'.toCoendAlgebraAlong

/-- Two maps out of a reflection equation algebra agree when they agree on every `ι_V`. -/
theorem reflectionEquationAlgebra_hom_ext (R : ReflectionEquationAlgebra k I hI hD) {M : D}
    {f g : R.X ⟶ M} (h : ∀ (V : A) [HasRightDual V], R.ι V ≫ f = R.ι V ≫ g) : f = g :=
  hom_ext R.toCoendAlgebraAlong h

/-- A functor of `Â` that preserves small colimits keeps the maps `ι_V` jointly epimorphic. -/
theorem map_hom_ext (R : ReflectionEquationAlgebra k I hI hD) (F : D ⥤ D)
    [Limits.PreservesColimitsOfSize.{w, w} F] {M : D} {f g : F.obj R.X ⟶ M}
    (h : ∀ (V : A) [HasRightDual V], F.map (R.ι V) ≫ f = F.map (R.ι V) ≫ g) : f = g := by
  obtain ⟨κ, _, _⟩ := hD.1.exists_cardinal
  have : Limits.HasColimitsOfSize.{w, w} D := inferInstance
  let s : SmallModel.{w} A → A := fun j => (equivSmallModel.{w} A).inverse.obj j
  let J : SmallModel.{w} A → D := fun j => I.obj ((s j)ᘁ ⊗ s j)
  let p : ∐ J ⟶ R.X := Limits.Sigma.desc fun j => R.ι (s j)
  have : Epi p := ⟨fun u v huv => by
    refine reflectionEquationAlgebra_hom_ext R fun V _ => ?_
    let e : V ≅ s ((equivSmallModel.{w} A).functor.obj V) :=
      (equivSmallModel.{w} A).unitIso.app V
    have h1 : R.ι (s ((equivSmallModel.{w} A).functor.obj V)) ≫ u =
        R.ι (s ((equivSmallModel.{w} A).functor.obj V)) ≫ v := by
      have := congrArg (Limits.Sigma.ι J ((equivSmallModel.{w} A).functor.obj V) ≫ ·) huv
      simpa [p] using this
    have h2 := R.dinatural V (s ((equivSmallModel.{w} A).functor.obj V)) e.hom
    have : IsIso (rightAdjointMate e.hom) :=
      ⟨rightAdjointMate e.inv, by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]⟩
    rw [← cancel_epi (I.map (rightAdjointMate e.hom ▷ V)), ← Category.assoc, ← Category.assoc, h2,
      Category.assoc, Category.assoc, h1]⟩
  rw [← cancel_epi (F.map p)]
  refine (Limits.isColimitOfPreserves F (Limits.coproductIsCoproduct J)).hom_ext fun j => ?_
  obtain ⟨j⟩ := j
  change F.map (Limits.Sigma.ι J j) ≫ F.map p ≫ f = F.map (Limits.Sigma.ι J j) ≫ F.map p ≫ g
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Limits.Sigma.ι_desc]
  exact h (s j)

/-- The tensor product of `Â` being cocontinuous, maps out of `F_A ⊗ F_A` are determined by
their restrictions along the maps `ι_V ⊗ ι_W`. -/
theorem reflectionEquationAlgebra_tensor_hom_ext (R : ReflectionEquationAlgebra k I hI hD)
    {M : D} {f g : R.X ⊗ R.X ⟶ M}
    (h : ∀ (V W : A) [HasRightDual V] [HasRightDual W],
      (R.ι V ⊗ₘ R.ι W) ≫ f = (R.ι V ⊗ₘ R.ι W) ≫ g) : f = g := by
  have : Limits.PreservesColimitsOfSize.{w, w} (tensorRight R.X) := (hD.2.2 R.X).2.2
  refine map_hom_ext R (tensorRight R.X) fun V _ => ?_
  have : Limits.PreservesColimitsOfSize.{w, w} (tensorLeft (I.obj (Vᘁ ⊗ V))) :=
    (hD.2.1 _).2.2
  refine map_hom_ext R (tensorLeft (I.obj (Vᘁ ⊗ V))) fun W _ => ?_
  change _ ◁ R.ι W ≫ R.ι V ▷ R.X ≫ f = _ ◁ R.ι W ≫ R.ι V ▷ R.X ≫ g
  simpa only [tensorHom_def', Category.assoc] using h V W

/-- The reflection equation algebra is unique up to a unique isomorphism of algebras: the
isomorphism which respects the maps `ι_V` respects the products, so the formula on the `ι_V`
determines the product. -/
theorem reflectionEquationAlgebra_mul_comp_iso (R R' : ReflectionEquationAlgebra k I hI hD)
    (e : R.X ≅ R'.X) (he : ∀ (V : A) [HasRightDual V], R.ι V ≫ e.hom = R'.ι V) :
    μ[R.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[R'.X] := by
  refine reflectionEquationAlgebra_tensor_hom_ext R fun V W _ _ => ?_
  have h := @he (V ⊗ W) hasRightDualTensor
  rw [tensorHom_comp_tensorHom_assoc, he, he, R'.mul_ι, ← Category.assoc, R.mul_ι]
  erw [Category.assoc, Category.assoc, h]

end Unique

section CoendAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [∀ Y : C, (tensorLeft Y).IsLeftAdjoint]

/-- For the identity functor of a closed braided category `C` the algebras on the coend along it
are the coend algebras of `C`: there the pairs `ι_V ⊗ ι_W` are jointly epimorphic. -/
def equivCoendAlgebra : CoendAlgebraAlong (𝟭 C) ≃ CoendAlgebra C where
  toFun R :=
    { X := R.X
      ι := fun V _ => R.ι V
      universal := R.universal
      dinatural := R.dinatural
      mul := μ[R.X]
      tensor_ext := fun {_ _ _} h =>
        tensor_ext_of_universal (fun V _ => R.ι V) R.universal R.dinatural h
      mul_ι := fun V W _ _ => (R.mul_ι V W).trans (Category.id_comp _)
      one := η[R.X]
      one_eq := R.one_eq.trans (Category.id_comp _)
      one_mul := MonObj.one_mul R.X
      mul_one := MonObj.mul_one R.X
      mul_assoc := MonObj.mul_assoc R.X }
  invFun F :=
    { X := F.X
      mon := { one := F.one, mul := F.mul, one_mul := F.one_mul, mul_one := F.mul_one,
               mul_assoc := F.mul_assoc }
      ι := fun V _ => F.ι V
      universal := F.universal
      dinatural := F.dinatural
      mul_ι := fun V W _ _ => (F.mul_ι V W).trans (Category.id_comp _).symm
      one_eq := F.one_eq.trans (Category.id_comp _).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coend algebra of an algebra on the coend along the identity of `C` has the same object,
coend maps, product and unit. -/
theorem equivCoendAlgebra_apply (R : CoendAlgebraAlong (𝟭 C)) :
    (equivCoendAlgebra R).X = R.X ∧ (equivCoendAlgebra R).mul = μ[R.X] ∧
      (equivCoendAlgebra R).one = η[R.X] ∧
      ∀ (V : C) [HasRightDual V], (equivCoendAlgebra R).ι V = R.ι V :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A closed braided category has an algebra on the coend along its identity exactly when it has
a coend algebra. -/
theorem nonempty_iff_nonempty_coendAlgebra :
    Nonempty (CoendAlgebraAlong (𝟭 C)) ↔ Nonempty (CoendAlgebra C) :=
  equivCoendAlgebra.nonempty_congr

end CoendAlgebra

section FGModuleCat

variable (k : Type u) [Field k]

variable {k} in
/-- Maps from `X ⊗ V` to a vector space, for `X` and `V` of finite dimension, are determined
by their restrictions along the maps `X ⊗ 𝟙 ⟶ X ⊗ V` given by the vectors of `V`. -/
theorem hom_ext_whiskerLeft {X V : FGModuleCat.{u} k} {M : ModuleCat.{u} k}
    (u₁ u₂ : (ModuleCat.isFG k).ι.obj (X ⊗ V) ⟶ M)
    (h : ∀ f : 𝟙_ (FGModuleCat k) ⟶ V,
      (ModuleCat.isFG k).ι.map (X ◁ f) ≫ u₁ = (ModuleCat.isFG k).ι.map (X ◁ f) ≫ u₂) :
    u₁ = u₂ := by
  ext : 1
  apply TensorProduct.ext'
  intro a v
  have h1 := congrArg (fun φ => φ.hom (a ⊗ₜ (1 : k)))
    (h (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))))
  simp only [ObjectProperty.homMk, ObjectProperty.ι_map,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at h1
  exact h1

/-- The reflection equation algebra of the finite-dimensional vector spaces in all
vector spaces: the unit object `k`, with the evaluations `ε_V : V* ⊗ V ⟶ k` as coend maps and
the product and unit of `k`. -/
noncomputable def vecAlgebra : CoendAlgebraAlong (ModuleCat.isFG k).ι where
  toMon := Mon.trivial (ModuleCat.{u} k)
  ι V _ := (ModuleCat.isFG k).ι.map (ε_ V (Vᘁ))
  dinatural V W _ _ f :=
    ((ModuleCat.isFG k).ι.map_comp _ _).symm.trans
      ((congrArg (ModuleCat.isFG k).ι.map (rightAdjointMate_comp_evaluation f)).trans
        ((ModuleCat.isFG k).ι.map_comp _ _))
  universal M g hg := by
    let _ : HasRightDual (𝟙_ (FGModuleCat.{u} k)) := hasRightDualUnit
    let h : (ModuleCat.isFG k).ι.obj (𝟙_ (FGModuleCat.{u} k)) ⟶ M :=
      (ModuleCat.isFG k).ι.map (ρ_ (𝟙_ (FGModuleCat.{u} k))).inv ≫ g (𝟙_ _)
    refine ⟨h, fun V _ => ?_, fun h' hh' => ?_⟩
    · refine hom_ext_whiskerLeft _ _ fun f => ?_
      rw [← hg _ _ f]
      change (ModuleCat.isFG k).ι.map
        ((Vᘁ : FGModuleCat.{u} k) ◁ f ≫ ε_ V (Vᘁ) ≫ (ρ_ _).inv) ≫ g (𝟙_ _) = _
      rw [← rightAdjointMate_comp_evaluation_assoc f]
      change (ModuleCat.isFG k).ι.map (_ ≫ (ρ_ _).hom ≫ (ρ_ _).inv) ≫ _ = _
      rw [Iso.hom_inv_id, Category.comp_id]
    · have key : ∀ p : (ModuleCat.isFG k).ι.obj (𝟙_ (FGModuleCat.{u} k)) ⟶ M,
          (ModuleCat.isFG k).ι.map (ρ_ (𝟙_ (FGModuleCat.{u} k))).hom ≫ p = g (𝟙_ _) →
            p = h := fun p hp => by
        change p = (ModuleCat.isFG k).ι.map (ρ_ (𝟙_ (FGModuleCat.{u} k))).inv ≫ g (𝟙_ _)
        rw [← hp, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      exact key h' (hh' (𝟙_ _))
  mul_ι V W _ _ :=
    (congrArg (ModuleCat.isFG k).ι.map (rightEvaluation_mul V W)).trans
      (Category.id_comp _).symm
  one_eq := by
    change 𝟙 _ = 𝟙 _ ≫
      (ModuleCat.isFG k).ι.map ((λ_ (𝟙_ (FGModuleCat.{u} k))).inv ≫ (ρ_ _).hom)
    rw [Category.id_comp, ← unitors_equal, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The finite-dimensional vector spaces have a reflection equation algebra in the category of
all vector spaces: the field `k` with its product and unit, whose coend maps are the
evaluations `ε_V : V* ⊗ V ⟶ k`. -/
theorem exists_vec :
    ∃ R : CoendAlgebraAlong (ModuleCat.isFG k).ι,
      R.toMon = Mon.trivial (ModuleCat.{u} k) ∧
      ∃ h : R.X = 𝟙_ (ModuleCat.{u} k), ∀ (V : FGModuleCat.{u} k) [HasRightDual V],
        R.ι V ≫ eqToHom h = (ModuleCat.isFG k).ι.map (ε_ V (Vᘁ)) :=
  ⟨vecAlgebra k, rfl, rfl, fun _ _ => Category.comp_id _⟩

/-- For the finite-dimensional vector spaces in all vector spaces the unit `𝟙 ⟶ F` of every
reflection equation algebra is an isomorphism: `F = k`. -/
theorem isIso_one (R : CoendAlgebraAlong (ModuleCat.isFG k).ι) : IsIso η[R.X] := by
  obtain ⟨e, he, -⟩ := existsUnique_iso (vecAlgebra k) R
  have h := one_comp_iso (vecAlgebra k) R e he
  have h1 : IsIso η[(vecAlgebra k).X] := inferInstanceAs (IsIso (𝟙 (𝟙_ (ModuleCat.{u} k))))
  rw [← h]
  infer_instance

/-- The zero space is not a reflection equation algebra of the rational vector spaces of finite
dimension in all rational vector spaces. -/
theorem not_isZero_X (R : CoendAlgebraAlong (ModuleCat.isFG.{0} ℚ).ι) :
    ¬ Limits.IsZero R.X := by
  intro hz
  have := isIso_one ℚ R
  have h0 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← IsIso.hom_inv_id η[R.X], hz.eq_of_src (inv η[R.X]) 0, Limits.comp_zero]
  have h1 := congrArg
    (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => φ.hom (1 : ℚ)) h0
  exact one_ne_zero (α := ℚ) h1

/-- The hypotheses of the reflection equation algebra hold for the finite-dimensional vector
spaces: all vector spaces are their ind-completion, with a cocontinuous tensor product. -/
theorem isIndCompletion_isFG :
    PrTensor.IsIndCompletion (ModuleCat.isFG.{u} k).ι ∧
      PrTensor.IsTensorCategory k (ModuleCat.{u} k) :=
  ⟨PrTensor.isIndCompletion_forget₂_fgModuleCat k, PrTensor.moduleCat_isTensorCategory k⟩

/-- The reflection equation algebra of the finite-dimensional vector spaces exists: it is the
field `k`, with its product and unit and the evaluations as coend maps. -/
theorem exists_reflectionEquationAlgebra_vec :
    ∃ R : ReflectionEquationAlgebra k (ModuleCat.isFG k).ι (isIndCompletion_isFG k).1
        (isIndCompletion_isFG k).2,
      R.toMon = Mon.trivial (ModuleCat.{u} k) ∧
      ∃ h : R.X = 𝟙_ (ModuleCat.{u} k), ∀ (V : FGModuleCat.{u} k) [HasRightDual V],
        R.ι V ≫ eqToHom h = (ModuleCat.isFG k).ι.map (ε_ V (Vᘁ)) :=
  ⟨⟨vecAlgebra k⟩, rfl, rfl, fun _ _ => Category.comp_id _⟩

/-- The unit `𝟙 ⟶ F_A` is an isomorphism for every reflection equation algebra of the
finite-dimensional vector spaces. -/
theorem isIso_one_reflectionEquationAlgebra
    (R : ReflectionEquationAlgebra k (ModuleCat.isFG k).ι (isIndCompletion_isFG k).1
      (isIndCompletion_isFG k).2) : IsIso η[R.X] :=
  isIso_one k R.toCoendAlgebraAlong

/-- The zero space is not the reflection equation algebra of the rational vector spaces of
finite dimension. -/
theorem reflectionEquationAlgebra_not_isZero_X
    (R : ReflectionEquationAlgebra ℚ (ModuleCat.isFG.{0} ℚ).ι (isIndCompletion_isFG ℚ).1
      (isIndCompletion_isFG ℚ).2) : ¬ Limits.IsZero R.X :=
  not_isZero_X R.toCoendAlgebraAlong

/-- The finite-dimensional vector spaces are not their own ind-completion, so the coend in
them is not asked for. -/
theorem not_isIndCompletion_id : ¬ PrTensor.IsIndCompletion (𝟭 (FGModuleCat.{u} k)) :=
  PrTensor.not_isIndCompletion_id_fgModuleCat k

end FGModuleCat

section FiniteGroup

open CoendAlgebraLemmas

variable (k : Type) [Field k] (G : Type) [Group G] [Finite G]

/-- The functions on a finite group `G`, with conjugation and the pointwise product, as
the algebra on the coend of the representations of finite dimension in all representations. -/
def groupAlgebraOfFunctions : CoendAlgebraAlong (fdInclusion k G) where
  toMon := functionMon k G
  ι V _ := coefficient V
  dinatural V W _ _ f := coefficient_dinatural V W f
  universal M g hg := by
    classical
    have := Fintype.ofFinite G
    let R := regularRep k G
    let e₁ : R.V.obj := (Pi.single 1 1 : G → k)
    let φ : (G → k) →ₗ[k] Module.Dual k (G → k) := dotProductBilin k k
    choose ξ hξ using fun f : G → k => evaluation_nondegenerate R (φ f)
    have hadd : ∀ f₁ f₂, ξ (f₁ + f₂) = ξ f₁ + ξ f₂ := fun f₁ f₂ =>
      ((hξ _).2 _ fun b => by
        rw [TensorProduct.add_tmul, map_add, map_add]
        exact congrArg₂ (· + ·) ((hξ f₁).1 b) ((hξ f₂).1 b)).symm
    have hsmul : ∀ (c : k) f, ξ (c • f) = c • ξ f := fun c f =>
      ((hξ _).2 _ fun b => by
        rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        exact congrArg (c • ·) ((hξ f).1 b)).symm
    let h₀ : (G → k) →ₗ[k] M.V :=
      { toFun := fun f => (g R).hom.hom (ξ f ⊗ₜ[k] e₁)
        map_add' := fun f₁ f₂ => by
          rw [hadd]
          exact (congrArg _ (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)
        map_smul' := fun c f => by
          rw [hsmul]
          exact (congrArg _ (TensorProduct.smul_tmul' c _ _).symm).trans (map_smul _ _ _) }
    have he₁ : ∀ x : G, (R.ρ x e₁ : G → k) = Pi.single x 1 := fun x => funext fun y => by
      change (Pi.single 1 1 : G → k) (x⁻¹ * y) = _
      simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
    have hcoef : ∀ f, (coefficient R).hom.hom (ξ f ⊗ₜ[k] e₁) = f := fun f => funext fun x => by
      rw [coefficient_apply, (hξ f).1, he₁]
      change f ⬝ᵥ Pi.single x 1 = f x
      simp
    have key : ∀ (V : FDRep k G) [HasRightDual V] (ζ : (Vᘁ : FDRep k G).V.obj) (v : V.V.obj),
        (g V).hom.hom (ζ ⊗ₜ[k] v) = h₀ ((coefficient V).hom.hom (ζ ⊗ₜ[k] v)) := by
      intro V _ ζ v
      let m₀ : (G → k) →ₗ[k] V.V.obj :=
        ∑ x : G, (LinearMap.proj x).smulRight (V.ρ x v)
      have hm₀ : ∀ b, m₀ b = ∑ x, b x • V.ρ x v := fun b => by simp [m₀]
      let m : R ⟶ V :=
        ⟨ObjectProperty.homMk (ModuleCat.ofHom m₀), fun y => ObjectProperty.hom_ext _
          (ModuleCat.hom_ext (LinearMap.ext fun b => by
            change m₀ (fun x => b (y⁻¹ * x)) = V.ρ y (m₀ b)
            rw [hm₀, show m₀ b = _ from hm₀ b, map_sum]
            refine (Equiv.sum_comp (Equiv.mulLeft y) _).symm.trans
              (Finset.sum_congr rfl fun x _ => ?_)
            rw [map_smul, Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
            rfl))⟩
      have hm : m₀ (Pi.single 1 1) = v := by
        rw [hm₀]
        simp [Pi.single_apply, ite_smul]
      have hζ : (rightAdjointMate m).hom.hom.hom ζ =
          ξ ((coefficient V).hom.hom (ζ ⊗ₜ[k] v)) := (hξ _).2 _ fun b => by
        have h1 := congrArg (fun ψ => ψ.hom.hom.hom (ζ ⊗ₜ[k] b))
          (rightAdjointMate_comp_evaluation m)
        refine h1.trans ?_
        change (ε_ V (Vᘁ)).hom.hom.hom (ζ ⊗ₜ[k] m₀ b) = _
        rw [show m₀ b = _ from hm₀ b, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [TensorProduct.tmul_smul, map_smul]
        exact mul_comm _ _
      have h2 := congrArg (fun ψ => ψ.hom.hom (ζ ⊗ₜ[k] e₁)) (hg R V m)
      change (g R).hom.hom ((rightAdjointMate m).hom.hom.hom ζ ⊗ₜ[k] e₁) =
        (g V).hom.hom (ζ ⊗ₜ[k] m₀ (Pi.single 1 1)) at h2
      rw [hm, hζ] at h2
      exact h2.symm
    let h : functionRep k G ⟶ M :=
      ⟨ModuleCat.ofHom h₀, fun y => ModuleCat.hom_ext (LinearMap.ext fun f => by
        have h1 := congrArg (fun ψ => ψ.hom (ξ f ⊗ₜ[k] e₁)) ((g R).comm y)
        have h2 := congrArg (fun ψ => ψ.hom (ξ f ⊗ₜ[k] e₁)) ((coefficient R).comm y)
        refine Eq.trans ?_ (h1.trans (congrArg (M.ρ y).hom rfl))
        refine Eq.trans ?_ (key R _ _).symm
        refine congrArg h₀ (Eq.trans ?_ h2.symm)
        exact congrArg ((functionRep k G).ρ y).hom (hcoef f).symm)⟩
    refine ⟨h, fun V _ => Action.Hom.ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun ζ v => (key V ζ v).symm)), fun h' hh' => ?_⟩
    refine Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
    have h3 := congrArg (fun ψ => ψ.hom.hom (ξ f ⊗ₜ[k] e₁)) (hh' R)
    refine Eq.trans ?_ h3
    exact (congrArg h'.hom.hom (hcoef f)).symm
  mul_ι V W _ _ := Action.Hom.ext (ModuleCat.hom_ext
    (TensorProduct.ext_fourfold' fun ξ v ψ w => funext fun x =>
      congrArg (fun φ => φ.hom.hom.hom ((ξ ⊗ₜ[k] V.ρ x v) ⊗ₜ[k] (ψ ⊗ₜ[k] W.ρ x w)))
        (rightEvaluation_mul V W)))
  one_eq := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => by
    change (1 : k) • (1 : G → k) x = _
    rw [one_smul]
    exact (one_mul (1 : k)).symm)))

local instance : EssentiallySmall.{0} (FDRep k G) := essentiallySmall_fdRep k G

omit [Finite G] in
/-- All representations of `G` form a tensor category. -/
theorem isTensorCategory_action : PrTensor.IsTensorCategory k (Action (ModuleCat.{0} k) G) :=
  (PrTensor.isTensorCategory_iff_isPrTensor k _).2 (PrTensorLemmas.isPrTensor_action k G)

/-- For every finite group `G` and field `k` the representations of finite dimension have a
reflection equation algebra: the functions `G → k` with conjugation and the pointwise product,
the maps `ι_V` being the matrix coefficients `ξ ⊗ v ↦ (x ↦ ξ (x v))`. -/
theorem exists_reflectionEquationAlgebra_finiteGroup :
    ∃ R : ReflectionEquationAlgebra k (fdInclusion k G) isIndCompletion_fdInclusion
        (isTensorCategory_action k G),
      R.toMon = functionMon k G ∧
      ∃ h : R.X = functionRep k G, ∀ (V : FDRep k G) [HasRightDual V],
        R.ι V ≫ eqToHom h = coefficient V :=
  ⟨⟨groupAlgebraOfFunctions k G⟩, rfl, rfl, fun _ _ => Category.comp_id _⟩

/-- Every reflection equation algebra of the representations of a finite group is isomorphic, as
an algebra and compatibly with the maps `ι_V`, to the functions on the group. -/
theorem exists_iso_reflectionEquationAlgebra_finiteGroup
    (R : ReflectionEquationAlgebra k (fdInclusion k G) isIndCompletion_fdInclusion
      (isTensorCategory_action k G)) :
    ∃ e : functionRep k G ≅ R.X,
      (∀ (V : FDRep k G) [HasRightDual V], coefficient V ≫ e.hom = R.ι V) ∧
      η[(functionMon k G).X] ≫ e.hom = η[R.X] ∧
      μ[(functionMon k G).X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[R.X] := by
  obtain ⟨e, he, -⟩ := existsUnique_iso (groupAlgebraOfFunctions k G) R.toCoendAlgebraAlong
  exact ⟨e, he, one_comp_iso (groupAlgebraOfFunctions k G) R.toCoendAlgebraAlong e he,
    reflectionEquationAlgebra_mul_comp_iso (hI := isIndCompletion_fdInclusion)
      (hD := isTensorCategory_action k G) ⟨groupAlgebraOfFunctions k G⟩ R e he⟩

/-- The reflection equation algebra of the representations of a finite group has the dimension
of the order of the group, so it is not the unit object for a group with more than one element. -/
theorem finrank_reflectionEquationAlgebra_finiteGroup
    (R : ReflectionEquationAlgebra k (fdInclusion k G) isIndCompletion_fdInclusion
      (isTensorCategory_action k G)) :
    Module.finrank k R.X.V = Nat.card G := by
  obtain ⟨e, -, -⟩ := existsUnique_iso (groupAlgebraOfFunctions k G) R.toCoendAlgebraAlong
  have := Fintype.ofFinite G
  exact ((Action.forget _ _).mapIso e).toLinearEquiv.finrank_eq.symm.trans
    ((Module.finrank_fintype_fun_eq_card k).trans Fintype.card_eq_nat_card)

omit [Finite G] in
/-- For a group element that is not central, conjugation moves a function in the reflection
equation algebra: the algebra is not a trivial representation. -/
theorem functionRep_ρ_single [DecidableEq G] (g x : G) :
    ((functionRep k G).ρ g).hom (Pi.single x 1) = Pi.single (g * x * g⁻¹) 1 := by
  funext y
  change (Pi.single x 1 : G → k) (g⁻¹ * y * g) = _
  simp only [Pi.single_apply]
  exact if_congr ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩ rfl rfl

end FiniteGroup

section CrossedSets

open CategoryTheory.CrossedRel

variable (G : Type) [Group G]

/-- The coend algebra of the crossed sets of a group `G` in themselves:
the pairs `(s, c)` of elements of `G`, under conjugation and with the degree `s⁻¹ c s c⁻¹`. -/
def crossedAlgebra : CoendAlgebraAlong (𝟭 (CrossedRel G)) where
  X := coend G
  mon := { one := coendOne, mul := coendMul, one_mul := coendOne_mul, mul_one := coendMul_one,
           mul_assoc := coendMul_assoc }
  ι V _ := coendι V
  dinatural V W _ _ f := coendι_dinatural V W f
  universal _ g hg := ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
    fun h' hh => coendDesc_unique g hg h' hh⟩
  mul_ι V W _ _ := (coendι_mul V W).trans (Category.id_comp _).symm
  one_eq := coendOne_eq.trans (Category.id_comp _).symm

/-- The crossed sets of a group `G`, with the relations that respect the action and the degree,
have a coend algebra in themselves: the pairs `(s, c)` of elements of `G` with
the coend maps, the product and the unit computed in `Canon.Lemmas.CoendAlgebra.CrossedCoend`:
`(s₁, c₁)` and `(s₂, c₂)` have a product exactly when `c₂ = c₁ γ`, with
`γ = s₁⁻¹ c₁ s₁ c₁⁻¹`, and it is `(s₁ γ s₂ γ⁻¹, c₁)`; the unit is made of the pairs `(1, c)`. -/
theorem exists_crossed :
    ∃ R : CoendAlgebraAlong (𝟭 (CrossedRel G)), ∃ h : R.X = coend G,
      (∀ (V : CrossedRel G) [HasRightDual V], R.ι V ≫ eqToHom h = coendι V) ∧
        μ[R.X] ≫ eqToHom h = (eqToHom h ⊗ₘ eqToHom h) ≫ coendMul ∧
        η[R.X] ≫ eqToHom h = coendOne :=
  ⟨crossedAlgebra G, rfl, fun _ _ => Category.comp_id _,
    (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ coendMul) (id_tensorHom_id _ _).symm)),
    Category.comp_id _⟩

/-- Every coend algebra of the crossed sets of `G` is isomorphic to the pairs
`(s, c)` by an isomorphism that respects the coend maps and the products. -/
theorem exists_iso_crossed (R : CoendAlgebraAlong (𝟭 (CrossedRel G))) :
    ∃ e : coend G ≅ R.X, (∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ e.hom = R.ι V) ∧
      coendMul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[R.X] := by
  obtain ⟨e, he, -⟩ := existsUnique_iso (crossedAlgebra G) R
  exact ⟨e, he, mul_comp_iso (crossedAlgebra G) R e he⟩

/-- No coend algebra of the crossed sets of the symmetric group `S₃` is
commutative. -/
theorem crossed_mul_ne_braiding_mul
    (R : CoendAlgebraAlong (𝟭 (CrossedRel (Equiv.Perm (Fin 3))))) :
    μ[R.X] ≠ (β_ R.X R.X).hom ≫ μ[R.X] := by
  intro h
  obtain ⟨e, -, hm⟩ := exists_iso_crossed _ R
  refine coendMul_ne_braiding_coendMul ((cancel_mono e.hom).1 ?_)
  rw [Category.assoc, hm, ← braiding_naturality_assoc, ← h]

/-- The braid in the product matters: for every coend algebra of the crossed
sets of `S₃`, and the free crossed sets `V` and `W` on points of degrees `(0 1)` and `(1 2)`,
the product of `ι_V` and `ι_W` is not `ι_{V ⊗ W}` after the braid in which `V* ⊗ V` crosses
`W*` by the inverse braiding. -/
theorem crossed_mul_ι_ne_inverse_braid
    (R : CoendAlgebraAlong (𝟭 (CrossedRel (Equiv.Perm (Fin 3)))))
    (V W : CrossedRel (Equiv.Perm (Fin 3))) (hV : V = orbit (Equiv.swap 0 1))
    (hW : W = orbit (Equiv.swap 1 2)) :
    (R.ι V ⊗ₘ R.ι W) ≫ μ[R.X] ≠
      ((α_ ((Vᘁ : CrossedRel _) ⊗ V) (Wᘁ : CrossedRel _) W).inv ≫
        (β_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V)).inv ▷ W ≫
        (α_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel _) ◁ (α_ (Vᘁ : CrossedRel _) V W).hom ≫
        (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) (V ⊗ W)).inv) ≫
      @CoendAlgebraAlong.ι _ _ _ _ _ _ _ _ _ R (V ⊗ W) hasRightDualTensor := by
  intro h
  obtain ⟨e, he, hm⟩ := exists_iso_crossed _ R
  have hV' : coendι V ≫ e.hom = R.ι V := he V
  have hW' : coendι W ≫ e.hom = R.ι W := he W
  have hVW : @coendι _ _ (V ⊗ W) hasRightDualTensor ≫ e.hom =
      @CoendAlgebraAlong.ι _ _ _ _ _ _ _ _ _ R (V ⊗ W) hasRightDualTensor :=
    @he (V ⊗ W) hasRightDualTensor
  refine coendι_mul_ne_inverse_braid V W hV hW
    ((cancel_mono e.hom).1 ?_)
  rw [Category.assoc, hm, tensorHom_comp_tensorHom_assoc, hV', hW', h]
  exact ((Category.assoc _ _ _).trans (congrArg _ hVW)).symm

end CrossedSets

end ReflectionEquationAlgebraSanity
