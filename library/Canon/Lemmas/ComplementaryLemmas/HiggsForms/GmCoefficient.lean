import Canon.Lemmas.ComplementaryLemmas.HiggsForms.Coordinate
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmPoints

/-!
# Higgs fields for the multiplicative group

For the multiplicative group the `1`-forms with values in the Lie algebra are the `1`-forms. On a
scheme with a coordinate `x` they are the multiples of `dx`, so the coefficient scheme of Higgs
fields is the line bundle `𝒪 · dx`.

## Main definitions

* `ComplementaryLemmas.HiggsForms.gmForm`: the form `b dx`.
* `ComplementaryLemmas.HiggsForms.gmCoefficient`: the coefficient scheme `𝒪 · dx`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj AddMonObj

namespace ComplementaryLemmas

section Functions

variable {X : Scheme.{u}} {T T' : Over X}

theorem functionEquiv_comp (h : T' ⟶ T) (f : T ⟶ affineLineOver X) :
    functionEquiv T' (h ≫ f) = h.left.appTop (functionEquiv T f) := rfl

theorem functionEquiv_add (f g : T ⟶ affineLineOver X) :
    functionEquiv T (lift f g ≫ σ[affineLineOver X]) = functionEquiv T f + functionEquiv T g := by
  change functionEquiv T (lift f g ≫ (functionEquiv _).symm
    (functionEquiv _ (fst (affineLineOver X) (affineLineOver X)) +
      functionEquiv _ (snd (affineLineOver X) (affineLineOver X)))) = _
  rw [functionEquiv_comp, Equiv.apply_symm_apply, map_add, ← functionEquiv_comp,
    ← functionEquiv_comp, lift_fst, lift_snd]

theorem functionEquiv_mul (f g : T ⟶ affineLineOver X) :
    functionEquiv T (lift f g ≫ μ[affineLineOver X]) = functionEquiv T f * functionEquiv T g := by
  change functionEquiv T (lift f g ≫ (functionEquiv _).symm
    (functionEquiv _ (fst (affineLineOver X) (affineLineOver X)) *
      functionEquiv _ (snd (affineLineOver X) (affineLineOver X)))) = _
  rw [functionEquiv_comp, Equiv.apply_symm_apply, map_mul, ← functionEquiv_comp,
    ← functionEquiv_comp, lift_fst, lift_snd]

end Functions

namespace HiggsForms

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {x : Γ(X, ⊤)}
  {T T' : Over X}

section Form

variable (hx : IsCoordinate p x)
include hx

theorem isUnit_nearFunction (b : Γ(T.left, ⊤)) : IsUnit (nearFunction p x 1 b) := by
  rw [nearFunction, map_one]
  refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
  rw [mul_pow, pow_two ((snd T (nearPoints p)).left.appTop (dx p x)), hx.snd_dx_mul_self, mul_zero]

/-- The `1`-form `b dx` on `T`, as a form with values in the Lie algebra of the multiplicative
group. -/
def gmForm (b : Γ(T.left, ⊤)) : T ⊗ nearPoints p ⟶ gmOver p :=
  (exists_unitOf_eq (isUnit_nearFunction hx b)).choose

theorem unitOf_gmForm (b : Γ(T.left, ⊤)) : unitOf (gmForm hx b) = nearFunction p x 1 b :=
  (exists_unitOf_eq (isUnit_nearFunction hx b)).choose_spec

theorem unitOf_lift_gmForm (g : T' ⟶ T) (e : T' ⟶ nearPoints p) (b : Γ(T.left, ⊤)) :
    unitOf (lift g e ≫ gmForm hx b) = 1 + g.left.appTop b * e.left.appTop (dx p x) := by
  rw [unitOf_comp, unitOf_gmForm, appTop_lift_nearFunction, map_one]

theorem gmForm_mem (b : Γ(T.left, ⊤)) : gmForm hx b ∈ lieForms p (gmOver p) T := by
  intro e he
  apply unitOf_injective
  rw [unitOf_lift_gmForm, appTop_dx_eq_zero e he, mul_zero, add_zero, unitOf_one]

variable (T) in
theorem bijective_gmForm : Function.Bijective
    fun b => (⟨gmForm hx b, gmForm_mem hx b⟩ : lieForms p (gmOver p) T) := by
  refine ⟨fun b c h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · have h1 := congrArg (fun y => unitOf y.1) h
    simp only [unitOf_gmForm] at h1
    exact congrArg Prod.snd ((hx.bijective_nearFunction T).1 (a₁ := (1, b)) (a₂ := (1, c)) h1)
  · obtain ⟨⟨a, b⟩, hab⟩ := (hx.bijective_nearFunction T).2 (unitOf y)
    have := hx.isAffine
    obtain ⟨e, he⟩ := exists_diagonalPoint p T
    have h1 := congrArg unitOf (hy e he)
    rw [unitOf_comp, ← hab, appTop_lift_nearFunction, appTop_dx_eq_zero e he, mul_zero, add_zero,
      unitOf_one] at h1
    subst h1
    exact ⟨b, Subtype.ext (unitOf_injective ((unitOf_gmForm hx b).trans hab))⟩

theorem gmForm_add (b c : Γ(T.left, ⊤)) : gmForm hx (b + c) = gmForm hx b * gmForm hx c := by
  apply unitOf_injective
  rw [unitOf_mul, unitOf_gmForm, unitOf_gmForm, unitOf_gmForm, nearFunction, nearFunction,
    nearFunction, map_one, map_add]
  linear_combination -((fst T (nearPoints p)).left.appTop b *
    (fst T (nearPoints p)).left.appTop c) * hx.snd_dx_mul_self (T := T)

theorem whiskerRight_gmForm (h : T' ⟶ T) (b : Γ(T.left, ⊤)) :
    h ▷ nearPoints p ≫ gmForm hx b = gmForm hx (h.left.appTop b) := by
  apply unitOf_injective
  have e : h ▷ nearPoints p = lift (fst T' (nearPoints p) ≫ h) (snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e, unitOf_lift_gmForm, unitOf_gmForm, nearFunction, map_one, Over.comp_left,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem lift_scaling_gmForm {l : Γ(T.left, ⊤)} {m : T ⊗ nearPoints p ⟶ nearPoints p}
    (hm : IsScaling p l m) (b : Γ(T.left, ⊤)) :
    lift (fst T (nearPoints p)) m ≫ gmForm hx b = gmForm hx (l * b) := by
  apply unitOf_injective
  rw [unitOf_lift_gmForm, unitOf_gmForm, nearFunction, map_one, appTop_dx_of_isScaling hm, map_mul]
  ring

end Form

/-- The trivial action of a monoid object. -/
abbrev trivialAction {C : Type*} [Category C] [CartesianMonoidalCategory C] (M A : C) [MonObj M] :
    ModObj M A where
  smul := snd M A
  one_smul := by simp [leftUnitor_hom]
  mul_smul := by
    change μ ▷ A ≫ snd M A = (α_ M M A).hom ≫ M ◁ snd M A ≫ snd M A
    simp

/-- The coefficient scheme of Higgs fields for the multiplicative group on a scheme with a
coordinate: the line bundle `𝒪 · dx`, with the trivial adjoint action. -/
def gmCoefficient (hx : IsCoordinate p x) : HiggsCoefficient p (gmOver p) where
  tot := affineLineOver X
  modObj := trivialAction _ _
  scalarAction := ModObj.regular _
  smul_add := by
    change gmOver p ◁ σ[affineLineOver X] ≫ snd _ _ = lift (gmOver p ◁ fst _ _ ≫
      snd _ _) (gmOver p ◁ snd _ _ ≫ snd _ _) ≫ σ[affineLineOver X]
    simp
  smul_zero := by
    change gmOver p ◁ ζ[affineLineOver X] ≫ snd _ _ = toUnit _ ≫ ζ[affineLineOver X]
    rw [whiskerLeft_snd]
    exact congrArg (· ≫ ζ[affineLineOver X]) (toUnit_unique _ _)
  scalar_smul_add := by
    have e {Y Z : Over X} (h : Y ⟶ Z) : affineLineOver X ◁ h = lift (fst _ _) (snd _ _ ≫ h) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    change affineLineOver X ◁ σ[affineLineOver X] ≫ μ[affineLineOver X] =
      lift (affineLineOver X ◁ fst _ _ ≫ μ[affineLineOver X])
        (affineLineOver X ◁ snd _ _ ≫ μ[affineLineOver X]) ≫ σ[affineLineOver X]
    have h : snd (affineLineOver X) (affineLineOver X ⊗ affineLineOver X) ≫ σ[affineLineOver X] =
        lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ σ[affineLineOver X] := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    apply (functionEquiv _).injective
    rw [e, e, e, h, functionEquiv_add, functionEquiv_mul, functionEquiv_mul, functionEquiv_mul,
      functionEquiv_add, mul_add]
  scalar_smul_comm := by
    change gmOver p ◁ μ[affineLineOver X] ≫ snd _ _ =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ snd _ _) ≫ μ[affineLineOver X]
    rw [whiskerLeft_snd, lift_snd, ← comp_lift, lift_fst_snd, Category.comp_id]
  add_smul := by
    change σ[affineLineOver X] ▷ affineLineOver X ≫ μ[affineLineOver X] =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ μ[affineLineOver X])
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ μ[affineLineOver X]) ≫ σ[affineLineOver X]
    have h : σ[affineLineOver X] ▷ affineLineOver X =
        lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ σ[affineLineOver X]) (snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [whiskerRight_fst, lift_fst, ← comp_lift, lift_fst_snd, Category.comp_id])
        (by rw [whiskerRight_snd, lift_snd])
    apply (functionEquiv _).injective
    rw [h, functionEquiv_mul, functionEquiv_add, functionEquiv_add, functionEquiv_mul,
      functionEquiv_mul, add_mul]
  form T := (functionEquiv T).trans (Equiv.ofBijective _ (bijective_gmForm T hx))
  form_comp h θ := (whiskerRight_gmForm hx h (functionEquiv _ θ)).symm
  form_add θ θ' := Subtype.ext ((congrArg (gmForm hx) (functionEquiv_add θ θ')).trans
    (gmForm_add hx _ _))
  form_smul {T} g θ := by
    rw [gmOver_mul_comm, inv_mul_cancel_left]
    exact congrArg (fun θ => gmForm hx (functionEquiv T θ)) (lift_snd g θ)
  form_scalar l θ m hm := (congrArg (gmForm hx) (functionEquiv_mul l θ)).trans
    (lift_scaling_gmForm hx hm _).symm

end HiggsForms

end ComplementaryLemmas
