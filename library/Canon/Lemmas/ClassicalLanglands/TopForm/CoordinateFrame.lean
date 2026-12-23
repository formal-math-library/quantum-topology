import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Canon.Lemmas.ClassicalLanglands.TopForm.Sheaf
import Mathlib.LinearAlgebra.Determinant

/-!
# Top forms and coordinates over any base ring

On an open inside an affine open with coordinates `x₁, …, xₙ` the vector fields have the basis
`∂₁, …, ∂ₙ` dual to the coordinates, and a top form is determined by its value at this basis.

## Main results

* `ClassicalLanglands.vectorField_ext_of_coordinates`: a vector field is determined by its values
  on the coordinates.
* `ClassicalLanglands.topForm_ext_of_coordinates`: a top form is determined by its value at the
  derivations along the coordinates.
* `ClassicalLanglands.isFrame_topForm`: a top form with the value one there is a frame.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

/-- Forms of top degree agree if they agree at vectors dual to injective coordinates. -/
theorem alternating_ext_of_dual {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    {L : M →ₗ[A] Fin n → A} (hL : Function.Injective L) {e : Fin n → M}
    (he : ∀ i, L (e i) = Pi.single i 1) {f g : M [⋀^Fin n]→ₗ[A] A} (h : f e = g e) : f = g := by
  have hs : Function.Surjective L := fun a => ⟨∑ i, a i • e i, by
    simp only [map_sum, map_smul, he]
    exact (pi_eq_sum_univ' a).symm⟩
  let b : Module.Basis (Fin n) A M := .ofEquivFun (.ofBijective L ⟨hL, hs⟩)
  have hb : ⇑b = e := funext fun i => hL (by
    rw [he, Module.Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective L ⟨hL, hs⟩).apply_symm_apply _)
  rw [f.eq_smul_basis_det b, g.eq_smul_basis_det b, hb, h]

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

/-- Over any base ring the parts of different dimensions are disjoint. -/
theorem mem_dimensionLocus_unique {m : ℕ} {x : X.left} (hn : x ∈ dimensionLocus X n)
    (hm : x ∈ dimensionLocus X m) : n = m := by
  obtain ⟨(T : X.left.Opens), hT, hxT⟩ := Opens.mem_sSup.1 hn
  obtain ⟨(T' : X.left.Opens), hT', hxT'⟩ := Opens.mem_sSup.1 hm
  have : Nonempty (T ⊓ T' : X.left.Opens) := ⟨⟨x, hxT, hxT'⟩⟩
  have e : SmoothOfRelativeDimension n (T.ι ≫ X.hom) := hT
  have e' : SmoothOfRelativeDimension m (T'.ι ≫ X.hom) := hT'
  have h : SmoothOfRelativeDimension (0 + n) ((T ⊓ T').ι ≫ X.hom) := by
    rw [← X.left.homOfLE_ι inf_le_left, Category.assoc]
    infer_instance
  have h' : SmoothOfRelativeDimension (0 + m) ((T ⊓ T').ι ≫ X.hom) := by
    rw [← X.left.homOfLE_ι inf_le_right, Category.assoc]
    infer_instance
  simpa using SmoothOfRelativeDimension.unique _ h h'

variable {W : X.left.Opens} (hW : IsAffineOpen W) (c : CoordinateSystem k Γ(X.left, W) (Fin n))

include hW in
/-- Vector fields on an open inside an affine open with coordinates agree once they agree on the
coordinates. -/
theorem vectorField_ext_of_coordinates {V : X.left.Opens} (hV : V ≤ W) {θ θ' : vectorFields X V}
    (h : ∀ i, vectorFieldApply θ (restrictSections X hV (c.coord i)) =
      vectorFieldApply θ' (restrictSections X hV (c.coord i))) : θ = θ' := by
  refine Subtype.ext (Subtype.ext (funext fun V' => LinearMap.ext fun s =>
    sections_ext_nhds X fun x hx => ?_))
  obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hx⟩ (hV (V'.2 hx))
  refine ⟨_, hgV, hxg, ?_⟩
  rw [θ.1.2.1 V' ⟨_, hgV.trans V'.2⟩ hgV, θ'.1.2.1 V' ⟨_, hgV.trans V'.2⟩ hgV]
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hW.isLocalization_basicOpen g
  have hgV' : X.left.basicOpen g ≤ V := hgV.trans V'.2
  let c' := c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)
  refine Derivation.congr_fun (D1 := toDerivation (X := X) _ (restrictVectorField hgV' θ))
    (D2 := toDerivation (X := X) _ (restrictVectorField hgV' θ')) (c'.derivation_ext fun i => ?_) _
  have e (η : vectorFields X V) : vectorFieldApply (restrictVectorField hgV' η)
      (restrictSections X (X.left.basicOpen_le g) (c.coord i)) =
        restrictSections X hgV' (vectorFieldApply η (restrictSections X hV (c.coord i))) := by
    rw [restrictSections_vectorFieldApply, restrictSections_restrictSections]
  exact (e θ).trans ((congrArg _ (h i)).trans (e θ').symm)

/-- The values of a vector field on the coordinates. -/
def valuesOnCoordinates {V : X.left.Opens} (hV : V ≤ W) :
    vectorFields X V →ₗ[Γ(X.left, V)] Fin n → Γ(X.left, V) where
  toFun θ i := vectorFieldApply θ (restrictSections X hV (c.coord i))
  map_add' _ _ := rfl
  map_smul' a _ := funext fun _ => mulOn_apply_self a _

/-- The derivation along the `i`-th coordinate as a vector field on an open inside `W`. -/
def fieldAlongCoordinate {V : X.left.Opens} (hV : V ≤ W) (i : Fin n) : vectorFields X V :=
  restrictVectorField hV ((vectorFieldsEquivDerivation hW).symm (c.deriv i))

lemma valuesOnCoordinates_fieldAlongCoordinate {V : X.left.Opens} (hV : V ≤ W) (i : Fin n) :
    valuesOnCoordinates c hV (fieldAlongCoordinate hW c hV i) = Pi.single i 1 := by
  refine funext fun j => (restrictSections_vectorFieldApply hV _ _).symm.trans ?_
  rw [← vectorFieldsEquivDerivation_apply hW, LinearEquiv.apply_symm_apply, c.deriv_coord]
  obtain rfl | h := eq_or_ne i j
  · rw [if_pos rfl, map_one, Pi.single_eq_same]
  · rw [if_neg h, map_zero, Pi.single_eq_of_ne h.symm]

/-- A top form on an open inside an affine open with coordinates is determined by its value at the
derivations along the coordinates. -/
theorem topForm_ext_of_coordinates (hn : W ≤ dimensionLocus X n) {V : X.left.Opens} (hV : V ≤ W)
    {η η' : TopForm X V}
    (h : η.eval n ⟨V, le_inf le_rfl (hV.trans hn)⟩ (fieldAlongCoordinate hW c hV) =
      η'.eval n ⟨V, le_inf le_rfl (hV.trans hn)⟩ (fieldAlongCoordinate hW c hV)) : η = η' := by
  ext m V' v
  have hV' : V'.1 ≤ V := V'.2.trans inf_le_left
  obtain rfl | hm := eq_or_ne n m
  · have e (ω : TopForm X V) : ω.eval n V' (fieldAlongCoordinate hW c (hV'.trans hV)) =
        restrictSections X hV'
          (ω.eval n ⟨V, le_inf le_rfl (hV.trans hn)⟩ (fieldAlongCoordinate hW c hV)) :=
      (ω.restrict_eval (W := ⟨V, le_inf le_rfl (hV.trans hn)⟩) (W' := V') hV'
        (fieldAlongCoordinate hW c hV)).symm
    exact AlternatingMap.congr_fun (alternating_ext_of_dual (A := Γ(X.left, V'.1))
      (M := vectorFields X V'.1) (L := valuesOnCoordinates c (hV'.trans hV))
      (fun _ _ h => vectorField_ext_of_coordinates hW c (hV'.trans hV) fun i => congrFun h i)
      (valuesOnCoordinates_fieldAlongCoordinate hW c (hV'.trans hV))
      ((e η).trans ((congrArg _ h).trans (e η').symm))) v
  · exact sections_ext_nhds X fun x hx => absurd
      (mem_dimensionLocus_unique (hn (hV (hV' hx))) (V'.2 hx).2) hm

/-- **A top form with the value one at the derivations along the coordinates is a frame of the sheaf
of top forms.** -/
theorem isFrame_topForm (hn : W ≤ dimensionLocus X n) {ω : TopForm X W}
    (hω : ω.eval n ⟨W, le_inf le_rfl hn⟩ (fieldAlongCoordinate hW c le_rfl) = 1) :
    CurveBridge.IsFrame (topFormSheaf X) fun _ : Fin 1 => ω := by
  intro V hV
  let ev (η : TopForm X V) : Γ(X.left, V) :=
    η.eval n ⟨V, le_inf le_rfl (hV.trans hn)⟩ (fieldAlongCoordinate hW c hV)
  have h1 : ev (TopForm.restrict hV ω) = 1 :=
    (ω.restrict_eval (W := ⟨W, le_inf le_rfl hn⟩) (W' := ⟨V, le_inf hV (hV.trans hn)⟩) hV
      (fieldAlongCoordinate hW c le_rfl)).symm.trans ((congrArg _ hω).trans (map_one _))
  have hs (a : Γ(X.left, V)) : ev (a • TopForm.restrict hV ω) = a :=
    (eval_formSMul a (TopForm.restrict hV ω) n _ _).trans ((congrArg (_ * ·) h1).trans
      ((mul_one _).trans (restrictSections_self X V a)))
  have hf (a : Fin 1 → Γ(X.left, V)) : CurveBridge.frameMap (topFormSheaf X)
      (fun _ : Fin 1 => ω) hV a = (a 0 • TopForm.restrict hV ω : TopForm X V) :=
    Fin.sum_univ_one _
  refine ⟨fun a b h => funext fun i => ?_, fun η => ⟨fun _ => ev η, (hf _).trans
    (topForm_ext_of_coordinates hW c hn hV (hs (ev η)))⟩⟩
  rw [Subsingleton.elim i 0, ← hs (a 0), ← hs (b 0)]
  exact congrArg ev ((hf a).symm.trans (h.trans (hf b)))

end ClassicalLanglands
