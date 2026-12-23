import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.MeridianWeight

/-!
# A coloured meridian

A meridian of colour `U`, framed along a strand of colour `X` and running round it with linking
number one, multiplies the value of a graph in space by the scalar by which a loop of colour `U`
acts on `X`.

## Main results

* `Canon.RibbonValue.value_withLoops_meridian`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

universe w v u

namespace Canon.RibbonValue

open Skein.RibbonLevel
open Skein.Encircled (side)
open CylinderProfile (point)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- A meridian that runs with linking number one round a strand run upwards. -/
private theorem value_withLoops_meridian_upwards (R : ClosedGraph C) (a : R.1.Strand)
    [HasScalarEnd_o k (R.1.strandColour a)] (U : C)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) {φ : E3 → E3}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point true (2 * π * t) 0)) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ i t, K.framing i t =
      fderiv ℝ φ (point true (2 * π * t) 0) (c • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    value k (withLoops R K.toFramedLink (fun _ => U) hd) =
      loopScalar k (R.1.strandColour a) U * value k R := by
  obtain ⟨R', K', hd', hK', hB, hfr, hcirc, hiso, hloops⟩ :=
    exists_meridian_bundle R a true K hK hφ hinj ho haxis hs hsc hsd hrun hcurve hc hfield hd
  obtain ⟨T, him, hcar, hB', hu, hunion⟩ := ClosedEmbeddedRibbonGraph.exists_unitFramed R' hB
  have hdT : Disjoint K'.toFramedLink.image T.1.image := him ▸ hd'
  have h1 := HandleCalculus.value_withLoops_bundle hB' hu K' hK' hfr hcirc U
    (HandleCalculus.rightPartialTrace_monodromy_of_iso (ρ_ (R.1.strandColour a)) U
      (rightPartialTrace_monodromy k (R.1.strandColour a) U)) hdT
  rw [value_eq_of_isIsotopic (k := k)
    (hiso.trans _ _ _ (isIsotopic_of_isCarriedBy_motion .refl hcar)), ← h1]
  exact value_eq_of_isIsotopic ((hloops U).trans _ _ _
    (hunion (K'.toFramedLink.toRibbonGraph fun _ => U)
      (hd'.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)
      (hdT.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)).2)

omit [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] in
/-- The flat circles of the two directions are carried onto one another by running backwards. -/
private theorem point_neg (o : Bool) (t : ℝ) :
    point o (2 * π * -t) 0 = point (!o) (2 * π * t) 0 := by
  rw [show 2 * π * -t = -(2 * π * t) by ring]
  ext i
  fin_cases i <;> cases o <;> simp [point, side]

/-- **A coloured meridian.** Beside a graph of loops, a meridian of colour `U` framed along a strand
multiplies the value by the scalar of a loop round the colour of the strand; the loop has the
colour `U` or its dual, as the meridian runs. -/
theorem value_withLoops_meridian (R : ClosedGraph C) (hE : R.1.numEdges = 0)
    (hP : R.1.numCoupons = 0) (a : R.1.Strand) [HasScalarEnd_o k (R.1.strandColour a)] (U : C)
    (o : Bool) (K : SpatialFramedLink) (hK : K.numComponents = 1) {φ : E3 → E3}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point o (2 * π * t) 0)) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ i t, K.framing i t =
      fderiv ℝ φ (point o (2 * π * t) 0) (c • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    value k (withLoops R K.toFramedLink (fun _ => U) hd) =
      loopScalar k (R.1.strandColour a) (bif o then U else Uᘁ) * value k R := by
  cases o
  · let K' := K.reverseComponents fun _ => true
    have hd' : Disjoint K'.toFramedLink.image R.1.image := by
      rw [K'.toFramedLink_image_eq]
      exact (K.toLink.image_reverseComponents_eq _).symm ▸ K.toFramedLink_image_eq ▸ hd
    refine (value_withLoops_reverse R hE hP K (fun _ => true) (fun _ => U) (fun _ => (Uᘁ : C))
      (fun _ => ⟨PivotalCategory.pivotalIso U⟩) hd hd').symm.trans ?_
    refine value_withLoops_meridian_upwards R a Uᘁ K' hK hφ hinj ho haxis hs hsc hsd hrun
      (fun i u => ?_) hc (fun i u => ?_) hd'
    · change Fin K.numComponents at i
      show (if true then K.curve i (-u) else K.curve i u) = _
      rw [if_pos rfl, hcurve, point_neg]
      rfl
    · change Fin K.numComponents at i
      show (if true then K.framing i (-u) else K.framing i u) = _
      rw [if_pos rfl, hfield, point_neg]
      rfl
  · exact value_withLoops_meridian_upwards R a U K hK hφ hinj ho haxis hs hsc hsd hrun hcurve
      hc hfield hd

end Canon.RibbonValue

end
