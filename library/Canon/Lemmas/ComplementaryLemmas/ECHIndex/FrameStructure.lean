/-
The complex structure on the contact planes that a frame gives.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.PlanePairing
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.Manifold.Divergence.ChartField

/-!
# The structure of a frame

Two smooth fields that form a positive frame of the contact planes give an almost complex structure
compatible with the contact form: it turns the first field to the second one.

## Main definitions

* `ComplementaryLemmas.ECHIndex.turn`: the structure on the tangent space at a point.
* `ComplementaryLemmas.ECHIndex.frameStructure`: the structure on the manifold.

## Main result

* `ComplementaryLemmas.ECHIndex.isCompatibleStructure_frameStructure`
-/

universe u

open EmbeddedContact GaugeAnalysis Module Set
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.ECHIndex

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E →L[ℝ] ℝ}
  {η : E →L[ℝ] E →L[ℝ] ℝ} {p q : E}

/-- The endomorphism that sends `p` to `q`, `q` to `-p` and the kernel of the pairing to zero. -/
def turn (η : E →L[ℝ] E →L[ℝ] ℝ) (p q : E) : E →L[ℝ] E :=
  (η p q)⁻¹ • ((η.flip p).smulRight p + (η.flip q).smulRight q)

/-- The endomorphism by its formula. -/
theorem turn_apply (v : E) : turn η p q v = (η p q)⁻¹ • (η v p • p + η v q • q) :=
  rfl

/-- The endomorphism turns the frame. -/
theorem turn_frame (h : Plane.IsContactPair a η) (h0 : η p q ≠ 0) :
    turn η p q p = q ∧ turn η p q q = -p := by
  rw [turn_apply, turn_apply, h.self, h.self, h.skew q p, zero_smul, zero_add, zero_smul, add_zero,
    inv_smul_smul₀ h0, neg_smul, smul_neg, inv_smul_smul₀ h0]
  exact ⟨rfl, rfl⟩

/-- A vector of the plane by its coordinates in the frame. -/
theorem eq_add_of_frame [FiniteDimensional ℝ E] (h : Plane.IsContactPair a η)
    (hE : finrank ℝ E = 3) (hp : a p = 0) (hq : a q = 0) (h0 : η p q ≠ 0) {v : E} (hv : a v = 0) :
    v = (η v q / η p q) • p + (η p v / η p q) • q := by
  obtain ⟨p', -, -, h1⟩ := h.exists_dual hE hp fun h1 => h0 (by rw [h1, map_zero, zero_apply])
  set u := v - ((η v q / η p q) • p + (η p v / η p q) • q) with hu
  have h2 : η p u = 0 := by simp [hu, h.self, h0]
  have h3 : η u q = 0 := by simp [hu, h.self, h0]
  have h4 := h1 u (by simp [hu, hp, hq, hv])
  rw [h2, zero_smul, add_zero] at h4
  rw [h4, map_smul, smul_apply, smul_eq_mul] at h3
  rw [(mul_eq_zero.1 h3).resolve_right h0, zero_smul] at h4
  exact sub_eq_zero.1 h4

/-- On the plane the endomorphism is a complex structure, positive for the pairing. -/
theorem turn_turn [FiniteDimensional ℝ E] (h : Plane.IsContactPair a η) (hE : finrank ℝ E = 3)
    (hp : a p = 0) (hq : a q = 0) (h0 : 0 < η p q) {v : E} (hv : a v = 0) :
    turn η p q (turn η p q v) = -v ∧ (v ≠ 0 → 0 < η v (turn η p q v)) := by
  obtain ⟨h1, h2⟩ := turn_frame h h0.ne'
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, v = x • p + y • q := ⟨_, _, eq_add_of_frame h hE hp hq h0.ne' hv⟩
  refine ⟨by simp only [map_add, map_smul, map_neg, h1, h2, smul_neg]; abel, fun hne => ?_⟩
  have h3 : η (x • p + y • q) (turn η p q (x • p + y • q)) = (x ^ 2 + y ^ 2) * η p q := by
    simp only [map_add, map_smul, h1, h2, add_apply, smul_apply, smul_eq_mul, smul_neg, map_neg,
      h.self, h.skew q p]
    ring
  rw [h3]
  refine mul_pos ((add_nonneg (sq_nonneg x) (sq_nonneg y)).lt_of_ne' fun h4 => hne ?_) h0
  obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)).1 h4
  rw [pow_eq_zero_iff two_ne_zero] at h5 h6
  rw [h5, h6, zero_smul, zero_smul, add_zero]

/-- The endomorphism in other coordinates. -/
theorem turn_comp {S T : E →L[ℝ] E} (h : ∀ v, T (S v) = v) :
    S.comp ((turn η p q).comp T) = turn (η.bilinearComp T T) (S p) (S q) := by
  ext v
  simp [turn_apply, h]

/-- The endomorphism depends smoothly on the pairing and the frame. -/
theorem contDiffOn_turn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ E] {s : Set X} {η : X → E →L[ℝ] E →L[ℝ] ℝ} {p q : X → E}
    (hη : ContDiffOn ℝ ∞ η s) (hp : ContDiffOn ℝ ∞ p s) (hq : ContDiffOn ℝ ∞ q s)
    (h : ∀ z ∈ s, η z (p z) (q z) ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => turn (η z) (p z) (q z)) s :=
  contDiffOn_clm_apply.2 fun _ => (((hη.clm_apply hp).clm_apply hq).inv h).smul
    ((((hη.clm_apply contDiffOn_const).clm_apply hp).smul hp).add
      (((hη.clm_apply contDiffOn_const).clm_apply hq).smul hq))

end Plane

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e e' : (x : M) → TangentSpace (𝓡 3) x}

variable (α e e') in
/-- The endomorphism of the tangent spaces that sends `e` to `e'`, `e'` to `-e` and the Reeb vector
to zero, for a frame `(e, e')` of the contact planes. -/
def frameStructure (x : M) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x :=
  turn (E := EuclideanSpace ℝ (Fin 3)) (curvatureAt α x) (e x) (e' x)

/-- **The structure of a frame** of the contact planes is compatible with the contact form. -/
theorem isCompatibleStructure_frameStructure (hα : Manifold3.IsContactForm o α)
    (he : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e x⟩ : TangentBundle (𝓡 3) M))
    (he' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e' x⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ x, α x (fun _ => e x) = 0 ∧ α x (fun _ => e' x) = 0 ∧
      0 < Manifold.extDeriv (𝓡 3) α x ![e x, e' x]) :
    IsCompatibleStructure α (frameStructure α e e') := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h0 x : formAt α x (e x) = 0 := (covector_apply _ _).trans (h x).1
  have h0' x : formAt α x (e' x) = 0 := (covector_apply _ _).trans (h x).2.1
  have hpos x : 0 < curvatureAt α x (e x) (e' x) := (h x).2.2.trans_eq (bilinear_apply _ _ _).symm
  refine ⟨fun x₀ => ?_, fun x v hv => ?_, fun x v => ?_, fun x v hv => ?_⟩
  · set φ := extChartAt (𝓡 3) x₀
    let T (z : EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z)
    have hη : ContDiffOn ℝ ∞ (fun z => (curvatureAt α (φ.symm z)).bilinearComp (T z) (T z))
        φ.target := by
      refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
      refine ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        ![v, w]).contDiff.comp_contDiffOn (hα.1.extDeriv x₀)).congr fun z _ => ?_
      exact (ContinuousLinearMap.ext_iff.1
        (ContinuousLinearMap.ext_iff.1 (bilinear_formInChart x₀ z) v) w).symm.trans
        (bilinear_apply _ v w)
    have hs := Manifold.contDiffOn_chartVectorField he x₀
    have hs' := Manifold.contDiffOn_chartVectorField he' x₀
    have key z (hz : z ∈ φ.target) := turn_comp (η := curvatureAt α (φ.symm z)) (p := e (φ.symm z))
      (q := e' (φ.symm z)) (S := tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z)) (T := T z)
      (coordChange_cancel (φ.map_target hz))
    have hc {f : (x : M) → TangentSpace (𝓡 3) x} z (hz : z ∈ φ.target) :=
      Manifold.tangentCoordChange_apply_eq_chartVectorField f x₀ hz
    refine (contDiffOn_turn hη hs hs' fun z hz => ?_).congr fun z hz => (key z hz).trans ?_
    · rw [← hc z hz, ← hc z hz]
      refine ((hpos (φ.symm z)).trans_eq ?_).ne'
      exact congrArg₂ (fun v w => curvatureAt α (φ.symm z) v w)
        (coordChange_cancel (φ.map_target hz) _).symm (coordChange_cancel (φ.map_target hz) _).symm
    · rw [hc z hz, hc z hz]
  · have h1 w : curvatureAt α x v w = 0 := (bilinear_apply _ _ _).trans (hv.2 w)
    have h2 (η : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (p q v : EuclideanSpace ℝ (Fin 3)) (h : ∀ w, η v w = 0) : turn η p q v = 0 := by
      rw [turn_apply, h, h, zero_smul, zero_smul, add_zero, smul_zero]
    exact h2 _ _ _ _ h1
  · have h1 (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (η : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (p q v : EuclideanSpace ℝ (Fin 3)) (hp : a p = 0) (hq : a q = 0) :
        a (turn η p q v) = 0 := by
      simp [turn_apply, hp, hq]
    exact (covector_apply _ _).symm.trans (h1 _ _ _ _ _ (h0 x) (h0' x))
  · obtain ⟨h1, h2⟩ := turn_turn (isContactPair hα x) hE (h0 x) (h0' x) (hpos x)
      ((covector_apply _ _).trans hv)
    exact ⟨h1, fun hne => (h2 hne).trans_eq (bilinear_apply _ _ _)⟩

end ComplementaryLemmas.ECHIndex
