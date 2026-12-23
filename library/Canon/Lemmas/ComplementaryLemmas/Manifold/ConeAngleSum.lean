/-
Sums of a metric of cone angle π and a smooth form.
-/
import Canon.Lemmas.ComplementaryLemmas.Manifold.ConeAnglePi
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Sums with metrics of cone angle `π`

## Main results

* `ComplementaryLemmas.isConeAnglePiMetric_add`: a metric of cone angle `π` plus a smooth non-negative
  form has cone angle `π` along the same set.
* `ComplementaryLemmas.isConeAnglePiMetric_congr`: the values on the singular set do not matter.
-/

open Set Filter Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- A smooth section of forms over a vector space is a smooth family of forms. -/
theorem contDiffWithinAt_of_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : F → F →L[ℝ] F →L[ℝ] ℝ} {s : Set F} {q : F}
    (h : ContMDiffWithinAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : F => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : F => TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x (P x))
      s q) : ContDiffWithinAt ℝ ∞ P s q := by
  rw [contMDiffWithinAt_section] at h
  have : (fun x => (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun x : F => TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) q
        ⟨x, P x⟩).2) = P := by
    funext x
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this] at h
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 h

/-- **A metric of cone angle `π` plus a smooth non-negative form** has cone angle `π` along the
same set. -/
theorem isConeAnglePiMetric_add [IsManifold I ∞ M] {k : ℕ} {S : Set M}
    {g β : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k I S g)
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (β x))
    (hs : ∀ x v w, β x v w = β x w v) (hp : ∀ x v, 0 ≤ β x v v) :
    IsConeAnglePiMetric k I S fun x => g x + β x := by
  refine ⟨ContMDiffOn.add_section h.contMDiffOn hβ.contMDiffOn, fun x hx v w => ?_, fun x hx v hv => ?_,
    fun p hpS => ?_⟩
  · exact congrArg₂ (· + ·) (h.symm x hx v w) (hs x v w)
  · exact add_pos_of_pos_of_nonneg (h.pos x hx v hv) (hp x v)
  obtain ⟨V, ψ, Q, hV, h0, hψ0, hint, hop, hinj, hsm, hbij, hmem, hQ, hQp, hpull⟩ :=
    h.exists_chart p hpS
  have hb : ContDiff ℝ ∞ (branchedSquare k) := contDiff_fst.prodMk (contDiff_snd.pow 2)
  set f : EuclideanSpace ℝ (Fin k) × ℂ → M := fun q => ψ (branchedSquare k q)
  have hf : ∀ q ∈ branchedSquare k ⁻¹' V, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ∞ f q :=
    fun q hq => (hsm.contMDiffAt (hV.mem_nhds hq)).comp q hb.contMDiff.contMDiffAt
  refine ⟨V, ψ, fun q => Q q + pullbackForms 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I β f q, hV, h0,
    hψ0, hint, hop, hinj, hsm, hbij, hmem, hQ.add fun q hq => ?_, fun q hq => ⟨fun v w => ?_,
      fun v hv => ?_⟩, fun q hq hq0 v w => ?_⟩
  · exact contDiffWithinAt_of_section (contMDiffWithinAt_pullbackForms (t := univ)
      hβ.contMDiffAt.contMDiffWithinAt (hf q hq) (mapsTo_univ _ _))
  · exact congrArg₂ (· + ·) ((hQp q hq).1 v w) (hs _ _ _)
  · exact add_pos_of_pos_of_nonneg ((hQp q hq).2 v hv) (hp _ _)
  · exact congrArg (· + _) (hpull q hq hq0 v w)

/-- The values of a metric of cone angle `π` on its singular set do not matter. -/
theorem isConeAnglePiMetric_congr [IsManifold I ∞ M] {k : ℕ} {S : Set M}
    {g g' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k I S g) (e : ∀ x ∉ S, g' x = g x) :
    IsConeAnglePiMetric k I S g' := by
  refine ⟨h.contMDiffOn.congr fun x hx => by rw [e x hx.2], fun x hx v w => ?_,
    fun x hx v hv => ?_, fun p hp => ?_⟩
  · rw [e x hx.2]
    exact h.symm x hx v w
  · rw [e x hx.2]
    exact h.pos x hx v hv
  obtain ⟨V, ψ, Q, hV, h0, hψ0, hint, hop, hinj, hsm, hbij, hmem, hQ, hQp, hpull⟩ :=
    h.exists_chart p hp
  refine ⟨V, ψ, Q, hV, h0, hψ0, hint, hop, hinj, hsm, hbij, hmem, hQ, hQp,
    fun q hq hq0 v w => ?_⟩
  rw [hpull q hq hq0 v w, e _ fun h => hq0 (pow_eq_zero_iff two_ne_zero |>.1 ((hmem _ hq).1 h))]

end ComplementaryLemmas
