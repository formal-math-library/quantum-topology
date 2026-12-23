/-
The type of a smooth disoriented surface is unique and depends on the homeomorphism class only.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Seams
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Uniqueness of the type of a disoriented surface

The seams, the regions on their sides, the Euler characteristics and the dots are read off from a
smooth disoriented surface, and a homeomorphism carries them along.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.HasType.isHomeomorphic`: two types of one surface are
  homeomorphic.
* `ClarkMorrisonWalker.SmoothCobordism.HasType.of_homeomorphic`: homeomorphic surfaces have the same
  types.
-/

open Set Function Topology Module Manifold Sum Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M M' : SmoothCobordism S T} {Y Y' : DisorientedSurface S T}

/-- Close to a point of a seam there are points off the seams at either of its sides. -/
theorem exists_side {x : M.carrier} {φ φ' : M.carrier → ℝ}
    (h : IsDefiningFunction M.disorientation φ x) (h' : IsDefiningFunction M.disorientation φ' x)
    (b : Bool) {p : M.carrier → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ y, p y ∧ y ∉ M.seam ∧ decide (0 < φ y) = b ∧ decide (0 < φ' y) = b := by
  obtain ⟨v, hv, hb⟩ := exists_direction h.mem_seam
  rw [h.fringe_eq] at hv
  obtain ⟨-, f', hf', hd⟩ := (eventually_hasDerivAt_lineFrom h.contMDiffAt hv hb).self_of_nhds
  have h0 : lineFrom x v (0, x) = x := lineFrom_zero (mem_chart_source _ x) v
  have hsign : ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (φ (lineFrom x v (t, x))) = SignType.sign (t - 0) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.symm ▸ hf')
      ((congrArg φ h0).trans (h.eq_zero_iff.self_of_nhds.2 h.mem_seam))
  have hline : Tendsto (fun t : ℝ => lineFrom x v (t, x)) (𝓝 0) (𝓝 x) := by
    have h1 : Tendsto (lineFrom x v) (𝓝 (0, x)) (𝓝 (lineFrom x v (0, x))) := continuousAt_lineFrom
    rw [h0] at h1
    exact h1.comp ((continuous_id.prodMk continuous_const).tendsto' 0 (0, x) rfl)
  have hfreq : ∃ᶠ t : ℝ in 𝓝 0, t ≠ 0 ∧ decide (0 < t) = b := by
    cases b
    · exact (frequently_lt_nhds 0).mono fun t ht => ⟨ht.ne, decide_eq_false ht.not_gt⟩
    · exact (frequently_gt_nhds 0).mono fun t ht => ⟨ht.ne', decide_eq_true ht⟩
  obtain ⟨t, ⟨ht, hb⟩, ⟨h1, h2, h3⟩, h4⟩ := (hfreq.and_eventually ((hline.eventually
    (hp.and (h.eq_zero_iff.and (eventually_pos_iff h h')))).and hsign)).exists
  have h5 : φ (lineFrom x v (t, x)) ≠ 0 := fun h => ht (by simpa [h] using h4.symm)
  have h6 : 0 < φ (lineFrom x v (t, x)) ↔ 0 < t := by
    rw [← sign_eq_one_iff, h4, sub_zero, sign_eq_one_iff]
  exact ⟨_, h1, fun h => h5 (h2.2 h), by rw [← hb, decide_eq_decide, h6],
    by rw [← hb, decide_eq_decide, ← h3, h6]⟩

/-- **A surface has one type**, up to homeomorphism of types. -/
theorem HasType.isHomeomorphic (h : M.HasType Y) (h' : M.HasType Y') : Y.IsHomeomorphic Y' := by
  obtain ⟨s, r, hm, hc, hs, he⟩ := h
  obtain ⟨s', r', hm', hc', hs', he'⟩ := h'
  refine ⟨s.symm.trans s', r.symm.trans r', fun m => ?_, fun p => ?_, fun R => ?_, fun R => ?_⟩
  · rw [← hm m (M.mark_mem_seam m), ← hm' m (M.mark_mem_seam m)]
    simp
  · rcases p with c | c | ⟨z, b⟩
    · have h1 := hc (inl c) 1 (M.circle_notMem_seam _ _)
      have h2 := hc' (inl c) 1 (M.circle_notMem_seam _ _)
      simp only [Sum.elim_inl] at h1 h2
      rw [← h1]
      simp [← h2]
    · have h1 := hc (inr c) 1 (M.circle_notMem_seam _ _)
      have h2 := hc' (inr c) 1 (M.circle_notMem_seam _ _)
      simp only [Sum.elim_inr] at h1 h2
      rw [← h1]
      simp [← h2]
    · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (s.symm z)
      obtain rfl : s (.mk x) = z := s.eq_symm_apply.1 hx
      obtain ⟨φ, hφ, hr⟩ := hs x
      obtain ⟨φ', hφ', hr'⟩ := hs' x
      obtain ⟨y, ⟨h1, h2⟩, hy, hb1, hb2⟩ := exists_side hφ hφ' b (hr.and hr')
      have h3 := h1 hy
      have h4 := h2 hy
      rw [hb1] at h3
      rw [hb2] at h4
      rw [← h3]
      simp [h4]
  · rw [← r.apply_symm_apply R, (he _).1]
    simp [(he' _).1]
  · rw [← r.apply_symm_apply R, (he _).2]
    simp [(he' _).2]

/-- **Homeomorphic surfaces have the same types.** -/
theorem HasType.of_homeomorphic (h : M.HasType Y) (hM : M.Homeomorphic M') : M'.HasType Y := by
  obtain ⟨s, r, hm, hc, hs, he⟩ := h
  obtain ⟨f, fc, fi, fs, fφ, fd⟩ := hM
  have fs' : ∀ x, x ∉ M.seam ↔ f x ∉ M'.seam := fun x => (fs x).symm.not
  let S' : ConnectedComponents M.seam ≃ ConnectedComponents M'.seam :=
    FinitePieces.connectedComponentsEquiv (f.subtype fun x => (fs x).symm)
  let R' : M.Region ≃ M'.Region := FinitePieces.connectedComponentsEquiv (f.subtype fs')
  have hS : ∀ x (hx : x ∈ M.seam), S'.symm (.mk ⟨f x, (fs x).2 hx⟩) = .mk ⟨x, hx⟩ :=
    fun x hx => S'.symm_apply_eq.2 rfl
  have fm : ∀ m, f (M.mark m) = M'.mark m := fun m => by
    obtain ⟨i, hi | hi⟩ := exists_start_or_finish m true
    · have h := fi i 0 (by simp)
      rwa [M.interval_zero, M'.interval_zero, hi] at h
    · have h := fi i 1 (by simp)
      rwa [M.interval_one, M'.interval_one, hi] at h
  refine ⟨S'.symm.trans s, R'.symm.trans r, fun m h => ?_, fun c z h => ?_, fun y => ?_,
    fun R => ?_⟩
  · rw [← hm m (M.mark_mem_seam m), Equiv.trans_apply]
    refine congrArg s (S'.symm_apply_eq.2 ?_)
    exact congrArg ConnectedComponents.mk (Subtype.ext (fm m).symm)
  · rw [← hc c z (M.circle_notMem_seam c z), Equiv.trans_apply]
    refine congrArg r (R'.symm_apply_eq.2 ?_)
    exact congrArg ConnectedComponents.mk (Subtype.ext (fc c z).symm)
  · obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨φ, hφ, hr⟩ := hs ⟨x, (fs x).1 hy⟩
    obtain ⟨ψ, hψ⟩ := exists_isDefiningFunction hy
    refine ⟨ψ, hψ, ?_⟩
    rw [← f.map_nhds_eq, eventually_map]
    filter_upwards [hr, fφ x φ ψ hφ hψ] with z hz hz' h
    have h1 := hz ((fs' z).2 h)
    rw [Equiv.trans_apply, Equiv.trans_apply, hS x ((fs x).1 hy), decide_eq_decide.2 hz', ← h1]
    exact congrArg r (R'.symm_apply_eq.2 rfl)
  · obtain ⟨R, rfl⟩ := R'.surjective R
    rw [Equiv.trans_apply, R'.symm_apply_apply, (he R).1, (he R).2]
    refine ⟨AlgebraicTopology.eulerCharacteristic_congr (f.subtype fun x => ?_), ?_⟩
    · constructor
      · rintro ⟨h, rfl⟩
        exact ⟨(fs' x).1 h, rfl⟩
      · rintro ⟨h, h1⟩
        exact ⟨(fs' x).2 h, R'.injective h1⟩
    · obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe R
      exact (fd x hx ((fs' x).1 hx)).symm

end ClarkMorrisonWalker.SmoothCobordism
