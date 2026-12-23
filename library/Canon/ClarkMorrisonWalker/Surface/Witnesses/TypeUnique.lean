/-
A smooth disoriented surface has one type only.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.SmoothType
import Canon.Lemmas.FurtherTheory.Disorientation.Sides
import Canon.Lemmas.Surface.EulerType

/-!
# Uniqueness of the type

Two types of one closed disoriented surface are homeomorphic: the seams, the regions at their sides
and the genera are read off from the surface.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.HasType.isHomeomorphic`.
-/

open Set Topology Module Manifold Filter Sum FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {d : Khovanov.DisorientedManifold I M}

/-- Close to a point of a seam there are points off the seam at either of its sides, judged by
several functions with the fringe of the seam at once. -/
theorem exists_notMem_seam {x : M} (hx : I.IsInteriorPoint x) (hxs : x ∈ d.seam) {ι : Type*}
    [Finite ι] {φ : ι → M → ℝ} (h0 : ∀ i, φ i x = 0)
    (hd : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) x)
    (hf : ∀ i, d.fringe x hxs = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) (φ i) x v)}) (b : Bool)
    {p : M → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ y, p y ∧ y ∉ d.seam ∧ ∀ i, decide (0 < φ i y) = b := by
  obtain ⟨U, hU, ψ, hψ, hz, hreg, hfr, -, -⟩ := d.exists_defining_function x hxs
  have hxU := mem_of_mem_nhds hU
  have hψd : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ x := (hψ.contMDiffAt hU).mdifferentiableAt (by simp)
  -- all the functions at once
  let χ : Option ι → M → ℝ := fun i => i.elim ψ φ
  have hχ0 : ∀ i, χ i x = 0 := fun i => by
    cases i
    · exact (hz x hxU).2 hxs
    · exact h0 _
  have hχd : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (χ i) x := fun i => by
    cases i
    · exact hψd
    · exact hd _
  have hχf : ∀ i, d.fringe x hxs = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) (χ i) x v)} := fun i => by
    cases i
    · exact hfr x hxU hxs
    · exact hf _
  obtain ⟨v, hv⟩ : ∃ v : E, ∀ i, @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) (χ i) x v) := by
    let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ψ x
    obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := by
      by_contra! h
      exact hreg x hxU hxs (ContinuousLinearMap.ext h)
    obtain ⟨v, hv⟩ : ∃ v, 0 < D v := by
      rcases hu.lt_or_gt with h | h
      · exact ⟨-u, by rw [map_neg]; exact neg_pos.2 h⟩
      · exact ⟨u, h⟩
    refine ⟨v, fun i => ?_⟩
    have h1 : v ∈ d.fringe x hxs := by
      rw [hχf none]
      exact hv
    rw [hχf i] at h1
    exact h1
  cases b
  · have hneg : ∀ i, HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => -χ i y) x (-mfderiv I 𝓘(ℝ, ℝ) (χ i) x) :=
      fun i => (hχd i).hasMFDerivAt.neg
    obtain ⟨y, hy, hyp, hyU⟩ := ((frequently_forall_pos (φ := fun i y => -χ i y) hx
      (fun i => neg_eq_zero.2 (hχ0 i)) (fun i => (hneg i).mdifferentiableAt) (v := -v) fun i => by
        rw [(hneg i).mfderiv]
        let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (χ i) x
        show 0 < -D (-v)
        rw [map_neg, neg_neg]
        exact hv i).and_eventually (hp.and hU)).exists
    exact ⟨y, hyp, fun h => (neg_pos.1 (hy none)).ne ((hz y hyU).2 h),
      fun i => decide_eq_false (neg_pos.1 (hy (some i))).not_gt⟩
  · obtain ⟨y, hy, hyp, hyU⟩ :=
      ((frequently_forall_pos hx hχ0 hχd hv).and_eventually (hp.and hU)).exists
    exact ⟨y, hyp, fun h => (hy none).ne' ((hz y hyU).2 h), fun i => decide_eq_true (hy (some i))⟩

/-- **A closed disoriented surface has one type**, up to homeomorphism. -/
theorem HasType.isHomeomorphic (hM : ∀ x : M, I.IsInteriorPoint x)
    {Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : HasType d Y) (h' : HasType d Y') : Y.IsHomeomorphic Y' := by
  obtain ⟨s, r, hside, hg⟩ := h
  obtain ⟨s', r', hside', hg'⟩ := h'
  refine ⟨s.symm.trans s', r.symm.trans r', fun m => ?_, fun p => ?_, fun R => ?_, fun R => ?_⟩
  · rcases m with (m | m) | m | m <;> exact m.elim
  · rcases p with c | c | ⟨z, b⟩
    · exact c.elim
    · exact c.elim
    · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (s.symm z)
      obtain rfl : s (.mk x) = z := s.eq_symm_apply.1 hx
      obtain ⟨φ, h0, hd, hf, hr⟩ := hside x
      obtain ⟨φ', h0', hd', hf', hr'⟩ := hside' x
      obtain ⟨y, ⟨h1, h2⟩, hy, hb⟩ := exists_notMem_seam (φ := fun i => bif i then φ else φ')
        (hM x) x.2 (Bool.forall_bool.2 ⟨h0', h0⟩) (Bool.forall_bool.2 ⟨hd', hd⟩)
        (Bool.forall_bool.2 ⟨hf', hf⟩) b (hr.and hr')
      have hb1 : decide (0 < φ y) = b := hb true
      have hb2 : decide (0 < φ' y) = b := hb false
      have h3 := h1 hy
      have h4 := h2 hy
      rw [hb1] at h3
      rw [hb2] at h4
      rw [← h3]
      simp [h4]
  · obtain ⟨-, g, n, ht, he⟩ := hg R
    obtain ⟨-, g', n', ht', he'⟩ := hg' (r' (r.symm R))
    rw [Equiv.trans_apply, he, he', ← ht.eulerCharacteristic_eq_of_punctured,
      ← ht'.eulerCharacteristic_eq_of_punctured]
    refine AlgebraicTopology.eulerCharacteristic_congr (Homeomorph.setCongr ?_)
    ext y
    exact r'.apply_eq_iff_eq.trans r.eq_symm_apply
  · rw [(hg R).1, (hg' _).1]

end ClarkMorrisonWalker.SmoothSurface
