/-
Lifting a closed curve of a surface with prescribed heights near finitely many parameters.
-/
import Canon.Lemmas.Diagram.MarkedRealization.FibreBump

/-!
# Lifts of a closed curve with prescribed heights

Let `p : M → F` be a smooth map with a smooth section `sec`, and `γ` a smooth closed curve in the
interior of the surface `F`.  The curve `sec ∘ γ` is a lift of `γ` to `M`.  Given finitely many
parameters, pairwise different modulo `2π`, with a fibre chart and a height at each of them,
there is a lift of `γ` which near each of these parameters is the curve `sec ∘ γ` raised by the
given height in the given fibre chart
(`Skein.Fibred.exists_contMDiff_lift_fibreRaise`).

The curve is obtained from `sec ∘ γ` by raising it near one parameter after the other
(`Skein.Fibred.IsFibreChart.exists_contMDiff_fibreBump`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}

/-- **A lift with prescribed heights.**  Let `γ` be a smooth closed curve of period `2π` in the
interior of the base of a smooth map `p` with a smooth section `sec`.  Let `Q` be a finite set of
parameters, pairwise different modulo `2π`, and for each `q` in `Q` let `ψ q` be a fibre chart
over a chart `e q` whose domain contains `γ q`, and `η q` a height.  Then there is a smooth
closed curve `c` in the interior of `M` with shadow `γ` which near every parameter `q` of `Q`,
and near its translates by the multiples of `2π`, is the curve `sec ∘ γ` raised by `η q` in the
fibre chart `ψ q`. -/
theorem exists_contMDiff_lift_fibreRaise (hsec : IsSectioned I J p sec) {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (hγper : Function.Periodic γ (2 * Real.pi))
    (hγint : ∀ s, J.IsInteriorPoint (γ s))
    (e : ℝ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → M) (η : ℝ → ℝ) {Q : Set ℝ} (hQ : Q.Finite)
    (hQcos : ∀ q ∈ Q, ∀ q' ∈ Q, q' ≠ q → Real.cos (q' - q) ≠ 1)
    (hch : ∀ q ∈ Q, IsFibreChart o p (e q) (ψ q) ∧ γ q ∈ (e q).source) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ Function.Periodic c (2 * Real.pi) ∧
      (∀ s, I.IsInteriorPoint (c s)) ∧ (∀ s, p (c s) = γ s) ∧
      ∀ q ∈ Q, ∀ m : ℤ, ∀ᶠ s in 𝓝 (q + m * (2 * Real.pi)),
        c s = fibreRaise (ψ q) (sec (γ s)) (η q) := by
  -- the parameters are treated one after the other
  have key : ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ Function.Periodic c (2 * Real.pi) ∧
      (∀ s, I.IsInteriorPoint (c s)) ∧ (∀ s, p (c s) = γ s) ∧
      (∀ q ∈ Q, ∀ᶠ s in 𝓝 q, c s = fibreRaise (ψ q) (sec (γ s)) (η q)) ∧
      ∀ q ∈ Q \ Q, ∀ᶠ s in 𝓝 q, c s = sec (γ s) := by
    refine Set.Finite.induction_on_subset (motive := fun S _ =>
      ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ Function.Periodic c (2 * Real.pi) ∧
        (∀ s, I.IsInteriorPoint (c s)) ∧ (∀ s, p (c s) = γ s) ∧
        (∀ q ∈ S, ∀ᶠ s in 𝓝 q, c s = fibreRaise (ψ q) (sec (γ s)) (η q)) ∧
        ∀ q ∈ Q \ S, ∀ᶠ s in 𝓝 q, c s = sec (γ s)) Q hQ ?_ ?_
    · exact ⟨fun s => sec (γ s), hsec.contMDiff_section.comp hγ,
        fun s => by simp only; rw [hγper s],
        fun s => hsec.isInteriorPoint_section (hγint s), fun s => hsec.proj_section _,
        fun q hq => absurd hq (notMem_empty q), fun q _ => Eventually.of_forall fun s => rfl⟩
    · intro a t ha hts hat ih
      obtain ⟨c, hc, hper, hint, hpc, h5, h6⟩ := ih
      have hq : p (c a) ∈ (e a).source := by
        rw [hpc a]
        exact (hch a ha).2
      obtain ⟨c', hc', hper', hint', hpc', hnear, hfar⟩ :=
        (hch a ha).1.exists_contMDiff_fibreBump hc hper hint hq (η a)
          (B := Q \ {a}) (hQ.subset sdiff_subset) (fun q' hq' => hQcos a ha q' hq'.1 hq'.2)
      refine ⟨c', hc', hper', hint', fun s => (hpc' s).trans (hpc s), ?_, ?_⟩
      · intro q hq
        rcases mem_insert_iff.1 hq with rfl | hqt
        · filter_upwards [hnear, h6 q ⟨ha, hat⟩] with s h1 h2
          rw [h1, h2]
        · have hqa : q ≠ a := fun h => hat (h ▸ hqt)
          filter_upwards [hfar q ⟨hts hqt, hqa⟩, h5 q hqt] with s h1 h2
          rw [h1, h2]
      · intro q hq
        have hqa : q ≠ a := fun h => hq.2 (h ▸ mem_insert a t)
        have hqt : q ∉ t := fun h => hq.2 (mem_insert_of_mem a h)
        filter_upwards [hfar q ⟨hq.1, hqa⟩, h6 q ⟨hq.1, hqt⟩] with s h1 h2
        rw [h1, h2]
  obtain ⟨c, hc, hper, hint, hpc, h5, -⟩ := key
  refine ⟨c, hc, hper, hint, hpc, fun q hq m => ?_⟩
  have hT : Tendsto (fun s : ℝ => s - m * (2 * Real.pi)) (𝓝 (q + m * (2 * Real.pi))) (𝓝 q) := by
    have h1 : Continuous fun s : ℝ => s - m * (2 * Real.pi) := by fun_prop
    have h2 := h1.tendsto (q + m * (2 * Real.pi))
    rwa [add_sub_cancel_right] at h2
  filter_upwards [hT.eventually (h5 q hq)] with s hs
  have e1 : c (s - m * (2 * Real.pi)) = c s := by
    have := hper.sub_zsmul_eq (x := s) m
    rwa [zsmul_eq_mul] at this
  have e2 : γ (s - m * (2 * Real.pi)) = γ s := by
    have := hγper.sub_zsmul_eq (x := s) m
    rwa [zsmul_eq_mul] at this
  rw [e1, e2] at hs
  exact hs

end Skein.Fibred
