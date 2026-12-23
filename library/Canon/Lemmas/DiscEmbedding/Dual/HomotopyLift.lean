/-
Regular homotopies carried to a covering.
-/
import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift

/-!
# Regular homotopies in a covering

A regular homotopy which is supported where the map is in the interior lifts, starting at any
lift of the map, through a covering which is a local diffeomorphism.

## Main results

* `DiscEmbedding.IsRegularHomotopicOn.exists_lift`: the lift.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HN E] {s O : Set X}

/-- **A regular homotopy lifts** from any lift of its start: it is supported where the start is
in the interior. -/
theorem IsRegularHomotopicOn.exists_lift {p : E → N}
    (hp : IsCoveringMap p) (hd : IsLocalDiffeomorph I I ∞ p) {f f' : X → N}
    (h : IsRegularHomotopicOn J I s O f f') (hs : UniqueMDiffOn J s)
    (hint : ∀ x ∈ O, I.IsInteriorPoint (f x)) {ρ : X → X} (hρ : Continuous ρ)
    (hρs : ∀ x, ρ x ∈ s) (hρe : ∀ x ∈ s, ρ x = x) {fl : X → E} (hfl : ContinuousOn fl s)
    (hf : ∀ x ∈ s, p (fl x) = f x) :
    ∃ fl', IsRegularHomotopicOn J I s O fl fl' ∧ ∀ x ∈ s, p (fl' x) = f' x := by
  classical
  obtain ⟨H, K, hK, hKO, hH, hi, h0, h1, hfix, hb⟩ := h
  have hΦ : Continuous fun r : ℝ × X => H (r.1, ρ r.2) :=
    hH.continuousOn.comp_continuous (continuous_fst.prodMk (hρ.comp continuous_snd))
      fun r => ⟨mem_univ _, hρs r.2⟩
  obtain ⟨Φl, hΦlc, hΦl, hΦ0⟩ := exists_continuous_lift hp hΦ
    (hfl.comp_continuous hρ hρs) fun x => (hf _ (hρs x)).trans (h0 _).symm
  set Hl : ℝ × X → E := fun r => if r.2 ∈ s then Φl r else fl r.2 with hHl
  have hl : ∀ t, ∀ x ∈ s, p (Hl (t, x)) = H (t, x) := fun t x hx => by
    simp [hHl, hx, hΦl, hρe x hx]
  have h0l : ∀ x, Hl (0, x) = fl x := fun x => by
    by_cases hx : x ∈ s
    · simp [hHl, hx, hΦ0, hρe x hx]
    · simp [hHl, hx]
  have hHlc : ContinuousOn Hl (univ ×ˢ s) :=
    hΦlc.continuousOn.congr fun r hr => if_pos hr.2
  have hHls : ContMDiffOn (𝓘(ℝ).prod J) I ∞ Hl (univ ×ˢ s) := fun r hr =>
    contMDiffWithinAt_lift hd (hHlc r hr) (hH r hr) (fun y hy => hl y.1 y.2 hy.2) hr
  have hfixl : ∀ t, ∀ x ∉ K, Hl (t, x) = fl x := fun t x hxK => by
    by_cases hx : x ∈ s
    · refine Eq.trans ?_ (h0l x)
      simp only [hHl, if_pos hx]
      exact hp.const_of_comp (g := fun τ => Φl (τ, x)) (hΦlc.comp (by fun_prop))
        (fun τ τ' => by simp [hΦl, hρe x hx, hfix _ x hxK]) t 0
    · simp [hHl, hx]
  refine ⟨fun x => Hl (1, x), ⟨Hl, K, hK, hKO, hHls, fun t x hx => ?_, h0l, fun _ => rfl, hfixl,
    fun t x hx hn => ?_⟩, fun x hx => (hl 1 x hx).trans (h1 x)⟩
  · have hq : ContMDiffWithinAt J I ∞ (fun y => Hl (t, y)) s x :=
      hHls.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y hy => ⟨mem_univ t, hy⟩) x hx
    have he := mfderivWithin_congr (I := J) (I' := I) (f := fun y => H (t, y))
      (f₁ := p ∘ fun y => Hl (t, y)) (s := s) (x := x) (fun y hy => hl t y hy) (hl t x hx)
    rw [mfderiv_comp_mfderivWithin x ((hd.contMDiff _).mdifferentiableAt (by simp))
      (hq.mdifferentiableWithinAt (by simp)) (hs x hx)] at he
    intro v w hvw
    refine hi t x hx ?_
    rw [← he]
    exact congrArg (fun u => mfderiv I I p (Hl (t, x)) u) hvw
  · refine hfixl t x fun hxK => ?_
    have hix : I.IsInteriorPoint (f x) := hint x (hKO hxK)
    have hiH : I.IsInteriorPoint (H (t, x)) := by
      by_contra h
      exact h (by rwa [hb t x hx (Or.inl h)])
    refine hn.elim (fun h => h ?_) fun h => h ?_
    · exact ((hd (Hl (t, x))).isInteriorPoint_iff (by simp)).2 (by rwa [hl t x hx])
    · exact ((hd (fl x)).isInteriorPoint_iff (by simp)).2 (by rwa [hf x hx])

end DiscEmbedding
