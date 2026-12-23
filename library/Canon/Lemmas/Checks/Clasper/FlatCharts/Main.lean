/-
Plane charts of a decomposed surface thicken to star charts.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Points
import Canon.Lemmas.Checks.Clasper.FlatCharts.Thickening
import Canon.Lemmas.Checks.Clasper.FlatCharts.Vertical

/-!
# Plane charts thicken to star charts

A surface in an oriented three-manifold that is cut into annuli, discs and bands has an atlas of
star charts as soon as it has plane charts.

## Main results

* `Clasper.IsPlaneAtlas.exists_isAtlas`: the star charts.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → M}

/-- **Plane charts thicken to star charts.** -/
theorem IsPlaneAtlas.exists_isAtlas [T2Space M] (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (hγ : IsClosed γ)
    (h₀ : IsPlaneAtlas I γ leaf diskLeaf node edge ends twist φ) :
    ∃ χ, IsAtlas o γ leaf diskLeaf node edge ends twist χ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  obtain ⟨φ, h, hcross⟩ := h₀.exists_norm_lt hγ
  choose F hF hFγ using hcross
  obtain ⟨ψ, hψφ, hψ, hmid⟩ := h.exists_thickening hE o
  have hstd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 2 → ((0 : ℝ), ζ) ∈ stdDisc := fun ζ hζ =>
    ⟨rfl, hζ.trans (by norm_num), fun k => (Complex.re_le_norm _).trans
      ((norm_slotRotInv_snd k ((0 : ℝ), ζ)).le.trans (hζ.trans (by norm_num)))⟩
  have hdisc : ∀ (d : Fin nd) (ζ : ℂ), ‖ζ‖ ≤ 1 / 2 →
      ((0 : ℝ), ζ) ∈ halfStar (nl := nl) (nn := nn) (Sum.inr (Sum.inl d)) := fun d ζ hζ =>
    ⟨Or.inl (hstd ζ hζ), fun k => ((hstd ζ hζ).2.2 k).trans (by norm_num)⟩
  have hvert : ∀ d : Fin nd, ∃ ψ' : ℝ × ℂ → M, (∀ ζ, ψ' (0, ζ) = ψ (Sum.inr (Sum.inl d)) (0, ζ)) ∧
      (∀ p : ℝ × ℂ, 1 / 2 ≤ ‖p.2‖ → ψ' =ᶠ[𝓝 p] ψ (Sum.inr (Sum.inl d))) ∧
      (∀ ζ, ‖ζ‖ ≤ 1 / 2 → (∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ' q) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o ψ' (0, ζ)) ∧
      ∀ ζ ∈ F d, ∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ψ' q ∈ γ ↔ q.2 = ζ := fun d => by
    refine exists_vertical (fun ζ hζ => hψ _ _ (hdisc d ζ hζ)) fun ζ hζ => ⟨hF d ζ hζ, ?_⟩
    simp only [hψφ]
    have hζd := hstd ζ (hF d ζ hζ).le
    exact (h.crossesAt d ζ hζd ((hFγ d ζ hζd).2 hζ)).2
  choose ψ' h0 hout hin hvγ using hvert
  let Ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M := fun c =>
    Sum.elim (fun l => ψ (Sum.inl l)) (Sum.elim ψ' fun v => ψ (Sum.inr (Sum.inr v))) c
  have hΨφ : ∀ c, ∀ p : ℝ × ℂ, p.1 = 0 → Ψ c p = φ c p.2 := by
    rintro c ⟨a, ζ⟩ rfl
    rcases c with l | d | v
    · exact hψφ _ ζ
    · exact (h0 d ζ).trans (hψφ _ ζ)
    · exact hψφ _ ζ
  have hΨψ : ∀ c, ∀ p : ℝ × ℂ, 1 / 2 ≤ ‖p.2‖ → Ψ c =ᶠ[𝓝 p] ψ c := by
    intro c p hp
    rcases c with l | d | v
    · exact EventuallyEq.rfl
    · exact hout d p hp
    · exact EventuallyEq.rfl
  have hstar0 : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ halfStar c, p.1 = 0 := fun c p hp =>
    fst_eq_zero_of_mem_stdStar hp.1
  have hΨ : ∀ c, ∀ p ∈ halfStar c, (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (Ψ c) q) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (Ψ c) p := by
    intro c p hp
    by_cases hn : 1 / 2 ≤ ‖p.2‖
    · refine ⟨?_, (hψ c p hp).2.congr_of_eventuallyEq (hΨψ c p hn).symm⟩
      filter_upwards [(hψ c p hp).1, (hΨψ c p hn).eventuallyEq_nhds] with q h1 h2
      exact h1.congr_of_eventuallyEq h2
    · rcases c with l | d | v
      · exact hψ _ p hp
      · have e : p = (0, p.2) := Prod.ext (hstar0 _ p hp) rfl
        rw [e]
        exact hin d p.2 (not_le.1 hn).le
      · exact hψ _ p hp
  have hband : ∀ x, ∀ q ∈ stdBand, φ (endConstituent x) (slotRot (endSlot x) q).2 =
      φ (endConstituent (otherEnd ends x))
        (slotRot (endSlot (otherEnd ends x)) (stdFlip (twist (ends x).1) q)).2 := fun x q hq => by
    have h1 := (h.eventually_eq x (otherEnd ends x) (ne_otherEnd x) (by rw [ends_otherEnd]) q
      hq).self_of_nhds
    rwa [show ((0 : ℝ), q.2) = q from Prod.ext hq.1.symm rfl] at h1
  have hflip0 : ∀ (b : Bool) (q : ℝ × ℂ), q.1 = 0 → (stdFlip b q).1 = 0 := fun b q hq => by
    cases b <;> simp [stdFlip, hq]
  refine exists_isAtlas_of_germ (ψ := Ψ) (F := F) hΨ (fun c p hp => ?_)
    (fun c c' p hp p' hp' e => ?_) (fun x q hq hre => ?_) hF (fun c p hp => ?_) (fun l => ?_)
    (fun d => ?_) (fun v => ?_) fun x => ?_
  · rw [hΨφ c p (hstar0 c p hp)]
    exact h.mem_interior c p hp.1
  · rw [hΨφ c p (hstar0 c p hp), hΨφ c' p' (hstar0 c' p' hp')] at e
    refine (h.eq_or_exists c c' p hp.1 p' hp'.1 e).imp id ?_
    rintro ⟨x, y, hxy, he, hx, hy, q, hq, h1, h2⟩
    exact ⟨x, y, hxy, he, hx, hy, q, ⟨by rw [hq.1, abs_zero]; exact one_pos,
      lt_of_lt_of_le (by norm_num) hq.2.1, lt_of_le_of_lt hq.2.2.1 (by norm_num),
      lt_of_le_of_lt hq.2.2.2 (by norm_num)⟩, h1, h2⟩
  · have h1 := hmid x (otherEnd ends x) (ne_otherEnd x) (by rw [ends_otherEnd]) q hq
    have hc : Tendsto (slotRotInv (endSlot x)) (𝓝 (slotRot (endSlot x) q)) (𝓝 q) := by
      have := (smoothPosAt_slotRotInv (endSlot x) (slotRot (endSlot x) q)).continuousAt
      rwa [ContinuousAt, slotRotInv_slotRot] at this
    have hn : 1 / 2 ≤ ‖(slotRot (endSlot x) q).2‖ := by
      rw [← norm_slotRotInv_snd (endSlot x), slotRotInv_slotRot]
      linarith [hq.2.1, Complex.re_le_norm q.2]
    have hn' : 1 / 2 ≤ ‖(crossEdge ends twist x (slotRot (endSlot x) q)).2‖ := by
      rw [← norm_slotRotInv_snd (endSlot (otherEnd ends x)), slotRotInv_crossEdge,
        slotRotInv_slotRot]
      linarith [(stdFlip_mem_stdBand (twist (ends x).1) hq).2.1,
        Complex.re_le_norm (stdFlip (twist (ends x).1) q).2]
    filter_upwards [hc.eventually h1, hΨψ (endConstituent x) _ hn,
      (smoothPosAt_crossEdge x _).continuousAt.eventually
        (hΨψ (endConstituent (otherEnd ends x)) _ hn')] with v a1 a2 a3
    rw [a2, a3, ← slotRot_slotRotInv (endSlot x) v, a1, crossEdge, slotRotInv_slotRot]
  · have hc : ContinuousAt (Ψ c) p := (hΨ c p hp).1.self_of_nhds.continuousAt
    have hp0 := hΨφ c p (hstar0 c p hp)
    have hFc : ∀ (d : Fin nd) (G : Finset ℂ), p.2 ∉ G → ∀ᶠ v : ℝ × ℂ in 𝓝 p, v.2 ∉ G :=
      fun d G hG => continuousAt_snd.eventually (G.finite_toSet.isClosed.isOpen_compl.mem_nhds hG)
    have hpd : ∀ d, c = Sum.inr (Sum.inl d) → p.2 ∈ F d → ((0 : ℝ), p.2) ∈ stdDisc ∧ Ψ c p ∈ γ := by
      rintro d rfl hd
      have h1 := hstd p.2 (hF d _ hd).le
      exact ⟨h1, hp0 ▸ (hFγ d _ h1).2 hd⟩
    by_cases hpγ : Ψ c p ∈ γ
    · -- the point lies in a disk-leaf
      have hdis : ∃ d, c = Sum.inr (Sum.inl d) ∧ p.2 ∈ F d := by
        rcases hp.1 with hpc | hpb
        · rcases c with l | d | v
          · refine absurd hpγ (disjoint_left.1 (h.disjoint_leaf l) ?_)
            rw [h.leaf_eq l, hp0]
            exact ⟨p, hpc, rfl⟩
          · refine ⟨d, rfl, (hFγ d p.2 ?_).1 (hp0 ▸ hpγ)⟩
            rwa [show ((0 : ℝ), p.2) = p from Prod.ext (hstar0 _ p hp).symm rfl]
          · refine absurd hpγ (disjoint_left.1 (h.disjoint_node v) ?_)
            rw [h.node_eq v, hp0]
            exact ⟨p, hpc, rfl⟩
        · obtain ⟨⟨x, rfl⟩, q, hq, rfl⟩ := mem_iUnion.1 hpb
          refine absurd hpγ (disjoint_left.1 (h.disjoint_edge (ends x).1) ?_)
          rw [h.edge_eq x, hp0]
          exact ⟨q, hq, rfl⟩
      obtain ⟨d, rfl, hd⟩ := hdis
      have h1 := hvγ d p.2 hd
      rw [show ((0 : ℝ), p.2) = p from Prod.ext (hstar0 _ p hp).symm rfl] at h1
      filter_upwards [h1, hFc d ((F d).erase p.2) (by simp)] with v a1 a2
      refine a1.trans ⟨fun e => ⟨d, rfl, e ▸ hd⟩, ?_⟩
      rintro ⟨d', e, hd'⟩
      cases e
      by_contra hne
      exact a2 (Finset.mem_erase.2 ⟨hne, hd'⟩)
    · have h1 : ∀ᶠ v in 𝓝 p, Ψ c v ∉ γ := hc.eventually (hγ.isOpen_compl.mem_nhds hpγ)
      have h2 : ∀ᶠ v in 𝓝 p, ∀ d, c = Sum.inr (Sum.inl d) → v.2 ∉ F d :=
        eventually_all.2 fun d => by
          by_cases e : c = Sum.inr (Sum.inl d)
          · exact (hFc d (F d) fun hd => hpγ (hpd d e hd).2).mono fun v hv _ => hv
          · exact Eventually.of_forall fun v h => absurd h e
      filter_upwards [h1, h2] with v a1 a2
      exact ⟨fun h => absurd h a1, fun ⟨d, e, hd⟩ => absurd hd (a2 d e)⟩
  · rw [h.leaf_eq l]
    exact image_congr fun p hp => (hΨφ _ p hp.1.1).symm
  · rw [h.diskLeaf_eq d]
    exact image_congr fun p hp => (hΨφ _ p hp.1).symm
  · rw [h.node_eq v]
    exact image_congr fun p hp => (hΨφ _ p hp.1).symm
  · rw [h.edge_eq x]
    ext m
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases le_total q.2.re (13 / 5) with hr | hr
      · exact Or.inl ⟨_, ⟨q, ⟨hq, hr⟩, rfl⟩, hΨφ _ _ hq.1⟩
      · refine Or.inr ⟨_, ⟨_, ⟨stdFlip_mem_stdBand (twist (ends x).1) hq, ?_⟩, rfl⟩,
          (hΨφ _ (slotRot _ (stdFlip _ q)) (hflip0 _ q hq.1)).trans (hband x q hq).symm⟩
        have : (stdFlip (twist (ends x).1) q).2.re = 26 / 5 - q.2.re := by
          cases twist (ends x).1 <;> simp [stdFlip]
        rw [this]
        linarith
    · rintro (⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩ | ⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩)
      · exact ⟨q, hq, (hΨφ _ (slotRot _ q) hq.1).symm⟩
      · refine ⟨_, stdFlip_mem_stdBand (twist (ends x).1) hq, ?_⟩
        show φ _ _ = _
        rw [hband x _ (stdFlip_mem_stdBand _ hq), stdFlip_stdFlip]
        exact (hΨφ _ (slotRot _ q) hq.1).symm

end Clasper
