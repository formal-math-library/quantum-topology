/-
Labels on the domains of all bare maps.
-/
import Canon.Lemmas.BareCurves.Family

/-!
# Labels

A perturbation depends on the bare map `u` and on the point of its domain.  The perturbations that
we build depend on them through labels only: finitely many functions on the domains of all bare
maps, for finitely many branches, which are continuous along nearly holomorphic maps up to the order
of the branches.

## Main definitions

* `BareCurves.Labels`: labels.
* `BareCurves.Labels.near`: the branches of nearby maps with nearly the same labels.
* `BareCurves.Labels.IsContinuous`: continuous functions of a map with a branch.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]

/-- **Labels** with values in `F`: for each branch a smooth function on the domains of all bare
maps.  They depend continuously on the map and the parameter, up to the order of the branches. -/
structure Labels (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J : T → EndoField E X) (L : Set X) (N : ℕ)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The labels. -/
  label : T → ∀ u : BareMap L, Fin N → u.carrier → F
  contMDiff : ∀ t u k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ (label t u k)
  continuity : ∀ (t : T) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O →
    ↑P ⊆ O → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∃ π : Equiv.Perm (Fin N),
      ∀ k, ∀ p ∉ O, ‖label q.1 q.2.1 (π k) (q.2.2 p) - label t u k p‖ ≤ ε

namespace Labels

variable {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
  {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Labels σ J L N F)

/-- The branches of maps near `u` whose labels tend to those of the branch `k` of `u`, off `P`. -/
def near (t : T) (u : BareMap L) (k : Fin N) (P : Finset u.carrier) :
    Filter ((T × Σ v : BareMap L, u.carrier → v.carrier) × Fin N) :=
  (𝓝 t ×ˢ nearly (σ t) (J t) u P) ×ˢ ⊤ ⊓
    ⨅ i ∈ {i : Set u.carrier × ℝ | IsOpen i.1 ∧ ↑P ⊆ i.1 ∧ 0 < i.2},
      𝓟 {x | ∀ p ∉ i.1, ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k p‖ ≤ i.2}

variable {D} in
theorem mem_near {t : T} {u : BareMap L} {k : Fin N} {P : Finset u.carrier}
    {S : Set ((T × Σ v : BareMap L, u.carrier → v.carrier) × Fin N)} :
    S ∈ D.near t u k P ↔ ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ ε > 0,
      ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ l, (∀ p ∉ O,
        ‖D.label q.1 q.2.1 l (q.2.2 p) - D.label t u k p‖ ≤ ε) → (q, l) ∈ S := by
  have hd : DirectedOn ((fun i : Set u.carrier × ℝ => {x : (T × Σ v : BareMap L, u.carrier →
      v.carrier) × Fin N | ∀ p ∉ i.1,
        ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k p‖ ≤ i.2}) ⁻¹'o (· ≥ ·))
      {i : Set u.carrier × ℝ | IsOpen i.1 ∧ ↑P ⊆ i.1 ∧ 0 < i.2} := fun i hi j hj =>
    ⟨(i.1 ∩ j.1, min i.2 j.2), ⟨hi.1.inter hj.1, subset_inter hi.2.1 hj.2.1, lt_min hi.2.2 hj.2.2⟩,
      fun x hx p hp => (hx p fun h => hp h.1).trans (min_le_left _ _),
      fun x hx p hp => (hx p fun h => hp h.2).trans (min_le_right _ _)⟩
  have hb := (hasBasis_biInf_principal hd ⟨(univ, 1), isOpen_univ, subset_univ _, one_pos⟩)
  rw [near, mem_inf_iff_superset]
  constructor
  · rintro ⟨A, hA, B, hB, hAB⟩
    obtain ⟨i, hi, hiB⟩ := hb.mem_iff.1 hB
    refine ⟨i.1, hi.1, hi.2.1, i.2, hi.2.2, ?_⟩
    filter_upwards [mem_prod_top.1 hA] with q hq l hl using hAB ⟨hq l, hiB hl⟩
  · rintro ⟨O, hO, hP, ε, hε, h⟩
    exact ⟨{x | (∀ p ∉ O, ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k p‖ ≤ ε) → x ∈ S},
      mem_prod_top.2 h, _, hb.mem_of_mem (i := (O, ε)) ⟨hO, hP, hε⟩, fun x hx => hx.1 hx.2⟩

/-- The function `f` of a map with a branch is **continuous**. -/
def IsContinuous {Y : Type*} [TopologicalSpace Y] (f : T → BareMap L → Fin N → Y) : Prop :=
  ∀ t u k P, Tendsto (fun x => f x.1.1 x.1.2.1 x.2) (D.near t u k P) (𝓝 (f t u k))

variable {D} in
/-- A continuous function and the labels are continuous up to one order of the branches. -/
theorem IsContinuous.eventually_exists_perm {Y : Type*} [PseudoMetricSpace Y]
    {f : T → BareMap L → Fin N → Y} (hf : D.IsContinuous f) (t : T) (u : BareMap L)
    (P : Finset u.carrier) {O : Set u.carrier} (hO : IsOpen O) (hP : ↑P ⊆ O) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∃ π : Equiv.Perm (Fin N), ∀ k,
      dist (f q.1 q.2.1 (π k)) (f t u k) < ε ∧
        ∀ p ∉ O, ‖D.label q.1 q.2.1 (π k) (q.2.2 p) - D.label t u k p‖ ≤ ε := by
  choose O' hO' hP' δ hδ h using fun k =>
    mem_near.1 ((hf t u k P).eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ₀, hδ₀, hδδ⟩ : ∃ δ₀ > 0, ∀ k, δ₀ ≤ δ k := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r ≤ δ k := eventually_all.2 fun k =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hδ k))
    obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  filter_upwards [eventually_all.2 h, D.continuity t u P (O ∩ ⋂ k, O' k)
    (hO.inter (isOpen_iInter_of_finite hO')) (subset_inter hP (subset_iInter hP')) (min ε δ₀)
      (lt_min hε hδ₀)] with q hq ⟨π, hπ⟩
  exact ⟨π, fun k => ⟨hq k (π k) fun p hp => (hπ k p fun h => hp (mem_iInter.1 h.2 k)).trans
    ((min_le_right _ _).trans (hδδ k)), fun p hp => (hπ k p fun h => hp h.1).trans
      (min_le_left _ _)⟩⟩

end Labels

end BareCurves
