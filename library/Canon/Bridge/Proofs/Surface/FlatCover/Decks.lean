/-
The deck transformations of the vertices of the curve graph.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Curves
import Canon.Bridge.Proofs.Surface.FlatCover.TorsionFree
import Canon.Lemmas.Surface.FlatCover.Lift

/-!
# Deck transformations of classes of curves

A vertex of the curve graph has the deck transformations of the lifts of its members.  Every
vertex has one, a lift of a homeomorphism carries them to those of the image vertex, neighbours
have periodic lines with disjoint translates, and those of one vertex are conjugate up to
inversion, of infinite order and fix no cusp.

* `Surface.deckSet G p v`: these deck transformations.
* `Surface.deckSet_nonempty`, `Surface.map_mem_deckSet`, `Surface.symm_map_mem_deckSet`.
* `Surface.exists_disjoint_lines`: the lines of neighbours.
* `Surface.exists_conj_eq_of_mem_deckSet`, `Surface.not_isOfFinOrder_of_mem_deckSet`,
  `Surface.not_fixes_of_mem_deckSet`.
* `Surface.FlatModel.exists_quarter_notMem`: the cusps of the cover of a flat model project
  outside every compact set, as the last of these asks.
-/

open Set Function Topology

namespace Surface

variable {G X S Sbar : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] {p : X → S} {ι : S → Sbar} {g n : ℕ}

/-- The deck transformations of the lifts of the members of a class. -/
def deckSet (G : Type*) [Group G] [MulAction G X] (p : X → S) (v : EssentialCurveClass S) :
    Set G :=
  {γ | ∃ C ∈ v, ∃ L, IsDeckLift G p C L γ}

/-- Every class has a deck transformation. -/
theorem deckSet_nonempty (hp : IsQuotientCoveringMap p G) (v : EssentialCurveClass S) :
    (deckSet G p v).Nonempty := by
  obtain ⟨C, hC, rfl⟩ := v.exists_mk
  obtain ⟨L, γ, h⟩ := exists_isDeckLift hp hC.1
  exact ⟨γ, C, ⟨hC, rfl⟩, L, h⟩

/-- A lift of a homeomorphism carries the lifts of a curve to those of its image. -/
theorem IsDeckLift.map {C : Set S} {L : ℝ → X} {γ : G} (h : IsDeckLift G p C L γ) {φ : S ≃ₜ S}
    {Φ : X ≃ₜ X} {θ : G ≃* G} (hΦ : ∀ x, p (Φ x) = φ (p x))
    (hθ : ∀ δ x, Φ (δ • x) = θ δ • Φ x) : IsDeckLift G p (φ '' C) (Φ ∘ L) (θ γ) where
  continuous := Φ.continuous.comp h.continuous
  map_add_one t := by simp only [comp_apply, h.map_add_one, hθ]
  range_eq := by
    rw [← h.range_eq, ← range_comp]
    exact congrArg range (funext fun t => hΦ _)
  eq_imp t t' e := h.eq_imp t t' (φ.injective (by rwa [← hΦ, ← hΦ]))

/-- A lift of a homeomorphism carries the deck transformations of a vertex to those of its
image. -/
theorem map_mem_deckSet {φ : S ≃ₜ S} {Φ : X ≃ₜ X} {θ : G ≃* G}
    (hΦ : ∀ x, p (Φ x) = φ (p x)) (hθ : ∀ δ x, Φ (δ • x) = θ δ • Φ x)
    {v : EssentialCurveClass S} {γ : G} (hγ : γ ∈ deckSet G p v) :
    θ γ ∈ deckSet G p (curveGraphMap S φ v) := by
  obtain ⟨C, hC, L, h⟩ := hγ
  exact ⟨φ '' C, EssentialCurveClass.mem_map hC, _, h.map hΦ hθ⟩

/-- The inverse lift carries the deck transformations of a vertex to those of its preimage. -/
theorem symm_map_mem_deckSet {φ : S ≃ₜ S} {Φ : X ≃ₜ X} {θ : G ≃* G}
    (hΦ : ∀ x, p (Φ x) = φ (p x)) (hθ : ∀ δ x, Φ (δ • x) = θ δ • Φ x)
    {v : EssentialCurveClass S} {γ : G} (hγ : γ ∈ deckSet G p v) :
    θ.symm γ ∈ deckSet G p ((curveGraphMap S φ).symm v) := by
  have h := map_mem_deckSet (φ := φ.symm) (Φ := Φ.symm) (θ := θ.symm)
    (fun x => φ.injective (by rw [← hΦ, Φ.apply_symm_apply, φ.apply_symm_apply]))
    (fun δ x => Φ.injective (by rw [hθ, Φ.apply_symm_apply, θ.apply_symm_apply,
      Φ.apply_symm_apply])) hγ
  rwa [show φ.symm = φ⁻¹ from rfl, map_inv] at h

/-- **Neighbours have periodic lines with disjoint translates.** -/
theorem exists_disjoint_lines (hp : IsQuotientCoveringMap p G) {v w : EssentialCurveClass S}
    (hvw : (curveGraph S).Adj v w) {α β : G} (hα : α ∈ deckSet G p v)
    (hβ : β ∈ deckSet G p w) :
    ∃ L L' : ℝ → X, Continuous L ∧ Continuous L' ∧ (∀ t, L (t + 1) = α • L t) ∧
      (∀ t, L' (t + 1) = β • L' t) ∧ ∀ a : G, Disjoint (range L) ((a • ·) '' range L') := by
  obtain ⟨-, C, D, ⟨hC, rfl⟩, ⟨hD, rfl⟩, hCD⟩ := hvw
  obtain ⟨C₀, ⟨hC₀, e⟩, L₀, h₀⟩ := hα
  obtain ⟨D₀, ⟨hD₀, e'⟩, L₁, h₁⟩ := hβ
  obtain ⟨L, h⟩ := h₀.exists_of_isotopicB hp
    ((MulticurveClass.mk_eq_mk_iff _ _).1 (congrArg Subtype.val e))
  obtain ⟨L', h'⟩ := h₁.exists_of_isotopicB hp
    ((MulticurveClass.mk_eq_mk_iff _ _).1 (congrArg Subtype.val e'))
  refine ⟨L, L', h.continuous, h'.continuous, h.map_add_one, h'.map_add_one,
    fun a => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
  exact Set.disjoint_left.1 hCD (h.range_eq.subset (mem_range_self t))
    (h'.range_eq.subset ⟨s, (hp.map_smul a).symm.trans (congrArg p e)⟩)

/-- The deck transformations of a vertex are conjugate up to inversion. -/
theorem exists_conj_eq_of_mem_deckSet [T2Space S] (hp : IsQuotientCoveringMap p G)
    {v : EssentialCurveClass S} {γ γ' : G} (hγ : γ ∈ deckSet G p v)
    (hγ' : γ' ∈ deckSet G p v) : ∃ j, γ' = j * γ * j⁻¹ ∨ γ' = j * γ⁻¹ * j⁻¹ := by
  obtain ⟨C, hC, L, h⟩ := hγ
  obtain ⟨D, hD, L', h'⟩ := hγ'
  exact h.exists_conj_eq_of_mem h' hp hC hD

/-- The deck transformations of a vertex have infinite order. -/
theorem not_isOfFinOrder_of_mem_deckSet [SimplyConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) (hS : IsPuncturedSurface ι g n)
    {v : EssentialCurveClass S} {γ : G} (hγ : γ ∈ deckSet G p v) : ¬ IsOfFinOrder γ := by
  obtain ⟨C, ⟨hC, -⟩, L, h⟩ := hγ
  exact h.not_isOfFinOrder hp hS hC

/-- The deck transformations of a vertex fix no cusp. -/
theorem not_fixes_of_mem_deckSet [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) (hS : IsPuncturedSurface ι g n) (h3 : 3 ≤ 2 * g + n)
    {D : FlatCover G X} {q : D.Special} (hcusp : ∀ K : Set S, IsCompact K →
      ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p (D.quarter q k z) ∉ K)
    {v : EssentialCurveClass S} {γ : G} (hγ : γ ∈ deckSet G p v) : ¬ D.Fixes γ q := by
  obtain ⟨C, ⟨hC, -⟩, L, h⟩ := hγ
  exact h.not_fixes hp hS h3 hC hcusp

/-- **The cusps of the cover of a flat model project outside every compact set.** -/
theorem FlatModel.exists_quarter_notMem {X S G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [MulAction G X] {p : X → S} (M : FlatModel S) (hp : IsQuotientCoveringMap p G)
    [SimplyConnectedSpace X] [T2Space S] [Countable G] [LocallyCompactSpace X]
    (hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0)
    {q : (M.cover hp hδ).Special} (hq : (M.cover hp hδ).point q = none) {K : Set S}
    (hK : IsCompact K) :
    ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p ((M.cover hp hδ).quarter q k z) ∉ K := by
  have hq' : M.point q.1 = none :=
    (M.starLift_spec hp q.1).2.2.2.1.symm.trans
      (by rw [Option.map_eq_none_iff.1 hq, Option.map_none])
  obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact q.1 hq' K hK
  refine ⟨min s M.radius, lt_min hs M.radius_pos, fun k z hz => ?_⟩
  change p (M.liftQuarter hp q k z) ∉ K
  rw [M.map_liftQuarter hp q k ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le (min_le_right _ _)⟩]
  exact h _ ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2.trans_le (min_le_left _ _)⟩ _

end Surface
