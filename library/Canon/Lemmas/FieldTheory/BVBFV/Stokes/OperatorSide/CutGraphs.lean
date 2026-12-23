/-
The graphs on the list with two residual coordinates in front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdge

/-!
# The graphs with the two new coordinates

Every graph on `z⁺ :: z :: l` comes from exactly one cuttable edge on `l`, which is an edge of a
graph or a short loop at a bulk vertex.

## Main definitions

* `BVBFV.cuttableEdges`: the joins with a cuttable edge of one component.

## Main results

* `BVBFV.exists_cutGraph_eq`, `BVBFV.cutGraph_injective`
* `BVBFV.sum_isGraph_cutList`
* `BVBFV.IsCuttable.isGraph_or_loop`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point} {j : ι} {r : G.Res}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A position of the longer list is one of the new ones or one of the list. -/
theorem cutPosition_cases (a : Fin (cutList l j r).length) :
    (∃ c, a = cutPosition l j r c) ∨ a = 0 ∨ a = Fin.succ 0 := by
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun b => ?_) a
  refine Fin.cases (Or.inr (Or.inr rfl)) (fun c => Or.inl ⟨c, rfl⟩) b

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The new positions are none of the list. -/
theorem cutPosition_ne (c : Fin l.length) :
    cutPosition l j r c ≠ 0 ∧ cutPosition l j r c ≠ Fin.succ 0 := by
  constructor <;> simp [cutPosition, Fin.ext_iff]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Every graph on the longer list comes from a cuttable edge.** -/
theorem exists_cutGraph_eq
    {P' : HalfEdge V G τ (cutList l j r) → HalfEdge V G τ (cutList l j r) ⊕ Fin (cutList l j r).length}
    (hP : IsGraph V G τ (cutList l j r) P') :
    ∃ P g g', IsCuttable P g g' j ∧ cutGraph P g g' j r = P' := by
  classical
  set ρ := cutRelabel V (G := G) (τ := τ) (l := l) j r
  have hfield : ∀ h, (ρ h).field = h.field := field_relabel _ _
  obtain ⟨u, hu, hu'⟩ := hP.2.2 (Fin.succ 0) rfl
  obtain ⟨v, hv, hv'⟩ := hP.2.2 0 rfl
  obtain ⟨g, rfl⟩ := ρ.surjective u
  obtain ⟨g', rfl⟩ := ρ.surjective v
  have hgA : g.field = Sum.inl j := by
    obtain ⟨i, r', h | h⟩ := hP.2.1 _ _ hu
    · cases (Sum.inl.inj h.2 : ((true, j, r) : Bool × ι × G.Res) = (true, i, r'))
      rw [← hfield g]; exact h.1
    · cases (Sum.inl.inj h.2 : ((true, j, r) : Bool × ι × G.Res) = (false, i, r'))
  have hgB : g'.field = Sum.inr j := by
    obtain ⟨i, r', h | h⟩ := hP.2.1 _ _ hv
    · cases (Sum.inl.inj h.2 : ((false, j, r) : Bool × ι × G.Res) = (true, i, r'))
    · cases (Sum.inl.inj h.2 : ((false, j, r) : Bool × ι × G.Res) = (false, i, r'))
      rw [← hfield g']; exact h.1
  have hne : g' ≠ g := fun he => by rw [he, hgA] at hgB; cases hgB
  have hdrop : ∀ h, h ≠ g → h ≠ g' → ∃ e : HalfEdge V G τ l ⊕ Fin l.length,
      P' (ρ h) = Sum.map ρ (cutPosition l j r) e := by
    intro h h₁ h₂
    rcases e : P' (ρ h) with u | a
    · exact ⟨Sum.inl (ρ.symm u), by simp⟩
    · rcases cutPosition_cases a with ⟨c, rfl⟩ | rfl | rfl
      · exact ⟨Sum.inr c, rfl⟩
      · exact absurd (ρ.injective (hv' _ e)) h₂
      · exact absurd (ρ.injective (hu' _ e)) h₁
  choose Q hQ using hdrop
  let P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length := fun h =>
    if h₁ : h = g then Sum.inl g' else if h₂ : h = g' then Sum.inl g else Q h h₁ h₂
  have hPne : ∀ h, h ≠ g → h ≠ g' → P' (ρ h) = Sum.map ρ (cutPosition l j r) (P h) := by
    intro h h₁ h₂
    simp only [P, dif_neg h₁, dif_neg h₂, hQ h h₁ h₂]
  have hinl : ∀ h h', h ≠ g → h ≠ g' → P h = Sum.inl h' → P' (ρ h) = Sum.inl (ρ h') :=
    fun h h' h₁ h₂ e => by rw [hPne h h₁ h₂, e]; rfl
  refine ⟨P, g, g', ⟨by simp [P], by simp [P, hne], hgA, hgB, fun h h' h₁ h₂ e => ?_,
    fun h a e => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨e', hj⟩ := hP.1 _ _ (hinl h h' h₁ h₂ e)
    have m₁ : h' ≠ g := fun he => by rw [he, hu] at e'; cases e'
    have m₂ : h' ≠ g' := fun he => by rw [he, hv] at e'; cases e'
    refine ⟨?_, (canJoin_relabel boundaryPositions_cutList block_cutList h h').mp hj⟩
    rw [hPne h' m₁ m₂] at e'
    rcases hPh : P h' with u | c <;> rw [hPh] at e'
    · rw [ρ.injective (Sum.inl.inj e')]
    · cases e'
  · have h₁ : h ≠ g := fun he => by simp [P, he] at e
    have h₂ : h ≠ g' := fun he => by simp [P, he, hne] at e
    obtain ⟨i, r', hl⟩ := hP.2.1 (ρ h) (cutPosition l j r a) (by rw [hPne h h₁ h₂, e]; rfl)
    exact ⟨i, r', by rwa [hfield h] at hl⟩
  · obtain ⟨u, e, hu₂⟩ := hP.2.2 (cutPosition l j r a) ha
    obtain ⟨h, rfl⟩ := ρ.surjective u
    have h₁ : h ≠ g := fun he => by
      rw [he, hu] at e; exact (cutPosition_ne a).2 (Sum.inr.inj e).symm
    have h₂ : h ≠ g' := fun he => by
      rw [he, hv] at e; exact (cutPosition_ne a).1 (Sum.inr.inj e).symm
    refine ⟨h, ?_, fun q hq => ?_⟩
    · rw [hPne h h₁ h₂] at e
      rcases hPh : P h with u | c <;> rw [hPh] at e
      · cases e
      · simpa [cutPosition, Fin.ext_iff] using Sum.inr.inj e
    · have q₁ : q ≠ g := fun he => by simp [P, he] at hq
      have q₂ : q ≠ g' := fun he => by simp [P, he, hne] at hq
      exact ρ.injective (hu₂ _ (show P' (ρ q) = _ by rw [hPne q q₁ q₂, hq]; rfl))
  · funext u
    obtain ⟨h, rfl⟩ := ρ.surjective u
    rcases eq_or_ne h g with rfl | h₁
    · rw [cutGraph_left, hu]
    rcases eq_or_ne h g' with rfl | h₂
    · rw [cutGraph_right hne, hv]
    rw [cutGraph_of_ne h₁ h₂, hPne h h₁ h₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A cut graph determines the edge and the joins. -/
theorem cutGraph_injective {P Q : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {g g' u u' : HalfEdge V G τ l} (hP : IsCuttable P g g' j) (hQ : IsCuttable Q u u' j)
    (h : cutGraph P g g' j r = cutGraph Q u u' j r) : P = Q ∧ g = u ∧ g' = u' := by
  set ρ := cutRelabel V (G := G) (τ := τ) (l := l) j r
  have hPg := isGraph_cutGraph (r := r) hP
  have e₁ : ρ g = ρ u := (hPg.2.2 (Fin.succ 0) rfl).unique cutGraph_left
    (by rw [h]; exact cutGraph_left)
  have e₀ : ρ g' = ρ u' := (hPg.2.2 0 rfl).unique (cutGraph_right hP.ne)
    (by rw [h]; exact cutGraph_right hQ.ne)
  obtain rfl := ρ.injective e₁
  obtain rfl := ρ.injective e₀
  refine ⟨funext fun a => ?_, rfl, rfl⟩
  rcases eq_or_ne a g with rfl | n₁
  · rw [hP.forward, hQ.forward]
  rcases eq_or_ne a g' with rfl | n₂
  · rw [hP.backward, hQ.backward]
  have ha := congrFun h (ρ a)
  rw [cutGraph_of_ne n₁ n₂, cutGraph_of_ne n₁ n₂] at ha
  refine (Function.Injective.sumMap ρ.injective ?_) ha
  intro c c' e
  simpa [cutPosition, Fin.ext_iff] using e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A cuttable edge is one of a graph or joins two fields at one bulk vertex. -/
theorem IsCuttable.isGraph_or_loop {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {g g' : HalfEdge V G τ l} (hc : IsCuttable P g g' j) :
    IsGraph V G τ l P ↔ ¬∃ q q', g = Sum.inl q ∧ g' = Sum.inl q' ∧ q.1 = q'.1 := by
  constructor
  · rintro hP ⟨q, q', rfl, rfl, e⟩
    exact (hP.1 _ _ hc.forward).2.2 q q' rfl rfl e
  · intro hno
    refine ⟨fun h h' e => ?_, hc.leaf, hc.covered⟩
    rcases eq_or_ne h g with rfl | n₁
    · rw [hc.forward] at e
      cases e
      exact ⟨hc.backward, Or.inl ⟨j, hc.field_left, hc.field_right⟩,
        fun q q' e₁ e₂ e₃ => hno ⟨q, q', e₁, e₂, e₃⟩⟩
    rcases eq_or_ne h g' with rfl | n₂
    · rw [hc.backward] at e
      cases e
      exact ⟨hc.forward, Or.inr ⟨j, hc.field_right, hc.field_left⟩,
        fun q q' e₁ e₂ e₃ => hno ⟨q', q, e₂, e₁, e₃.symm⟩⟩
    exact hc.join h h' n₁ n₂ e

open Classical in
variable (V τ l j) in
/-- The joins with a cuttable edge of the component `j`. -/
def cuttableEdges :
    Finset ((HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ×
      HalfEdge V G τ l × HalfEdge V G τ l) :=
  Finset.univ.filter fun t => IsCuttable t.1 t.2.1 t.2.2 j

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The graphs on the longer list** are the cut cuttable edges. -/
theorem sum_isGraph_cutList {A : Type*} [AddCommMonoid A]
    (F : (HalfEdge V G τ (cutList l j r) →
      HalfEdge V G τ (cutList l j r) ⊕ Fin (cutList l j r).length) → A) :
    ∑ P' ∈ Finset.univ.filter (IsGraph V G τ (cutList l j r)), F P' =
      ∑ t ∈ cuttableEdges V τ l j, F (cutGraph t.1 t.2.1 t.2.2 j r) := by
  symm
  refine Finset.sum_bij (fun t _ => cutGraph t.1 t.2.1 t.2.2 j r) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isGraph_cutGraph (Finset.mem_filter.mp ht).2⟩
  · intro s hs t ht e
    obtain ⟨e₁, e₂, e₃⟩ :=
      cutGraph_injective (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 e
    exact Prod.ext e₁ (Prod.ext e₂ e₃)
  · intro P' hP'
    obtain ⟨P, g, g', hc, e⟩ := exists_cutGraph_eq (Finset.mem_filter.mp hP').2
    exact ⟨(P, g, g'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, e⟩

end BVBFV
