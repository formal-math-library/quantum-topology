/-
Pieces off a family of circles, their marked points and thin neighbourhoods of segments.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairFrame
import Canon.Lemmas.FloerAnalysis.BP.SegmentTube

/-!
# Pieces with marked points

A change of a family of circles that keeps every configuration of one marked point in each piece
keeps the points of one piece together, and with them the property that each piece holds one
point of a given set.  A connected set stays connected without a relatively closed subset that
has a neighbourhood with connected rest, and a segment that meets a family of circles only where
one of them is a vertical line has a thin rectangle with the same property.

## Main results

* `FloerAnalysis.BP.HasPointEach.of_pieces`, `FloerAnalysis.BP.mem_component_of_pieces`.
* `FloerAnalysis.BP.isPreconnected_diff_of_relNeighbourhood`.
* `FloerAnalysis.BP.IsDisc.exists_vertical_tube`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X] {n n' k : ℕ} {γ : Fin n → Circle → X}
  {γ' : Fin n' → Circle → X} {P Z : Set X}

/-- One point of `Z` in each piece is kept by a change of circles that keeps every configuration
of one marked point in each piece. -/
theorem HasPointEach.of_pieces (h : HasPointEach γ Z) (hZ : Z.Finite) (hZP : Z ⊆ P)
    (hpc : ∀ (k : ℕ) (v : Fin k → X), (∀ m, v m ∈ P) →
      (∀ q ∉ ⋃ l, range (γ l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q) →
      ∀ q ∉ ⋃ l, range (γ' l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ q) :
    HasPointEach γ' Z := by
  set e := hZ.toFinset.equivFin
  set v : Fin hZ.toFinset.card → X := fun m => (e.symm m : X)
  have hv : ∀ C : Set X, (∃! m, v m ∈ C) ↔ ∃! x, x ∈ Z ∧ x ∈ C := fun C => by
    constructor
    · rintro ⟨m, hm, hu⟩
      refine ⟨v m, ⟨hZ.mem_toFinset.1 (e.symm m).2, hm⟩, fun x ⟨hx, hxC⟩ => ?_⟩
      obtain ⟨m', hm'⟩ : ∃ m', v m' = x := ⟨e ⟨x, hZ.mem_toFinset.2 hx⟩, by simp [v]⟩
      rw [← hm', hu m' (show v m' ∈ C from hm'.symm ▸ hxC)]
    · rintro ⟨x, ⟨hx, hxC⟩, hu⟩
      refine ⟨e ⟨x, hZ.mem_toFinset.2 hx⟩, by simpa [v] using hxC, fun m hm => ?_⟩
      have := hu (v m) ⟨hZ.mem_toFinset.1 (e.symm m).2, hm⟩
      exact e.symm.injective (Subtype.ext (by simpa [v] using this))
  intro q hq
  exact (hv _).1 (hpc _ v (fun m => hZP (hZ.mem_toFinset.1 (e.symm m).2))
    (fun q hq => (hv _).2 (h q hq)) q hq)

/-- A marked point stays in the piece of its basepoint. -/
theorem mem_component_of_pieces {w : Fin k → X} (hw : ∀ m, w m ∈ P)
    (hpc : ∀ (k : ℕ) (v : Fin k → X), (∀ m, v m ∈ P) →
      (∀ q ∉ ⋃ l, range (γ l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q) →
      ∀ q ∉ ⋃ l, range (γ' l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ q)
    (hold : ∀ q ∉ ⋃ l, range (γ l), ∃! m, w m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q)
    (hnew : ∀ q ∉ ⋃ l, range (γ' l), ∃! m, w m ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ q)
    {m : Fin k} {x : X} (hx : x ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (w m)) (hxP : x ∈ P)
    (hx' : x ∉ ⋃ l, range (γ' l)) : x ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ (w m) := by
  classical
  set v : Fin k → X := update w m x
  have hvP : ∀ l, v l ∈ P := fun l => by
    rcases eq_or_ne l m with rfl | hl
    · simpa [v] using hxP
    · simpa [v, hl] using hw l
  have hvold : ∀ q ∉ ⋃ l, range (γ l), ∃! l, v l ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q :=
    fun q hq => by
      refine (existsUnique_congr fun l => ?_).1 (hold q hq)
      rcases eq_or_ne l m with rfl | hl
      · simp only [v, update_self]
        constructor
        · exact fun h => connectedComponentIn_eq h ▸ hx
        · intro h
          rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hx]
          exact mem_connectedComponentIn
            (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩)
      · simp [v, hl]
  have hxC : x ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ x := mem_connectedComponentIn hx'
  obtain ⟨l, hl, -⟩ := hnew x hx'
  obtain ⟨l', -, hu'⟩ := hpc k v hvP hvold x hx'
  obtain rfl : l = m := by
    by_contra hlm
    have h1 := hu' l (by simpa [v, hlm] using hl)
    have h2 := hu' m (by simpa [v] using hxC)
    exact hlm (h1.trans h2.symm)
  rwa [← connectedComponentIn_eq hl]

/-- The piece of a point of `Z` holds no other point of `Z`. -/
theorem HasPointEach.eq_of_mem (h : HasPointEach γ Z) {p x y : X} (hx : x ∈ Z) (hy : y ∈ Z)
    (hxp : x ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p)
    (hyp : y ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p) : x = y :=
  (h p (connectedComponentIn_nonempty_iff.1 ⟨x, hxp⟩)).unique ⟨hx, hxp⟩ ⟨hy, hyp⟩

/-- A connected set stays connected without a subset that is relatively closed, lies in an open
subset and leaves this subset connected. -/
theorem isPreconnected_diff_of_relNeighbourhood {U K N : Set X} (hU : IsPreconnected U)
    (hK : closure K ∩ U ⊆ K) (hN : IsOpen N) (hKN : K ∩ U ⊆ N) (hNU : N ⊆ U)
    (hNK : IsPreconnected (N \ K)) : IsPreconnected (U \ K) := by
  rw [isPreconnected_iff_subset_of_disjoint] at hU hNK ⊢
  have key : ∀ u v, IsOpen u → IsOpen v → U \ K ⊆ u ∪ v → (U \ K) ∩ (u ∩ v) = ∅ →
      N \ K ⊆ u → U \ K ⊆ u ∨ U \ K ⊆ v := by
    intro u v hu hv hsub hne hNu
    have hcl : ∀ {x}, x ∈ U → x ∉ K → x ∉ closure K := fun hxU hxK h => hxK (hK ⟨h, hxU⟩)
    have hcov : U ⊆ u ∪ N ∪ v \ closure K := fun x hx => by
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKN ⟨hxK, hx⟩))
      · rcases hsub ⟨hx, hxK⟩ with h | h
        exacts [Or.inl (Or.inl h), Or.inr ⟨h, hcl hx hxK⟩]
    have hdis : U ∩ ((u ∪ N) ∩ (v \ closure K)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨hxU, hxu, hxv, hxK⟩ => by
        have hxK' : x ∉ K := fun h => hxK (subset_closure h)
        exact notMem_empty x (hne ▸ ⟨⟨hxU, hxK'⟩, hxu.elim id fun hxN => hNu ⟨hxN, hxK'⟩, hxv⟩)
    rcases hU (u ∪ N) (v \ closure K) (hu.union hN) (hv.sdiff isClosed_closure) hcov hdis
      with h | h
    · exact Or.inl fun x hx => (h hx.1).elim id fun hxN => hNu ⟨hxN, hx.2⟩
    · exact Or.inr fun x hx => (h hx.1).1
  intro u v hu hv hsub hne
  have hne' : (N \ K) ∩ (u ∩ v) = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxuv⟩ =>
    notMem_empty x (hne ▸ ⟨⟨hNU hx.1, hx.2⟩, hxuv⟩)
  rcases hNK u v hu hv (fun x hx => hsub ⟨hNU hx.1, hx.2⟩) hne' with h | h
  · exact key u v hu hv hsub hne h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

/-- A segment of the axis of a disc that meets finitely many disjoint closed circles only at `x₀`,
where one of them is the vertical line, has a thin rectangle with the same property. -/
theorem IsDisc.exists_vertical_tube [ChartedSpace ℂ X] {Φ : ℂ → X} {O : Set ℂ}
    (h : IsDisc Φ O) {a b x₀ : ℝ} (hab : a ≤ b) (hmem : ∀ x ∈ Icc a b, (x : ℂ) ∈ O)
    (hclosed : ∀ l, IsClosed (range (γ l)))
    (hdis : Pairwise fun l l' => Disjoint (range (γ l)) (range (γ l')))
    (honly : ∀ x ∈ Icc a b, Φ x ∈ ⋃ l, range (γ l) → x = x₀) {i : Fin n}
    (hcross : ∀ᶠ z in 𝓝 (x₀ : ℂ), Φ z ∈ range (γ i) ↔ z.re = x₀) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc (a - δ) (b + δ) → |z.im| ≤ δ →
      z ∈ O ∧ (Φ z ∈ ⋃ l, range (γ l) → z.re = x₀ ∧ Φ z ∈ range (γ i)) := by
  refine h.exists_tube hab hmem fun x hx => ?_
  have hcont : ContinuousAt Φ x :=
    h.contMDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds (hmem x hx))
  rcases eq_or_ne x x₀ with rfl | hne
  · have hi : Φ x ∈ range (γ i) := (hcross.self_of_nhds).2 rfl
    have hoff : ∀ᶠ z in 𝓝 (x : ℂ), ∀ l, l ≠ i → Φ z ∉ range (γ l) :=
      eventually_all.2 fun l => by
        rcases eq_or_ne l i with rfl | hl
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · filter_upwards [hcont.eventually ((hclosed l).isOpen_compl.mem_nhds
            fun hm => disjoint_left.1 (hdis hl) hm hi)] with z hz using fun _ => hz
    filter_upwards [hcross, hoff] with z hz hz' hzC
    obtain ⟨l, hl⟩ := mem_iUnion.1 hzC
    obtain rfl : l = i := by_contra fun e => hz' l e hl
    exact ⟨hz.1 hl, hl⟩
  · filter_upwards [hcont.eventually ((isClosed_iUnion_of_finite hclosed).isOpen_compl.mem_nhds
      fun hm => hne (honly x hx hm))] with z hz hzC using absurd hzC hz

end FloerAnalysis.BP

end
