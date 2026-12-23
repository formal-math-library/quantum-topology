/-
A region of an infinite complex which meets every translate of a pattern of bounded weight.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Carry

/-!
# Finite regions around connected patterns

In a locally finite set of tetrahedra a finite complex contains the full star of a pattern if it
has all tetrahedra at the edges of the points. A connected pattern with `n` points keeps within
`n` steps of any of its vertices, so if translations of the vertices take every vertex into a
finite set `U`, then a translation takes each such pattern into the star of the `n`th spread of
`U`.

## Main definitions

* `EquivariantSphere.starComplex`: the tetrahedra at a finite set of vertices.
* `EquivariantSphere.spread`: the vertices of those tetrahedra.
* `EquivariantSphere.IsFull`: a pattern with all tetrahedra at its edges in its complex.

## Main results

* `EquivariantSphere.exists_carry_into_spread`: a connected pattern is moved into one region.
-/

open Finset

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} {T : Set (Finset V)} (hT : ∀ s ∈ T, s.card = 4)
  (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite)

/-- The complex of the tetrahedra at a finite set of vertices. -/
def starComplex (U : Finset V) : TetraComplex V :=
  letI := Classical.decEq V
  ⟨U.biUnion fun v => (hfin v).toFinset, fun s hs => by
    obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hs
    exact hT s ((hfin v).mem_toFinset.1 hv).1⟩

/-- The tetrahedra of a star. -/
theorem mem_starComplex {U s : Finset V} :
    s ∈ (starComplex hT hfin U).tets ↔ s ∈ T ∧ ∃ v ∈ U, v ∈ s := by
  simp only [starComplex, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hs, hvs⟩ => ⟨hs, v, hv, hvs⟩, fun ⟨hs, v, hv, hvs⟩ => ⟨v, hv, hs, hvs⟩⟩

/-- A set of vertices with those of all tetrahedra at it. -/
def spread (U : Finset V) : Finset V :=
  letI := Classical.decEq V
  U ∪ (starComplex hT hfin U).tets.biUnion id

/-- A spread set contains the set. -/
theorem subset_spread (U : Finset V) : U ⊆ spread hT hfin U := fun v hv => by
  classical
  exact Finset.mem_union_left _ hv

/-- A tetrahedron at a set lies in its spread. -/
theorem tet_subset_spread {U s : Finset V} (hs : s ∈ T) {v : V} (hv : v ∈ U) (hvs : v ∈ s) :
    s ⊆ spread hT hfin U := fun w hw => by
  classical
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨s, (mem_starComplex hT hfin).2 ⟨hs, v, hv, hvs⟩, hw⟩)

/-- Spreads grow. -/
theorem monotone_spread_iterate (U : Finset V) : Monotone fun n => (spread hT hfin)^[n] U :=
  monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact subset_spread hT hfin _

variable [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- A pattern is full in `T` when its complex consists of tetrahedra of `T` and has all of those at
the edges of its points. -/
structure IsFull (T : Set (Finset V)) (P : K.Pattern) : Prop where
  subset : ∀ s ∈ K.tets, s ∈ T
  complete : ∀ x ∈ P.pts, ∀ s ∈ T, x.1 ⊆ s → s ∈ K.tets

/-- A pattern in a star is full if its edges meet the set. -/
theorem isFull_starComplex {U : Finset V} {P : (starComplex hT hfin U).Pattern}
    (h : ∀ x ∈ P.pts, ∃ v ∈ U, v ∈ x.1) : IsFull T P :=
  ⟨fun _ hs => ((mem_starComplex hT hfin).1 hs).1, fun x hx _ hs hxs =>
    let ⟨v, hv, hvx⟩ := h x hx
    (mem_starComplex hT hfin).2 ⟨hs, v, hv, hxs hvx⟩⟩

/-- **Bounded spreading**: a connected pattern with at most `n` points has all its edges in the
`n`th spread of a set that meets one of them. -/
theorem subset_spread_of_isConnected (hK : ∀ s ∈ K.tets, s ∈ T) (hc : P.IsConnected)
    {U : Finset V} {x₀ : Finset V × ℤ} (hx₀ : x₀ ∈ P.pts) {v₀ : V} (hv₀ : v₀ ∈ x₀.1)
    (hU : v₀ ∈ U) {n : ℕ} (hn : P.weight ≤ n) :
    ∀ x ∈ P.pts, x.1 ⊆ (spread hT hfin)^[n] U := by
  classical
  let L : ℕ → Finset (Finset V × ℤ) := fun k =>
    {x ∈ P.pts | x.1 ⊆ (spread hT hfin)^[k + 1] U}
  have hmono : ∀ k, L k ⊆ L (k + 1) := fun k x hx => by
    obtain ⟨hx, hxs⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2
      ⟨hx, hxs.trans (monotone_spread_iterate hT hfin U (Nat.le_succ (k + 1)))⟩
  have hx₀L : ∀ k, x₀ ∈ L k := fun k => by
    obtain ⟨s, hs, hxs, -⟩ := K.mem_edges.1 (P.mem_edges x₀ hx₀)
    refine Finset.mem_filter.2 ⟨hx₀, hxs.trans ?_⟩
    rw [Function.iterate_succ_apply']
    exact tet_subset_spread hT hfin (hK s hs)
      (monotone_spread_iterate hT hfin U (Nat.zero_le k) hU) (hxs hv₀)
  -- a level closed under the arcs is everything
  have hstep : ∀ k, L k = L (k + 1) → L k = P.pts := by
    intro k hk
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun y hy => ?_
    have hclosed : ∀ F x, P.IsIncidence F x → x ∈ L k → P.partner F x ∈ L k := by
      intro F x hi hx
      obtain ⟨-, hxs⟩ := Finset.mem_filter.1 hx
      obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
      obtain ⟨v, hv⟩ := Finset.card_pos.1 ((P.card_fst hi.2.1).symm ▸ Nat.two_pos : 0 < x.1.card)
      rw [hk]
      refine Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans (hFs.trans ?_)⟩
      rw [Function.iterate_succ_apply']
      exact tet_subset_spread hT hfin (hK s hs) (hxs hv) (hFs (hi.2.2 hv))
    have heq := hc.2 (fun x => if x ∈ L k then 1 else 0) (fun F x hi => if_congr
      ⟨fun h => by simpa [hi.partner_partner] using hclosed F _ hi.partner h, hclosed F x hi⟩
      rfl rfl) x₀ hx₀ y hy
    by_contra hny
    simp [hx₀L k, hny] at heq
  have hgrow : ∀ k, L k = P.pts ∨ k + 1 ≤ (L k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Finset.card_pos.2 ⟨x₀, hx₀L 0⟩)
    | succ k ih =>
      by_cases hk : L k = L (k + 1)
      · exact Or.inl (hk ▸ hstep k hk)
      · rcases ih with ih | ih
        · exact Or.inl (Finset.Subset.antisymm (Finset.filter_subset _ _) (ih ▸ hmono k))
        · exact Or.inr (Nat.succ_le_of_lt (ih.trans_lt
            (Finset.card_lt_card ((hmono k).ssubset_of_ne hk))))
  intro x hx
  have hpos : 0 < P.weight := Finset.card_pos.2 ⟨x₀, hx₀⟩
  have hall : L (n - 1) = P.pts := (hgrow (n - 1)).elim id fun h =>
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hn.trans (by omega))
  have := (Finset.mem_filter.1 (hall.ge hx)).2
  rwa [show n - 1 + 1 = n by omega] at this

/-- A bijection of the vertices that keeps `T` and the order on each of its tetrahedra. -/
structure IsTranslation (T : Set (Finset V)) (f : V ≃ V) : Prop where
  mem_iff : ∀ s, f.finsetCongr s ∈ T ↔ s ∈ T
  mono : ∀ s ∈ T, StrictMonoOn f (s : Set V)

/-- A translation fits a full pattern into a star containing the moved tetrahedra at its edges. -/
theorem fits_starComplex {f : V ≃ V} (hf : IsTranslation T f) (hP : IsFull T P) {W : Finset V}
    (hW : ∀ x ∈ P.pts, ∃ v ∈ W, v ∈ f.finsetCongr x.1) :
    Fits P (starComplex hT hfin W) f := by
  refine ⟨fun x hx => ?_, fun x _ s hs => hf.mono s (hP.subset s (Finset.mem_filter.1 hs).1)⟩
  obtain ⟨v, hv, hvx⟩ := hW x hx
  ext q
  obtain ⟨s, rfl⟩ := f.finsetCongr.surjective q
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, TetraComplex.tetsAt, TetraComplex.tetsAt,
    Finset.mem_filter, Finset.mem_filter, mem_starComplex, hf.mem_iff, finsetCongr_subset]
  exact ⟨fun h => ⟨hP.complete x hx s h.1.1 h.2, h.2⟩, fun h =>
    ⟨⟨hP.subset s h.1, v, hv, (finsetCongr_subset f).2 h.2 hvx⟩, h.2⟩⟩

/-- A carried pattern in a star is full. -/
theorem isFull_carry_starComplex {f : V ≃ V} {W : Finset V}
    (hfit : Fits P (starComplex hT hfin W) f)
    (hW : ∀ x ∈ P.pts, ∃ v ∈ W, v ∈ f.finsetCongr x.1) : IsFull T (carry hfit) :=
  isFull_starComplex hT hfin fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact hW x hx

/-- **Every connected pattern of weight at most `n` is moved into one finite region.** -/
theorem exists_carry_into_spread {U : Finset V}
    (hU : ∀ v, ∃ f, IsTranslation T f ∧ f v ∈ U) {n : ℕ} (hP : IsFull T P)
    (hc : P.IsConnected) (hn : P.weight ≤ n) :
    ∃ f, IsTranslation T f ∧
      ∃ hfit : Fits P (starComplex hT hfin ((spread hT hfin)^[n] U)) f,
        IsFull T (carry hfit) := by
  obtain ⟨x₀, hx₀⟩ := hc.1
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 ((P.card_fst hx₀).symm ▸ Nat.two_pos : 0 < x₀.1.card)
  obtain ⟨f, hf, hfv⟩ := hU v₀
  -- a vertex of every moved edge lies in the region
  suffices hW : ∀ x ∈ P.pts, ∃ v ∈ (spread hT hfin)^[n] U, v ∈ f.finsetCongr x.1 from
    ⟨f, hf, _, isFull_carry_starComplex hT hfin (fits_starComplex hT hfin hf hP hW) hW⟩
  intro x hx
  classical
  -- all moved edges lie in a star around them
  let W₀ : Finset V := P.pts.biUnion fun y => f.finsetCongr y.1
  have hne : ∀ y ∈ P.pts, ∃ v ∈ W₀, v ∈ f.finsetCongr y.1 := fun y hy => by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 ((P.card_fst hy).symm ▸ Nat.two_pos : 0 < y.1.card)
    exact ⟨f v, Finset.mem_biUnion.2 ⟨y, hy, (apply_mem_finsetCongr f).2 hv⟩,
      (apply_mem_finsetCongr f).2 hv⟩
  have hfit := fits_starComplex hT hfin hf hP hne
  have hall := subset_spread_of_isConnected hT hfin (U := U)
    (fun s hs => ((mem_starComplex hT hfin).1 hs).1) (hfit.isConnected_carry hc)
    (hfit.movePoint_mem_carry.2 hx₀) ((apply_mem_finsetCongr f).2 hv₀) hfv
    (hfit.weight_carry.trans_le hn)
  obtain ⟨v, hv⟩ := Finset.card_pos.1 ((P.card_fst hx).symm ▸ Nat.two_pos : 0 < x.1.card)
  exact ⟨f v, hall _ (hfit.movePoint_mem_carry.2 hx) ((apply_mem_finsetCongr f).2 hv),
    (apply_mem_finsetCongr f).2 hv⟩

end EquivariantSphere

end
