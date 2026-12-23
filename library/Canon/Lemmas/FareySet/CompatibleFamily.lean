import Canon.Lemmas.FareySet.CombingTermination
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.SurfaceLift
import Mathlib.Logic.Relation

/-!
# Families of pairwise compatible arcs and ideal triangulations

Let `T` be an ideal triangulation of a surface, recorded on its Farey set. An arc that does not
cross itself is a pair of distinct cusps that crosses none of its translates; two arcs are
compatible when no translate of one crosses the other. This file shows that every family of
pairwise compatible arcs consists of edges of a triangulation that diagonal exchanges lead to
from `T`.

The proof straightens one arc at a time: while the arc `x y` is not an edge, the far side of the
first triangle it meets is exchanged, which lowers the count of
`FareySet.IdealTriangulation.IsFirstTriangle.exists_ncard_crossed_lt` and keeps every edge that
is compatible with `x y`.

## Main results

* `FareySet.IdealTriangulation.exists_reflTransGen_forall_isEdge_of_compatible`: pairwise
  compatible arcs are edges of one triangulation, reached from `T` by diagonal exchanges.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- An arc that crosses none of its translates is an edge of a triangulation reached by diagonal
exchanges that keep every edge compatible with it. -/
theorem exists_reflTransGen_isEdge (T : IdealTriangulation G p cusp ι) {x y : C} (hxy : x ≠ y)
    (hs : ∀ g : G, ¬ Crosses s(x, y) s(g • x, g • y)) :
    ∃ U, Relation.ReflTransGen
        (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      U.IsEdge s(x, y) ∧
      ∀ t, T.IsEdge t → (∀ g : G, ¬ Crosses s(x, y) (Sym2.map (fun c => g • c) t)) →
        U.IsEdge t := by
  by_cases he : T.IsEdge s(x, y)
  · exact ⟨T, .refl, he, fun t ht _ => ht⟩
  obtain ⟨u, v, hft⟩ := T.exists_isFirstTriangle hxy he
  induction hn : {t : Sym2 C | T.IsEdge t ∧ Crosses s(x, y) t ∧ T.label t ≠ T.label s(x, u) ∧
      T.label t ≠ T.label s(x, v)}.ncard using Nat.strong_induction_on generalizing T u v with
  | _ n ih =>
    subst hn
    obtain ⟨k, hk⟩ := T.isEdge_iff_exists.mp hft.2.2.1
    obtain ⟨w, hq, -⟩ := hft.exists_isLiftedSquare
    obtain ⟨n1, n2, n3, n4⟩ := hft.label_side_ne hs hk hq
    obtain ⟨T', hf, -⟩ := hq.exists_isFlip hk n1 n2 n3 n4
    have hkeep : ∀ t, T.IsEdge t → (∀ g : G, ¬ Crosses s(x, y) (Sym2.map (fun c => g • c) t)) →
        T'.IsEdge t := by
      intro t ht hc
      refine hf.isEdge_of_label_ne ht fun h => ?_
      obtain ⟨g, rfl⟩ := (label_eq_some_iff_exists_smul hk t).mp h
      have h1 := hc g⁻¹
      rw [Sym2.map_mk, inv_smul_smul, inv_smul_smul] at h1
      exact h1 hft.crosses
    by_cases he' : T'.IsEdge s(x, y)
    · exact ⟨T', .single ⟨k, hf⟩, he', hkeep⟩
    obtain ⟨u', v', hft', hlt⟩ := hft.exists_ncard_crossed_lt hf hk hs he'
    obtain ⟨U, hU, hUe, hUk⟩ := ih _ hlt T' he' u' v' hft' rfl
    exact ⟨U, .head ⟨k, hf⟩ hU, hUe, fun t ht hc => hUk t (hkeep t ht hc) hc⟩

/-- Finitely many pairwise compatible arcs are edges of one triangulation reached by diagonal
exchanges. -/
theorem exists_reflTransGen_forall_isEdge (T : IdealTriangulation G p cusp ι)
    (F : Finset (Sym2 C)) (hF : ∀ s ∈ F, ¬ s.IsDiag)
    (hc : ∀ s ∈ F, ∀ t ∈ F, ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t)) :
    ∃ U, Relation.ReflTransGen
        (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      ∀ s ∈ F, U.IsEdge s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨T, .refl, by simp⟩
  | @insert s F hsF ih =>
    obtain ⟨U, hU, hUF⟩ := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
      fun t ht t' ht' => hc t (Finset.mem_insert_of_mem ht) t' (Finset.mem_insert_of_mem ht')
    have hs := Finset.mem_insert_self s F
    induction s using Sym2.ind with
    | _ x y =>
      obtain ⟨V, hV, hVe, hVk⟩ := U.exists_reflTransGen_isEdge (x := x) (y := y)
        (by simpa using hF _ hs) (fun g => by simpa using hc _ hs _ hs g)
      refine ⟨V, hU.trans hV, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hVe
      · exact hVk t (hUF t ht') (hc _ hs t ht)

/-- Pairwise compatible arcs that no element of `G` carries to one another are at most as many as
the edges of a triangulation. -/
theorem card_le_of_compatible (T : IdealTriangulation G p cusp ι) (F : Finset (Sym2 C))
    (hF : ∀ s ∈ F, ¬ s.IsDiag)
    (hc : ∀ s ∈ F, ∀ t ∈ F, ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t))
    (hne : ∀ s ∈ F, ∀ t ∈ F, ∀ g : G, Sym2.map (fun c => g • c) s = t → s = t) :
    F.card ≤ Nat.card ι := by
  obtain ⟨U, -, hU⟩ := T.exists_reflTransGen_forall_isEdge F hF hc
  have := U.finite_index
  choose f hf using fun s : F => U.isEdge_iff_exists.mp (hU s s.2)
  have hinj : Function.Injective f := fun s t hst => by
    obtain ⟨g, hg⟩ := U.exists_smul_eq _ _ _ (hf s) (hst ▸ hf t)
    exact Subtype.ext (hne s s.2 t t.2 g hg)
  calc F.card = Nat.card F := (Nat.card_eq_finsetCard F).symm
    _ ≤ Nat.card ι := Nat.card_le_card_of_injective f hinj

/-- Any set of pairwise compatible arcs consists of edges of one triangulation reached by
diagonal exchanges. -/
theorem exists_reflTransGen_forall_isEdge_of_compatible (T : IdealTriangulation G p cusp ι)
    {A : Set (Sym2 C)} (hA : ∀ s ∈ A, ¬ s.IsDiag)
    (hc : ∀ s ∈ A, ∀ t ∈ A, ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t)) :
    ∃ U, Relation.ReflTransGen
        (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      ∀ s ∈ A, U.IsEdge s := by
  classical
  let P : Finset (Sym2 C) → Prop := fun F =>
    ↑F ⊆ A ∧ ∀ s ∈ F, ∀ t ∈ F, ∀ g : G, Sym2.map (fun c => g • c) s = t → s = t
  have hcard : ∀ F, P F → F.card ≤ Nat.card ι := fun F hF => T.card_le_of_compatible F
    (fun s hs => hA s (hF.1 hs)) (fun s hs t ht => hc s (hF.1 hs) t (hF.1 ht)) hF.2
  -- the largest size of a set of representatives
  have hex : ∃ n, ∀ F, P F → F.card ≤ n := ⟨_, hcard⟩
  obtain ⟨F, hF, hFn⟩ : ∃ F, P F ∧ F.card = Nat.find hex := by
    by_contra h
    have h0 : P ∅ := ⟨by simp, by simp⟩
    have hlt : ∀ F, P F → F.card < Nat.find hex := fun F hF =>
      (Nat.find_spec hex F hF).lt_of_ne fun he => h ⟨F, hF, he⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (hlt ∅ h0))
    exact Nat.find_min hex (m := m) (by omega) fun F hF => by have := hlt F hF; omega
  obtain ⟨U, hU, hUF⟩ := T.exists_reflTransGen_forall_isEdge F (fun s hs => hA s (hF.1 hs))
    fun s hs t ht => hc s (hF.1 hs) t (hF.1 ht)
  refine ⟨U, hU, fun s hs => ?_⟩
  by_contra hn
  have hnot : ∀ g : G, Sym2.map (fun c => g • c) s ∉ F := fun g hg =>
    hn ((U.isEdge_map_smul_iff g).mp (hUF _ hg))
  have hsF : s ∉ F := fun h => hn (hUF s h)
  have hP : P (insert s F) := by
    refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hs hF.1, ?_⟩
    intro a ha b hb g hg
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · exact absurd (hg ▸ hb') (hnot g)
    · refine absurd ?_ (hnot g⁻¹)
      rw [← hg, Sym2.map_map]
      simpa [Function.comp_def] using ha'
    · exact hF.2 a ha' b hb' g hg
  have := Nat.find_spec hex _ hP
  rw [Finset.card_insert_of_notMem hsF] at this
  omega

end IdealTriangulation

end FareySet
