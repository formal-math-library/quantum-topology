/-
The walls outside two trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.TreeMarks
import Canon.Lemmas.FurtherNotions.RTDefect.WallIntervals

/-!
# The walls outside two trees

A wall that leaves the larger tree comes back to it, and one of the two ends of this piece lies in
the smaller tree.  After the edges around the trees are cut, the new vertices at its ends are
neighbouring marks.

## Main results

* `DefectTQFT.RTDefect.IsTreePair.exists_path`: the pieces of walls outside the larger tree.
* `DefectTQFT.RTDefect.AreRings.exists_isAhead`: the marks at their ends.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe v

namespace DefectTQFT.RTDefect

section Lists

variable {α : Type*} {a b x p q : α} {m : List α}

/-- In a path the middle one of three points lies between the ends. -/
theorem mem_of_triple_infix (h : [a, x, b] <:+: p :: m ++ [q]) : x ∈ m := by
  obtain ⟨s, t, h⟩ := h
  have : x ∈ (p :: m ++ [q]).tail.dropLast := by
    rw [← h]
    rcases s with _ | ⟨_, s⟩ <;> simp
  simpa using this

/-- A property of the edges of a path that passes on from one to the next. -/
theorem isChain_of_triples {R : α → α → Prop} : ∀ {l : List α} {p q : α}, R p q →
    (∀ a x b, [a, x, b] <:+: p :: q :: l → R a x → R x b) → (p :: q :: l).IsChain R
  | [], _, _, h, _ => List.isChain_pair.2 h
  | _ :: _, _, _, h, h' => List.isChain_cons_cons.2 ⟨h, isChain_of_triples
    (h' _ _ _ ⟨[], _, rfl⟩ h) fun a x b hi => h' a x b (hi.trans (List.suffix_cons ..).isInfix)⟩

/-- A path gets other ends. -/
theorem isChain_of_ends {R R' : α → α → Prop} {p' q' v v' : α} (h : (p :: m ++ [q]).IsChain R)
    (hv : m.head? = some v) (hv' : m.getLast? = some v') (h₁ : R p v → R' p' v)
    (h₂ : R v' q → R' v' q') (h' : ∀ a ∈ m, ∀ b ∈ m, R a b → R' a b) :
    (p' :: m ++ [q']).IsChain R' := by
  rw [List.cons_append, List.isChain_cons, List.isChain_append] at h ⊢
  have hm : m ≠ [] := by
    rintro rfl
    simp at hv
  rw [List.head?_append_of_ne_nil _ hm, hv] at h ⊢
  rw [hv'] at h ⊢
  simp only [Option.mem_def, Option.some.injEq, List.head?_cons, forall_eq', List.isChain_singleton,
    true_and] at h ⊢
  exact ⟨h₁ h.1, h.2.1.imp_of_mem_imp fun a b ha hb => h' a ha b hb, h₂ h.2.2⟩

end Lists

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a p q v x y : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u m : ℕ × ℕ → ℕ}

section Paths

variable (h : IsTreePair S I A B)
include h

/-- A point of a wall outside the larger tree has two neighbours in the wall. -/
theorem IsTreePair.exists_wallEdges (hv : v ∉ B) (hp : IsWallEdge S v p) :
    (∃ w, S.label {v} = some ⟨2, w⟩) ∧ ∃ a b, a ≠ b ∧ (∀ u, IsWallEdge S v u ↔ u = a ∨ u = b) ∧
      ∀ u, IsWallEdge S v u → (IsInward S v u ↔ u = a) := by
  obtain ⟨w, hw⟩ := (label_of_isWallEdge h.isDefectSphere.1 hp).resolve_right fun ⟨x, hx⟩ =>
    hv ((h.mem_iff v).2 (.inr ⟨x, hx⟩))
  obtain ⟨a, b, hab, h₁, h₂⟩ := FurtherNotions.RTDefect.exists_wallEdges h.isDefectSphere.1 hw
  exact ⟨⟨w, hw⟩, a, b, hab, h₁, fun u hu => (h₂ u hu).2⟩

/-- The edges of a piece of wall outside the larger tree have one direction. -/
theorem IsTreePair.isChain_isInward {m : List ℕ} (hm : ∀ u ∈ v :: m, u ∉ B)
    (hc : (p :: v :: m ++ [q]).IsChain (IsWallEdge S))
    (ht : ∀ a x b, [a, x, b] <:+: p :: v :: m ++ [q] → a ≠ b) :
    (IsInward S v p → (p :: v :: m ++ [q]).IsChain fun a b => IsWallEdge S a b ∧ IsInward S b a) ∧
      (IsInward S p v → (p :: v :: m ++ [q]).IsChain fun a b =>
        IsWallEdge S a b ∧ IsInward S a b) := by
  have key {a x b : ℕ} (hi : [a, x, b] <:+: p :: v :: m ++ [q]) : a ≠ b ∧ x ≠ a ∧ IsWallEdge S x b ∧
      (IsInward S x a ↔ ¬ IsInward S x b) := by
    have h₁ := List.isChain_cons_cons.1 (hc.infix hi)
    have h₂ := List.isChain_pair.1 h₁.2
    obtain ⟨-, y, z, hyz, hy, hy'⟩ := h.exists_wallEdges (hm x (mem_of_triple_infix hi)) h₂
    have hab := ht a x b hi
    have ha := (hy a).1 h₁.1.symm
    have hb := (hy b).1 h₂
    rw [hy' a h₁.1.symm, hy' b h₂]
    refine ⟨hab, h₁.1.1.symm, h₂, ?_⟩
    omega
  have hpv := (List.isChain_cons_cons.1 hc).1
  refine ⟨fun hi => isChain_of_triples ⟨hpv, hi⟩ fun a x b hi h => ?_,
    fun hi => isChain_of_triples ⟨hpv, hi⟩ fun a x b hi h => ?_⟩
  · obtain ⟨-, -, hb, h'⟩ := key hi
    exact ⟨hb, (isInward_iff_not hb.1.symm).2 (h'.1 h.2)⟩
  · obtain ⟨-, ha, hb, h'⟩ := key hi
    exact ⟨hb, not_not.1 fun hb => (isInward_iff_not ha).1 (h'.2 hb) h.2⟩

/-- One end of such a piece lies in the smaller tree. -/
theorem IsTreePair.mem_or_mem {m : List ℕ} (hp : p ∈ B) (hq : q ∈ B) (hm : ∀ u ∈ v :: m, u ∉ B)
    (hc : (p :: v :: m ++ [q]).IsChain (IsWallEdge S))
    (ht : ∀ a x b, [a, x, b] <:+: p :: v :: m ++ [q] → a ≠ b) : p ∈ A ∨ q ∈ A := by
  by_contra! hA
  obtain ⟨x, hx⟩ := ((h.mem_iff p).1 hp).resolve_left hA.1
  obtain ⟨y, hy⟩ := ((h.mem_iff q).1 hq).resolve_left hA.2
  have hv := (List.isChain_cons_cons.1 hc).1.symm
  obtain ⟨w, hw⟩ := (h.exists_wallEdges (hm v (by simp)) hv).1
  obtain ⟨z, hz, hvz⟩ := h.exists_mem v w hw
  suffices hz' : z ∈ v :: m from hm z hz' ((h.mem_iff z).2 (.inl hz))
  clear hz
  induction hvz with
  | refl => simp
  | @tail b e _ hbe ih =>
    have hb : b ∉ B := hm b ih
    obtain ⟨r, s, hi⟩ := exists_triple (q := p :: v :: m ++ [q]) (x := b)
      (List.mem_append_left _ (List.mem_cons_of_mem _ ih))
      (by simpa using ne_of_mem_of_not_mem hp hb) (by
        rw [List.getLast?_concat]
        simpa using ne_of_mem_of_not_mem hq hb)
    have h₁ := List.isChain_cons_cons.1 (hc.infix hi)
    obtain ⟨-, y', z', -, h₂, -⟩ := h.exists_wallEdges hb hbe.1
    have hr := (h₂ r).1 h₁.1.symm
    have hs := (h₂ s).1 (List.isChain_pair.1 h₁.2)
    have he := (h₂ e).1 hbe.1
    have hrs := ht r b s hi
    have he : e ∈ p :: v :: m ++ [q] := by
      have : e = r ∨ e = s := by omega
      rcases this with rfl | rfl <;> exact hi.subset (by simp)
    obtain ⟨-, -, z, hz⟩ := hbe
    have hep : e ≠ p := by
      rintro rfl
      simp [hx] at hz
    have heq : e ≠ q := by
      rintro rfl
      simp [hy] at hz
    simpa [hep, heq] using he

/-- A wall that leaves the larger tree comes back to it. -/
theorem IsTreePair.exists_path (hp : p ∈ B) (hv : v ∉ B) (hw : IsWallEdge S p v) :
    ∃ m q, q ∈ B ∧ (∀ u ∈ v :: m, u ∉ B) ∧ (v :: m).Nodup ∧
      (p :: v :: m ++ [q]).IsChain (IsWallEdge S) ∧
        ∀ a x b, [a, x, b] <:+: p :: v :: m ++ [q] → a ≠ b := by
  have hV : {a | ∃ b, IsWallEdge S a b}.Finite := S.finite_vertices.subset fun a ⟨b, hb⟩ =>
    mem_vertices_of_mem (mem_faces.2 (by rw [hb.2.choose_spec]; rfl)) (Finset.mem_insert_self a _)
  obtain ⟨L, ⟨r, rfl⟩, h₂, h₃, h₄, h₅⟩ := FurtherNotions.RTDefect.exists_path (R := IsWallEdge S)
    (M := {v | v ∈ B}) (fun a b h => ⟨h.1, h.symm⟩) hV (fun v hv a ha => by
      obtain ⟨-, x, y, hxy, hx, -⟩ := h.exists_wallEdges hv ha
      rcases (hx a).1 ha with rfl | rfl
      · exact ⟨y, hxy, (hx y).2 (.inr rfl), fun c => (hx c).1⟩
      · exact ⟨x, hxy.symm, (hx x).2 (.inl rfl), fun c hc => ((hx c).1 hc).symm⟩) hw ⟨p, hp, .refl⟩
  rcases r.eq_nil_or_concat' with rfl | ⟨r, q, rfl⟩
  · exact absurd ((h₅ v (by simp)).2 (by simp)) hv
  have hn : (v :: r ++ [q]).Nodup := h₃
  have h₅ {z : ℕ} (hz : z ∈ v :: r ++ [q]) : z ∈ B ↔ q = z := by
    have := h₅ z hz
    rwa [← List.append_assoc, List.getLast?_concat, Option.some_inj] at this
  refine ⟨r, q, (h₅ (by simp)).2 rfl, fun u hu hB => (List.nodup_append.1 hn).2.2 u hu q
    (by simp) ((h₅ (List.mem_append_left _ hu)).1 hB).symm, hn.sublist (by simp), h₄,
    fun a x b hi => ?_⟩
  rintro rfl
  rcases List.infix_cons_iff.1 hi with h' | h'
  · replace h' : [a, x, a] <+: p :: v :: (r ++ [q]) := h'
    rw [List.cons_prefix_cons, List.cons_prefix_cons] at h'
    exact h₂ (h'.1 ▸ h'.2.1 ▸ by simpa using h'.2.2)
  · simpa using hn.sublist h'.sublist

end Paths

section Rings

/-- Edges of walls away from the first ends of the edges that are cut. -/
theorem IsRing.isWallEdge_and {T : List ℕ} (h : IsRing S S' c m) (hc : ∀ e ∈ c, e.1 ∈ T)
    (hp : p ∈ S.vertices) (hq : q ∈ S.vertices) (hpT : p ∉ T) (hqT : q ∉ T)
    (hw : IsWallEdge S p q) : IsWallEdge S' p q ∧ (IsInward S' p q ↔ IsInward S p q) := by
  have hw' : IsWallEdge S' p q := (h.isWallEdge_iff_of_mem hp hq).2 ⟨hw, fun e he e' => by
    have : e.1 ∈ ({p, q} : Finset ℕ) := e' ▸ by simp
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hpT (h' ▸ hc e he)
    · exact hqT (Finset.mem_singleton.1 h' ▸ hc e he)⟩
  refine ⟨hw', ?_⟩
  rw [IsInward, IsInward, ((orient_eq_of_isEdgeCut h.isEdgeCut).2 {p, q}
    (mem_faces.2 (by rw [hw'.2.choose_spec]; rfl)) (by simp [hp, hq])).2]

variable (h : AreRings S I A B a x y t S₁ c l S₂ d u)
include h

/-- From the edges of walls that leave the larger tree one comes to such edges, outside the tree.
-/
theorem AreRings.exists_isAhead {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)])
    (hw : IsWallEdge S e.1 e.2) :
    ∃ e' ∈ (a, y) :: c ++ [(a, x)], IsWallEdge S e'.1 e'.2 ∧ (e.1 ∈ A ∨ e'.1 ∈ A) ∧
      Relation.ReflTransGen (IsWallStep S) e.2 e'.2 ∧
      (IsInward S e.2 e.1 → IsInward S e'.1 e'.2 ∧ IsAhead S₂ (rowMarks S₂ fun b =>
        if b then upperRow S d u else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) (l e) (l e')) ∧
      (IsInward S e.1 e.2 → IsInward S e'.2 e'.1 ∧ IsAhead S₂ (rowMarks S₂ fun b =>
        if b then upperRow S d u else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) (l e') (l e)) := by
  obtain ⟨p, v⟩ := e
  obtain ⟨hp, hv, hf⟩ := (h.lower_contour.mem_iff _).1 he
  obtain ⟨m, q, hq, hmB, hn, hc, ht⟩ := h.exists_path hp hv hw
  obtain ⟨h₁, h₂⟩ := h.toIsTreePair.isChain_isInward hmB hc ht
  obtain ⟨n, v', hnv⟩ := (v :: m).eq_nil_or_concat'.resolve_left (List.cons_ne_nil v m)
  have hi : [v', q] <:+: p :: v :: m ++ [q] := ⟨p :: n, [], by simp [hnv]⟩
  have hm' : v' ∈ v :: m := by simp [hnv]
  have hw' : IsWallEdge S q v' := (List.isChain_pair.1 (hc.infix hi)).symm
  have hf {p q : ℕ} (hw : IsWallEdge S p q) : {p, q} ∈ S.faces :=
    mem_faces.2 (by rw [hw.2.choose_spec]; rfl)
  have he' : (q, v') ∈ (a, y) :: c ++ [(a, x)] :=
    (h.lower_contour.mem_iff _).2 ⟨hq, hmB v' hm', hf hw'⟩
  have hA {q : ℕ} (hq : q ∉ B) : q ∉ A := fun h' => hq (h.mem_right h')
  have hT {e : ℕ × ℕ} (he : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))]) : e.1 ∈ A :=
    ((h.upper_contour.mem_iff e).1 he).1
  -- The edges of the path in the last triangulation.
  have keep {p q : ℕ} (hp : p ∈ v :: m) (hq : q ∈ v :: m) (hw : IsWallEdge S p q) :
      IsWallEdge S₂ p q ∧ (IsInward S₂ p q ↔ IsInward S p q) := by
    have hp' := mem_vertices_of_mem (hf hw) (v := p) (by simp)
    have hq' := mem_vertices_of_mem (hf hw) (v := q) (by simp)
    obtain ⟨h₁, h₂⟩ := h.lower.isWallEdge_and (fun e he => ((h.lower_contour.mem_iff e).1 he).1)
      hp' hq' (hmB p hp) (hmB q hq) hw
    obtain ⟨h₃, h₄⟩ := h.upper.isWallEdge_and (fun e he => hT he) (h.lower.mem_vertices hp')
      (h.lower.mem_vertices hq') (hA (hmB p hp)) (hA (hmB q hq)) h₁
    exact ⟨h₃, h₄.trans h₂⟩
  have new {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hw : IsWallEdge S e.1 e.2) :
      IsWallEdge S₂ (l e) e.2 ∧ (IsInward S₂ (l e) e.2 ↔ IsInward S e.1 e.2) ∧
        (IsInward S₂ e.2 (l e) ↔ IsInward S e.2 e.1) := by
    obtain ⟨h₁, h₂⟩ := h.upper.isWallEdge_and (fun e he => hT he)
      ((h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩))
      (h.lower.mem_vertices (mem_vertices_of_mem (hf hw) (by simp)))
      (fun h' => h.lower.notMem e he (h.left.mem_vertices h'))
      (hA ((h.lower_contour.mem_iff e).1 he).2.1)
      ((h.lower.isWallEdge_iff e he e.2).2 ⟨.inr rfl, hw⟩)
    have h₃ := h₂.trans (h.lower.isInward_iff e he hw).2
    exact ⟨h₁, h₃, by rw [isInward_iff_not h₁.1.symm, isInward_iff_not hw.1.symm, h₃]⟩
  have hmS {z : ℕ} (hz : z ∈ v :: m) : z ∈ S.vertices := by
    obtain ⟨r, s, hi⟩ := exists_triple (q := p :: v :: m ++ [q]) (x := z)
      (List.mem_append_left _ (List.mem_cons_of_mem _ hz))
      (by simpa using ne_of_mem_of_not_mem hp (hmB z hz)) (by
        rw [List.getLast?_concat]
        simpa using ne_of_mem_of_not_mem hq (hmB z hz))
    exact mem_vertices_of_mem (hf (List.isChain_cons_cons.1 (hc.infix hi)).1) (by simp)
  have harc (h' : (l (p, v) :: v :: m ++ [l (q, v')]).IsChain (IsWallEdge S₂)) :
      IsArc S₂ (rowMarks S₂ fun b => if b then upperRow S d u else
        lowerRow S t ((a, y) :: c ++ [(a, x)]) l) (l (p, v) :: v :: m ++ [l (q, v')]) := by
    have hl {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) : l e ∉ v :: m := fun h' =>
      h.lower.notMem e he (hmS h')
    refine ⟨?_, h', fun z hz => ?_⟩
    · have hll : l (p, v) ≠ l (q, v') := fun h' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.lower.injOn he he' h')
        rcases n with _ | ⟨z, n⟩
        · obtain rfl : m = [] := by simpa using hnv
          exact ht p v p ⟨[], [], rfl⟩ rfl
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hnv
          simp at hn
      rw [List.cons_append, List.nodup_cons, List.nodup_append]
      exact ⟨by simpa [hll] using hl he, hn, by simp, fun z hz w hw h' => hl he'
        (List.mem_singleton.1 hw ▸ h' ▸ hz)⟩
    · have hz' : (l (p, v) :: v :: m ++ [l (q, v')]).head? = some z ∨
          (l (p, v) :: v :: m ++ [l (q, v')]).getLast? = some z ↔ z = l (p, v) ∨ z = l (q, v') := by
        rw [List.getLast?_concat]
        simp [eq_comm]
      rw [h.mem_rowMarks_iff, hz']
      rcases List.mem_append.1 hz with hz | hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact iff_of_true (.inr ⟨_, he, hw, .inl rfl⟩) (.inl rfl)
        · refine iff_of_false ?_ ?_
          · rintro (⟨x, hx⟩ | ⟨e, he, hw, rfl | ⟨hA, rfl⟩⟩)
            · exact hmB z hz ((h.mem_iff z).2 (.inr ⟨x, hx⟩))
            · exact hl he hz
            · exact h.upper.notMem (e.1, l e) (by simp [(h.mem_upper he hA hw).1])
                (h.lower.mem_vertices (hmS hz))
          · rintro (rfl | rfl)
            exacts [hl he hz, hl he' hz]
      · obtain rfl := List.mem_singleton.1 hz
        exact iff_of_true (.inr ⟨_, he', hw', .inl rfl⟩) (.inr rfl)
  refine ⟨(q, v'), he', hw', h.toIsTreePair.mem_or_mem hp hq hmB hc ht, ?_, fun hi' => ?_,
    fun hi' => ?_⟩
  · refine List.relationReflTransGen_of_exists_isChain_cons m ((hc.infix (l₁ := v :: m)
      ⟨[p], [q], rfl⟩).imp_of_mem_imp fun a b ha hb h' => ⟨h', (h.exists_wallEdges (hmB a ha) h').1,
        (h.exists_wallEdges (hmB b hb) h'.symm).1⟩) ?_
    simp [hnv]
  · have hP : (l (p, v) :: v :: m ++ [l (q, v')]).IsChain fun a b =>
        IsWallEdge S₂ a b ∧ IsInward S₂ b a :=
      isChain_of_ends (h₁ hi') rfl (v' := v') (by simp [hnv])
        (fun h => ⟨(new he hw).1, (new he hw).2.2.2 h.2⟩)
        (fun h => ⟨(new he' hw').1.symm, (new he' hw').2.1.2 h.2⟩) fun a ha b hb h =>
          ⟨(keep ha hb h.1).1, (keep hb ha h.1.symm).2.2 h.2⟩
    exact ⟨(List.isChain_pair.1 (List.IsChain.infix (h₁ hi') hi)).2, v :: m,
      harc (hP.imp fun _ _ h => h.1), hP.imp fun _ _ h => h.2⟩
  · have hP : (l (p, v) :: v :: m ++ [l (q, v')]).IsChain fun a b =>
        IsWallEdge S₂ a b ∧ IsInward S₂ a b :=
      isChain_of_ends (h₂ hi') rfl (v' := v') (by simp [hnv])
        (fun h => ⟨(new he hw).1, (new he hw).2.1.2 h.2⟩)
        (fun h => ⟨(new he' hw').1.symm, (new he' hw').2.2.2 h.2⟩) fun a ha b hb h =>
          ⟨(keep ha hb h.1).1, (keep ha hb h.1).2.2 h.2⟩
    have hr : l (q, v') :: (v :: m).reverse ++ [l (p, v)] =
      (l (p, v) :: v :: m ++ [l (q, v')]).reverse := by simp
    refine ⟨(List.isChain_pair.1 (List.IsChain.infix (h₂ hi') hi)).2, (v :: m).reverse, ?_, ?_⟩
    · exact hr ▸ isArc_reverse (harc (hP.imp fun _ _ h => h.1))
    · exact hr ▸ List.isChain_reverse.2 (hP.imp fun _ _ h => h.2)

end Rings

end DefectTQFT.RTDefect
