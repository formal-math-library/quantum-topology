/-
Walls with the same words have like punctures.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.AheadUnique
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Pieces
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Walls with the same words have like punctures

Along every wall of a drawn sphere one reads the row and the strand of its punctures.  If this gives
the same word for any two walls with the same label that are both closed, and for any two that both
end at lines, such walls pass like punctures in the same order.

## Main results

* `DefectTQFT.RTDefect.HasWords.exists_isOn_iff`: the punctures of a wall are those of its word.
* `DefectTQFT.RTDefect.IsJoined.of_like`: like punctures are joined in the same way.
* `DefectTQFT.RTDefect.HasWords.hasLikeWalls`: walls with the same words have like punctures.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements ComplementaryLemmas.RTDefect

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Ends

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {M : Set ℕ} {a b u u' : ℕ}

/-- From the first point of an arc in the direction of the wall one comes to the last one. -/
theorem isAhead_of_isChain {l : List ℕ} (hl : IsArc S M l)
    (hc : l.IsChain fun u v => IsInward S v u) (h : [a, u] <+: l) (h' : [b, u'] <+: l.reverse) :
    IsAhead S M a b ∧ IsInward S u a ∧ IsInward S b u' := by
  have hau := List.isChain_pair (R := fun u v => IsInward S v u).1 (hc.infix h.isInfix)
  have hb : [u', b] <:+ l := by simpa using List.reverse_suffix.2 h'
  have hub := List.isChain_pair (R := fun u v => IsInward S v u).1 (hc.infix hb.isInfix)
  refine ⟨?_, hau, hub⟩
  obtain ⟨A, rfl⟩ := hb
  cases A with
  | nil =>
    obtain rfl : a = u' := by simpa using (List.cons_prefix_cons.1 h).1
    exact ⟨[], hl, hc⟩
  | cons x A =>
    obtain rfl : a = x := (List.cons_prefix_cons.1 h).1
    exact ⟨A ++ [u'], by simpa using hl, by simpa using hc⟩

/-- The first and the last edge on the way from one mark to the next. -/
theorem IsAhead.exists_ends (h : IsAhead S M a b) : ∃ l u u', IsArc S M l ∧ [a, u] <+: l ∧
    [b, u'] <+: l.reverse ∧ IsInward S u a ∧ IsInward S b u' := by
  obtain ⟨m, hm, hc⟩ := h
  obtain ⟨u, t, ht⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil b m)
  obtain ⟨t', u', ht'⟩ := (a :: m).eq_nil_or_concat'.resolve_left (List.cons_ne_nil a m)
  have h₁ : [a, u] <+: a :: m ++ [b] := ⟨t, by simp [ht]⟩
  have h₂ : [b, u'] <+: (a :: m ++ [b]).reverse := ⟨t'.reverse, by rw [ht']; simp⟩
  exact ⟨_, u, u', hm, h₁, h₂, (isAhead_of_isChain hm hc h₁ h₂).2⟩

end Ends

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}

/-- The punctures `q` and `q₁` lie on walls and are alike. -/
def AreLike (q q₁ : Puncture d.marks) : Prop :=
  q₁.1 = q.1 ∧ d.strand q₁.1 q₁.2 = d.strand q.1 q.2 ∧ (d.strand q.1 q.2).isRight

/-- The wall that leaves a puncture in a direction has the same number at every like puncture. -/
theorem AreLike.getElem?_eq {q q₁ : Puncture d.marks} (h : AreLike q q₁) {m : ℤ} {u u₁ : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u)
    (hu₁ : IsWallEdge d.sphere (d.marks q₁.1)[q₁.2] u₁)
    (hi : IsInward d.sphere (d.marks q₁.1)[q₁.2] u₁ ↔ IsInward d.sphere (d.marks q.1)[q.2] u) :
    (d.around q₁.1 q₁.2)[(m % (d.around q₁.1 q₁.2).length).toNat]? = some u₁ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hlen : (d.around q₁.1 q₁.2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture q₁.1 q₁.2).label_ends.length_eq, h₂,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  rw [hlen]
  generalize (m % (d.around q.1 q.2).length).toNat = n at *
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hu
  have hu₂ := List.getElem?_eq_getElem (hlen.symm ▸ hn : n < (d.around q₁.1 q₁.2).length)
  obtain ⟨-, x, hx, hi₁⟩ := isInward_of_getElem? q hu
  obtain ⟨hw₂, x', hx', hi₂⟩ := isInward_of_getElem? q₁ hu₂
  rw [h₂, hx, Option.some.injEq] at hx'
  obtain ⟨w, -, hw⟩ := (label_mark d q₁).resolve_left fun ⟨x, hx, _⟩ => by
    rw [← h₂, hx] at h₃
    simp at h₃
  rw [hu₂, eq_of_isInward_iff (isModelledAt_sphere d) hw hw₂ hu₁ (hi₂.trans (by
    rw [hi, hi₁, hx', h₁]))]

/-- A piece of wall may be run through in both directions. -/
theorem IsJoined.swap {q q' : Puncture d.marks} {m m' : ℤ}
    (h : IsJoined d.around d.sphere q q' m m') : IsJoined d.around d.sphere q' q m' m := by
  obtain ⟨l, u, u', hu, hu', hl, h, h'⟩ := h
  exact ⟨l.reverse, u', u, hu', hu, isPiece_reverse hl, h', by simpa using h⟩

/-- If like punctures follow each other on the walls whenever two punctures do, they are joined in
the same way. -/
theorem IsJoined.of_like {q q' q₁ q₁' : Puncture d.marks} (h : AreLike q q₁) (h' : AreLike q' q₁')
    {M : Set ℕ} (hM : M = {v | ∃ b, v ∈ d.marks b})
    (hq : ∀ u, IsWallEdge d.sphere (d.marks q.1)[q.2] u → ∃ l, IsArc d.sphere M l ∧
      [(d.marks q.1)[q.2], u] <:+: l ∧ ((l.IsChain fun u v => IsInward d.sphere v u) ∨
        l.reverse.IsChain fun u v => IsInward d.sphere v u))
    (h₁ : IsAhead d.sphere M (d.marks q.1)[q.2] (d.marks q'.1)[q'.2] →
      IsAhead d.sphere M (d.marks q₁.1)[q₁.2] (d.marks q₁'.1)[q₁'.2])
    (h₂ : IsAhead d.sphere M (d.marks q'.1)[q'.2] (d.marks q.1)[q.2] →
      IsAhead d.sphere M (d.marks q₁'.1)[q₁'.2] (d.marks q₁.1)[q₁.2]) {m m' : ℤ}
    (hj : IsJoined d.around d.sphere q q' m m') : IsJoined d.around d.sphere q₁ q₁' m m' := by
  subst hM
  set M : Set ℕ := {v | ∃ b, v ∈ d.marks b}
  have key {q q' q₁ q₁' : Puncture d.marks} (h : AreLike q q₁) (h' : AreLike q' q₁')
      (h₁ : IsAhead d.sphere M (d.marks q.1)[q.2] (d.marks q'.1)[q'.2] →
        IsAhead d.sphere M (d.marks q₁.1)[q₁.2] (d.marks q₁'.1)[q₁'.2]) {l : List ℕ} {u u' : ℕ}
      {m m' : ℤ} (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u)
      (hu' : (d.around q'.1 q'.2)[(m' % (d.around q'.1 q'.2).length).toNat]? = some u')
      (hl : IsArc d.sphere M l) (hc : l.IsChain fun u v => IsInward d.sphere v u)
      (hq : [(d.marks q.1)[q.2], u] <+: l) (hq' : [(d.marks q'.1)[q'.2], u'] <+: l.reverse) :
      IsJoined d.around d.sphere q₁ q₁' m m' := by
    obtain ⟨ha, hi, hi'⟩ := isAhead_of_isChain hl hc hq hq'
    obtain ⟨l₁, u₁, u₁', hl₁, hq₁, hq₁', hi₁, hi₁'⟩ := (h₁ ha).exists_ends
    have hw := List.isChain_pair.1 (hl.2.1.infix hq.isInfix)
    have hw₁ := List.isChain_pair.1 (hl₁.2.1.infix hq₁.isInfix)
    have hw₁' := List.isChain_pair.1 ((isPiece_reverse (isArc_iff.1 hl₁).2).1.infix hq₁'.isInfix)
    exact ⟨l₁, u₁, u₁', h.getElem?_eq hu hw₁ (iff_of_false ((isInward_iff_not hw₁.1.symm).1 hi₁)
      ((isInward_iff_not hw.1.symm).1 hi)), h'.getElem?_eq hu' hw₁' (iff_of_true hi₁' hi'),
      (isArc_iff.1 hl₁).2, hq₁, hq₁'⟩
  obtain ⟨l, u, u', hu, hu', hl, hlq, hlq'⟩ := hj
  obtain ⟨l', hl', hlu, hc⟩ := hq u (List.isChain_pair.1 (hl.1.infix hlq.isInfix))
  obtain rfl := eq_of_isPiece (M := M) (isModelledAt_sphere d)
    (fun v x hx => ⟨_, d.mem_marks v x hx⟩) (isArc_iff.1 hl').2 hl hlu hlq.isInfix
  rcases hc with hc | hc
  · exact key h h' h₁ hu hu' hl' hc hlq hlq'
  · exact (key h' h h₂ hu' hu (isArc_iff.2 ⟨List.nodup_reverse.2 hl'.1, isPiece_reverse hl⟩) hc hlq'
      (by simpa using hlq)).swap

section Words

variable {S : StratifiedComplex (HigherLabel P E) 1}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {M : Set ℕ}
  (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M) {α : Type*} {f : ℕ → α} {N : Set (List ℕ)}
  (hN : HasWords S M f N) {l l' m : List ℕ}
include hS hM hN

/-- In two words of the same length the marks follow each other in the same way. -/
theorem HasWords.isAhead_getElem (hl : l ∈ N) (hl' : l' ∈ N) (hn : l'.length = l.length)
    (hc : IsClosedWord S M l → IsClosedWord S M l') {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : IsAhead S M l[i] l[j]) : IsAhead S M l'[i] l'[j] := by
  have hw {i : ℕ} (hi : i < l.length) : ∃ w, S.label {l[i]} = some ⟨2, w⟩ :=
    ((hN.mem_iff _).1 ⟨l, hl, List.getElem_mem hi⟩).2
  obtain ⟨w, hwi⟩ := hw hi
  by_cases hi' : i + 1 < l.length
  · have h' := (hN.nodup l hl).getElem_inj_iff.1 (IsAhead.right_unique hS hM hwi h
      (List.isChain_iff_getElem.1 (hN.isChain l hl) i hi'))
    subst h'
    exact List.isChain_iff_getElem.1 (hN.isChain l' hl') i (by omega)
  obtain rfl : i = l.length - 1 := by omega
  by_cases h₀ : IsClosedWord S M l
  · have key {l : List ℕ} (hl : l ≠ []) (h : IsClosedWord S M l) :
        IsAhead S M (l[l.length - 1]'(by have := List.length_pos_iff.2 hl; omega))
          (l[0]'(List.length_pos_iff.2 hl)) := by
      obtain ⟨p, hp, q, hq, h⟩ := h
      rw [List.head?_eq_getElem?] at hp
      rw [List.getLast?_eq_getElem?] at hq
      rwa [← (List.getElem?_eq_some_iff.1 hp).2, ← (List.getElem?_eq_some_iff.1 hq).2] at h
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne' : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h' := (hN.nodup l hl).getElem_inj_iff.1 (IsAhead.right_unique hS hM hwi h (key hne h₀))
    subst h'
    simpa only [hn] using key hne' (hc h₀)
  · obtain ⟨a, x, hx, ha⟩ := (hN.exists_line l hl h₀).2 l[l.length - 1] (by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rfl)
    obtain ⟨w, hw⟩ := hw hj
    rw [IsAhead.right_unique hS hM hwi h ha, hx] at hw
    simpa using congrArg (Option.map Sigma.fst) hw

end Words

section IsOn

variable {S : StratifiedComplex (HigherLabel P E) 1} {marks : Bool → List ℕ} {q : Puncture marks}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {M : Set ℕ}
  (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M)
include hS hM

/-- The points and edges of an arc of wall are on the same wall. -/
theorem isOn_iff_of_isArc {m : List ℕ} (hm : IsArc S M m) {a b c : ℕ} (hab : [a, b] <:+: m)
    (hc : c ∈ m) {w : WallLabel P} (hw : S.label {c} = some ⟨2, w⟩) :
    IsOn S q {c} ↔ IsOn S q {a, b} := by
  have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS
  have hedge {i : ℕ} (h : i + 1 < m.length) {c : ℕ} (hc : c ∈ ({m[i], m[i + 1]} : Finset ℕ))
      (hw : ∃ w, S.label {c} = some ⟨2, w⟩) : IsOn S q {c} ↔ IsOn S q {m[i], m[i + 1]} :=
    isOn_congr hF hw.choose_spec (List.isChain_iff_getElem.1 hm.2.1 i h).2.choose_spec
      (Finset.singleton_subset_iff.2 hc)
  have key (i : ℕ) (h : i + 1 < m.length) :
      IsOn S q {m[i], m[i + 1]} ↔ IsOn S q {m[0], m[1]} := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hM' : m[i + 1] ∉ M := fun h => by
        have := ((isArc_iff.1 hm).2.2.2 (i + 1) (by omega)).1 h
        omega
      have hw := (label_of_isWallEdge hS (List.isChain_iff_getElem.1 hm.2.1 (i + 1)
        h)).resolve_right fun ⟨x, hx⟩ => hM' (hM _ x hx)
      rw [← ih (by omega), ← hedge h (by simp) hw, hedge (i := i) (by omega) (by simp) hw]
  obtain ⟨s, t, h⟩ := hab
  have hb : m[s.length + 1]? = some b := by simp [← h]
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 (show m[s.length]? = some a by simp [← h])
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [key _ hs]
  by_cases hi' : i + 1 < m.length
  · rw [hedge hi' (by simp) ⟨w, hw⟩, key i hi']
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hedge hi (by simp) ⟨w, hw⟩, key j hi]

omit hM in
/-- Every wall has an edge. -/
theorem exists_isWallEdge_of_label {t : Finset ℕ} {w : WallLabel P} (ht : S.label t = some ⟨2, w⟩) :
    ∃ a b, IsWallEdge S a b ∧ S.label {a, b} = some ⟨2, w⟩ ∧
      ∀ q : Puncture marks, IsOn S q t ↔ IsOn S q {a, b} := by
  have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS
  have hf : t ∈ S.faces := mem_faces.2 (by rw [ht]; rfl)
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hf
  by_cases h : ∃ u ∈ t, u ≠ v
  · obtain ⟨u, hu, huv⟩ := h
    obtain rfl : {u, v} = t := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (by
        rw [Finset.card_pair huv]
        refine card_le_two hf fun c hc => ?_
        rw [ht] at hc
        simpa using congrArg (Option.map Sigma.fst) hc)
    exact ⟨u, v, ⟨huv, w, ht⟩, ht, fun _ => .rfl⟩
  · push Not at h
    obtain rfl := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, h⟩
    obtain ⟨a, _, -, hn, hl⟩ := exists_wallEdges hS ht
    have ha := (hn a).2 (.inl rfl)
    exact ⟨v, a, ha, (hl a ha).1, fun _ => isOn_congr hF ht (hl a ha).1 (by simp)⟩

end IsOn

variable {α : Type*} {f : ℕ → α} {N : Set (List ℕ)}

/-- The punctures of a wall are those of its word. -/
theorem HasWords.exists_isOn_iff (hN : HasWords d.sphere {v | ∃ b, v ∈ d.marks b} f N)
    {t : Finset ℕ} {w : WallLabel P} (ht : d.sphere.label t = some ⟨2, w⟩) :
    ∃ l ∈ N, (∀ q, IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight ↔ (d.marks q.1)[q.2] ∈ l) ∧
      (∀ q ∈ l, d.sphere.label {q} = some ⟨2, w⟩) ∧
        ((∀ q, IsOn d.sphere q t → IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight) ↔
          IsClosedWord d.sphere {v | ∃ b, v ∈ d.marks b} l) := by
  set M : Set ℕ := {v | ∃ b, v ∈ d.marks b}
  have hS := isModelledAt_sphere d
  have hF := frontier_sphere d
  have hM (v x) (hx : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ M := ⟨_, d.mem_marks v x hx⟩
  obtain ⟨a, b, hab, hw, hon⟩ := exists_isWallEdge_of_label (marks := d.marks) hS ht
  simp only [hon]
  obtain ⟨p, c, hp, hpa⟩ := d.exists_mark a b hab
  obtain ⟨l, hl, m, hm, hm'⟩ := hN.exists_isArcOf hS hM ⟨p, ⟨c, hp⟩, hpa⟩ hab
  refine ⟨l, hl, ?_⟩
  -- the punctures on the wall
  have h₁ (q : Puncture d.marks) (h : IsOn d.sphere q {a, b}) : (d.marks q.1)[q.2] ∈ l ∨
      ¬ IsClosedWord d.sphere M l ∧ ∃ x, d.sphere.label {(d.marks q.1)[q.2]} = some ⟨1, x⟩ := by
    suffices ∃ m, IsArcOf d.sphere M l m ∧ (d.marks q.1)[q.2] ∈ m by
      obtain ⟨m, hm, h⟩ := this
      exact hm.mem_or _ h ⟨_, List.getElem_mem _⟩
    obtain ⟨v, hv, h⟩ := h
    generalize (d.marks q.1)[q.2] = x at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨m, hm, hm'.subset (by simpa using hv)⟩
    | @head x y h _ ih =>
      obtain ⟨m, hm, hy⟩ := ih
      by_cases hxy : x = y
      · exact ⟨m, hm, hxy ▸ hy⟩
      rw [hw] at h
      obtain ⟨m', hm', h'⟩ := hm.exists_isArcOf hS hN hl hy h.1 (v := x)
        ⟨Ne.symm hxy, w, Finset.pair_comm x y ▸ h.2⟩
      exact ⟨m', hm', h'.subset (by simp)⟩
  -- all marks in the word are on the wall
  have hwall {x : ℕ} (hx : x ∈ l) := ((hN.mem_iff x).1 ⟨l, hl, hx⟩).2
  have hon' (q : Puncture d.marks) {x : ℕ} (hx : x ∈ l) :
      IsOn d.sphere q {x} ↔ IsOn d.sphere q {a, b} := by
    have hc : l.IsChain fun x y => IsOn d.sphere q {x} ↔ IsOn d.sphere q {y} :=
      (hN.isChain l hl).imp_of_mem_imp fun x y hx hy h => by
        obtain ⟨A, u, u', hA, hxA, hyA, -, -⟩ := h.exists_ends
        rw [isOn_iff_of_isArc hS hM hA hxA.isInfix (hxA.subset (by simp)) (hwall hx).choose_spec,
          isOn_iff_of_isArc hS hM hA hxA.isInfix (List.mem_reverse.1 (hyA.subset (by simp)))
            (hwall hy).choose_spec]
    have h (x) (hx : x ∈ l) := hc.induction (fun x => IsOn d.sphere q {x} ↔
      IsOn d.sphere q {l.head (List.ne_nil_of_mem hx)}) l (fun _ _ h h' => h.symm.trans h')
        (fun _ => .rfl) x hx
    obtain ⟨y, hy, hyl⟩ := hm.exists_mem
    rw [← isOn_iff_of_isArc hS hM hm.isArc hm' hy (hwall hyl).choose_spec, h x hx, h y hyl]
  have h₂ {q : Puncture d.marks} (hq : (d.marks q.1)[q.2] ∈ l) : IsOn d.sphere q {a, b} :=
    (hon' q hq).1 ⟨_, Finset.mem_singleton_self _, .refl⟩
  have hne {x y : ℕ} (w l) (hx : d.sphere.label {x} = some ⟨2, w⟩)
      (hy : d.sphere.label {y} = some ⟨1, l⟩) : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    simpa using congrArg (Option.map Sigma.fst) hy
  have hright (q : Puncture d.marks) : (d.strand q.1 q.2).isRight ↔
      ∃ w, d.sphere.label {(d.marks q.1)[q.2]} = some ⟨2, w⟩ := by
    rcases label_mark d q with ⟨x, h, hx, -⟩ | ⟨w, h, hw⟩
    · exact iff_of_false (by simp [h]) fun ⟨w, hw⟩ => hne w _ hw hx rfl
    · exact iff_of_true (by simp [h]) ⟨_, hw⟩
  refine ⟨fun q => ⟨fun h => (h₁ q h.1).resolve_right fun ⟨_, x, hx⟩ => ?_,
    fun hq => ⟨h₂ hq, (hright q).2 (hwall hq)⟩⟩, fun x hx => ?_, fun h => ?_, fun h q hq =>
      ⟨hq, (hright q).2 (hwall ((h₁ q hq).resolve_right fun h' => h'.1 h))⟩⟩
  · obtain ⟨w, hw⟩ := (hright q).1 h.2
    exact hne w x hw hx rfl
  · obtain ⟨w', hw'⟩ := hwall hx
    have key {s : Finset ℕ} (hs : d.sphere.label s = some ⟨2, w⟩) (hxs : x ∈ s) :
        d.sphere.label {x} = some ⟨2, w⟩ :=
      (hF hs (Finset.singleton_subset_iff.2 hxs) hw').elim (fun e => hw'.trans (congrArg some e))
        fun h => (lt_irrefl _ h).elim
    obtain ⟨c, hc⟩ := ((hN.mem_iff x).1 ⟨l, hl, hx⟩).1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨v, hv, h⟩ := h₂ (q := ⟨c, i, hi⟩) hx
    rcases h.cases_head with rfl | ⟨y, hy, -⟩
    · exact key hw hv
    · exact key (hy.2.trans hw) (by simp)
  · by_contra hc
    obtain ⟨x, -, hx⟩ := hm.exists_mem
    have hx := List.head_mem (List.ne_nil_of_mem hx)
    obtain ⟨p, y, hy, hp⟩ := (hN.exists_line l hl hc).1 _
      (List.head?_eq_some_head (List.ne_nil_of_mem hx))
    obtain ⟨c, hcp⟩ := hM p y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcp
    obtain ⟨A, u, u', hA, hpA, hxA, -, -⟩ := hp.exists_ends
    obtain ⟨w, hw⟩ := (hright _).1 (h ⟨c, i, hi⟩ ((hon' _ hx).1 ((isOn_iff_of_isArc hS hM hA
      hpA.isInfix (List.mem_reverse.1 (hxA.subset (by simp))) (hwall hx).choose_spec).2
        ⟨_, Finset.mem_insert_self _ _, .refl⟩))).2
    exact hne w y hw hy rfl

/-- **If walls have the same words, they have like punctures.** -/
theorem HasWords.hasLikeWalls (d : SphereDrawing P E) {X : ℕ → StrandLabel P E d.regions}
    (hX : ∀ b i, X (d.marks b)[i] = d.strand b i)
    (hN : HasWords d.sphere {v | ∃ b, v ∈ d.marks b} (fun v => (decide (v ∈ d.marks true), X v))
      N) : HasLikeWalls d.around d.sphere d.strand := by
  intro t t' w ht ht' hc
  obtain ⟨l, hl, h₁, h₂, h₃⟩ := hN.exists_isOn_iff ht
  obtain ⟨l', hl', h₁', h₂', h₃'⟩ := hN.exists_isOn_iff ht'
  have hcl := h₃.symm.trans (hc.trans h₃')
  have hf := hN.map_eq l hl l' hl' w h₂ h₂' hcl
  have hn : l'.length = l.length := by simpa using congrArg List.length hf.symm
  have hS := isModelledAt_sphere d
  have hM (v x) (hx : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨_, d.mem_marks v x hx⟩
  have hp {l : List ℕ} (hl : l ∈ N) (i : ℕ) (hi : i < l.length) :
      ∃ q : Puncture d.marks, (d.marks q.1)[q.2] = l[i] := by
    obtain ⟨b, hb⟩ := ((hN.mem_iff l[i]).1 ⟨l, hl, List.getElem_mem hi⟩).1
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem hb
    exact ⟨⟨b, j, hj⟩, h⟩
  choose x hx using fun i : Fin l.length => hp hl i i.2
  choose y hy using fun i : Fin l.length => hp hl' i (hn.symm ▸ i.2)
  obtain ⟨e, he⟩ := MulAction.isMultiplyPretransitive_iff.1
    (Equiv.Perm.isMultiplyPretransitive (Puncture d.marks) l.length)
    (x := ⟨x, fun i j h => Fin.ext ((hN.nodup l hl).getElem_inj_iff.1 (by rw [← hx, ← hx, h]))⟩)
    (y := ⟨y, fun i j h => Fin.ext ((hN.nodup l' hl').getElem_inj_iff.1 (by rw [← hy, ← hy, h]))⟩)
  replace he (i) : e (x i) = y i := DFunLike.congr_fun he i
  have hown {q} (hq : IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight) : ∃ i, x i = q := by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem ((h₁ q).1 hq)
    exact ⟨⟨i, hi⟩, Supplements.injective_getElem d.nodup_marks ((hx _).trans h)⟩
  have hb (q : Puncture d.marks) : decide ((d.marks q.1)[q.2] ∈ d.marks true) = q.1 := by
    obtain ⟨_ | _, i⟩ := q
    · exact decide_eq_false fun h =>
        (List.nodup_append.1 d.nodup_marks).2.2 _ (List.getElem_mem _) _ h rfl
    · exact decide_eq_true (List.getElem_mem _)
  have hlike (i) : AreLike (x i) (y i) := by
    have h := List.getElem_of_eq hf (i := i.1) (by simp)
    rw [List.getElem_map, List.getElem_map, ← hx, ← hy, hX, hX, hb, hb, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm, ((h₁ _).2 (by rw [hx]; exact List.getElem_mem _)).2⟩
  refine ⟨e, fun q hq => ?_⟩
  obtain ⟨i, rfl⟩ := hown hq
  rw [he]
  refine ⟨(h₁' _).2 (by rw [hy]; exact List.getElem_mem _), (hlike i).1, (hlike i).2.1,
    fun q' m m' hq' h => ?_⟩
  obtain ⟨j, rfl⟩ := hown hq'
  rw [he]
  refine h.of_like (hlike i) (hlike j) rfl (fun u hu => ?_) (fun h => ?_) fun h => ?_
  · obtain ⟨m, hm, h⟩ := hN.exists_isArcOf_of_mem hS hl ((h₁ _).1 hq) hu
    exact ⟨m, hm.isArc, h⟩
  · rw [hx, hx] at h
    rw [hy, hy]
    exact hN.isAhead_getElem hS hM hl hl' hn hcl.1 i.2 j.2 h
  · rw [hx, hx] at h
    rw [hy, hy]
    exact hN.isAhead_getElem hS hM hl hl' hn hcl.1 j.2 i.2 h

end DefectTQFT.RTDefect

end
