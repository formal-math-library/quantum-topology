/-
The pieces of wall of a decorated sphere as arcs.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Pieces

/-!
# Pieces of wall as arcs

A piece of wall of a drawn sphere is a list of vertices.  Its points form an arc from a puncture to
a puncture, or to the same one, and these arcs meet at the punctures alone and cover the walls.

## Main definition and results

* `DefectTQFT.RTDefect.pieceArc`: the arc of a piece of wall.
* `DefectTQFT.RTDefect.eq_of_pieceArc_eq`, `pieceArc_ne`: it meets itself and others at ends alone.
* `DefectTQFT.RTDefect.exists_pieceArc_eq`: these arcs cover the walls.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Arc

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ}

/-- One can run along a path of edges, so that every edge takes the time one. -/
theorem exists_arc : ∀ {l : List ℕ}, l.IsChain (IsWallEdge S) → 2 ≤ l.length →
    ∃ w : ℝ → S.Space, Continuous w ∧ ∀ i (_ : i + 1 < l.length) (h : {l[i], l[i + 1]} ∈ S.faces),
      ∀ t ∈ Icc (i : ℝ) (i + 1), w t = edgePoint h (t - i)
  | [], _, h | [_], _, h => by simp at h
  | [a, b], hc, _ => by
    have hf : {a, b} ∈ S.faces :=
      mem_faces.2 (by rw [(List.isChain_pair.1 hc).2.choose_spec]; rfl)
    refine ⟨edgePoint hf, continuous_edgePoint hf, fun i hi h t _ => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    simp
  | a :: b :: c :: l, hc, _ => by
    obtain ⟨hab, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨w, hw, h⟩ := exists_arc hc (by simp)
    have hf : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
    have hf' : {b, c} ∈ S.faces :=
      mem_faces.2 (by rw [(List.isChain_cons_cons.1 hc).1.2.choose_spec]; rfl)
    have h₀ : edgePoint hf 1 = w 0 := by
      refine eq_of_support_eq_singleton (support_edgePoint_one hf) ?_
      rw [h 0 (by simp) hf' 0 (by simp), Nat.cast_zero, sub_zero]
      exact support_edgePoint_zero hf'
    refine ⟨fun t => if t ≤ 1 then edgePoint hf t else w (t - 1),
      (continuous_edgePoint hf).if_le (by fun_prop) continuous_id continuous_const fun t ht => by
        rw [show t = 1 from ht, h₀, sub_self], fun i hi hf'' t ht => ?_⟩
    rcases i with _ | i
    · simp only [Nat.cast_zero, zero_add] at ht
      simp [ht.2]
    · push_cast at ht
      have h₁ : (if t ≤ 1 then edgePoint hf t else w (t - 1)) = w (t - 1) := by
        split_ifs with ht'
        · obtain rfl : t = 1 := le_antisymm ht' (by linarith [ht.1, (i.cast_nonneg : (0 : ℝ) ≤ i)])
          rw [h₀, sub_self]
        · rfl
      refine h₁.trans ?_
      rw [h i (by simpa using hi) hf'' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      congr 1
      push_cast
      ring

variable {l : List ℕ} (hl : IsPiece S M l) (hn : 2 ≤ l.length)

/-- The points of a piece of wall: one comes to its vertex `i` at the time `i`. -/
def pieceArc : ℝ → S.Space :=
  (exists_arc hl.1 hn).choose

theorem continuous_pieceArc : Continuous (pieceArc hl hn) :=
  (exists_arc hl.1 hn).choose_spec.1

theorem pieceArc_eq {i : ℕ} (hi : i + 1 < l.length) (h : {l[i], l[i + 1]} ∈ S.faces) {t : ℝ}
    (ht : t ∈ Icc (i : ℝ) (i + 1)) : pieceArc hl hn t = edgePoint h (t - i) :=
  (exists_arc hl.1 hn).choose_spec.2 i hi h t ht

include hl in
theorem isWallEdge_of_isPiece {i : ℕ} (hi : i + 1 < l.length) : IsWallEdge S l[i] l[i + 1] :=
  List.isChain_iff_getElem.1 hl.1 i hi

include hl in
theorem mem_faces_of_isPiece {i : ℕ} (hi : i + 1 < l.length) : {l[i], l[i + 1]} ∈ S.faces :=
  mem_faces.2 (by rw [(isWallEdge_of_isPiece hl hi).2.choose_spec]; rfl)

theorem support_pieceArc {i : ℕ} (hi : i + 1 < l.length) {t : ℝ} (ht : t ∈ Ioo (i : ℝ) (i + 1)) :
    S.support (pieceArc hl hn t).1 = {l[i], l[i + 1]} := by
  rw [pieceArc_eq hl hn hi (mem_faces_of_isPiece hl hi) (Ioo_subset_Icc_self ht)]
  exact support_edgePoint _ (isWallEdge_of_isPiece hl hi).1 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem support_pieceArc_natCast {i : ℕ} (hi : i < l.length) :
    S.support (pieceArc hl hn i).1 = {l[i]} := by
  rcases i with _ | i
  · rw [pieceArc_eq hl hn hn (mem_faces_of_isPiece hl hn) (by simp)]
    simpa using support_edgePoint_zero (mem_faces_of_isPiece hl hn)
  · rw [pieceArc_eq hl hn hi (mem_faces_of_isPiece hl hi) (by simp)]
    simpa using support_edgePoint_one (mem_faces_of_isPiece hl hi)

/-- A time between the ends is the time of a vertex or of an edge. -/
theorem exists_eq_or_mem_Ioo {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ((n : ℝ) - 1)) :
    ∃ i : ℕ, i < n ∧ t = i ∨ i + 1 < n ∧ t ∈ Ioo (i : ℝ) (i + 1) := by
  refine ⟨⌊t⌋₊, ?_⟩
  have h₁ := Nat.floor_le ht.1
  have h₂ := Nat.lt_floor_add_one t
  rcases h₁.eq_or_lt with h | h
  · exact .inl ⟨by exact_mod_cast (h.trans_lt (by linarith [ht.2]) : (⌊t⌋₊ : ℝ) < n), h.symm⟩
  · exact .inr ⟨by exact_mod_cast (by linarith [ht.2] : (⌊t⌋₊ : ℝ) + 1 < n), h, h₂⟩

theorem infix_getElem {i : ℕ} (hi : i + 1 < l.length) : [l[i], l[i + 1]] <:+: l :=
  List.infix_iff_getElem?.2 ⟨i, by simp; omega, fun
    | 0, _ => by simp
    | 1, _ => by simp [Nat.add_comm 1 i, hi]⟩

include hl in
/-- Three vertices of a piece of wall in a row are different. -/
theorem getElem_ne_of_isPiece {i : ℕ} (hi : i + 2 < l.length) : l[i] ≠ l[i + 2] := fun h =>
  hl.2.1 l[i] l[i + 1] (List.infix_iff_getElem?.2 ⟨i, by simp; omega, fun
    | 0, _ => by simp
    | 1, _ => by simp [Nat.add_comm 1 i]
    | 2, _ => by simp [Nat.add_comm 2 i, hi, h]⟩)

theorem pair_eq_pair_iff {a b c e : ℕ} :
    ({a, b} : Finset ℕ) = {c, e} ↔ a = c ∧ b = e ∨ a = e ∧ b = c := by
  rw [← Finset.coe_inj]
  simpa using Set.pair_eq_pair_iff

/-- The reversed piece of wall is run through backwards. -/
theorem pieceArc_reverse (hl' : IsPiece S M l.reverse) (hn' : 2 ≤ l.reverse.length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (l.length - 1)) :
    pieceArc hl' hn' t = pieceArc hl hn (l.length - 1 - t) := by
  obtain ⟨i, hi, hti⟩ : ∃ i : ℕ, i + 1 < l.length ∧ t ∈ Icc (i : ℝ) (i + 1) := by
    obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, h⟩⟩ := exists_eq_or_mem_Ioo ht
    · rcases i with _ | i
      · exact ⟨0, hn, by simp⟩
      · exact ⟨i, hi, by simp⟩
    · exact ⟨i, hi, Ioo_subset_Icc_self h⟩
  obtain ⟨j, hj⟩ : ∃ j, l.length = i + j + 2 := ⟨l.length - (i + 2), by omega⟩
  have hj' : (l.length : ℝ) = i + j + 2 := by exact_mod_cast hj
  have e₁ : l.reverse[i]'(by simp; omega) = l[j + 1] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have e₂ : l.reverse[i + 1]'(by simp; omega) = l[j] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hf := mem_faces_of_isPiece hl' (i := i) (by simp; omega)
  have hf' := mem_faces_of_isPiece hl (i := j) (by omega)
  rw [pieceArc_eq hl' hn' _ hf hti,
    pieceArc_eq hl hn _ hf' ⟨by linarith [hti.2], by linarith [hti.1]⟩]
  refine Subtype.ext (funext fun v => ?_)
  rw [edgePoint_apply _ ⟨by linarith [hti.1], by linarith [hti.2]⟩, edgePoint_apply _
    ⟨by linarith [hti.2], by linarith [hti.1]⟩, e₁, e₂, hj', add_comm]
  congr 2 <;> ring

/-- A common point of two pieces of wall, inside of the first one, is a common vertex or on a common
edge. -/
theorem eq_or_of_pieceArc_eq {l' : List ℕ} (hl' : IsPiece S M l') (hn' : 2 ≤ l'.length) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (l.length - 1)) (ht : t ∈ Icc (0 : ℝ) (l'.length - 1))
    (h : pieceArc hl hn s = pieceArc hl' hn' t) :
    (∃ (i j : ℕ) (hi : i + 1 < l.length) (hj : j < l'.length), 0 < i ∧ s = i ∧ t = j ∧
      l[i] = l'[j]) ∨
    ∃ (i j : ℕ) (hi : i + 1 < l.length) (hj : j + 1 < l'.length), s ∈ Ioo (i : ℝ) (i + 1) ∧
      t ∈ Ioo (j : ℝ) (j + 1) ∧ ({l[i], l[i + 1]} : Finset ℕ) = {l'[j], l'[j + 1]} := by
  obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, hsi⟩⟩ := exists_eq_or_mem_Ioo (Ioo_subset_Icc_self hs) <;>
    obtain ⟨j, ⟨hj, rfl⟩ | ⟨hj, htj⟩⟩ := exists_eq_or_mem_Ioo ht
  · refine .inl ⟨i, j, ?_, hj, by exact_mod_cast hs.1, rfl, rfl, Finset.singleton_injective ?_⟩
    · have := hs.2
      rw [lt_sub_iff_add_lt] at this
      exact_mod_cast this
    · rw [← support_pieceArc_natCast hl hn, h, support_pieceArc_natCast]
  · have e := support_pieceArc_natCast hl hn hi
    rw [h, support_pieceArc hl' hn' hj htj] at e
    exact absurd (congrArg Finset.card e)
      (by simp [Finset.card_pair (isWallEdge_of_isPiece hl' hj).1])
  · have e := support_pieceArc hl hn hi hsi
    rw [h, support_pieceArc_natCast hl' hn' hj] at e
    exact absurd (congrArg Finset.card e)
      (by simp [Finset.card_pair (isWallEdge_of_isPiece hl hi).1])
  · exact .inr ⟨i, j, hi, hj, hsi, htj, by
      rw [← support_pieceArc hl hn hi hsi, h, support_pieceArc hl' hn' hj htj]⟩

end Arc

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {l l' : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)

include hl in
/-- A piece of wall passes no vertex twice, but its ends may be equal. -/
theorem nodup_tail_of_isPiece : l.tail.Nodup := by
  match l, hl with
  | [], _ => simp
  | [_], _ => simp
  | p :: u :: l, hl =>
    obtain ⟨l', hl', hp, hn⟩ := exists_isPiece_nodup d ((hl.2.2 0 (by simp)).2 (.inl rfl))
      (List.isChain_cons_cons.1 hl.1).1
    rwa [← eq_of_isPiece (isModelledAt_sphere d) (M := {v | ∃ b, v ∈ d.marks b})
      (fun v x hx => ⟨_, d.mem_marks v x hx⟩) hl hl' ⟨[], l, rfl⟩ hp.isInfix] at hn

include hl in
theorem getElem_inj_of_isPiece {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hi₀ : 0 < i)
    (hj₀ : 0 < j) (h : l[i] = l[j]) : i = j := by
  have hn := nodup_tail_of_isPiece hl
  have := (hn.getElem_inj_iff (i := i - 1) (j := j - 1) (hi := by simp; omega)
    (hj := by simp; omega)).1 (by simpa [Nat.sub_add_cancel hi₀, Nat.sub_add_cancel hj₀] using h)
  omega

include hl in
/-- A piece of wall passes no edge twice. -/
theorem eq_of_pair_eq {i j : ℕ} (hi : i + 1 < l.length) (hj : j + 1 < l.length)
    (h : ({l[i], l[i + 1]} : Finset ℕ) = {l[j], l[j + 1]}) : i = j := by
  by_cases e : l[i + 1] = l[j + 1]
  · have := getElem_inj_of_isPiece hl hi hj (by omega) (by omega) e
    omega
  have h₁ : l[i + 1] = l[j] := by
    have := h.subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simpa [e] using this
  have h₂ : l[i] = l[j + 1] := by
    have := h.superset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simpa [Ne.symm e, eq_comm] using this
  rcases i.eq_zero_or_pos with rfl | hi₀
  · rcases j.eq_zero_or_pos with rfl | hj₀
    · rfl
    · obtain rfl := getElem_inj_of_isPiece hl hi (by omega) (by omega) hj₀ h₁
      exact (getElem_ne_of_isPiece hl hj h₂).elim
  · obtain rfl := getElem_inj_of_isPiece hl (by omega) hj hi₀ (by omega) h₂
    exact (getElem_ne_of_isPiece hl hi h₁.symm).elim

/-- **A piece of wall is an arc**, but its ends may be equal. -/
theorem eq_of_pieceArc_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) (l.length - 1))
    (ht : t ∈ Icc (0 : ℝ) (l.length - 1)) (h : pieceArc hl hn s = pieceArc hl hn t) : s = t := by
  rcases eq_or_of_pieceArc_eq hl hn hl hn hs ht h with ⟨i, j, hi, hj, hi₀, rfl, rfl, e⟩ |
    ⟨i, j, hi, hj, hsi, htj, e⟩
  · have h₁ := hl.2.2 i (by omega)
    have h₂ := hl.2.2 j hj
    rw [← e, h₁] at h₂
    rw [getElem_inj_of_isPiece hl (by omega) hj hi₀ (by omega) e]
  · obtain rfl := eq_of_pair_eq hl hi hj e
    have hf := mem_faces_of_isPiece hl hi
    rw [pieceArc_eq hl hn hi hf (Ioo_subset_Icc_self hsi),
      pieceArc_eq hl hn hi hf (Ioo_subset_Icc_self htj)] at h
    have := injOn_edgePoint hf (isWallEdge_of_isPiece hl hi).1
      (by constructor <;> linarith [hsi.1, hsi.2]) (by constructor <;> linarith [htj.1, htj.2]) h
    linarith

/-- **Two pieces of wall meet at ends alone.** -/
theorem pieceArc_ne (hl' : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l') (hn' : 2 ≤ l'.length)
    (h : l ≠ l') (h' : l.reverse ≠ l') {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) (l.length - 1))
    (ht : t ∈ Icc (0 : ℝ) (l'.length - 1)) : pieceArc hl hn s ≠ pieceArc hl' hn' t := by
  have hM (v x) (hx : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨_, d.mem_marks v x hx⟩
  intro e
  rcases eq_or_of_pieceArc_eq hl hn hl' hn' hs ht e with ⟨i, j, hi, hj, hi₀, rfl, rfl, e'⟩ |
    ⟨i, j, hi, hj, hsi, htj, e'⟩
  · refine (eq_or_eq_of_isPiece (isModelledAt_sphere d) hM hl hl' (List.getElem_mem (n := i) _)
      (by rw [e']; exact List.getElem_mem hj) fun h => ?_).elim h h'
    have := (hl.2.2 i (by omega)).1 h
    omega
  · have hi' := infix_getElem hi
    rcases pair_eq_pair_iff.1 e' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h (eq_of_isPiece (isModelledAt_sphere d) hM hl hl' hi' (h₁ ▸ h₂ ▸ infix_getElem hj))
    · refine h' (eq_of_isPiece (isModelledAt_sphere d) hM (isPiece_reverse hl) hl'
        (by simpa using List.reverse_infix.2 hi') (h₁ ▸ h₂ ▸ infix_getElem hj))

include hl hn in
/-- A piece of wall is not its own reverse. -/
theorem ne_reverse_of_isPiece : l ≠ l.reverse := by
  match l, hl, hn with
  | p :: u :: l, hl, _ =>
    intro h
    exact ne_of_isPiece hl ⟨l, rfl⟩ (h ▸ ⟨l, rfl⟩)

/-- **The pieces cover the walls.** -/
theorem exists_pieceArc_eq {x : d.sphere.Space} {a b : ℕ} (hab : IsWallEdge d.sphere a b)
    (hx : d.sphere.support x.1 ⊆ {a, b}) :
    ∃ (l : List ℕ) (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length),
      ∃ t ∈ Icc (0 : ℝ) (l.length - 1), pieceArc hl hn t = x := by
  obtain ⟨l, hl, h⟩ := exists_isPiece_infix hab
  obtain ⟨i, hi, h⟩ := List.infix_iff_getElem?.1 h
  have hi' : i + 1 < l.length := by simp at hi; omega
  clear hi
  obtain rfl : l[i] = a := by
    simpa [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi')] using h 0 (by simp)
  obtain rfl : l[i + 1] = b := by
    simpa [Nat.add_comm 1 i, List.getElem?_eq_getElem hi'] using h 1 (by simp)
  have hf := mem_faces_of_isPiece hl hi'
  obtain ⟨hb, he⟩ := eq_edgePoint hf hab.1 hx
  have hi'' : ((i : ℝ) + 1) ≤ l.length - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hi'
  refine ⟨l, hl, by omega, i + x.1 l[i + 1],
    ⟨add_nonneg i.cast_nonneg hb.1, by linarith [hb.2]⟩, ?_⟩
  rw [pieceArc_eq hl _ hi' hf ⟨by linarith [hb.1], by linarith [hb.2]⟩, add_sub_cancel_left, he]

/-- The points of walls are on edges of walls. -/
theorem exists_isWallEdge_support {x : d.sphere.Space} (hx : x ∈ wallPoints d.sphere) :
    ∃ a b, IsWallEdge d.sphere a b ∧ d.sphere.support x.1 ⊆ {a, b} := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  by_cases hs : d.sphere.support x.1 = {v}
  · obtain ⟨a, b, -, hn, -⟩ := exists_wallEdges (isModelledAt_sphere d) (by rw [← hs]; exact hw)
    exact ⟨v, a, (hn a).2 (.inl rfl), hs.le.trans (by simp)⟩
  · obtain ⟨u, hu, h⟩ := exists_isWallEdge hv (labelAt_ne hw (by decide)) hs
    exact ⟨v, u, hu, h.le⟩

variable (d) in
/-- There are finitely many pieces of wall. -/
theorem finite_setOf_isPiece :
    {l | IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ 2 ≤ l.length}.Finite := by
  refine Set.Finite.of_finite_image (f := fun l => (l.headD 0, l.tail.headD 0))
    ((d.sphere.vertexFinset ×ˢ d.sphere.vertexFinset).finite_toSet.subset ?_) ?_
  · rintro _ ⟨l, ⟨hl, hn⟩, rfl⟩
    match l, hl, hn with
    | a :: b :: l, hl, _ =>
      have h := subset_vertexFinset (mem_faces_of_isPiece hl (i := 0) (by simp))
      simpa [Finset.insert_subset_iff] using h
  · rintro l ⟨hl, hn⟩ l' ⟨hl', hn'⟩ h
    match l, hl, hn, l', hl', hn', h with
    | a :: b :: l, hl, _, a' :: b' :: l', hl', _, h =>
      obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h
      exact eq_of_isPiece (isModelledAt_sphere d) (M := {v | ∃ b, v ∈ d.marks b})
        (fun v x hx => ⟨_, d.mem_marks v x hx⟩) hl hl' ⟨[], l, rfl⟩ ⟨[], l', rfl⟩

end DefectTQFT.RTDefect
