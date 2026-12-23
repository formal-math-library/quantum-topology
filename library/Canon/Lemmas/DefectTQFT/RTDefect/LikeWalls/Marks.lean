/-
Rows of points of lines and walls alone.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.StarWords
import Canon.Lemmas.Supplements.RTDefect.Marks

/-!
# Rows without vertices in regions

The vertices in regions can be left out of two rows on a decorated sphere, one after the other.  The
words of the walls stay the same.

## Main results

* `DefectTQFT.RTDefect.IsRowed.exists_removal`: one vertex is left out.
* `DefectTQFT.RTDefect.IsRowed.exists_marks`: only points of lines and walls remain.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements Relation

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Walls

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {R : Set (ℕ × ℕ)}

theorem _root_.Supplements.IsMove.mono {R' : Set (ℕ × ℕ)} (h : IsMove R S S') (hR : R' ⊆ R) :
    IsMove R' S S' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exacts [.cut h₁ h₂ (fun r hr => h₃ r (hR hr)) h₄ h₅,
    .exchange h₁ h₂ (fun r hr => h₃ r (hR hr)) h₄ h₅ h₆ h₇ h₈]

/-- Along the walls one comes as far as before a move, and from every wall to a wall that was there
before. -/
theorem reflTransGen_isWallEdge_of_isMove (h : IsMove R S S') (u t : ℕ) :
    (IsWallEdge S u t → ReflTransGen (IsWallEdge S') u t) ∧
      (IsWallEdge S' u t → ∃ v t', ReflTransGen (IsWallEdge S') u v ∧ IsWallEdge S v t') := by
  obtain @⟨a, b, w, hab, he, -, hw, rfl⟩ | ⟨hab, hc, -, hw, hxy, hc', hw', hT⟩ := h
  · have hself {u t : ℕ} (h : IsWallEdge S u t) : u ≠ w ∧ t ≠ w :=
      ⟨ne_of_mem_of_not_mem (mem_vertices_of_mem h.mem_faces (by simp)) hw,
        ne_of_mem_of_not_mem (mem_vertices_of_mem h.mem_faces (by simp)) hw⟩
    constructor
    · intro h
      by_cases hs : ({a, b} : Finset ℕ) ⊆ {u, t}
      · have e := Finset.eq_of_subset_of_card_le hs
          (by rw [Finset.card_pair hab, Finset.card_pair h.1])
        have hut (v) (hv : v ∈ ({u, t} : Finset ℕ)) : IsWallEdge (S.starEdge a b w) w v :=
          (isWallEdge_starEdge_iff hab he hw).2 ⟨by simpa using e.symm.subset hv, e ▸ h.2⟩
        exact .head (hut u (by simp)).symm (.single (hut t (by simp)))
      · exact .single ((isWallEdge_starEdge_of_ne (hself h).1 (hself h).2).2 ⟨h, hs⟩)
    · intro h
      have hnew {t : ℕ} (h : IsWallEdge (S.starEdge a b w) w t) :
          IsWallEdge (S.starEdge a b w) w a ∧ IsWallEdge S a b := by
        have h := ((isWallEdge_starEdge_iff hab he hw).1 h).2
        exact ⟨(isWallEdge_starEdge_iff hab he hw).2 ⟨.inl rfl, h⟩, hab, h⟩
      rcases eq_or_ne u w with rfl | hu
      · exact ⟨a, b, .single (hnew h).1, (hnew h).2⟩
      rcases eq_or_ne t w with rfl | ht
      · exact ⟨a, b, .head h (.single (hnew h.symm).1), (hnew h.symm).2⟩
      · exact ⟨u, t, .refl, ((isWallEdge_starEdge_of_ne hu ht).1 h).1⟩
  · have key (u t : ℕ) : IsWallEdge S' u t ↔ IsWallEdge S u t := by
      rw [← isWallEdge_starEdge_of_region hxy (mem_faces.2 (by rw [hc']; rfl)) hw' hc', hT,
        isWallEdge_starEdge_of_region hab (mem_faces.2 (by rw [hc]; rfl)) hw hc]
    exact ⟨fun h => .single ((key u t).2 h), fun h => ⟨u, t, .refl, (key u t).1 h⟩⟩

end Walls

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' : StratifiedComplex (HigherLabel P E) 1} {left right : ℕ} {row : Bool → List ℕ}
  {X : ℕ → StrandLabel P E I} {R : Set (ℕ × ℕ)}

/-- The words of the walls do not change in a move. -/
theorem HasWords.of_isMove {α : Type*} {f : ℕ → α} {N : Set (List ℕ)} {M : Set ℕ}
    (h : HasWords S M f N) (hM : M ⊆ S.vertices) (hm : IsMove R S S') : HasWords S' M f N := by
  have hM' := hM.trans hm.isFiner.subset
  obtain ⟨hab, he, -, hw, rfl⟩ | ⟨hab, hc, -, hw, hxy, hc', hw', hT⟩ := hm
  · exact (HasWords.starEdge hM hab he hw).2 h
  · refine (HasWords.starEdge hM' hxy (mem_faces.2 (by rw [hc']; rfl)) hw').1 (hT ▸ ?_)
    exact (HasWords.starEdge hM hab (mem_faces.2 (by rw [hc]; rfl)) hw).2 h

theorem HasWords.of_reflTransGen {α : Type*} {f : ℕ → α} {N : Set (List ℕ)} {M : Set ℕ}
    (h : HasWords S M f N) (hM : M ⊆ S.vertices) (hm : ReflTransGen (IsMove R) S S') :
    HasWords S' M f N := by
  induction hm with
  | refl => exact h
  | tail hm hm' ih => exact ih.of_isMove (hM.trans (isFiner_of_reflTransGen hm).subset) hm'

/-- The edges `R` keep their labels in a move, and tangent vectors on them remain. -/
theorem label_and_isTangentOf_of_isMove (hm : IsMove R S S')
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {r : ℕ × ℕ} (hr : r ∈ R)
    (hne : r.1 ≠ r.2) (hf : {r.1, r.2} ∈ S.faces) : S'.label {r.1, r.2} = S.label {r.1, r.2} ∧
      ∀ (X : StrandLabel P E I) ε, IsTangentOf S X ε r.1 r.2 → IsTangentOf S' X ε r.1 r.2 := by
  have hF := hm.isFiner
  have h₁ : r.1 ∈ S.vertices := mem_vertices_of_mem hf (by simp)
  have h₂ : r.2 ∈ S.vertices := mem_vertices_of_mem hf (by simp)
  obtain ⟨hab, he, hR, hw, rfl⟩ | @⟨a, b, x, y, w, c, hab, hc, hR, hw, hxy, hc', hw', hT⟩ := hm
  · exact ⟨label_starEdge_of_ne hab hw h₁ h₂ hne (hR r hr), fun X ε =>
      (isTangentOf_starEdge_iff hab he hw hS hne hf (hR r hr)).2⟩
  have he : {a, b} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
  have he' : {x, y} ∈ S'.faces := mem_faces.2 (by rw [hc']; rfl)
  have hl := label_starEdge_of_ne hab hw h₁ h₂ hne (hR r hr)
  have hxy' : ({r.1, r.2} : Finset ℕ) ≠ {x, y} := fun e => by
    have h : {r.1, r.2} ∈ (S.starEdge a b w).faces := mem_faces.2 (hl ▸ mem_faces.1 hf)
    rw [← hT] at h
    exact (mem_faces_starEdge.1 h).1 e.symm.subset
  have hl' := label_starEdge_of_ne hxy hw' (hF.subset h₁) (hF.subset h₂) hne hxy'
  rw [hT] at hl'
  have hf' : {r.1, r.2} ∈ S'.faces := mem_faces.2 (by rw [← hl', hl]; exact mem_faces.1 hf)
  refine ⟨hl'.symm.trans hl, fun X ε h => ?_⟩
  rw [← isTangentOf_starEdge_iff hxy he' hw' (hF.isDefectSphere hS) hne hf' hxy', hT,
    isTangentOf_starEdge_iff hab he hw hS hne hf (hR r hr)]
  exact h

namespace IsRowed

variable (h : IsRowed S left right row X)
include h

theorem nodup_row (b : Bool) : (left :: row b ++ [right]).Nodup := by
  have hn := h.nodup
  cases b <;>
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append, List.cons_append,
      List.not_mem_nil, not_or] at hn ⊢ <;> grind

theorem exists_region {b : Bool} {u v : ℕ} (huv : [u, v] <:+: left :: row b ++ [right]) :
    ∃ c, S.label {u, v} = some ⟨3, c⟩ :=
  List.isChain_pair.1 (List.IsChain.infix (h.isChain b) huv)

theorem mem_vertices {b : Bool} {v : ℕ} (hv : v ∈ left :: row b ++ [right]) : v ∈ S.vertices := by
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨u, hu⟩ := exists_mem_arrows (e := right) hv
    obtain ⟨c, hc⟩ := h.exists_region hu
    exact mem_vertices_of_mem (mem_faces.2 (by rw [hc]; rfl)) (Finset.mem_insert_self v _)
  · obtain ⟨c, hc⟩ := h.label_ends v (by simpa using .inr (List.mem_singleton.1 hv))
    exact mem_faces.2 (by rw [hc]; rfl)

/-- Rows remain rows in a move that leaves their edges as they are. -/
theorem of_isMove (hm : IsMove {r | ∃ b, r ∈ arrows (left :: row b ++ [right])} S S') :
    IsRowed S' left right row X := by
  have hF := hm.isFiner
  have key (b : Bool) {u v : ℕ} (huv : [u, v] <:+: left :: row b ++ [right]) :
      S'.label {u, v} = S.label {u, v} ∧
      ∀ (Y : StrandLabel P E I) (ε : ℤˣ), IsTangentOf S Y ε u v → IsTangentOf S' Y ε u v := by
    obtain ⟨c, hc⟩ := h.exists_region huv
    exact label_and_isTangentOf_of_isMove hm h.isDefectSphere (r := (u, v)) ⟨b, huv⟩
      (by simpa using (h.nodup_row b).sublist huv.sublist) (mem_faces.2 (by rw [hc]; rfl))
  refine ⟨hF.isDefectSphere h.isDefectSphere, h.nodup, fun v hv => ?_, fun b => ?_,
    fun b p v hpv hp => ?_, fun v x hx => ?_, fun u t hut => ?_⟩
  · rw [hF.label_eq v (h.mem_vertices (b := true) (by simp at hv ⊢; grind))]
    exact h.label_ends v hv
  · refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun u v A B e => ?_
    have huv : [u, v] <:+: left :: row b ++ [right] := ⟨A, B, by simp [e]⟩
    rw [(key b huv).1]
    exact h.exists_region huv
  · have huv : [p, v] <:+: left :: row b ++ [right] := List.infix_cons_iff.2 (.inr hpv)
    refine (key b huv).2 _ _ (h.isTangentOf b p v hpv ?_)
    rwa [← hF.label_eq p (h.mem_vertices (huv.subset (by simp)))]
  · have hv := hF.mem_of_line v x hx
    rw [hF.orient_eq v hv]
    exact h.mem_row v x (hF.label_eq v hv ▸ hx)
  · obtain ⟨v, t', hv, ht'⟩ := (reflTransGen_isWallEdge_of_isMove hm u t).2 hut
    obtain ⟨p, b, hp, hpc, hvp⟩ := h.exists_mem v t' ht'
    refine ⟨p, b, hp, ?_, hv.trans (hvp.lift' id
      fun u t => (reflTransGen_isWallEdge_of_isMove hm u t).1)⟩
    rwa [hF.label_eq p (h.mem_vertices (b := b) (by simp [hp]))]

theorem of_reflTransGen
    (hm : ReflTransGen (IsMove {r | ∃ b, r ∈ arrows (left :: row b ++ [right])}) S S') :
    IsRowed S' left right row X := by
  induction hm with
  | refl => exact h
  | tail _ hm ih => exact ih.of_isMove hm

theorem isTangentOf_of_infix {b : Bool} {p v : ℕ} (hv : [p, v] <:+: left :: row b ++ [right])
    (hp : ∀ c, S.label {p} ≠ some ⟨3, c⟩) : IsTangentOf S (X p) (if b then 1 else -1) p v := by
  rcases List.infix_cons_iff.1 hv with ⟨t, ht⟩ | hv
  · obtain ⟨c, hc⟩ := h.label_ends left (by simp)
    exact absurd ((List.cons.inj ht).1 ▸ hc) (hp c)
  · exact h.isTangentOf b p v hv hp

/-- A vertex in a region can be left out of the rows if its neighbours there are joined. -/
theorem erase {b : Bool} {A B : List ℕ} {p c q : ℕ} (hb : c ∈ row b)
    (e : left :: row b ++ [right] = A ++ p :: c :: q :: B) (hc : ∃ r, S.label {c} = some ⟨3, r⟩)
    (hl : ∃ r, S.label {p, q} = some ⟨3, r⟩) (ht : (∀ r, S.label {p} ≠ some ⟨3, r⟩) →
      IsTangentOf S (X p) (if b then 1 else -1) p q) :
    IsRowed S left right (fun b => (row b).erase c) X := by
  have hn := h.nodup
  have hnew (b' : Bool) {u v : ℕ} (huv : [u, v] <:+: left :: (row b').erase c ++ [right]) :
      (b', u, v) = (b, p, q) ∨ [u, v] <:+: left :: row b' ++ [right] := by
    by_cases hb' : c ∈ row b'
    · obtain rfl : b' = b := by
        cases b <;> cases b' <;> grind
      have hl : left ≠ c := by
        cases b' <;> grind
      have hcA : c ∉ A ++ [p] := fun hcA => by
        have := e ▸ h.nodup_row b'
        simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at this hcA
        grind
      have he : left :: (row b').erase c ++ [right] = A ++ p :: q :: B := by
        rw [List.cons_append, ← List.erase_append_left _ hb', ← List.erase_cons_tail (by simpa),
          ← List.cons_append, e, List.append_cons, List.erase_append_right _ hcA,
          List.erase_cons_head, ← List.append_cons]
      exact e ▸ (eq_or_mem_arrows (r := (u, v)) (he ▸ huv)).imp_left (congrArg _)
    · exact .inr (List.erase_of_not_mem hb' ▸ huv)
  have hne {b : Bool} {v : ℕ} (hv : ∀ r, S.label {v} ≠ some ⟨3, r⟩) (hb : v ∈ row b) :
      v ∈ (row b).erase c := by
    refine (List.mem_erase_of_ne ?_).2 hb
    rintro rfl
    exact hc.elim hv
  refine ⟨h.isDefectSphere, hn.sublist ?_, h.label_ends, fun b' => ?_, fun b' u v huv hu => ?_,
    fun v x hx => hne (by simp [hx]) (h.mem_row v x hx), fun u t hut => ?_⟩
  · exact ((List.erase_sublist.append List.erase_sublist).cons_cons _).cons_cons _
  · refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun u v A B e => ?_
    obtain h' | h' := hnew b' (u := u) (v := v) ⟨A, B, by rw [e]; simp⟩
    · cases h'
      exact hl
    · exact h.exists_region h'
  · obtain h' | h' := hnew b' (List.infix_cons_iff.2 (.inr huv))
    · cases h'
      exact ht hu
    · exact h.isTangentOf_of_infix h' hu
  · obtain ⟨p, b', hp, hpc, hup⟩ := h.exists_mem u t hut
    exact ⟨p, b', hne hpc hp, hpc, hup⟩

/-- **A vertex in a region can be left out of the rows.** -/
theorem exists_removal {c : ℕ} (hc : ∃ r, S.label {c} = some ⟨3, r⟩) :
    ∃ Q row', ReflTransGen (IsMove ∅) S Q ∧ IsRowed Q left right row' X ∧
      ∀ b v, v ∈ row' b ↔ v ∈ row b ∧ v ≠ c := by
  by_cases hb : ∃ b, c ∈ row b
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hb
    obtain ⟨A', p, hA⟩ := ((left :: A).eq_nil_or_concat').resolve_left (List.cons_ne_nil left A)
    obtain ⟨q, B', hB⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil right B)
    have e : left :: row b ++ [right] = A' ++ p :: c :: q :: B' := by
      rw [hAB, ← hB, ← List.cons_append, hA]
      simp
    have hrow (b' v) : v ∈ (row b').erase c ↔ v ∈ row b' ∧ v ≠ c := by
      rw [List.Nodup.mem_erase_iff ((h.nodup_row b').sublist (by simp)), and_comm]
    have hR (b' : Bool) {r : ℕ × ℕ} (hr : r ∈ arrows (left :: row b' ++ [right])) :
        (∀ u, ({r.1, r.2} : Finset ℕ) = {c, u} → u = p ∨ u = q) ∧
          (({r.1, r.2} : Finset ℕ) = {p, q} → p ∈ [left, right]) := by
      by_cases hb' : b' = b
      · subst hb'
        have hr := eq_or_eq_and_ne_of_mem_arrows (e ▸ h.nodup_row b') (e ▸ hr)
        exact ⟨hr.1, fun e => absurd e hr.2⟩
      have hends {v u} (hv : ({r.1, r.2} : Finset ℕ) = {v, u})
          (h₂ : v ∈ left :: row b ++ [right]) : v ∈ [left, right] := by
        have h₁ : v ∈ left :: row b' ++ [right] := List.IsInfix.subset hr
          (by simpa using hv.symm.subset (Finset.mem_insert_self v _))
        have := h.nodup
        cases b <;> cases b' <;> grind
      refine ⟨fun u hu => ?_, fun hpq => hends hpq (by simp [e])⟩
      have := hends hu (by simp [hb])
      have := h.nodup
      cases b <;> grind
    have hp : [p, c] <:+: left :: row b ++ [right] := ⟨A', q :: B', by simp [e]⟩
    by_cases hpq : ∃ b', ∃ r ∈ arrows (left :: row b' ++ [right]), ({r.1, r.2} : Finset ℕ) = {p, q}
    · obtain ⟨b', r, hr, hr'⟩ := hpq
      refine ⟨S, _, .refl, h.erase hb e hc (hr' ▸ h.exists_region hr) fun hp => ?_, hrow⟩
      obtain ⟨c', hc'⟩ := h.label_ends p ((hR b' hr).2 hr')
      exact absurd hc' (hp c')
    · push Not at hpq
      have hn : [p, c, q].Nodup := (h.nodup_row b).sublist (by simp [e])
      have hf {u v : ℕ} (huv : [u, v] <:+: left :: row b ++ [right]) : {u, v} ∈ S.faces := by
        obtain ⟨r, hr⟩ := h.exists_region huv
        exact mem_faces.2 (by rw [hr]; rfl)
      obtain ⟨Q, hQ, h₁, h₂⟩ := exists_shortcut (p := p) (q := q)
        (R := {r | ∃ b, r ∈ arrows (left :: row b ++ [right])}) h.isDefectSphere hc
        (Finset.pair_comm p c ▸ hf hp) (hf ⟨A' ++ [p], B', by simp [e]⟩)
        ((List.Perm.swap c p [q]).nodup_iff.1 hn) (fun r ⟨b', hr⟩ => (hR b' hr).1)
        (fun r ⟨b', hr⟩ => hpq b' r hr)
      have h' := h.of_reflTransGen hQ
      refine ⟨Q, _, hQ.lift id fun _ _ h => h.mono (Set.empty_subset _), h'.erase hb e
        ((isFiner_of_reflTransGen hQ).label_eq c (h.mem_vertices (b := b) (by simp [hb])) ▸ hc) h₂
          fun hpc => ?_, hrow⟩
      exact (h'.isTangentOf_of_infix hp hpc).of_triangle h'.isDefectSphere hn
        (Finset.pair_comm q c ▸ h₁) (not_isWallEdge_of_region (h'.exists_region hp))
          (not_isWallEdge_of_region h₂)
  · push Not at hb
    exact ⟨S, row, .refl, h, fun b v => ⟨fun hv => ⟨hv, ne_of_mem_of_not_mem hv (hb b)⟩, And.left⟩⟩

/-- **The vertices in regions can be left out of two rows**, and the words of the walls remain. -/
theorem exists_marks {α : Type*} {f : ℕ → α} {N : Set (List ℕ)}
    (hN : HasWords S (rowMarks S row) f N) :
    ∃ (R : StratifiedComplex (HigherLabel P E) 1) (row' : Bool → List ℕ), Equivalent S R ∧
      IsRowed R left right row' X ∧ (∀ b, ∀ v ∈ row' b, ∀ c, R.label {v} ≠ some ⟨3, c⟩) ∧
        (∀ b v, v ∈ row' b ↔ v ∈ row b ∧ ∀ c, S.label {v} ≠ some ⟨3, c⟩) ∧
          HasWords R {v | ∃ b, v ∈ row' b} f N := by
  have key (D : List ℕ) (hD : ∀ v ∈ D, ∃ r, S.label {v} = some ⟨3, r⟩) :
      ∃ Q row', ReflTransGen (IsMove ∅) S Q ∧ IsRowed Q left right row' X ∧
        ∀ b v, v ∈ row' b ↔ v ∈ row b ∧ v ∉ D := by
    induction D with
    | nil => exact ⟨S, row, .refl, h, by simp⟩
    | cons c D ih =>
      obtain ⟨Q, row', h₁, h₂, h₃⟩ := ih fun v hv => hD v (List.mem_cons_of_mem c hv)
      have hc := hD c List.mem_cons_self
      have hcV : c ∈ S.vertices := by
        obtain ⟨r, hr⟩ := hc
        exact mem_faces.2 (by rw [hr]; rfl)
      obtain ⟨Q', row'', h₄, h₅, h₆⟩ := h₂.exists_removal
        ((isFiner_of_reflTransGen h₁).label_eq c hcV ▸ hc)
      exact ⟨Q', row'', h₁.trans h₄, h₅, fun b v => by
        rw [h₆, h₃, List.mem_cons, not_or, and_assoc, and_comm (a := v ∉ D)]⟩
  classical
  obtain ⟨Q, row', h₁, h₂, h₃⟩ := key
    ((row false ++ row true).filter fun v => ∃ r, S.label {v} = some ⟨3, r⟩)
    fun v hv => of_decide_eq_true (List.mem_filter.1 hv).2
  have h₃ (b v) : v ∈ row' b ↔ v ∈ row b ∧ ∀ c, S.label {v} ≠ some ⟨3, c⟩ := by
    rw [h₃]
    cases b <;> simp +contextual
  have hF := isFiner_of_reflTransGen h₁
  refine ⟨Q, row', equivalence_equivalent.symm hF.equivalent, h₂, fun b v hv => ?_, h₃, ?_⟩
  · rw [hF.label_eq v (h.mem_vertices (b := b) (by simp [((h₃ b v).1 hv).1]))]
    exact ((h₃ b v).1 hv).2
  · rw [show {v | ∃ b, v ∈ row' b} = rowMarks S row from Set.ext fun v => by
      simp only [rowMarks, Set.mem_ofPred_eq, h₃, exists_and_right]]
    refine hN.of_reflTransGen (fun v hv => ?_) h₁
    obtain ⟨⟨b, hv⟩, -⟩ := hv
    exact h.mem_vertices (b := b) (by simp [hv])

end IsRowed

end DefectTQFT.RTDefect

end
