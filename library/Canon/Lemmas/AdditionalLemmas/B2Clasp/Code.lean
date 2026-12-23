/-
Non-elliptic B2 webs without a cut path of low weight around a clasp, as weight paths.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Chain
import Canon.Lemmas.AdditionalLemmas.B2Clasp.TopPaths

/-!
# Paths of the webs with a non-convex clasp

A non-elliptic web has a normal form, and its matching, turned until the points of a clasp come
first, determines it.  If the web has no cut path of low weight around the clasp, the weight path of
the turned matching begins with the highest labels of the clasp.

* `AdditionalLemmas.B2Clasp.exists_normalForm`: the normal form of a web with a clasp.
* `AdditionalLemmas.B2Clasp.exists_highestCode`: the injection of these webs into paths.
-/

namespace AdditionalLemmas.B2Clasp

open FurtherNotions.B2Clasp Skein.B2 Skein.B2.Strand Skein.PlanarWebSignature

/-- A non-elliptic web is built from a matching whose merges show no elliptic picture. -/
theorem exists_normalForm {A s B : List Strand} {c : extendedSignature.WebClass [] (A ++ (s ++ B))}
    (hc : IsNonElliptic c) : ∃ la lm lb f l, colours la = A ∧ colours lm = s ∧ colours lb = B ∧
      Built (split (la ++ lm ++ lb)) f l ∧
      Clean (IsPair (la ++ lm ++ lb)) (split (la ++ lm ++ lb)) f ∧
      ∃ hr : run (S := extendedSignature) [] (l ++ mergeAll (la ++ lm ++ lb)) =
        some (A ++ (s ++ B)), Quot.mk _ (webOf _ hr) = c := by
  obtain ⟨d, rfl⟩ := Quot.exists_rep c
  have hd := runs_slicesOf (S := extendedSignature) d.2
  rcases normal_of_run hd with hR | ⟨ls, f, l, hx, hb, hiso⟩
  · exact absurd hc (IsRed.not_nonElliptic hR)
  obtain ⟨la, l', rfl, ha, hx⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨lm, lb, rfl, hm, hB⟩ := List.map_eq_append_iff.1 hx
  rw [← List.append_assoc la lm lb] at hb hiso
  have hr := hiso.runs_eq.symm.trans hd
  have e := hiso.class_eq hd hr
  rw [webOf_slicesOf (S := extendedSignature) d] at e
  exact ⟨la, lm, lb, f, l, ha, hm, hB, hb,
    hb.clean fun h => IsRed.not_nonElliptic (h.of_iso hiso) hc, hr, e.symm⟩

/-- Turning is injective. -/
theorem turn_injective {n a : ℕ} (h : a ≤ n) : Function.Injective (turn n a) := fun f g e => by
  funext z
  have := congrArg (turnPoint n a) (congrFun e (turnPoint n (n - a) z))
  simpa only [turn, (turnPoint_turnPoint h _).2] using this

/-- Turning keeps the crossings at the double letters of a word. -/
theorem pairsCross_turn {X A : List Strand} {f : ℕ → ℕ} (hf : IsMatching (points (A ++ X)) f)
    (h : PairsCross (A ++ X) f) :
    PairsCross (X ++ A) (turn (points (A ++ X)) (points A) f) := by
  intro k hk
  have hn := points_append A X
  have hn' := points_append X A
  have hlt := offset_add_lt hk (e := 1) (by decide)
  rw [crosses_turn hf (by omega) (by omega) (by omega)]
  rcases Nat.lt_or_ge k X.length with hkX | hkX
  · rw [List.getElem?_append_left hkX] at hk
    have hlt' := offset_add_lt hk (e := 1) (by decide)
    have e : offset (X ++ A) k = offset X k := by
      rw [offset, List.take_append_of_le_length hkX.le]
      rfl
    have e' : offset (A ++ X) (A.length + k) = offset X k + points A := by
      rw [offset, List.take_length_add_append, points_append, add_comm]
      rfl
    have ht : ∀ y < points X, turnPoint (points (A ++ X)) (points A) y = y + points A :=
      fun y hy => if_pos (by omega)
    rw [e, ht _ (by omega), ht _ hlt', add_right_comm, ← e']
    exact h _ (by rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
  · rw [List.getElem?_append_right hkX] at hk
    have hlt' := offset_add_lt hk (e := 1) (by decide)
    have e : offset (X ++ A) k = points X + offset A (k - X.length) := by
      rw [offset, show k = X.length + (k - X.length) by omega, List.take_length_add_append,
        points_append]
      simp [offset]
    have e' : offset (A ++ X) (k - X.length) = offset A (k - X.length) := by
      rw [offset, List.take_append_of_le_length (List.getElem?_eq_some_iff.1 hk).1.le]
      rfl
    have ht : ∀ y < points A, turnPoint (points (A ++ X)) (points A) (points X + y) = y :=
      fun y hy => by
        unfold turnPoint
        split_ifs <;> omega
    rw [e, add_assoc, ht _ (by omega), ht _ hlt', ← e']
    exact h _ (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1])

/-- The basis webs for which a clasp is not partly convex inject into the weight paths to zero that
begin with the highest labels of the clasp. -/
theorem exists_highestCode (A s B : List Strand) :
    ∃ code : {c : BasisWeb (A ++ (s ++ B)) // ¬ IsPartlyConvexAt A s B c.1} → List Label,
      Function.Injective code ∧
        ∀ c, Fits 0 (code c) 0 ∧ strands (code c) = s ++ B ++ A ∧ s.map highest <+: code c := by
  choose la lm lb F L hA hs hB hb hclean hr hclass using
    fun c : {c : BasisWeb (A ++ (s ++ B)) // ¬ IsPartlyConvexAt A s B c.1} =>
      exists_normalForm c.1.2
  let M c := turn (points (A ++ (s ++ B))) (points A)
    (pointMatching (la c ++ lm c ++ lb c) (F c))
  have hx c : colours (la c ++ lm c ++ lb c) = A ++ (s ++ B) := by
    simp only [colours, List.map_append, List.append_assoc] at hA hs hB ⊢
    rw [hA, hs, hB]
  have hM c := (hclean c).pointMatching_spec
  simp only [hx] at hM
  have ha : points A ≤ points (A ++ (s ++ B)) := by rw [points_append]; omega
  have hn : 0 + points (s ++ B ++ A) = points (A ++ (s ++ B)) := by
    rw [zero_add, points_append, points_append A, add_comm]
  have m₁ c : IsMatching _ (M c) := isMatching_turn (hM c).1 ha
  have m₂ c : ThreeFree _ (M c) := threeFree_turn (hM c).1 (hM c).2.1 ha
  have m₃ c : PairsCross (s ++ B ++ A) (M c) := pairsCross_turn (hM c).1 (hM c).2.2
  refine ⟨fun c => pathLabels (M c) (s ++ B ++ A) 0, fun c c' e =>
    Subtype.ext (Subtype.ext ?_), fun c => ?_⟩
  · have e' : M c = M c' := eq_of_stepLabel_eq (m₁ c) (m₂ c) (m₁ c') (m₂ c') fun i hi =>
      stepLabel_eq_of_pathLabels_eq (m₁ c) (m₂ c) (m₁ c') (m₂ c') _ 0 hn
        (by simpa [PairsCross] using m₃ c) (by simpa [PairsCross] using m₃ c') e i i.zero_le hi
    obtain ⟨els, ef⟩ := eq_of_pointMatching_eq (hclean c) (hclean c') ((hx c).trans (hx c').symm)
      (turn_injective ha e')
    have hb' := hb c'
    rw [← els, ← ef] at hb'
    have hiso : SliceIso (S := extendedSignature) [] (L c ++ mergeAll (la c ++ lm c ++ lb c))
        (L c' ++ mergeAll (la c' ++ lm c' ++ lb c')) := els ▸ ((hb c).iso hb').append_right _
    rw [← hclass c, ← hclass c']
    exact hiso.class_eq (hr c) (hr c')
  · obtain ⟨h, h'⟩ := fits_pathLabels (m₁ c) (m₂ c) _ 0 hn (by simpa [PairsCross] using m₃ c)
    rw [rows_last (m₁ c) (m₂ c)] at h
    refine ⟨by simpa [rowsWeight, rows, ← Prod.zero_eq_mk] using h, h', ?_⟩
    beta_reduce
    rw [List.append_assoc, pathLabels_append]
    refine ⟨_, congrArg (· ++ _) (Eq.symm ?_)⟩
    have hno : ∀ i, (split (la c)).length ≤ i → i < (split (la c ++ lm c)).length →
        F c i < (split (la c)).length ∨ (split (la c ++ lm c)).length ≤ F c i := by
      intro i h₁ h₂
      by_contra hn
      rw [not_or, not_lt, not_le] at hn
      have hm := (hclean c).good.matching
      obtain ⟨i, h₁, h₂, h₃⟩ : ∃ i, (split (la c)).length ≤ i ∧ i < F c i ∧
          F c i < (split (la c ++ lm c)).length := by
        rcases lt_trichotomy i (F c i) with hi | hi | hi
        · exact ⟨i, h₁, hi, hn.2⟩
        · refine absurd hi.symm (hm.ne i ?_)
          simp only [split_append, List.length_append] at h₂ ⊢
          omega
        · exact ⟨F c i, hn.1, by rwa [hm.invol], by rwa [hm.invol]⟩
      obtain ⟨p, hp, hcut⟩ := exists_cutPath_of_chord (hb c) (hclean c) h₁ h₂ h₃ (hr c)
      rw [hclass, hA, hs, hB] at hcut
      rw [hs] at hp
      exact c.2 ⟨p, hcut, hp⟩
    have h := top_or_chain rfl (hclean c) hno
    rw [hx, hA, hs] at h
    refine h.resolve_right ?_
    rintro ⟨u, r, v, hlm, hl⟩
    obtain ⟨p, hp, hcut⟩ := exists_cutPath_of_chain (hb c) (hclean c) hno hlm hl (hr c)
    rw [hclass, hA, hs, hB] at hcut
    rw [hs] at hp
    exact c.2 ⟨p, hcut, hp⟩

end AdditionalLemmas.B2Clasp
