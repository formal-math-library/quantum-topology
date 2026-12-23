/-
A BF-like theory without a quantum BFV operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseNormalisation
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# A theory without a quantum BFV operator

On the unit interval, with the right end in the `B`-representation, the polynomial
`A¹ A² B₃ + A¹ A² A³ B₁ B₂` satisfies the classical master equation: whenever `A^i` is taken out of
one monomial and `B_i` out of another, the remaining fields have an odd letter in common.  But the
boundary operator does not square to zero.  On the composite field of the letter `3` at the right
end it takes the value at the field of the word `1 2`, up to a constant, since `B₃` is joined to it
and `A¹ A²` lead out, and on that field the value at the field of the word `1 2 3`.

This file contains examples and lemmas only.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.AnomalousTheory

open _root_.BVBFV _root_.BVBFV.FeynmanGraph _root_.BVBFV.IntervalModel
open _root_.BVBFV.IntervalPropagator (leftEnd)

/-! ### The master equation -/

section MasterEquation

/-- Two factors of the same degree `d` exchange their places in the order at the cost of
`(-1) ^ (d * d)`. -/
theorem sortingSign_exchange {α : Type*} [LinearOrder α] (A B C : List (ℤ × α)) (d : ℤ) {x y : α}
    (hxy : x ≠ y) (hx : ∀ z ∈ A ++ B, z.2 ≠ x) (hy : ∀ z ∈ A ++ B, z.2 ≠ y) :
    sortingSign (A ++ (d, x) :: (B ++ (d, y) :: C)) =
      (d * d).negOnePow * sortingSign (A ++ (d, y) :: (B ++ (d, x) :: C)) := by
  have key : ∀ x y : α, x ≠ y → (∀ z ∈ A ++ B, z.2 ≠ x) → (∀ z ∈ A ++ B, z.2 ≠ y) →
      sortingSign (A ++ (d, x) :: (B ++ (d, y) :: C)) =
        (d * (degreeTotal A + (d + degreeTotal B))).negOnePow *
          ((d * (d + degreeTotal A)).negOnePow *
            sortingSign ((d, x) :: (d, y) :: (A ++ (B ++ C)))) := by
    intro x y hxy hx hy
    have h1 := sortingSign_move_front (A ++ (d, x) :: B) C (d, y) (by
      intro z hz
      rcases List.mem_append.1 hz with h | h
      · exact hy z (List.mem_append_left _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact hxy
        · exact hy z (List.mem_append_right _ h))
    have h2 := sortingSign_move_front ((d, y) :: A) (B ++ C) (d, x) (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | h
      · exact hxy.symm
      · exact hx z (List.mem_append_left _ h))
    rw [show degreeTotal (A ++ (d, x) :: B) = degreeTotal A + (d + degreeTotal B) by
      simp [degreeTotal]] at h1
    rw [show degreeTotal ((d, y) :: A) = d + degreeTotal A by simp [degreeTotal]] at h2
    simp only [List.append_assoc, List.cons_append] at h1 h2
    rw [h1, h2]
  have h3 := sortingSign_swap_adjacent [] (A ++ (B ++ C)) (x := (d, x)) (y := (d, y)) hxy
  simp only [List.nil_append] at h3
  rw [key x y hxy hx hy, key y x hxy.symm hy hx, h3]
  ac_rfl

/-- The fields of a monomial other than the one at the place `a`, each with its degree and a key. -/
def others {N : ℕ} {β : Type*} (a : Fin N) (deg : Fin N → ℤ) (key : {p // p ≠ a} → β) :
    List (ℤ × β) :=
  (List.finRange N).filterMap fun p => if h : p ≠ a then some (deg p, key ⟨p, h⟩) else none

/-- Every field occurs once in this list. -/
theorem exists_others_eq {N : ℕ} {a : Fin N} (p : {p // p ≠ a}) :
    ∃ A B : List {p // p ≠ a}, p ∉ A ∧ p ∉ B ∧ ∀ {β : Type} (deg : Fin N → ℤ) (key : _ → β),
      others a deg key = A.map (fun q => (deg q.1, key q)) ++ (deg p, key p) ::
        B.map fun q => (deg q.1, key q) := by
  set L : List {p // p ≠ a} :=
    (List.finRange N).filterMap fun p => if h : p ≠ a then some ⟨p, h⟩ else none with hL
  have hp : p ∈ L := List.mem_filterMap.2 ⟨p.1, List.mem_finRange _, dif_pos p.2⟩
  have hn : L.Nodup := (List.nodup_finRange N).filterMap fun q q' r hq hq' => by
    split_ifs at hq hq' with h h' <;> simp only [Option.mem_def, reduceCtorEq] at hq hq'
    exact congrArg Subtype.val ((Option.some.inj hq).trans (Option.some.inj hq').symm)
  obtain ⟨A, B, h⟩ := List.append_of_mem hp
  have h' := List.nodup_middle.1 (h ▸ hn)
  refine ⟨A, B, fun hA => (List.nodup_cons.1 h').1 (List.mem_append_left _ hA),
    fun hB => (List.nodup_cons.1 h').1 (List.mem_append_right _ hB), fun deg key => ?_⟩
  rw [← List.map_cons (f := fun q => (deg q.1, key q)), ← List.map_append, ← h, hL,
    List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun q => ?_)
  split_ifs <;> rfl

/-- If two fields of the same odd degree in the two monomials exchange their keys, the sign
changes. -/
theorem sortingSign_others {N M : ℕ} {β : Type} [LinearOrder β] {a : Fin N} {b : Fin M}
    {deg : Fin N → ℤ} {deg' : Fin M → ℤ} (d d' : ℤ × β) {σ : {p // p ≠ a} ⊕ {p // p ≠ b} → β}
    (hσ : Function.Injective σ) (hd : ∀ x, d.2 ≠ σ x) (hd' : ∀ x, d'.2 ≠ σ x) {p : {p // p ≠ a}}
    {p' : {p // p ≠ b}} (h : deg p = deg' p') (hodd : Odd (deg p)) :
    sortingSign (d :: others a deg (fun q => σ (Equiv.swap (Sum.inl p) (Sum.inr p') (Sum.inl q))) ++
      d' :: others b deg' fun q => σ (Equiv.swap (Sum.inl p) (Sum.inr p') (Sum.inr q))) =
    -sortingSign (d :: others a deg (fun q => σ (Sum.inl q)) ++
      d' :: others b deg' fun q => σ (Sum.inr q)) := by
  obtain ⟨A, B, hA, hB, e⟩ := exists_others_eq p
  obtain ⟨A', B', hA', hB', e'⟩ := exists_others_eq p'
  have hl : ∀ L : List {p // p ≠ a}, p ∉ L →
      L.map (fun q => (deg q.1, σ (Equiv.swap (Sum.inl p) (Sum.inr p') (Sum.inl q)))) =
        L.map fun q => (deg q.1, σ (Sum.inl q)) :=
    fun L hL => List.map_congr_left fun q hq => by
      rw [Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hq hL))
        Sum.inl_ne_inr]
  have hr : ∀ L : List {p // p ≠ b}, p' ∉ L →
      L.map (fun q => (deg' q.1, σ (Equiv.swap (Sum.inl p) (Sum.inr p') (Sum.inr q)))) =
        L.map fun q => (deg' q.1, σ (Sum.inr q)) :=
    fun L hL => List.map_congr_left fun q hq => by
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
        (Sum.inr_injective.ne (ne_of_mem_of_not_mem hq hL))]
  have key := sortingSign_exchange (d :: A.map fun q => (deg q.1, σ (Sum.inl q)))
    ((B.map fun q => (deg q.1, σ (Sum.inl q))) ++ d' :: A'.map fun q => (deg' q.1, σ (Sum.inr q)))
    (B'.map fun q => (deg' q.1, σ (Sum.inr q))) (deg p)
    (hσ.ne (Sum.inr_ne_inl : Sum.inr p' ≠ Sum.inl p)) ?_ ?_
  · rw [Int.negOnePow_odd _ (hodd.mul hodd), neg_one_mul] at key
    rw [e, e, e', e', hl A hA, hl B hB, hr A' hA', hr B' hB', Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← h]
    simpa only [List.append_assoc, List.cons_append] using key
  · simp only [List.mem_append, List.mem_cons, List.mem_map]
    rintro z ((rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩)
    exacts [hd _, hσ.ne Sum.inl_ne_inr, hσ.ne Sum.inl_ne_inr, hd' _,
      hσ.ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hq hA'))]
  · simp only [List.mem_append, List.mem_cons, List.mem_map]
    rintro z ((rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩)
    exacts [hd _, hσ.ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hq hA)),
      hσ.ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hq hB)), hd' _, hσ.ne Sum.inr_ne_inl]

open Classical in
/-- The terms of the master equation for the fields at `a` and `b` cancel if the others have a
letter of odd degree in common. -/
theorem sum_matching_eq_zero {ι : Type} {N M : ℕ} {f : Fin N → ι ⊕ ι} {g : Fin M → ι ⊕ ι}
    {a : Fin N} {b : Fin M} {deg : ι ⊕ ι → ℤ} {p : {p // p ≠ a}} {p' : {p // p ≠ b}}
    (hp : f p = g p') (hodd : Odd (deg (f p))) (C : Prop) (u : ℤˣ) (d d' : ℤ) (z : ℝ)
    (w : List (ι ⊕ ι)) :
    (∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
      if C ∧ Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = f p.1) ∧
          (∀ p, w.get (σ (Sum.inr p)) = g p.1) then
        ((u * sortingSign (α := WithBot (Fin w.length))
          ((d, ⊥) :: others a (fun q => deg (f q)) (fun q => WithBot.some (σ (Sum.inl q))) ++
            (d', ⊥) :: others b (fun q => deg (g q)) fun q => WithBot.some (σ (Sum.inr q))) :
              ℤˣ) : ℤ) * z
      else 0) = 0 := by
  set e : Equiv.Perm ({p // p ≠ a} ⊕ {p // p ≠ b}) := Equiv.swap (Sum.inl p) (Sum.inr p') with he
  have hee : ∀ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length, (σ ∘ e) ∘ e = σ := fun σ =>
    funext fun x => congrArg σ (Equiv.congr_fun (Equiv.swap_swap _ _) x)
  let F : {p // p ≠ a} ⊕ {p // p ≠ b} → ι ⊕ ι := Sum.elim (fun p => f p.1) fun p => g p.1
  have hF : ∀ x, F (e x) = F x := fun x => by
    rw [he, Equiv.swap_apply_def]
    split_ifs with h h' <;> simp [F, *]
  have hcond : ∀ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
      (C ∧ Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = f p.1) ∧
        (∀ p, w.get (σ (Sum.inr p)) = g p.1)) →
      (C ∧ Function.Bijective (σ ∘ e) ∧ (∀ p, w.get ((σ ∘ e) (Sum.inl p)) = f p.1) ∧
        (∀ p, w.get ((σ ∘ e) (Sum.inr p)) = g p.1)) := by
    rintro σ ⟨hC, hσ, h1, h2⟩
    have h : ∀ x, w.get (σ x) = F x := Sum.rec h1 h2
    exact ⟨hC, hσ.comp e.bijective, fun q => (h _).trans (hF (Sum.inl q)),
      fun q => (h _).trans (hF (Sum.inr q))⟩
  refine Finset.sum_involution (fun σ _ => σ ∘ e) (fun σ _ => ?_) (fun σ _ h h' => ?_)
    (fun _ _ => Finset.mem_univ _) fun σ _ => hee σ
  · by_cases h : C ∧ Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = f p.1) ∧
        (∀ p, w.get (σ (Sum.inr p)) = g p.1)
    · rw [if_pos h, if_pos (hcond σ h)]
      have key := sortingSign_others (d, (⊥ : WithBot (Fin w.length))) (d', ⊥)
        (σ := fun x => (σ x : WithBot (Fin w.length))) (WithBot.coe_injective.comp h.2.1.injective)
        (fun _ => WithBot.bot_ne_coe) (fun _ => WithBot.bot_ne_coe) (deg := fun q => deg (f q))
        (deg' := fun q => deg (g q)) (p := p) (p' := p') (congrArg deg hp) hodd
      dsimp only [Function.comp_apply]
      rw [key]
      push_cast
      ring
    · rw [if_neg h, if_neg fun h' => h (hee σ ▸ hcond _ h'), add_zero]
  · have h1 := (ite_ne_right_iff.1 h).1.2.1.injective
    exact Sum.inr_ne_inl ((Equiv.swap_apply_left _ _).symm.trans (h1 (congrFun h' (Sum.inl p))))

end MasterEquation

/-! ### The theory -/

/-- The letters of the two monomials `A¹ A² B₃` and `A¹ A² A³ B₁ B₂`. -/
def letters : Bool → List (Fin 3 ⊕ Fin 3)
  | false => [Sum.inl 0, Sum.inl 1, Sum.inr 2]
  | true => [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]

/-- Where `A^i` is taken out of one monomial and `B_i` out of another, an odd letter is left in
both. -/
theorem exists_common_letter : ∀ (s t : Bool) (a : Fin (letters s).length)
    (b : Fin (letters t).length),
    (∃ i, (letters s).get a = Sum.inl i ∧ (letters t).get b = Sum.inr i) →
      ∃ (p : {p // p ≠ a}) (p' : {p // p ≠ b}) (j : Fin 3),
        (letters s).get p = Sum.inl j ∧ (letters t).get p' = Sum.inl j := by
  decide

/-- The theory with `V = A¹ A² B₃ + A¹ A² A³ B₁ B₂` on the interval. -/
abbrev anomalous : BFLikeTheory 0 (interval leftEnd).M (1 : Fin 3 → ℤ) where
  Monomial := Bool
  arity t := (letters t).length
  field t := (letters t).get
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq := by decide
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _
  masterEquation w x q v := by
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    by_cases h : ∃ i, (letters s).get a = Sum.inl i ∧ (letters t).get b = Sum.inr i
    · obtain ⟨p, p', j, hp, hp'⟩ := exists_common_letter s t a b h
      exact sum_matching_eq_zero (f := (letters s).get) (g := (letters t).get)
        (deg := shiftedDegree 0 1) (hp.trans hp'.symm) (by rw [hp]; exact odd_one) _ _ _ _ _ w
    · exact Finset.sum_eq_zero fun σ _ => if_neg fun h' => h h'.1

/-! ### Collapsing subgraphs with one bulk vertex -/

/-- Without a composite field nothing collapses, since both monomials have fields of both kinds. -/
theorem isEmpty_collapsingGraph (inA : Bool) (I : Fin 0 → List (Fin 3)) :
    IsEmpty (CollapsingGraph anomalous inA 0 I) := by
  refine ⟨fun Γ => ?_⟩
  have hv : ∀ h : HalfEdge anomalous Γ.monomial fun b => (inA, I b), h.vertex = Sum.inl 0 := by
    rintro (⟨v, p⟩ | ⟨b, -⟩)
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)
    · exact b.elim0
  have key : ∀ p : Fin (letters (Γ.monomial 0)).length,
      ((letters (Γ.monomial 0)).get p).isRight = inA := fun p =>
    Γ.field_leaf (Sum.inl ⟨0, p⟩) (Option.eq_none_iff_forall_ne_some.2 fun h' e =>
      Γ.vertex_partner e ((hv _).trans (hv _).symm))
  exact (by decide : ∀ (t inA : Bool), ¬ ∀ p : Fin (letters t).length,
    ((letters t).get p).isRight = inA) _ _ key

/-- The join of the fields `B_i` of the monomial `t` to the letters of the word `J`. -/
def joined (t : Bool) (J : List (Fin 3)) :
    HalfEdge anomalous (fun _ : Fin (0 + 1) => t) (fun _ : Fin 1 => (false, J)) →
      Option (HalfEdge anomalous (fun _ : Fin (0 + 1) => t) fun _ : Fin 1 => (false, J))
  | Sum.inl h => ((List.finRange J.length).find? fun q =>
      (letters t).get h.2 = Sum.inr (J.get q)).map fun q => Sum.inr ⟨0, q⟩
  | Sum.inr h => ((List.finRange (letters t).length).find? fun p =>
      (letters t).get p = Sum.inr (J.get h.2)).map fun p => Sum.inl ⟨0, p⟩

/-- On the composite field of the letter `3` the field `B₃` is joined, and `A¹ A²` lead out. -/
def first : CollapsingGraph anomalous false 0 fun _ : Fin 1 => [2] where
  monomial _ := false
  word_ne_nil := by decide
  partner := joined false [2]
  partner_partner {h h'} := (by decide : ∀ h h', joined false [2] h = some h' →
    joined false [2] h' = some h) h h'
  field_partner {h h'} := (by decide : ∀ h h', joined false [2] h = some h' →
    h'.field = h.field.swap) h h'
  vertex_partner {h h'} := (by decide : ∀ h h', joined false [2] h = some h' →
    h'.vertex ≠ h.vertex) h h'
  field_leaf := by decide

/-- On the composite field of the word `1 2` the fields `B₁ B₂` are joined, and `A¹ A² A³` lead
out. -/
def second : CollapsingGraph anomalous false 0 fun _ : Fin 1 => [0, 1] where
  monomial _ := true
  word_ne_nil := by decide
  partner := joined true [0, 1]
  partner_partner {h h'} := (by decide : ∀ h h', joined true [0, 1] h = some h' →
    joined true [0, 1] h' = some h) h h'
  field_partner {h h'} := (by decide : ∀ h h', joined true [0, 1] h = some h' →
    h'.field = h.field.swap) h h'
  vertex_partner {h h'} := (by decide : ∀ h h', joined true [0, 1] h = some h' →
    h'.vertex ≠ h.vertex) h h'
  field_leaf := by decide

/-- The word of the fields that lead out of the first subgraph. -/
theorem word_first : first.word = [0, 1] := by decide

/-- The word of the fields that lead out of the second subgraph. -/
theorem word_second : second.word = [0, 1, 2] := by decide

/-- The joins are determined by the monomial, as no letter occurs twice. -/
theorem eq_of_monomial_eq {J : List (Fin 3)} (hJ : J.Nodup)
    (Γ Γ' : CollapsingGraph anomalous false 0 fun _ : Fin 1 => J) (h : Γ.monomial = Γ'.monomial) :
    Γ = Γ' := by
  obtain ⟨⟨⟨τ, _, P, h1, h2⟩, h3⟩, h4⟩ := Γ
  obtain ⟨⟨⟨τ', _, P', h1', h2'⟩, h3'⟩, h4'⟩ := Γ'
  obtain rfl : τ = τ' := h
  have key : ∀ Q : HalfEdge anomalous τ (fun _ : Fin 1 => (false, J)) →
      Option (HalfEdge anomalous τ fun _ : Fin 1 => (false, J)),
      (∀ {x y}, Q x = some y → Q y = some x) → (∀ {x y}, Q x = some y → y.field = x.field.swap) →
      (∀ {x y}, Q x = some y → y.vertex ≠ x.vertex) → (∀ x, Q x = none → x.field.isRight = false) →
      ∀ x y, Q x = some y ↔ y.field = x.field.swap ∧ y.vertex ≠ x.vertex := by
    intro Q q1 q2 q3 q4
    have hout : ∀ g b, HalfEdge.field (V := anomalous) (τ := τ) (J := fun _ : Fin 1 => (false, J))
        (Sum.inr b) = (HalfEdge.field (V := anomalous) (τ := τ) (J := fun _ : Fin 1 => (false, J))
          (Sum.inl g)).swap → Q (Sum.inl g) = some (Sum.inr b) := by
      rintro g ⟨b, q⟩ h
      rcases e : Q (Sum.inl g) with _ | (g' | ⟨b', q'⟩)
      · have h' := q4 _ e
        rw [← Sum.swap_swap (FeynmanGraph.HalfEdge.field _), ← h] at h'
        exact absurd h' Bool.noConfusion
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)) (q3 e)
      · obtain rfl : b = b' := Subsingleton.elim (α := Fin 1) _ _
        have h' : J.get q' = J.get q := Sum.inl_injective ((q2 e).trans h.symm)
        rw [hJ.injective_get h']
    intro x y
    refine ⟨fun e => ⟨q2 e, q3 e⟩, fun ⟨hf, hv⟩ => ?_⟩
    rcases x with g | b <;> rcases y with g' | b'
    · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)) hv
    · exact hout g b' hf
    · exact q1 (hout g' b (by rw [hf, Sum.swap_swap]))
    · exact absurd (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) _ _)) hv
  have e : P = P' := funext fun x => Option.ext fun y =>
    (key P h1 h2 h3 h4 x y).trans (key P' h1' h2' h3' h4' x y).symm
  subst e
  rfl

/-- The fields `B_i` of the monomial are joined to letters of the word. -/
theorem mem_word {J : List (Fin 3)} (Γ : CollapsingGraph anomalous false 0 fun _ : Fin 1 => J)
    (p : Fin (letters (Γ.monomial 0)).length) (i : Fin 3)
    (hp : (letters (Γ.monomial 0)).get p = Sum.inr i) : i ∈ J := by
  have hf : HalfEdge.field (V := anomalous) (τ := Γ.monomial)
      (J := fun _ : Fin 1 => (false, J)) (Sum.inl ⟨0, p⟩) = Sum.inr i := hp
  rcases e : Γ.partner (Sum.inl ⟨0, p⟩) with _ | (g | ⟨b, q⟩)
  · have h := Γ.field_leaf _ e
    rw [hf] at h
    exact absurd h Bool.noConfusion
  · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)) (Γ.vertex_partner e)
  · have h := Γ.field_partner e
    rw [hf] at h
    exact (Sum.inl_injective h : J.get q = i) ▸ List.get_mem J q

/-- No other subgraph can be joined to the letter `3`. -/
theorem eq_first (Γ : CollapsingGraph anomalous false 0 fun _ : Fin 1 => [2]) : Γ = first :=
  eq_of_monomial_eq (by decide) Γ first <| funext fun v => by
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (by decide : ∀ t, (∀ (p : Fin (letters t).length) (i : Fin 3),
      (letters t).get p = Sum.inr i → i ∈ [2]) → t = false) _ (mem_word Γ)

/-- No other subgraph can be joined to the word `1 2`. -/
theorem eq_second (Γ : CollapsingGraph anomalous false 0 fun _ : Fin 1 => [0, 1]) : Γ = second :=
  eq_of_monomial_eq (by decide) Γ second <| funext fun v => by
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (by decide : ∀ t, (∀ (p : Fin (letters t).length) (i : Fin 3),
      (letters t).get p = Sum.inr i → i ∈ [0, 1]) → t = true) _ (mem_word Γ)

/-! ### The form of a collapse at the right end -/

/-- The right end, in the `B`-representation. -/
abbrev rightPoint : (interval leftEnd).N :=
  (Sum.inr 0 : Ends)

/-- A product of functions without zeros, as forms of degree zero, has none. -/
theorem wedgeValue_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (HomForm V)) (hl : ∀ a ∈ l, a.1 = 0 ∧ ∀ w, a.2 w ≠ 0) {q : ℕ} (hq : q = 0)
    (w : Fin q → V) : wedgeValue l w ≠ 0 := by
  subst hq
  induction l with
  | nil => rw [wedgeValue_nil, if_pos rfl]; exact one_ne_zero
  | cons a l ih =>
    obtain ⟨⟨h0, h1⟩, h2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨p, a⟩ := a
    obtain rfl : p = 0 := h0
    rw [wedgeValue_cons_scalar]
    exact mul_ne_zero (h1 _) (ih h2)

variable (W : ResidualSpace (interval leftEnd))

/-- With one bulk and one boundary point there is one relative position. -/
theorem integral_relativeDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ConfigurationVector 0 0 1 → E) :
    ∫ u in relativeDomain 1, F u = volume.real (relativeDomain (n := 0) (k' := 0) 1) • F 0 := by
  rw [show F = fun _ => F 0 from funext fun u => congrArg F (Subsingleton.elim u 0),
    setIntegral_const]

/-- The propagator from the right end to a bulk point that collapses there does not vanish. -/
theorem limitingPropagator_rightPoint :
    volume.real (relativeDomain (n := 0) (k' := 0) 1) ≠ 0 ∧
      ∀ w, W.limitingPropagator (k := 0) (m := 1) rightPoint (Sum.inr 0) (Sum.inl 0) 0 w ≠ 0 := by
  have h := W.integral_limitingPropagator_of_mem_bPart (y := rightPoint)
    (fun ⟨_, h⟩ => Sum.inl_ne_inr h) rfl
  rw [integral_relativeDomain, smul_eq_mul] at h
  have h := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  exact ⟨left_ne_zero_of_mul h, fun w => ne_of_eq_of_ne (congrArg _ (Subsingleton.elim _ _))
    (right_ne_zero_of_mul h)⟩

/-- The form of a collapsing subgraph with edges from the boundary to the bulk is not zero at the
right end. -/
theorem collapseForm_rightPoint {I : Fin 1 → List (Fin 3)} (Γ : CollapsingGraph anomalous false 0 I)
    (h : ∀ e ∈ Γ.edges, e.1.vertex = Sum.inr 0 ∧ e.2.vertex = Sum.inl 0) (w) :
    W.collapseForm Γ rightPoint w ≠ 0 := by
  have hd : Γ.formDegree = 0 := by simp [CollapsingGraph.formDegree]
  have e : (W.collapseForm Γ rightPoint : EuclideanSpace ℝ (Fin 0) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ) =
      ((Γ.sign : ℤ) * relativeSign (interval leftEnd).boundaryOrientation rightPoint (0 + 1) : ℝ) •
        volume.real (relativeDomain (n := 0) (k' := 0) 1) •
          fibreContraction Γ.formDegree relativeFrame (W.collapseFactors Γ rightPoint 0) :=
    (if_pos fun ⟨_, h⟩ => Sum.inl_ne_inr h).trans (congrArg _ (integral_relativeDomain _))
  refine ne_of_eq_of_ne
    (congrArg (fun f : EuclideanSpace ℝ (Fin 0) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ => f w) e) ?_
  refine mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (pow_ne_zero _ ?_))
    (mul_ne_zero (limitingPropagator_rightPoint W).1 (ne_of_eq_of_ne (fibreContraction_apply _ _ _)
      (wedgeValue_ne_zero _ (fun a ha => ?_) (by simpa using hd) _)))
  · unfold Manifold.frameSign
    split_ifs <;> norm_num
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      exact ⟨rfl, fun _ => one_ne_zero⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      refine ⟨rfl, fun w => ?_⟩
      dsimp only
      rw [(h e he).1, (h e he).2]
      exact (limitingPropagator_rightPoint W).2 w

/-! ### The boundary operator on one composite field -/

/-- The composite boundary fields of the interval. -/
abbrev fields : GradedSpace :=
  compositeSpace 0 (interval leftEnd).N (Fin 3) Empty (interval leftEnd).aPart Empty.elim

/-- The composite field of the word `J` at the right end with the form `α`. -/
abbrev field (J : List (Fin 3)) (hJ : J ≠ []) (q : ℕ)
    (α : sideForms 0 (interval leftEnd).N leftEndᶜ q) : fields.Point :=
  ⟨Sum.inr (false, ⟨J, hJ⟩, q), α⟩

/-- A sum of four terms with only the third one present. -/
theorem ite_add_ite {S : Type*} [Semiring S] {A B C D : Prop} {_ : Decidable A} {_ : Decidable B}
    {_ : Decidable C} {_ : Decidable D} (a b c d : S) (hA : ¬ A) (hb : b = 0) (hC : C)
    (hd : d = 0) :
    ((if A then a else 0) + if B then b else 0) + ((if C then c else 0) + if D then d else 0) =
      c := by
  simp [hA, hb, hC, hd]

/-- The sum over the subgraphs that are joined to the composite field `x`. -/
def joinedSum (G : List fields.Point → StateRing) (x : fields.Point) {m : ℕ}
    (I : Fin m → List (Fin 3)) : StateRing :=
  ∑ Γ : CollapsingGraph anomalous false 0 I,
    Γ.weight * (1 * valueAtField (interval leftEnd).boundaryOrientation false Γ.word
      ([x].foldl timesField (1, W.sideForm Γ)) G [])

/-- On one composite field only subgraphs that are joined to it collapse. -/
theorem collapseTerm_field (G : List fields.Point → StateRing) (J : List (Fin 3)) (hJ : J ≠ [])
    (q : ℕ) (α : sideForms 0 (interval leftEnd).N leftEndᶜ q) :
    W.collapseTerm anomalous 0 G [field J hJ q α] =
      joinedSum W G (field J hJ q α) fun _ : Fin 1 => J := by
  rw [ResidualSpace.collapseTerm, Fintype.sum_bool]
  have hs : splits StateRing [field J hJ q α] = [([field J hJ q α], [], 1), ([], [field J hJ q α],
      koszulSign StateRing (fields.degree (field J hJ q α).1) (fields.listDegree []) * 1)] := rfl
  simp only [hs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : ¬ ∀ x ∈ [field J hJ q α], ∃ c, x.1 = Sum.inr c ∧ c.1 = true := fun h => by
    obtain ⟨c, hc, h'⟩ := h _ (List.mem_singleton_self _)
    cases hc
    exact Bool.noConfusion h'
  have h2 : ∀ x ∈ [field J hJ q α], ∃ c, x.1 = Sum.inr c ∧ c.1 = false := fun x hx => by
    rw [List.mem_singleton.1 hx]
    exact ⟨_, rfl, rfl⟩
  have hE : ∀ inA, IsEmpty (CollapsingGraph anomalous inA 0 fun b : Fin ([] : List
      fields.Point).length => fieldWord (([] : List fields.Point).get b)) := fun inA =>
    isEmpty_collapsingGraph inA _
  have := hE true
  have := hE false
  refine (ite_add_ite _ _ _ _ h1 (Fintype.sum_empty _) h2 (Fintype.sum_empty _)).trans ?_
  have hI : (fun b : Fin [field J hJ q α].length => fieldWord ([field J hJ q α].get b)) =
      fun _ : Fin 1 => J := funext fun b => by
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  exact congrArg (joinedSum W G (field J hJ q α)) hI

/-- The factor of a subgraph is a constant other than zero. -/
theorem exists_weight_eq {inA : Bool} {k m : ℕ} {I : Fin m → List (Fin 3)}
    (Γ : CollapsingGraph anomalous inA k I) :
    ∃ c : LaurentPolynomial ℂ, c ≠ 0 ∧ Γ.weight = PowerSeries.C c := by
  refine ⟨hbarMonomial _ _, (IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.2 ?_))
    (LaurentPolynomial.isUnit_T _)).ne_zero, rfl⟩
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
    (zpow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero))) (pow_ne_zero _
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) Complex.I_ne_zero))

/-- The product of a function and a form does not vanish where both do not. -/
theorem wedgeAt_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ} (hp : p = 0)
    (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    Manifold.wedgeAt a b 0 ≠ 0 := by
  subst hp
  rw [Manifold.LocalCohomology.wedgeAt_degree_zero]
  exact mul_ne_zero (by rwa [Subsingleton.elim ![] 0]) hb

/-- If `Γ` is the only subgraph that can be joined to the word `J`, then the part of the boundary
operator with one vertex takes, on the field of `J`, the value at the field of the word of `Γ`, up
to a constant. -/
theorem exists_collapseTerm {J J' : List (Fin 3)} (hJ : J ≠ []) (hJ' : J' ≠ [])
    (Γ : CollapsingGraph anomalous false 0 fun _ : Fin 1 => J) (hΓ : ∀ Γ', Γ' = Γ)
    (hw : Γ.word = J') (he : ∀ e ∈ Γ.edges, e.1.vertex = Sum.inr 0 ∧ e.2.vertex = Sum.inl 0)
    {q : ℕ} (α : sideForms 0 (interval leftEnd).N leftEndᶜ q) (hα : α.1 rightPoint 0 ≠ 0) :
    ∃ (c : LaurentPolynomial ℂ) (q' : ℕ) (α' : sideForms 0 (interval leftEnd).N leftEndᶜ q'),
      c ≠ 0 ∧ α'.1 rightPoint 0 ≠ 0 ∧ ∀ G : List fields.Point → StateRing,
        W.collapseTerm anomalous 0 G [field J hJ q α] =
          PowerSeries.C c * G [field J' hJ' q' α'] := by
  subst hw
  obtain ⟨c, hc, hΓc⟩ := exists_weight_eq Γ
  set L := timesField ((1 : StateRing), W.sideForm Γ) (field J hJ q α) with hL
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, L.1 = ((ε : ℤ) : StateRing) := ⟨_, one_mul _⟩
  refine ⟨c * (ε : ℤ), L.2.1, L.2.2, mul_ne_zero hc ?_,
    wedgeAt_ne_zero (show Γ.formDegree = 0 by simp [CollapsingGraph.formDegree]) _ _
      (collapseForm_rightPoint W Γ he 0) hα, fun G => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rw [collapseTerm_field, joinedSum]
    refine (Fintype.sum_eq_single Γ fun Γ' h => absurd (hΓ Γ') h).trans ?_
    rw [one_mul, valueAtField, dif_neg hJ', map_mul, map_intCast, ← hε, ← hΓc]
    exact (mul_assoc _ _ _).symm

/-! ### A functional on which the operator does not square to zero -/

/-- An antisymmetric function of words, zero except on words of three letters. -/
def wordValue : List (Fin 3) → ℤ
  | [i, j, k] => ((j : ℤ) - i) * (k - i) * (k - j)
  | _ => 0

/-- It is zero on words of other lengths. -/
theorem wordValue_of_length {w : List (Fin 3)} (h : w.length ≠ 3) : wordValue w = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, w⟩⟩⟩⟩
  exacts [rfl, rfl, rfl, absurd rfl h, rfl]

/-- It changes the sign if two neighbouring letters are exchanged. -/
theorem wordValue_swap (u v : List (Fin 3)) (a b : Fin 3) :
    wordValue (u ++ a :: b :: v) = -wordValue (u ++ b :: a :: v) := by
  by_cases h : u.length + v.length = 1
  · obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ := Nat.add_eq_one_iff.1 h
    · obtain rfl := List.length_eq_zero_iff.1 hu
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hv
      simp only [List.nil_append, wordValue]
      ring
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain rfl := List.length_eq_zero_iff.1 hv
      simp only [List.cons_append, List.nil_append, wordValue]
      ring
  · rw [wordValue_of_length (by simp; omega), wordValue_of_length (by simp; omega), neg_zero]

/-- The value at the right end of composite fields of three letters, antisymmetric in these. -/
def tripleValue : List fields.Point → StateRing
  | [⟨Sum.inr (false, w, _), α⟩] => wordValue w.1 * algebraMap ℝ StateRing (α.1 rightPoint 0)
  | _ => 0

/-- It is a functional on which boundary operators act. -/
theorem tripleValue_mem : tripleValue ∈ boundaryFunctionals 0 (interval leftEnd).N (Fin 3) Empty
    (interval leftEnd).aPart Empty.elim StateRing := by
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v i j q α => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, q⟩) := i <;> simp [tripleValue]
      rw [← mul_add]
      exact congrArg _ (map_add (algebraMap ℝ StateRing) _ _)
    all_goals simp [tripleValue]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), w, q⟩) := i <;> simp [tripleValue, Algebra.smul_def]
      rw [mul_left_comm (algebraMap ℝ StateRing c)]
      exact congrArg _ (map_mul (algebraMap ℝ StateRing) _ _)
    all_goals simp [tripleValue]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [tripleValue]
  · rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩
    · cases inA <;> simp [tripleValue, koszulSign]
      rw [wordValue_swap]
      simp
    all_goals simp [tripleValue]

/-! ### The square of the boundary operator -/

/-- A boundary of dimension zero carries no forms of positive degree. -/
theorem subsingleton_sideForms {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] (s : Set N) (q : ℕ) :
    Subsingleton (sideForms 0 N s (q + 1)) := by
  have h : ∀ y (α : TangentSpace (𝓡 0) y [⋀^Fin (q + 1)]→L[ℝ] ℝ), α = 0 := fun (y : N) α =>
    ContinuousAlternatingMap.ext fun v => α.map_coord_zero 0
      (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) (v 0) 0)
  exact ⟨fun α β => Subtype.ext <| funext fun y => (h y _).trans (h y _).symm⟩

/-- A linear map to a homogeneous part, seen as one to all vectors of its degree, has the same
zeros. -/
theorem toDegreePart_eq_zero {G : GradedSpace} {m : ℤ} {X : Type} [AddCommGroup X] [Module ℝ X]
    {i : G.Index} (h : G.degree i = m) {φ : X →ₗ[ℝ] G.space i} {x : X} (hx : φ x = 0) :
    toDegreePart i h φ x = 0 := by
  rw [toDegreePart, LinearMap.comp_apply, hx, map_zero]

/-- In dimension zero the boundary fields have no de Rham differential. -/
theorem derivation_deRhamField (F : List fields.Point → StateRing) (l : List fields.Point) :
    (deRhamField (interval leftEnd) (Fin 3) Empty Empty.elim).derivation F l = 0 := by
  classical
  have h0 : ∀ x : fields.Point,
      (deRhamField (interval leftEnd) (Fin 3) Empty Empty.elim).toFun x.1 x.2 = 0 := by
    rintro ⟨r | ⟨inA, I, q⟩, α⟩
    · rfl
    · exact toDegreePart_eq_zero _ ((subsingleton_sideForms _ q).elim _ _)
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [GradedLinearMap.derivation, GradedLinearMap.sumImage, h0, DFinsupp.sum_zero_index, ih,
      mul_zero, add_zero]

/-- The coefficients of the boundary operator in the vertex variable. -/
theorem coeff_boundaryOperator (F : List fields.Point → StateRing) (l : List fields.Point) (K : ℕ) :
    PowerSeries.coeff K (W.boundaryOperator anomalous F l) = ∑ k ∈ Finset.range K,
      PowerSeries.coeff (K - (k + 1)) (W.collapseTerm anomalous k F l) := by
  rw [ResidualSpace.boundaryOperator, Pi.add_apply, derivation_deRhamField, mul_zero, zero_add,
    ResidualSpace.perturbationOperator, PowerSeries.coeff_mk]

/-- A collapse takes functionals without constant term to such functionals. -/
theorem constantCoeff_collapseTerm (k : ℕ) (F : List fields.Point → StateRing)
    (hF : ∀ l, PowerSeries.constantCoeff (F l) = 0) (l : List fields.Point) :
    PowerSeries.constantCoeff (W.collapseTerm anomalous k F l) = 0 := by
  have hc : ∀ (c : ℂ) l, PowerSeries.constantCoeff (c • F l) = 0 := fun c l => by
    rw [Algebra.smul_def, map_mul, hF, mul_zero]
  rw [ResidualSpace.collapseTerm, map_sum]
  refine Finset.sum_eq_zero fun inA _ => ?_
  rw [map_list_sum, List.map_map]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hz
  dsimp only [Function.comp_apply]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_eq_zero fun Γ _ => ?_
    rw [map_mul, map_mul, valueAtField, map_mul]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_))
    by_cases hJ : Γ.word = []
    · rw [dif_pos hJ, dif_pos rfl]
      exact finsum_induction (fun z => PowerSeries.constantCoeff z = 0) (map_zero _)
        (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) fun y => hc _ _
    · rw [dif_neg hJ]
      exact hF _
  · exact map_zero _

/-- The value one at the right end, as a field there. -/
def rightUnit : sideForms 0 (interval leftEnd).N leftEndᶜ 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (y : Ends)),
    isSmoothForm_of_dimension_zero rfl _, fun y hy => ContinuousAlternatingMap.ext fun v => by
      rcases y with y | y
      · rfl
      · exact absurd (Classical.not_not.1 hy) fun ⟨_, h⟩ => Sum.inl_ne_inr h⟩

/-- The theory has no quantum BFV operator, whatever the gauge fixing: the square of the boundary
operator is not zero at the composite field of the letter `3`. -/
theorem not_isBFVOperator (Ω) : ¬ W.IsBFVOperator anomalous Ω := fun h => by
  have h1 := h.1 _ tripleValue_mem
  have h2 := h.2.2.1 _ tripleValue_mem
  have h3 : W.boundaryOperator anomalous (W.boundaryOperator anomalous tripleValue) = 0 := by
    rw [← h1, ← h.1 _ h2.1, h2.2]
  obtain ⟨c, q, α, hc, hα, hG⟩ := exists_collapseTerm W (J := [2]) (J' := [0, 1]) (by decide)
    (by decide) first eq_first word_first (by decide) rightUnit one_ne_zero
  obtain ⟨c', q', α', hc', hα', hG'⟩ := exists_collapseTerm W (J := [0, 1]) (J' := [0, 1, 2])
    (by decide) (by decide) second eq_second word_second (by decide) α hα
  have h4 := congrArg (PowerSeries.coeff 2) (congrFun h3 [field [2] (by decide) 0 rightUnit])
  rw [coeff_boundaryOperator, Finset.sum_range_succ, Finset.sum_range_one, hG,
    PowerSeries.coeff_C_mul, coeff_boundaryOperator, Finset.sum_range_one, hG',
    PowerSeries.coeff_C_mul,
    show PowerSeries.coeff (2 - (1 + 1)) (W.collapseTerm anomalous 1 _ _) = 0 from
      (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_collapseTerm W 1 _
        (fun l => (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans
          (coeff_boundaryOperator W _ _ 0)) _), add_zero] at h4
  refine mul_ne_zero hc (mul_ne_zero hc' ?_) h4
  rw [show tripleValue [field [0, 1, 2] _ q' α'] = wordValue [0, 1, 2] *
      algebraMap ℝ StateRing (α'.1 rightPoint 0) from rfl,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_intCast,
    PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C,
    ← map_intCast (algebraMap ℝ (LaurentPolynomial ℂ)), ← map_mul]
  exact (map_ne_zero _).2 (mul_ne_zero (Int.cast_ne_zero.2 (by decide)) hα')

/-- **There are BF-like theories without a quantum BFV operator.** -/
theorem exists_not_isBFVOperator : ∃ (P : PolarisedManifold 0)
    (V : BFLikeTheory 0 P.M (1 : Fin 3 → ℤ)) (W : ResidualSpace P), ∀ Ω, ¬ W.IsBFVOperator V Ω :=
  ⟨_, anomalous, IntervalWitness.residual, not_isBFVOperator _⟩

end FieldTheoryResults.BVBFV.AnomalousTheory
