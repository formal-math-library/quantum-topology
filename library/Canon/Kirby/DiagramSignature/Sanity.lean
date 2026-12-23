/-
Tests for the signature of Kirby diagrams.
-/
import Canon.Kirby.DiagramSignature
import Canon.Lemmas.Kirby.SignatureTensor

/-!
# Tests for the signature of Kirby diagrams

An unknot with one crossing has signature `±1`; through a dotted unknot it has none, unless it
passes there in both directions; open arcs do not count; separate unknots add up and linked ones
see their linking.  The signature is the same after 2-deformations and trades, changes by `±1` when
an unknot of framing `±1` is blown up, and is additive for diagrams side by side.
-/

noncomputable section

namespace Kirby.DiagramSignatureTests

open KirbyDiagram

/-- The positive index of a multiple of the square on the line. -/
theorem posIndex_square (t : ℝ) :
    posIndex (t • LinearMap.mul ℝ ℝ) ⊤ = if 0 < t then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm ((sigPos_le_finrank _).trans_eq (by simp)) ?_
    have := le_posIndex (B := t • LinearMap.mul ℝ ℝ) (W := ⊤) LinearMap.id (fun _ => trivial)
      fun u hu => by simpa using mul_pos h (mul_self_pos.2 hu)
    simpa using this
  · obtain ⟨U, hU, hp⟩ := exists_posIndex (t • LinearMap.mul ℝ ℝ) (⊤ : Submodule ℝ ℝ)
    rw [← hU]
    have : U = ⊥ := (Submodule.eq_bot_iff U).2 fun u hu => by
      by_contra hne
      have := hp ⟨u, hu⟩ fun e => hne (congrArg Subtype.val e)
      simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul] at this
      nlinarith [mul_self_nonneg (u : ℝ)]
    rw [this, finrank_bot]

/-- A diagram whose closed charges are the multiples of one square has the sign of that
multiple. -/
theorem signature_of_square {a b : ℕ} (D : KirbyDiagram a b) (t : ℝ)
    (h : ∀ N G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G ↔ ∃ c, G = t • outerProduct N c c) :
    D.signature = (if 0 < t then 1 else 0) - if t < 0 then 1 else 0 := by
  rw [signature_eq_of_exists_iff D (t • LinearMap.mul ℝ ℝ) ⊤ fun N P => ?_]
  · rw [show -(t • LinearMap.mul ℝ ℝ) = (-t) • LinearMap.mul ℝ ℝ by module, posIndex_square,
      posIndex_square]
    split_ifs <;> simp_all
  constructor
  · rintro ⟨G, hG, hP⟩
    obtain ⟨c, rfl⟩ := (h N G).1 hG
    exact ⟨c, fun _ => trivial, by
      convert hP using 1
      ext i j
      simp [outerProduct_apply]⟩
  · rintro ⟨c, -, hP⟩
    exact ⟨_, (h N _).2 ⟨c, rfl⟩, by
      convert hP using 1
      ext i j
      simp [outerProduct_apply]⟩

/-- A closed diagram without crossings, or with all values zero, has signature zero. -/
theorem signature_of_zero {a b : ℕ} (D : KirbyDiagram a b)
    (h : ∀ N G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G → G = 0)
    (h₀ : ∀ N, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) 0) : D.signature = 0 := by
  rw [signature_of_square D 0 fun N G => ⟨fun hG => ⟨0, by simp [h N G hG]⟩,
    fun ⟨c, hc⟩ => by rw [hc, zero_smul]; exact h₀ N⟩]
  simp

/-- Empty columns. -/
theorem columns_nil (N : ℕ) : (columns (a := 0) fun (_ : Fin N) (_ : Fin 0) => (0 : ℝ)) = [] := by
  simp [columns]

/-- Parallel strands have signature zero. -/
theorem signature_id (n : ℕ) : (KirbyDiagram.id n).signature = 0 :=
  signature_of_zero _ (fun _ _ h => h.2.2) fun _ => ⟨rfl, List.length_ofFn .., rfl⟩

/-- An unknot with one positive crossing has signature one. -/
theorem signature_curl_pos :
    (((cup.tensor cup).comp (((KirbyDiagram.id 1).tensor (crossing 1 1)).tensor
      (KirbyDiagram.id 1))).comp (cap.tensor cap)).signature = 1 := by
  rw [signature_of_square _ 1 fun N G => ?_]
  · simp
  rw [columns_nil]
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨_, _, _, _, _, _, -, rfl, rfl, ⟨-, ⟨a, rfl⟩, rfl⟩,
      -, ⟨b, rfl⟩, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, ⟨P, Q, P', Q', _, _, rfl, rfl, rfl,
      ⟨rfl, hP, rfl⟩, u, v, hu, hv, rfl, rfl, rfl⟩, rfl, hB, rfl⟩,
      R, S, _, _, _, _, e', -, rfl, ⟨-, ⟨c, rfl⟩, rfl⟩, -, ⟨d, rfl⟩, rfl⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, -⟩ := e'
    exact ⟨a, by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨[c, -c, -c, c], outerProduct N (-c) (-c), 0, by simp,
      ⟨[c, -c, -c, c], 0, _, (zero_add _).symm,
        ⟨[], [], [c, -c], [-c, c], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
          rfl, ⟨-c, by simp⟩, rfl⟩,
        [c, -c, -c], [c], [c, -c, -c], [c], _, 0, rfl, rfl, (add_zero _).symm,
        ⟨[c], [-c, -c], [c], [-c, -c], 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, rfl, rfl⟩,
          [-c], [-c], rfl, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      [c, -c], [-c, c], [], [], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
        rfl, ⟨-c, by simp⟩, rfl⟩

/-- An unknot with one negative crossing has signature minus one. -/
theorem signature_curl_neg :
    (((cup.tensor cup).comp (((KirbyDiagram.id 1).tensor (crossingInv 1 1)).tensor
      (KirbyDiagram.id 1))).comp (cap.tensor cap)).signature = -1 := by
  rw [signature_of_square _ (-1) fun N G => ?_]
  · norm_num
  rw [columns_nil]
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨_, _, _, _, _, _, -, rfl, rfl, ⟨-, ⟨a, rfl⟩, rfl⟩,
      -, ⟨b, rfl⟩, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, ⟨P, Q, P', Q', _, _, rfl, rfl, rfl,
      ⟨rfl, hP, rfl⟩, u, v, hu, hv, rfl, rfl, rfl⟩, rfl, hB, rfl⟩,
      R, S, _, _, _, _, e', -, rfl, ⟨-, ⟨c, rfl⟩, rfl⟩, -, ⟨d, rfl⟩, rfl⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, -⟩ := e'
    exact ⟨a, by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨[c, -c, -c, c], -outerProduct N (-c) (-c), 0, by simp,
      ⟨[c, -c, -c, c], 0, _, (zero_add _).symm,
        ⟨[], [], [c, -c], [-c, c], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
          rfl, ⟨-c, by simp⟩, rfl⟩,
        [c, -c, -c], [c], [c, -c, -c], [c], _, 0, rfl, rfl, (add_zero _).symm,
        ⟨[c], [-c, -c], [c], [-c, -c], 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, rfl, rfl⟩,
          [-c], [-c], rfl, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      [c, -c], [-c, c], [], [], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
        rfl, ⟨-c, by simp⟩, rfl⟩

/-- Through a dotted unknot once, the curled unknot no longer counts. -/
theorem signature_curl_pierced :
    (((cup.tensor cup).comp (((ring 1).tensor (crossing 1 1)).tensor
      (KirbyDiagram.id 1))).comp (cap.tensor cap)).signature = 0 := by
  refine signature_of_zero _ (fun N G => ?_) fun N => ?_
  · rw [columns_nil]
    rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨_, _, _, _, _, _, -, rfl, rfl, ⟨-, ⟨a, rfl⟩, rfl⟩,
      -, ⟨b, rfl⟩, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, ⟨P, Q, P', Q', _, _, rfl, rfl, rfl,
      ⟨hP, hs, rfl, rfl⟩, u, v, hu, hv, rfl, rfl, rfl⟩, rfl, hB, rfl⟩,
      R, S, _, _, _, _, e', -, rfl, ⟨-, ⟨c, rfl⟩, rfl⟩, -, ⟨d, rfl⟩, rfl⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    subst hs
    simp
  · rw [columns_nil]
    exact ⟨[0, 0, 0, 0], 0, 0, by simp,
      ⟨[0, 0, 0, 0], 0, 0, by simp,
        ⟨[], [], [0, 0], [0, 0], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨0, by simp⟩, rfl⟩,
          rfl, ⟨0, by simp⟩, rfl⟩,
        [0, 0, 0], [0], [0, 0, 0], [0], 0, 0, rfl, rfl, by simp,
        ⟨[0], [0, 0], [0], [0, 0], 0, 0, rfl, rfl, by simp, ⟨rfl, by simp, rfl, rfl⟩,
          [0], [0], rfl, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      [0, 0], [0, 0], [], [], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨0, by simp⟩, rfl⟩,
        rfl, ⟨0, by simp⟩, rfl⟩

/-- Through a dotted unknot in both directions, it still counts. -/
theorem signature_curl_both_ways :
    ((((cup.tensor cup).comp ((ring 2).tensor (KirbyDiagram.id 2))).comp
      (((KirbyDiagram.id 1).tensor (crossing 1 1)).tensor
        (KirbyDiagram.id 1))).comp (cap.tensor cap)).signature = 1 := by
  rw [signature_of_square _ 1 fun N G => ?_]
  · simp
  rw [columns_nil]
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨W', _, _, rfl, ⟨_, _, _, _, _, _, -, rfl, rfl,
      ⟨-, ⟨a, rfl⟩, rfl⟩, -, ⟨b, rfl⟩, rfl⟩, J, K, J', K', _, _, e₀, rfl, rfl,
      ⟨hJ, -, rfl, rfl⟩, rfl, hK, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, ⟨P, Q, P', Q', _, _,
      rfl, rfl, rfl, ⟨rfl, hP, rfl⟩, u, v, hu, hv, rfl, rfl, rfl⟩, rfl, hB, rfl⟩,
      R, S, _, _, _, _, e', -, rfl, ⟨-, ⟨c, rfl⟩, rfl⟩, -, ⟨d, rfl⟩, rfl⟩
    rw [← e₀] at e
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, -⟩ := e'
    exact ⟨a, by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨[c, -c, -c, c], outerProduct N (-c) (-c), 0, by simp,
      ⟨[c, -c, -c, c], 0, _, (zero_add _).symm,
        ⟨[c, -c, -c, c], 0, 0, by simp,
          ⟨[], [], [c, -c], [-c, c], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
            rfl, ⟨-c, by simp⟩, rfl⟩,
          [c, -c], [-c, c], [c, -c], [-c, c], 0, 0, rfl, rfl, by simp,
          ⟨rfl, by simp, rfl, rfl⟩, rfl, rfl, rfl⟩,
        [c, -c, -c], [c], [c, -c, -c], [c], _, 0, rfl, rfl, (add_zero _).symm,
        ⟨[c], [-c, -c], [c], [-c, -c], 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, rfl, rfl⟩,
          [-c], [-c], rfl, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      [c, -c], [-c, c], [], [], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
        rfl, ⟨-c, by simp⟩, rfl⟩

/-- A curl of an open arc does not count. -/
theorem signature_curl_open :
    ((((KirbyDiagram.id 1).tensor cup).comp ((crossing 1 1).tensor (KirbyDiagram.id 1))).comp
      ((KirbyDiagram.id 1).tensor cap)).signature = 0 := by
  have hc : ∀ N : ℕ, (columns (a := 1) fun (_ : Fin N) (_ : Fin 1) => (0 : ℝ)) = [0] := fun N => by
    simp [columns]; rfl
  refine signature_of_zero _ (fun N G => ?_) fun N => ?_
  · rw [hc N]
    rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨A, _, A', _, _, _, eX, rfl, rfl, ⟨rfl, hA, rfl⟩,
      rfl, ⟨a, rfl⟩, rfl⟩, B, C, B', C', _, _, e, rfl, rfl, ⟨u, v, hu, hv, rfl, rfl, rfl⟩,
      rfl, hC, rfl⟩, D, E', D', _, _, _, e', eY, rfl, ⟨rfl, hD, rfl⟩, rfl, ⟨d, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hA
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    simp only [List.append_nil, List.cons.injEq, and_true] at eX
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hC
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    obtain ⟨rfl, -⟩ := e
    subst eX
    simp
  · rw [hc N]
    exact ⟨[0, 0, 0], 0, 0, by simp,
      ⟨[0, 0, 0], 0, 0, by simp,
        ⟨[0], [], [0], [0, 0], 0, 0, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩, rfl, ⟨0, by simp⟩, rfl⟩,
        [0, 0], [0], [0, 0], [0], 0, 0, rfl, rfl, by simp,
        ⟨[0], [0], rfl, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      [0], [0, 0], [0], [], 0, 0, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩, rfl, ⟨0, by simp⟩, rfl⟩

/-- The zero form has signature zero. -/
theorem sigPos_zero_sub {M : Type*} [AddCommGroup M] [Module ℝ M] :
    (sigPos (0 : QuadraticForm ℝ M) : ℤ) - sigNeg (0 : QuadraticForm ℝ M) = 0 := by
  rw [← sigPos_neg, neg_zero, sub_self]

/-- Where closed charges have no self-linking, the signature is zero. -/
theorem signature_of_linkingForm {a b : ℕ} (D : KirbyDiagram a b)
    (h : ∀ x ∈ cycleSpace D, linkingForm D x = 0) : D.signature = 0 := by
  have e : (linkingForm D).restrict (cycleSpace D) = 0 := QuadraticMap.ext fun x => h x x.2
  rw [signature, e, sigPos_zero_sub]

/-- The self-linking of charges on two strands that cross. -/
theorem linkingBilin_crossing (x : Piece (crossing 1 1) → ℝ) :
    linkingBilin (crossing 1 1) x x = x (0 : Fin 2) * x (1 : Fin 2) := by
  change ((∑ i : Fin 1, LinearMap.proj (Fin.castAdd 1 i) : (Fin (1 + 1) → ℝ) →ₗ[ℝ] ℝ) x) *
    ((∑ j : Fin 1, LinearMap.proj (Fin.natAdd 1 j) : (Fin (1 + 1) → ℝ) →ₗ[ℝ] ℝ) x) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

/-- A curl of an arc from the top to the top does not count. -/
theorem signature_curl_top :
    (((cup.tensor cup).comp (((KirbyDiagram.id 1).tensor (crossing 1 1)).tensor
      (KirbyDiagram.id 1))).comp (cap.tensor (KirbyDiagram.id 2))).signature = 0 := by
  refine signature_of_linkingForm _ fun x ⟨⟨⟨_, h⟩, _⟩, h'⟩ => ?_
  have e : x (.inl (.inr (.inl (.inr (0 : Fin 2))))) = 0 :=
    (congrFun h (2 : Fin 4)).trans (congrFun h' (0 : Fin 2))
  change ((0 + 0) + (0 + linkingBilin (crossing 1 1) (fun i => x (.inl (.inr (.inl (.inr i)))))
    (fun i => x (.inl (.inr (.inl (.inr i))))) + 0)) + (0 + 0) = (0 : ℝ)
  rw [linkingBilin_crossing, e]
  ring

/-- A curl of an arc from the bottom to the bottom does not count. -/
theorem signature_curl_bottom :
    ((((KirbyDiagram.id 2).tensor cup).comp (((KirbyDiagram.id 1).tensor (crossing 1 1)).tensor
      (KirbyDiagram.id 1))).comp (cap.tensor cap)).signature = 0 := by
  refine signature_of_linkingForm _ fun x ⟨⟨⟨⟨⟨_, h⟩, _⟩, _⟩, h'⟩, _⟩ => ?_
  have e : x (.inl (.inr (.inl (.inr (0 : Fin 2))))) = 0 :=
    (congrFun h (1 : Fin 4)).symm.trans (congrFun h' (1 : Fin 2))
  change ((0 + 0) + (0 + linkingBilin (crossing 1 1) (fun i => x (.inl (.inr (.inl (.inr i)))))
    (fun i => x (.inl (.inr (.inl (.inr i))))) + 0)) + (0 + 0) = (0 : ℝ)
  rw [linkingBilin_crossing, e]
  ring

/-- The framed unknots of the blow-up moves have signature one and minus one. -/
theorem signature_framedUnknot (p : Bool) :
    (framedUnknot p).signature = if p then 1 else -1 := by
  have h := signature_fill_framedUnknot Context.hole p
  simp only [Context.fill, signature_id, zero_add] at h
  exact h

/-- Separate unknots add up. -/
theorem signature_two_unknots :
    ((framedUnknot true).tensor (framedUnknot true)).signature = 2 := by
  have h₁ := signature_fill_framedUnknot (.tensorLeft (framedUnknot true) Context.hole) true
  have h₂ := signature_fill_framedUnknot (.tensorRight Context.hole (KirbyDiagram.id 0)) true
  have h₃ := (TwoDeformation.tensor_id 0 0).signature_eq
  simp only [Context.fill, if_true] at h₁ h₂
  rw [h₁, h₂, h₃, signature_id]
  norm_num

/-- Two positive unknots linked once have signature one, not two. -/
theorem signature_linked :
    (((nestedCup 2).comp ((bundleKink true 2).tensor (KirbyDiagram.id 2))).comp
      (nestedCap 2)).signature = 1 := by
  rw [signature_of_square _ 1 fun N G => ?_]
  · simp
  rw [columns_nil]
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, h, A, B, A', B', _, _, rfl, rfl, rfl, hk, rfl, hB, rfl⟩,
      h'⟩
    obtain ⟨-, rfl, -⟩ := (charges_nestedCup _ 2 _ _ _).1 h
    obtain ⟨-, rfl, -⟩ := (charges_nestedCap _ 2 _ _ _).1 h'
    obtain ⟨-, -, rfl⟩ := (charges_bundleKink _ true 2 _ _ _).1 hk
    exact ⟨A.sum, by simp⟩
  · rintro ⟨c, rfl⟩
    refine ⟨[c, 0] ++ [c, 0].reverse.map Neg.neg, _, 0, (add_zero _).symm,
      ⟨[c, 0] ++ [c, 0].reverse.map Neg.neg, 0, _, (zero_add _).symm,
        (charges_nestedCup _ 2 _ _ _).2 ⟨rfl, rfl, [c, 0], rfl, rfl⟩,
        [c, 0], _, [c, 0], _, _, 0, rfl, rfl, (add_zero _).symm,
        (charges_bundleKink _ true 2 _ _ _).2 ⟨rfl, rfl, by simp⟩, rfl, by simp, rfl⟩,
      (charges_nestedCap _ 2 _ _ _).2 ⟨rfl, rfl, [c, 0], rfl, rfl⟩⟩

/-- Diagrams related by 2-deformations have the same signature. -/
theorem signature_eq_of_twoDeformation {a b : ℕ} {D D' : KirbyDiagram a b}
    (h : TwoDeformation D D') : D.signature = D'.signature :=
  h.signature_eq

/-- Anywhere in a diagram, a dotted unknot may be traded for an undotted circle around the same
strands. -/
theorem signature_trade {n a b : ℕ} (T : Context n n a b) :
    (T.fill (meridianCircle n)).signature = (T.fill (ring n)).signature :=
  signature_fill_trade T

/-- Anywhere in a diagram, a separate unknot of framing `±1` adds `±1`. -/
theorem signature_blowUp {a b : ℕ} (T : Context 0 0 a b) (p : Bool) :
    (T.fill (framedUnknot p)).signature =
      (T.fill (KirbyDiagram.id 0)).signature + if p then 1 else -1 :=
  signature_fill_framedUnknot T p

/-- The signatures of diagrams side by side add up. -/
theorem signature_beside {a b c d : ℕ} (D : KirbyDiagram a b) (D' : KirbyDiagram c d) :
    (D.tensor D').signature = D.signature + D'.signature :=
  signature_tensor D D'

end Kirby.DiagramSignatureTests

end
