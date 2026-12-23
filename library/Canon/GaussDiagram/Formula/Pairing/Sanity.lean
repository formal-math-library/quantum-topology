import Canon.GaussDiagram.Formula.Pairing
import Canon.GaussDiagram.SubdiagramMap.Sanity
import Canon.WKnot.ArrowDiagram.Sanity
import Canon.Lemmas.GaussDiagram.Formula.ArrowDiagram
import Canon.Lemmas.GaussDiagram.Formula.Inversion
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the pairings with Gauss diagrams and with arrow diagrams

The pairing as a count of subdiagrams, its values on small diagrams, the arrow diagram of a based
Gauss diagram, and the weighting of the arrow pairing by the signs.
-/

namespace BasedGaussDiagram

open Tests WKnot.ArrowDiagram.Sanity

/-! ### The pairing of Gauss diagrams -/

open Classical in
/-- The pairing with one diagram `A` counts the sets of arrows whose subdiagram is `A`. -/
theorem pairing_single (A G : BasedGaussDiagram) :
    pairing (Finsupp.single A 1) G =
      ((G.heads.powerset.filter fun S => G.restrict S = A).card : ℤ) := by
  rw [pairing, Finsupp.sum_single_index (by simp), one_mul, subdiagramMap_single,
    Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun S _ => by by_cases h : G.restrict S = A <;> simp [h]

/-- The pairing is additive in the formula. -/
theorem pairing_add (A B : ZGD) (G : BasedGaussDiagram) :
    pairing (A + B) G = pairing A G + pairing B G :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring

/-- The pairing with a multiple of a diagram is that multiple. -/
theorem pairing_single_smul (A G : BasedGaussDiagram) (c : ℤ) :
    pairing (Finsupp.single A c) G = c * pairing (Finsupp.single A 1) G := by
  simp [pairing, Finsupp.sum_single_index]

/-- A diagram pairs with itself to `1`. -/
theorem pairing_self (D : BasedGaussDiagram) : pairing (Finsupp.single D 1) D = 1 := by
  simp [pairing, Finsupp.sum_single_index, subdiagramMap_single_apply_self]

/-- The diagram without arrows pairs with every diagram to `1`, the constant invariant. -/
theorem pairing_empty (D : BasedGaussDiagram) : pairing (Finsupp.single Tests.empty 1) D = 1 := by
  simp [pairing, Finsupp.sum_single_index, subdiagramMap_single_apply_empty]

/-- A diagram with more arrows than `D` pairs with `D` to `0`: the pairing is not symmetric. -/
theorem pairing_of_lt (A D : BasedGaussDiagram) (h : D.arrows < A.arrows) :
    pairing (Finsupp.single A 1) D = 0 := by
  simp [pairing, Finsupp.sum_single_index, subdiagramMap_single_apply_of_lt D A h]

/-- One arrow is a subdiagram of two arrows side by side in two ways. -/
theorem pairing_twoArrows : pairing (Finsupp.single (oneArrow false 1) 1) twoArrows = 2 := by
  simp [pairing, Finsupp.sum_single_index, subdiagramMap_single_twoArrows_apply]

/-- The sign matters: an arrow of sign `-1` is no subdiagram of two positive arrows. -/
theorem pairing_twoArrows_neg :
    pairing (Finsupp.single (oneArrow false (-1)) 1) twoArrows = 0 := by
  have hs : oneArrow false 1 ≠ oneArrow false (-1) :=
    fun h => absurd (congrArg Prod.snd (oneArrow_injective (a₁ := (false, 1)) (a₂ := (false, -1)) h))
      (by decide)
  have h1 : twoArrows ≠ oneArrow false (-1) := fun h => absurd (congrArg arrows h) (by decide)
  have h2 : Tests.empty ≠ oneArrow false (-1) := fun h => absurd (congrArg arrows h) (by decide)
  simp [pairing, subdiagramMap_single_twoArrows, Finsupp.single_eq_of_ne' hs,
    Finsupp.single_eq_of_ne' h1, Finsupp.single_eq_of_ne' h2]

/-- `I(D)` is the sum of the diagrams `A` weighted by the pairings `⟨A, D⟩`. -/
theorem subdiagramMap_eq_sum_pairing (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) = ∑ A ∈ (subdiagramMap (Finsupp.single D 1)).support,
      Finsupp.single A (pairing (Finsupp.single A 1) D) :=
  subdiagramMap_single_eq_sum_pairing D

/-- The sum of the subdiagrams with the sign `(-1)` to the number of removed arrows inverts `I`. -/
theorem subdiagramMap_inverse (D : BasedGaussDiagram) :
    subdiagramMap (∑ S ∈ D.heads.powerset,
      (-1 : ℤ) ^ (D.heads \ S).card • Finsupp.single (D.restrict S) 1) = Finsupp.single D 1 := by
  rw [← signedSum_single, subdiagramMap_signedSum_single]

/-! ### The arrow diagram -/

/-- The arrow diagrams of the diagrams with one arrow: the direction is kept, the sign is not. -/
theorem toArrowDiagram_oneArrow (s : ℤˣ) :
    (oneArrow false s).toArrowDiagram = arrowRight ∧
      (oneArrow true s).toArrowDiagram = arrowLeft := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> constructor <;> decide

/-- The diagram without arrows has the arrow diagram without arrows. -/
theorem toArrowDiagram_empty :
    Tests.empty.toArrowDiagram = WKnot.ArrowDiagram.Sanity.empty := by
  decide

/-- The arrow diagram of the trefoil: three arrows, each crossing the other two. -/
theorem toArrowDiagram_trefoil :
    trefoil.toArrowDiagram.word = [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2,
      Sum.inr 1] := by
  decide

/-- Two arrows side by side, not nested and not crossed. -/
theorem toArrowDiagram_twoArrows :
    twoArrows.toArrowDiagram.word = [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] := by
  decide

/-- The word of the arrow diagram has the tail of every arrow once and the head of every arrow
once, so the arrow diagram has as many arrows as the diagram. -/
theorem degree_toArrowDiagram (D : BasedGaussDiagram) :
    D.toArrowDiagram.degree = D.arrows := by
  set f : Fin (2 * D.arrows) → Fin (2 * D.arrows) ⊕ Fin (2 * D.arrows) := fun i =>
    if D.isHead i then Sum.inr (D.headOf i) else Sum.inl (D.headOf i) with hf
  have hl : ∀ i, (f i).getLeft? =
      if D.isHead i = false then some (D.headOf i) else none := fun i => by
    cases h : D.isHead i <;> simp [hf, h]
  have hr : ∀ i, (f i).getRight? =
      if D.isHead i = true then some (D.headOf i) else none := fun i => by
    cases h : D.isHead i <;> simp [hf, h]
  have hinj : ∀ b i j, D.isHead i = b → D.isHead j = b → D.headOf i = D.headOf j → i = j := by
    intro b i j hi hj h
    cases b <;> simp [headOf, hi, hj] at h
    · rw [← D.partner_partner i, h, D.partner_partner]
    · exact h
  have hnodup : (WKnot.tails (List.ofFn f)).Nodup ∧ (WKnot.heads (List.ofFn f)).Nodup := by
    constructor <;>
    · refine List.Nodup.filterMap ?_ (List.nodup_ofFn.2 fun i j h => ?_)
      · intro x y z hx hy
        cases x <;> cases y <;> simp_all
      · cases hi : D.isHead i <;> cases hj : D.isHead j <;> simp [hf, hi, hj] at h
        · exact hinj false i j hi hj h
        · exact hinj true i j hi hj h
  have hmem : ∀ a, a ∈ WKnot.tails (List.ofFn f) ↔ D.isHead a = true := fun a => by
    simp only [WKnot.tails, List.mem_filterMap, List.mem_ofFn', Set.mem_range,
      exists_exists_eq_and, hl]
    constructor
    · rintro ⟨i, hi⟩
      cases h : D.isHead i <;> simp [h, headOf] at hi
      rw [← hi, D.isHead_partner, h]
      rfl
    · exact fun ha => ⟨D.partner a, by simp [D.isHead_partner, ha, headOf, D.partner_partner]⟩
  have hmem' : ∀ a, a ∈ WKnot.heads (List.ofFn f) ↔ D.isHead a = true := fun a => by
    simp only [WKnot.heads, List.mem_filterMap, List.mem_ofFn', Set.mem_range,
      exists_exists_eq_and, hr]
    constructor
    · rintro ⟨i, hi⟩
      cases h : D.isHead i <;> simp [h, headOf] at hi
      rw [← hi, h]
    · exact fun ha => ⟨a, by simp [ha, headOf]⟩
  have hperm : (WKnot.heads (List.ofFn f)).Perm (WKnot.tails (List.ofFn f)) :=
    (List.perm_ext_iff_of_nodup hnodup.2 hnodup.1).2 fun a => by rw [hmem, hmem']
  rw [toArrowDiagram, WKnot.ArrowDiagram.Sanity.degree_ofWord ⟨hnodup.1, hperm⟩,
    ← List.toFinset_card_of_nodup hnodup.1]
  refine Eq.trans (congrArg Finset.card ?_) (card_isHead D)
  ext a
  simp [hmem]

/-! ### The pairing with arrow diagrams -/

/-- The pairing with a single arrow diagram, as a sum over sets of arrows. -/
theorem arrowPairing_single (A : WKnot.ArrowDiagram) (G : BasedGaussDiagram) :
    arrowPairing (Finsupp.single A 1) G =
      ∑ S ∈ G.heads.powerset,
        if (G.restrict S).toArrowDiagram = A then ∏ x ∈ S, (G.sign x : ℤ) else 0 := by
  rw [arrowPairing, Finsupp.sum_single_index (by simp), one_mul, Finset.sum_filter]

/-- The arrow pairing is additive in the formula. -/
theorem arrowPairing_add (A B : WKnot.ArrowDiagram →₀ ℤ) (G : BasedGaussDiagram) :
    arrowPairing (A + B) G = arrowPairing A G + arrowPairing B G :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring

/-- With a single arrow pointing right, the signed sum of the subdiagrams of that shape. -/
theorem arrowPairing_oneArrow (s : ℤˣ) :
    arrowPairing (Finsupp.single arrowRight 1) (oneArrow false s) = (s : ℤ) ∧
      arrowPairing (Finsupp.single arrowLeft 1) (oneArrow false s) = 0 ∧
      arrowPairing (Finsupp.single WKnot.ArrowDiagram.Sanity.empty 1) (oneArrow false s) = 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (card_isHead (oneArrow false s))
  change (oneArrow false s).heads = {a} at ha
  have hp : (oneArrow false s).heads.powerset = {∅, {a}} := by
    ext T
    rw [Finset.mem_powerset, ha, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  have hne : (∅ : Finset (Fin (2 * (oneArrow false s).arrows))) ≠ {a} :=
    (Finset.singleton_ne_empty a).symm
  have hr : (oneArrow false s).restrict {a} = oneArrow false s :=
    restrict_eq_self _ ha.le
  have hd : WKnot.ArrowDiagram.Sanity.empty ≠ arrowRight ∧
      WKnot.ArrowDiagram.Sanity.empty ≠ arrowLeft ∧ arrowRight ≠ arrowLeft := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [arrowPairing_single, hp, Finset.sum_pair hne, hr, restrict_empty,
      (toArrowDiagram_oneArrow s).1, toArrowDiagram_empty, Finset.prod_singleton,
      Finset.prod_empty] <;>
    simp [hd.1, hd.2.1, hd.2.2, hd.1.symm] <;> rfl

/-- A negative arrow pairs with its own arrow diagram to `-1`. -/
theorem arrowPairing_self_neg :
    arrowPairing (Finsupp.single (oneArrow false (-1)).toArrowDiagram 1) (oneArrow false (-1)) =
      -1 := by
  rw [(toArrowDiagram_oneArrow (-1)).1]
  exact (arrowPairing_oneArrow (-1)).1

/-- The arrow pairing with any single arrow diagram is the sum over its signed versions among
the subdiagrams, each counted with the product of its signs. -/
theorem arrowPairing_eq_signed_sum (A : WKnot.ArrowDiagram) (G : BasedGaussDiagram) :
    arrowPairing (Finsupp.single A 1) G =
      (subdiagramMap (Finsupp.single G 1)).sum fun B c =>
        if B.toArrowDiagram = A then
          (∏ i ∈ Finset.univ.filter (fun i => B.isHead i = true), (B.sign i : ℤ)) * c
        else 0 :=
  arrowPairing_single_eq_sum A G

/-- The arrow pairing with one right arrow is the difference of the pairings with its two signed
versions. -/
theorem arrowPairing_arrowRight (G : BasedGaussDiagram) :
    arrowPairing (Finsupp.single arrowRight 1) G =
      pairing (Finsupp.single (oneArrow false 1) 1 - Finsupp.single (oneArrow false (-1)) 1) G := by
  have hsub : pairing (Finsupp.single (oneArrow false 1) 1 - Finsupp.single (oneArrow false (-1)) 1)
      G = pairing (Finsupp.single (oneArrow false 1) 1) G -
        pairing (Finsupp.single (oneArrow false (-1)) 1) G := by
    rw [eq_sub_iff_add_eq, ← pairing_add, sub_add_cancel]
  rw [hsub, pairing_single, pairing_single, arrowPairing_single, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  by_cases h : (G.restrict S).arrows = 1
  · obtain ⟨b, s, hbs⟩ := exists_eq_oneArrow _ h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 ((restrict_arrows G hS).symm.trans h)
    have ha : G.isHead a = true := (Finset.mem_filter.1 (hS (Finset.mem_singleton_self a))).2
    have hs : G.sign a = s := by
      obtain ⟨ι, -, hι, h'⟩ := exists_strictMono_restrict G {a}
      obtain ⟨j, hj⟩ := (hι a).1 (by simp [headOf, ha])
      rw [← hj, ← (h' j).2.2]
      have : ∀ (E : BasedGaussDiagram) (j : Fin (2 * E.arrows)), E = oneArrow b s →
          E.sign j = s := by rintro E j rfl; rfl
      exact this _ _ hbs
    have hinj : ∀ b' s', oneArrow b s = oneArrow b' s' → b = b' ∧ s = s' := fun b' s' h' =>
      Prod.ext_iff.1 (oneArrow_injective (a₁ := (b, s)) (a₂ := (b', s')) h')
    rw [hbs, Finset.prod_singleton, hs]
    cases b
    · rw [(toArrowDiagram_oneArrow s).1, if_pos rfl]
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [if_pos rfl, if_neg fun h' => absurd (hinj _ _ h').2 (by decide)]
        simp
      · rw [if_neg fun h' => absurd (hinj _ _ h').2 (by decide), if_pos rfl]
        simp
    · rw [(toArrowDiagram_oneArrow s).2, if_neg (by decide), if_neg fun h' =>
        absurd (hinj _ _ h').1 (by decide), if_neg fun h' => absurd (hinj _ _ h').1 (by decide)]
      simp
  · rw [if_neg fun h' => h ?_, if_neg fun h' => h (congrArg arrows h'),
      if_neg fun h' => h (congrArg arrows h')]
    · simp
    · rw [← degree_toArrowDiagram, h', degree_arrowRight]

/-- The diagram of the trefoil with the signs `a`, `b`, `c` on the arrows with the ends `0`,
`1`, `2`. -/
def signedTrefoil (a b c : ℤˣ) : BasedGaussDiagram where
  arrows := 3
  partner := fun i => i + 3
  isHead := fun i => decide (i.val % 2 = 1)
  sign := ![a, b, c, a, b, c]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner i := by fin_cases i <;> rfl

/-- With all signs positive it is the diagram of the trefoil. -/
theorem signedTrefoil_one : signedTrefoil 1 1 1 = trefoil := by
  refine BasedGaussDiagram.ext rfl (heq_of_eq rfl) (heq_of_eq rfl) (heq_of_eq ?_)
  funext i
  fin_cases i <;> rfl

/-- The crossed pair met as tail, head, head, tail is cut out of the trefoil's diagram by exactly
one pair of its interlaced arrows, with the product of their two signs. -/
theorem arrowPairing_wheel_signedTrefoil (a b c : ℤˣ) :
    arrowPairing (Finsupp.single wheel 1) (signedTrefoil a b c) = (a : ℤ) * b := by
  set G := signedTrefoil a b c
  have hh : G.heads = ({1, 3, 5} : Finset (Fin 6)) := by
    change (Finset.univ : Finset (Fin 6)).filter (fun i => decide (i.val % 2 = 1) = true) = _
    decide
  let first : BasedGaussDiagram := ⟨2, ![2, 3, 0, 1], ![false, true, true, false],
    ![a, b, a, b], by decide, by decide, fun i => by fin_cases i <;> rfl⟩
  have h13 : first = G.restrict ({1, 3} : Finset (Fin 6)) :=
    eq_restrict_of_strictMono G _ first (![0, 1, 3, 4] : Fin 4 → Fin 6)
      (show StrictMono (![0, 1, 3, 4] : Fin 4 → Fin 6) by decide)
      (show ∀ i : Fin 6, (if decide (i.val % 2 = 1) = true then i else i + 3) ∈
          ({1, 3} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![0, 1, 3, 4] : Fin 4 → Fin 6) j = i by decide)
      fun j => by fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | simp [G, first, signedTrefoil]
  have h15 : (⟨2, ![2, 3, 0, 1], ![true, false, false, true], ![b, c, b, c], by decide, by decide,
      fun i => by fin_cases i <;> rfl⟩ : BasedGaussDiagram) =
      G.restrict ({1, 5} : Finset (Fin 6)) :=
    eq_restrict_of_strictMono G _ _ (![1, 2, 4, 5] : Fin 4 → Fin 6)
      (show StrictMono (![1, 2, 4, 5] : Fin 4 → Fin 6) by decide)
      (show ∀ i : Fin 6, (if decide (i.val % 2 = 1) = true then i else i + 3) ∈
          ({1, 5} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![1, 2, 4, 5] : Fin 4 → Fin 6) j = i by decide)
      fun j => by fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | simp [G, signedTrefoil]
  have h35 : (⟨2, ![2, 3, 0, 1], ![false, false, true, true], ![a, c, a, c], by decide, by decide,
      fun i => by fin_cases i <;> rfl⟩ : BasedGaussDiagram) =
      G.restrict ({3, 5} : Finset (Fin 6)) :=
    eq_restrict_of_strictMono G _ _ (![0, 2, 3, 5] : Fin 4 → Fin 6)
      (show StrictMono (![0, 2, 3, 5] : Fin 4 → Fin 6) by decide)
      (show ∀ i : Fin 6, (if decide (i.val % 2 = 1) = true then i else i + 3) ∈
          ({3, 5} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![0, 2, 3, 5] : Fin 4 → Fin 6) j = i by decide)
      fun j => by fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | simp [G, signedTrefoil]
  have hout : ∀ T ∈ G.heads.powerset, T ≠ ({1, 3} : Finset (Fin 6)) →
      (G.restrict T).toArrowDiagram ≠ wheel := by
    intro T hT hne h
    have hTs : T ⊆ G.heads := Finset.mem_powerset.1 hT
    have hcard : T.card = 2 := by
      rw [← restrict_arrows G hTs, ← degree_toArrowDiagram, h]
      decide
    rw [hh] at hTs
    have hcases : ∀ U : Finset (Fin 6), U ⊆ {1, 3, 5} → U.card = 2 →
        U = {1, 3} ∨ U = {1, 5} ∨ U = {3, 5} := by decide
    rcases hcases T hTs hcard with rfl | rfl | rfl
    · exact hne rfl
    · rw [← h15] at h
      have h' : (⟨2, ![2, 3, 0, 1], ![true, false, false, true], fun _ => 1, by decide, by decide,
        fun _ => rfl⟩ : BasedGaussDiagram).toArrowDiagram = wheel := h
      revert h'
      decide
    · rw [← h35] at h
      have h' : (⟨2, ![2, 3, 0, 1], ![false, false, true, true], fun _ => 1, by decide, by decide,
        fun _ => rfl⟩ : BasedGaussDiagram).toArrowDiagram = wheel := h
      revert h'
      decide
  rw [arrowPairing_single]
  refine (Finset.sum_eq_single ({1, 3} : Finset (Fin 6))
    (fun T hT hne => if_neg (hout T hT hne))
    (fun h => absurd (Finset.mem_powerset.2 (by
      rw [hh]; exact (show ({1, 3} : Finset (Fin 6)) ⊆ {1, 3, 5} by decide))) h)).trans ?_
  have hfirst : (G.restrict ({1, 3} : Finset (Fin 6))).toArrowDiagram = wheel := h13 ▸
    (show (⟨2, ![2, 3, 0, 1], ![false, true, true, false], fun _ => 1, by decide,
      by decide, fun _ => rfl⟩ : BasedGaussDiagram).toArrowDiagram = wheel by decide)
  rw [if_pos hfirst]
  show ∏ x ∈ ({1, 3} : Finset (Fin 6)), ((![a, b, c, a, b, c] x : ℤˣ) : ℤ) = _
  rw [Finset.prod_pair (by decide)]
  exact mul_comm _ _

/-- The Casson invariant of the trefoil: its diagram pairs to `1` with the crossed pair. -/
theorem arrowPairing_wheel_trefoil : arrowPairing (Finsupp.single wheel 1) trefoil = 1 := by
  rw [← signedTrefoil_one, arrowPairing_wheel_signedTrefoil]
  rfl

/-- The pairing is linear in the formula. -/
theorem arrowPairing_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (A : ι → WKnot.ArrowDiagram)
    (G : BasedGaussDiagram) :
    arrowPairing (∑ i ∈ s, Finsupp.single (A i) (c i)) G =
      ∑ i ∈ s, c i * arrowPairing (Finsupp.single (A i) 1) G :=
  arrowPairing_sum_single s c A G

end BasedGaussDiagram
