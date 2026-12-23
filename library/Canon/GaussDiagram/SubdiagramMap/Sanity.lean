import Canon.GaussDiagram.SubdiagramMap
import Canon.GaussDiagram.Based.Sanity
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Tests for the subdiagram map

The subdiagram of a set of arrows is the only based Gauss diagram whose points are the ends of
these arrows in their order, with the pairs, heads and signs of the diagram. The subdiagram map
is computed on the diagrams with at most one arrow, on two arrows side by side and on the based
diagram of the trefoil, three positive arrows whose image, like the sum printed in the source, has
seven different diagrams, one of them with coefficient `2`. The image of a diagram has `2 ^ n`
terms for `n` arrows, among them the diagram itself and the diagram without arrows, once each.
-/

namespace BasedGaussDiagram

open Tests

/-- Two based Gauss diagrams with the same number of arrows that have the same partners, heads
and signs at the points with the same number are equal. -/
theorem ext_of_val {D D' : BasedGaussDiagram} (h : D.arrows = D'.arrows)
    (hp : ∀ i, (D.partner i : ℕ) = D'.partner (Fin.cast (congrArg (2 * ·) h) i))
    (hb : ∀ i, D.isHead i = D'.isHead (Fin.cast (congrArg (2 * ·) h) i))
    (hs : ∀ i, D.sign i = D'.sign (Fin.cast (congrArg (2 * ·) h) i)) : D = D' := by
  obtain ⟨n, p, b, s, _, _, _⟩ := D
  obtain ⟨n', p', b', s', _, _, _⟩ := D'
  dsimp only at h
  subst h
  simp only [mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun i => Fin.ext (hp i), funext hb, funext hs⟩

/-- The increasing numbering of a finite set does not depend on how its size is written. -/
theorem orderEmbOfFin_cast {α : Type*} [LinearOrder α] (s : Finset α) {k k' : ℕ}
    (h : s.card = k) (h' : s.card = k') (j : Fin k) :
    s.orderEmbOfFin h j = s.orderEmbOfFin h' (Fin.cast (h.symm.trans h') j) := by
  subst h
  subst h'
  rfl

/-- The head of the arrow at a point is a head. -/
theorem headOf_mem_heads (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) :
    D.headOf i ∈ D.heads := by
  unfold headOf heads
  cases hb : D.isHead i <;> simp [hb, D.isHead_partner]

/-- The subdiagram of a set of arrows has as many arrows as the set. -/
theorem restrict_arrows (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) : (D.restrict S).arrows = S.card := by
  change (S.filter _).card = _
  rw [Finset.filter_true_of_mem fun i hi => (Finset.mem_filter.1 (hS hi)).2]

/-- The points of the subdiagram `D_S` are the ends of the arrows of `S`, in their order along
`D`, and `D_S` has the pairs, the heads and the signs of `D` at these points. -/
theorem exists_strictMono_restrict (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows))) :
    ∃ ι : Fin (2 * (D.restrict S).arrows) → Fin (2 * D.arrows), StrictMono ι ∧
      (∀ i, D.headOf i ∈ S ↔ ∃ j, ι j = i) ∧
      ∀ j, ι ((D.restrict S).partner j) = D.partner (ι j) ∧
        (D.restrict S).isHead j = D.isHead (ι j) ∧ (D.restrict S).sign j = D.sign (ι j) := by
  refine ⟨fun j => ((D.ends S).orderIsoOfFin (D.card_ends S) j : Fin (2 * D.arrows)),
    fun a b hab => ?_, fun i => ⟨fun hi => ?_, ?_⟩, fun j => ⟨?_, rfl, rfl⟩⟩
  · exact ((D.ends S).orderIsoOfFin (D.card_ends S)).strictMono hab
  · exact ⟨((D.ends S).orderIsoOfFin (D.card_ends S)).symm ⟨i, D.mem_ends.2 hi⟩,
      congrArg Subtype.val (((D.ends S).orderIsoOfFin (D.card_ends S)).apply_symm_apply _)⟩
  · rintro ⟨j, rfl⟩
    exact D.mem_ends.1 ((D.ends S).orderIsoOfFin (D.card_ends S) j).2
  · exact congrArg Subtype.val (((D.ends S).orderIsoOfFin (D.card_ends S)).apply_symm_apply _)

/-- The subdiagram `D_S` is the only based Gauss diagram whose points are the ends of the arrows
of `S` in their order along `D`, with the pairs, the heads and the signs of `D`. -/
theorem eq_restrict_of_strictMono (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (E : BasedGaussDiagram) (ι : Fin (2 * E.arrows) → Fin (2 * D.arrows)) (hι : StrictMono ι)
    (hrange : ∀ i, D.headOf i ∈ S ↔ ∃ j, ι j = i)
    (h : ∀ j, ι (E.partner j) = D.partner (ι j) ∧ E.isHead j = D.isHead (ι j) ∧
      E.sign j = D.sign (ι j)) : E = D.restrict S := by
  have hcard : (D.ends S).card = 2 * E.arrows := by
    have himage : D.ends S = Finset.univ.image ι := by
      ext i
      rw [D.mem_ends, hrange]
      simp
    rw [himage, Finset.card_image_of_injective _ hι.injective, Finset.card_univ, Fintype.card_fin]
  have harr : (D.restrict S).arrows = E.arrows := by
    have := D.card_ends S
    change (D.ends S).card = 2 * (D.restrict S).arrows at this
    omega
  have huniq := Finset.orderEmbOfFin_unique hcard (f := ι)
    (fun x => D.mem_ends.2 ((hrange _).2 ⟨x, rfl⟩)) hι
  have key : ∀ j : Fin (2 * (D.restrict S).arrows),
      (((D.ends S).orderIsoOfFin (D.card_ends S) j : _) : Fin (2 * D.arrows)) =
        ι (Fin.cast (congrArg (2 * ·) harr) j) := fun j =>
    (Finset.coe_orderIsoOfFin_apply _ _ _).trans
      ((orderEmbOfFin_cast _ (D.card_ends S) hcard j).trans (congrFun huniq _).symm)
  refine (ext_of_val harr (fun j => ?_) (fun j => ?_) (fun j => ?_)).symm
  · have h1 : ι (Fin.cast (congrArg (2 * ·) harr) ((D.restrict S).partner j)) =
        ι (E.partner (Fin.cast (congrArg (2 * ·) harr) j)) := by
      rw [(h _).1, ← key, ← key]
      exact congrArg Subtype.val (((D.ends S).orderIsoOfFin (D.card_ends S)).apply_symm_apply _)
    exact congrArg Fin.val (hι.injective h1)
  · change D.isHead _ = _
    rw [key, (h _).2.1]
  · change D.sign _ = _
    rw [key, (h _).2.2]

/-- Keeping all the arrows gives the diagram back. -/
theorem restrict_eq_self (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : D.heads ⊆ S) : D.restrict S = D :=
  (eq_restrict_of_strictMono D S D id strictMono_id
    (fun i => ⟨fun _ => ⟨i, rfl⟩, fun _ => hS (headOf_mem_heads D i)⟩)
    fun _ => ⟨rfl, rfl, rfl⟩).symm

/-- Keeping no arrow gives the diagram without arrows. -/
theorem restrict_empty (D : BasedGaussDiagram) : D.restrict ∅ = empty :=
  eq_empty_of_arrows_eq_zero _ (by rw [restrict_arrows D (Finset.empty_subset _), Finset.card_empty])

/-- A subdiagram is the whole diagram only if all the arrows are kept. -/
theorem restrict_eq_self_iff (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) : D.restrict S = D ↔ S = D.heads := by
  refine ⟨fun h => Finset.eq_of_subset_of_card_le hS ?_, fun h => restrict_eq_self D h.ge⟩
  have h1 := restrict_arrows D hS
  rw [h] at h1
  have h2 := card_isHead D
  change D.heads.card = D.arrows at h2
  omega

/-- A subdiagram has no arrow only if no arrow is kept. -/
theorem restrict_eq_empty_iff (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) : D.restrict S = empty ↔ S = ∅ := by
  refine ⟨fun h => Finset.card_eq_zero.1 ?_, fun h => h ▸ restrict_empty D⟩
  rw [← restrict_arrows D hS, h]
  rfl

/-- The value of the subdiagram map on a diagram, seen as a formal sum with one term. -/
theorem subdiagramMap_single (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) =
      ∑ S ∈ D.heads.powerset, Finsupp.single (D.restrict S) (1 : ℤ) := by
  rw [subdiagramMap, Finsupp.linearCombination_single, one_smul]

open Classical in
/-- The coefficient of a diagram `E` in the image of `D`, the pairing `⟨E, D⟩`, is the number of
sets of arrows of `D` whose ends, taken in their order along `D`, carry the pairs, the heads and
the signs of `E`: the number of ways in which `E` is a subdiagram of `D`. -/
theorem subdiagramMap_single_apply (D E : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) E =
      ((D.heads.powerset.filter fun S =>
        ∃ ι : Fin (2 * E.arrows) → Fin (2 * D.arrows), StrictMono ι ∧
          (∀ i, D.headOf i ∈ S ↔ ∃ j, ι j = i) ∧
          ∀ j, ι (E.partner j) = D.partner (ι j) ∧ E.isHead j = D.isHead (ι j) ∧
            E.sign j = D.sign (ι j)).card : ℤ) := by
  rw [subdiagramMap_single, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : D.restrict S = E
  · subst h
    rw [Finsupp.single_eq_same, if_pos (exists_strictMono_restrict D S), Nat.cast_one]
  · rw [Finsupp.single_eq_of_ne' h, if_neg, Nat.cast_zero]
    rintro ⟨ι, h1, h2, h3⟩
    exact h (eq_restrict_of_strictMono D S E ι h1 h2 h3).symm

/-- The image of a diagram with `n` arrows has `2 ^ n` terms, counted with their coefficients:
one for each set of arrows, also when two sets of arrows give the same subdiagram. -/
theorem sum_subdiagramMap_single (D : BasedGaussDiagram) :
    (subdiagramMap (Finsupp.single D 1)).sum (fun _ c => c) = 2 ^ D.arrows := by
  have hsum : ∀ x : ZGD, x.sum (fun _ c => c) =
      Finsupp.liftAddHom (fun _ : BasedGaussDiagram => AddMonoidHom.id ℤ) x := fun x => rfl
  rw [hsum, subdiagramMap_single, map_sum]
  simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, Finset.sum_const,
    Finset.card_powerset, mul_one, nsmul_eq_mul]
  have h2 := card_isHead D
  change D.heads.card = D.arrows at h2
  rw [h2]
  norm_cast

/-- The diagram itself is a term of its image, with coefficient `1`: the pairing `⟨D, D⟩`. -/
theorem subdiagramMap_single_apply_self (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) D = 1 := by
  rw [subdiagramMap_single, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem D.heads (Finset.mem_powerset.2 subset_rfl)]
  · rw [restrict_eq_self D subset_rfl, Finsupp.single_eq_same]
  · exact fun S hS hne => Finsupp.single_eq_of_ne' fun h =>
      hne ((restrict_eq_self_iff D (Finset.mem_powerset.1 hS)).1 h)

/-- The diagram without arrows is a term of every image, with coefficient `1`. -/
theorem subdiagramMap_single_apply_empty (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) empty = 1 := by
  rw [subdiagramMap_single, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · rw [restrict_empty, Finsupp.single_eq_same]
  · exact fun S hS hne => Finsupp.single_eq_of_ne' fun h =>
      hne ((restrict_eq_empty_iff D (Finset.mem_powerset.1 hS)).1 h)

/-- A diagram with more arrows than `D` is not a term of the image of `D`. -/
theorem subdiagramMap_single_apply_of_lt (D A : BasedGaussDiagram) (h : D.arrows < A.arrows) :
    subdiagramMap (Finsupp.single D 1) A = 0 := by
  rw [subdiagramMap_single, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun S hS => Finsupp.single_eq_of_ne' ?_
  rintro rfl
  have h1 := restrict_arrows D (Finset.mem_powerset.1 hS)
  have h2 := card_isHead D
  change D.heads.card = D.arrows at h2
  have h3 := Finset.card_le_card (Finset.mem_powerset.1 hS)
  omega

/-- The diagram without arrows has one subdiagram, itself. -/
theorem subdiagramMap_single_empty :
    subdiagramMap (Finsupp.single empty 1) = Finsupp.single empty 1 := by
  have hheads : empty.heads = ∅ := Finset.eq_empty_of_forall_notMem fun i => i.elim0
  rw [subdiagramMap_single, hheads, Finset.powerset_empty, Finset.sum_singleton, restrict_empty]

/-- A diagram with one arrow has two subdiagrams: itself and the diagram without arrows. -/
theorem subdiagramMap_single_oneArrow (h : Bool) (s : ℤˣ) :
    subdiagramMap (Finsupp.single (oneArrow h s) 1) =
      Finsupp.single (oneArrow h s) 1 + Finsupp.single empty 1 := by
  have hcard : (oneArrow h s).heads.card = 1 := card_isHead (oneArrow h s)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have hpow : (oneArrow h s).heads.powerset = {(oneArrow h s).heads, ∅} := by
    ext T
    rw [Finset.mem_powerset, ha, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton, or_comm]
  have hne : (oneArrow h s).heads ≠ ∅ := by
    rw [ha]
    exact Finset.singleton_ne_empty a
  rw [subdiagramMap_single, hpow, Finset.sum_pair hne, restrict_empty,
    restrict_eq_self _ subset_rfl]

/-- The subdiagram map is linear: the image of a diagram with one arrow minus the diagram
without arrows is the diagram with one arrow. -/
theorem subdiagramMap_oneArrow_sub_empty (h : Bool) (s : ℤˣ) :
    subdiagramMap (Finsupp.single (oneArrow h s) 1 - Finsupp.single empty 1) =
      Finsupp.single (oneArrow h s) 1 := by
  rw [map_sub, subdiagramMap_single_oneArrow, subdiagramMap_single_empty, add_sub_cancel_right]

/-- The subdiagram map is not the identity. -/
theorem subdiagramMap_ne_id : subdiagramMap ≠ LinearMap.id := by
  intro h
  have h1 := subdiagramMap_single_apply_empty (oneArrow true 1)
  rw [h, LinearMap.id_apply,
    Finsupp.single_eq_of_ne' fun h2 => absurd (congrArg arrows h2) (by decide)] at h1
  exact zero_ne_one h1

/-- Keeping one arrow whose tail comes first gives the diagram with one arrow met first at its
tail, with the sign of the arrow. -/
theorem restrict_singleton_of_partner_lt (D : BasedGaussDiagram) (a : Fin (2 * D.arrows))
    (ha : D.isHead a = true) (hlt : D.partner a < a) :
    D.restrict {a} = oneArrow false (D.sign a) := by
  refine (eq_restrict_of_strictMono D {a} (oneArrow false (D.sign a)) ![D.partner a, a]
    ?_ (fun i => ?_) ?_).symm
  · change StrictMono (![D.partner a, a] : Fin 2 → Fin (2 * D.arrows))
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    exact hlt
  · rw [Finset.mem_singleton]
    change _ ↔ ∃ j : Fin 2, (![D.partner a, a] : Fin 2 → _) j = i
    rw [Fin.exists_fin_two]
    change D.headOf i = a ↔ D.partner a = i ∨ a = i
    unfold headOf
    constructor
    · intro h
      by_cases hi : D.isHead i = true
      · rw [if_pos hi] at h
        exact Or.inr h.symm
      · rw [if_neg hi] at h
        exact Or.inl (by rw [← h, D.partner_partner])
    · rintro (h | h)
      · subst h
        rw [if_neg (by rw [D.isHead_partner, ha]; simp), D.partner_partner]
      · subst h
        rw [if_pos ha]
  · change ∀ j : Fin 2, _
    rw [Fin.forall_fin_two]
    refine ⟨⟨(D.partner_partner a).symm, ?_, (D.sign_partner a).symm⟩, ⟨rfl, ha.symm, rfl⟩⟩
    change false = D.isHead (D.partner a)
    rw [D.isHead_partner, ha]
    rfl

/-- Keeping one arrow whose head comes first gives the diagram with one arrow met first at its
head, with the sign of the arrow. -/
theorem restrict_singleton_of_lt_partner (D : BasedGaussDiagram) (a : Fin (2 * D.arrows))
    (ha : D.isHead a = true) (hlt : a < D.partner a) :
    D.restrict {a} = oneArrow true (D.sign a) := by
  refine (eq_restrict_of_strictMono D {a} (oneArrow true (D.sign a)) ![a, D.partner a]
    ?_ (fun i => ?_) ?_).symm
  · change StrictMono (![a, D.partner a] : Fin 2 → Fin (2 * D.arrows))
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    exact hlt
  · rw [Finset.mem_singleton]
    change _ ↔ ∃ j : Fin 2, (![a, D.partner a] : Fin 2 → _) j = i
    rw [Fin.exists_fin_two]
    change D.headOf i = a ↔ a = i ∨ D.partner a = i
    unfold headOf
    constructor
    · intro h
      by_cases hi : D.isHead i = true
      · rw [if_pos hi] at h
        exact Or.inl h.symm
      · rw [if_neg hi] at h
        exact Or.inr (by rw [← h, D.partner_partner])
    · rintro (h | h)
      · subst h
        rw [if_pos ha]
      · subst h
        rw [if_neg (by rw [D.isHead_partner, ha]; simp), D.partner_partner]
  · change ∀ j : Fin 2, _
    rw [Fin.forall_fin_two]
    refine ⟨⟨rfl, ha.symm, rfl⟩, ⟨(D.partner_partner a).symm, ?_, (D.sign_partner a).symm⟩⟩
    change false = D.isHead (D.partner a)
    rw [D.isHead_partner, ha]
    rfl

/-- A diagram with two arrows has four subdiagrams: itself, one for each arrow, and the diagram
without arrows. -/
theorem subdiagramMap_single_of_heads_eq_pair (D : BasedGaussDiagram) {a b : Fin (2 * D.arrows)}
    (hab : a ≠ b) (h : D.heads = {a, b}) :
    subdiagramMap (Finsupp.single D 1) =
      Finsupp.single D 1 + Finsupp.single (D.restrict {a}) 1 +
        Finsupp.single (D.restrict {b}) 1 + Finsupp.single empty 1 := by
  have hpow : ({b} : Finset (Fin (2 * D.arrows))).powerset = {∅, {b}} := by
    ext T
    rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have hne : (∅ : Finset (Fin (2 * D.arrows))) ≠ {b} := (Finset.singleton_ne_empty b).symm
  rw [subdiagramMap_single, h, Finset.sum_powerset_insert (by simpa using hab), hpow,
    Finset.sum_pair hne, Finset.sum_pair hne, insert_empty_eq, restrict_empty, ← h,
    restrict_eq_self D subset_rfl]
  abel

/-- Two arrows of sign `+1` side by side, each met first at its tail. -/
def twoArrows : BasedGaussDiagram where
  arrows := 2
  partner := ![1, 0, 3, 2]
  isHead := ![false, true, false, true]
  sign := fun _ => 1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- Two arrows side by side have four subdiagrams, and two of them are the same diagram with one
arrow, which has coefficient `2` in the image. -/
theorem subdiagramMap_single_twoArrows :
    subdiagramMap (Finsupp.single twoArrows 1) =
      Finsupp.single twoArrows 1 + Finsupp.single (oneArrow false 1) 2 +
        Finsupp.single empty 1 := by
  have hheads : twoArrows.heads = {(1 : Fin 4), (3 : Fin 4)} := by
    change (Finset.univ : Finset (Fin 4)).filter
      (fun i => (![false, true, false, true] : Fin 4 → Bool) i = true) = ({1, 3} : Finset (Fin 4))
    decide
  have key := subdiagramMap_single_of_heads_eq_pair twoArrows (a := (1 : Fin 4))
    (b := (3 : Fin 4)) (by change (1 : Fin 4) ≠ 3; decide) hheads
  have h1 := restrict_singleton_of_partner_lt twoArrows (1 : Fin 4) rfl
    (by change (0 : Fin 4) < 1; decide)
  have h3 := restrict_singleton_of_partner_lt twoArrows (3 : Fin 4) rfl
    (by change (2 : Fin 4) < 3; decide)
  rw [h1, h3] at key
  rw [key]
  change Finsupp.single twoArrows 1 + Finsupp.single (oneArrow false 1) 1 +
    Finsupp.single (oneArrow false 1) 1 + Finsupp.single empty 1 = _
  rw [add_assoc (Finsupp.single twoArrows 1), ← Finsupp.single_add]
  rfl

/-- The pairing of the diagram with one arrow and the two arrows side by side is `2`. -/
theorem subdiagramMap_single_twoArrows_apply :
    subdiagramMap (Finsupp.single twoArrows 1) (oneArrow false 1) = 2 := by
  have h1 : twoArrows ≠ oneArrow false 1 := fun h => absurd (congrArg arrows h) (by decide)
  have h2 : empty ≠ oneArrow false 1 := fun h => absurd (congrArg arrows h) (by decide)
  rw [subdiagramMap_single_twoArrows, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne' h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h2]
  rfl

/-- A diagram with three arrows has eight subdiagrams: itself, one for each pair of arrows, one
for each arrow, and the diagram without arrows. -/
theorem subdiagramMap_single_of_heads_eq_triple (D : BasedGaussDiagram)
    {a b c : Fin (2 * D.arrows)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : D.heads = {a, b, c}) :
    subdiagramMap (Finsupp.single D 1) =
      Finsupp.single D 1 + Finsupp.single (D.restrict {a, b}) 1 +
        Finsupp.single (D.restrict {a, c}) 1 + Finsupp.single (D.restrict {b, c}) 1 +
        Finsupp.single (D.restrict {a}) 1 + Finsupp.single (D.restrict {b}) 1 +
        Finsupp.single (D.restrict {c}) 1 + Finsupp.single empty 1 := by
  have hpow : ({c} : Finset (Fin (2 * D.arrows))).powerset = {∅, {c}} := by
    ext T
    rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have hne : (∅ : Finset (Fin (2 * D.arrows))) ≠ {c} := (Finset.singleton_ne_empty c).symm
  have ha : a ∉ ({b, c} : Finset (Fin (2 * D.arrows))) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset (Fin (2 * D.arrows))) := by simpa using hbc
  rw [subdiagramMap_single, h, Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hb, hpow, Finset.sum_pair hne, Finset.sum_pair hne,
    Finset.sum_pair hne, Finset.sum_pair hne, insert_empty_eq, insert_empty_eq, restrict_empty,
    ← h, restrict_eq_self D subset_rfl]
  abel

/-- Two arrows of sign `+1` that cross: the points `0` and `2` are the ends of one arrow, the
points `1` and `3` of the other; `h₀` and `h₁` tell whether the points `0` and `1` are heads. -/
def crossed (h₀ h₁ : Bool) : BasedGaussDiagram where
  arrows := 2
  partner := ![2, 3, 0, 1]
  isHead := ![h₀, h₁, !h₀, !h₁]
  sign := fun _ => 1
  partner_partner := by decide
  isHead_partner i := by fin_cases i <;> simp
  sign_partner _ := rfl

/-- Keeping two of the three arrows of the trefoil diagram gives two crossed arrows; the three
pairs give three different diagrams. -/
theorem restrict_trefoil_pair :
    trefoil.restrict {(1 : Fin 6), (3 : Fin 6)} = crossed false true ∧
      trefoil.restrict {(1 : Fin 6), (5 : Fin 6)} = crossed true false ∧
      trefoil.restrict {(3 : Fin 6), (5 : Fin 6)} = crossed false false := by
  refine ⟨?_, ?_, ?_⟩
  · refine (eq_restrict_of_strictMono trefoil {(1 : Fin 6), (3 : Fin 6)} (crossed false true)
      (![0, 1, 3, 4] : Fin 4 → Fin 6) ?_ ?_ ?_).symm
    · intro a b
      revert a b
      change ∀ a b : Fin 4, a < b →
        (![0, 1, 3, 4] : Fin 4 → Fin 6) a < (![0, 1, 3, 4] : Fin 4 → Fin 6) b
      decide
    · change ∀ i : Fin 6, (if trefoil.isHead i = true then i else trefoil.partner i) ∈
        ({1, 3} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![0, 1, 3, 4] : Fin 4 → Fin 6) j = i
      decide
    · change ∀ j : Fin 4, _
      intro j
      fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  · refine (eq_restrict_of_strictMono trefoil {(1 : Fin 6), (5 : Fin 6)} (crossed true false)
      (![1, 2, 4, 5] : Fin 4 → Fin 6) ?_ ?_ ?_).symm
    · intro a b
      revert a b
      change ∀ a b : Fin 4, a < b →
        (![1, 2, 4, 5] : Fin 4 → Fin 6) a < (![1, 2, 4, 5] : Fin 4 → Fin 6) b
      decide
    · change ∀ i : Fin 6, (if trefoil.isHead i = true then i else trefoil.partner i) ∈
        ({1, 5} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![1, 2, 4, 5] : Fin 4 → Fin 6) j = i
      decide
    · change ∀ j : Fin 4, _
      intro j
      fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  · refine (eq_restrict_of_strictMono trefoil {(3 : Fin 6), (5 : Fin 6)} (crossed false false)
      (![0, 2, 3, 5] : Fin 4 → Fin 6) ?_ ?_ ?_).symm
    · intro a b
      revert a b
      change ∀ a b : Fin 4, a < b →
        (![0, 2, 3, 5] : Fin 4 → Fin 6) a < (![0, 2, 3, 5] : Fin 4 → Fin 6) b
      decide
    · change ∀ i : Fin 6, (if trefoil.isHead i = true then i else trefoil.partner i) ∈
        ({3, 5} : Finset (Fin 6)) ↔ ∃ j : Fin 4, (![0, 2, 3, 5] : Fin 4 → Fin 6) j = i
      decide
    · change ∀ j : Fin 4, _
      intro j
      fin_cases j <;> exact ⟨rfl, rfl, rfl⟩

/-- The subdiagram map on the based diagram of the trefoil, three arrows of sign `+1` that cross
each other: eight subdiagrams, seven different diagrams, one of them with coefficient `2`. -/
theorem subdiagramMap_single_trefoil :
    subdiagramMap (Finsupp.single trefoil 1) =
      Finsupp.single trefoil 1 + Finsupp.single (crossed false true) 1 +
        Finsupp.single (crossed true false) 1 + Finsupp.single (crossed false false) 1 +
        Finsupp.single (oneArrow true 1) 1 + Finsupp.single (oneArrow false 1) 2 +
        Finsupp.single empty 1 := by
  have hheads : trefoil.heads = {(1 : Fin 6), (3 : Fin 6), (5 : Fin 6)} := by
    change (Finset.univ : Finset (Fin 6)).filter
      (fun i => decide (i.val % 2 = 1) = true) = ({1, 3, 5} : Finset (Fin 6))
    decide
  have key := subdiagramMap_single_of_heads_eq_triple trefoil (a := (1 : Fin 6))
    (b := (3 : Fin 6)) (c := (5 : Fin 6)) (by change (1 : Fin 6) ≠ 3; decide)
    (by change (1 : Fin 6) ≠ 5; decide) (by change (3 : Fin 6) ≠ 5; decide) hheads
  have h1 := restrict_singleton_of_lt_partner trefoil (1 : Fin 6) rfl
    (by change (1 : Fin 6) < 4; decide)
  have h3 := restrict_singleton_of_partner_lt trefoil (3 : Fin 6) rfl
    (by change (0 : Fin 6) < 3; decide)
  have h5 := restrict_singleton_of_partner_lt trefoil (5 : Fin 6) rfl
    (by change (2 : Fin 6) < 5; decide)
  rw [h1, h3, h5] at key
  rw [key]
  have pair : ∀ (a b : Fin (2 * trefoil.arrows)) (E : BasedGaussDiagram),
      trefoil.restrict {a, b} = E → trefoil.restrict {a, b} = E := fun _ _ _ h => h
  rw [pair (1 : Fin 6) (3 : Fin 6) _ restrict_trefoil_pair.1,
    pair (1 : Fin 6) (5 : Fin 6) _ restrict_trefoil_pair.2.1,
    pair (3 : Fin 6) (5 : Fin 6) _ restrict_trefoil_pair.2.2]
  change Finsupp.single trefoil 1 + Finsupp.single (crossed false true) 1 +
    Finsupp.single (crossed true false) 1 + Finsupp.single (crossed false false) 1 +
    Finsupp.single (oneArrow true 1) 1 + Finsupp.single (oneArrow false 1) 1 +
    Finsupp.single (oneArrow false 1) 1 + Finsupp.single empty 1 = _
  rw [add_assoc (_ + Finsupp.single (oneArrow true 1) 1), ← Finsupp.single_add]
  rfl

end BasedGaussDiagram
