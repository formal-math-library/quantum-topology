import Canon.Braid.KimRolfsenOrder
import Canon.GroupTheory.MagnusOrder.Sanity
import Canon.Lemmas.Braid.Combing.Factors

/-!
# Tests for the ordering of Kim and Rolfsen of the pure braid group

The product of Artin coordinates: its values, the order of the factors, its inverse, the effect of
forgetting and of adding the last strand, and its bijectivity.  The ordering: its values on
generators and their products, the strand that decides, and its restriction to one free factor.
-/

namespace Braid.KimRolfsenOrderSanity

open Braid.PureBraidGroup

variable {n : ℕ}

/-! ### The product of the coordinates -/

/-- The inverse of a product of coordinates is the combed form, the last strand first, of the
inverse coordinates. -/
theorem combedProduct_inv (b : (j : Fin n) → FreeGroup (Fin j)) :
    (combedProduct n b)⁻¹ = combProd n fun j => (b j)⁻¹ := by
  rw [combedProduct, combProd, List.prod_inv_reverse, List.map_map, ← List.map_reverse]
  exact congrArg List.prod (List.map_congr_left fun j _ => (map_inv _ _).symm)

/-- Every pure braid has exactly one family of coordinates. -/
theorem combedProduct_bijective (n : ℕ) : Function.Bijective (combedProduct n) := by
  refine ⟨fun b c h => ?_, fun β => ?_⟩
  · have h' := (combProd_bijective n).1
      ((combedProduct_inv b).symm.trans ((congrArg _ h).trans (combedProduct_inv c)))
    exact funext fun j => inv_injective (congrFun h' j)
  · obtain ⟨c, hc⟩ := (combProd_bijective n).2 β⁻¹
    refine ⟨fun j => (c j)⁻¹, inv_injective ?_⟩
    rw [combedProduct_inv]
    simpa using hc

/-- The coordinates of the first `n` strands stand to the left of the factor of the last one. -/
theorem combedProduct_succ (b : (j : Fin (n + 1)) → FreeGroup (Fin j)) :
    combedProduct (n + 1) b = inclSucc n (combedProduct n fun j => b j.castSucc) *
      strandHom (n + 1) (Fin.last n) (b (Fin.last n)) := by
  rw [combedProduct, List.finRange_succ_last, List.map_append, List.prod_append, List.map_map,
    combedProduct, map_list_prod, List.map_map, List.map_singleton, List.prod_singleton]
  congr 2
  exact List.map_congr_left fun j _ => strandHom_castSucc j _

/-- Forgetting the last strand, by any retraction of the inclusion that kills the braids
`A i (last)`, drops the last coordinate, and `f(β)⁻¹ β` is the factor of the last strand. -/
theorem forget_combedProduct (f : ↥(PureBraidGroup (n + 1)) →* ↥(PureBraidGroup n))
    (hf : f.comp (inclSucc n) = MonoidHom.id _)
    (hk : f.comp (strandHom (n + 1) (Fin.last n)) = 1)
    (b : (j : Fin (n + 1)) → FreeGroup (Fin j)) :
    f (combedProduct (n + 1) b) = combedProduct n (fun j => b j.castSucc) ∧
      (inclSucc n (f (combedProduct (n + 1) b)))⁻¹ * combedProduct (n + 1) b =
        strandHom (n + 1) (Fin.last n) (b (Fin.last n)) := by
  have h : f (combedProduct (n + 1) b) = combedProduct n (fun j => b j.castSucc) := by
    rw [combedProduct_succ, map_mul]
    rw [show f (inclSucc n _) = _ from DFunLike.congr_fun hf _,
      show f (strandHom (n + 1) (Fin.last n) _) = _ from DFunLike.congr_fun hk _,
      MonoidHom.one_apply, mul_one, MonoidHom.id_apply]
  refine ⟨h, ?_⟩
  rw [h, combedProduct_succ, inv_mul_cancel_left]

/-- Value: the coordinates that are trivial except at the strand `j` give an element of the free
subgroup of that strand. -/
theorem combedProduct_mulSingle (j : Fin n) (x : FreeGroup (Fin j)) :
    combedProduct n (Pi.mulSingle j x) = strandHom n j x := by
  refine inv_injective ?_
  rw [combedProduct_inv, ← map_inv, ← combProd_mulSingle]
  congr 1
  funext l
  rcases eq_or_ne l j with rfl | hl
  · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hl, Pi.mulSingle_eq_of_ne hl, inv_one]

/-- Value: the coordinates that are trivial except for the generator of `i` at the strand `j`
give the braid `A i j`. -/
theorem combedProduct_A {i j : Fin n} (h : i < j) :
    combedProduct n (Pi.mulSingle j (FreeGroup.of ⟨i.val, h⟩)) = ⟨A i j, A_mem i j⟩ := by
  rw [combedProduct_mulSingle, strandHom_of h]

/-- The coordinates of a braid on three strands. -/
abbrev coords (a : FreeGroup (Fin 1)) (c : FreeGroup (Fin 2)) :
    (j : Fin 3) → FreeGroup (Fin j) :=
  Fin.cons (α := fun j : Fin 3 => FreeGroup (Fin j)) 1 (Fin.cons a (Fin.cons c finZeroElim))

/-- Value: on three strands the factor of the middle strand comes before that of the last one. -/
theorem combedProduct_three (a : FreeGroup (Fin 1)) (c : FreeGroup (Fin 2)) :
    combedProduct 3 (coords a c) = strandHom 3 1 a * strandHom 3 2 c := by
  simp only [combedProduct, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  show strandHom 3 0 (1 : FreeGroup (Fin 0)) * _ = _
  rw [map_one, one_mul]
  rfl

/-- Value: the coordinates `(A 0 1, A 0 2)` give `A 0 1 * A 0 2`. -/
theorem combedProduct_coords :
    (combedProduct 3 (coords (FreeGroup.of 0) (FreeGroup.of 0)) : BraidGroup 3) =
      A 0 1 * A 0 2 := by
  rw [combedProduct_three]
  simp [strandHom]

/-- Non-example: the same coordinates do not give `A 0 2 * A 0 1`. -/
theorem combedProduct_coords_ne :
    (combedProduct 3 (coords (FreeGroup.of 0) (FreeGroup.of 0)) : BraidGroup 3) ≠
      A 0 2 * A 0 1 := by
  rw [combedProduct_coords, A_mul_A_left (r := (0 : Fin 3)) (s := 1) (j := 2) (by decide)
    (by decide)]
  exact fun h => inv_A_one_two_mul_A_zero_two_mul_ne (mul_right_cancel h)

/-! ### The ordering -/

/-- The ordering is read on the coordinates, which are unique. -/
theorem lt_combedProduct_iff (b c : (j : Fin n) → FreeGroup (Fin j)) :
    KimRolfsenLT (combedProduct n b) (combedProduct n c) ↔
      Pi.Lex (· < ·) (fun {_} => FreeGroup.MagnusLT) b c := by
  constructor
  · rintro ⟨b', c', hb, hc, m, hlow, hm⟩
    obtain rfl := (combedProduct_bijective n).1 hb
    obtain rfl := (combedProduct_bijective n).1 hc
    exact ⟨m, hlow, hm⟩
  · rintro ⟨m, hlow, hm⟩
    exact ⟨b, c, rfl, rfl, m, hlow, hm⟩

/-- Property: no pure braid precedes itself. -/
theorem irrefl (β : ↥(PureBraidGroup n)) : ¬ KimRolfsenLT β β := by
  obtain ⟨b, rfl⟩ := (combedProduct_bijective n).2 β
  rw [lt_combedProduct_iff]
  rintro ⟨m, -, w, -, hw⟩
  exact lt_irrefl _ hw

/-- Property: of two distinct pure braids one precedes the other. -/
theorem total {β γ : ↥(PureBraidGroup n)} (h : β ≠ γ) : KimRolfsenLT β γ ∨ KimRolfsenLT γ β := by
  classical
  obtain ⟨b, rfl⟩ := (combedProduct_bijective n).2 β
  obtain ⟨c, rfl⟩ := (combedProduct_bijective n).2 γ
  have hne : (Finset.univ.filter fun i => b i ≠ c i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun e => h (congrArg _ e)
    exact ⟨i, by simpa using hi⟩
  have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hlow : ∀ i < Finset.min' _ hne, b i = c i := fun i hi => by
    by_contra hbc
    exact (Finset.min'_le _ i (by simpa using hbc)).not_gt hi
  rcases FreeGroup.MagnusLT.Sanity.total hm with h' | h'
  · exact Or.inl ⟨b, c, rfl, rfl, _, hlow, h'⟩
  · exact Or.inr ⟨c, b, rfl, rfl, _, fun i hi => (hlow i hi).symm, h'⟩

/-- Property: the ordering is transitive. -/
theorem trans {α β γ : ↥(PureBraidGroup n)} (h : KimRolfsenLT α β) (h' : KimRolfsenLT β γ) :
    KimRolfsenLT α γ := by
  obtain ⟨a, b, rfl, rfl, i, hi, hi'⟩ := h
  obtain ⟨b', c, hb, rfl, j, hj, hj'⟩ := h'
  obtain rfl := (combedProduct_bijective n).1 hb
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨a, c, rfl, rfl, i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), hj i hij ▸ hi'⟩
  · exact ⟨a, c, rfl, rfl, i, fun k hk => (hi k hk).trans (hj k hk),
      FreeGroup.MagnusLT.Sanity.trans hi' hj'⟩
  · exact ⟨a, c, rfl, rfl, j, fun k hk => (hi k (hk.trans hji)).trans (hj k hk),
      (hi j hji).symm ▸ hj'⟩

/-- Property: in one free factor the ordering is the Magnus ordering. -/
theorem lt_strandHom_iff (j : Fin n) (x y : FreeGroup (Fin j)) :
    KimRolfsenLT (strandHom n j x) (strandHom n j y) ↔ FreeGroup.MagnusLT x y := by
  rw [← combedProduct_mulSingle, ← combedProduct_mulSingle, lt_combedProduct_iff]
  refine ⟨?_, fun h => ⟨j, fun i hi => ?_, by simpa using h⟩⟩
  · rintro ⟨m, -, hm⟩
    rcases eq_or_ne m j with rfl | hne
    · simpa using hm
    · obtain ⟨w, -, hw⟩ := hm
      simp [Pi.mulSingle_eq_of_ne hne] at hw
  · rw [Pi.mulSingle_eq_of_ne hi.ne, Pi.mulSingle_eq_of_ne hi.ne]

/-- A generator is greater than `1` in the Magnus ordering. -/
theorem magnus_one_lt_of {k : ℕ} (x : Fin k) : FreeGroup.MagnusLT 1 (FreeGroup.of x) :=
  (FreeGroup.MagnusLT.Sanity.inv_lt_one_lt x).2

/-- Value: every `A i j` is greater than `1`. -/
theorem one_lt_A {i j : Fin n} (h : i < j) : KimRolfsenLT 1 ⟨A i j, A_mem i j⟩ := by
  rw [← strandHom_of h, ← map_one (strandHom n j), lt_strandHom_iff]
  exact magnus_one_lt_of _

/-- Value: of two generators of one free factor that with the greater first subscript is the
smaller: `A 1 2 < A 0 2`. -/
theorem A_one_two_lt_A_zero_two :
    KimRolfsenLT (⟨A 1 2, A_mem _ _⟩ : ↥(PureBraidGroup 3)) ⟨A 0 2, A_mem _ _⟩ := by
  rw [← strandHom_of (show (1 : Fin 3) < 2 by decide),
    ← strandHom_of (show (0 : Fin 3) < 2 by decide), lt_strandHom_iff]
  exact FreeGroup.MagnusLT.Sanity.of_lt_of (X := Fin 2) (x := 0) (y := 1) (by decide)

/-- Value: the first strand at which the coordinates differ decides: `A 0 2 < A 0 1`. -/
theorem A_zero_two_lt_A_zero_one :
    KimRolfsenLT (⟨A 0 2, A_mem _ _⟩ : ↥(PureBraidGroup 3)) ⟨A 0 1, A_mem _ _⟩ := by
  rw [← combedProduct_A (show (0 : Fin 3) < 2 by decide),
    ← combedProduct_A (show (0 : Fin 3) < 1 by decide), lt_combedProduct_iff]
  refine ⟨1, fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    exact Subsingleton.elim (α := FreeGroup (Fin 0)) _ _
  · rw [Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Pi.mulSingle_eq_same]
    exact magnus_one_lt_of _

/-- Value: a later strand decides when the earlier coordinates agree: `A 0 1 < A 0 1 * A 0 2`. -/
theorem A_zero_one_lt_mul :
    KimRolfsenLT (⟨A 0 1, A_mem _ _⟩ : ↥(PureBraidGroup 3))
      (⟨A 0 1, A_mem _ _⟩ * ⟨A 0 2, A_mem _ _⟩) := by
  refine ⟨coords (FreeGroup.of 0) 1, coords (FreeGroup.of 0) (FreeGroup.of 0), ?_, ?_, 2,
    fun i hi => ?_, magnus_one_lt_of _⟩
  · rw [combedProduct_three, map_one, mul_one]
    exact strandHom_of (show (0 : Fin 3) < 1 by decide)
  · exact Subtype.ext combedProduct_coords
  · fin_cases i <;> first | rfl | exact absurd hi (by decide)

/-- Non-example: `A 0 1` does not precede `A 0 2`. -/
theorem not_A_zero_one_lt_A_zero_two :
    ¬ KimRolfsenLT (⟨A 0 1, A_mem _ _⟩ : ↥(PureBraidGroup 3)) ⟨A 0 2, A_mem _ _⟩ := by
  rw [← combedProduct_A (show (0 : Fin 3) < 1 by decide),
    ← combedProduct_A (show (0 : Fin 3) < 2 by decide), lt_combedProduct_iff]
  rintro ⟨m, hlow, hm⟩
  rcases lt_trichotomy m 1 with h | rfl | h
  · have h0 : m = 0 := by omega
    subst h0
    obtain ⟨w, -, hw⟩ := hm
    exact hw.ne (congrArg (fun u : FreeGroup (Fin 0) =>
      FreeAlgebra.wordCoeff ℤ w (FreeGroup.magnus ℤ (Fin 0) u).val) (Subsingleton.elim _ _))
  · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)] at hm
    exact FreeGroup.MagnusLT.Sanity.irrefl _
      (FreeGroup.MagnusLT.Sanity.trans (magnus_one_lt_of _) hm)
  · have h1 := hlow 1 h
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)] at h1
    exact FreeGroup.of_ne_one _ h1

end Braid.KimRolfsenOrderSanity
