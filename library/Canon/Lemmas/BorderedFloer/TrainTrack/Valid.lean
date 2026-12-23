/-
The extended type D structure of parallel curves with crossover arrows.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Extension
import Canon.Lemmas.BorderedFloer.TrainTrack.Word

/-!
# The type D structure of a train track of parallel curves

The paths through the square run along the arcs of the curve, in both directions.  Along one arc the
crossover arrows give a product of elementary matrices, and against its direction the inverse of it.
So the matrix of the train track squares to `U`: the train track is valid and has an extended type D
structure.

## Main definitions

* `BorderedFloer.ParallelTrack.extendedTypeD`: the extended type D structure of the train track.

## Main results

* `BorderedFloer.ParallelTrack.natCast_card_squarePath`: the number of paths through the square.
* `BorderedFloer.ParallelTrack.matrix_mul_matrix`: the train track is valid.
-/

noncomputable section

namespace BorderedFloer

open CurveClassification CurveUniqueness DualNumber

/-- Against the direction of the strands the arrows give the inverse matrix. -/
theorem arrowMatrix_mul_reverse {n : ℕ} {l : List (Fin n × Fin n)} (hl : ∀ a ∈ l, a.1 ≠ a.2) :
    arrowMatrix l * arrowMatrix l.reverse = 1 := by
  induction l with
  | nil => simp [arrowMatrix]
  | cons a l ih =>
    have h1 := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have h2 : Matrix.transvection a.1 a.2 (1 : ZMod 2) * Matrix.transvection a.1 a.2 1 = 1 := by
      rw [Matrix.transvection_mul_transvection_same _ _ (hl a List.mem_cons_self)]
      simp [show (1 : ZMod 2) + 1 = 0 from rfl]
    simp only [arrowMatrix, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one] at h1 ⊢
    rw [mul_assoc, ← mul_assoc _ _ (Matrix.transvection a.1 a.2 1), h1, one_mul, h2]

namespace ParallelTrack

variable {n : ℕ} (T : ParallelTrack n)

/-- The place of an end of an arc: the crossing and the side of the square. -/
def place (e : Fin (T.last + 1) × Bool) : Fin (T.last + 1) × Fin 4 :=
  if e.2 then (e.1 + 1, T.endSide e.1) else (e.1, T.startSide e.1)

/-- The crossover arrows along an arc seen from one of its ends. -/
def arrowsFrom (e : Fin (T.last + 1) × Bool) : List (Fin n × Fin n) :=
  if e.2 then (T.arrows e.1).reverse else T.arrows e.1

/-- The paths through the square run along the arcs, from either end. -/
def squarePathEquiv (u v : T.Crossing × Fin 4) :
    T.SquarePath u v ≃ (e : Fin (T.last + 1) × Bool) ×
      (PLift ((u.1.1, u.2) = T.place e ∧ (v.1.1, v.2) = T.place (e.1, !e.2)) ×
        StrandPath (T.arrowsFrom e) u.1.2 v.1.2) where
  toFun P := by
    cases P with
    | forward i P => exact ⟨(i, false), ⟨⟨rfl, rfl⟩⟩, P⟩
    | backward i P => exact ⟨(i, true), ⟨⟨rfl, rfl⟩⟩, P⟩
  invFun := by
    obtain ⟨⟨i, p⟩, a⟩ := u
    obtain ⟨⟨j, q⟩, b⟩ := v
    rintro ⟨⟨k, _ | _⟩, ⟨h, h'⟩, P⟩
    · change (i, a) = (k, T.startSide k) at h
      change (j, b) = (k + 1, T.endSide k) at h'
      cases h
      cases h'
      exact .forward _ P
    · change (i, a) = (k + 1, T.endSide k) at h
      change (j, b) = (k, T.startSide k) at h'
      cases h'
      cases h
      exact .backward _ P
  left_inv P := by cases P <;> rfl
  right_inv := by
    obtain ⟨⟨i, p⟩, a⟩ := u
    obtain ⟨⟨j, q⟩, b⟩ := v
    rintro ⟨⟨k, _ | _⟩, ⟨h, h'⟩, P⟩
    · change (i, a) = (k, T.startSide k) at h
      change (j, b) = (k + 1, T.endSide k) at h'
      cases h
      cases h'
      rfl
    · change (i, a) = (k + 1, T.endSide k) at h
      change (j, b) = (k, T.startSide k) at h'
      cases h'
      cases h
      rfl

/-- The number of paths through the square. -/
theorem natCast_card_squarePath (u v : T.Crossing × Fin 4) :
    (Nat.card (T.SquarePath u v) : ZMod 2) = ∑ e : Fin (T.last + 1) × Bool,
      if (u.1.1, u.2) = T.place e ∧ (v.1.1, v.2) = T.place (e.1, !e.2) then
        arrowMatrix (T.arrowsFrom e) u.1.2 v.1.2 else 0 := by
  rw [Nat.card_congr (T.squarePathEquiv u v), Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.card_prod, Nat.cast_mul, StrandPath.natCast_card]
  split_ifs with h
  · have : Unique (PLift ((u.1.1, u.2) = T.place e ∧ (v.1.1, v.2) = T.place (e.1, !e.2))) :=
      { default := ⟨h⟩, uniq := fun _ => rfl }
    simp [arrowMatrix]
  · have : IsEmpty (PLift ((u.1.1, u.2) = T.place e ∧ (v.1.1, v.2) = T.place (e.1, !e.2))) :=
      ⟨fun e => h e.down⟩
    simp

/-- The weight of a path from one side of the square to another. -/
def sideWeight (a b : Fin 4) : DualNumber (ZMod 2) :=
  if a < b then 1 else ε

/-- There and back the weights give `U`. -/
theorem sideWeight_mul {a b : Fin 4} (h : a ≠ b) : sideWeight a b * sideWeight b a = ε := by
  unfold sideWeight
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_pos h, if_neg h.not_gt, one_mul]
  · rw [if_neg h.not_gt, if_pos h, mul_one]

variable {T}

/-- The entries of the matrix in the row of an end of an arc. -/
theorem matrix_apply (hT : Function.Injective T.place) {e : Fin (T.last + 1) × Bool}
    {u v : T.Crossing × Fin 4} (hu : (u.1.1, u.2) = T.place e) :
    T.matrix u v = if (v.1.1, v.2) = T.place (e.1, !e.2) then
      algebraMap _ _ (arrowMatrix (T.arrowsFrom e) u.1.2 v.1.2) * sideWeight u.2 v.2 else 0 := by
  have h1 : (Nat.card (T.SquarePath u v) : DualNumber (ZMod 2)) =
      algebraMap (ZMod 2) _ (Nat.card (T.SquarePath u v)) := (map_natCast _ _).symm
  rw [matrix, h1, natCast_card_squarePath, Finset.sum_eq_single e]
  · simp only [hu, true_and]
    split_ifs <;> simp_all [sideWeight]
  · intro f _ hf
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hf (hT (h.symm.trans hu))
  · simp

/-- **The train track is valid**: its matrix squares to `U`. -/
theorem matrix_mul_matrix (hT : Function.Injective T.place)
    (hne : ∀ i : Fin (T.last + 1), T.startSide i ≠ T.endSide i) {e : Fin (T.last + 1) × Bool}
    {u : T.Crossing × Fin 4} (hu : (u.1.1, u.2) = T.place e)
    (z : T.Crossing × Fin 4) :
    (T.matrix * T.matrix) u z = if u = z then ε else 0 := by
  obtain ⟨⟨i, p⟩, a⟩ := u
  obtain ⟨⟨l, r⟩, c⟩ := z
  obtain ⟨j, b, hjb⟩ : ∃ j b, (j, b) = T.place (e.1, !e.2) := ⟨_, _, rfl⟩
  have hab : a ≠ b := by
    obtain ⟨k, _ | _⟩ := e
    · rintro rfl
      exact hne k ((Prod.mk.inj hu).2.symm.trans (Prod.mk.inj hjb).2)
    · rintro rfl
      exact hne k ((Prod.mk.inj hjb).2.symm.trans (Prod.mk.inj hu).2)
  have hrow : ∀ v, T.matrix ((i, p), a) v = if (v.1.1, v.2) = (j, b) then
      algebraMap _ _ (arrowMatrix (T.arrowsFrom e) p v.1.2) * sideWeight a v.2 else 0 := fun v => by
    rw [matrix_apply hT hu, hjb]
  have hback : ∀ q, T.matrix ((j, q), b) ((l, r), c) = if (l, c) = (i, a) then
      algebraMap _ _ (arrowMatrix (T.arrowsFrom e).reverse q r) * sideWeight b c else 0 := by
    intro q
    have h := matrix_apply hT (e := (e.1, !e.2)) (u := ((j, q), b)) (v := ((l, r), c)) hjb
    rw [h, Bool.not_not]
    have hrev : T.arrowsFrom (e.1, !e.2) = (T.arrowsFrom e).reverse := by
      obtain ⟨k, _ | _⟩ := e <;> simp [arrowsFrom]
    rw [hrev, ← hu]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
  · have h1 : ∀ q, ∑ d, T.matrix ((i, p), a) ((j, q), d) * T.matrix ((j, q), d) ((l, r), c) =
        if (l, c) = (i, a) then
          algebraMap _ _ (arrowMatrix (T.arrowsFrom e) p q *
            arrowMatrix (T.arrowsFrom e).reverse q r) * ε else 0 := fun q => by
      rw [Finset.sum_eq_single b (fun d _ hd => by
        rw [hrow, if_neg (by simpa using hd), zero_mul]) (by simp), hrow, hback, if_pos rfl,
        mul_ite, mul_zero]
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
      rw [(Prod.mk.inj h).2, map_mul, ← sideWeight_mul hab]
      ring
    rw [Finset.sum_congr rfl fun q _ => h1 q]
    by_cases hz : (l, c) = (i, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
      have hone := arrowMatrix_mul_reverse (l := T.arrowsFrom e) (by
        obtain ⟨k, _ | _⟩ := e <;> simpa [arrowsFrom] using T.arrow_ne k)
      have h2 := congrFun (congrFun hone p) r
      rw [Matrix.mul_apply] at h2
      simp only [if_true]
      rw [← Finset.sum_mul, ← map_sum, h2, Matrix.one_apply]
      by_cases hpr : p = r <;> simp [hpr]
    · rw [if_neg (by rintro h; exact hz (by cases h; rfl))]
      simp [hz]
  · refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun d _ => ?_
    rw [hrow, if_neg (by simp [hk]), zero_mul]

variable (T)

/-- Different ends of arcs have different places. -/
theorem place_injective : Function.Injective T.place := by
  obtain ⟨w, hw, -, hs⟩ := T.exists_isReducedWord
  have key : ∀ d, inSide d ≠ outSide d := by decide
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [place, if_true, if_false, Bool.false_eq_true,
    Prod.mk.injEq, (hs _).1, (hs _).2] at h
  · rw [h.1]
  · exact absurd (h.1 ▸ h.2) (key _)
  · exact absurd (h.1 ▸ h.2.symm) (key _)
  · rw [add_right_cancel h.1]

/-- An arc starts and ends on different sides of the square. -/
theorem startSide_ne_endSide (i : Fin (T.last + 1)) : T.startSide i ≠ T.endSide i := by
  obtain ⟨w, hw, -, hs⟩ := T.exists_isReducedWord
  have key : ∀ p q : ZMod 4, inSide p = outSide q → q = p + 2 := by decide
  rw [(hs i).1, (hs i).2]
  exact fun h => hw i (key _ _ h)

/-- A crossing is on two opposite sides of the square: those on which an arc starts or ends. -/
theorem exists_place_eq_iff (i : Fin (T.last + 1)) (a : Fin 4) :
    (∃ e, (i, a) = T.place e) ↔ sideIdem a = sideIdem (T.startSide i) := by
  obtain ⟨w, hw, -, hs⟩ := T.exists_isReducedWord
  have key : ∀ d a, sideIdem a = sideIdem (inSide d) ↔ a = inSide d ∨ a = outSide d := by decide
  rw [(hs i).1, key]
  constructor
  · rintro ⟨⟨j, _ | _⟩, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl (hs i).1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr (hs j).2
  · rintro (rfl | rfl)
    · exact ⟨(i, false), Prod.ext rfl (hs i).1.symm⟩
    · refine ⟨(i - 1, true), Prod.ext (sub_add_cancel i 1).symm ?_⟩
      have h := (hs (i - 1)).2
      rw [sub_add_cancel] at h
      exact h.symm

/-- Only marked points on the boundary of the square are joined by paths. -/
theorem matrix_eq_zero {u v : T.Crossing × Fin 4}
    (h : ¬ (sideIdem u.2 = sideIdem (T.startSide u.1.1) ∧
      sideIdem v.2 = sideIdem (T.startSide v.1.1))) : T.matrix u v = 0 := by
  rw [matrix, ← map_natCast (algebraMap (ZMod 2) (DualNumber (ZMod 2))), natCast_card_squarePath,
    Finset.sum_eq_zero, map_zero, zero_mul]
  intro e _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact h ⟨(T.exists_place_eq_iff _ _).1 ⟨_, h1⟩, (T.exists_place_eq_iff _ _).1 ⟨_, h2⟩⟩

/-- The entries of `U` times an idempotent. -/
theorem coe_U_mul_ι_apply (i : ZMod 2) (a c : Fin 4) :
    (ExtendedTorusAlgebra.U * ExtendedTorusAlgebra.ι i).1 a c =
      if a = c ∧ sideIdem a = i then (ε : DualNumber (ZMod 2)) else 0 := by
  have hU : ∀ b, ExtendedTorusAlgebra.U.1 a b = if a = b then (ε : DualNumber (ZMod 2)) else 0 :=
    fun b => by
      change TrivSqZeroExt.inr ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) a b) = _
      rw [Matrix.one_apply]
      split_ifs <;> rfl
  simp only [coe_extended_mul_apply, coe_extended_ι_apply, hU, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h1 h2 h3 h3 <;> simp_all

/-- The coefficients of the extended type D structure of the train track. -/
def coefficients : Matrix T.Crossing T.Crossing extendedTorusSubalgebra :=
  Matrix.of fun x y => ⟨Matrix.of fun a b => T.matrix (x, a) (y, b), by
    have h : ∀ a b : Fin 4, ¬ a < b → TrivSqZeroExt.fst (T.matrix (x, a) (y, b)) = 0 :=
      fun a b hab => by simp [matrix, hab]
    exact ⟨fun a b hab => h a b hab.not_gt, (h 0 0 (by decide)).trans (h 2 2 (by decide)).symm,
      (h 1 1 (by decide)).trans (h 3 3 (by decide)).symm⟩⟩

/-- The extended type D structure of the train track.

See more: hrw-bordered-floer-homology p.28 ; hrw-bordered-floer-homology p.29 -/
def extendedTypeD : ExtendedTypeD T.Crossing where
  idem x := sideIdem (T.startSide x.1)
  δ := T.coefficients
  idem_mul_δ_mul_idem x y := by
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    simp only [coe_extended_mul_apply, coe_extended_ι_apply, ite_and, ite_mul, mul_ite, one_mul,
      mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with h1 h2
    · rfl
    · exact (T.matrix_eq_zero fun h => h2 h.1).symm
    · exact (T.matrix_eq_zero fun h => h1 h.2).symm
  δ_mul_δ := by
    refine Matrix.ext fun x z => Subtype.ext (Matrix.ext fun a c => ?_)
    have hsq : (T.matrix * T.matrix) (x, a) (z, c) =
        if x = z ∧ a = c ∧ sideIdem a = sideIdem (T.startSide x.1) then ε else 0 := by
      by_cases ha : sideIdem a = sideIdem (T.startSide x.1)
      · obtain ⟨e, he⟩ := (T.exists_place_eq_iff _ _).2 ha
        rw [matrix_mul_matrix T.place_injective T.startSide_ne_endSide he]
        simp [ha]
      · rw [Matrix.mul_apply, Finset.sum_eq_zero fun v _ => by
          rw [T.matrix_eq_zero fun h => ha h.1, zero_mul], if_neg fun h => ha h.2.2]
    trans (T.matrix * T.matrix) (x, a) (z, c)
    · rw [Matrix.mul_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
        Fintype.sum_prod_type (f := fun v => T.matrix (x, a) v * T.matrix v (z, c))]
      exact Finset.sum_congr rfl fun y _ => coe_extended_mul_apply _ _ a c
    · rw [hsq, Matrix.diagonal_apply]
      split_ifs with h1 h2 h2
      · rw [coe_U_mul_ι_apply, if_pos h1.2]
      · exact absurd h1.1 h2
      · rw [coe_U_mul_ι_apply, if_neg fun h => h1 ⟨h2, h⟩]
      · rfl

end ParallelTrack

end BorderedFloer
