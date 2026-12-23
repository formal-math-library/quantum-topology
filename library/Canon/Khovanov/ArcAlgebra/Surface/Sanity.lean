import Canon.Khovanov.ArcAlgebra.Surface
import Canon.Khovanov.Basic

/-!
# Tests for Khovanov's TQFT on surfaces

The maps of the elementary surfaces are the operations of the algebra `A`, closed surfaces have
the values `0`, `2`, `0`, the handle multiplies by `2 X`, cylinders give the identity and gluing
elementary surfaces composes their maps.
-/

namespace KhovanovArc.SurfaceSanity

/-- The pair of pants from two circles to one is the multiplication of `A`. -/
theorem merge_eq_mulCoeff : ∀ a b c : Bool,
    surfaceMap (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => 0)
        (Pi.single (fun i => if i then b else a) 1) (fun _ => c) =
      KhovanovB.mulCoeff a b c := by
  intro a b c
  simp only [surfaceMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  revert a b c
  decide

/-- The pair of pants from one circle to two is the comultiplication of `A`. -/
theorem split_eq_comulCoeff : ∀ a b c : Bool,
    surfaceMap (fun _ : Unit => ()) (fun _ : Bool => ()) (fun _ => 0)
        (Pi.single (fun _ => a) 1) (fun i => if i then c else b) =
      KhovanovB.comulCoeff a b c := by
  intro a b c
  simp only [surfaceMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  revert a b c
  decide

/-- A basis vector goes to its row of coefficients. -/
theorem surfaceMap_single {C C' K : Type*} [Fintype C] [Fintype C'] [DecidableEq C] [Fintype K]
    [DecidableEq K] (ι : C → K) (ο : C' → K) (g : K → ℕ) (l : C → Bool) (l' : C' → Bool) :
    surfaceMap ι ο g (Pi.single l 1) l' = surfaceCoeff ι ο g l l' := by
  simp [surfaceMap]

/-- A disc without incoming circle gives the unit `1`, a disc without outgoing circle the trace
`ε 1 = 0`, `ε X = 1`. -/
theorem unit_and_counit :
    (∀ c : Bool, surfaceMap (fun i : Empty => i.elim) (fun _ : Unit => ()) (fun _ => 0)
        (Pi.single (fun i => i.elim) 1) (fun _ => c) = if c then 0 else 1) ∧
      ∀ a : Bool, surfaceMap (fun _ : Unit => ()) (fun i : Empty => i.elim) (fun _ => 0)
        (Pi.single (fun _ => a) 1) (fun i => i.elim) = if a then 1 else 0 := by
  simp only [surfaceMap_single]
  decide

/-- The sphere has the value `0`, the torus `2` and the surface of genus two `0`; two tori have
the value `4`. -/
theorem closed_surfaces :
    surfaceMap (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun _ : Unit => 0)
          (Pi.single (fun i => i.elim) 1) (fun i => i.elim) = 0 ∧
      surfaceMap (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun _ : Unit => 1)
          (Pi.single (fun i => i.elim) 1) (fun i => i.elim) = 2 ∧
      surfaceMap (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun _ : Unit => 2)
          (Pi.single (fun i => i.elim) 1) (fun i => i.elim) = 0 ∧
      surfaceMap (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun _ : Bool => 1)
          (Pi.single (fun i => i.elim) 1) (fun i => i.elim) = 4 := by
  simp only [surfaceMap_single]
  decide

/-- The handle, one circle to one circle with genus one, multiplies by `2 X`; two handles kill
everything. -/
theorem handle : ∀ a c : Bool,
    surfaceMap (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => 1) (Pi.single (fun _ => a) 1)
        (fun _ => c) = (if a = false ∧ c = true then 2 else 0) ∧
      surfaceMap (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => 2) (Pi.single (fun _ => a) 1)
        (fun _ => c) = 0 := by
  simp only [surfaceMap_single]
  decide

/-- Cylinders give the identity. -/
theorem cylinders {C : Type*} [Fintype C] [DecidableEq C] (x : (C → Bool) → ℤ) :
    surfaceMap (id : C → C) id (fun _ => 0) x = x := by
  have h : ∀ l l' : C → Bool,
      surfaceCoeff (id : C → C) id (fun _ => 0) l l' = if l = l' then 1 else 0 := by
    intro l l'
    have e : ∀ k, pieceValue 0
        ((Finset.univ.filter fun x => id x = k ∧ l x = true).card +
          (Finset.univ.filter fun x => id x = k ∧ l' x = false).card) =
        if l k = l' k then 1 else 0 := by
      intro k
      have f : ∀ (f : C → Bool) (v : Bool), (Finset.univ.filter fun x => id x = k ∧ f x = v).card =
          if f k = v then 1 else 0 := by
        intro f v
        by_cases hv : f k = v
        · rw [if_pos hv, Finset.card_eq_one]
          exact ⟨k, by ext x; simp +contextual [hv]⟩
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro x - ⟨rfl, hx⟩
          exact hv hx
      rw [f, f]
      cases l k <;> cases l' k <;> rfl
    simp only [surfaceCoeff, e]
    by_cases hl : l = l'
    · subst hl; simp
    · rw [if_neg hl]
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hl
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  funext l'
  simp [surfaceMap, Matrix.vecMul, dotProduct, h]

/-- A disjoint union multiplies the maps: a pair of pants beside a cylinder. -/
theorem disjoint_union : ∀ a b d c e : Bool,
    surfaceMap (fun i : Fin 3 => decide (i = 2)) (fun i : Fin 2 => decide (i = 1)) (fun _ => 0)
        (Pi.single ![a, b, d] 1) ![c, e] =
      KhovanovB.mulCoeff a b c * if d = e then 1 else 0 := by
  simp only [surfaceMap_single]
  decide

/-- Gluing a splitting to a merging gives the handle. -/
theorem split_merge : ∀ a c : Bool,
    surfaceMap (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => 0)
        (surfaceMap (fun _ : Unit => ()) (fun _ : Bool => ()) (fun _ => 0)
          (Pi.single (fun _ => a) 1)) (fun _ => c) =
      surfaceMap (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => 1) (Pi.single (fun _ => a) 1)
        (fun _ => c) := by
  simp only [surfaceMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.vecMul,
    dotProduct]
  decide +kernel

/-- The Frobenius law: a merging followed by a splitting is the sphere with four holes. -/
theorem merge_split : ∀ l l' : Bool → Bool,
    surfaceMap (fun _ : Unit => ()) (fun _ : Bool => ()) (fun _ => 0)
        (surfaceMap (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => 0) (Pi.single l 1)) l' =
      surfaceMap (fun _ : Bool => ()) (fun _ : Bool => ()) (fun _ => 0) (Pi.single l 1) l' := by
  simp only [surfaceMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.vecMul,
    dotProduct]
  decide +kernel

/-- A disc glued to one leg of a pair of pants leaves a cylinder. -/
theorem unit_merge : ∀ a c : Bool,
    surfaceMap (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => 0)
        (surfaceMap (fun _ : Unit => false) (id : Bool → Bool) (fun _ => 0)
          (Pi.single (fun _ => a) 1)) (fun _ => c) = if a = c then 1 else 0 := by
  simp only [surfaceMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.vecMul,
    dotProduct]
  decide +kernel

/-- The degree of a labelling: the number of `X` minus the number of `1`. -/
def labelDegree {C : Type*} [Fintype C] (l : C → Bool) : ℤ :=
  ∑ x, if l x then 1 else -1

/-- The map of a surface has degree minus its Euler characteristic, which is the sum over the
components of twice the genus minus two, plus the number of boundary circles. -/
theorem degree_eq_neg_euler {C C' K : Type*} [Fintype C] [Fintype C'] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ι : C → K) (ο : C' → K) (g : K → ℕ) (l : C → Bool)
    (l' : C' → Bool) (h : surfaceMap ι ο g (Pi.single l 1) l' ≠ 0) :
    labelDegree l' =
      labelDegree l + ∑ k, (2 * (g k : ℤ) - 2) + Fintype.card C + Fintype.card C' := by
  rw [surfaceMap_single, surfaceCoeff, Finset.prod_ne_zero_iff] at h
  have e : ∀ k, (g k : ℤ) + ((Finset.univ.filter fun x => ι x = k ∧ l x = true).card +
      (Finset.univ.filter fun y => ο y = k ∧ l' y = false).card : ℕ) = 1 := by
    intro k
    have hk := h k (Finset.mem_univ k)
    simp only [pieceValue, ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨hk, -⟩ := hk
    exact_mod_cast hk
  have hι : ∑ k, (((Finset.univ.filter fun x => ι x = k ∧ l x = true).card : ℕ) : ℤ) =
      ∑ x, if l x then 1 else 0 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by cases l x <;> simp
  have hο : ∑ k, (((Finset.univ.filter fun y => ο y = k ∧ l' y = false).card : ℕ) : ℤ) =
      ∑ y, if l' y then 0 else 1 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by cases l' y <;> simp
  have hd : labelDegree l = 2 * (∑ x, if l x then (1 : ℤ) else 0) - Fintype.card C := by
    rw [labelDegree, Finset.mul_sum, Fintype.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases l x <;> simp
  have hd' : labelDegree l' = Fintype.card C' - 2 * (∑ y, if l' y then (0 : ℤ) else 1) := by
    rw [labelDegree, Finset.mul_sum, Fintype.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by cases l' y <;> simp
  have hs := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset K)) => e k
  simp only [Nat.cast_add, Finset.sum_add_distrib, hι, hο] at hs
  rw [hd, hd', Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs ⊢
  omega

/-- The genus from the saddles: pants and their reverse have genus `0`, two saddles on one circle
give a handle, two saddles between two and two circles genus `0`, no saddles and no boundary a
sphere. -/
theorem genus_values :
    genusOfSaddles (fun _ : Bool => ()) (fun _ : Unit => ()) (fun _ => 1) () = 0 ∧
      genusOfSaddles (fun _ : Unit => ()) (fun _ : Bool => ()) (fun _ => 1) () = 0 ∧
      genusOfSaddles (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => 2) () = 1 ∧
      genusOfSaddles (fun _ : Bool => ()) (fun _ : Bool => ()) (fun _ => 2) () = 0 ∧
      genusOfSaddles (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => 0) () = 0 := by
  decide

end KhovanovArc.SurfaceSanity
