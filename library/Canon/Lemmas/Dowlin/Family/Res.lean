/-
The resolution of a family of matrix factorisations at one block.
-/
import Canon.Lemmas.Dowlin.Family.Basic

/-!
# Resolution at a block

`Dowlin.Family.res` replaces a block `j` of a family, whose crossing is the choice `s`, by three
slots.  For `s = false` they are `t₀, t₁, f` with matrix `[[d_t, 1, 0], [0, -d_t, 0], [0, F, d_f]]`,
for `s = true` they are `f₀, t, f₁` with `[[-d_f, F, 1], [0, d_t, 0], [0, 0, d_f]]`; here `d_f`,
`d_t` are the values at the choices `false`, `true` and `F` is `Dowlin.Family.edgeMap`.  The slot
of height one, `t₁, f` or `f₁`, spans a subcomplex.

## Main declarations

* `Dowlin.Family.slotMatrix`, `Dowlin.Family.res`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (j : Fin m) (c : Fin m → Bool)

/-- The diagonal matrix `g` intertwines `B` and `A`. -/
def Intertwines {S : Type*} [CommRing S] (g : ι → S) (A B : Matrix ι ι S) : Prop :=
  diagonal g * B = A * diagonal g

namespace Intertwines

variable {S : Type*} [CommRing S] {g : ι → S} {A A' B B' : Matrix ι ι S}

theorem add (h : Intertwines g A B) (h' : Intertwines g A' B') :
    Intertwines g (A + A') (B + B') := by
  rw [Intertwines, mul_add, add_mul, h, h']

theorem mul (h : Intertwines g A B) (h' : Intertwines g A' B') :
    Intertwines g (A * A') (B * B') := by
  rw [Intertwines, ← mul_assoc, h, mul_assoc, h', mul_assoc]

theorem smul (h : Intertwines g A B) (a : S) : Intertwines g (a • A) (a • B) := by
  rw [Intertwines, mul_smul_comm, smul_mul_assoc, h]

theorem neg (h : Intertwines g A B) : Intertwines g (-A) (-B) := by
  rw [Intertwines, mul_neg, neg_mul, h]

theorem zero : Intertwines g (0 : Matrix ι ι S) 0 := by
  rw [Intertwines, mul_zero, zero_mul]

theorem one : Intertwines g (1 : Matrix ι ι S) 1 := by
  rw [Intertwines, mul_one, one_mul]

theorem diagonal (d : ι → S) : Intertwines g (Matrix.diagonal d) (Matrix.diagonal d) := by
  rw [Intertwines, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg _ (funext fun x => mul_comm _ _)

end Intertwines

/-- The entries of the intertwining property of a family. -/
theorem intertwine_apply (x y : ι) :
    C (F.gauge j x) * substVar j 0 (F.mat (update c j true) x y) =
      substVar j 0 (F.mat (update c j false) x y) * C (F.gauge j y) := by
  have h := congrFun (congrFun (F.intertwine c j) x) y
  simpa [diagonal_mul, mul_diagonal] using h

/-- At another block the values still intertwine. -/
theorem intertwines_evalMat {i : Fin m} (hi : i ≠ j) (b : Bool) :
    Intertwines (fun x => C (F.gauge i x)) ((F.evalMat κ j (update c i false) b).map (substVar i 0))
      ((F.evalMat κ j (update c i true) b).map (substVar i 0)) := by
  refine Matrix.ext fun x y => ?_
  have h := congrArg (substVar j (C (κ * F.slope j (!b)))) (F.intertwine_apply i (update c j b) x y)
  have hc := fun p => substVar_comm hi 0 (κ * F.slope j (!b)) p
  simp only [map_zero] at hc
  simp only [map_mul (substVar j _), substVar_C] at h
  simp only [evalMat, diagonal_mul, mul_diagonal, Matrix.map_apply, hc, update_comm hi]
  exact h

/-- At another block the divided differences still intertwine. -/
theorem intertwines_evalDiff {i : Fin m} (hi : i ≠ j) (b : Bool) :
    Intertwines (fun x => C (F.gauge i x))
      ((F.evalDiff κ j (update c i false) b).map (substVar i 0))
      ((F.evalDiff κ j (update c i true) b).map (substVar i 0)) := by
  refine Matrix.ext fun x y => ?_
  have h := congrArg (fun p => substVar j (C (κ * F.slope j (!b))) (divDiff j p))
    (F.intertwine_apply i (update c j b) x y)
  have hc := fun p => substVar_comm hi 0 (κ * F.slope j (!b)) p
  simp only [map_zero] at hc
  simp only [evalDiff, diagonal_mul, mul_diagonal, Matrix.map_apply, hc, substVar_divDiff hi,
    update_comm hi]
  rw [mul_comm _ (C (F.gauge i y))]
  simp only [mul_comm _ (C (F.gauge i y)), divDiff_C_mul, map_mul (substVar j _),
    substVar_C] at h
  exact h

omit [Fintype ι] in
/-- The substitution at another block fixes a diagonal of constants. -/
theorem map_substVar_diagonal (i : Fin m) (g : ι → R) :
    (diagonal fun x => (C (g x) : MvPolynomial (Fin m) R)).map (substVar i 0) =
      diagonal fun x => C (g x) := by
  rw [diagonal_map (map_zero _)]
  simp

/-- At another block the maps between the two choices still intertwine. -/
theorem intertwines_edgeMap {i : Fin m} (hi : i ≠ j) :
    Intertwines (fun x => C (F.gauge i x)) ((F.edgeMap κ j (update c i false)).map (substVar i 0))
      ((F.edgeMap κ j (update c i true)).map (substVar i 0)) := by
  simp only [edgeMap, Matrix.map_add _ (map_add _), map_smul_matrix, Matrix.map_mul,
    map_substVar_diagonal, substVar_C]
  exact (Intertwines.diagonal _).add
    ((((F.intertwines_evalDiff κ j c hi false).mul (Intertwines.diagonal _)).mul
      (F.intertwines_evalDiff κ j c hi true)).smul _)

/-- The values at the block `j` do not see its choice. -/
theorem evalMat_update (b b' : Bool) : F.evalMat κ j (update c j b') b = F.evalMat κ j c b := by
  rw [evalMat, evalMat, update_idem]

/-- The map between the choices at `j` does not see its choice. -/
theorem edgeMap_update (b : Bool) : F.edgeMap κ j (update c j b) = F.edgeMap κ j c := by
  simp only [edgeMap, evalDiff, update_idem]

/-- The blocks of the resolution of the crossing `s` at `j`. -/
noncomputable def slotMatrix (s : Bool) :
    Matrix (Fin 3) (Fin 3) (Matrix ι ι (MvPolynomial (Fin m) R)) :=
  if s then
    !![-F.evalMat κ j c false, F.edgeMap κ j c, 1; 0, F.evalMat κ j c true, 0;
      0, 0, F.evalMat κ j c false]
  else
    !![F.evalMat κ j c true, 1, 0; 0, -F.evalMat κ j c true, 0;
      0, F.edgeMap κ j c, F.evalMat κ j c false]

/-- The blocks of the resolution square to the scalar. -/
theorem slotMatrix_mul_self (s : Bool) : F.slotMatrix κ j c s * F.slotMatrix κ j c s =
    Matrix.diagonal fun _ =>
      (F.potentialExcept j c + C (κ * F.slope j true * F.slope j false)) •
        (1 : Matrix ι ι (MvPolynomial (Fin m) R)) := by
  refine Matrix.ext fun a b => ?_
  have h := F.evalMat_mul_edgeMap κ j c
  have ht := F.evalMat_mul_self κ j c true
  have hf := F.evalMat_mul_self κ j c false
  cases s <;> fin_cases a <;> fin_cases b <;>
    simp [slotMatrix, Matrix.mul_apply, Fin.sum_univ_three, ht, hf, h]

/-- **The resolution of the crossing `s` at the block `j`**: a family in the other blocks, on
three copies of the index type. -/
noncomputable def res (s : Bool) : Family R m (Fin 3 × ι) where
  mat c := Matrix.compRingEquiv (Fin 3) ι _ (F.slotMatrix κ j c s)
  omega := F.omega + κ * F.slope j true * F.slope j false
  slope := update F.slope j 0
  gauge i := if i = j then fun _ => 1 else fun x => F.gauge i x.2
  sq c := by
    rw [← map_mul, slotMatrix_mul_self]
    have hpot : F.potentialExcept j c + C (κ * F.slope j true * F.slope j false) =
        C (F.omega + κ * F.slope j true * F.slope j false) +
          ∑ i, X i * C (update F.slope j 0 i (c i)) := by
      rw [potentialExcept, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self, C_add,
        Finset.sum_congr rfl (s₂ := Finset.univ.erase j)
          (f := fun i => X i * C (update F.slope j 0 i (c i)))
          (g := fun i => X i * C (F.slope i (c i)))
          fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
      simp only [Pi.zero_apply, map_zero, mul_zero, zero_add]
      ring
    rw [hpot]
    refine Matrix.ext fun x y => ?_
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    by_cases hab : a = b
    · subst hab
      simp [Matrix.one_apply]
    · simp [hab]
  intertwine c i := by
    by_cases hi : i = j
    · subst hi
      simp [slotMatrix, evalMat_update, edgeMap_update]
    · simp only [if_neg hi]
      have key : ∀ a b, Intertwines (fun x => C (F.gauge i x))
          ((F.slotMatrix κ j (update c i false) s a b).map (substVar i 0))
          ((F.slotMatrix κ j (update c i true) s a b).map (substVar i 0)) := by
        have he := fun b => F.intertwines_evalMat κ j c hi b
        have hF := F.intertwines_edgeMap κ j c hi
        have hn : ∀ M : Matrix ι ι (MvPolynomial (Fin m) R),
            (-M).map (substVar i 0) = -M.map (substVar i 0) := fun M =>
          Matrix.ext fun _ _ => map_neg (substVar i 0) _
        intro a b
        cases s <;> fin_cases a <;> fin_cases b <;>
          simp [slotMatrix, hn, he, hF, Intertwines.zero,
            Intertwines.one, Intertwines.neg]
      refine Matrix.ext fun x y => ?_
      obtain ⟨a, x⟩ := x
      obtain ⟨b, y⟩ := y
      have h := congrFun (congrFun (key a b) x) y
      simpa [diagonal_mul, mul_diagonal] using h

end Family

end Dowlin
