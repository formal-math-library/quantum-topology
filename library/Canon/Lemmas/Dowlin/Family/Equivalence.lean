/-
Equivalences of families of matrix factorisations.
-/
import Canon.Lemmas.Dowlin.Family.Contractible

/-!
# Equivalences of families

An equivalence of two families with the same square is a family of maps, commuting with the
matrices and with the intertwiners, whose cone is contractible.  Its cone is again a family
(`Dowlin.Family.Equivalence.coneFamily`), so every operation on families carries equivalences to
equivalences; when no block is left the constant terms give a homotopy equivalence.

## Main declarations

* `Dowlin.Family.Equivalence`, `Dowlin.Family.Equivalence.ofFamily`.
* `Dowlin.Family.Equivalence.evalAt`, `Dowlin.Family.Equivalence.cone`,
  `Dowlin.Family.Equivalence.pair`,
  `Dowlin.Family.Equivalence.negFamily`, `Dowlin.Family.Equivalence.twist`,
  `Dowlin.Family.Equivalence.trans`.
* `Dowlin.Family.Equivalence.homotopyEquivalence`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- An equivalence from `F` to `G`: intertwined chain maps with contractible cones. -/
structure Equivalence (F : Family R m ι) (G : Family R m ι') where
  /-- The map of a choice. -/
  map : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) R)
  omega_eq : G.omega = F.omega
  slope_eq : G.slope = F.slope
  comm : ∀ c, F.mat c * map c = map c * G.mat c
  intertwine : ∀ c i, diagonal (fun x => C (F.gauge i x)) *
      (map (update c i true)).map (substVar i 0) =
    (map (update c i false)).map (substVar i 0) * diagonal (fun y => C (G.gauge i y))
  contractible : ∀ c, ∃ h, fromBlocks (F.mat c) (map c) 0 (-G.mat c) * h +
    h * fromBlocks (F.mat c) (map c) 0 (-G.mat c) = 1

namespace Equivalence

variable {F : Family R m ι} {G : Family R m ι'} (E : Equivalence F G) (κ : R) (j : Fin m)

/-- The cone of an equivalence. -/
noncomputable def coneFamily : Family R m (ι ⊕ ι') where
  mat c := fromBlocks (F.mat c) (E.map c) 0 (-G.mat c)
  omega := F.omega
  slope := F.slope
  gauge i := Sum.elim (F.gauge i) (G.gauge i)
  sq c := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
      Matrix.mul_neg, E.comm, add_neg_cancel, F.sq, G.sq, E.omega_eq, E.slope_eq]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    rcases x with x | x <;> rcases y with y | y
    · simpa [diagonal_mul, mul_diagonal] using F.intertwine_apply i c x y
    · have h := congrFun (congrFun (E.intertwine c i) x) y
      simpa [diagonal_mul, mul_diagonal] using h
    · simp [diagonal_mul, mul_diagonal]
    · simpa [diagonal_mul, mul_diagonal] using G.intertwine_apply i c x y

/-- The cone of an equivalence is contractible. -/
theorem isContractible_coneFamily : E.coneFamily.IsContractible := E.contractible

/-- A contractible family in cone form is an equivalence between its two diagonal pieces. -/
noncomputable def ofFamily (K : Family R m (ι ⊕ ι')) (hK : K.IsContractible)
    (hω : G.omega = F.omega) (hs : G.slope = F.slope) (h₁₁ : ∀ c, (K.mat c).toBlocks₁₁ = F.mat c)
    (h₂₁ : ∀ c, (K.mat c).toBlocks₂₁ = 0) (h₂₂ : ∀ c, (K.mat c).toBlocks₂₂ = -G.mat c)
    (hg : ∀ i, K.gauge i = Sum.elim (F.gauge i) (G.gauge i)) : Equivalence F G where
  map c := (K.mat c).toBlocks₁₂
  omega_eq := hω
  slope_eq := hs
  comm c := by
    have h := K.sq c
    rw [← fromBlocks_toBlocks (K.mat c), h₁₁, h₂₁, h₂₂, fromBlocks_multiply, ← fromBlocks_one,
      fromBlocks_smul, smul_zero, fromBlocks_inj] at h
    simpa only [Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] using h.2.1
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    have h := K.intertwine_apply i c (Sum.inl x) (Sum.inr y)
    simp only [hg, Sum.elim_inl, Sum.elim_inr] at h
    simpa [diagonal_mul, mul_diagonal, toBlocks₁₂] using h
  contractible c := by
    obtain ⟨h, hh⟩ := hK c
    refine ⟨h, ?_⟩
    rwa [← h₁₁, ← h₂₁, ← h₂₂, fromBlocks_toBlocks]

/-- The values of the cone at a block. -/
theorem evalMat_coneFamily (c : Fin m → Bool) (b : Bool) :
    E.coneFamily.evalMat κ j c b = fromBlocks (F.evalMat κ j c b)
      ((E.map (update c j b)).map (substVar j (C (κ * F.slope j (!b))))) 0
      (-G.evalMat κ j c b) := by
  refine Matrix.ext fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Family.evalMat, coneFamily, E.slope_eq]

/-- The divided differences of the cone at a block. -/
theorem evalDiff_coneFamily (c : Fin m → Bool) (b : Bool) :
    E.coneFamily.evalDiff κ j c b = fromBlocks (F.evalDiff κ j c b)
      ((E.map (update c j b)).map fun p => substVar j (C (κ * F.slope j (!b))) (divDiff j p)) 0
      (-G.evalDiff κ j c b) := by
  have hneg : ∀ p : MvPolynomial (Fin m) R, divDiff j (-p) = -divDiff j p := fun p =>
    eq_of_X_mul_eq (j := j) (by rw [X_mul_divDiff, mul_neg, X_mul_divDiff, map_neg]; ring)
  refine Matrix.ext fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Family.evalDiff, coneFamily, E.slope_eq, hneg,
      divDiff_of_substVar_eq (map_zero (substVar j 0))]

/-- The map between the choices of the cone at a block. -/
theorem edgeMap_coneFamily (c : Fin m → Bool) :
    ∃ Φ, E.coneFamily.edgeMap κ j c =
      fromBlocks (F.edgeMap κ j c) Φ 0 (G.edgeMap κ j c) := by
  have hd : diagonal (fun x => (C (E.coneFamily.gauge j x) : MvPolynomial (Fin m) R)) =
      fromBlocks (diagonal fun x => C (F.gauge j x)) 0 0 (diagonal fun y => C (G.gauge j y)) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  rw [Family.edgeMap, E.evalDiff_coneFamily κ j c false, E.evalDiff_coneFamily κ j c true, hd]
  simp only [fromBlocks_multiply, fromBlocks_smul, fromBlocks_add, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_zero]
  exact ⟨_, rfl⟩

/-- **Evaluation at a choice carries equivalences to equivalences.** -/
noncomputable def evalAt (b : Bool) : Equivalence (F.evalAt κ j b) (G.evalAt κ j b) :=
  ofFamily (E.coneFamily.evalAt κ j b) (E.isContractible_coneFamily.evalAt κ j b)
    (by simp [Family.evalAt, E.omega_eq, E.slope_eq]) (by simp [Family.evalAt, E.slope_eq])
    (fun c => by simp [Family.evalAt, E.evalMat_coneFamily])
    (fun c => by simp [Family.evalAt, E.evalMat_coneFamily])
    (fun c => by simp [Family.evalAt, E.evalMat_coneFamily])
    (fun i => by
      funext x
      by_cases hi : i = j <;> cases x <;> simp [Family.evalAt, coneFamily, hi])

/-- The signs used to bring the target half of a doubled cone to the standard form. -/
def targetSign : (ι ⊕ ι) ⊕ (ι' ⊕ ι') → R :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => -1)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The signs square to one. -/
theorem targetSign_mul_self (x : (ι ⊕ ι) ⊕ (ι' ⊕ ι')) :
    (targetSign x : R) * targetSign x = 1 := by
  rcases x with x | x | x <;> simp [targetSign]

/-- **The cone at a block carries equivalences to equivalences.** -/
noncomputable def cone : Equivalence (F.cone κ j) (G.cone κ j) :=
  ofFamily
    (((E.coneFamily.cone κ j).reindex (Equiv.sumSumSumComm ι ι' ι ι')).twist targetSign
      targetSign_mul_self)
    (((E.isContractible_coneFamily.cone κ j).reindex _).twist _ _)
    (by simp [Family.cone, E.omega_eq, E.slope_eq]) (by simp [Family.cone, E.slope_eq])
    (fun c => by
      obtain ⟨Φ, hΦ⟩ := E.edgeMap_coneFamily κ j c
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.cone, toBlocks₁₁, targetSign, diagonal_mul,
          mul_diagonal, E.evalMat_coneFamily, hΦ])
    (fun c => by
      obtain ⟨Φ, hΦ⟩ := E.edgeMap_coneFamily κ j c
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.cone, toBlocks₂₁, targetSign, diagonal_mul,
          mul_diagonal, E.evalMat_coneFamily, hΦ])
    (fun c => by
      obtain ⟨Φ, hΦ⟩ := E.edgeMap_coneFamily κ j c
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.cone, toBlocks₂₂, targetSign, diagonal_mul,
          mul_diagonal, E.evalMat_coneFamily, hΦ])
    (fun i => by
      funext x
      by_cases hi : i = j <;> rcases x with (x | x) | (x | x) <;>
        simp [Family.twist, Family.reindex, Family.cone, coneFamily, hi])

/-- **Extension by a pair carries equivalences to equivalences.** -/
noncomputable def pair (f g : R) : Equivalence (F.pair f g) (G.pair f g) :=
  ofFamily
    (((E.coneFamily.pair f g).reindex (Equiv.sumSumSumComm ι ι' ι ι')).twist targetSign
      targetSign_mul_self)
    (((E.isContractible_coneFamily.pair f g).reindex _).twist _ _)
    (by simp [Family.pair, E.omega_eq]) (by simp [Family.pair, E.slope_eq])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.pair, coneFamily, toBlocks₁₁, targetSign,
          diagonal_mul, mul_diagonal, Matrix.one_apply])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.pair, coneFamily, toBlocks₂₁, targetSign,
          diagonal_mul, mul_diagonal])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;>
        simp [Family.twist, Family.reindex, Family.pair, coneFamily, toBlocks₂₂, targetSign,
          diagonal_mul, mul_diagonal, Matrix.one_apply,
          apply_ite (fun p : MvPolynomial (Fin m) R => -p)])
    (fun i => by
      funext x
      rcases x with (x | x) | (x | x) <;>
        simp [Family.twist, Family.reindex, Family.pair, coneFamily])

/-- **Negation carries equivalences to equivalences.** -/
noncomputable def negFamily : Equivalence F.negFamily G.negFamily :=
  ofFamily (E.coneFamily.negFamily.twist (Sum.elim (fun _ => 1) fun _ => -1) fun x => by
      cases x <;> simp)
    (E.isContractible_coneFamily.negFamily.twist _ _)
    (by simp [Family.negFamily, E.omega_eq]) (by simp [Family.negFamily, E.slope_eq])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, Family.negFamily, coneFamily, toBlocks₁₁, diagonal_mul, mul_diagonal])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, Family.negFamily, coneFamily, toBlocks₂₁, diagonal_mul, mul_diagonal])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, Family.negFamily, coneFamily, toBlocks₂₂, diagonal_mul, mul_diagonal])
    (fun _ => rfl)

/-- **A change of signs of the bases carries equivalences to equivalences.** -/
noncomputable def twist (u : ι → R) (hu : ∀ x, u x * u x = 1) (u' : ι' → R)
    (hu' : ∀ x, u' x * u' x = 1) : Equivalence (F.twist u hu) (G.twist u' hu') :=
  ofFamily (E.coneFamily.twist (Sum.elim u u') fun x => by cases x <;> simp [hu, hu'])
    (E.isContractible_coneFamily.twist _ _)
    (by simp [Family.twist, E.omega_eq]) (by simp [Family.twist, E.slope_eq])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, coneFamily, toBlocks₁₁, diagonal_mul, mul_diagonal])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, coneFamily, toBlocks₂₁, diagonal_mul, mul_diagonal])
    (fun c => by
      refine Matrix.ext fun x y => ?_
      simp [Family.twist, coneFamily, toBlocks₂₂, diagonal_mul, mul_diagonal])
    (fun _ => rfl)

/-- **The composite of two equivalences is an equivalence.** -/
noncomputable def trans {ι'' : Type} [Fintype ι''] [DecidableEq ι''] {H : Family R m ι''}
    (E' : Equivalence G H) : Equivalence F H where
  map c := E.map c * E'.map c
  omega_eq := E'.omega_eq.trans E.omega_eq
  slope_eq := E'.slope_eq.trans E.slope_eq
  comm c := by rw [← Matrix.mul_assoc, E.comm, Matrix.mul_assoc, E'.comm, Matrix.mul_assoc]
  intertwine c i := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, E.intertwine, Matrix.mul_assoc,
      E'.intertwine, Matrix.mul_assoc]
  contractible c := by
    set A := F.mat c
    set B := G.mat c
    set D := H.mat c
    set P := E.map c
    set Q := E'.map c
    have hP : A * P = P * B := E.comm c
    have hQ : B * Q = Q * D := E'.comm c
    have hPQ : A * (P * Q) = P * Q * D := by
      rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, hQ, Matrix.mul_assoc]
    obtain ⟨g, hg⟩ := E.contractible c
    obtain ⟨g', hg'⟩ := E'.contractible c
    rw [← fromBlocks_toBlocks g, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      ← fromBlocks_one, fromBlocks_inj] at hg
    rw [← fromBlocks_toBlocks g', fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      ← fromBlocks_one, fromBlocks_inj] at hg'
    obtain ⟨k₁, -, k₂, k₃⟩ := hg
    obtain ⟨l₁, -, l₂, l₃⟩ := hg'
    set a := g.toBlocks₁₁
    set p := g.toBlocks₂₁
    set e := g.toBlocks₂₂
    set a' := g'.toBlocks₁₁
    set q := g'.toBlocks₂₁
    set e' := g'.toBlocks₂₂
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.neg_mul,
      Matrix.mul_neg] at k₁ k₂ k₃ l₁ l₂ l₃
    have hp : B * p = p * A := neg_add_eq_zero.1 k₂
    have hq : D * q = q * B := neg_add_eq_zero.1 l₂
    have h₁ : A * (a + P * a' * p) + (a + P * a' * p) * A + P * Q * (q * p) = 1 := by
      calc _ = A * a + a * A + P * (B * a' + Q * q + a' * B) * p := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← hp]
            rw [← Matrix.mul_assoc A P, hP]
            simp only [Matrix.mul_assoc]
            abel
        _ = _ := by rw [l₁, Matrix.mul_one, ← k₁]; abel
    have h₂ : -(D * (e' + q * e * Q)) + q * p * (P * Q) - (e' + q * e * Q) * D = 1 := by
      calc _ = -(D * e') - e' * D + q * (-(B * e) + (p * P + -(e * B))) * Q := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc, ← hQ]
            rw [← Matrix.mul_assoc D q, hq]
            simp only [Matrix.mul_assoc]
            abel
        _ = _ := by rw [k₃, Matrix.mul_one, ← l₃]; abel
    refine exists_homotopy_of_sq_zero (w := (C F.omega + ∑ i, X i * C (F.slope i (c i))) • 1)
      (H := fromBlocks (a + P * a' * p) 0 (q * p) (e' + q * e * Q))
      (N := fromBlocks 0 (P * Q * (e' + q * e * Q) + (a + P * a' * p) * (P * Q)) 0 0) ?_
      (fun M => (Commute.one_left M).smul_left _) ?_ (by simp [fromBlocks_multiply])
    · rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg, hPQ, add_neg_cancel]
      rw [show A * A = _ from F.sq c, show D * D = _ from H.sq c, E'.omega_eq, E'.slope_eq,
        E.omega_eq, E.slope_eq, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
    · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one,
        fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
        Matrix.neg_mul, ← h₁, ← h₂]
      congr 1
      · abel
      · abel
      · rw [← Matrix.mul_assoc D q, hq, Matrix.mul_assoc, hp, Matrix.mul_assoc]
        abel
      · abel

/-- **An equivalence gives a homotopy equivalence at the constant terms.** -/
noncomputable def homotopyEquivalence (c : Fin m → Bool) :
    LinearMap.HomotopyEquivalence (Matrix.vecMulLinear ((F.mat c).map constantCoeff))
      (Matrix.vecMulLinear ((G.mat c).map constantCoeff)) :=
  homotopyEquivalenceOfContractible _ ((E.map c).map constantCoeff) _
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, E.comm c])
    ((E.contractible c).choose.map constantCoeff)
    (by
      have h := congrArg (fun A : Matrix (ι ⊕ ι') (ι ⊕ ι') (MvPolynomial (Fin m) R) =>
        A.map constantCoeff) (E.contractible c).choose_spec
      simp only [Matrix.map_add _ (map_add _), Matrix.map_mul,
        Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_map] at h
      convert h using 4 <;> ext x y <;> simp)

end Equivalence

/-- Renaming the index type is an equivalence. -/
noncomputable def equivalenceReindex (F : Family R m ι) (e : ι ≃ ι') :
    Equivalence F (F.reindex e) where
  map _ := (1 : Matrix ι ι (MvPolynomial (Fin m) R)).submatrix (Equiv.refl ι) e.symm
  omega_eq := rfl
  slope_eq := rfl
  comm c := by
    show F.mat c * _ = _ * (F.mat c).submatrix e.symm e.symm
    rw [mul_submatrix_one, submatrix_mul_equiv, Matrix.one_mul]
    rfl
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    rcases eq_or_ne x (e.symm y) with rfl | h
    · simp [diagonal_mul, mul_diagonal, Family.reindex, mul_comm]
    · simp [diagonal_mul, mul_diagonal, h]
  contractible c := by
    refine ⟨fromBlocks 0 0
      ((1 : Matrix ι ι (MvPolynomial (Fin m) R)).submatrix e.symm (Equiv.refl ι)) 0, ?_⟩
    show fromBlocks (F.mat c) _ 0 (-(F.mat c).submatrix e.symm e.symm) * _ +
      _ * fromBlocks (F.mat c) _ 0 (-(F.mat c).submatrix e.symm e.symm) = 1
    simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, Matrix.one_mul,
      Matrix.mul_one, one_submatrix_mul, submatrix_one_equiv, submatrix_one_equiv]
    show fromBlocks 1 0 (-(F.mat c).submatrix e.symm id + (F.mat c).submatrix e.symm id) 1 = 1
    rw [neg_add_cancel, fromBlocks_one]

end Family

end Dowlin
