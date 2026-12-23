import Canon.AlgebraicTopology.Spectrum.Orthogonal.Inverted

/-!
# Bijections of coordinates on the levels of an orthogonal ring spectrum

A bijection `Fin n ≃ Fin k` moves the points of level `n` of an orthogonal ring spectrum to level
`k`. Products of moved points are moved products, and products are associative up to such a move.

## Main definitions

* `ComplementaryLemmas.permute`: the move of the levels by a bijection of coordinates.
* `ComplementaryLemmas.IsCentralPoint`: the points that commute with all points, up to a move.
-/

open Equiv.Perm

namespace ComplementaryLemmas

/-- The matrix of a product of permutations. -/
theorem permOrthogonal_mul {n : ℕ} (γ δ : Equiv.Perm (Fin n)) :
    permOrthogonal (γ * δ) = permOrthogonal γ * permOrthogonal δ :=
  Subtype.ext (map_mul (Matrix.permMatrixHom (R := ℝ)) γ δ)

/-- The matrix of the identity permutation. -/
theorem permOrthogonal_one {n : ℕ} : permOrthogonal (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext (map_one (Matrix.permMatrixHom (R := ℝ)))

/-- The first `n` and the last `m` of `k = n + m` letters. -/
def joinEquiv {n m k : ℕ} (h : n + m = k) : Fin n ⊕ Fin m ≃ Fin k :=
  finSumFinEquiv.trans (finCongr h)

/-- The matrix of a permutation of two blocks is a block sum. -/
theorem permOrthogonal_blocks {n m k : ℕ} (h : n + m = k) (γ : Equiv.Perm (Fin n))
    (δ : Equiv.Perm (Fin m)) :
    (permOrthogonal ((joinEquiv h).permCongr (γ.sumCongr δ)) : Matrix (Fin k) (Fin k) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks (permOrthogonal γ).1 0 0 (permOrthogonal δ).1) := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  cases i <;> cases j <;> simp [permOrthogonal, joinEquiv, Equiv.permCongr_def,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right, Equiv.Perm.inv_def]

variable (A : OrthogonalRingSpectrum.{0})

/-- A bijection of coordinates moves the points of a level. -/
def permute {n k : ℕ} (e : Fin n ≃ Fin k) (x : A.X n) : A.X k :=
  A.act k (permOrthogonal ((finCongr (Fin.equiv_iff_eq.1 ⟨e⟩)).symm.trans e))
    (cast (congrArg A.X (Fin.equiv_iff_eq.1 ⟨e⟩)) x)

variable {A} {n m k l : ℕ}

/-- A permutation of the coordinates acts by its matrix. -/
theorem permute_perm (γ : Equiv.Perm (Fin n)) (x : A.X n) :
    permute A γ x = A.act n (permOrthogonal γ) x := rfl

/-- The moves compose. -/
theorem permute_permute (e : Fin n ≃ Fin m) (f : Fin m ≃ Fin k) (x : A.X n) :
    permute A f (permute A e x) = permute A (e.trans f) x := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨f⟩
  rw [permute_perm, permute_perm, ← A.act_mul, ← permOrthogonal_mul]
  rfl

/-- The identity moves nothing. -/
theorem permute_refl (x : A.X n) : permute A (Equiv.refl _) x = x := by
  refine (permute_perm 1 x).trans ?_
  rw [permOrthogonal_one, A.act_one]

/-- The moves preserve the base points. -/
theorem permute_base (e : Fin n ≃ Fin k) : permute A e (A.base n) = A.base k := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact A.act_base _ _

/-- The moves are continuous. -/
theorem continuous_permute (e : Fin n ≃ Fin k) : Continuous (permute A e) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact (A.continuous_act n).comp (continuous_const.prodMk continuous_id)

/-- The bijections of two blocks of coordinates as one bijection. -/
def sumFin {n' m' : ℕ} (e : Fin n ≃ Fin n') (f : Fin m ≃ Fin m') : Fin (n + m) ≃ Fin (n' + m') :=
  finSumFinEquiv.symm.trans ((e.sumCongr f).trans finSumFinEquiv)

/-- The product of two points. -/
def mulPoint (x : A.X n) (y : A.X m) : A.X (n + m) := A.μ n m (n + m) rfl x y

/-- The product with values in another level of the same number. -/
theorem μ_eq_permute (h : n + m = k) (x : A.X n) (y : A.X m) :
    A.μ n m k h x y = permute A (finCongr h) (mulPoint x y) := by
  subst h
  exact (permute_refl _).symm

/-- The product of moved points. -/
theorem mulPoint_permute {n' m' : ℕ} (e : Fin n ≃ Fin n') (f : Fin m ≃ Fin m') (x : A.X n)
    (y : A.X m) :
    mulPoint (permute A e x) (permute A f y) = permute A (sumFin e f) (mulPoint x y) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨f⟩
  exact A.μ_equivariant n m (n + m) rfl _ _ _ (permOrthogonal_blocks rfl e f) x y

/-- The identification of the two bracketings of a sum of three numbers. -/
def assocFin (n m k : ℕ) : Fin (n + (m + k)) ≃ Fin (n + m + k) :=
  finCongr (Nat.add_assoc n m k).symm

section

variable (i : Fin n) (j : Fin m) (o : Fin k)

/-- The first summand under the identification of the bracketings. -/
@[simp]
theorem assocFin_left : assocFin n m k (Fin.castAdd _ i) = Fin.castAdd _ (Fin.castAdd _ i) := rfl

/-- The second summand under the identification of the bracketings. -/
@[simp]
theorem assocFin_middle :
    assocFin n m k (Fin.natAdd _ (Fin.castAdd _ j)) = Fin.castAdd _ (Fin.natAdd _ j) := rfl

/-- The third summand under the identification of the bracketings. -/
@[simp]
theorem assocFin_right : assocFin n m k (Fin.natAdd _ (Fin.natAdd _ o)) = Fin.natAdd _ o :=
  Fin.ext (Nat.add_assoc n m o).symm

/-- The first summand under the inverse identification of the bracketings. -/
@[simp]
theorem assocFin_symm_left :
    (assocFin n m k).symm (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ i := rfl

/-- The second summand under the inverse identification of the bracketings. -/
@[simp]
theorem assocFin_symm_middle :
    (assocFin n m k).symm (Fin.castAdd _ (Fin.natAdd _ j)) = Fin.natAdd _ (Fin.castAdd _ j) := rfl

/-- The third summand under the inverse identification of the bracketings. -/
@[simp]
theorem assocFin_symm_right :
    (assocFin n m k).symm (Fin.natAdd _ o) = Fin.natAdd _ (Fin.natAdd _ o) :=
  Fin.ext (Nat.add_assoc n m o)

variable {n' m' : ℕ} (e : Fin n ≃ Fin n') (f : Fin m ≃ Fin m')

/-- The first block under a bijection of two blocks. -/
@[simp]
theorem sumFin_left : sumFin e f (Fin.castAdd _ i) = Fin.castAdd _ (e i) := by simp [sumFin]

/-- The second block under a bijection of two blocks. -/
@[simp]
theorem sumFin_right : sumFin e f (Fin.natAdd _ j) = Fin.natAdd _ (f j) := by simp [sumFin]

end

/-- The product of points is associative, up to the identification of the levels. -/
theorem mulPoint_assoc (x : A.X n) (y : A.X m) (z : A.X k) : mulPoint (mulPoint x y) z =
    permute A (assocFin n m k) (mulPoint x (mulPoint y z)) :=
  (A.μ_assoc n m k (n + m) (n + m + k) rfl rfl x y z).trans (μ_eq_permute _ _ _)

/-- The other bracketing of a product of three points. -/
theorem mulPoint_mulPoint (x : A.X n) (y : A.X m) (z : A.X k) : mulPoint x (mulPoint y z) =
    permute A (assocFin n m k).symm (mulPoint (mulPoint x y) z) := by
  rw [mulPoint_assoc, permute_permute, Equiv.self_trans_symm, permute_refl]

/-- The product with a base point. -/
theorem mulPoint_base (x : A.X n) (y : A.X m) :
    mulPoint (A.base n) y = A.base (n + m) ∧ mulPoint x (A.base m) = A.base (n + m) :=
  A.μ_base n m (n + m) rfl x y

/-- A point is central if it commutes with all points, up to the exchange of the two blocks of
coordinates. -/
def IsCentralPoint (w : A.X n) : Prop :=
  ∀ m (y : A.X m), mulPoint w y = permute A finAddFlip (mulPoint y w)

/-- Moved central points are central. -/
theorem IsCentralPoint.permute {w : A.X n} (hw : IsCentralPoint w) (e : Fin n ≃ Fin k) :
    IsCentralPoint (permute A e w) := fun m y => by
  have h₁ := mulPoint_permute e (Equiv.refl _) w y
  have h₂ := mulPoint_permute (Equiv.refl _) e y w
  rw [permute_refl] at h₁ h₂
  rw [h₁, h₂, hw, permute_permute, permute_permute]
  congr 1
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases <;> simp

/-- Products of central points are central. -/
theorem IsCentralPoint.mulPoint {w : A.X n} {v : A.X k} (hw : IsCentralPoint w)
    (hv : IsCentralPoint v) : IsCentralPoint (mulPoint w v) := fun m y => by
  have h₁ (z : A.X (m + k)) := mulPoint_permute (Equiv.refl _) finAddFlip w z
  have h₂ (z : A.X (m + n)) := mulPoint_permute finAddFlip (Equiv.refl _) z v
  simp only [permute_refl] at h₁ h₂
  rw [mulPoint_assoc, hv, h₁, mulPoint_mulPoint, hw, h₂, mulPoint_assoc]
  simp only [permute_permute]
  congr 1
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases with
  | left i => simp
  | right i => induction i using Fin.addCases <;> simp

/-- The values of a central map are central. -/
theorem IsCentralLoop.isCentralPoint {d b : ℕ} {x : GenLoop (Fin d) (A.X b) (A.base b)}
    (hx : IsCentralLoop A x) (s : Fin d → unitInterval) : IsCentralPoint (x s) := fun m y => by
  have h := hx m y s
  rw [μ_eq_permute, μ_eq_permute, ← permute_perm] at h
  have h' := congrArg (ComplementaryLemmas.permute A (finCongr (Nat.add_comm m b))) h
  simp only [permute_permute] at h'
  refine Eq.trans ?_ (h'.symm.trans ?_)
  · exact (permute_refl _).symm
  · rfl

/-- A map with central values is central. -/
theorem isCentralLoop_of_isCentralPoint {d b : ℕ} {x : GenLoop (Fin d) (A.X b) (A.base b)}
    (hx : ∀ s, IsCentralPoint (x s)) : IsCentralLoop A x := fun m y s => by
  rw [μ_eq_permute, μ_eq_permute, ← permute_perm, hx, permute_permute, permute_permute]
  rfl

/-- The exchange of one letter with `m` letters is the inverse of the rotation. -/
theorem finRotate_inv_cast (m : ℕ) :
    (finCongr (Nat.add_comm 1 m)).trans (finRotate (m + 1))⁻¹ = finAddFlip := rfl

/-- The unit map of the circle has central values. -/
theorem isCentralPoint_unit (t : OnePoint (Fin 1 → ℝ)) :
    IsCentralPoint (A.σ 0 1 1 rfl A.ι t) := fun m y => by
  have h := A.central m (permOrthogonal (finRotate (m + 1))⁻¹) (by simp [permOrthogonal]) y t
  rw [μ_eq_permute, μ_eq_permute, ← permute_perm, permute_permute, finRotate_inv_cast] at h
  have h' := congrArg (ComplementaryLemmas.permute A finAddFlip) h
  simp only [permute_permute] at h'
  refine Eq.trans ?_ h'.symm
  refine (permute_refl _).symm.trans ?_
  congr 1
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases <;> simp

end ComplementaryLemmas
