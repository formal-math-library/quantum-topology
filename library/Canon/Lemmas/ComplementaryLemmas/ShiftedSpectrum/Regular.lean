import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.ShiftedSpectrum

/-!
# The diagonal of the regular representation on the shifts of an orthogonal spectrum

For a finite group `G` the isometric diagonal `ℝⁿ → ℝⁿ ⊗ ρ_G` induces maps
`X(ℝⁿ ⊕ V) → X((ℝⁿ ⊗ ρ_G) ⊕ V)` from the levels `n` to the levels `n * |G|` of the shift of an
orthogonal spectrum `X` by `V`. Their values are fixed by `G`, and they are compatible with the
actions of the orthogonal groups and the structure maps.
-/

namespace ComplementaryLemmas

universe u v

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.RegularRep
open scoped RealInnerProductSpace Matrix

noncomputable section

variable (G : Type v) [Group G] [Finite G]

theorem regularDiagonal_dotProduct (n : ℕ) (v : Fin n → ℝ) :
    regularDiagonal G n v ⬝ᵥ regularDiagonal G n v = v ⬝ᵥ v := by
  have hc : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [regularDiagonal_apply, divNat_finProdFinEquiv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul]

/-- The isometric diagonal `ℝⁿ → ℝⁿ ⊗ ρ_G`. -/
def regularEmbedding (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * Nat.card G)) where
  toFun v := WithLp.toLp 2 (regularDiagonal G n v.ofLp)
  map_add' v w := congrArg (WithLp.toLp 2) ((regularDiagonalLinear G n).map_add v.ofLp w.ofLp)
  map_smul' r v := congrArg (WithLp.toLp 2) ((regularDiagonalLinear G n).map_smul r v.ofLp)
  norm_map' v := by
    change ‖WithLp.toLp 2 (regularDiagonal G n v.ofLp)‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [pow_two]
    exact congrArg Real.sqrt (regularDiagonal_dotProduct G n v.ofLp)

theorem regularEmbedding_rotation {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (regularEmbedding G n).comp (rotation A) =
      (rotation (tensorOne G n A)).comp (regularEmbedding G n) :=
  LinearIsometry.ext fun v =>
    congrArg (WithLp.toLp 2) (tensorOne_mulVec_regularDiagonal G n A v.ofLp).symm

theorem rotation_regularEmbedding {n : ℕ} (g : G) :
    (rotation (regularMatrix G n g)).comp (regularEmbedding G n) = regularEmbedding G n :=
  LinearIsometry.ext fun v =>
    congrArg (WithLp.toLp 2) (regularMatrix_mulVec_regularDiagonal G n g v.ofLp)

theorem regularEmbedding_pair {n m k : ℕ} (h : n + m = k)
    (h' : n * Nat.card G + m * Nat.card G = k * Nat.card G) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    regularEmbedding G k (pair h a b) =
      pair h' (regularDiagonal G n a) (regularDiagonal G m b) := by
  subst h
  refine congrArg (WithLp.toLp 2) ?_
  rw [append_regularDiagonal G n m h']
  rfl

variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

section Points

variable (X : OrthogonalSpectrum.{u}) {n : ℕ}
  (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))

theorem regularEmbedding_shiftedAct (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 (shiftedAct V X A q) =
      shiftedAct V X (tensorOne G n A)
        (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q) := by
  rw [shiftedAct, shiftedAct, spaceAtMap_zero_comp, spaceAtMap_zero_comp, isometrySum_comp,
    isometrySum_comp, regularEmbedding_rotation]

theorem shiftedAct_regularEmbedding (g : G) :
    shiftedAct V X (regularMatrix G n g)
      (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q) =
      spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q := by
  rw [shiftedAct, spaceAtMap_zero_comp, isometrySum_comp, rotation_regularEmbedding]
  rfl

theorem regularEmbedding_shiftedσ {m k : ℕ} (h : n + m = k)
    (h' : n * Nat.card G + m * Nat.card G = k * Nat.card G) (s : OnePoint (Fin m → ℝ)) :
    spaceAtMap X (isometrySum (regularEmbedding G k) .id) 0 (shiftedσ V X h q s) =
      shiftedσ V X h' (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q)
        (OnePoint.map (regularDiagonal G m) s) := by
  induction s using OnePoint.rec with
  | infty =>
    exact (congrArg _ (spaceAtExtend_infty X _ q)).trans
      ((spaceAtMap_base X _ _).trans (spaceAtExtend_infty X _ _).symm)
  | coe s =>
    rw [OnePoint.map_some, shiftedσ_coe, shiftedσ_coe,
      spaceAtMap_comp X _ _ (fun v => inner_coordinateInclusion h v s)
        (fun _ => inner_zero_right _), spaceAtMap_comp X _ _ (fun _ => inner_zero_right _)
        (fun v => inner_coordinateInclusion h' v _), map_zero, zero_add, add_zero]
    have h0 (p : ℕ) : regularDiagonal G p 0 = 0 := (regularDiagonalLinear G p).map_zero
    congr 1
    · refine LinearIsometry.ext fun v => ?_
      change WithLp.toLp 2 (regularEmbedding G k (pair h v.fst.ofLp 0), v.snd) =
        WithLp.toLp 2 (pair h' (regularDiagonal G n v.fst.ofLp) 0, v.snd)
      rw [regularEmbedding_pair G h h', h0]
    · change WithLp.toLp 2 (regularEmbedding G k (pair h 0 s), (0 : V)) = _
      rw [regularEmbedding_pair G h h', h0]

theorem regularEmbedding_map (φ : V →ₗᵢ[ℝ] W) :
    spaceAtMap X (isometrySum .id φ) 0 (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q) =
      spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0
        (spaceAtMap X (isometrySum .id φ) 0 q) := by
  rw [spaceAtMap_zero_comp, spaceAtMap_zero_comp]
  rfl

theorem regularEmbedding_hom {Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    spaceAtHom f (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 q) =
      spaceAtMap Y (isometrySum (regularEmbedding G n) .id) 0 (spaceAtHom f q) :=
  spaceAtHom_map f _ _ q

end Points

variable (V) in
/-- The map `X(ℝⁿ ⊕ V) → X((ℝⁿ ⊗ ρ_G) ⊕ V)` of the diagonal, between levels of the shift of `X` by
`V`. -/
def regularShift (X : OrthogonalSpectrum.{u}) (n : ℕ) :
    (shiftedSpectrum V X).X n → (shiftedSpectrum V X).X (n * Nat.card G) :=
  spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0

section Levels

variable (X : OrthogonalSpectrum.{u}) {n : ℕ} (x : (shiftedSpectrum V X).X n)

theorem continuous_regularShift : Continuous (regularShift G V X n) :=
  continuous_spaceAtMap X _ _

theorem regularShift_base :
    regularShift G V X n ((shiftedSpectrum V X).base n) = (shiftedSpectrum V X).base _ :=
  spaceAtMap_base X _ _

theorem regularShift_act (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    regularShift G V X n ((shiftedSpectrum V X).act n A x) =
      (shiftedSpectrum V X).act _ (tensorOne G n A) (regularShift G V X n x) :=
  regularEmbedding_shiftedAct G X x A

/-- The values of the diagonal are fixed by the group. -/
theorem act_regularShift (g : G) :
    (shiftedSpectrum V X).act _ (regularMatrix G n g) (regularShift G V X n x) =
      regularShift G V X n x :=
  shiftedAct_regularEmbedding G X x g

theorem regularShift_σ {m k : ℕ} (h : n + m = k)
    (h' : n * Nat.card G + m * Nat.card G = k * Nat.card G) (s : OnePoint (Fin m → ℝ)) :
    regularShift G V X k ((shiftedSpectrum V X).σ n m k h x s) =
      (shiftedSpectrum V X).σ _ _ _ h' (regularShift G V X n x)
        (OnePoint.map (regularDiagonal G m) s) :=
  regularEmbedding_shiftedσ G X x h h' s

theorem shiftedMap_regularShift (φ : V →ₗᵢ[ℝ] W) :
    (shiftedMap X φ).f (n * Nat.card G) (regularShift G V X n x) =
      regularShift G W X n ((shiftedMap X φ).f n x) :=
  regularEmbedding_map G X x φ

theorem shiftedHom_regularShift {Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    (shiftedHom V f).f (n * Nat.card G) (regularShift G V X n x) =
      regularShift G V Y n ((shiftedHom V f).f n x) :=
  regularEmbedding_hom G X x f

end Levels

end

end ComplementaryLemmas
