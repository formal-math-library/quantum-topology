import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.OrthogonalSpectrum.RegularIndex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The geometric fixed points of an orthogonal spectrum with an action of a finite group

For a finite group `G` the `n`-th level of the geometric fixed points of `X` is the subspace of
points of `X (n * |G|)`, that is `X(ℝⁿ ⊗ ρ_G)`, fixed by the diagonal action of `G`; `O(n)` acts
through `A ⊗ 1` and the structure maps through the diagonal `ℝᵐ → ℝᵐ ⊗ ρ_G`.
-/

universe u v

open CategoryTheory Matrix Topology

noncomputable section

namespace OrthogonalSpectrum

/-- Orthogonal spectra with an action of a monoid. -/
abbrev GSpectrum (G : Type*) [Monoid G] := Action OrthogonalSpectrum.{u} G

variable (G : Type v) [Group G] [Finite G]

/-- The coordinates of `ℝⁿ ⊗ ρ_G`: pairs of a coordinate and an element of `G`. -/
def regularIndex (n : ℕ) : Fin n × G ≃ Fin (n * Nat.card G) :=
  ((Equiv.refl _).prodCongr (Finite.equivFin G)).trans finProdFinEquiv

/-- The permutation of the coordinates of `ℝⁿ ⊗ ρ_G` by which `g` acts. -/
def regularPerm (n : ℕ) (g : G) : Equiv.Perm (Fin (n * Nat.card G)) :=
  ((regularIndex G n).symm.trans ((Equiv.refl _).prodCongr (Equiv.mulLeft g⁻¹))).trans
    (regularIndex G n)

/-- The orthogonal matrix of `g` on `ℝⁿ ⊗ ρ_G`. -/
def regularMatrix (n : ℕ) (g : G) : Matrix.orthogonalGroup (Fin (n * Nat.card G)) ℝ :=
  ⟨(regularPerm G n g).permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one])⟩

/-- The orthogonal matrix `A ⊗ 1` on `ℝⁿ ⊗ ρ_G`. -/
def tensorOne (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.orthogonalGroup (Fin (n * Nat.card G)) ℝ :=
  ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) A.1 (1 : Matrix (Fin (Nat.card G)) (Fin (Nat.card G)) ℝ)),
    (Matrix.mem_orthogonalGroup_iff _ _).2 (by
      rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv, (Matrix.mem_orthogonalGroup_iff _ _).1
          (Matrix.kronecker_mem_unitary A.2 (one_mem _)), Matrix.submatrix_one_equiv])⟩

/-- The isometric diagonal `ℝᵐ → (ℝᵐ ⊗ ρ_G)^G`. -/
def regularDiagonal (m : ℕ) (v : Fin m → ℝ) : Fin (m * Nat.card G) → ℝ :=
  fun j => (√(Nat.card G : ℝ))⁻¹ * v ((regularIndex G m).symm j).1

/-- The fixed points `X(ℝⁿ ⊗ ρ_G)^G`, in coordinates. -/
def levelSpace (X : GSpectrum.{u} G) (n : ℕ) : Type u :=
  {x : X.V.X (n * Nat.card G) // ∀ g : G, X.V.act _ (regularMatrix G n g) ((X.ρ g).f _ x) = x}

/-- The subspace topology on `X(ℝⁿ ⊗ ρ_G)^G`. -/
instance levelSpace.instTopologicalSpace (X : GSpectrum.{u} G) (n : ℕ) : TopologicalSpace (levelSpace G X n) :=
  instTopologicalSpaceSubtype

namespace RegularRep

attribute [local simp] divNat_finProdFinEquiv modNat_finProdFinEquiv

/-- `g` permuting the coordinates `Fin |G|` of `ρG`, `idx h ↦ idx (g⁻¹ h)`. -/
def regularCoord (g : G) : Equiv.Perm (Fin (Nat.card G)) :=
  (Finite.equivFin G).symm.trans ((Equiv.mulLeft g⁻¹).trans (Finite.equivFin G))

/-- `g` fixes the `ℝⁿ`-coordinate `j / |G|`. -/
theorem divNat_regularPerm (n : ℕ) (g : G) (j : Fin (n * Nat.card G)) :
    (regularPerm G n g j).divNat = j.divNat := by
  simp [regularPerm, regularIndex]

/-- `g` permutes the `ρG`-coordinate `j % |G|`. -/
theorem modNat_regularPerm (n : ℕ) (g : G) (j : Fin (n * Nat.card G)) :
    (regularPerm G n g j).modNat = regularCoord G g j.modNat := by
  simp [regularPerm, regularIndex, regularCoord]

attribute [local simp] divNat_regularPerm modNat_regularPerm

omit [Group G] in
/-- the `ℝᵐ`-coordinate of the diagonal. -/
theorem regularDiagonal_apply (m : ℕ) (v : Fin m → ℝ) (j : Fin (m * Nat.card G)) :
    regularDiagonal G m v j = (√(Nat.card G : ℝ))⁻¹ * v j.divNat := by
  simp [regularDiagonal, regularIndex]

omit [Group G] [Finite G] in
/-- the entries of `A ⊗ 1`. -/
theorem tensorOne_apply (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin (n * Nat.card G)) :
    (tensorOne G n A).1 i j =
      A.1 i.divNat j.divNat * (1 : Matrix (Fin (Nat.card G)) (Fin (Nat.card G)) ℝ) i.modNat
        j.modNat := by
  simp [tensorOne, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- `ℝᵏ ⊗ ρG = (ℝⁿ ⊗ ρG) ⊕ (ℝᵐ ⊗ ρG)` and `g` acts blockwise. -/
theorem regularMatrix_block {n m k : ℕ} (hnm : n + m = k)
    (h : n * Nat.card G + m * Nat.card G = k * Nat.card G) (g : G) :
    (regularMatrix G k g).1 = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks (regularMatrix G n g).1 0 0 (regularMatrix G m g).1) := by
  refine permMatrix_eq_reindex_fromBlocks _ _ _ _ (fun a => ?_) (fun b => ?_) <;>
    refine fin_ext_divNat_modNat ?_ ?_ <;>
    simp [divNat_cast_castAdd h hnm, divNat_cast_natAdd h hnm, modNat_cast_castAdd,
      modNat_cast_natAdd]

omit [Group G] [Finite G] in
/-- `(A ⊕ B) ⊗ 1 = (A ⊗ 1) ⊕ (B ⊗ 1)`. -/
theorem tensorOne_block {n m k : ℕ} (hnm : n + m = k)
    (h : n * Nat.card G + m * Nat.card G = k * Nat.card G)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (B : Matrix.orthogonalGroup (Fin m) ℝ)
    (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : C.1 = Matrix.reindex (finSumFinEquiv.trans (finCongr hnm))
      (finSumFinEquiv.trans (finCongr hnm)) (Matrix.fromBlocks A.1 0 0 B.1)) :
    (tensorOne G k C).1 = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks (tensorOne G n A).1 0 0 (tensorOne G m B).1) := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rcases x with a | b <;> rcases y with a' | b' <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, tensorOne_apply] <;>
    simp [hC, Matrix.reindex_apply, divNat_cast_castAdd h hnm, divNat_cast_natAdd h hnm,
      tensorOne_apply] <;>
    first
    | exact Or.inl (by rw [modNat_cast_castAdd h, modNat_cast_castAdd h])
    | exact Or.inl (by rw [modNat_cast_natAdd h, modNat_cast_natAdd h])

omit [Group G] in
/-- the diagonal intertwines `B` and `B ⊗ 1`. -/
theorem tensorOne_mulVec_regularDiagonal (m : ℕ) (B : Matrix.orthogonalGroup (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (tensorOne G m B).1 *ᵥ regularDiagonal G m v = regularDiagonal G m (B.1 *ᵥ v) := by
  funext j
  rw [Matrix.mulVec, dotProduct, ← (finProdFinEquiv).sum_comp, regularDiagonal_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [tensorOne_apply, regularDiagonal_apply, Matrix.one_apply]
  ring

omit [Group G] in
/-- the diagonal of `ℝ^{m+p}` is the concatenation of the diagonals. -/
theorem append_regularDiagonal (m p : ℕ)
    (hmp : m * Nat.card G + p * Nat.card G = (m + p) * Nat.card G)
    (a : Fin m → ℝ) (b : Fin p → ℝ) :
    Fin.append (regularDiagonal G m a) (regularDiagonal G p b) =
      fun i => regularDiagonal G (m + p) (Fin.append a b) (Fin.cast hmp i) := by
  funext i
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · simp [regularDiagonal_apply, divNat_cast_castAdd hmp rfl]
  · simp [regularDiagonal_apply, divNat_cast_natAdd hmp rfl]

/-- `g` and `A ⊗ 1` commute on `ℝⁿ ⊗ ρG`. -/
theorem regularMatrix_mul_tensorOne (n : ℕ) (g : G) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    regularMatrix G n g * tensorOne G n A = tensorOne G n A * regularMatrix G n g := by
  apply Subtype.ext
  change (regularPerm G n g).permMatrix ℝ * (tensorOne G n A).1 =
    (tensorOne G n A).1 * (regularPerm G n g).permMatrix ℝ
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  have h1 : ((regularPerm G n g).symm j).divNat = j.divNat := by
    simpa using (divNat_regularPerm G n g ((regularPerm G n g).symm j)).symm
  have h2 : ((regularPerm G n g).symm j).modNat = (regularCoord G g).symm j.modNat := by
    rw [Equiv.eq_symm_apply, ← modNat_regularPerm, Equiv.apply_symm_apply]
  simp only [Matrix.submatrix_apply, id, tensorOne_apply, divNat_regularPerm,
    modNat_regularPerm, h1, h2, Matrix.one_apply, Equiv.eq_symm_apply]

omit [Group G] [Finite G] in
/-- `1 ⊗ 1 = 1`. -/
theorem tensorOne_one (n : ℕ) : tensorOne G n 1 = 1 := by
  apply Subtype.ext
  change Matrix.reindex _ _ (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) 1) = 1
  rw [Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

omit [Group G] [Finite G] in
/-- `AB ⊗ 1 = (A ⊗ 1)(B ⊗ 1)`. -/
theorem tensorOne_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    tensorOne G n (A * B) = tensorOne G n A * tensorOne G n B := by
  apply Subtype.ext
  change Matrix.reindex _ _ (Matrix.kroneckerMap (· * ·) (A.1 * B.1) 1) =
    Matrix.reindex _ _ (Matrix.kroneckerMap (· * ·) A.1 1) *
      Matrix.reindex _ _ (Matrix.kroneckerMap (· * ·) B.1 1)
  rw [Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Group G] [Finite G] in
/-- `A ↦ A ⊗ 1` is continuous. -/
theorem continuous_tensorOne (n : ℕ) : Continuous (tensorOne G n) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun A : Matrix.orthogonalGroup (Fin n) ℝ =>
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) A.1 (1 : Matrix (Fin (Nat.card G)) (Fin (Nat.card G)) ℝ))
  refine Continuous.matrix_reindex ?_ _ _
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_subtype_val.matrix_elem i.1 j.1).mul continuous_const

/-- the diagonal is injective. -/
theorem regularDiagonal_injective (m : ℕ) : Function.Injective (regularDiagonal G m) := by
  intro v w h
  funext i
  have := congrFun h (finProdFinEquiv (i, ⟨0, Nat.card_pos⟩))
  simp only [regularDiagonal_apply, divNat_finProdFinEquiv] at this
  have hs : (√(Nat.card G : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 Nat.card_pos))
  exact mul_left_cancel₀ hs this

omit [Group G] in
/-- the diagonal as a linear map. -/
def regularDiagonalLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m * Nat.card G) → ℝ) where
  toFun := regularDiagonal G m
  map_add' v w := funext fun j => by simp [regularDiagonal_apply, mul_add]
  map_smul' r v := funext fun j => by simp [regularDiagonal_apply]; ring

/-- `Sᵐ → S^{m|G|}`, the one-point extension of the diagonal, is continuous. -/
theorem continuous_map_regularDiagonal (m : ℕ) :
    Continuous (OnePoint.map (regularDiagonal G m)) := by
  have hemb : IsClosedEmbedding (regularDiagonalLinear G m) :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 (regularDiagonal_injective G m))
  refine OnePoint.continuous_map hemb.continuous ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  exact hemb.tendsto_cocompact

/-- The diagonal lands in the fixed vectors. -/
theorem regularMatrix_mulVec_regularDiagonal (m : ℕ) (g : G) (v : Fin m → ℝ) :
    (regularMatrix G m g).1 *ᵥ regularDiagonal G m v = regularDiagonal G m v := by
  funext j
  simp [regularMatrix, regularPerm, regularDiagonal, Matrix.permMatrix_mulVec]

/-- a structure map does not depend on how its sphere index is written. -/
theorem σ_cast (Y : OrthogonalSpectrum.{u}) {n m m' k : ℕ} (hm : m = m') (h : n + m = k)
    (h' : n + m' = k) (x : Y.X n) (w : Fin m' → ℝ) :
    Y.σ n m' k h' x (w : OnePoint (Fin m' → ℝ)) =
      Y.σ n m k h x ((fun i => w (Fin.cast hm i)) : OnePoint (Fin m → ℝ)) := by
  subst hm
  rfl

/-- `g` fixes the one-point extension of the diagonal. -/
theorem map_regularMatrix_map_regularDiagonal (m : ℕ) (g : G) (v : OnePoint (Fin m → ℝ)) :
    OnePoint.map (regularMatrix G m g).1.mulVec (OnePoint.map (regularDiagonal G m) v) =
      OnePoint.map (regularDiagonal G m) v := by
  rcases v with _ | w
  · rfl
  · exact congrArg some (regularMatrix_mulVec_regularDiagonal G m g w)

omit [Group G] in
/-- the one-point extension of the diagonal intertwines `B` and `B ⊗ 1`. -/
theorem map_tensorOne_map_regularDiagonal (m : ℕ) (B : Matrix.orthogonalGroup (Fin m) ℝ)
    (v : OnePoint (Fin m → ℝ)) :
    OnePoint.map (tensorOne G m B).1.mulVec (OnePoint.map (regularDiagonal G m) v) =
      OnePoint.map (regularDiagonal G m) (OnePoint.map B.1.mulVec v) := by
  rcases v with _ | w
  · rfl
  · exact congrArg some (tensorOne_mulVec_regularDiagonal G m B w)

end RegularRep

open RegularRep

/-- The geometric fixed points `Φ^G X` of an orthogonal `G`-spectrum: levels `X(ℝⁿ ⊗ ρG)^G`,
`O(n)` acting through `A ⊗ 1`, structure maps `σ(y, v) = σ_X(y, Δv)`. -/
def fixedPointSpectrum (X : GSpectrum.{u} G) : OrthogonalSpectrum.{u} where
  X n := levelSpace G X n
  top n := inferInstance
  base n := ⟨X.V.base _, fun g => by rw [(X.ρ g).f_base, X.V.act_base]⟩
  act n A y := ⟨X.V.act _ (tensorOne G n A) y.1, fun g => by
    rw [(X.ρ g).f_act, ← X.V.act_mul, regularMatrix_mul_tensorOne, X.V.act_mul, y.2 g]⟩
  σ n m k h y v := ⟨X.V.σ _ _ _ (by rw [← h, Nat.add_mul]) y.1
      (OnePoint.map (regularDiagonal G m) v), fun g => by
    rw [(X.ρ g).f_σ, ← X.V.σ_equivariant _ _ _ _ (regularMatrix G n g) (regularMatrix G m g)
      (regularMatrix G k g) (regularMatrix_block G h _ g), y.2 g,
      map_regularMatrix_map_regularDiagonal]⟩
  act_one n y := Subtype.ext (by
    change X.V.act _ (tensorOne G n 1) y.1 = y.1
    rw [tensorOne_one, X.V.act_one])
  act_mul n A B y := Subtype.ext (by
    change X.V.act _ (tensorOne G n (A * B)) y.1 = X.V.act _ (tensorOne G n A)
      (X.V.act _ (tensorOne G n B) y.1)
    rw [tensorOne_mul, X.V.act_mul])
  act_base n A := Subtype.ext (X.V.act_base _ _)
  continuous_act n := Continuous.subtype_mk ((X.V.continuous_act _).comp
    (((continuous_tensorOne G n).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _
  continuous_σ n m k h := Continuous.subtype_mk ((X.V.continuous_σ (n * Nat.card G)
      (m * Nat.card G) (k * Nat.card G) (by rw [← h, Nat.add_mul])).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_map_regularDiagonal G m).comp continuous_snd))) _
  σ_base n m k h v := Subtype.ext (X.V.σ_base _ _ _ _ _)
  σ_infty n m k h y := Subtype.ext (X.V.σ_infty _ _ _ _ _)
  σ_zero n y := Subtype.ext (by
    change X.V.σ _ (0 * Nat.card G) _ _ y.1 (regularDiagonal G 0 0 : OnePoint _) = y.1
    rw [σ_cast X.V (n := n * Nat.card G) (k := n * Nat.card G) (Nat.zero_mul _).symm rfl]
    have h0 : (fun i => regularDiagonal G 0 0 (Fin.cast (Nat.zero_mul _).symm i)) =
        (0 : Fin 0 → ℝ) := funext fun i => i.elim0
    rw [h0]
    exact X.V.σ_zero _ _)
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (by
    have hmp : m * Nat.card G + p * Nat.card G = (m + p) * Nat.card G := (Nat.add_mul _ _ _).symm
    change X.V.σ _ _ _ _ (X.V.σ _ _ _ _ x.1
          (regularDiagonal G m a : OnePoint (Fin (m * Nat.card G) → ℝ)))
        (regularDiagonal G p b : OnePoint (Fin (p * Nat.card G) → ℝ)) =
      X.V.σ _ ((m + p) * Nat.card G) _ _ x.1
        (regularDiagonal G (m + p) (Fin.append a b) : OnePoint (Fin ((m + p) * Nat.card G) → ℝ))
    rw [X.V.σ_assoc, σ_cast X.V hmp (by rw [← h₂, ← h₁, Nat.add_mul, Nat.add_mul]; omega),
      append_regularDiagonal G m p hmp])
  σ_equivariant n m k h A B C hC y v := Subtype.ext (by
    change X.V.σ _ _ _ _ (X.V.act _ (tensorOne G n A) y.1)
        (OnePoint.map (regularDiagonal G m) (OnePoint.map B.1.mulVec v)) =
      X.V.act _ (tensorOne G k C) (X.V.σ _ _ _ _ y.1 (OnePoint.map (regularDiagonal G m) v))
    rw [← X.V.σ_equivariant _ _ _ _ (tensorOne G n A) (tensorOne G m B) (tensorOne G k C)
      (tensorOne_block G h _ A B C hC), map_tensorOne_map_regularDiagonal])

/-- `Φ^G φ`, the restriction of `φ : X ⟶ Y` to the fixed points. -/
def fixedPointMap {X Y : GSpectrum.{u} G} (φ : X ⟶ Y) :
    fixedPointSpectrum G X ⟶ fixedPointSpectrum G Y where
  f n y := ⟨φ.hom.f _ y.1, fun g => by
    have hc : (Y.ρ g).f _ (φ.hom.f _ y.1) = φ.hom.f _ ((X.ρ g).f _ y.1) :=
      congrArg (fun ψ : X.V ⟶ Y.V => ψ.f (n * Nat.card G) y.1) (φ.comm g).symm
    rw [hc, ← φ.hom.f_act, y.2 g]⟩
  continuous_f n := Continuous.subtype_mk ((φ.hom.continuous_f _).comp continuous_subtype_val) _
  f_base n := Subtype.ext (φ.hom.f_base _)
  f_act n A y := Subtype.ext (φ.hom.f_act _ _ _)
  f_σ n m k h y v := Subtype.ext (φ.hom.f_σ _ _ _ _ _ _)

/-- The functor `Φ^G : GSp^O ⥤ Sp^O`. -/
def fixedPointFunctor : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u} where
  obj := fixedPointSpectrum G
  map := fixedPointMap G
  map_id _ := rfl
  map_comp _ _ := rfl

end OrthogonalSpectrum
