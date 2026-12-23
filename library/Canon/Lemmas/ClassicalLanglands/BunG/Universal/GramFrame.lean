/-
Frames of generating sections with a given Gram matrix.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Rows
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram

/-!
# The frame of generating sections

Let `c` be self-paired by `σ`. For generating rows `V` of a torsor with Gram matrix `G` and a
generalized inverse `K` of `G`, the pair `(V, V' K)`, where `V'` is the partner of `V` under the
pairing, is a frame with projection `G K`; it is the only frame with these rows and projection.
Conversely the rows of a frame generate.

* `HopfAlgebra.IsSelfPairing.antipode_eq`: the inverse of a self-paired matrix of coefficients.
* `HopfAlgebra.IsSelfPairing.gramInvariant`: the pairing of two rows of the universal frame.
* `HopfAlgebra.AffineTorsor.existsUnique_gramFrame`: the frame of generating sections.
* `HopfAlgebra.AffineTorsor.span_range_frameRows`: the rows of a frame generate.
-/

noncomputable section

open TensorProduct Matrix

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}

namespace IsSelfPairing

/-- The inverse of a self-paired matrix of coefficients. -/
theorem antipode_eq (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) (l i : Fin n) :
    HopfAlgebra.antipode k (c l i) = c (σ i) (σ l) := by
  have h₁ : (Matrix.of fun l i ↦ HopfAlgebra.antipode k (c l i)) * Matrix.of c = 1 := by
    ext p q
    simp [Matrix.mul_apply, hc.sum_antipode_mul, Matrix.one_apply]
  have h₂ : Matrix.of c * (Matrix.of fun l i ↦ c (σ i) (σ l)) = 1 := by
    ext p q
    simp [Matrix.mul_apply, hσ p, Matrix.one_apply, eq_comm (a := q)]
  have h : (Matrix.of fun l i ↦ HopfAlgebra.antipode k (c l i)) =
      Matrix.of fun l i ↦ c (σ i) (σ l) := left_inv_eq_right_inv h₁ h₂
  exact congrFun (congrFun h l) i

/-- The pairing of two rows of a frame is invariant. -/
theorem gram_mem_invariants (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (i j : Fin a) :
    ∑ l, FrameRing.coord (k := k) (false, i, l) * FrameRing.coord (false, j, σ l) ∈
      (FrameRing.coaction (N := a) hc).invariants := by
  rw [RightComodule.mem_invariants, map_sum]
  simp only [(FrameRing.isAlgebraCoaction hc).coact_mul, FrameRing.coaction_coord, cond_false,
    Algebra.TensorProduct.sum_tmul_mul_sum_tmul]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← tmul_sum, hσ p, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The pairing of two rows of the universal frame, as a function on the quotient. -/
def gramInvariant (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) (i j : Fin a) :
    (FrameRing.isAlgebraCoaction (N := a) hc).invariantSubalgebra :=
  ⟨_, hσ.gram_mem_invariants hc i j⟩

end IsSelfPairing

namespace AffineTorsor

variable {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)

/-- The matrix of a family of rows. -/
def rowsMatrix (v : Fin a → P.rows c) : Matrix (Fin a) (Fin n) P :=
  Matrix.of fun i ↦ (v i : Fin n → P)

/-- Generating rows have a left inverse. -/
theorem exists_rowsMatrix_leftInverse (hc : FDComod.IsComatrix (k := k) c)
    {v : Fin a → P.rows c} (hv : Submodule.span B (Set.range v) = ⊤) :
    ∃ W : Matrix (Fin n) (Fin a) P, W * P.rowsMatrix v = 1 := by
  classical
  have hmem : ∀ t, P.isTorsor.rowsMap c t ∈ Submodule.span P (Set.range (P.rowsMatrix v).row) :=
    fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'
    | tmul y w =>
      rw [RightComodule.IsAlgebraCoaction.IsTorsor.rowsMap_tmul]
      refine Submodule.smul_mem _ _ ?_
      have hw : (⟨w.1, w.2⟩ : P.rows c) ∈ Submodule.span B (Set.range v) := hv ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i ↦ algebraMap B P (x i), ?_⟩
      rw [show (w : Fin n → P) = (⟨w.1, w.2⟩ : P.rows c).1 from rfl, ← hx, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ funext fun l ↦ by
        simp [rowsMatrix, Algebra.smul_def]
  choose W hW using fun i ↦ (Submodule.mem_span_range_iff_exists_fun P).1
    (show Pi.single i 1 ∈ Submodule.span P (Set.range (P.rowsMatrix v).row) by
      obtain ⟨t, ht⟩ := (P.isTorsor.bijective_rowsMap hc).2 (Pi.single i 1)
      exact ht ▸ hmem t)
  refine ⟨Matrix.of W, Matrix.ext fun i j ↦ ?_⟩
  have := congrFun (hW i) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm (a := j)] using this

/-- Generating rows with Gram matrix `G` are, with the projection `G K`, the rows of exactly one
frame. -/
theorem existsUnique_gramFrame (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {v : Fin a → P.rows c} (hv : Submodule.span B (Set.range v) = ⊤)
    {G K : Matrix (Fin a) (Fin a) B}
    (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))
    (hK : G * K * G = G) :
    ∃! θ : FrameRing k a n →ₐ[k] P,
      (FrameRing.coaction hc).IsEquivariant P.coaction θ.toLinearMap ∧
        FrameRing.frameMatrix θ = P.rowsMatrix v ∧
        ∀ r s, θ (FrameRing.projection k n r s) = algebraMap B P ((G * K) r s) := by
  classical
  obtain ⟨W, hW⟩ := P.exists_rowsMatrix_leftInverse hc hv
  set V := P.rowsMatrix v
  let f := algebraMap B P
  let V' : Matrix (Fin n) (Fin a) P := (V.submatrix id σ)ᵀ
  let X : Matrix (Fin a) (Fin n) P := (W.submatrix σ id)ᵀ
  have hX : V' * X = 1 := by
    ext l i
    have := congrFun (congrFun hW (σ i)) (σ l)
    simpa [V', X, Matrix.mul_apply, Matrix.one_apply, mul_comm, σ.injective.eq_iff,
      eq_comm (a := i)] using this
  have hVV' : V * V' = G.map f := Matrix.ext fun i j ↦ (hG i j).symm
  have hbV : V' * K.map f * V = 1 := by
    calc V' * K.map f * V = W * V * (V' * K.map f * V) * (V' * X) := by
          rw [hW, hX, Matrix.one_mul, Matrix.mul_one]
      _ = W * ((V * V') * K.map f * (V * V')) * X := by simp only [Matrix.mul_assoc]
      _ = W * (V * V') * X := by rw [hVV', ← Matrix.map_mul, ← Matrix.map_mul, hK]
      _ = W * V * (V' * X) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW, hX, Matrix.one_mul]
  let θ : FrameRing k a n →ₐ[k] P :=
    FrameRing.lift (fun p ↦ bif p.1 then (V' * K.map f) p.2.2 p.2.1 else V p.2.1 p.2.2) fun j l ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hbV j) l
  have hθa : FrameRing.frameMatrix θ = V := by ext r j; simp [θ, FrameRing.frameMatrix]
  have hθb : FrameRing.coframeMatrix θ = V' * K.map f := by
    ext j r
    simp [θ, FrameRing.coframeMatrix]
  have hθu : ∀ r s, θ (FrameRing.projection k n r s) = f ((G * K) r s) := fun r s ↦ by
    rw [← FrameRing.frameMatrix_mul_coframeMatrix, hθa, hθb, ← Matrix.mul_assoc, hVV',
      ← Matrix.map_mul, Matrix.map_apply]
  refine ⟨θ, ⟨?_, hθa, hθu⟩, fun θ' hθ' ↦ FrameRing.ext_of_frameMatrix (hθ'.2.1.trans hθa.symm)
    fun r s ↦ (hθ'.2.2 r s).trans (hθu r s).symm⟩
  have hs : ∀ x : B, P.coaction.coact (f x) = f x ⊗ₜ[k] (1 : H) :=
    fun x ↦ RightComodule.mem_invariants.mp (P.isTorsor.isInvariantOver x)
  have hcv : ∀ i j, P.coaction.coact (V i j) = ∑ l, V i l ⊗ₜ[k] c l j := fun i ↦
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v i).2
  have key : (Algebra.TensorProduct.map θ (AlgHom.id k H)).comp (FrameRing.translate hc) =
      P.isAlgebraCoaction.algHom.comp θ := by
    refine FrameRing.algHom_ext fun ⟨s, r, j⟩ ↦ ?_
    cases s
    · simpa [θ, FrameRing.translate_coord] using (hcv r j).symm
    · simp only [AlgHom.comp_apply, FrameRing.translate_coord, map_sum,
        Algebra.TensorProduct.map_tmul, θ, FrameRing.lift_coord, cond_true, Matrix.mul_apply,
        Matrix.map_apply, RightComodule.IsAlgebraCoaction.algHom_apply,
        P.isAlgebraCoaction.coact_mul, hs, hcv, V', Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, AlgHom.id_apply, hσ.antipode_eq hc, sum_tmul, Finset.sum_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ
        fun l ↦ (V i l * f (K i r)) ⊗ₜ[k] c l (σ j)
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun key x

/-- The rows of a frame generate. -/
theorem span_range_frameRows {N : ℕ} {hc : FDComod.IsComatrix (k := k) c}
    (θ : FrameRing k N n →ₐ[k] P)
    (hθ : (FrameRing.coaction hc).IsEquivariant P.coaction θ.toLinearMap)
    {e : Matrix (Fin N) (Fin N) B}
    (hu : ∀ r s, θ (FrameRing.projection k n r s) = algebraMap B P (e r s)) :
    Submodule.span B (Set.range (fun r ↦ P.isTorsor.frameRows θ hθ r : Fin N → P.rows c)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w ↦ ?_
  obtain ⟨x, hx⟩ := (P.isTorsor.bijective_frameRowsMap θ hθ hu).2 w
  rw [← hx, RightComodule.IsAlgebraCoaction.IsTorsor.frameRowsMap, LinearMap.domRestrict_apply,
    Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

end AffineTorsor

end HopfAlgebra
