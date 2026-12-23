/-
The moduli algebra is commutative when the R-matrices are trivial.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Entries

/-!
# The moduli algebra without braiding

When all R-matrices are `1`, as for `SL₂` at `q = 1`, the relations of the moduli algebra say that
the entries of the matrices of the loops commute.

* `ChainFactorization.mul_comm_of_rMatrix_eq_one`: the moduli algebra is commutative.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

open ModuliGenerators

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

theorem rMatrixOp_eq_one {V W : FreeLusztigRep G ℂ q} (h : rMatrix D W V = 1) :
    rMatrixOp D V W = 1 := by
  rw [rMatrixOp, h]
  exact LinearMap.ext fun t => (TensorProduct.comm ℂ V.obj.V W.obj.V).symm_apply_apply t

/-- The entries of the matrix of one loop commute when the R-matrices are `1`. -/
theorem commute_coef_self {V W : FreeLusztigRep G ℂ q} {l : SurfaceLoop g}
    (hl : l ∈ positiveLoops g) (hR : rMatrix D V W = 1) (hO : rMatrixOp D V W = 1) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V) (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g l V) v φ) (coef (loopMatrix D g l W) w ψ) := by
  have hu : rUnit (g := g) D V W = 1 := Units.ext (congrArg (· ⊗ₜ[ℂ] 1) hR)
  have ho : rOpUnit (g := g) D V W = 1 := Units.ext (congrArg (· ⊗ₜ[ℂ] 1) hO)
  have h := (loopMatrix_reflection_left D V W l hl).eq
  simp only [pushed, pulled, hu, ho, inv_one, Units.val_one, one_mul, mul_one] at h
  change coef _ v φ * coef _ w ψ = coef _ w ψ * coef _ v φ
  rw [← coef_leftFactor_mul_rightFactor, ← coef_rightFactor_mul_leftFactor]
  exact congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _) h

variable (hR : ∀ V W : FreeLusztigRep G ℂ q, rMatrix D V W = 1)
include hR

/-- The entries of the matrices of the generating loops commute when the R-matrices are `1`. -/
theorem commute_coef_positive {l m : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (hm : m ∈ positiveLoops g) (V W : FreeLusztigRep G ℂ q) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V) (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g l V) v φ) (coef (loopMatrix D g m W) w ψ) := by
  rcases eq_or_ne l m with rfl | hne
  · exact commute_coef_self hl (hR V W) (rMatrixOp_eq_one (hR W V)) v φ w ψ
  · rcases lt_trichotomy l.handle m.handle with h | h | h
    · exact (commute_coef_handles (hR W V) hl hm h w ψ v φ).symm
    · obtain ⟨i, rfl | rfl⟩ := hl <;> obtain ⟨j, rfl | rfl⟩ := hm <;>
        obtain rfl : i = j := h
      · exact absurd rfl hne
      · exact commute_coef_handle i (hR V W) (rMatrixOp_eq_one (hR W V)) v φ w ψ
      · exact (commute_coef_handle i (hR W V) (rMatrixOp_eq_one (hR V W)) w ψ v φ).symm
      · exact absurd rfl hne
    · exact commute_coef_handles (hR V W) hm hl h v φ w ψ

/-- The entries of the matrices of all loops commute when the R-matrices are `1`. -/
theorem commute_coef (l m : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V) (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g l V) v φ) (coef (loopMatrix D g m W) w ψ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have h1 : ∀ l' ∈ positiveLoops g, ∀ v φ,
      Commute (coef (loopMatrix D g l' V) v φ) (coef (loopMatrix D g m W) w ψ) := by
    intro l' hl' v φ
    rcases mem_positiveLoops_or m with hm | hm
    · exact commute_coef_positive hR hl' hm V W v φ w ψ
    · exact commute_coef_of_inverse (loopMatrix_inv_mul_loopMatrix m W)
        (loopMatrix_mul_loopMatrix_inv m W)
        (fun w ψ => commute_coef_positive hR hl' hm V W v φ w ψ) w ψ
  rcases mem_positiveLoops_or l with hl | hl
  · exact h1 l hl v φ
  · exact (commute_coef_of_inverse (loopMatrix_inv_mul_loopMatrix l V)
      (loopMatrix_mul_loopMatrix_inv l V) (fun v φ => (h1 _ hl v φ).symm) v φ).symm

omit hR in
/-- A subalgebra that contains the coefficients of the matrices of the loops is everything. -/
theorem eq_top_of_coef_mem {S : Subalgebra ℂ (moduliAlgebra D g)}
    (h : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V),
      coef (loopMatrix D g l V) v φ ∈ S) : S = ⊤ := by
  refine FurtherNotions.ModuliAlgebra.eq_top_of_entriesOf_mem fun l V ξ => ?_
  have : FiniteDimensional ℂ V.obj.V := V.property.1
  exact entrySpan_le_of_coef (X := loopMatrix D g l V) (S := S.toSubmodule) (h l V) ⟨ξ, rfl⟩

/-- **The moduli algebra is commutative when all R-matrices are `1`.** -/
theorem mul_comm_of_rMatrix_eq_one (a b : moduliAlgebra D g) : a * b = b * a := by
  have hc : Subalgebra.center ℂ (moduliAlgebra D g) = ⊤ := eq_top_of_coef_mem fun l V v φ => by
    refine Subalgebra.mem_center_iff.2 fun c => ?_
    have h : Subalgebra.centralizer ℂ {coef (loopMatrix D g l V) v φ} = ⊤ :=
      eq_top_of_coef_mem fun m W w ψ => (Subalgebra.mem_centralizer_iff ℂ).2 (by
        rintro _ rfl
        exact commute_coef hR l m V W v φ w ψ)
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 (h.ge (Algebra.mem_top (x := c))) _ rfl).symm
  exact Subalgebra.mem_center_iff.1 (hc.ge (Algebra.mem_top (x := b))) a

end ChainFactorization

end
