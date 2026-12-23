import Canon.Topology.Surface.MarkedSurface.Triangulation
import Canon.Geometry.Manifold.Teichmuller.Basic
import Canon.Skein.Teichmuller.Shear
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated


noncomputable section

open Set Topology Matrix UpperHalfPlane
open scoped MatrixGroups

namespace UpperHalfPlane

inductive Turn
  | left
  | right
  deriving DecidableEq

def Turn.matrix : Turn → SL(2, ℝ)
  | .left => ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩
  | .right => ⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; norm_num⟩

def diagonalShear (X : {x : ℝ // 0 < x}) : SL(2, ℝ) :=
  ⟨!![√(X : ℝ), 0; 0, (√(X : ℝ))⁻¹], by
    rw [det_fin_two_of]
    simp only [mul_zero, sub_zero, mul_inv_cancel₀ (Real.sqrt_pos.2 X.2).ne']⟩

def standardIdealTriangle : Set ℍ :=
  {z | -1 ≤ z.re ∧ z.re ≤ 0 ∧ 1 / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2}

inductive HyperbolicEndKind
  | spike
  | cusp
  | funnel (ℓ : {ℓ : ℝ // 0 < ℓ})

namespace HyperbolicEndKind

def region : HyperbolicEndKind → Set ℍ
  | spike => {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ z.im}
  | cusp => {z | 1 ≤ z.im}
  | funnel _ => {z | 0 ≤ z.re}

def frontierCurve : HyperbolicEndKind → Set ℍ
  | spike => {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 1}
  | cusp => {z | z.im = 1}
  | funnel _ => {z | z.re = 0}

def generator : HyperbolicEndKind → SL(2, ℝ)
  | spike => 1
  | cusp => Turn.left.matrix
  | funnel ℓ => diagonalShear ⟨Real.exp ℓ, Real.exp_pos _⟩

end HyperbolicEndKind

end UpperHalfPlane

structure GXStructure.HyperbolicEnd {M : Type*} [TopologicalSpace M]
    (𝒢 : GXStructure PGL(2, ℝ) ℍ M) (k : UpperHalfPlane.HyperbolicEndKind) where
  toFun : C(k.region, M)
  apply_eq_apply_iff : ∀ z w, toFun z = toFun w ↔ ∃ n : ℤ, (w : ℍ) = k.generator ^ n • (z : ℍ)
  isClosedMap : IsClosedMap toFun
  isLocalIsometry : ∀ z, ∀ φ ∈ 𝒢.atlas, toFun z ∈ φ.source →
    ∃ g : PGL(2, ℝ), ∀ᶠ w in 𝓝 z, φ (toFun w) = g • (w : ℍ)
  isOpen_image : IsOpen (toFun '' {z | (z : ℍ) ∉ k.frontierCurve})

namespace CombinatorialTriangulation

variable {Δ : CombinatorialTriangulation}

def crossingWord (X : Δ.ShearParameters)
    (c : List (UpperHalfPlane.Turn × {e : Δ.Edge // Δ.IsInteriorEdge e})) : SL(2, ℝ) :=
  (c.map fun p => p.1.matrix * UpperHalfPlane.diagonalShear (X p.2)).prod

end CombinatorialTriangulation

def Matrix.ProjectiveSpecialLinearGroup.absTrace (g : PSL(2, ℝ)) : ℝ :=
  Quotient.liftOn g (fun A : SL(2, ℝ) => |trace (A : Matrix (Fin 2) (Fin 2) ℝ)|) fun A B h => by
    obtain ⟨r, hr, hAB⟩ := SpecialLinearGroup.mem_center_iff.mp (QuotientGroup.leftRel_apply.mp h)
    have hB : (B : Matrix (Fin 2) (Fin 2) ℝ) = A * scalar (Fin 2) r := by
      rw [hAB, ← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    have hr' : r * r = 1 := by simpa only [Fintype.card_fin, sq] using hr
    rw [hB, trace_mul_comm, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, smul_eq_mul,
      abs_mul]
    rcases mul_self_eq_one_iff.1 hr' with rfl | rfl <;> simp only [abs_neg, abs_one, one_mul]
