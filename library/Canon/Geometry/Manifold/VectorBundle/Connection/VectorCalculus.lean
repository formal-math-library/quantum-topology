import Canon.Geometry.Manifold.RiemannSurface.CovariantDerivative
import Canon.Geometry.Manifold.VectorBundle.Connection
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.VectorBundle.Riemannian


open Bundle
open scoped Manifold InnerProductSpace

noncomputable section

theorem OrthonormalBasis.sum_bilin_self_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b e : OrthonormalBasis ι ℝ V) : ∑ k, β (b k) (b k) = ∑ k, β (e k) (e k) := by
  classical
  have h : ∀ k, β (b k) (b k) =
      ∑ j, ∑ l, (⟪e j, b k⟫_ℝ * ⟪b k, e l⟫_ℝ) * β (e l) (e j) := by
    intro k
    conv_lhs => rw [← e.sum_repr' (b k)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (e l) (b k)]
    ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, b.sum_inner_mul_inner]
  simp [OrthonormalBasis.inner_eq_ite]

theorem Orientation.curl_eq_sum_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 3)] (o : Orientation ℝ V (Fin 3))
    (A : V →ₗ[ℝ] V) (b : OrthonormalBasis (Fin 3) ℝ V) (hb : b.toBasis.orientation = o) :
    o.curl A = ∑ i : Fin 3, (⟪A (b i), b (i + 1)⟫_ℝ - ⟪A (b (i + 1)), b i⟫_ℝ) • b (i + 2) := by
  have key : ∀ (w : V) (c : OrthonormalBasis (Fin 3) ℝ V), c.toBasis.orientation = o →
      ⟪∑ i : Fin 3, (⟪A (c i), c (i + 1)⟫_ℝ - ⟪A (c (i + 1)), c i⟫_ℝ) • c (i + 2), w⟫_ℝ =
        ∑ k, o.volumeForm ![c k, A (c k), w] := by
    intro w c hc
    classical
    simp only [o.volumeForm_robust c hc, Module.Basis.det_apply, Matrix.det_fin_three,
      Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, Fin.sum_univ_three]
    simp
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm (c _) (A (c _))]
    ring
  refine ext_inner_right ℝ fun w => ?_
  let e := o.finOrthonormalBasis three_pos (Fact.out : Module.finrank ℝ V = 3)
  have he : e.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => o.volumeForm ![u, A v, w])
    (fun u₁ u₂ v => o.volumeForm.toMultilinearMap.cons_add _ _ _)
    (fun c u v => o.volumeForm.toMultilinearMap.cons_smul _ _ _)
    (fun u v₁ v₂ => by
      rw [map_add]
      exact (o.volumeForm.curryLeft u).toMultilinearMap.cons_add _ _ _)
    (fun c u v => by
      rw [map_smul]
      exact (o.volumeForm.curryLeft u).toMultilinearMap.cons_smul _ _ _)
  have hcurl : o.curl A =
      ∑ i : Fin 3, (⟪A (e i), e (i + 1)⟫_ℝ - ⟪A (e (i + 1)), e i⟫_ℝ) • e (i + 2) := rfl
  rw [hcurl, key w e he, key w b hb]
  exact OrthonormalBasis.sum_bilin_self_eq β e b

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

def divergence (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (cov X x : TangentSpace I x →ₗ[ℝ] TangentSpace I x)

theorem apply_sum_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {ι : Type*} (s : Finset ι) (e : ι → Π x : M, TangentSpace I x) (f : ι → M → ℝ) {x : M}
    (hf : ∀ j, MDiffAt (f j) x) (he : ∀ j, MDiffAt (T% (e j)) x) (v : TangentSpace I x) :
    cov (fun y => ∑ j ∈ s, f j y • e j y) x v =
      ∑ j ∈ s, (f j x • cov (e j) x v + mvfderiv I (f j) x v • e j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y => ∑ j ∈ (∅ : Finset ι), f j y • e j y) = 0 := by
      funext y
      simp
    rw [h0, cov.zero]
    simp
  | insert i s hi ih =>
    have h1 : MDiffAt (T% (f i • e i)) x := (hf i).smul_section (he i)
    have h2 : MDiffAt (T% (fun y => ∑ j ∈ s, f j y • e j y)) x :=
      MDifferentiableAt.sum_section fun j _ => (hf j).smul_section (he j)
    have hsplit : (fun y => ∑ j ∈ insert i s, f j y • e j y) =
        (f i • e i) + (fun y => ∑ j ∈ s, f j y • e j y) := by
      funext y
      simp [Finset.sum_insert hi]
    rw [hsplit, cov.isCovariantDerivativeOnUniv.add h1 h2, add_apply, ih,
      cov.isCovariantDerivativeOnUniv.leibniz (he i) (hf i), Finset.sum_insert hi]
    simp

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem divergence_eq_sum_inner {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.divergence X x = ∑ i, ⟪cov X x (e i), e i⟫_ℝ := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  rfl

variable [∀ x : M, Fact (Module.finrank ℝ (TangentSpace I x) = 3)]

def curl (o : Π x : M, Orientation ℝ (TangentSpace I x) (Fin 3))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X : Π x : M, TangentSpace I x) : Π x : M, TangentSpace I x :=
  fun x => (o x).curl (cov X x : TangentSpace I x →ₗ[ℝ] TangentSpace I x)

end Metric

end CovariantDerivative
