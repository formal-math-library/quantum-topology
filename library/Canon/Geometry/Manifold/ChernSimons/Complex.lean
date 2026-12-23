import Canon.Geometry.Manifold.ChernSimons.Wilson
import Canon.Topology.ThreeManifold.QuantumInvariant.Basic
import Canon.Geometry.Manifold.ChernSimons.PhaseSpace
import Canon.Geometry.Manifold.ChernSimons.HalfDensitySpace
import Canon.Geometry.Manifold.ChernSimons.Perturbative
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.VectorBundle.Hom


open Set Bundle Filter Complex LaurentPolynomial
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

def liouvilleForm (p : TotalSpace (E →L[ℝ] ℝ) fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p →L[ℝ] ℝ :=
  (p.2 : TangentSpace I p.proj →L[ℝ] ℝ).comp
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ) _) p)

end Manifold

namespace ChernSimons

def torusCotangentEquiv : ℂˣ × ℂˣ ≃ (Circle × Circle) × (ℝ × ℝ) where
  toFun p := ((Circle.exp (arg p.1), Circle.exp (arg p.2)),
    (Real.log ‖(p.2 : ℂ)‖, -Real.log ‖(p.1 : ℂ)‖))
  invFun q :=
    (Units.mk0 ((Real.exp (-q.2.2) : ℂ) * q.1.1) (mul_ne_zero (by exact_mod_cast
      (Real.exp_pos _).ne') (Circle.coe_ne_zero _)),
    Units.mk0 ((Real.exp q.2.1 : ℂ) * q.1.2) (mul_ne_zero (by exact_mod_cast
      (Real.exp_pos _).ne') (Circle.coe_ne_zero _)))
  left_inv p := by
    have key (l : ℂˣ) :
        ((Real.exp (Real.log ‖(l : ℂ)‖) : ℝ) : ℂ) * (Circle.exp (arg l) : ℂ) = l := by
      rw [Real.exp_log (norm_pos_iff.2 l.ne_zero), Circle.coe_exp, norm_mul_exp_arg_mul_I]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · simpa only [Units.val_mk0, neg_neg] using key p.1
    · simpa only [Units.val_mk0] using key p.2
  right_inv q := by
    have key (a : Circle) (r : ℝ) : Circle.exp (arg ((Real.exp r : ℂ) * a)) = a ∧
        Real.log ‖(Real.exp r : ℂ) * a‖ = r := by
      refine ⟨by rw [arg_real_mul _ (Real.exp_pos r), Circle.exp_arg], ?_⟩
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos r), Real.log_exp]
    refine Prod.ext (Prod.ext (key _ _).1 (key _ _).1) (Prod.ext (key _ _).2 ?_)
    change -Real.log ‖(Real.exp (-q.2.2) : ℂ) * q.1.1‖ = q.2.2
    rw [(key _ _).2, neg_neg]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (P : Type*)
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [SigmaCompactSpace P]
  {n : ℕ}

/-- The quantum Hilbert space of a Chern–Simons theory with complex gauge group, whose phase space is
the manifold `P` of dimension `n`: the Hilbert space of square-integrable half-densities on `P`. It
is the completion of the space of continuous half-densities which vanish outside a compact set, for
the inner product `⟪ψ, φ⟫ = ∫_P conj ψ · φ`.

See more: gukov-a-polynomial p.35
Convention: the source speaks of a space of half-densities on `P` and leaves its refinement open; here it is the space of the square-integrable ones; `P` may be any smooth manifold, that of the source being the phase space of flat connections where it is smooth. -/
def quantumHilbertSpace (h : Module.finrank ℝ E = n) : Type _ :=
  UniformSpace.Completion (ComplementaryLemmas.CompactHalfDensity I P h)
deriving NormedAddCommGroup, InnerProductSpace ℂ

end ChernSimons

structure HalfEdgeTrivalentGraph where
  Vertex : Type
  Edge : Type
  [fintypeVertex : Fintype Vertex]
  [fintypeEdge : Fintype Edge]
  [decidableEqEdge : DecidableEq Edge]
  ends : Edge × Fin 2 ≃ Vertex × Fin 3

attribute [instance] HalfEdgeTrivalentGraph.fintypeVertex HalfEdgeTrivalentGraph.fintypeEdge
  HalfEdgeTrivalentGraph.decidableEqEdge

def HalfEdgeTrivalentGraph.toTrivalentGraph (Γ : HalfEdgeTrivalentGraph) [DecidableEq Γ.Vertex] :
    TrivalentGraph Γ.Vertex Γ.Edge where
  ends e := s((Γ.ends (e, 0)).1, (Γ.ends (e, 1)).1)
  valence_eq_three v := by
    have h (x : Sym2 Γ.Vertex) (a b : Γ.Vertex) (hx : x = s(a, b)) :
        x.toMultiset.count v = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      subst hx
      change Multiset.count v (a ::ₘ {b}) = _
      rw [Multiset.count_cons, Multiset.count_singleton, add_comm]
    simp only [h _ _ _ rfl]
    calc ∑ e, ((if v = (Γ.ends (e, 0)).1 then 1 else 0) +
          (if v = (Γ.ends (e, 1)).1 then 1 else 0))
        = ∑ x : Γ.Edge × Fin 2, if v = (Γ.ends x).1 then 1 else 0 := by
          rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]
      _ = ∑ y : Γ.Vertex × Fin 3, if v = y.1 then 1 else 0 :=
          Γ.ends.sum_comp fun y ↦ if v = y.1 then 1 else 0
      _ = 3 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

def HalfEdgeTrivalentGraph.contraction (Γ : HalfEdgeTrivalentGraph) {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (Q : LinearMap.BilinForm ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  ∑ c : Γ.Edge → Fin 2 → ι,
    let idx := fun s ↦ c (Γ.ends.symm s).1 (Γ.ends.symm s).2
    (∏ e, (LinearMap.BilinForm.toMatrix b Q)⁻¹ (c e 0) (c e 1)) *
      ∏ v, T (b (idx (v, 0))) (b (idx (v, 1))) (b (idx (v, 2)))

def LaurentPolynomial.evalKashaev (N : ℕ) : ℤ[T;T⁻¹] →+* ℂ :=
  eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (π * I / (2 * N))) (exp_ne_zero _))

open Classical in
def FramedLink.normalizedColoredJonesLaurent (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)}) (N : ℕ) : ℤ[T;T⁻¹] :=
  if h : FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ≠ 0 ∧
      FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ∣ K.coloredJonesUniform o fr N
  then h.2.choose else 0

def ChernSimons.HasRatioLimit (J : ℕ → ℂ) : Prop :=
  ∃ r, Tendsto (fun N ↦ J (N + 1) / J N) atTop (nhds r)

open Classical in
def ChernSimons.chernSimonsOfAsymptotics (J : ℕ → ℂ) : AddCircle (π ^ 2) :=
  if h : ChernSimons.HasRatioLimit J then ((2 * π * (log h.choose).im : ℝ) : AddCircle (π ^ 2))
  else 0

def FramedLink.chernSimonsViaColoredJones (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)}) : AddCircle (π ^ 2) :=
  ChernSimons.chernSimonsOfAsymptotics fun N ↦
    LaurentPolynomial.evalKashaev N (K.normalizedColoredJonesLaurent o fr N)
