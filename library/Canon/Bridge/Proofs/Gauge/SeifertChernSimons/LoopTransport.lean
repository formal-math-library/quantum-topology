import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.OuterGauge
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Covering.TransportGluing

/-!
# The transport of a flat connection along smooth curves

A solution of `g' = g A(c')` along a smooth curve `c` gives the transport of the curve, so along
a curve on which the connection has one axis it is a rotation about that axis.  The loops of a
periodic square have conjugate transports.

## Main results

* `Gauge.IsTransport.toFun_eq_of_hasDerivAt`, `Gauge.IsTransport.toFun_eq_conjRotation`.
* `PathTransport.exists_conj_of_periodic`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The transport seen on the parameters of a map. -/
def alongMap (τ : PathTransport X G) {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) :
    PathTransport Y G where
  toFun γ := τ.toFun (γ.map f.continuous)
  map_trans γ γ' := by rw [Path.map_trans, τ.map_trans]
  map_homotopic hγ := τ.map_homotopic (hγ.map f)

/-- The loops of a square periodic in the second coordinate have conjugate transports. -/
theorem exists_conj_of_periodic (τ : PathTransport X G) (H : C(ℝ × ℝ, X))
    (hper : ∀ u, H (u, 1) = H (u, 0)) (u u' : ℝ) {x y x' y' : X} (γ : Path x y)
    (hγ : ∀ t : unitInterval, γ t = H (u, t)) (γ' : Path x' y')
    (hγ' : ∀ t : unitInterval, γ' t = H (u', t)) :
    ∃ w : G, τ.toFun γ' = w⁻¹ * τ.toFun γ * w := by
  let P := τ.alongMap H
  let side : ∀ v : ℝ, Path (v, (0 : ℝ)) (v, (1 : ℝ)) := fun v =>
    (Path.refl v).prod (Path.segment (0 : ℝ) 1)
  let across : ∀ s : ℝ, Path (u, s) (u', s) := fun s => (Path.segment u u').prod (Path.refl s)
  have hside : ∀ v (t : unitInterval), side v t = (v, (t : ℝ)) := fun v t => by
    simp [side, Path.segment_apply, AffineMap.lineMap_apply_module]
  have h := P.map_homotopic (SimplyConnectedSpace.paths_homotopic
    ((side u).trans (across 1)) ((across 0).trans (side u')))
  rw [P.map_trans, P.map_trans] at h
  have e : P.toFun (across 1) = P.toFun (across 0) := τ.toFun_congr _ _ fun t => hper _
  have e₁ : P.toFun (side u) = τ.toFun γ := τ.toFun_congr _ _ fun t => by
    simp [hγ, Path.map_coe, hside]
  have e₂ : P.toFun (side u') = τ.toFun γ' := τ.toFun_congr _ _ fun t => by
    simp [hγ', Path.map_coe, hside]
  refine ⟨P.toFun (across 0), ?_⟩
  rw [← e₁, ← e₂, mul_assoc, eq_inv_mul_iff_mul_eq, ← h, e]

end PathTransport

namespace Gauge

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- **The transport along a curve solves `g' = g A(c')`.** -/
theorem IsTransport.toFun_eq_of_hasDerivAt (hA : A.IsFlat) (hτ : IsTransport A τ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {g : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    (hg : ∀ s, HasDerivAt (fun s => (g s : Matrix (Fin 2) (Fin 2) ℂ))
      ((g s : Matrix (Fin 2) (Fin 2) ℂ) * A (c s) ![mfderiv 𝓘(ℝ, ℝ) I c s 1]) s)
    {x y : M} (γ : Path x y) (hγ : ∀ t : unitInterval, γ t = c t) :
    τ.toFun γ = (g 0)⁻¹ * g 1 := by
  let f : C(ℝ, M) := ⟨c, hc.continuous⟩
  let P := τ.alongMap f
  have hP : P.IsPotentialOn univ g := by
    have hloc : ∀ s₀ : ℝ, ∃ J : Set ℝ, IsOpen J ∧ s₀ ∈ J ∧ P.IsPotentialOn J g := fun s₀ => by
      obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA (c s₀)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc.continuous) s₀ hxU
      refine ⟨Metric.ball s₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
      set q := fun s : ℝ => (h (c s) : Matrix (Fin 2) (Fin 2) ℂ) *
        star (g s : Matrix (Fin 2) (Fin 2) ℂ)
      have hq : ∀ s ∈ Metric.ball s₀ ε, HasDerivAt q 0 s := fun s hs => by
        have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) I c s := hc.mdifferentiableAt (by simp)
        have hm := (hh.hasMFDerivAt (hball hs)).comp s hc'.hasMFDerivAt
        let L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
            (fun s => (h (c s) : Matrix (Fin 2) (Fin 2) ℂ)) s
        have hd : HasFDerivAt (fun s => (h (c s) : Matrix (Fin 2) (Fin 2) ℂ)) L s :=
          hasMFDerivAt_iff_hasFDerivAt.1 hm.mdifferentiableAt.hasMFDerivAt
        have hd' : HasDerivAt (fun s => (h (c s) : Matrix (Fin 2) (Fin 2) ℂ))
            ((h (c s) : Matrix (Fin 2) (Fin 2) ℂ) * A (c s) ![mfderiv 𝓘(ℝ, ℝ) I c s 1]) s :=
          hd.hasDerivAt.congr_deriv
            ((congrArg (fun T => T (1 : ℝ)) hm.mfderiv).trans (hh.deriv_eq _ (hball hs) _))
        refine (hd'.mul (hg s).star).congr_deriv ?_
        rw [star_mul, star_connection_apply]
        noncomm_ring
      have hconst : ∀ a ∈ Metric.ball s₀ ε, ∀ b ∈ Metric.ball s₀ ε, q a = q b :=
        fun a ha b hb => Metric.isOpen_ball.is_const_of_deriv_eq_zero
          (convex_ball s₀ ε).isPreconnected
          (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => (hq s hs).deriv) ha hb
      intro a b δ hδ
      have ha : a ∈ Metric.ball s₀ ε := by simpa using hδ 0
      have hb : b ∈ Metric.ball s₀ ε := by simpa using hδ 1
      have e : h (c a) * (g a)⁻¹ = h (c b) * (g b)⁻¹ :=
        Subtype.ext (hconst a ha b hb)
      show τ.toFun (δ.map f.continuous) = _
      rw [hτ hU hh (δ.map f.continuous) fun t => hball (hδ t)]
      show (h (c a))⁻¹ * h (c b) = _
      rw [eq_mul_inv_iff_mul_eq.1 e.symm |>.symm]
      group
    choose J hJo hmem hJ using hloc
    rw [show (univ : Set ℝ) = ⋃ s, J s from
      (iUnion_eq_univ_iff.2 fun s => ⟨s, hmem s⟩).symm]
    exact PathTransport.IsPotentialOn.iUnion hJo hJ
  rw [τ.toFun_congr γ ((Path.segment (0 : ℝ) 1).map f.continuous) fun t => by
    simp [hγ, f, Path.segment_apply, AffineMap.lineMap_apply_module]]
  exact hP (Path.segment (0 : ℝ) 1) fun _ => mem_univ _

/-- Along a curve with a constant speed about one axis the transport is the rotation. -/
theorem IsTransport.toFun_eq_conjRotation (hA : A.IsFlat) (hτ : IsTransport A τ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {v : Matrix (Fin 2) (Fin 2) ℂ}
    (hv : v ∈ specialUnitaryGroup (Fin 2) ℂ) {r : ℝ}
    (hr : ∀ s, A (c s) ![mfderiv 𝓘(ℝ, ℝ) I c s 1] = r • conjAxis v)
    {x y : M} (γ : Path x y) (hγ : ∀ t : unitInterval, γ t = c t) :
    (τ.toFun γ : Matrix (Fin 2) (Fin 2) ℂ) = conjRotation v r := by
  let g : ℝ → specialUnitaryGroup (Fin 2) ℂ := fun s =>
    ⟨conjRotation v (r * s), conjRotation_mem hv _⟩
  have hvu := (Matrix.mem_specialUnitaryGroup_iff.1 hv).1
  have hv' : vᴴ * v = 1 := Matrix.mem_unitaryGroup_iff'.1 hvu
  have hg : ∀ s, HasDerivAt (fun s => (g s : Matrix (Fin 2) (Fin 2) ℂ))
      ((g s : Matrix (Fin 2) (Fin 2) ℂ) * A (c s) ![mfderiv 𝓘(ℝ, ℝ) I c s 1]) s := fun s => by
    have hR : HasDerivAt (fun s => diagonalRotation (r * s)) (r • (diagonalRotation (r * s) * suAxis))
        s := by
      have he : ∀ i j, HasDerivAt (fun s => diagonalRotation (r * s) i j)
          ((r • (diagonalRotation (r * s) * suAxis)) i j) s := fun i j =>
        ((hasFDerivAt_axisRotation_comp ((hasDerivAt_id' s).const_mul r).hasFDerivAt i j)
          |>.hasDerivAt).congr_deriv (by simp)
      have e : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X = ∑ i, ∑ j, X i j • Matrix.single i j 1 :=
        fun X => by simpa using Matrix.matrix_eq_sum_single X
      rw [e (r • (diagonalRotation (r * s) * suAxis)), funext fun s => e (diagonalRotation (r * s))]
      exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (he i j).smul_const _
    refine ((hR.const_mul v).mul_const vᴴ).congr_deriv ?_
    rw [hr, show (g s : Matrix (Fin 2) (Fin 2) ℂ) = v * diagonalRotation (r * s) * vᴴ from rfl,
      conjAxis]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    congr 2
    rw [← mul_assoc vᴴ v, hv', one_mul]
  rw [hτ.toFun_eq_of_hasDerivAt hA hc hg γ hγ,
    show g 0 = 1 from Subtype.ext (by simp [g, conjRotation_zero hvu]), inv_one, one_mul]
  simp [g]

end Gauge

end
