/-
Points and turns in the projective plane.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Base
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Surface.Homogeneous
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane

/-!
# Points and turns in the projective plane

Finitely many points of the projective plane are moved to `0, 1, …, n - 1` in the disc at the
pole, and off the pole the square of the direction from the pole is a map to the circle.

## Main results

* `Manifold3.exists_homeomorph_projectivePlane_nat`: finitely many points.
* `Manifold3.exists_projective_turn`: the square of the direction.
-/

open Set Function Metric Topology
open Canon (RealProjectivePlane)
open Canon.RealProjectivePlane (mk mk_eq_mk_iff mk_neg)
open Canon.Witnesses.ProjectiveBand (pole)

noncomputable section

namespace Manifold3

/-- Finitely many points of a projective plane are carried to `0, 1, …, n - 1` in the disc. -/
theorem exists_homeomorph_projectivePlane_nat {B : Type*} [TopologicalSpace B]
    (h : B ≃ₜ RealProjectivePlane) {n : ℕ} {x : Fin n → B} (hx : Injective x) :
    ∃ h' : B ≃ₜ RealProjectivePlane, ∀ k, h' (x k) = projectiveDisc ((k : ℕ) : ℂ) := by
  have hC : ∀ z : ℂ, Surface.IsPlanarAt z := fun z =>
    (Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
      (Surface.isPlanarAt_euclideanSpace _)
  have hS : ∀ y : RealProjectivePlane, Surface.IsPlanarAt y := fun y => by
    obtain ⟨g, hg⟩ := exists_homeomorph_projectivePlane_eq (Homeomorph.refl RealProjectivePlane) y
    have h1 := ((hC 0).map isOpenEmbedding_projectiveDisc).map g.symm.isOpenEmbedding
    rwa [projectiveDisc_zero, ← hg, Homeomorph.symm_apply_apply] at h1
  have := Canon.RealProjectivePlane.t2Space
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  have : ConnectedSpace RealProjectivePlane :=
    Canon.RealProjectivePlane.surjective_mk.connectedSpace Canon.RealProjectivePlane.continuous_mk
  obtain ⟨g, hg⟩ := Surface.exists_homeomorph_map_family hS (Fin n) (fun k => h (x k))
    (fun k => projectiveDisc ((k : ℕ) : ℂ)) (h.injective.comp hx) fun i j hij =>
      Fin.ext (Nat.cast_injective (isOpenEmbedding_projectiveDisc.injective hij))
  exact ⟨h.trans g, hg⟩

/-- Off the pole the square of the direction from the pole is continuous; in the disc it is the
square of the direction from the centre. -/
theorem exists_projective_turn :
    ∃ ε : RealProjectivePlane → Circle, ContinuousOn ε {mk pole}ᶜ ∧
      ∀ v : ℂ, v ≠ 0 → ε (projectiveDisc v) = Jordan.dir v ^ 2 := by
  let ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun y =>
    ⟨(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hξn : ∀ y, ξ (-y) = -ξ y := fun y => by apply Complex.ext <;> rfl
  have hneg : ∀ z : ℂ, Jordan.dir (-z) ^ 2 = Jordan.dir z ^ 2 := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [neg_zero]
    · refine Circle.ext ?_
      simp [Jordan.coe_dir hz, Jordan.coe_dir (neg_ne_zero.2 hz), neg_div]
  let ε : RealProjectivePlane → Circle := Quot.lift (fun y => Jordan.dir (ξ y) ^ 2) (by
    rintro y z (rfl | rfl)
    · rfl
    · exact (congrArg (fun w => Jordan.dir w ^ 2) (hξn _)).trans (hneg _))
  have hεmk : ∀ y, ε (mk y) = Jordan.dir (ξ y) ^ 2 := fun y => rfl
  refine ⟨ε, fun b hb => ContinuousAt.continuousWithinAt ?_, fun v hv => ?_⟩
  · obtain ⟨y, rfl⟩ := Canon.RealProjectivePlane.surjective_mk b
    refine Canon.RealProjectivePlane.isOpenQuotientMap_mk.continuousAt_comp_iff.1 ?_
    have hy : ξ y ≠ 0 := fun h0 => hb (by
      have h1 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := congrArg Complex.re h0
      have h2 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.im h0
      have hn := mem_sphere_zero_iff_norm.1 y.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
      simp only [Real.norm_eq_abs, sq_abs, h1, h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, sq_eq_one_iff] at hn
      refine mk_eq_mk_iff.2 ?_
      rcases hn with h3 | h3
      · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i <;> simp [pole, h1, h2, h3]
      · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i <;> simp [pole, h1, h2, h3])
    have hco : ∀ i, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (y : EuclideanSpace ℝ (Fin 3)) i :=
      fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hc : Continuous ξ :=
      Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))
    exact ((Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hy)).comp
      hc.continuousAt).pow 2
  · show ε (mk (hemisphere v)) = _
    rw [hεmk]
    have hk : (0 : ℝ) < (√(1 + ‖v‖ ^ 2))⁻¹ := by positivity
    have e : ξ (hemisphere v) = ((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * v := by
      apply Complex.ext <;> simp [ξ, hemisphere]
    rw [e]
    generalize (√(1 + ‖v‖ ^ 2))⁻¹ = k at hk ⊢
    refine congrArg (· ^ 2) (Circle.ext ?_)
    rw [Jordan.coe_dir (mul_ne_zero (Complex.ofReal_ne_zero.2 hk.ne') hv), Jordan.coe_dir hv,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hk.ne')]

end Manifold3
