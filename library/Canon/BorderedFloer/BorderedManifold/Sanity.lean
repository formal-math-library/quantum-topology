import Canon.BorderedFloer.BorderedManifold
import Canon.BorderedFloer.PointedMatchedCircle.Sanity
import Canon.BorderedFloer.Models.BallGluing
import Canon.Lemmas.BorderedFloer.TorusSurface
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FurtherTheory.BorderedPairing.FramedEquivalence
import Canon.Lemmas.FurtherTheory.BorderedPairing.SphereGluing
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Models.ClosedBallDouble
import Canon.Manifold.Models.ClosedBallRadial
import Canon.Manifold.OrientedHomeomorphic.Sanity
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Mathlib.Tactic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for the surface of a pointed matched circle and for bordered manifolds

* Points of the disc are identified only on the boundary circle; paired sides are glued backwards;
  the circle with alternating pairs gives the torus, the circle with no points the sphere.
* Conjugation is a homeomorphism `F(Z) → F(-Z)`.
* Equivalence of bordered manifolds is symmetric and transitive, carries boundary onto boundary,
  and tells the two orientations apart.  Diffeomorphisms that preserve orientation and the
  parametrisations are equivalences.
* The closed three-ball, its sphere parametrised by the disc of a circle with no points, is a
  bordered manifold; with the other orientation, or a parametrisation that misses points or is not
  continuous, it is not, nor is the ball without its centre or with a closed component beside it.
* The solid torus, parametrised by an integer matrix on the angles of its boundary, is a bordered
  manifold when the determinant is one, not when it is minus one.  Two such parametrisations are
  equivalent when the same curve bounds a disc in both, and not otherwise.
* The three-sphere is glued from two closed three-balls, and from two solid tori when the meridian
  of each is the longitude of the other, not for other parametrisations; and with the opposite
  orientation of the sphere nothing glues.  A glued manifold is connected, so nothing glues to a
  manifold with a component that the pieces do not meet.  The inclusion of a ball is none any more
  after a homeomorphism which fixes the boundary but is no immersion, or not smooth, at the centre.
-/

namespace BorderedFloer.BorderedManifoldTest

open scoped Manifold ContDiff Real Topology
open Set Module BorderedFloer BorderedFloer.PointedMatchedCircle BorderedFloer.BallModel
open Manifold (ClosedBall)
open BorderedFloer.TorusSurface (square_side toSquare toSquare_surjective continuous_toSquare
  squareCoord abs_squareCoord torusMap_glued mk_eq_of_torusMap)

variable {k : ℕ}

/-- The point of the closed disc with the given norm bound. -/
def discPoint (z : ℂ) (h : ‖z‖ ≤ 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨z, mem_closedBall_zero_iff.2 h⟩

/-- The points of a side lie on the unit circle. -/
theorem norm_sidePoint {n : ℕ} (p : Fin n) (u : ℝ) : ‖sidePoint p u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Two points with the same image are equal or both on the boundary circle. -/
theorem eq_or_boundary (Z : PointedMatchedCircle k) {x y : Metric.closedBall (0 : ℂ) 1}
    (h : (Surface.mk x : Z.Surface) = Surface.mk y) : x = y ∨ ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1 := by
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel a b hab => exact Or.inr (TorusSurface.norm_eq_one_of_isGlued hab)
  | refl a => exact Or.inl rfl
  | symm a b hab ih => exact (ih (Quot.eqvGen_sound hab)).imp Eq.symm fun p => ⟨p.2, p.1⟩
  | trans a b c hab hbc ih1 ih2 =>
    rcases ih1 (Quot.eqvGen_sound hab) with rfl | h1 <;>
      rcases ih2 (Quot.eqvGen_sound hbc) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩

/-- The surface is compact. -/
theorem surface_compact (Z : PointedMatchedCircle k) : CompactSpace Z.Surface :=
  Quot.compactSpace

/-- A side is glued to the side of the partner, backwards. -/
theorem sides_glued (Z : PointedMatchedCircle k) (p : Fin (4 * k)) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (Surface.mk (discPoint (sidePoint p u) (norm_sidePoint p u).le) : Z.Surface) =
      Surface.mk (discPoint (sidePoint (Z.partner p) (1 - u)) (norm_sidePoint _ _).le) :=
  Quot.sound (Or.inl ⟨p, u, hu, rfl, rfl⟩)

/-- All vertices of the polygon are one point. -/
theorem vertices_glued (Z : PointedMatchedCircle k) (p q : Fin (4 * k)) :
    (Surface.mk (discPoint (sidePoint p 0) (norm_sidePoint p 0).le) : Z.Surface) =
      Surface.mk (discPoint (sidePoint q 0) (norm_sidePoint q 0).le) := by
  have h : ∀ p : Fin (4 * k), sidePoint p 0 ^ (4 * k) = 1 := fun p => by
    have hk : ((4 * k : ℕ) : ℂ) ≠ 0 := by
      have := p.2
      exact_mod_cast show 4 * k ≠ 0 by omega
    rw [sidePoint, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(p : ℕ), ?_⟩
    push_cast at hk ⊢
    have hk' : (k : ℂ) ≠ 0 := right_ne_zero_of_mul hk
    field_simp
    simp
  exact Quot.sound (Or.inr ⟨norm_sidePoint p 0, h p, norm_sidePoint q 0, h q⟩)

/-- The centre is no point of the boundary, so the surface is not a point. -/
theorem centre_ne_boundary (Z : PointedMatchedCircle k) :
    Surface.polar Z 0 0 ≠ Surface.polar Z 1 0 := by
  rw [Surface.polar, Surface.polar, dif_pos (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1),
    dif_pos (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
  intro h
  rcases eq_or_boundary Z h with h' | ⟨h', -⟩
  · simpa using congrArg Subtype.val h'
  · simp at h'

/-- With no points, the whole boundary circle is one point. -/
theorem sphere_boundary_point (t t' : ℝ) :
    Surface.polar PointedMatchedCircleTest.sphere 1 t =
      Surface.polar PointedMatchedCircleTest.sphere 1 t' := by
  simp only [Surface.polar, dif_pos (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
  refine Quot.sound (Or.inr ⟨?_, pow_zero _, ?_, pow_zero _⟩) <;>
    simp [-Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The middle of a side is glued to the middle of the partner side: the core of a handle closes
up. -/
theorem core_closes (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Surface.polar Z 1 (((p : ℝ) + 1 / 2) / (4 * k)) =
      Surface.polar Z 1 (((Z.partner p : ℝ) + 1 / 2) / (4 * k)) := by
  simp only [Surface.polar, dif_pos (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
  refine Quot.sound (Or.inl ⟨p, 1 / 2, by norm_num, ?_, ?_⟩) <;>
    simp only [sidePoint] <;> push_cast <;> ring_nf

/-- The marked circle starts at the basepoint and closes up. -/
theorem markedCircle_one (Z : PointedMatchedCircle k) :
    Surface.markedCircle Z 1 = Surface.markedCircle Z 0 := by
  simp only [Surface.markedCircle, Surface.polar,
    dif_pos (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  refine congrArg Surface.mk (Subtype.ext ?_)
  simp [Complex.exp_two_pi_mul_I]

/-- Conjugation of the disc reverses the turn. -/
theorem conj_polar (Z : PointedMatchedCircle k) (r t : ℝ) :
    Surface.conj Z (Surface.polar Z r t) = Surface.polar Z.reverse r (-t) := by
  by_cases h : r ∈ Icc (0 : ℝ) 1
  · simp only [Surface.polar, dif_pos h]
    refine congrArg Surface.mk (Subtype.ext ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    push_cast
    ring_nf
  · simp only [Surface.polar, dif_neg h]
    exact congrArg Surface.mk (Subtype.ext (by simp))

/-- Conjugation is continuous and onto. -/
theorem conj_continuous_surjective (Z : PointedMatchedCircle k) :
    Continuous (Surface.conj Z) ∧ Function.Surjective (Surface.conj Z) := by
  refine ⟨continuous_quot_lift _ (continuous_quot_mk.comp
    ((Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _)), fun y => ?_⟩
  induction y using Quot.ind with
  | mk w =>
    refine ⟨Surface.mk ⟨(starRingEnd ℂ) (w : ℂ), ?_⟩,
      congrArg Surface.mk (Subtype.ext (Complex.conj_conj _))⟩
    rw [mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.1 w.2

/-- Conjugation is a homeomorphism: its inverse is conjugation of the disc again. -/
theorem conj_homeomorph (Z : PointedMatchedCircle k) :
    ∃ h : Z.Surface ≃ₜ Z.reverse.Surface, ⇑h = Surface.conj Z := by
  have hp : ∀ p, Z.partner p.rev = (Z.reverse.partner p).rev := fun p => by
    rw [← Fin.rev_inj, Fin.rev_rev, ← partner_reverse, Fin.rev_rev]
  let back : Z.reverse.Surface → Z.Surface := Quot.lift
    (fun x => Surface.mk ⟨(starRingEnd ℂ) (x : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_conj]
      exact mem_closedBall_zero_iff.1 x.2⟩) (by
    rintro x y (⟨p, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩)
    · refine Quot.sound (Or.inl ⟨p.rev, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩)
      · simp only [hx, conj_sidePoint]
      · simp only [hy, conj_sidePoint, hp, sub_sub_cancel]
    · exact Quot.sound (Or.inr ⟨by simpa using hx, by simp [← map_pow, hx'],
        by simpa using hy, by simp [← map_pow, hy']⟩))
  have hc : ∀ {α β : Metric.closedBall (0 : ℂ) 1}, (α : ℂ) = (starRingEnd ℂ) ((starRingEnd ℂ) β) →
      α = β := fun h => Subtype.ext (h.trans (Complex.conj_conj _))
  refine ⟨{
    toFun := Surface.conj Z
    invFun := back
    left_inv := fun q => Quot.inductionOn q fun x => congrArg Surface.mk (hc rfl)
    right_inv := fun q => Quot.inductionOn q fun x => congrArg Surface.mk (hc rfl)
    continuous_toFun := (conj_continuous_surjective Z).1
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
      ((Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _)) }, rfl⟩

/-! ### The three-ball -/

/-- The parametrisation of the boundary of the ball by the sphere of the empty circle. -/
noncomputable def ballBoundary : PointedMatchedCircleTest.sphere.Surface → ClosedBall 3 :=
  Quot.lift (fun x => capPoint (x : ℂ)) fun x y h => ClosedBall.ext (by
    obtain ⟨hx, hy⟩ := TorusSurface.norm_eq_one_of_isGlued h
    exact (capVec_of_norm_one hx).trans (capVec_of_norm_one hy).symm)

/-- On a circle around the centre the parametrisation is that of the sphere. -/
theorem ballBoundary_polar {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ballBoundary (Surface.polar _ r t) =
      capPoint ((r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) := by
  rw [Surface.polar, dif_pos hr]
  rfl

/-- The parametrisation is an embedding onto the sphere. -/
theorem ballBoundary_spec :
    Topology.IsEmbedding ballBoundary ∧ range ballBoundary = (𝓡∂ 3).boundary (ClosedBall 3) := by
  have hc : Continuous ballBoundary :=
    continuous_quot_lift _ (continuous_capPoint.comp continuous_subtype_val)
  have hi : Function.Injective ballBoundary := by
    intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        intro h
        rcases eq_or_norm_one_of_capVec_eq (mem_closedBall_zero_iff.1 x.2)
          (mem_closedBall_zero_iff.1 y.2) (congrArg ClosedBall.val h) with e | ⟨e, e'⟩
        · exact congrArg _ (Subtype.ext e)
        · exact Quot.sound (Or.inr ⟨e, pow_zero _, e', pow_zero _⟩)
  have := surface_compact PointedMatchedCircleTest.sphere
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding, Set.ext fun y => ?_⟩
  rw [ClosedBall.boundary_eq]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quot.ind with
    | mk x => exact norm_capVec _
  · intro hy
    obtain ⟨z, hz, e⟩ := exists_capVec_eq hy
    exact ⟨Surface.mk (discPoint z hz), ClosedBall.ext e⟩

/-- Small circles around the centre, in the chart at the centre, are circles with the same
turn. -/
theorem ballBoundary_chart {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (t : ℝ) :
    ballBoundary (Surface.polar _ r t) ∈
        (extChartAt (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))).source ∧
    ∃ μ : ℝ, 0 < μ ∧
      (⟨(extChartAt (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))
            (ballBoundary (Surface.polar _ r t)) -
          extChartAt (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))
            (ballBoundary (Surface.polar _ 0 0))) 1,
        (extChartAt (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))
            (ballBoundary (Surface.polar _ r t)) -
          extChartAt (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))
            (ballBoundary (Surface.polar _ 0 0))) 2⟩ : ℂ) =
        (μ : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
  rw [ballBoundary_polar (r := r) (by constructor <;> linarith [hr.1, hr.2]),
    ballBoundary_polar (r := (0 : ℝ)) (by norm_num), Complex.ofReal_zero, zero_mul]
  set z : ℂ := (r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.1.le]
  have hsrc : ∀ w : ℂ, 0 ≤ (capPoint w).val 0 →
      capPoint w ∈ (ClosedBall.chart (LinearIsometryEquiv.refl ℝ E3)).source := fun w hw =>
    ClosedBall.ne_pole_of_nonneg hw
  have h0 : 0 ≤ (capPoint (0 : ℂ)).val 0 := (capVec_zero_nonneg_iff 0).2 (by norm_num)
  have hc : chartAt (EuclideanHalfSpace 3) (capPoint 0) =
      ClosedBall.chart (LinearIsometryEquiv.refl ℝ E3) := by
    rw [ClosedBall.chartAt_eq, if_neg (ClosedBall.ne_pole_of_nonneg h0)]
  have hz0 : 0 ≤ (capPoint z).val 0 := (capVec_zero_nonneg_iff z).2 (by linarith [hr.2])
  refine ⟨by rw [extChartAt_source, hc]; exact hsrc z hz0, ?_⟩
  have hd : 0 < (Real.sqrt 2 / dist (capPoint z).val (ClosedBall.pole 3)) ^ 2 := by
    have := dist_pos.2 (hsrc z hz0)
    positivity
  refine ⟨(Real.sqrt 2 / dist (capPoint z).val (ClosedBall.pole 3)) ^ 2 *
    (2 * (1 - ‖z‖) / den z * r), mul_pos hd (mul_pos (div_pos (by linarith [hr.2]) (den_pos z))
      hr.1), ?_⟩
  have happly : ∀ w : ℂ, 0 ≤ (capPoint w).val 0 → ∀ i : Fin 3, i ≠ 0 →
      extChartAt (𝓡∂ 3) (capPoint 0) (capPoint w) i =
        (Real.sqrt 2 / dist (capPoint w).val (ClosedBall.pole 3)) ^ 2 * (capPoint w).val i := by
    intro w hw i hi
    rw [extChartAt_coe, Function.comp_apply, hc]
    change (ClosedBall.chart (LinearIsometryEquiv.refl ℝ E3) (capPoint w)).1 i = _
    rw [ClosedBall.val_chart_apply _ (hsrc w hw)]
    exact ClosedBall.inversion_pole_apply_of_ne_zero hi _
  simp only [PiLp.sub_apply, happly z hz0 _ (by decide : (1 : Fin 3) ≠ 0),
    happly z hz0 _ (by decide : (2 : Fin 3) ≠ 0), happly 0 h0 _ (by decide : (1 : Fin 3) ≠ 0),
    happly 0 h0 _ (by decide : (2 : Fin 3) ≠ 0)]
  apply Complex.ext <;>
    simp [z, capPoint, capVec, vec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul] <;> ring

/-- Outward vector and the two coordinates along the boundary form a positive frame at the
centre. -/
theorem exists_chart_basis : ∃ b : Basis (Fin (finrank ℝ E3)) ℝ
    (TangentSpace (𝓡∂ 3) (ballBoundary (Surface.polar _ 0 0))),
    (∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3)) ∧
    b.orientation = (ClosedBall.orientation 3).toFun (ballBoundary (Surface.polar _ 0 0)) := by
  rw [ballBoundary_polar (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1), Complex.ofReal_zero, zero_mul]
  let d : Fin 3 → ℝ := fun i => if i = 0 then -1 else 1
  have hd : ∀ i, IsUnit (d i) := fun i => by
    simp only [d, isUnit_iff_ne_zero]; split_ifs <;> norm_num
  let e : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnitSMul hd
  let b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) (capPoint 0)) :=
    e.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3) := fun i => by
    change e.reindex _ (finCongr finrank_euclideanSpace_fin.symm i) = _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.isUnitSMul_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [d]
  refine ⟨b, hb, (ClosedBall.orientation_eq_iff_det_pos _ b).2 ?_⟩
  have h : (fun i : Fin 3 => mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (capPoint 0)
      (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnitSMul
        (fun _ => isUnit_iff_ne_zero.2 (two_ne_zero (α := ℝ)))) := by
    funext i
    rw [show finCongr finrank_euclideanSpace_fin.symm i = i.cast finrank_euclideanSpace_fin.symm
      from rfl, hb, mvfderiv_val_north, Basis.isUnitSMul_apply]
    ext j
    fin_cases i <;> fin_cases j <;> first | (simp; done) | (simp; norm_num)
  rw [h, Basis.det_isUnitSMul, Finset.prod_const]
  positivity

/-- The closed ball with its standard orientation is a bordered manifold over the circle with no
points. -/
theorem isBorderedManifold_ball : IsBorderedManifold PointedMatchedCircleTest.sphere
    (ClosedBall.orientation 3) ballBoundary := by
  refine ⟨inferInstance, inferInstance, ballBoundary_spec, ?_⟩
  obtain ⟨b, hb, hbo⟩ := exists_chart_basis
  refine ⟨b, 1, hb, ⟨fun _ => hbo, fun _ => rfl⟩, 1 / 2, by norm_num, fun r hr =>
    ⟨fun t => (ballBoundary_chart hr t).1, fun t => 2 * π * t, by fun_prop, by simp, fun t _ => ?_⟩⟩
  obtain ⟨-, μ, hμ, hv⟩ := ballBoundary_chart hr t
  intro v
  have hne : (μ : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hμ.ne') (Complex.exp_ne_zero _)
  refine ⟨hv ▸ hne, ?_⟩
  rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hμ.le]

/-- With the opposite orientation the same parametrisation does not make a bordered manifold. -/
theorem not_isBorderedManifold_neg : ¬ IsBorderedManifold PointedMatchedCircleTest.sphere
    (-(ClosedBall.orientation 3)) ballBoundary := by
  rintro ⟨-, -, -, b', ε, hb', hε, δ, hδ, hloop⟩
  obtain ⟨b, hb, hbo⟩ := exists_chart_basis
  have hbb : b' = b := Basis.eq_of_apply_eq fun i => by
    have e : i = (i.cast finrank_euclideanSpace_fin).cast finrank_euclideanSpace_fin.symm :=
      Fin.ext rfl
    rw [e, hb', hb]
  have hε1 : ε ≠ 1 := fun h => by
    have h' := hε.1 h
    rw [hbb, hbo] at h'
    exact Module.Ray.ne_neg_self _ h'
  have hεn : ε = -1 := (Int.units_eq_one_or ε).resolve_left hε1
  obtain ⟨r, hr, hr2⟩ : ∃ r ∈ Ioo (0 : ℝ) δ, r < 1 / 2 :=
    ⟨min (δ / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨-, θ, hθ, hdiff, hv⟩ := hloop r hr
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (θ t - 2 * π * t) = 1 := fun t ht => by
    obtain ⟨-, μ, hμ, hμv⟩ := ballBoundary_chart ⟨hr.1, hr2⟩ t
    have h := (hv t ht).2
    rw [hμv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hμ.le] at h
    have h' := mul_left_cancel₀ (by exact_mod_cast hμ.ne') h
    refine Circle.ext ?_
    rw [Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← h',
      div_self (Complex.exp_ne_zero _), Circle.coe_one]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      θ t - 2 * π * t ∈ AddSubgroup.zmultiples (2 * π) := fun t ht => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (hexp t ht)
    exact ⟨m, by simpa using hm.symm⟩
  have hconst : θ 1 - 2 * π * 1 = θ 0 - 2 * π * 0 := by
    by_contra hne
    have hcont : ContinuousOn (fun t => θ t - 2 * π * t) (uIcc (0 : ℝ) 1) := by fun_prop
    obtain ⟨m, hm⟩ := hz 0 (by norm_num)
    obtain ⟨m', hm'⟩ := hz 1 (by norm_num)
    simp only [zsmul_eq_mul] at hm hm'
    have key : ∀ n : ℤ,
        ((n : ℝ) + 1 / 2) * (2 * π) ∉ (fun t => θ t - 2 * π * t) '' uIcc (0 : ℝ) 1 := by
      rintro n ⟨t, ht, e⟩
      rw [uIcc_of_le zero_le_one] at ht
      obtain ⟨l, hl⟩ := hz t ht
      simp only [zsmul_eq_mul] at hl e
      have hl2 : ((2 * l : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
        push_cast
        nlinarith [Real.pi_pos, hl.trans e]
      have : 2 * l = 2 * n + 1 := by exact_mod_cast hl2
      omega
    have him := intermediate_value_uIcc hcont
    rcases lt_or_gt_of_ne hne with h | h
    · refine key m' (him ?_)
      have : (m' : ℝ) + 1 ≤ m := by
        exact_mod_cast (show m' + 1 ≤ m by
          have : (m' : ℝ) < m := by nlinarith [Real.pi_pos]
          exact_mod_cast this)
      rw [mem_uIcc]
      right
      constructor <;> nlinarith [Real.pi_pos]
    · refine key m (him ?_)
      have : (m : ℝ) + 1 ≤ m' := by
        exact_mod_cast (show m + 1 ≤ m' by
          have : (m : ℝ) < m' := by nlinarith [Real.pi_pos]
          exact_mod_cast this)
      rw [mem_uIcc]
      left
      constructor <;> nlinarith [Real.pi_pos]
  rw [hεn] at hdiff
  simp at hdiff
  linarith [Real.pi_pos]

/-- A parametrisation that misses points of the sphere is not allowed. -/
theorem not_isBorderedManifold_const : ¬ IsBorderedManifold PointedMatchedCircleTest.sphere
    (ClosedBall.orientation 3) (fun _ => capPoint 0) := fun h =>
  centre_ne_boundary PointedMatchedCircleTest.sphere (h.isEmbedding_boundary.1.injective rfl)

/-- The parametrisation of a bordered manifold is injective. -/
theorem parametrisation_injective {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] (Z : PointedMatchedCircle k)
    (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) (h : IsBorderedManifold Z o φ) :
    Function.Injective φ :=
  h.isEmbedding_boundary.1.injective

/-- There is a bordered manifold. -/
theorem exists_borderedManifold : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    IsBorderedManifold Z o φ :=
  ⟨0, PointedMatchedCircleTest.sphere, ClosedBall 3, inferInstance, inferInstance, inferInstance,
    inferInstance, ClosedBall.orientation 3, ballBoundary, isBorderedManifold_ball⟩

/-- A proper open part of a connected manifold is not compact, so it is no bordered manifold. -/
theorem eq_top_of_isBorderedManifold {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {Z : PointedMatchedCircle k} {U : TopologicalSpace.Opens Y}
    {o : Manifold.Orientation (𝓡∂ 3) U} {φ : Z.Surface → U} (h : IsBorderedManifold Z o φ) :
    U = ⊤ := by
  have hc : IsCompact (U : Set Y) := isCompact_iff_compactSpace.2 h.compactSpace
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  exact TopologicalSpace.Opens.ext (IsClopen.eq_univ ⟨hc.isClosed, U.isOpen⟩ ⟨x, x.2⟩)

/-- The closed ball without its centre. -/
def puncturedBall : TopologicalSpace.Opens (ClosedBall 3) :=
  ⟨{x | x.val ≠ 0}, isOpen_ne.preimage ClosedBall.continuous_val⟩

/-- The closed ball without its centre is connected. -/
theorem connectedSpace_puncturedBall : ConnectedSpace puncturedBall := by
  have h : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one
  have := isConnected_iff_connectedSpace.1 h
  have := isConnected_iff_connectedSpace.1 (isConnected_Ioc (zero_lt_one (α := ℝ)))
  let f : Ioc (0 : ℝ) 1 × Metric.sphere (0 : E3) 1 → puncturedBall := fun p =>
    ⟨ClosedBall.mk ((p.1 : ℝ) • (p.2 : E3)) (by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg p.1.2.1.le]
      exact p.1.2.2), smul_ne_zero p.1.2.1.ne' (ne_zero_of_mem_unit_sphere p.2)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  refine Function.Surjective.connectedSpace (f := f) (fun x => ?_) hf
  have hx : 0 < ‖x.1.val‖ := norm_pos_iff.2 x.2
  refine ⟨(⟨‖x.1.val‖, hx, x.1.norm_val_le⟩, ⟨‖x.1.val‖⁻¹ • x.1.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']⟩),
    Subtype.ext (ClosedBall.ext ?_)⟩
  exact smul_inv_smul₀ hx.ne' _

/-- Non-example: the closed ball without its centre, which is connected and has the same
parametrised boundary as the ball, but is not compact. -/
theorem exists_not_isBorderedManifold_punctured : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y)
    (U : TopologicalSpace.Opens Y) (φ : Z.Surface → U), ConnectedSpace U ∧
      IsBorderedManifold Z o (fun x => (φ x : Y)) ∧
      ¬ IsBorderedManifold Z (o.restrictOpens U) φ := by
  refine ⟨0, PointedMatchedCircleTest.sphere, ClosedBall 3, inferInstance, inferInstance,
    inferInstance, inferInstance, ClosedBall.orientation 3, puncturedBall,
    fun x => ⟨ballBoundary x, ?_⟩, connectedSpace_puncturedBall, isBorderedManifold_ball,
    fun h => ?_⟩
  · have h : ballBoundary x ∈ (𝓡∂ 3).boundary (ClosedBall 3) :=
      ballBoundary_spec.2 ▸ mem_range_self x
    rw [ClosedBall.boundary_eq] at h
    exact norm_ne_zero_iff.1 (ne_of_eq_of_ne h one_ne_zero)
  · have h0 : ClosedBall.mk (0 : E3) (by simp) ∈ puncturedBall :=
      eq_top_of_isBorderedManifold h ▸ trivial
    exact h0 rfl

/-- A permutation of the surface that fixes a disc around the centre turns the parametrisation of
a bordered manifold into another one exactly if it is continuous. -/
theorem isBorderedManifold_comp_iff {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] {Z : PointedMatchedCircle k}
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ)
    (e : Z.Surface ≃ Z.Surface) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ r ∈ Ico (0 : ℝ) δ, ∀ t, e (Surface.polar Z r t) = Surface.polar Z r t) :
    IsBorderedManifold Z o (φ ∘ e) ↔ Continuous e := by
  refine ⟨fun h' => h.isEmbedding_boundary.1.continuous_iff.2
    h'.isEmbedding_boundary.1.continuous, fun hc => ⟨h.compactSpace, h.connectedSpace,
      ⟨?_, by rw [e.surjective.range_comp, h.isEmbedding_boundary.2]⟩, ?_⟩⟩
  · have := surface_compact Z
    have := h.isEmbedding_boundary.1.t2Space
    exact h.isEmbedding_boundary.1.comp (hc.isClosedEmbedding e.injective).isEmbedding
  · obtain ⟨b, ε, hb, hε, δ', hδ', hloop⟩ := h.orientation
    unfold PreservesBoundaryOrientation
    rw [Function.comp_apply, he 0 ⟨le_rfl, hδ⟩ 0]
    refine ⟨b, ε, hb, hε, min δ δ', lt_min hδ hδ', fun r hr => ?_⟩
    simp only [Function.comp_apply, he r ⟨hr.1.le, hr.2.trans_le (min_le_left _ _)⟩]
    exact hloop r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩

/-- Points of the surface at different radii, one of them inside the disc, are different. -/
theorem polar_ne_polar (Z : PointedMatchedCircle k) {r s : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hrs : r ≠ s) (t u : ℝ) :
    Surface.polar Z r t ≠ Surface.polar Z s u := by
  rw [Surface.polar, Surface.polar, dif_pos (Ico_subset_Icc_self hr), dif_pos hs]
  intro h
  have hn : ∀ {a : ℝ}, 0 ≤ a → ∀ v : ℝ,
      ‖(a : ℂ) * Complex.exp (((2 * π * v : ℝ) : ℂ) * Complex.I)‖ = a := fun ha v => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg ha]
  rcases eq_or_boundary Z h with h | ⟨h, -⟩
  · have := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => ‖(x : ℂ)‖) h
    simp only [hn hr.1, hn hs.1] at this
    exact hrs this
  · exact hr.2.ne ((hn hr.1 t).symm.trans h)

/-- There is a bordered manifold which is none any more when the points of the surface are permuted
away from the centre: two of them exchanged, the parametrisation is no longer continuous. -/
theorem exists_not_isBorderedManifold_permuted : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (e : Z.Surface ≃ Z.Surface), IsBorderedManifold Z o φ ∧
      (∀ r ∈ Ico (0 : ℝ) (1 / 2), ∀ t, e (Surface.polar Z r t) = Surface.polar Z r t) ∧
      ¬ IsBorderedManifold Z o (φ ∘ e) := by
  classical
  let Z := PointedMatchedCircleTest.sphere
  let z := Surface.polar Z (1 / 2) 0
  let w := Surface.polar Z 1 0
  have he : ∀ r ∈ Ico (0 : ℝ) (1 / 2), ∀ t,
      Equiv.swap z w (Surface.polar Z r t) = Surface.polar Z r t := fun r hr t =>
    Equiv.swap_apply_of_ne_of_ne
      (polar_ne_polar Z ⟨hr.1, by linarith [hr.2]⟩ (by norm_num) hr.2.ne _ _)
      (polar_ne_polar Z ⟨hr.1, by linarith [hr.2]⟩ (by norm_num) (by linarith [hr.2]) _ _)
  refine ⟨0, Z, _, _, _, _, _, _, _, Equiv.swap z w, isBorderedManifold_ball, he, fun h => ?_⟩
  have hc := (isBorderedManifold_comp_iff isBorderedManifold_ball _ (by norm_num) he).1 h
  have := ballBoundary_spec.1.t2Space
  have := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hs : Function.Surjective (Surface.mk (Z := Z)) := Quot.mk_surjective
  have : PreconnectedSpace Z.Surface := ⟨hs.range_eq ▸ isPreconnected_range continuous_quot_mk⟩
  have hU : IsClopen {x | Equiv.swap z w x ≠ x} :=
    ⟨((toFinite {z, w}).subset fun x hx => (Equiv.swap_apply_ne_self_iff.1 hx).2).isClosed,
      isOpen_ne_fun hc continuous_id⟩
  rcases isClopen_iff.1 hU with h | h
  · exact eq_empty_iff_forall_notMem.1 h z (Equiv.swap_apply_ne_self_iff.2
      ⟨polar_ne_polar Z (by norm_num) (by norm_num) (by norm_num) _ _, Or.inl rfl⟩)
  · exact eq_univ_iff_forall.1 h (Surface.polar Z 0 0) (he 0 (by norm_num) 0)

/-- The first inclusion of a gluing is injective. -/
theorem gluing_left_injective {Z : PointedMatchedCircle k} {Y Y' M : Type} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
    [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M)
    (h : IsBorderedGluing o φ o' φ' oM j j') : Function.Injective j :=
  h.isEmbedding_left.injective

/-- A bordered manifold is equivalent to itself. -/
theorem isBorderedEquivalent_ball : IsBorderedEquivalent (ClosedBall.orientation 3) ballBoundary
    (ClosedBall.orientation 3) ballBoundary :=
  ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_refl _, fun _ => rfl⟩

/-- An equivalence carries one parametrisation to the other, so a collapsed one is not
equivalent. -/
theorem not_isBorderedEquivalent_collapsed : ¬ IsBorderedEquivalent (ClosedBall.orientation 3)
    ballBoundary (ClosedBall.orientation 3) (fun _ => capPoint 0) := by
  rintro ⟨h, -, hh⟩
  exact centre_ne_boundary PointedMatchedCircleTest.sphere
    (ballBoundary_spec.1.injective (h.injective ((hh _).trans (hh _).symm)))

/-- Some parametrisations of one oriented manifold are not equivalent. -/
theorem exists_inequivalent : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ φ' : Z.Surface → Y),
    ¬ IsBorderedEquivalent o φ o φ' :=
  ⟨0, PointedMatchedCircleTest.sphere, ClosedBall 3, inferInstance, inferInstance, inferInstance,
    inferInstance, ClosedBall.orientation 3, ballBoundary, fun _ => capPoint 0,
    not_isBorderedEquivalent_collapsed⟩

/-- The same parametrised ball with the other orientation is not equivalent to the ball: the
equivalence would fix the sphere and reverse orientation inside. -/
theorem not_isBorderedEquivalent_neg : ¬ IsBorderedEquivalent (ClosedBall.orientation 3)
    ballBoundary (-(ClosedBall.orientation 3)) ballBoundary := by
  rintro ⟨h, hh, hcomm⟩
  have hfix : ∀ p : ClosedBall 3, ‖p.val‖ = 1 → h p = p := fun p hp => by
    have hr : p ∈ range ballBoundary := by
      rw [ballBoundary_spec.2, ClosedBall.boundary_eq]
      exact hp
    obtain ⟨x, rfl⟩ := hr
    exact hcomm x
  set U : Set E3 := Metric.ball 0 1
  let g : E3 → ClosedBall 3 := fun v =>
    if hv : ‖v‖ ≤ 1 then ClosedBall.mk v hv else ClosedBall.mk 0 (by simp)
  have hgv : ∀ v : E3, ‖v‖ ≤ 1 → (g v).val = v := fun v hv => by simp [g, hv]
  have hgc : ContinuousOn g (Metric.closedBall 0 1) :=
    ClosedBall.isEmbedding_val.isInducing.continuousOn_iff.2
      (continuousOn_id.congr fun v hv => hgv v (mem_closedBall_zero_iff.1 hv))
  have hUle : ∀ v ∈ U, ‖v‖ ≤ 1 := fun v hv => (mem_ball_zero_iff.1 hv).le
  have hgcU : ContinuousOn g U := hgc.mono Metric.ball_subset_closedBall
  have hgi : InjOn g U := fun v hv w hw e => by
    rw [← hgv v (hUle v hv), ← hgv w (hUle w hw), e]
  have h0 : (0 : E3) ∈ U := Metric.mem_ball_self one_pos
  have hval : ∀ (f : E3 → ClosedBall 3) (s : ℤ), ContinuousAt f 0 → ‖(f 0).val‖ < 1 →
      (ClosedBall.orientation 3).HasLocalSign f 0 s →
      (Manifold.Orientation.euclidean 3).HasLocalSign (ClosedBall.val ∘ f) 0 s :=
      fun f s hf hi hs => by
    have hint := (ClosedBall.isInteriorPoint_iff (f 0)).2 hi
    refine hs.comp_differentiable hf hint
      ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp)) ?_ (ClosedBall.preserves_val _)
    filter_upwards [isOpen_interior.mem_nhds ((𝓡∂ 3).isInteriorPoint_iff.1 hint)] with w hw
    exact ClosedBall.continuous_val.continuousAt.comp
      ((continuousOn_extChartAt_symm _).continuousAt (mem_interior_iff_mem_nhds.1 hw))
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num)
    (ClosedBall.orientation 3) Metric.isOpen_ball hgcU hgi h0
  have hgU : ContinuousAt g 0 := hgcU.continuousAt (Metric.isOpen_ball.mem_nhds h0)
  have hg0 : ‖(g 0).val‖ < 1 := by rw [hgv 0 (hUle 0 h0), norm_zero]; norm_num
  have hid : ∀ y : E3, (Manifold.Orientation.euclidean 3).HasLocalSign id y 1 := fun y =>
    Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ E3) y (by simp)
  obtain rfl : s = 1 :=
    ((hval g s hgU hg0 hs).congr (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0)
      fun v hv => hgv v (hUle v hv))).unique Metric.isOpen_ball continuousOn_id (injOn_id U) h0
      (hid 0)
  have hsh : (ClosedBall.orientation 3).HasLocalSign (h ∘ g) 0 (-1) := by
    have hn := (hs.comp_homeomorphPreserves hgU
      ((ClosedBall.isInteriorPoint_iff (g 0)).2 hg0) hh).neg
    rwa [show -(-(ClosedBall.orientation 3)) = ClosedBall.orientation 3 from
      Manifold.Orientation.ext fun x => _root_.neg_neg
        (show Orientation ℝ E3 (Fin (finrank ℝ E3)) from (ClosedBall.orientation 3).toFun x)] at hn
  have hint : ‖(h (g 0)).val‖ < 1 := by
    refine (ClosedBall.norm_val_le _).lt_of_ne fun e => hg0.ne ?_
    rw [← e, h.injective (hfix (h (g 0)) e)]
  let H : E3 → E3 := fun v => if ‖v‖ ≤ 1 then (h (g v)).val else v
  have hHin : ∀ v, ‖v‖ ≤ 1 → H v = (h (g v)).val := fun v hv => if_pos hv
  have hHout : ∀ v, 1 ≤ ‖v‖ → H v = v := fun v hv => by
    by_cases hv' : ‖v‖ ≤ 1
    · rw [hHin v hv', hfix _ (by rw [hgv v hv']; exact le_antisymm hv' hv), hgv v hv']
    · exact if_neg hv'
  have hHc : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set E3) = Metric.closedBall 0 1 ∪ {v | 1 ≤ ‖v‖} from
      (Set.eq_univ_of_forall fun v => (le_total ‖v‖ 1).imp mem_closedBall_zero_iff.2 id).symm]
    exact ((ClosedBall.continuous_val.comp_continuousOn (h.continuous.comp_continuousOn hgc)).congr
      fun v hv => hHin v (mem_closedBall_zero_iff.1 hv)).union_of_isClosed
      (continuousOn_id.congr fun v hv => hHout v hv) Metric.isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
  have hHi : Function.Injective H := fun v w e => by
    rcases le_total ‖v‖ 1 with hv | hv <;> rcases le_total ‖w‖ 1 with hw | hw
    · rw [hHin v hv, hHin w hw] at e
      rw [← hgv v hv, ← hgv w hw, h.injective (ClosedBall.ext e)]
    · rw [hHin v hv, hHout w hw] at e
      have hw' : ‖w‖ = 1 := le_antisymm (e ▸ ClosedBall.norm_val_le _) hw
      rw [← hHout w hw, hHin w hw'.le] at e
      rw [← hgv v hv, ← hgv w hw'.le, h.injective (ClosedBall.ext e)]
    · rw [hHout v hv, hHin w hw] at e
      have hv' : ‖v‖ = 1 := le_antisymm (e ▸ ClosedBall.norm_val_le _) hv
      rw [← hHout v hv, hHin v hv'.le] at e
      rw [← hgv v hv'.le, ← hgv w hw, h.injective (ClosedBall.ext e)]
    · rwa [hHout v hv, hHout w hw] at e
  have hH0 : (Manifold.Orientation.euclidean 3).HasLocalSign H 0 (-1) :=
    (hval (h ∘ g) (-1) (h.continuous.continuousAt.comp hgU) hint hsh).congr
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0) fun v hv =>
        (hHin v (hUle v hv)).symm)
  set z : E3 := EuclideanSpace.single 0 2
  have hz : 1 < ‖z‖ := by simp [z]
  have hHz : (Manifold.Orientation.euclidean 3).HasLocalSign H z 1 :=
    (hid z).congr (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz) fun v hv =>
        (hHout v (le_of_lt hv)).symm)
  have := ((hH0.of_isPreconnected (by norm_num) isOpen_univ hHc.continuousOn hHi.injOn
    isPreconnected_univ subset_rfl (mem_univ _) (mem_univ z)).unique isOpen_univ hHc.continuousOn
      hHi.injOn (mem_univ z) hHz)
  norm_num at this

/-- Reversing the orientation can change the equivalence class. -/
theorem exists_inequivalent_neg : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    ¬ IsBorderedEquivalent o φ (-o) φ :=
  ⟨0, PointedMatchedCircleTest.sphere, ClosedBall 3, inferInstance, inferInstance, inferInstance,
    inferInstance, ClosedBall.orientation 3, ballBoundary, not_isBorderedEquivalent_neg⟩

section Equivalence

variable {Y Y' Y'' : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace Y'']
  [ChartedSpace (EuclideanHalfSpace 3) Y''] [IsManifold (𝓡∂ 3) ∞ Y'']
  {Z : PointedMatchedCircle k} {o : Manifold.Orientation (𝓡∂ 3) Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {o'' : Manifold.Orientation (𝓡∂ 3) Y''}
  {φ : Z.Surface → Y} {φ' : Z.Surface → Y'} {φ'' : Z.Surface → Y''}

/-- A map commuting with the parametrisations carries the boundary of one bordered manifold onto
the boundary of the other. -/
theorem image_boundary_eq (hφ : IsBorderedManifold Z o φ) (hφ' : IsBorderedManifold Z o' φ')
    {h : Y → Y'} (hh : ∀ x, h (φ x) = φ' x) : h '' (𝓡∂ 3).boundary Y = (𝓡∂ 3).boundary Y' := by
  rw [← hφ.isEmbedding_boundary.2, ← hφ'.isEmbedding_boundary.2, ← Set.range_comp]
  exact congrArg range (funext hh)

/-- A homeomorphism commuting with the parametrisations carries interior points to interior
points. -/
theorem isInteriorPoint_iff_of_comm (hφ : IsBorderedManifold Z o φ)
    (hφ' : IsBorderedManifold Z o' φ') {h : Y ≃ₜ Y'} (hh : ∀ x, h (φ x) = φ' x) (y : Y) :
    (𝓡∂ 3).IsInteriorPoint (h y) ↔ (𝓡∂ 3).IsInteriorPoint y := by
  simp only [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  refine not_congr ?_
  change h y ∈ (𝓡∂ 3).boundary Y' ↔ y ∈ (𝓡∂ 3).boundary Y
  rw [← image_boundary_eq hφ hφ' hh]
  exact h.injective.mem_set_image

/-- For bordered manifolds, equivalence is the source's notion: an orientation-preserving
homeomorphism of the pairs (manifold, boundary) under which the parametrisations correspond. -/
theorem isBorderedEquivalent_iff (hφ : IsBorderedManifold Z o φ)
    (hφ' : IsBorderedManifold Z o' φ') :
    IsBorderedEquivalent o φ o' φ' ↔ ∃ h : Y ≃ₜ Y', o.HomeomorphPreserves o' h ∧
      h '' (𝓡∂ 3).boundary Y = (𝓡∂ 3).boundary Y' ∧ h ∘ φ = φ' :=
  ⟨fun ⟨h, hp, hh⟩ => ⟨h, hp, image_boundary_eq hφ hφ' hh, funext hh⟩,
    fun ⟨h, hp, _, hh⟩ => ⟨h, hp, congrFun hh⟩⟩

omit [T2Space Y] [T2Space Y'] in
/-- A diffeomorphism preserves orientation as a homeomorphism exactly when its differentials do so
at the interior points. -/
theorem homeomorphPreserves_diffeomorph_iff (h : Y ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Y') :
    o.HomeomorphPreserves o' h.toHomeomorph ↔
      ∀ y, (𝓡∂ 3).IsInteriorPoint y → o.PreservesAt o' h y :=
  ⟨fun hp y hy => hp.preservesAt hy (h.mdifferentiable (by simp) y)
      (h.mfderivToContinuousLinearEquiv (by simp) y).injective,
    fun hp => Manifold.Orientation.homeomorphPreserves_of_preservesAt (h := h.toHomeomorph)
      (fun y _ => h.mdifferentiable (by simp) y) hp⟩

omit [T2Space Y] [T2Space Y'] in
/-- An orientation-preserving diffeomorphism under which the parametrisations correspond is an
equivalence. -/
theorem isBorderedEquivalent_of_diffeomorph (h : Y ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Y')
    (hp : ∀ y, (𝓡∂ 3).IsInteriorPoint y → o.PreservesAt o' h y) (hh : h ∘ φ = φ') :
    IsBorderedEquivalent o φ o' φ' :=
  ⟨h.toHomeomorph, (homeomorphPreserves_diffeomorph_iff h).2 hp, congrFun hh⟩

/-- Equivalence of bordered manifolds is symmetric. -/
theorem isBorderedEquivalent_symm (hφ : IsBorderedManifold Z o φ)
    (hφ' : IsBorderedManifold Z o' φ') (e : IsBorderedEquivalent o φ o' φ') :
    IsBorderedEquivalent o' φ' o φ := by
  obtain ⟨h, hp, hh⟩ := e
  have hh' : ∀ x, h.symm (φ' x) = φ x := fun x => by rw [← hh x, h.symm_apply_apply]
  exact ⟨h.symm, hp.symm_of_isInteriorPoint
    fun y hy => (isInteriorPoint_iff_of_comm hφ' hφ hh' y).2 hy, hh'⟩

/-- Equivalence of bordered manifolds is transitive. -/
theorem isBorderedEquivalent_trans (hφ : IsBorderedManifold Z o φ)
    (hφ' : IsBorderedManifold Z o' φ') (e : IsBorderedEquivalent o φ o' φ')
    (e' : IsBorderedEquivalent o' φ' o'' φ'') : IsBorderedEquivalent o φ o'' φ'' := by
  obtain ⟨h, hp, hh⟩ := e
  obtain ⟨h', hp', hh'⟩ := e'
  exact ⟨h.trans h', hp.trans_of_isInteriorPoint hp'
    fun y hy => (isInteriorPoint_iff_of_comm hφ hφ' hh y).2 hy,
    fun x => (congrArg h' (hh x)).trans (hh' x)⟩

end Equivalence

/-- A quantity on the disc that is constant on the classes of the square with opposite sides
glued by translations. -/
noncomputable def squareInvariant (x : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  max ((x : ℂ).re * (x : ℂ).im) 0 * ((x : ℂ).re - (x : ℂ).im)

/-- Glued points of the square have the same invariant. -/
theorem squareInvariant_glued (x y : Metric.closedBall (0 : ℂ) 1)
    (h : PointedMatchedCircleTest.torus.IsGlued x y) : squareInvariant x = squareInvariant y := by
  rcases h with ⟨p, u, hu, hx, hy⟩ | ⟨-, hx, -, hy⟩
  · rw [PointedMatchedCircleTest.torus_partner, square_side] at hy
    rw [square_side] at hx
    set e := Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I) with he
    have e' : Complex.exp (((π * (1 - u) / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * (starRingEnd ℂ) e := by
      rw [he, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        show ((π * (1 - u) / 2 : ℝ) : ℂ) * Complex.I = ((π : ℝ) : ℂ) / 2 * Complex.I +
          ((π * u / 2 : ℝ) : ℂ) * -Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have hre : 0 ≤ e.re := by
      rw [he, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
    have him : 0 ≤ e.im := by
      rw [he, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, hu.1]) (by nlinarith [Real.pi_pos, hu.2])
    rw [e'] at hy
    simp only [squareInvariant, hx, hy]
    have hp := mul_nonneg hre him
    fin_cases p <;>
      simp [pow_succ, Fin.add_def, Complex.mul_re, Complex.mul_im, hp,
        mul_comm e.im e.re] <;>
      ring_nf
    all_goals exact Or.inl trivial
  · have hv : ∀ z : ℂ, z ^ (4 * 1) = 1 → z.re * z.im = 0 := fun z hz => by
      rcases eq_or_ne (z ^ 2) 1 with h | h
      · have := congrArg Complex.im h
        simp [pow_two] at this
        linarith
      · have h2 : z ^ 2 = -1 := by
          have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h))
        have := congrArg Complex.im h2
        simp [pow_two] at this
        linarith
    simp [squareInvariant, hv _ hx, hv _ hy]

/-- A side is glued to that of its partner backwards only, not forwards. -/
theorem exists_not_glued_forwards : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (p : Fin (4 * k))
    (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) (x y : Metric.closedBall (0 : ℂ) 1),
    (x : ℂ) = sidePoint p u ∧ (y : ℂ) = sidePoint (Z.partner p) u ∧
      (Surface.mk x : Z.Surface) ≠ Surface.mk y := by
  refine ⟨1, PointedMatchedCircleTest.torus, 0, 1 / 3, by norm_num,
    discPoint _ (norm_sidePoint _ _).le, discPoint _ (norm_sidePoint _ _).le, rfl, rfl, fun h => ?_⟩
  have h' : squareInvariant _ = squareInvariant _ :=
    congrArg (Quot.lift squareInvariant squareInvariant_glued) h
  simp only [squareInvariant, discPoint, PointedMatchedCircleTest.torus_partner, square_side] at h'
  rw [show π * (1 / 3) / 2 = π / 6 by ring] at h'
  simp [pow_succ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div,
    Real.cos_pi_div_six, Real.sin_pi_div_six] at h'
  have h3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rcases h' with h' | h' <;> nlinarith

/-! ### The surface of the torus circle is the torus -/

/-- The surface of the circle with alternating pairs is the torus. -/
theorem torus_surface :
    Nonempty (PointedMatchedCircleTest.torus.Surface ≃ₜ UnitAddCircle × UnitAddCircle) := by
  let f : PointedMatchedCircleTest.torus.Surface → UnitAddCircle × UnitAddCircle :=
    Quot.lift TorusSurface.torusMap (torusMap_glued PointedMatchedCircleTest.torus_partner)
  have hc : Continuous f := by
    refine continuous_quot_lift _ ?_
    have h := continuous_toSquare.comp
      (continuous_subtype_val (p := (· ∈ Metric.closedBall (0 : ℂ) 1)))
    have h1 := Complex.continuous_re.comp h
    have h2 := Complex.continuous_im.comp h
    exact Continuous.prodMk ((AddCircle.continuous_mk' 1).comp ((h1.add h2).div_const 2))
      ((AddCircle.continuous_mk' 1).comp ((h1.sub h2).div_const 2))
  have hb : Function.Bijective f := by
    refine ⟨fun a b => ?_, fun q => ?_⟩
    · induction a using Quot.ind with
      | mk x =>
        induction b using Quot.ind with
        | mk y => exact mk_eq_of_torusMap PointedMatchedCircleTest.torus_partner
    · obtain ⟨a, ha, hqa⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) (-(1 / 2))).symm ▸ mem_univ q.1
      obtain ⟨b, hb, hqb⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) (-(1 / 2))).symm ▸ mem_univ q.2
      obtain ⟨z, hz⟩ := toSquare_surjective ⟨a + b, a - b⟩
      have hs : squareCoord z = (a, b) := by
        simp [squareCoord, hz]
      have hm := abs_squareCoord z
      rw [hs] at hm
      have hza : |a| ≤ 1 / 2 := abs_le.2 ⟨ha.1, by linarith [ha.2]⟩
      have hzb : |b| ≤ 1 / 2 := abs_le.2 ⟨hb.1, by linarith [hb.2]⟩
      have hn : ‖z‖ ≤ 1 := by
        have := max_le hza hzb
        simp only at hm
        linarith
      refine ⟨Surface.mk (discPoint z hn), ?_⟩
      change TorusSurface.torusMap (discPoint z hn) = q
      simp only [TorusSurface.torusMap, discPoint, hs, hqa, hqb]
  have := surface_compact PointedMatchedCircleTest.torus
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc⟩

/-- The surface of the circle with no points is the sphere. -/
theorem sphere_surface :
    Nonempty (PointedMatchedCircleTest.sphere.Surface ≃ₜ Metric.sphere (0 : E3) 1) := by
  have hr : ∀ x, ‖(ballBoundary x).val‖ = 1 := fun x => by
    have h : ballBoundary x ∈ range ballBoundary := mem_range_self x
    rw [ballBoundary_spec.2, ClosedBall.boundary_eq] at h
    exact h
  let f : PointedMatchedCircleTest.sphere.Surface → Metric.sphere (0 : E3) 1 :=
    fun x => ⟨(ballBoundary x).val, mem_sphere_zero_iff_norm.2 (hr x)⟩
  have hc : Continuous f :=
    (ClosedBall.continuous_val.comp ballBoundary_spec.1.continuous).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · have h' : (f a).val = (f b).val := congrArg _ h
      exact ballBoundary_spec.1.injective (ClosedBall.ext h')
    have hy : ‖(y : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have h : ClosedBall.mk (y : E3) hy.le ∈ range ballBoundary := by
      rw [ballBoundary_spec.2, ClosedBall.boundary_eq]
      simp [hy]
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext (by simp [f, hx])⟩
  have := surface_compact PointedMatchedCircleTest.sphere
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc⟩

/-- Conjugation keeps the distance from the centre. -/
theorem conj_markedCircle : ∀ (Z : PointedMatchedCircle 0) (t : ℝ),
    Surface.conj Z (Surface.markedCircle Z t) = Surface.markedCircle Z.reverse (-t) :=
  fun Z t => conj_polar Z (1 / 2) t

/-! ### The three-sphere as two balls glued -/

/-- The parametrisation of the boundary of the ball by the surface of any circle with no points. -/
noncomputable def capBoundary (Z : PointedMatchedCircle 0) : Z.Surface → ClosedBall 3 :=
  Quot.lift (fun x => capPoint (x : ℂ)) fun x y h => ClosedBall.ext (by
    obtain ⟨hx, hy⟩ := TorusSurface.norm_eq_one_of_isGlued h
    exact (capVec_of_norm_one hx).trans (capVec_of_norm_one hy).symm)

/-- There is one pointed matched circle with no points. -/
theorem eq_sphere (Z : PointedMatchedCircle 0) : Z = PointedMatchedCircleTest.sphere := by
  ext p
  exact p.elim0

/-- The ball is a bordered manifold over every circle with no points. -/
theorem isBorderedManifold_cap (Z : PointedMatchedCircle 0) :
    IsBorderedManifold Z (ClosedBall.orientation 3) (capBoundary Z) := by
  rw [eq_sphere Z]
  exact isBorderedManifold_ball

/-- The three-sphere is glued from two balls along their spheres, one of them conjugated. -/
theorem isBorderedGluing_sphere : IsBorderedGluing (Z := PointedMatchedCircleTest.sphere)
    (ClosedBall.orientation 3) (capBoundary _) (ClosedBall.orientation 3)
    (capBoundary PointedMatchedCircleTest.sphere) (Manifold.sphereOrientation 3)
    upperHalf lowerHalf := by
  refine ⟨⟨isBorderedManifold_cap _, isBorderedManifold_cap _⟩, inferInstance, inferInstance,
    isEmbedding_halves.1, isEmbedding_halves.2, range_upperHalf_union, fun a b => ?_,
    fun a ha => upperHalf_interior ha, fun a ha => lowerHalf_interior ha⟩
  rw [upperHalf_eq_lowerHalf_iff]
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    exact ⟨Surface.mk (discPoint z hz), rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    induction x using Quot.ind with
    | mk u => exact ⟨u, mem_closedBall_zero_iff.1 u.2, rfl, rfl⟩

/-- Both pieces of a gluing have boundary points: a closed manifold is no piece. -/
theorem gluing_boundary_nonempty {Z : PointedMatchedCircle k} {Y Y' M : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M)
    (h : IsBorderedGluing o φ o' φ' oM j j') :
    ((𝓡∂ 3).boundary Y).Nonempty ∧ ((𝓡∂ 3).boundary Y').Nonempty := by
  rw [← h.bordered.1.isEmbedding_boundary.2, ← h.bordered.2.isEmbedding_boundary.2]
  exact ⟨⟨_, mem_range_self (Surface.polar _ 0 0)⟩, ⟨_, mem_range_self (Surface.polar _ 0 0)⟩⟩

/-- The glued manifold is connected: the pieces are, they meet in their boundaries, and they cover
it. -/
theorem connectedSpace_of_gluing {Z : PointedMatchedCircle k} {Y Y' M : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.reverse.Surface → Y}
    {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}
    {oM : Manifold.Orientation (𝓡 3) M} {j : Y → M} {j' : Y' → M}
    (h : IsBorderedGluing o φ o' φ' oM j j') : ConnectedSpace M := by
  have := h.bordered.1.connectedSpace
  have := h.bordered.2.connectedSpace
  have e := (h.eq_iff _ _).2 ⟨Surface.polar Z 0 0, rfl, rfl⟩
  rw [connectedSpace_iff_univ, ← h.union_eq_univ]
  exact IsConnected.union ⟨_, mem_range_self _, _, e.symm⟩
    (isConnected_range h.isEmbedding_left.continuous)
    (isConnected_range h.isEmbedding_right.continuous)

/-- Two balls glued by the same parametrisation unconjugated do not give this gluing. -/
theorem not_isBorderedGluing_same_half : ¬ IsBorderedGluing (Z := PointedMatchedCircleTest.sphere)
    (ClosedBall.orientation 3) (capBoundary _) (ClosedBall.orientation 3)
    (capBoundary PointedMatchedCircleTest.sphere) (Manifold.sphereOrientation 3)
    upperHalf upperHalf := by
  intro h
  have key : ∀ (p : ClosedBall 3) (x : PointedMatchedCircleTest.sphere.reverse.Surface),
      p = capBoundary _ x → ‖p.val‖ = 1 := fun p x hp => by
    subst hp
    induction x using Quot.ind with
    | mk u => exact norm_capVec _
  obtain ⟨x, hx, -⟩ := (h.eq_iff (ballPoint 0) (ballPoint 0)).1 rfl
  have e : ‖(ballPoint 0).val‖ = 1 := key (ballPoint 0) (Surface.conj _ x) hx
  rw [show (ballPoint 0).val = shrink 0 from ClosedBall.val_mk _ _] at e
  exact (norm_shrink_lt 0).ne e

/-- The orientation of a glued manifold is determined by the pieces: with the opposite one they do
not glue. -/
theorem not_isBorderedGluing_neg {Z : PointedMatchedCircle k} {Y Y' M : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.reverse.Surface → Y}
    {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}
    {oM : Manifold.Orientation (𝓡 3) M} {j : Y → M} {j' : Y' → M}
    (h : IsBorderedGluing o φ o' φ' oM j j') : ¬ IsBorderedGluing o φ o' φ' (-oM) j j' := by
  intro h'
  have := h.bordered.1.connectedSpace
  obtain ⟨y, hy⟩ := (ModelWithCorners.dense_interior (I := 𝓡∂ 3) (M := Y)).nonempty
  exact (h.left_interior y hy).2.not_neg (h'.left_interior y hy).2

/-! ### Solid tori

The boundary of the solid torus is parametrised by the square of a circle of genus one, followed by
an integer matrix on the two angles: the first is the longitude, the second the meridian. -/

section SolidTorus

open BorderedFloer.SolidModel (framed exchange leftHalf rightHalf)

variable {A B : Matrix (Fin 2) (Fin 2) ℤ}

/-- The solid torus with the parametrisation by an invertible matrix is a bordered manifold exactly
when the matrix has determinant one; with determinant minus one the parametrisation reverses the
orientation. -/
theorem isBorderedManifold_solidTorus_iff (Z : PointedMatchedCircle 1) (hA : IsUnit A.det) :
    IsBorderedManifold Z SolidModel.orientation (framed Z A) ↔ A.det = 1 :=
  SolidModel.isBorderedManifold_framed_iff Z hA

/-- Two parametrised solid tori are equivalent exactly when the same curve of the surface bounds a
disc in both, that is, when the second rows agree up to sign. -/
theorem isBorderedEquivalent_solidTorus_iff (Z : PointedMatchedCircle 1) (hA : A.det = 1)
    (hB : B.det = 1) : IsBorderedEquivalent SolidModel.orientation (framed Z A)
      SolidModel.orientation (framed Z B) ↔ B 1 = A 1 ∨ B 1 = -A 1 :=
  SolidModel.isBorderedEquivalent_framed_iff Z hA hB

/-- A Dehn twist along the disc gives another parametrisation of the same class. -/
theorem isBorderedEquivalent_dehnTwist (Z : PointedMatchedCircle 1) (n : ℤ) :
    IsBorderedEquivalent SolidModel.orientation (framed Z 1) SolidModel.orientation
      (framed Z !![1, n; 0, 1]) :=
  (isBorderedEquivalent_solidTorus_iff Z (by simp) (by simp [Matrix.det_fin_two])).2
    (Or.inl (by ext i; fin_cases i <;> simp [Matrix.one_apply]))

/-- With the two angles exchanged, and one of them reversed, the solid torus is a bordered manifold
of another class. -/
theorem exists_inequivalent_solidTori (Z : PointedMatchedCircle 1) :
    IsBorderedManifold Z SolidModel.orientation (framed Z 1) ∧
      IsBorderedManifold Z SolidModel.orientation (framed Z !![0, 1; -1, 0]) ∧
      ¬ IsBorderedEquivalent SolidModel.orientation (framed Z 1) SolidModel.orientation
        (framed Z !![0, 1; -1, 0]) := by
  have h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp [Matrix.det_fin_two]
  refine ⟨(isBorderedManifold_solidTorus_iff Z (by simp)).2 (by simp),
    (isBorderedManifold_solidTorus_iff Z (h ▸ isUnit_one)).2 h, fun e => ?_⟩
  rcases (isBorderedEquivalent_solidTorus_iff Z (by simp) h).1 e with e | e <;>
    simpa using congrFun e 0

/-- Two solid tori glue to the three-sphere, as the points with `‖a‖ ≤ ‖b‖` and those with
`‖b‖ ≤ ‖a‖`, exactly when their parametrisations correspond: the meridian of each is the longitude
of the other. -/
theorem isBorderedGluing_solidTori_iff (Z : PointedMatchedCircle 1) (hA : A.det = 1)
    (hB : B.det = 1) : IsBorderedGluing (Z := Z) SolidModel.orientation (framed Z.reverse A)
      SolidModel.orientation (framed Z B) (Manifold.sphereOrientation 3) leftHalf rightHalf ↔
        A * exchange = -(exchange * B) :=
  SolidModel.isBorderedGluing_sphere_iff Z hA hB

/-- There is a bordered manifold which is none with the opposite orientation. -/
theorem exists_not_isBorderedManifold_neg : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    IsBorderedManifold Z o φ ∧ ¬ IsBorderedManifold Z (-o) φ :=
  ⟨0, PointedMatchedCircleTest.sphere, _, _, _, _, _, _, _, isBorderedManifold_ball,
    not_isBorderedManifold_neg⟩

/-- There is a bordered manifold which is none any more when it gets a closed component: bordered
manifolds are connected. -/
theorem exists_not_isBorderedManifold_sum : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y C : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace C) (_ : T2Space C) (_ : CompactSpace C)
    (_ : ChartedSpace (EuclideanHalfSpace 3) C) (_ : IsManifold (𝓡∂ 3) ∞ C)
    (_ : BoundarylessManifold (𝓡∂ 3) C) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (oC : Manifold.Orientation (𝓡∂ 3) C),
    IsBorderedManifold Z o φ ∧ ¬ IsBorderedManifold Z (o.sum oC) (Sum.inl ∘ φ) := by
  have : T2Space (Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : CompactSpace
      (Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  refine ⟨0, PointedMatchedCircleTest.sphere, _,
    Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), _, _, _, _,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3), isBorderedManifold_ball,
    fun h => ?_⟩
  have := h.connectedSpace
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨c⟩ := hne
  obtain h | h := isClopen_iff.1 (isClopen_range_inl (X := ClosedBall 3)
    (Y := Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  · exact (range_nonempty _).ne_empty h
  · obtain ⟨x, hx⟩ := h.ge (mem_univ (Sum.inr (Manifold.ModelChange.equiv _ _ _ c)))
    exact Sum.inl_ne_inr hx

/-- There are two bordered manifolds which glue, and no longer glue when the parametrisation of one
of them is changed. -/
theorem exists_gluing_not_reparametrised : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y Y' M : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y') (_ : IsManifold (𝓡∂ 3) ∞ Y')
    (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ ψ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M),
    IsBorderedGluing o φ o' φ' oM j j' ∧ IsBorderedManifold Z.reverse o ψ ∧
      ¬ IsBorderedGluing o ψ o' φ' oM j j' := by
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp [Matrix.det_fin_two]
  refine ⟨1, PointedMatchedCircleTest.torus, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, (isBorderedGluing_solidTori_iff _ h Matrix.det_one).2 (by simp),
    (isBorderedManifold_solidTorus_iff _ (by simp)).2 Matrix.det_one, fun e => ?_⟩
  have := (isBorderedGluing_solidTori_iff _ Matrix.det_one Matrix.det_one).1 e
  simpa [exchange] using congrFun (congrFun this 0) 1

/-- There is a gluing which is none for the opposite orientation of the closed manifold. -/
theorem exists_gluing_not_neg : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y Y' M : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y') (_ : IsManifold (𝓡∂ 3) ∞ Y')
    (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M),
    IsBorderedGluing o φ o' φ' oM j j' ∧ ¬ IsBorderedGluing o φ o' φ' (-oM) j j' :=
  ⟨0, PointedMatchedCircleTest.sphere, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, isBorderedGluing_sphere, not_isBorderedGluing_neg isBorderedGluing_sphere⟩

/-- There is a gluing which is none any more when the closed manifold gets a second component that
the pieces do not meet. -/
theorem exists_gluing_not_sum : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y Y' M : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y') (_ : IsManifold (𝓡∂ 3) ∞ Y')
    (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M),
    IsBorderedGluing o φ o' φ' oM j j' ∧
      ¬ IsBorderedGluing o φ o' φ' (oM.sum oM) (Sum.inl ∘ j) (Sum.inl ∘ j') := by
  refine ⟨0, PointedMatchedCircleTest.sphere, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, isBorderedGluing_sphere, fun h => ?_⟩
  have h' := h.union_eq_univ.ge (mem_univ (Sum.inr (upperHalf (ballPoint 0))))
  simp at h'

end SolidTorus

/-! ### Homeomorphisms of the ball before the inclusions -/

/-- A radial homeomorphism of the ball that fixes the sphere fixes the parametrisation. -/
theorem radial_capBoundary {h : ClosedBall 3 → ClosedBall 3} {g : ℝ → ℝ}
    (hh : ∀ x, (h x).val = g ‖x.val‖ • x.val) (hg : g 1 = 1) (Z : PointedMatchedCircle 0)
    (x : Z.Surface) : h (capBoundary Z x) = capBoundary Z x := by
  have : ‖(capBoundary Z x).val‖ = 1 := by
    induction x using Quot.ind with
    | mk u => exact norm_capVec _
  exact ClosedBall.ext (by rw [hh, this, hg, one_smul])

/-- The centre of the ball is an interior point. -/
theorem isInteriorPoint_centre : (𝓡∂ 3).IsInteriorPoint (ClosedBall.ofSpace 0 : ClosedBall 3) := by
  rw [ClosedBall.isInteriorPoint_iff, ClosedBall.val_ofSpace (by simp)]
  simp

/-- There is a gluing which is none any more when one of the pieces is first mapped to itself by a
smooth homeomorphism that fixes the boundary but is no immersion inside, as `x ↦ |x|² x` is on a
ball. -/
theorem exists_gluing_not_immersed : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y Y' M : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y') (_ : IsManifold (𝓡∂ 3) ∞ Y')
    (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M) (h : Y ≃ₜ Y) (h' : Y' ≃ₜ Y'),
    IsBorderedGluing o φ o' φ' oM j j' ∧
      (ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ h ∧ (∀ x, h (φ x) = φ x) ∧
        ¬ IsBorderedGluing o φ o' φ' oM (j ∘ h) j') ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ h' ∧ (∀ x, h' (φ' x) = φ' x) ∧
        ¬ IsBorderedGluing o φ o' φ' oM j (j' ∘ h') := by
  obtain ⟨h, hh⟩ := ClosedBall.exists_homeomorph_radial (n := 3) (g := fun r => r ^ 2) (by fun_prop)
    (fun r _ => sq_nonneg r) (fun r hr s _ hrs => by
      show r * r ^ 2 < s * s ^ 2
      nlinarith [hr.1, mul_nonneg hr.1 hr.1, mul_pos (sub_pos.2 hrs) (sub_pos.2 hrs)]) (by norm_num)
  have hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ h := contMDiffOn_univ.1
    (ClosedBall.contMDiffOn_of_contMDiffOn_val ((((contDiff_norm_sq ℝ).smul
      contDiff_id).contMDiff.comp ClosedBall.contMDiff_val).contMDiffOn.congr fun x _ => hh x))
  have hb := radial_capBoundary (g := fun r => r ^ 2) hh (by norm_num)
  have hi := isInteriorPoint_centre
  exact ⟨0, PointedMatchedCircleTest.sphere, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, h, h, isBorderedGluing_sphere, ⟨hs, hb _, fun e =>
      ClosedBall.not_preservesAt_comp_of_val hh hs ((upperHalf_interior hi).1.mdifferentiableAt
        (by simp)) _ _ (e.left_interior _ hi).2⟩, hs, hb _, fun e =>
      ClosedBall.not_preservesAt_comp_of_val hh hs ((lowerHalf_interior hi).1.mdifferentiableAt
        (by simp)) _ _ (e.right_interior _ hi).2⟩

/-- There is a gluing which is none any more when one of the pieces is first mapped to itself by a
homeomorphism that fixes the boundary and preserves orientation inside, but is not smooth, as
`x ↦ (1 + |x|) x / 2` is on a ball. -/
theorem exists_gluing_not_smooth : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (Y Y' M : Type)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y') (_ : IsManifold (𝓡∂ 3) ∞ Y')
    (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.reverse.Surface → Y)
    (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y')
    (oM : Manifold.Orientation (𝓡 3) M) (j : Y → M) (j' : Y' → M) (h : Y ≃ₜ Y) (h' : Y' ≃ₜ Y'),
    IsBorderedGluing o φ o' φ' oM j j' ∧
      ((∀ a, (𝓡∂ 3).IsInteriorPoint a → o.PreservesAt o h a) ∧ (∀ x, h (φ x) = φ x) ∧
        ¬ IsBorderedGluing o φ o' φ' oM (j ∘ h) j') ∧
      (∀ a, (𝓡∂ 3).IsInteriorPoint a → o'.PreservesAt o' h' a) ∧ (∀ x, h' (φ' x) = φ' x) ∧
        ¬ IsBorderedGluing o φ o' φ' oM j (j' ∘ h') := by
  obtain ⟨h, hh⟩ := ClosedBall.exists_homeomorph_radial (n := 3) (g := fun r => (1 + r) / 2)
    (by fun_prop) (fun r hr => by positivity) (fun r hr s _ hrs => by
      show r * ((1 + r) / 2) < s * ((1 + s) / 2)
      nlinarith [hr.1]) (by norm_num)
  have hp : ∀ a, (𝓡∂ 3).IsInteriorPoint a →
      (ClosedBall.orientation 3).PreservesAt (ClosedBall.orientation 3) h a := fun a ha =>
    ClosedBall.preservesAt_of_val_eq_half hh ((ClosedBall.isInteriorPoint_iff a).1 ha)
  have hb := radial_capBoundary (g := fun r => (1 + r) / 2) hh (by norm_num)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 1 :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 4))).contMDiff.comp
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
  exact ⟨0, PointedMatchedCircleTest.sphere, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, h, h, isBorderedGluing_sphere, ⟨hp, hb _, fun e =>
      ClosedBall.not_contMDiffAt_of_val (j := upperHalf) hh hc 0
        (fun x => ClosedBall.hemisphere_apply_succ 1 x 0)
        (e.left_interior _ isInteriorPoint_centre).1⟩, hp, hb _, fun e =>
      ClosedBall.not_contMDiffAt_of_val (j := lowerHalf) hh hc 0
        (fun x => ClosedBall.hemisphere_apply_succ (-1) (reflectBall x) 0)
        (e.right_interior _ isInteriorPoint_centre).1⟩

end BorderedFloer.BorderedManifoldTest
