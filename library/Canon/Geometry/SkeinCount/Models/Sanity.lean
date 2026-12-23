/-
Tests for the local models of crossings.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.FurtherNotions.SkeinCountTests.AdaptedField
import Canon.Lemmas.SkeinCount.Adapted.Chain
import Canon.Lemmas.SkeinCount.CylinderChart
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.FlatChain
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Complex.Determinant
import Canon.Lemmas.SkeinCount.ClosedDisc
import Canon.Lemmas.SkeinCount.Cylinder.Disc
import Canon.Lemmas.SkeinCount.DiscMaps

/-!
# Tests for local models

The identity is an adapted chart of the flat brane; a reflection is not, nor is the inclusion of the
unit ball.  Every brane with adapted coordinates has some with the field along `∂/∂x₃`, and adapted
coordinates keep the orientation of the Lagrangian.  The branches of the models meet `ℝ³` and each
other at parameter zero only, and the smoothings have their boundary in `ℝ³`.  A curve has over each
point as many points as its model, and the orientation of its model.  The model pieces of the unit
disc are given by the orientation preserving diffeomorphisms onto its parts.
-/

namespace SkeinsOnBranes.ModelsSanity

open Set Module
open scoped Manifold ContDiff

/-- The identity is an adapted chart of the flat brane at every time. -/
theorem isAdaptedChart_id (s : ℝ) : Flat.brane.IsAdaptedChart s univ id := by
  refine ⟨isOpen_univ, bijOn_id univ, contMDiffOn_id, fun x _ => ?_, fun x _ => Flat.mem_range_real,
    fun m _ => ⟨1, one_ne_zero, ?_⟩,
    fun w _ => ⟨(Flat.im_chainMap w).1, (Flat.im_chainMap w).2, rfl,
      Flat.injective_mfderiv_chainMap w⟩, fun x _ => Flat.existsUnique_chainMap,
    fun w _ _ => Flat.preservesAt_chainMap w⟩
  · refine ⟨LinearEquiv.refl ℝ (Fin 3 → ℂ), fun v => ?_,
      Manifold.Orientation.reindex_finCongr_map_refl (E := Fin 3 → ℂ) _ _⟩
    rw [mfderiv_id]
    rfl
  · refine (DFunLike.congr_fun Flat.real.hasFDerivAt.hasMFDerivAt.mfderiv _).trans ?_
    funext k
    show ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) k : ℂ) = _
    fin_cases k <;> simp

/-- Some brane has an adapted chart. -/
theorem exists_adaptedChart :
    ∃ (B : BraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (s : ℝ)
      (U : Set (Fin 3 → ℂ)) (Φ : (Fin 3 → ℂ) → Fin 3 → ℂ), B.IsAdaptedChart s U Φ :=
  ⟨Flat.brane.toBraneFamily, 0, univ, id, isAdaptedChart_id 0⟩

/-- A solid cylinder around the third axis has an adapted chart. -/
theorem exists_adaptedChart_cylinder (s : ℝ) :
    ∃ Φ, Flat.brane.IsAdaptedChart s {z | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 / 8} Φ := by
  have hq : Flat.IsSquare fun z : Fin 3 → ℂ => 8 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
    refine ⟨contDiff_const.mul (((contDiff_apply ℝ ℂ (0 : Fin 3)).norm_sq ℝ).add
      ((contDiff_apply ℝ ℂ (1 : Fin 3)).norm_sq ℝ)), fun x => by positivity, fun c x => ?_,
      fun x t => by simp⟩
    simp only [Flat.scaleTwo, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨_, (congrArg (Flat.brane.IsAdaptedChart s · _) (Set.ext fun z => ?_)).mp
    (hq.isAdaptedChart s)⟩
  show 8 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) < 1 ↔ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 / 8
  constructor <;> intro h <;> linarith

/-- A translation off `ℝ³` is not an adapted chart. -/
theorem not_isAdaptedChart_shift :
    ¬ Flat.brane.IsAdaptedChart 0 univ fun z => z + Pi.single 0 Complex.I := by
  intro h
  have := (h.2.2.2.2.1 0 (mem_univ _)).1 ⟨0, map_zero Flat.real⟩ 0
  simp at this

/-- The inclusion of the unit ball is not an adapted chart: the model is the whole of `ℂ³`. -/
theorem not_isAdaptedChart_ball : ¬ Flat.brane.IsAdaptedChart 0 (Metric.ball 0 1) id := by
  rintro ⟨-, hb, -⟩
  obtain ⟨x, hx, rfl : x = 1⟩ := hb.surjOn (mem_univ 1)
  simp at hx

/-- Complex conjugation keeps `ℝ³` with its orientation, the field and the chain, but reverses `ℂ³`,
so it is not an adapted chart. -/
theorem not_isAdaptedChart_conj :
    ¬ Flat.brane.IsAdaptedChart 0 univ fun z i => starRingEnd ℂ (z i) := by
  intro h
  obtain ⟨A, hA, ho⟩ := h.2.2.2.1 0 (mem_univ _)
  let A' : (Fin 3 → ℂ) ≃ₗ[ℝ] Fin 3 → ℂ := A
  let D : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    ContinuousLinearMap.pi fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)
  have hD : A'.toLinearMap = LinearMap.pi fun i =>
      Complex.conjAe.toLinearEquiv.toLinearMap.comp (LinearMap.proj i) := LinearMap.ext fun v =>
    (hA v).trans (DFunLike.congr_fun (D.hasFDerivAt.hasMFDerivAt (x := 0)).mfderiv v)
  have h1 : 0 < LinearMap.det A'.toLinearMap :=
    (_root_.Orientation.map_eq_iff_det_pos Flat.frame.orientation A' (Fintype.card_fin _)).1
      ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho)
  rw [hD, LinearMap.det_pi] at h1
  norm_num [Complex.det_conjAe] at h1

/-- The reflection in the first axis keeps `ℂ³`, `ℝ³`, the field and the chain, but reverses the
orientations of `ℝ³` and the chain, so it is not an adapted chart. -/
theorem not_isAdaptedChart_reflection :
    ¬ Flat.brane.IsAdaptedChart 0 univ fun z => ![-z 0, z 1, z 2] := by
  intro h
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi ![-EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 2]
  have hD : (fun m' i => ((![-Flat.brane.map 0 m' 0, Flat.brane.map 0 m' 1,
      Flat.brane.map 0 m' 2] : Fin 3 → ℂ) i).re) = D := by
    funext m' i
    fin_cases i <;> simp [D, Flat.brane, Flat.real_apply]
  have hp : 0 < (Pi.basisFun ℝ (Fin 3)).det fun i => D (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    have h1 := (Manifold.Orientation.preservesAt_ofModel_iff_det_pos finrank_euclideanSpace_fin
      (finrank_fin_fun ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Basis.orientation_reindex _ _) (Pi.basisFun ℝ (Fin 3))).1
        (hD ▸ h.preservesAt_map (m := 0) (mem_univ _))
    rwa [mfderiv_eq_fderiv, D.fderiv] at h1
  rw [Basis.det_apply, Matrix.det_fin_three] at hp
  simp [D, Basis.toMatrix_apply] at hp
  linarith

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- The symmetry `(z₁, z₂, z₃) ↦ (z₂, z₁, -z₃)` of the model reverses the direction of the field, so
the two directions are equivalent. -/
theorem isAdaptedChart_flip (h : B.IsAdaptedChart s U Φ) :
    B.IsAdaptedChart s U fun x => ![Φ x 1, Φ x 0, -Φ x 2] := by
  convert FurtherNotions.SkeinCountTests.isAdaptedChart_axisFlip h using 1
  funext x k
  fin_cases k <;> rfl

/-- There are always coordinates with the field along the positive third axis. -/
theorem exists_isAdaptedChart_pos [BoundarylessManifold IM M] (h : B.IsAdaptedChart s U Φ) :
    ∃ Ψ, B.IsAdaptedChart s U Ψ ∧ ∀ m, B.map s m ∈ U → ∃ r : ℝ, 0 < r ∧
      (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Ψ (B.map s m')) m
        (B.vectorField s m)) = Pi.single 2 (r : ℂ) :=
  FurtherNotions.SkeinCountTests.exists_isAdaptedChart_pos h

/-- An adapted chart carries the orientation of the Lagrangian to that of `ℝ³`. -/
theorem preservesAt_lagrangian (h : B.IsAdaptedChart s U Φ) {m : M} (hm : B.map s m ∈ U) :
    B.orientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ)
      ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation)
        (fun m' k => (Φ (B.map s m') k).re) m :=
  h.preservesAt_map hm

/-- In the coordinates `(y₃, x₁, x₂, x₃)` the half `y₃ < 0` of the chain is positive and the half
`y₃ > 0` negative. -/
theorem preservesAt_chain_iff (h : B.IsAdaptedChart s U Φ) {w : B.Chain}
    (hw : B.chainMap s w ∈ U) (hy : (Φ (B.chainMap s w) 2).im ≠ 0) :
    B.chainOrientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ)
      ((Pi.basisFun ℝ (Fin 4)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation)
        (fun v => ![(Φ (B.chainMap s v) 2).im, (Φ (B.chainMap s v) 0).re,
          (Φ (B.chainMap s v) 1).re, (Φ (B.chainMap s v) 2).re]) w ↔
      (Φ (B.chainMap s w) 2).im < 0 := by
  convert h.preservesAt_chainCoord_iff hw hy using 2
  · rfl
  · exact funext fun v => (chainCoord_apply _).symm

end General

/-- The branches of a hyperbolic crossing have their boundary in `ℝ³` and meet there only at
parameter zero. -/
theorem hyperbolicBranches_spec (t : ℝ) :
    (∀ b (x : ℝ) k, (hyperbolicBranches t b x k).im = 0) ∧
      ((∃ x y : ℂ, hyperbolicBranches t false x = hyperbolicBranches t true y) ↔ t = 0) := by
  refine ⟨fun b x k => by cases b <;> fin_cases k <;> simp [hyperbolicBranches], ?_, fun h => ?_⟩
  · rintro ⟨x, y, h⟩
    have := congrFun h 2
    simpa [hyperbolicBranches] using this.symm
  · exact ⟨0, 0, by funext k; fin_cases k <;> simp [hyperbolicBranches, h]⟩

/-- **The sign of a hyperbolic crossing.**  Seen along the third axis the boundaries of the two
branches cross negatively at a positive parameter and positively at a negative one. -/
theorem hyperbolicBranches_sign (t : ℝ) :
    (Pi.basisFun ℝ (Fin 3)).det
      ![fun k => deriv (fun x : ℝ => (hyperbolicBranches t false x k).re) 0,
        fun k => deriv (fun x : ℝ => (hyperbolicBranches t true x k).re) 0,
        fun k => (hyperbolicBranches t false 0 k).re - (hyperbolicBranches t true 0 k).re] = -t := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, hyperbolicBranches]

/-- The smoothing of a hyperbolic crossing lies on `z₀ z₁ = r²` and both edges of its strip go to
`ℝ³`. -/
theorem hyperbolicSmoothing_spec (r : ℝ) (z : ℂ) :
    hyperbolicSmoothing r z 0 * hyperbolicSmoothing r z 1 = (r : ℂ) ^ 2 ∧
      ((z.im = 0 ∨ z.im = Real.pi) → ∀ k, (hyperbolicSmoothing r z k).im = 0) := by
  refine ⟨?_, fun hz k => ?_⟩
  · simp [hyperbolicSmoothing, Complex.exp_neg]
    field_simp
  · fin_cases k <;> simp [hyperbolicSmoothing, Complex.exp_im]
    all_goals rcases hz with h | h <;> simp [h]

/-- The branches with boundary live on the half-plane above the real axis, with this axis as
boundary. -/
theorem upperPlane_spec :
    (∀ x : ℝ, (x : ℂ) ∈ upperPlane) ∧ Complex.I ∈ upperPlane ∧ -Complex.I ∉ upperPlane := by
  simp [upperPlane]

/-- The smoothed branches live on a strip of height `π`, resp. on the outside of a disc, with the
boundary. -/
theorem smoothing_domains :
    (Real.pi : ℂ) * Complex.I ∈ hyperbolicDomain ∧ (0 : ℂ) ∈ hyperbolicDomain ∧
      (1 : ℂ) ∈ ellipticDomain 1 ∧ (2 : ℂ) ∈ ellipticDomain 1 ∧ (0 : ℂ) ∉ ellipticDomain 1 := by
  simp [hyperbolicDomain, ellipticDomain, Real.pi_nonneg]

/-- The branch of an elliptic crossing is holomorphic in the plane and meets `ℝ³` only at
parameter zero and the origin. -/
theorem ellipticBranch_spec (t : ℝ) (w : ℂ) :
    ((∀ k, (ellipticBranch t w k).im = 0) ↔ w = 0 ∧ t = 0) ∧
      ∀ c : ℂ, ellipticBranch 0 (c * w) = c • ellipticBranch 0 w := by
  refine ⟨⟨fun h => ?_, fun ⟨a, b⟩ k => by fin_cases k <;> simp [ellipticBranch, a, b]⟩,
    fun c => by funext k; fin_cases k <;> simp [ellipticBranch]; ring⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [ellipticBranch] at h0 h1 h2
  exact ⟨Complex.ext (by simpa using h1) (by simpa using h0), h2⟩

/-- The smoothing of an elliptic crossing sends the circle of radius `r` into `ℝ³` and is the
branch at radius zero. -/
theorem ellipticSmoothing_spec (r : ℝ) (hr : r ≠ 0) (θ : ℝ) (w : ℂ) :
    (∀ k, (ellipticSmoothing r (r * Circle.exp θ) k).im = 0) ∧
      ellipticSmoothing 0 w = ellipticBranch 0 w := by
  refine ⟨fun k => ?_, by funext k; fin_cases k <;> simp [ellipticSmoothing, ellipticBranch]⟩
  have e : (r : ℂ) ^ 2 / (r * Circle.exp θ) = r * (starRingEnd ℂ) (Circle.exp θ : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Complex.ofReal_ne_zero.2 hr, Circle.coe_ne_zero]
  simp only [ellipticSmoothing, e]
  fin_cases k <;> simp

/-- The tangency family has velocity `(0, s, e)` at the origin, along the third axis exactly at
parameter zero. -/
theorem tangencyCurve_deriv (e s : ℝ) :
    deriv (tangencyCurve e s) 0 = ![0, (s : ℂ), (e : ℂ)] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_)
  have h := hasDerivAt_id (0 : ℂ)
  fin_cases k
  · simpa [tangencyCurve] using hasDerivAt_pow 2 (0 : ℂ)
  · simpa [tangencyCurve] using h.fun_mul ((hasDerivAt_pow 2 (0 : ℂ)).add_const (s : ℂ))
  · simpa [tangencyCurve] using h.const_mul (e : ℂ)

/-- The curves of the tangency family are graphs over the third axis, cut out by `x₁ = x₃²` and
`x₂ = ±x₃ (x₁ + s)`. -/
theorem tangencyCurve_spec {e : ℝ} (he : e ^ 2 = 1) (s : ℝ) (z : ℂ) :
    tangencyCurve e s z 0 = tangencyCurve e s z 2 ^ 2 ∧
      tangencyCurve e s z 1 = e * tangencyCurve e s z 2 * (tangencyCurve e s z 0 + s) := by
  have he' : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  constructor
  · simp [tangencyCurve, mul_pow, he']
  · simp [tangencyCurve, ← mul_assoc, ← sq, he']

section Pieces

open Metric Canon.Models.CayleyDisc
open Cylinder (discCurve firstAxis_apply)
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {u : NodalMap E X} {U : Set X}
  {Φ : X → Fin 3 → ℂ} {D : Set ℂ}

/-- Over each point of a chart a curve has as many points as its model. -/
theorem encard_fibre {ι : Type} {f : ι → ℂ → Fin 3 → ℂ} (h : u.IsModelPiece U Φ D f)
    (hΦ : InjOn Φ U) {x : X} (hx : x ∈ U) :
    (u.toFun ⁻¹' {x}).encard = {q : ι × ℂ | q.2 ∈ D ∧ f q.1 q.2 = Φ x}.encard := by
  obtain ⟨ψ, hinj, himg, hψ⟩ := h
  rw [← InjOn.encard_image (hinj.mono fun q hq => hq.1)]
  congr 1
  ext p
  constructor
  · rintro rfl
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (himg.symm.subset hx)
    exact ⟨(i, z), ⟨hz, ((hψ i).2.1 z hz).symm⟩, rfl⟩
  · rintro ⟨⟨i, z⟩, ⟨hz, hq⟩, rfl⟩
    exact hΦ (himg.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩)) hx
      (((hψ i).2.1 z hz).trans hq)

/-- The part of a curve in a chart is connected if its model is one curve on a connected domain. -/
theorem isPreconnected_preimage {f : Unit → ℂ → Fin 3 → ℂ} (h : u.IsModelPiece U Φ D f)
    (hD : IsPreconnected D) : IsPreconnected (u.toFun ⁻¹' U) := by
  obtain ⟨ψ, -, himg, hψ⟩ := h
  rw [← himg, show (⋃ i, ψ i '' D) = ψ () '' D from iSup_unique _]
  exact hD.image _ (hψ ()).1.continuousOn

/-- The disc `z ↦ (z, 0, 0)` is this curve on the closed unit disc. -/
theorem isModelPiece_disc :
    discCurve.IsModelPiece univ id (closedBall 0 1) fun (_ : Unit) z => ![z, 0, 0] :=
  ⟨fun _ => Disc.ofBall,
    fun a ha b hb h => Prod.ext rfl (Disc.val_ofBall ha ▸ Disc.val_ofBall hb ▸ congrArg val h),
    (iUnion_const _).trans (eq_univ_of_forall fun p =>
      ⟨val p, mem_closedBall_zero_iff.2 (norm_val_le p), Disc.ofBall_val p⟩),
    fun _ => ⟨Disc.contMDiffOn_ofBall,
      fun z hz => (firstAxis_apply _).trans (by rw [Disc.val_ofBall hz]),
      fun _ => Disc.det_ofBall_pos⟩⟩

/-- A model curve has its orientation: the disc `z ↦ (z, 0, 0)` is not `z ↦ (z̄, 0, 0)`. -/
theorem not_isModelPiece_conj :
    ¬ discCurve.IsModelPiece univ id (closedBall 0 1) fun (_ : Unit) z => ![conj z, 0, 0] := by
  rintro ⟨ψ, -, -, hψ⟩
  have hv (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : val (ψ () z) = conj z := by
    have h := congrFun ((hψ ()).2.1 z hz) 0
    exact (congrFun (firstAxis_apply _) 0).symm.trans h
  refine (Disc.det_neg_of_conj (f := ψ ()) ?_).not_gt ((hψ ()).2.2 0 (mem_interior_iff_mem_nhds.2
    (closedBall_mem_nhds _ one_pos)))
  filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz using hv z hz

/-- **Pieces of the disc.**  The curves `z ↦ (G i z, 0, 0)` on `D` are the part of the unit disc over
`V` exactly if the maps `G i` are smooth on `D` and preserve orientation, and together they carry the
copies of `D` bijectively to the part of `V` in the disc. -/
theorem isModelPiece_disc_iff {ι : Type} {V D : Set ℂ} {G : ι → ℂ → ℂ} :
    Cylinder.discCurve.IsModelPiece {x | x 0 ∈ V} id D (fun i z => ![G i z, 0, 0]) ↔
      BijOn (fun p : ι × ℂ => G p.1 p.2) {p | p.2 ∈ D} (V ∩ Metric.closedBall 0 1) ∧
        ∀ i, ContDiffOn ℝ ∞ (G i) D ∧
          ∀ z ∈ interior D, 0 < LinearMap.det (fderiv ℝ (G i) z : ℂ →ₗ[ℝ] ℂ) := by
  have hx (p : Surface) : Cylinder.discCurve.toFun p = ![val p, 0, 0] := Cylinder.firstAxis_apply _
  have hmem (p : Surface) : p ∈ Cylinder.discCurve.toFun ⁻¹' {x | x 0 ∈ V} ↔ val p ∈ V :=
    iff_of_eq (congrArg (· ∈ V) (congrFun (hx p) 0))
  have hd {i : ι} {z : ℂ} (h : ContDiffOn ℝ ∞ (G i) D) (hz : z ∈ interior D) :
      HasFDerivAt (G i) (fderiv ℝ (G i) z) z :=
    ((h.contDiffAt (mem_interior_iff_mem_nhds.1 hz)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · rintro ⟨ψ, hinj, hcov, h⟩
    have hval (i : ι) {z : ℂ} (hz : z ∈ D) : val (ψ i z) = G i z :=
      congrFun ((hx _).symm.trans ((h i).2.1 z hz)) 0
    have hG (i : ι) : ContDiffOn ℝ ∞ (G i) D :=
      (contMDiffOn_iff_contDiffOn.1 (Disc.contMDiff_val.comp_contMDiffOn (h i).1)).congr
        fun z hz => (hval i hz).symm
    refine ⟨⟨?_, ?_, ?_⟩, fun i => ⟨hG i, fun z hz => ?_⟩⟩
    · rintro ⟨i, z⟩ hz
      have hm : ψ i z ∈ ⋃ j, ψ j '' D := mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩
      exact (congrArg (· ∈ V ∩ Metric.closedBall 0 1) (hval i hz)).mp ⟨(hmem _).1 (hcov.le hm), (ψ i z).2⟩
    · rintro ⟨i, z⟩ hz ⟨j, w⟩ hw e
      exact hinj hz hw (val_injective ((hval i hz).trans (e.trans (hval j hw).symm)))
    · rintro v ⟨hv, h1⟩
      obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 (hcov.ge ((hmem ⟨v, h1⟩).2 hv))
      exact ⟨(i, z), hz, (hval i hz).symm.trans (congrArg val e)⟩
    · refine (Disc.det_chartAt_pos_iff (hd (hG i) hz) ?_).1 ((h i).2.2 z hz)
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy using hval i (interior_subset hy)
  · rintro ⟨hb, h⟩
    have hval (i : ι) {z : ℂ} (hz : z ∈ D) : val (Disc.retract (G i z)) = G i z :=
      congrArg val (Disc.retract_val ⟨G i z, (hb.mapsTo (x := (i, z)) hz).2⟩)
    refine ⟨fun i z => Disc.retract (G i z), fun p hp q hq e => hb.injOn hp hq ?_, ?_, fun i =>
      ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩⟩
    · exact (hval _ hp).symm.trans ((congrArg val e).trans (hval _ hq))
    · refine Set.ext fun p => ⟨fun hp => (hmem p).2 ?_, fun hp => ?_⟩
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
        exact (congrArg (· ∈ V) (hval i hz)).mpr (hb.mapsTo (x := (i, z)) hz).1
      · obtain ⟨⟨i, z⟩, hz, e⟩ := hb.surjOn ⟨(hmem p).1 hp, p.2⟩
        exact mem_iUnion.2 ⟨i, z, hz, (congrArg Disc.retract e).trans (Disc.retract_val p)⟩
    · exact Disc.contMDiffWithinAt_of_contDiffWithinAt ((h i).1 z hz)
        (eventually_mem_nhdsWithin.mono fun y hy => hval i hy) (hval i hz)
    · exact (hx _).trans (by rw [hval i hz])
    · refine (Disc.det_chartAt_pos_iff (f := fun y => Disc.retract (G i y)) (hd (h i).1 hz) ?_).2
        ((h i).2 z hz)
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy using hval i (interior_subset hy)

end Pieces

end SkeinsOnBranes.ModelsSanity
