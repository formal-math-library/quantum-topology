/-
The column across a non-separating cut read by a graph beside the unit circle.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ColumnPlace
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfCollar
import Canon.DGGPR.Proofs.ClosedInvariant.TradePicture
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationReading
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedWindow
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegularLevels
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ReframeCarried
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The column of a non-separating cut

Let a graph cut along a non-separating sphere be read in space beside the unit circle.  A motion
gives the points of the column across the sphere their coordinates and carries the circle round
the lower part of the column.  The moved graph, its bands turned in the column, is there a
straight row at the lanes with the ends of the row of legs, and it has the same picture.

## Main results

* `DGGPR.SphereSum.windowMap_columnPlace_notMem`
* `DGGPR.SphereSum.IsSelfFigureCut.exists_columnReading`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric Filter RibbonGraphB
open Canon Canon.CircleSurgery DGGPR.Spanning
open Canon.Skein (RibbonPicture columnBox IsStraightRow)
open Canon.Skein.RibbonLevel (ClosedGraph)
open RibbonSkein.OtherBridge (frame3 isPositiveFrame_frame3_euclidean_iff)
open scoped Manifold ContDiff Topology Real

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors of space. -/
private def frameDet (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- A positive linear map carries exactly the triples of positive determinant to positive
frames. -/
private lemma isPositiveFrame_frame3_map_iff {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {y : M} {A : E3 →ₗ[ℝ] E3}
    (hA : PreservesOrientation A (euclideanOrientation 3) (o.toFun y)) (a b c : E3) :
    Canon.IsPositiveFrame (o.toFun y) (frame3 (x := y) (A a) (A b) (A c)) ↔
      0 < frameDet a b c := by
  have e : (Manifold.Orientation.euclidean 3).toFun (0 : E3) = euclideanOrientation 3 :=
    congrFun (congrArg ManifoldOrientation.orient (Manifold.Orientation.toOther_euclidean 3)) 0
  refine Iff.trans ?_ (isPositiveFrame_frame3_euclidean_iff (0 : E3) a b c)
  rw [e]
  obtain ⟨h, hA⟩ := hA
  refine Iff.trans (iff_of_eq (congrArg (Canon.IsPositiveFrame (o.toFun y)) ?_)) (hA _).symm
  funext i
  show ![A a, A b, A c] (Fin.cast _ i) = A (![a, b, c] (Fin.cast _ (Fin.cast h i)))
  simp only [Fin.cast_eq_self]
  generalize Fin.cast finrank_euclideanSpace_fin i = j
  fin_cases j <;> rfl

variable {f k : ℝ → ℝ} {n : ℕ}

/-- A change of the height. -/
private def heightChange (k : ℝ → ℝ) (z : E3) : E3 := !₂[z 0, k (z 1), z 2]

private lemma contDiff_heightChange (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (heightChange k) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact hk.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private lemma isPositiveEmbedding_heightChange (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ t, 0 < deriv k t) :
    Canon.Skein.IsPositiveEmbedding (standardOrientation 3) (heightChange k) := by
  refine isPositiveEmbedding_of_det_fderiv_pos (contDiff_heightChange hk) (fun a b e => ?_)
    fun z => ?_
  · ext i
    fin_cases i
    · simpa [heightChange] using congrArg (fun q : E3 => q 0) e
    · exact (strictMono_of_deriv_pos hk').injective
        (by simpa [heightChange] using congrArg (fun q : E3 => q 1) e)
    · simpa [heightChange] using congrArg (fun q : E3 => q 2) e
  have hd := (contDiff_heightChange hk).differentiable (by simp) z
  have hF : ∀ u : E3, fderiv ℝ (heightChange k) z u = !₂[u 0, deriv k (z 1) * u 1, u 2] :=
    fun u => by
    ext i
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd.hasFDerivAt
    refine (hc.hasLineDerivAt u).unique ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.hasLineDerivAt u
    · exact (((hk.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)).hasLineDerivAt u
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.hasLineDerivAt u
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hF, hk' _]

/-- The coordinates are a positive embedding of space. -/
private lemma isPositiveEmbedding_columnPlace (hp : IsColumnProfile n f k) :
    Canon.Skein.IsPositiveEmbedding (standardOrientation 3) (columnPlace f k) := by
  have hb := isPositiveEmbedding_smul_boxShell one_pos
  simp only [one_smul] at hb
  have h := (isPositiveEmbedding_windowColumn hp.contDiff_place hp.deriv_place).comp hb.2.1
    hb.1.injective hb.isOrientationPreserving
  exact (isPositiveEmbedding_heightChange hp.contDiff_height hp.deriv_height).comp h.2.1
    h.1.injective h.isOrientationPreserving

/-- Beside the unit circle they are one too. -/
private lemma isPositiveEmbedding_windowMap_columnPlace (hp : IsColumnProfile n f k) :
    Canon.Skein.IsPositiveEmbedding (standardOrientation 3) (windowMap ∘ columnPlace f k) := by
  have h := isPositiveEmbedding_boxSpace_windowColumn hp.contDiff_place hp.deriv_place
  rw [show windowMap ∘ columnPlace f k = (boxSpace ∘ windowColumn f) ∘ heightChange k from
    funext fun z => windowMap_boxShell _]
  exact (isPositiveEmbedding_heightChange hp.contDiff_height hp.deriv_height).comp h.2.1
    h.1.injective h.isOrientationPreserving

/-- The coordinates are in the window, in the collar and below the radius three. -/
private lemma columnPlace_mem (f k : ℝ → ℝ) (z : E3) :
    columnPlace f k z ∈ range boxShell ∧ ‖columnPlace f k z‖ < 3 ∧
      columnPlace f k z ∈ collarShell := by
  have h := heightRadius_mem (k (z 1))
  rw [← norm_columnPlace f k z] at h
  exact ⟨mem_range_self _, h.2, by linarith [h.1], by linarith [h.2]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier} {e : N.carrier → M.carrier}
  {TX : InManifold C M.orientation} {T : InManifold C N.orientation} {row : List (C × Bool)}
  {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}

/-- The point of space on the ray of a leg. -/
private def rowRay (row : List (C × Bool)) (j : Fin row.length) : E3 :=
  !₂[legPlace row.length j - 1 / 2, -1, 0]

private lemma sphereTurn_differential {a t : ℝ} (ht : t ≠ 0) :
    Canon.sphereTurn (t • (!₂[a, 1, 0] : E3)) = (4 / ((1 + a ^ 2) * t)) • !₂[a, -1, 0] ∧
    fderiv ℝ Canon.sphereTurn (t • !₂[a, 1, 0]) !₂[a, 1, 0] =
      (-(4 / ((1 + a ^ 2) * t ^ 2))) • !₂[a, -1, 0] ∧
    fderiv ℝ Canon.sphereTurn (t • !₂[a, 1, 0]) (EuclideanSpace.single 2 1) =
      (4 / ((1 + a ^ 2) * t ^ 2)) • EuclideanSpace.single 2 1 := by
  have hq : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hS : ∀ r y : ℝ, Canon.sphereTurn (r • !₂[a, 1, 0] + !₂[0, 0, y]) =
      (4 / (r ^ 2 * (1 + a ^ 2) + y ^ 2)) • !₂[r * a, -r, y] := fun r y => by
    have e : ‖(r • !₂[a, 1, 0] + !₂[0, 0, y] : E3)‖ ^ 2 = r ^ 2 * (1 + a ^ 2) + y ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      ring
    rw [Canon.sphereTurn, e, ModifiedStrand.mirror_apply_o]
    ext i
    fin_cases i <;> simp
  have h0 : (!₂[0, 0, 0] : E3) = 0 := by
    ext i
    fin_cases i <;> simp
  have hne : t • !₂[a, 1, 0] ≠ (0 : E3) := fun e => by
    simpa [ht] using congrArg (fun q : E3 => q 1) e
  have hd : DifferentiableAt ℝ Canon.sphereTurn (t • !₂[a, 1, 0]) :=
    differentiableAt_sphereTurn hne
  refine ⟨?_, ?_, ?_⟩
  · have h := hS t 0
    rw [h0, add_zero] at h
    rw [h]
    ext i
    fin_cases i <;> simp <;> field_simp
  · refine (hd.hasFDerivAt.hasLineDerivAt (!₂[a, 1, 0] : E3)).unique ?_
    show HasDerivAt (fun s : ℝ => Canon.sphereTurn (t • !₂[a, 1, 0] + s • !₂[a, 1, 0])) _ 0
    have hd' : HasDerivAt (fun s : ℝ => (4 / (1 + a ^ 2)) * (t + s)⁻¹)
        (-(4 / ((1 + a ^ 2) * t ^ 2))) 0 := by
      have hi := ((hasDerivAt_id' (0 : ℝ)).const_add t).fun_inv (by simpa using ht)
      refine (hi.const_mul (4 / (1 + a ^ 2))).congr_deriv ?_
      simp
      field_simp
    refine (hd'.smul_const (!₂[a, -1, 0] : E3)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
      (show t + id (0 : ℝ) ≠ 0 by simpa using ht)] with s hs
    have h := hS (t + s) 0
    rw [h0, add_zero, add_smul] at h
    rw [h]
    have hs' : t + s ≠ 0 := hs
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  · refine (hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).unique ?_
    show HasDerivAt (fun s : ℝ =>
      Canon.sphereTurn (t • !₂[a, 1, 0] + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) _ 0
    have e : ∀ s : ℝ, s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = (!₂[0, 0, s] : E3) :=
      fun s => by
      ext i
      fin_cases i <;> simp
    have ev : ∀ s : ℝ, (!₂[t * a, -t, s] : E3) =
        !₂[t * a, -t, 0] + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun s => by
      ext i
      fin_cases i <;> simp
    simp only [e, hS]
    have hc : HasDerivAt (fun s : ℝ => 4 / (t ^ 2 * (1 + a ^ 2) + s ^ 2)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_div ((hasDerivAt_pow 2 (0 : ℝ)).const_add _)
        (by positivity)).congr_deriv (by simp)
    have hv : HasDerivAt (fun s : ℝ => (!₂[t * a, -t, s] : E3))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      rw [funext ev]
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (!₂[t * a, -t, 0] : E3)
    refine (hc.smul hv).congr_deriv ?_
    ext i
    fin_cases i <;> simp [mul_comm]

/-- The data of a leg at a point of the collar. -/
private def HasLeg (Φ : E3 → M.carrier) (row : List (C × Bool)) (w : E3)
    (z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) : Prop :=
  ∃ (j : Fin row.length) (s ρ a l : ℝ), 0 < s ∧ 0 < ρ ∧ 0 < a ∧ w = s • rowRay row j ∧
    (z.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) Φ w (-(outward (row.get j).2 * ρ) • rowRay row j) ∧
    (z.2.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) Φ w
      (a • EuclideanSpace.single 2 1 + l • rowRay row j) ∧
    z.2.2.2 = (row.get j).1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private lemma ofCoords3_legRay (row : List (C × Bool)) (j : Fin row.length) :
    _root_.Skein.ofCoords3 (legRay row.length j) = rowRay row j :=
  _root_.Skein.ofCoords3_apply _

/-- The turned coordinates as a linear map. -/
private def turnedLinear : ℝ × ℝ × ℝ →L[ℝ] E3 :=
  _root_.Skein.ofCoords3.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (-ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private lemma coe_turnedLinear : ⇑turnedLinear = turnedPoint := rfl

private lemma isOpen_collarShell : IsOpen (collarShell : Set E3) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma mfderiv_push {g : E3 → N.carrier} {L : ℝ × ℝ × ℝ →L[ℝ] E3} {p : ℝ × ℝ × ℝ}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (L p))
    (he : MDifferentiableAt (𝓡 3) (𝓡 3) e (g (L p))) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡 3) (𝓡 3) e (g (L p)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (g ∘ ⇑L) p v) : E3) =
      mfderiv (𝓡 3) (𝓡 3) (e ∘ g) (L p) (L v) := by
  rw [mfderiv_comp (L p) he hg, mfderiv_comp p hg L.differentiableAt.mdifferentiableAt]
  show mfderiv (𝓡 3) (𝓡 3) e (g (L p)) (mfderiv (𝓡 3) (𝓡 3) g (L p)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (⇑L) p v)) = _
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- **The legs at the collar.**  A point of a strand of the graph in the glued collar is that of a
leg, with the direction inwards or outwards as the end points up or down. -/
private lemma hasLeg (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) {w : E3} (hw : w ∈ collarShell)
    {z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ TX.strands) (he : z.1 = e (φ₁ w)) : HasLeg (e ∘ φ₁) row w z := by
  obtain ⟨z₀, ⟨hz₀, hout⟩, rfl⟩ := h.strands.subset hz
  have hde : ∀ {p : N.carrier}, p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 →
      MDifferentiableAt (𝓡 3) (𝓡 3) e p := fun hp =>
    (h.cut.exterior.isLocalDiffeomorphAt _ hp).mdifferentiableAt (by simp)
  have hd1 : ∀ p : E3, MDifferentiableAt (𝓡 3) (𝓡 3) φ₁ p := fun p =>
    (h.cut.isLocalDiffeomorph.1 p).mdifferentiableAt (by simp)
  have hd2 : ∀ p : E3, MDifferentiableAt (𝓡 3) (𝓡 3) φ₂ p := fun p =>
    (h.cut.isLocalDiffeomorph.2 p).mdifferentiableAt (by simp)
  have hm : ∀ (g : E3 → M.carrier) {p p' u u' : E3}, p = p' → u = u' →
      (mfderiv (𝓡 3) (𝓡 3) g p u : E3) = mfderiv (𝓡 3) (𝓡 3) g p' u' := by
    rintro g p p' u u' rfl rfl
    rfl
  rcases h.cut.eq_iff _ hout _ (h.cut.notMem_of_mem_collarShell hw) he with
    hp | ⟨v, hv, ⟨-, hq⟩ | ⟨hq, hp⟩⟩
  · obtain ⟨z', hz', rfl⟩ := (congrArg Prod.fst h.ball₁).subset
      (show z₀ ∈ {z ∈ T.strands | z.1 ∈ φ₁ '' closedBall 0 4} from
        ⟨hz₀, w, mem_closedBall_zero_iff.2 hw.2.le, hp.symm⟩)
    obtain ⟨j, s, ρ, a, l, hρ, ha, hs, rfl⟩ := (mem_capFigure_fst_iff u₀ z').1 hz'
    have hs0 : 0 < s := pos_of_mul_pos_left
      ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) (Real.sqrt_nonneg _)
    have hpt : _root_.Skein.ofCoords3 (s • legRay row.length j) = s • rowRay row j := by
      rw [map_smul, ofCoords3_legRay]
    obtain rfl : s • rowRay row j = w := hpt ▸ h.cut.injective.1 hp
    refine ⟨j, s, ρ, a, l, hs0, hρ, ha, rfl, ?_, ?_, rfl⟩
    · show (mfderiv (𝓡 3) (𝓡 3) e _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
        (φ₁ ∘ ⇑_root_.Skein.ofCoords3) _ _) : E3) = _
      exact (mfderiv_push (hd1 _) (hde hout) _).trans (hm _ hpt
        (by rw [map_smul, ofCoords3_legRay]))
    · show (mfderiv (𝓡 3) (𝓡 3) e _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
        (φ₁ ∘ ⇑_root_.Skein.ofCoords3) _ _) : E3) = _
      refine (mfderiv_push (hd1 _) (hde hout) _).trans (hm _ hpt ?_)
      rw [map_add, map_smul, map_smul, ofCoords3_legRay]
      congr 2
      rw [_root_.Skein.ofCoords3_apply]
      ext i
      fin_cases i <;> simp
  · exact absurd (mem_image_of_mem φ₂ (mem_closedBall_zero_iff.2
      (sphereTurn_mem_collarShell hv).2.le)) (disjoint_left.1 h.cut.disjoint
        ⟨w, mem_closedBall_zero_iff.2 hw.2.le, hq⟩)
  · obtain rfl : w = v := h.cut.injective.1 hq
    have hu := sphereTurn_mem_collarShell hw
    obtain ⟨z', hz', rfl⟩ := (congrArg Prod.fst h.ball₂).subset
      (show z₀ ∈ {z ∈ T.strands | z.1 ∈ φ₂ '' closedBall 0 4} from
        ⟨hz₀, _, mem_closedBall_zero_iff.2 hu.2.le, hp.symm⟩)
    obtain ⟨j, s, ρ, a, l, hρ, ha, hs, rfl⟩ := (mem_cupFigure_fst_iff v₀ z').1 hz'
    have hs0 : 0 < s := pos_of_mul_pos_left
      ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) (Real.sqrt_nonneg _)
    set x := legPlace row.length j - 1 / 2 with hx
    set b : E3 := !₂[x, 1, 0]
    have hb : turnedLinear (legRay row.length j) = b := by
      rw [coe_turnedLinear, turnedPoint, _root_.Skein.ofCoords3_apply]
      ext i
      fin_cases i <;> simp [legRay, b, hx]
    have hz1 : turnedLinear ((0, 0, 1) : ℝ × ℝ × ℝ) = -EuclideanSpace.single 2 1 := by
      rw [coe_turnedLinear, turnedPoint, _root_.Skein.ofCoords3_apply]
      ext i
      fin_cases i <;> simp
    have hpt : turnedLinear (s • legRay row.length j) = Canon.sphereTurn w := h.cut.injective.2 hp
    have hpt' := hpt
    rw [map_smul, hb] at hpt
    obtain ⟨hT, hDb, hDz⟩ := sphereTurn_differential (a := x) hs0.ne'
    rw [show (!₂[x, 1, 0] : E3) = b from rfl, hpt, Canon.sphereTurn_sphereTurn] at hT
    rw [show (!₂[x, 1, 0] : E3) = b from rfl, hpt] at hDb hDz
    have hray : rowRay row j = !₂[x, -1, 0] := rfl
    have hgerm : e ∘ φ₂ =ᶠ[𝓝 (Canon.sphereTurn w)] (e ∘ φ₁) ∘ Canon.sphereTurn := by
      filter_upwards [isOpen_collarShell.mem_nhds hu] with y hy
      have := h.cut.turn _ (sphereTurn_mem_collarShell hy)
      rw [Canon.sphereTurn_sphereTurn] at this
      exact this.symm
    have hne : Canon.sphereTurn w ≠ 0 := norm_pos_iff.1 (by linarith [hu.1])
    have hchain : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₂) (Canon.sphereTurn w) v : E3) =
        mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w (fderiv ℝ Canon.sphereTurn (Canon.sphereTurn w) v) :=
      fun v => by
      rw [hgerm.mfderiv_eq, mfderiv_comp (Canon.sphereTurn w) ?_
        (differentiableAt_sphereTurn hne).mdifferentiableAt, mfderiv_eq_fderiv]
      · rw [Canon.sphereTurn_sphereTurn]
        rfl
      · rw [Canon.sphereTurn_sphereTurn]
        exact (hde (h.cut.notMem_of_mem_collarShell hw)).comp _ (hd1 w)
    have hpush : ∀ v : ℝ × ℝ × ℝ,
        (mfderiv (𝓡 3) (𝓡 3) e (φ₂ (turnedPoint (s • legRay row.length j)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ₂ ∘ ⇑turnedLinear) (s • legRay row.length j) v) : E3) =
        mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w
          (fderiv ℝ Canon.sphereTurn (Canon.sphereTurn w) (turnedLinear v)) := fun v => by
      refine (mfderiv_push (L := turnedLinear) (p := s • legRay row.length j) (hd2 _)
        (hde (p := φ₂ (turnedLinear (s • legRay row.length j))) hout) v).trans ?_
      exact (hm (e ∘ φ₂) hpt' rfl).trans (hchain _)
    refine ⟨j, _, 4 / ((1 + x ^ 2) * s ^ 2) * ρ, 4 / ((1 + x ^ 2) * s ^ 2) * a,
      -(4 / ((1 + x ^ 2) * s ^ 2)) * l, div_pos four_pos (by positivity), by positivity,
      by positivity, hray ▸ hT, ?_, ?_, rfl⟩
    · refine (hpush _).trans (hm _ rfl ?_)
      rw [map_smul, hb, map_smul, hDb, hray, smul_smul]
      congr 1
      ring
    · refine (hpush _).trans (hm _ rfl ?_)
      rw [map_add, map_smul, map_smul, hb, hz1, map_add, map_smul, map_smul, map_neg, hDb, hDz,
        hray]
      rw [neg_smul, smul_neg, neg_neg, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring

/-- The glued collar is a positive chart at each of its points. -/
private lemma preservesOrientationAt_collar (h : IsSelfFigureCut M N φ₁ φ₂ e TX T
    (capFigure row hrow u₀) (cupFigure row hrow v₀)) {w : E3} (hw : w ∈ collarShell) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ φ₁) w ∧
      PreservesOrientationAt (standardOrientation 3) M.toOther.orientation (e ∘ φ₁) w := by
  have hout := h.cut.notMem_of_mem_collarShell hw
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e (φ₁ w) :=
    (h.cut.exterior.isLocalDiffeomorphAt _ hout).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ₁ w :=
    (h.cut.isLocalDiffeomorph.1 w).mdifferentiableAt (by simp)
  exact ⟨he.comp w h1,
    PreservesOrientationAt.comp (h.cut.exterior.positive _ hout) (h.cut.positive.1 w) he h1⟩

/-- No coupon is seen in the glued collar. -/
private lemma coupon_apply_ne (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) {F : E3 → M.carrier} {S : ClosedGraph C}
    (hS : IsPicturedAlong F S TX) (c : Fin S.1.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) {w : E3} (hw : w ∈ collarShell) :
    F (S.1.coupon c q) ≠ e (φ₁ w) := fun hF => by
  have hq' : q ∈ unitSquare := ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
  have hmem : ((fun p : unitSquare => F (S.1.coupon c p)),
      RibbonSkein.OtherBridge.labelArrow (S.1.label c)) ∈ TX.coupons :=
    hS.coupons_eq.symm.subset ⟨c, rfl,
      Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ hle => hle⟩
  obtain ⟨w₀, hw₀, hout, -, ρ, hρ, -⟩ := h.coupons.subset hmem
  have he : e (w₀.1 (ρ ⟨q, hq'⟩)) = e (φ₁ w) := (hρ ⟨q, hq'⟩).symm.trans hF
  have hsub : collarShell ⊆ closedBall (0 : E3) 4 \ ball 0 1 := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 hz.2.le, fun hm => by linarith [mem_ball_zero_iff.1 hm, hz.1]⟩
  rcases h.cut.eq_iff _ (hout _) _ (h.cut.notMem_of_mem_collarShell hw) he with
    hp | ⟨v, hv, ⟨hp, -⟩ | ⟨-, hp⟩⟩
  · exact h.collars _ hw₀ _ (Or.inl ⟨w, hsub hw, hp.symm⟩)
  · exact h.collars _ hw₀ _ (Or.inl ⟨v, hsub hv, hp.symm⟩)
  · exact h.collars _ hw₀ _ (Or.inr ⟨_, hsub (sphereTurn_mem_collarShell hv), hp.symm⟩)

/-- A point of the graph in the glued collar is on a strand. -/
private lemma exists_param (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) {F : E3 → M.carrier} {S : ClosedGraph C}
    (hS : IsPicturedAlong F S TX) {x : E3} (hx : x ∈ S.1.image) {w : E3} (hw : w ∈ collarShell)
    (hF : F x = e (φ₁ w)) : ∃ a, ∃ t ∈ S.1.domain a, S.1.curve a t = x := by
  rcases hx with hx | hx
  · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨a, t, ht, rfl⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact absurd hF (coupon_apply_ne h hS c hq hw)

/-- Every point of a ray of a leg in the collar carries the graph. -/
private lemma exists_strand_ray (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (j : Fin row.length) {s : ℝ} (hs : 0 < s)
    (hw : s • rowRay row j ∈ collarShell) :
    ∃ z ∈ TX.strands, z.1 = e (φ₁ (s • rowRay row j)) := by
  have hn : ‖s • rowRay row j‖ = s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, rowRay, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, add_comm]
  have hmem : (s • legRay row.length j, (-(outward (row.get j).2 * 1)) • legRay row.length j,
      (1 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) + (0 : ℝ) • legRay row.length j, (row.get j).1) ∈
      (capFigure row hrow u₀).1 :=
    (mem_capFigure_fst_iff u₀ _).2 ⟨j, s, 1, 1, 0, one_pos, one_pos,
      hn ▸ ⟨coneRadius_quarter_lt_one.le.trans hw.1.le, hw.2.le⟩, rfl⟩
  obtain ⟨hz₀, -⟩ := (congrArg Prod.fst h.ball₁).symm.subset (mem_image_of_mem _ hmem)
  have he : φ₁ (_root_.Skein.ofCoords3 (s • legRay row.length j)) = φ₁ (s • rowRay row j) := by
    rw [map_smul, ofCoords3_legRay]
  refine ⟨_, h.strands.symm.subset (mem_image_of_mem _ ⟨hz₀, ?_⟩), congrArg e he⟩
  show φ₁ (_root_.Skein.ofCoords3 (s • legRay row.length j)) ∉ _
  rw [he]
  exact h.cut.notMem_of_mem_collarShell hw

/-- **The strands in the column.**  Where the map of a picture has the germ of the coordinates
followed by the glued collar, the strands run along the lanes as the ends point, and the positive
frames are those of a normal to the side of positive height off the middle plane. -/
private lemma column_strand (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k) {F : E3 → M.carrier}
    {S : ClosedGraph C} (hS : IsPicturedAlong F S TX) {a : S.1.Strand} {t : ℝ}
    (ht : t ∈ S.1.domain a)
    (hgerm : F =ᶠ[𝓝 (S.1.curve a t)] (e ∘ φ₁) ∘ columnPlace f k) :
    ∃ j : Fin row.length, S.1.curve a t 0 = Canon.Skein.Encircled.lane row.length j ∧
      S.1.curve a t 2 = 0 ∧
      (S.1.velocity a t : E3) 0 = 0 ∧ (S.1.velocity a t : E3) 2 = 0 ∧
      0 < outward (row.get j).2 * (S.1.velocity a t : E3) 1 ∧
      S.1.strandColour a = (row.get j).1 ∧
      ∀ z ∈ TX.strands, ∀ r : ℝ, 0 < r → z.1 = F (S.1.curve a t) →
        (z.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) (r • S.1.velocity a t) →
        ∃ m : E3, 0 < m 2 ∧ ∀ v : E3,
          Canon.IsPositiveFrame (M.orientation.toFun z.1) (frame3 (x := z.1) z.2.1
            (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) v) z.2.2.1) ↔
          0 < frameDet (r • S.1.velocity a t) v m := by
  set x := S.1.curve a t with hx
  obtain ⟨-, -, hw⟩ := columnPlace_mem f k x
  set w := columnPlace f k x with hwdef
  obtain ⟨hΦd, hΦo⟩ := preservesOrientationAt_collar h hw
  have hcP := isPositiveEmbedding_columnPlace hp
  have hPd : MDifferentiableAt (𝓡 3) (𝓡 3) (columnPlace f k) x :=
    hcP.2.1.mdifferentiable (by simp) x
  have hA : PreservesOrientationAt (standardOrientation 3) M.toOther.orientation F x :=
    (PreservesOrientationAt.comp (f := columnPlace f k) (g := e ∘ φ₁) (x := x) hΦo
      (hcP.isOrientationPreserving x) hΦd hPd).congr hgerm
  have hdF : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) F x v : E3) =
      mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w (fderiv ℝ (columnPlace f k) x v) := fun v => by
    rw [hgerm.mfderiv_eq, mfderiv_comp x hΦd hPd, mfderiv_eq_fderiv]
    rfl
  have hΦinj : Injective (mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w) := hΦo.bijective.1
  have hF : F x = e (φ₁ w) := hgerm.self_of_nhds
  obtain ⟨n, hn⟩ := hS.strand_mem a t ht 1 one_pos
  obtain ⟨j, s, ρ, b, l, hs, hρ, -, hwray, hdir, -, hcol⟩ := hasLeg h hw hn hF
  obtain ⟨h0, h2⟩ := hp.eq_lane hs hwray
  have hxy : x = !₂[x 0, x 1, 0] := by
    ext i
    fin_cases i <;> simp [h2]
  obtain ⟨d, hd, hdy⟩ := fderiv_columnPlace_up hp (x 0) (x 1)
  obtain ⟨K, hK, hK2⟩ := fderiv_columnPlace_apply_two hp (x 0) (x 1)
  rw [← hxy] at hdy hK2
  rw [← hwdef, hwray, smul_smul] at hdy
  set σ := outward (row.get j).2
  have hbij : Bijective (fderiv ℝ (columnPlace f k) x) := by
    rw [← mfderiv_eq_fderiv]
    exact hcP.bijective_mfderiv x
  have hds : d * s ≠ 0 := (mul_pos hd hs).ne'
  have hdir' : (mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w
      (fderiv ℝ (columnPlace f k) x (S.1.velocity a t)) : E3) =
      mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w (-(σ * ρ) • rowRay row j) :=
    ((hdF _).symm.trans (congrArg (fun u : E3 => (mfderiv (𝓡 3) (𝓡 3) F x u : E3))
      (one_smul ℝ (S.1.velocity a t)).symm)).trans hdir
  have hv : (S.1.velocity a t : E3) = (σ * ρ / (d * s)) • EuclideanSpace.single 1 1 := by
    refine hbij.1 ((hΦinj hdir').trans ?_)
    rw [map_smul, hdy, smul_neg, smul_smul, div_mul_cancel₀ _ hds, neg_smul]
  have hσ : σ * σ = 1 := by
    show outward _ * outward _ = 1
    cases (row.get j).2 <;> simp [outward]
  refine ⟨j, h0, h2, by simp [hv], by simp [hv], ?_, hcol, fun z hz r hr hz1 hz2 => ?_⟩
  · rw [hv, PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
    change 0 < σ * (σ * ρ / (d * s))
    rw [← mul_div_assoc, ← mul_assoc, hσ, one_mul]
    positivity
  · obtain ⟨j', s', ρ', b', l', -, -, hb', -, -, hnorm, -⟩ := hasLeg h hw hz (hz1.trans hF)
    obtain ⟨m, hm⟩ := hbij.2 (b' • EuclideanSpace.single 2 1 + l' • rowRay row j')
    have hm2 : K * m 2 = b' := by
      rw [← hK2 m, hm]
      simp [rowRay]
    refine ⟨m, pos_of_mul_pos_right (hm2 ▸ hb') hK.le, fun v => ?_⟩
    have hAz : PreservesOrientation (differential (𝓡 3) (𝓡 3) F x).toLinearMap
        (euclideanOrientation 3) (M.orientation.toFun z.1) := by
      rw [hz1]
      exact hA
    have hzm : (z.2.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) F x m :=
      hnorm.trans ((congrArg (fun u : E3 => (mfderiv (𝓡 3) (𝓡 3) (e ∘ φ₁) w u : E3))
        hm.symm).trans (hdF m).symm)
    rw [hz2, hzm]
    exact isPositiveFrame_frame3_map_iff hAz _ _ _

private lemma frameDet_combination (a b b' c : E3) (s t : ℝ) :
    frameDet a (s • b + t • b') c = s * frameDet a b c + t * frameDet a b' c := by
  simp only [frameDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma linearIndependent_of_frameDet_ne {a b c : E3} {r : ℝ}
    (h : frameDet (r • a) b c ≠ 0) : LinearIndependent ℝ ![a, b] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hk : ∀ i, s * a i + t * b i = 0 := fun i => by
    simpa using congrArg (fun u : E3 => u i) hst
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [frameDet, PiLp.smul_apply, smul_eq_mul] at h
  constructor
  · refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_right h
    linear_combination (r * (b 1 * c 2 - b 2 * c 1)) * h0 - (r * (b 0 * c 2 - b 2 * c 0)) * h1 +
      (r * (b 0 * c 1 - b 1 * c 0)) * h2
  · refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right h
    linear_combination (-(r * (a 1 * c 2 - a 2 * c 1))) * h0 +
      (r * (a 0 * c 2 - a 2 * c 0)) * h1 - (r * (a 0 * c 1 - a 1 * c 0)) * h2

private lemma abs_lane_lt (n : ℕ) (j : Fin n) : |Canon.Skein.Encircled.lane n j| < 1 := by
  simp only [Canon.Skein.Encircled.lane, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
  linarith [Canon.Skein.abs_lanePlace_lt n j]

/-- The column between the heights `-3/2` and `3/2` lies well inside the ball of radius three. -/
private lemma norm_lt_three {z : E3} (hz : z ∈ columnBox (-(3 / 2)) (3 / 2)) : ‖z‖ < 3 := by
  obtain ⟨h0, h2, h1⟩ := hz
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  nlinarith [norm_nonneg z, abs_le.1 h0, abs_le.1 h2, h1.1, h1.2]

/-- The weight of the turning of the bands. -/
private def turnWeight (u : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition u * (⟨3, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : E3)) x

private lemma turnWeight_mem (u : ℝ) (x : E3) : turnWeight u x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg u) (ContDiffBump.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one u) (ContDiffBump.nonneg _) (ContDiffBump.le_one _)⟩

private lemma turnWeight_eq_zero (u : ℝ) {x : E3} (hx : 5 ≤ ‖x‖) : turnWeight u x = 0 :=
  mul_eq_zero_of_right _ ((⟨3, 5, by norm_num, by norm_num⟩ :
    ContDiffBump (0 : E3)).zero_of_le_dist (by simpa using hx))

/-- The band of a strand as a vector of space. -/
private def bandVec (S : ClosedGraph C) (a : S.1.Strand) (t : ℝ) : E3 := (S.1.band a t).2

/-- The bands turned to the left of the strands where the weight is one. -/
private def turnedBand (S : ClosedGraph C) (u : ℝ) (a : S.1.Strand) (t : ℝ) : E3 :=
  (1 - turnWeight u (S.1.curve a t)) • bandVec S a t +
    turnWeight u (S.1.curve a t) •
      ((-((S.1.velocity a t : E3) 1)) • EuclideanSpace.single 0 1)

private lemma contDiffOn_turnedBand (S : ClosedGraph C) (a : S.1.Strand) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => turnedBand S p.1 a p.2) (univ ×ˢ S.1.domain a) := by
  have hcs : ∀ a, ContDiffOn ℝ ∞ (S.1.curve a) (S.1.domain a) := by
    have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞ fun b : TangentBundle (𝓡 3) E3 => b.proj :=
      Bundle.contMDiff_proj _
    rintro (i | i)
    · exact contMDiffOn_iff_contDiffOn.1 (hp.comp (S.1.isFramedLinkBand.smooth i)).contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.1 (hp.comp_contMDiffOn (S.1.smooth_edge i))
  have hvs : ∀ a, ContDiffOn ℝ ∞ (bandVec S a) (S.1.domain a) := by
    have hq : ContMDiff (𝓡 3).tangent 𝓘(ℝ, E3) ∞ fun b : TangentBundle (𝓡 3) E3 => b.2 :=
      contMDiff_snd_tangentBundle_modelSpace E3 (𝓡 3)
    rintro (i | i)
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp (S.1.isFramedLinkBand.smooth i)).contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (S.1.smooth_edge i))
  have hds : ∀ a, ContDiffOn ℝ ∞ (fun t => (S.1.velocity a t : E3)) (S.1.domain a) := fun a => by
    refine ((hcs a).derivWithin ?_ (by simp)).congr fun t _ => ?_
    · rcases a with i | i
      exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
    · rw [EmbeddedRibbonGraph.velocity, mfderivWithin_eq_fderivWithin, derivWithin]
      rfl
  have hm : MapsTo Prod.snd (univ ×ˢ S.1.domain a : Set (ℝ × ℝ)) (S.1.domain a) :=
    fun p hp => hp.2
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => turnWeight p.1 (S.1.curve a p.2))
      (univ ×ˢ S.1.domain a) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
      ((⟨3, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : E3)).contDiff.comp_contDiffOn
        ((hcs a).comp contDiff_snd.contDiffOn hm))
  have h2 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ =>
        (-((S.1.velocity a p.2 : E3) 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (univ ×ˢ S.1.domain a) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
      ((hds a).comp contDiff_snd.contDiffOn hm)).neg).smul contDiffOn_const
  exact ((contDiffOn_const.sub h1).smul ((hvs a).comp contDiff_snd.contDiffOn hm)).add (h1.smul h2)

private lemma turnedBand_of_eq_zero {S : ClosedGraph C} {u : ℝ} {a : S.1.Strand} {t : ℝ}
    (hc : turnWeight u (S.1.curve a t) = 0) : turnedBand S u a t = bandVec S a t := by
  simp [turnedBand, hc]

private lemma periodic_turnedBand (S : ClosedGraph C) (u : ℝ) (i : Fin S.1.numLoops) :
    Periodic (turnedBand S u (.inl i)) 1 := fun t => by
  have e1 : S.1.band (.inl i) (t + 1) = S.1.band (.inl i) t :=
    S.1.isFramedLinkBand.periodic i t
  have e2 : S.1.curve (.inl i) (t + 1) = S.1.curve (.inl i) t :=
    congrArg (fun b : TangentBundle (𝓡 3) E3 => b.proj) e1
  have e3 : (S.1.velocity (.inl i) (t + 1) : E3) = S.1.velocity (.inl i) t :=
    S.1.velocity_eq_of_curve_eq (mem_univ _) (mem_univ _) e2
  have e4 : bandVec S (.inl i) (t + 1) = bandVec S (.inl i) t :=
    congrArg (fun b : TangentBundle (𝓡 3) E3 => (b.2 : E3)) e1
  simp only [turnedBand, e2, e3, e4]

/-- Where the bands are turned they stay on the same side. -/
private lemma turnedBand_frame (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k) {F : E3 → M.carrier}
    {S : ClosedGraph C} (hS : IsPicturedAlong F S TX)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k) (u : ℝ)
    {a : S.1.Strand} {t : ℝ} (ht : t ∈ S.1.domain a) (hc : turnWeight u (S.1.curve a t) ≠ 0)
    {z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ TX.strands)
    {r : ℝ} (hr : 0 < r) (h1 : z.1 = F (S.1.curve a t))
    (h2 : (z.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) (r • S.1.velocity a t))
    (h3 : Canon.IsPositiveFrame (M.orientation.toFun z.1) (frame3 (x := z.1) z.2.1
      (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) (S.1.band a t).2) z.2.2.1)) :
    Canon.IsPositiveFrame (M.orientation.toFun z.1) (frame3 (x := z.1) z.2.1
      (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) (turnedBand S u a t)) z.2.2.1) ∧
    ∃ m : E3, 0 < frameDet (r • S.1.velocity a t) (turnedBand S u a t) m := by
  have hlt : ‖S.1.curve a t‖ < 5 := not_le.1 fun h5 => hc (turnWeight_eq_zero u h5)
  obtain ⟨j, -, -, e0, e2, esign, -, hfr⟩ :=
    column_strand h hp hS ht (hgerm _ (.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)) hlt)
  obtain ⟨m, hm, hiff⟩ := hfr z hz r hr h1 h2
  have hv := (hiff _).1 h3
  have hne : (S.1.velocity a t : E3) 1 ≠ 0 := fun h0 => by simp [h0] at esign
  have hT : 0 < frameDet (r • S.1.velocity a t)
      ((-((S.1.velocity a t : E3) 1)) • EuclideanSpace.single 0 1) m := by
    have : frameDet (r • S.1.velocity a t)
        ((-((S.1.velocity a t : E3) 1)) • EuclideanSpace.single 0 1) m =
        r * (S.1.velocity a t : E3) 1 ^ 2 * m 2 := by
      simp [frameDet, e0, e2]
      ring
    rw [this]
    positivity
  have hW : 0 < frameDet (r • S.1.velocity a t) (turnedBand S u a t) m := by
    rw [turnedBand, frameDet_combination]
    obtain ⟨g0, g1⟩ := turnWeight_mem u (S.1.curve a t)
    rcases g0.eq_or_lt with g | g
    · exact absurd g.symm hc
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hv.le) (mul_pos g hT)
  exact ⟨(hiff _).2 hW, m, hW⟩

/-- A turned band is nowhere tangent. -/
private lemma linearIndependent_turnedBand (h : IsSelfFigureCut M N φ₁ φ₂ e TX T
    (capFigure row hrow u₀) (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k)
    {F : E3 → M.carrier} {S : ClosedGraph C} (hS : IsPicturedAlong F S TX)
    (hinj : InjOn F S.1.image)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k) (u : ℝ)
    {a : S.1.Strand} {t : ℝ} (ht : t ∈ S.1.domain a) :
    LinearIndependent ℝ ![(S.1.velocity a t : E3), turnedBand S u a t] := by
  by_cases hc : turnWeight u (S.1.curve a t) = 0
  · rw [turnedBand_of_eq_zero hc]
    rcases a with i | i
    · have := S.1.isFramedLinkBand.independent i t
      rw [EmbeddedRibbonGraph.velocity,
        show S.1.domain (.inl i) = univ from rfl, mfderivWithin_univ]
      exact this
    · exact S.1.independent_edge i t ht
  · obtain ⟨n, hn⟩ := hS.strand_mem a t ht 1 one_pos
    obtain ⟨a', t', ht', r', hr', hz1, hz2, -, hz4⟩ := hS.exists_strand _ hn
    have hcv : S.1.curve a t = S.1.curve a' t' :=
      hinj (.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)) (.inl (mem_iUnion.2 ⟨a', t', ht', rfl⟩)) hz1
    have hb : ((S.1.band a' t').2 : E3) = (S.1.band a t).2 :=
      congrArg (fun b : TangentBundle (𝓡 3) E3 => (b.2 : E3))
        (S.1.band_eq_of_curve_eq ht ht' hcv).symm
    have hd : (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a' t') (S.1.band a' t').2 : E3) =
        mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) (S.1.band a t).2 := by
      rw [← hcv]
      exact congrArg (fun w : E3 => (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) w : E3)) hb
    obtain ⟨-, m, hm⟩ := turnedBand_frame h hp hS hgerm u ht hc hn one_pos rfl rfl
      ((congrArg (fun w : E3 => Canon.IsPositiveFrame (M.orientation.toFun (F (S.1.curve a t)))
        (frame3 (x := F (S.1.curve a t))
          (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve a t) ((1 : ℝ) • S.1.velocity a t)) w n)) hd).mp hz4)
    exact linearIndependent_of_frameDet_ne hm.ne'

private lemma contDiffOn_turnedBand_at (S : ClosedGraph C) (u : ℝ) (a : S.1.Strand) :
    ContDiffOn ℝ ∞ (turnedBand S u a) (S.1.domain a) :=
  ContDiffOn.comp (g := fun p : ℝ × ℝ => turnedBand S p.1 a p.2) (f := fun t : ℝ => (u, t))
    (contDiffOn_turnedBand S a) (contDiff_prodMk_right u).contDiffOn
    fun _ ht => ⟨mem_univ _, ht⟩

/-- No coupon comes where the bands are turned. -/
private lemma turnWeight_end (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) {F : E3 → M.carrier} {S : ClosedGraph C}
    (hS : IsPicturedAlong F S TX)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k) (u : ℝ)
    (i : Fin S.1.numEdges) (b : Fin 2) :
    turnWeight u (S.1.curve (.inr i) ((b : ℕ) : ℝ)) = 0 := by
  obtain ⟨x, hx, hb⟩ : ∃ x : ℝ, (x = 0 ∨ x = 1) ∧ ((b : ℕ) : ℝ) = x :=
    ⟨_, by fin_cases b <;> simp, rfl⟩
  obtain ⟨q, p, hq, hcp⟩ := S.1.exists_coupon_of_end S.2 i hx
  rw [hb, hcp]
  refine turnWeight_eq_zero u (not_lt.1 fun hlt => coupon_apply_ne h hS q hq
    (columnPlace_mem f k _).2.2 (hgerm _ (S.1.coupon_mem_image q hq) hlt).self_of_nhds)

/-- The turned bands frame the graph. -/
private lemma isFramingField_turnedBand (h : IsSelfFigureCut M N φ₁ φ₂ e TX T
    (capFigure row hrow u₀) (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k)
    {F : E3 → M.carrier} {S : ClosedGraph C} (hS : IsPicturedAlong F S TX)
    (hinj : InjOn F S.1.image)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k) (u : ℝ) :
    S.1.IsFramingField (turnedBand S u) where
  smooth := contDiffOn_turnedBand_at S u
  periodic := periodic_turnedBand S u
  independent _ _ ht := linearIndependent_turnedBand h hp hS hinj hgerm u ht
  ends i b := turnedBand_of_eq_zero (turnWeight_end h hS hgerm u i b)

private lemma turnedBand_zero (S : ClosedGraph C) (a : S.1.Strand) (t : ℝ) :
    turnedBand S 0 a t = bandVec S a t :=
  turnedBand_of_eq_zero (by simp [turnWeight])

private lemma turnedBand_one (S : ClosedGraph C) {a : S.1.Strand} {t : ℝ}
    (ht : ‖S.1.curve a t‖ < 3) :
    turnedBand S 1 a t = (-((S.1.velocity a t : E3) 1)) • EuclideanSpace.single 0 1 := by
  have h : turnWeight 1 (S.1.curve a t) = 1 := by
    rw [turnWeight, Real.smoothTransition.one, one_mul]
    exact (⟨3, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : E3)).one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ht.le)
  simp [turnedBand, h]

/-- The decorated points of the turned graph in the column. -/
private lemma straight_turned (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k) {F : E3 → M.carrier}
    {S : ClosedGraph C} (hS : IsPicturedAlong F S TX)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k)
    (hW : S.1.IsFramingField (turnedBand S 1))
    {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph (S.reframe hW).1).ribbons)
    (hm : d.framed.proj ∈ columnBox (-(3 / 2)) (3 / 2)) :
    ∃ j, d.framed.proj 0 = Canon.Skein.Encircled.lane row.length j ∧ d.framed.proj 2 = 0 ∧
      Canon.Skein.IsFramedLeft d ∧ Canon.Skein.RibbonTangle.IsEnd d (row.get j) ∧
      Canon.Skein.coord 0 d.direction = 0 ∧ Canon.Skein.coord 2 d.direction = 0 := by
  obtain ⟨a, t, ht, r, hr, rfl⟩ := hd
  change S.1.Strand at a
  have ht' : t ∈ S.1.domain a := by rcases a with i | i <;> exact ht
  have hc : (S.1.reframe hW).curve a t = S.1.curve a t := S.1.curve_reframe hW a t
  have hv : ((S.1.reframe hW).velocity a t : E3) = S.1.velocity a t :=
    S.1.velocity_reframe hW a t
  have hk : (S.1.reframe hW).strandColour a = S.1.strandColour a := by rcases a with i | i <;> rfl
  have hpt : ((S.1.reframe hW).band a t).proj = S.1.curve a t := hc
  have hb : (((S.1.reframe hW).band a t).2 : E3) = turnedBand S 1 a t := by
    rcases a with i | i <;> rfl
  set B : E3 := ((S.1.reframe hW).band a t).2
  change ((S.1.reframe hW).band a t).proj ∈ _ at hm
  rw [hpt] at hm
  have hn := norm_lt_three hm
  rw [turnedBand_one S hn] at hb
  obtain ⟨j, h0, h2, e0, e2, esign, hcol, -⟩ := column_strand h hp hS ht'
    (hgerm _ (.inl (mem_iUnion.2 ⟨a, t, ht', rfl⟩)) (by linarith))
  refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (congrArg (fun q : E3 => q 0) hpt).trans h0
  · exact (congrArg (fun q : E3 => q 2) hpt).trans h2
  · show B 2 = 0
    simp [hb]
  · show 0 < (r • ((S.1.reframe hW).velocity a t : E3)) 0 *
        B 1 - (r • ((S.1.reframe hW).velocity a t : E3)) 1 * B 0
    rw [hv, hb]
    have hne : (S.1.velocity a t : E3) 1 ≠ 0 := fun h0 => by simp [h0] at esign
    have key : 0 < r * (S.1.velocity a t : E3) 1 ^ 2 := by positivity
    simpa [e0, pow_two, mul_assoc] using key
  · exact hk.trans hcol
  · show bif (row.get j).2 then 0 < (r • ((S.1.reframe hW).velocity a t : E3)) 1
      else (r • ((S.1.reframe hW).velocity a t : E3)) 1 < 0
    rw [hv]
    revert esign
    cases (row.get j).2 <;> simp [outward] <;> intro he
    · exact mul_neg_of_pos_of_neg hr he
    · exact mul_pos hr he
  · show (r • ((S.1.reframe hW).velocity a t : E3)) 0 = 0
    simp [hv, e0]
  · show (r • ((S.1.reframe hW).velocity a t : E3)) 2 = 0
    simp [hv, e2]

/-- **The straight row.**  A graph whose picture has in a ball the germ of the coordinates
followed by the glued collar is reframed, with the same picture, into a straight row at the
lanes, by an isotopy also beside links. -/
private lemma exists_straight (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k) {F : E3 → M.carrier}
    {S : ClosedGraph C} (hS : IsPicturedAlong F S TX) (hinj : InjOn F S.1.image)
    (hgerm : ∀ x ∈ S.1.image, ‖x‖ < 5 → F =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k)
    (hcov : ∀ (j : Fin row.length), ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      !₂[Canon.Skein.Encircled.lane row.length j, y, 0] ∈ S.1.image) :
    ∃ G : ClosedGraph C, G.1.image = S.1.image ∧ IsPicturedAlong F G TX ∧ S.IsIsotopic G ∧
      (∀ (ρ : C) (L : SpatialFramedLink) (hd : Disjoint L.toFramedLink.image S.1.image)
        (hd' : Disjoint L.toFramedLink.image G.1.image),
        (RibbonValue.redLoops ρ S L hd).IsIsotopic (RibbonValue.redLoops ρ G L hd')) ∧
      IsStraightRow (RibbonPicture.ofGraph G.1) row (Canon.Skein.Encircled.lane row.length)
        (-(3 / 2)) (3 / 2) := by
  have hW := isFramingField_turnedBand h hp hS hinj hgerm
  have h0 : ∀ a, ∀ t ∈ S.1.domain a, turnedBand S 0 a t = (S.1.band a t).2 :=
    fun a t _ => turnedBand_zero S a t
  refine ⟨S.reframe (hW 1), S.1.image_reframe (hW 1), ?_,
    EmbeddedRibbonGraph.IsCarriedBy.isIsotopic
      (S.1.isCarriedBy_id_reframe hW (contDiffOn_turnedBand S) h0),
    fun ρ L hd hd' => ?_, ?_⟩
  · refine hS.reframe (hW 1) fun a t ht z hz r hr h1 h2 h3 => ?_
    by_cases hc : turnWeight 1 (S.1.curve a t) = 0
    · rw [turnedBand_of_eq_zero hc]
      exact h3
    · exact (turnedBand_frame h hp hS hgerm 1 ht hc hz hr h1 h2 h3).1
  · set R : ClosedGraph C := L.toFramedLink.toRibbonGraph fun _ => ρ
    have hR : R.1.image = L.toFramedLink.image := FramedLink.image_toRibbonGraph _ _
    have h₁ : Disjoint S.1.image R.1.image := hR.symm ▸ hd.symm
    have h₂ : Disjoint (S.reframe (hW 1)).1.image R.1.image := hR.symm ▸ hd'.symm
    have first : ClosedEmbeddedRibbonGraph.IsIsotopic
        (RibbonValue.redLoops ρ S L hd) (S.union R h₁) :=
      .rel _ _ (.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm R.1 S.1 h₁.symm))
    have last : ClosedEmbeddedRibbonGraph.IsIsotopic ((S.reframe (hW 1)).union R h₂)
        (RibbonValue.redLoops ρ (S.reframe (hW 1)) L hd') :=
      .rel _ _ (.of_hasPieces
        (EmbeddedRibbonGraph.hasPieces_union_comm (S.reframe (hW 1)).1 R.1 h₂))
    exact first.trans _ _ _ (Relation.EqvGen.trans _ _ _ (.rel _ _
      (S.isotopyStep_reframe_family_union R hW (contDiffOn_turnedBand S) h0 h₁ h₂)) last)
  · refine ⟨fun i j hij => mul_lt_mul_of_pos_left (Canon.Skein.lanePlace_strictMono _ hij)
        (by norm_num), abs_lane_lt row.length, ?_, fun j y hy => ?_,
      fun d hd hm => straight_turned h hp hS hgerm (hW 1) hd hm⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨c, rfl⟩, q, hq⟩
      have hn : ‖S.1.coupon c q‖ < 3 := norm_lt_three hq
      exact coupon_apply_ne h hS c q.2 (columnPlace_mem f k _).2.2
        (hgerm _ (S.1.coupon_mem_image c q.2) (by linarith)).self_of_nhds
    · have hx := hcov j y hy
      have hn : ‖(!₂[Canon.Skein.Encircled.lane row.length j, y, 0] : E3)‖ < 3 :=
        norm_lt_three ⟨by simpa using (abs_lane_lt row.length j).le, by simp, by simpa using hy⟩
      obtain ⟨a, t, ht, hat⟩ := exists_param h hS hx (columnPlace_mem f k _).2.2
        (hgerm _ hx (by linarith)).self_of_nhds
      refine ⟨_, ⟨a, t, by rcases a with i | i <;> exact ht, 1, one_pos, rfl⟩, ?_⟩
      exact (S.1.curve_reframe (hW 1) a t).trans hat

/-- The circle run clockwise fills the unit circle. -/
private lemma image_eq_unlink {U : SpatialFramedLink} (hU : U.numComponents = 1)
    (hc : ∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) :
    U.toLink.image = (Link.unlink 1).image := by
  have hcirc : ∀ (j : Fin (Link.unlink 1).numComponents) (s : ℝ), (Link.unlink 1).curve j s =
      !₂[Real.cos (2 * π * s), Real.sin (2 * π * s), 0] := fun j s => by
    ext i
    fin_cases i <;> simp [Link.unlink, Link.unitCircleAt, Fin.fin_one_eq_zero j]
  ext z
  constructor <;> intro hz <;> obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hz
  · exact mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, -s, by rw [hcirc, hc]; simp⟩
  · exact mem_iUnion.2 ⟨⟨0, hU.symm ▸ Nat.zero_lt_one⟩, -s, by rw [hcirc, hc]; simp⟩

private lemma map_id_picture (P : RibbonPicture C (CouponColour C) (𝓡 3) E3) :
    (P.map id : RibbonPicture C (CouponColour C) (𝓡 3) E3) = P := by
  refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons,
    tangentMap_id, Canon.Skein.RibbonPoint.framed, Canon.Skein.RibbonPoint.direction,
    Canon.Skein.RibbonPoint.colour]

variable {L' U : SpatialFramedLink} {hap : L'.IsApart U} {ψ' : SphereThree → M.carrier}

/-- The column is off the link. -/
theorem windowMap_columnPlace_notMem {F : E3 → M.carrier} {J : Set E3}
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → windowMap v ∉ J ∧ F (windowMap v) = e (φ₁ v))
    (f k : ℝ → ℝ) (z : E3) :
    windowMap (columnPlace f k z) ∉ J ∧
      F (windowMap (columnPlace f k z)) = e (φ₁ (columnPlace f k z)) :=
  hwin _ (columnPlace_mem f k z).1 (columnPlace_mem f k z).2.1.le

/-- What the motion of the column does to a closed set. -/
private def IsColumnMotion (B : AmbientIsotopy) (f k : ℝ → ℝ) (F₀ : Set E3) : Prop :=
  (∀ z ∈ closedBall (0 : E3) 10, windowMap (columnPlace f k z) ∈ F₀ →
    B.toFun 1 (windowMap (columnPlace f k z)) = z) ∧
  (∀ u ∈ ball (0 : E3) 10, B.invFun 1 u ∈ F₀ →
    B.invFun 1 =ᶠ[𝓝 u] windowMap ∘ columnPlace f k) ∧
  ∀ u : ℝ, B.toFun 1 !₂[Real.cos (2 * π * u), -Real.sin (2 * π * u), 0] =
    !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]

/-- A motion reads a closed set by the coordinates of the column and carries the circle round its
lower part. -/
private lemma exists_isColumnMotion {n : ℕ} (hp : IsColumnProfile n f k) {F₀ : Set E3}
    (hF : IsClosed F₀)
    (hpage : ∀ v, ‖v‖ = ‖boxShell (windowColumn f 0)‖ → v ∈ range boxShell → windowMap v ∈ F₀ →
      ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[legPlace n j - 1 / 2, -1, 0])
    (hcirc : Disjoint F₀ (Link.unlink 1).image) : ∃ B, IsColumnMotion B f k F₀ := by
  obtain ⟨Φ, hΦF, hΦC⟩ := exists_ambientIsotopy_windowCircle hp.contDiff_place hp.deriv_place
    hp.lane hF hpage hcirc
  obtain ⟨H, hH⟩ := exists_ambientIsotopy_eqOn_id (isPositiveEmbedding_windowMap_columnPlace hp)
    (isCompact_closedBall (0 : E3) 10)
  refine ⟨Φ.trans H, fun z hz hm => ?_, fun u hu hm => ?_, fun u => ?_⟩
  · show H.toFun 1 (Φ.toFun 1 _) = z
    rw [(hΦF _ hm).self_of_nhds]
    exact hH z hz
  · have hHinv : ∀ w ∈ closedBall (0 : E3) 10, H.invFun 1 w = windowMap (columnPlace f k w) :=
      fun w hw => (congrArg (H.invFun 1) (hH w hw).symm).trans (H.left_inv 1 _)
    have hy : windowMap (columnPlace f k u) ∈ F₀ := by
      have h1 : Φ.toFun 1 (Φ.invFun 1 (H.invFun 1 u)) = H.invFun 1 u := Φ.right_inv 1 _
      have hm' : Φ.invFun 1 (H.invFun 1 u) ∈ F₀ := hm
      rw [(hΦF _ hm').self_of_nhds] at h1
      rw [← hHinv u (ball_subset_closedBall hu), ← h1]
      exact hm'
    have hc : Continuous (windowMap ∘ columnPlace f k) :=
      (isPositiveEmbedding_windowMap_columnPlace hp).1.continuous
    filter_upwards [isOpen_ball.mem_nhds hu, hc.continuousAt.eventually (hΦF _ hy)] with w hw hwΦ
    show Φ.invFun 1 (H.invFun 1 w) = windowMap (columnPlace f k w)
    rw [hHinv w (ball_subset_closedBall hw)]
    exact (congrArg (Φ.invFun 1) hwΦ.symm).trans (Φ.left_inv 1 _)
  · show H.toFun 1 (Φ.toFun 1 _) = _
    rw [hΦC]
    have e : boxSpace (windowColumn f
        !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]) =
        windowMap (columnPlace f k
          !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))]) := by
      rw [columnPlace, windowMap_boxShell]
      simp [hp.page]
    rw [e]
    refine hH _ (mem_closedBall_zero_iff.2 ?_)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * u)]

variable {τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → M.carrier}

/-- The page of the circle meets the fixed set on the rays of the legs alone. -/
private lemma page_mem_ray (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k)
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → windowMap v ∉ (L'.join U hap).toLink.image ∧
      ψ' (toSphereThree (windowMap v)) = e (φ₁ v))
    {G₀ : ClosedGraph C} (hG₀ : IsPicturedAlong (ψ' ∘ toSphereThree) G₀ TX) {v : E3}
    (hn : ‖v‖ = ‖boxShell (windowColumn f 0)‖) (hv : v ∈ range boxShell)
    (hm : windowMap v ∈ L'.toLink.image ∪ (G₀.1.image ∪
      (windowMap ∘ columnPlace f k) '' columnBox (1 / 5) (4 / 5))) :
    ∃ (j : Fin row.length) (s : ℝ), 0 < s ∧ v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] := by
  have hr := heightRadius_mem 0
  have hn' : ‖v‖ = heightRadius 0 := by
    rw [hn, norm_boxShell_column]
    simp
  obtain ⟨hvJ, hFv⟩ := hwin v hv (by linarith [hr.2])
  rcases hm with hm | hm | ⟨z, hz, hzv⟩
  · exact absurd ((SpatialFramedLink.image_join hap).ge (.inl hm)) hvJ
  · have hvc : v ∈ collarShell := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨a, t, ht, hat⟩ := exists_param h hG₀ hm hvc hFv
    obtain ⟨n, hn⟩ := hG₀.strand_mem a t ht 1 one_pos
    obtain ⟨j, s, ρ, b, l, hs, -, -, hw, -⟩ :=
      hasLeg h hvc hn ((congrArg (ψ' ∘ toSphereThree) hat).trans hFv)
    exact ⟨j, s, hs, hw⟩
  · exfalso
    have e1 : columnPlace f k z = v :=
      windowMap_injOn (columnPlace_mem f k z).1 hv hzv
    have e2 : heightRadius (k (z 1)) = heightRadius (k 0) := by
      rw [← norm_columnPlace f k z, e1, hn', hp.page]
    have e3 := (strictAnti_heightRadius.comp_strictMono hp.strictMono_height).injective e2
    linarith [hz.2.2.1]

/-- The lanes in the column come from the graph of the reading. -/
private lemma lane_mem (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀)
    (cupFigure row hrow v₀)) (hp : IsColumnProfile row.length f k) {F : E3 → M.carrier}
    {J : Set E3} (hFinj : InjOn F Jᶜ)
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → windowMap v ∉ J ∧ F (windowMap v) = e (φ₁ v))
    {G₀ : ClosedGraph C} (hd : Disjoint J G₀.1.image) (hG₀ : IsPicturedAlong F G₀ TX)
    (j : Fin row.length) (y : ℝ) :
    windowMap (columnPlace f k !₂[Canon.Skein.Encircled.lane row.length j, y, 0]) ∈
      G₀.1.image := by
  set p : E3 := !₂[Canon.Skein.Encircled.lane row.length j, y, 0]
  obtain ⟨hJ, hFp⟩ := windowMap_columnPlace_notMem hwin f k p
  obtain ⟨-, -, hw⟩ := columnPlace_mem f k p
  have hmid : columnPlace f k p = (heightRadius (k y) /
      √(1 + (legPlace row.length j - 1 / 2) ^ 2)) • rowRay row j := by
    rw [columnPlace_mid, hp.lane]
    rfl
  have hs : 0 < heightRadius (k y) / √(1 + (legPlace row.length j - 1 / 2) ^ 2) :=
    div_pos (by linarith [(heightRadius_mem (k y)).1]) (Real.sqrt_pos.2 (by positivity))
  obtain ⟨z, hz, hzp⟩ := exists_strand_ray h j hs (hmid ▸ hw)
  obtain ⟨a, t, ht, r, -, hz1, -⟩ := hG₀.exists_strand z hz
  have hu : G₀.1.curve a t ∈ G₀.1.image := .inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)
  rw [← hFinj (disjoint_right.1 hd hu) hJ (hz1.symm.trans (hzp.trans (hmid ▸ hFp.symm)))]
  exact hu

/-- **The column of the cut.**  Read beside the unit circle, a graph cut along a non-separating
sphere is moved, and its bands turned, so that in the column across the sphere it is a straight
row at the lanes with the ends of the legs and the circle runs round the lower part; the new
graph has the same picture, is isotopic beside the moved link, and near itself and in the part of
the coupons the motion is inverted by the coordinates of the column. -/
theorem IsSelfFigureCut.exists_columnReading
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
    (hp : IsColumnProfile row.length f k)
    (hU : U.numComponents = 1 ∧
      (∀ i s, U.curve i s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
      ∀ i, U.framingNumber i = 0)
    (hg' : (L'.join U hap).toLink.IsSurgeryGluing M.toOther.orientation τ' ψ' σ')
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → windowMap v ∉ (L'.join U hap).toLink.image ∧
      ψ' (toSphereThree (windowMap v)) = e (φ₁ v))
    (G₀ : ClosedGraph C) (hd : Disjoint (L'.join U hap).toLink.image G₀.1.image)
    (hG₀ : IsPicturedAlong (ψ' ∘ toSphereThree) G₀ TX) :
    ∃ (B : AmbientIsotopy) (G : ClosedGraph C)
      (hdG : Disjoint ((L'.join U hap).stage B 1).toFramedLink.image G.1.image),
      IsPicturedAlong (ψ' ∘ toSphereThree ∘ B.invFun 1) G TX ∧ G₀.IsIsotopic G ∧
      (∀ (ρ : C) (hd₀ : Disjoint (L'.join U hap).toFramedLink.image G₀.1.image),
        (RibbonValue.redLoops ρ G₀ (L'.join U hap) hd₀).IsIsotopic
          (RibbonValue.redLoops ρ G ((L'.join U hap).stage B 1) hdG)) ∧
      IsStraightRow (RibbonPicture.ofGraph G.1) row (Canon.Skein.Encircled.lane row.length)
        (-(3 / 2)) (3 / 2) ∧
      Disjoint (L'.stage B 1).toFramedLink.image (columnBox (-(3 / 2)) (3 / 2)) ∧
      ((U.stage B 1).numComponents = 1 ∧
        (∀ i s, (U.stage B 1).curve i s =
          !₂[3 / 4 * Real.cos (2 * π * s), 0, -(3 / 4 * Real.sin (2 * π * s))]) ∧
        ∀ i, (U.stage B 1).framingNumber i = 0) ∧
      ∀ u ∈ G.1.image ∩ columnBox (-(3 / 2)) (3 / 2) ∪ columnBox (1 / 5) (4 / 5),
        B.invFun 1 =ᶠ[𝓝 u] windowMap ∘ columnPlace f k := by
  obtain ⟨hU1, hUc, hU0⟩ := hU
  set J := L'.join U hap
  set F := ψ' ∘ toSphereThree
  set κ := windowMap ∘ columnPlace f k with hκdef
  have hκ : ∀ z, κ z ∉ J.toLink.image ∧ F (κ z) = e (φ₁ (columnPlace f k z)) :=
    windowMap_columnPlace_notMem hwin f k
  have hJimg : J.toLink.image = L'.toLink.image ∪ U.toLink.image :=
    SpatialFramedLink.image_join hap
  have hκc : Continuous κ := (isPositiveEmbedding_windowMap_columnPlace hp).1.continuous
  set F₀ := L'.toLink.image ∪ (G₀.1.image ∪ κ '' columnBox (1 / 5) (4 / 5)) with hF₀def
  have hcirc : Disjoint F₀ (Link.unlink 1).image := by
    rw [← image_eq_unlink hU1 hUc]
    refine disjoint_union_left.2 ⟨disjoint_left.2 fun y hy hy' => ?_,
      disjoint_union_left.2 ⟨?_, ?_⟩⟩
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨i', s', hs⟩ := mem_iUnion.1 hy'
      exact hap i i' s s' hs.symm
    · exact (hd.mono_left (subset_union_right.trans hJimg.ge)).symm
    · exact disjoint_left.2 fun y ⟨z, _, hz⟩ hy => (hz ▸ (hκ z).1) (hJimg ▸ Or.inr hy)
  obtain ⟨B, hBfix, hBgerm, hBcirc⟩ := exists_isColumnMotion hp (F₀ := F₀)
    (L'.toLink.isCompact_image.isClosed.union (G₀.1.isCompact_image.isClosed.union
      ((Canon.Skein.isCompact_columnBox _ _).image hκc).isClosed))
    (fun v hn hv hm => page_mem_ray h hp hwin hG₀ hn hv hm) hcirc
  set G₁ := RibbonValue.moved G₀ B
  have hBinv : ∀ x ∈ G₁.1.image, B.invFun 1 x ∈ G₀.1.image := fun x hx => by
    rw [RibbonValue.image_moved] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [B.left_inv]
  have hd10 : ∀ {z : E3}, z ∈ columnBox (-(3 / 2)) (3 / 2) → z ∈ ball (0 : E3) 10 := fun hz =>
    mem_ball_zero_iff.2 (by linarith [norm_lt_three hz])
  have hgerm : ∀ x ∈ G₁.1.image, ‖x‖ < 5 →
      F ∘ B.invFun 1 =ᶠ[𝓝 x] (e ∘ φ₁) ∘ columnPlace f k := fun x hx hn => by
    filter_upwards [hBgerm x (mem_ball_zero_iff.2 (by linarith))
      (.inr (.inl (hBinv x hx)))] with w hw
    exact (congrArg F hw).trans (hκ w).2
  have hBd : Differentiable ℝ (B.invFun 1) :=
    (B.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hGJ : G₀.1.image ⊆ J.toLink.imageᶜ := fun z hz => disjoint_right.1 hd hz
  have hpic : IsPicturedAlong (F ∘ B.invFun 1) G₁ TX := by
    refine hG₀.comp (g := B.invFun 1) ?_ (fun x _ => (hBd x).mdifferentiableAt)
      (fun x hx => (hg'.isLocalDiffeomorphAt_comp_toSphereThree
        (hGJ (hBinv x hx))).mdifferentiableAt (by simp)) fun x _ => .rfl
    show (RibbonPicture.ofGraph (G₀.1.map (B.smooth_at 1).contMDiff (B.injective_at 1)
      (RibbonValue.injective_mfderiv_end B))).map (B.invFun 1) = _
    rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.map_map_of_eventuallyEq (k := id)
      (RibbonPicture.direction_proj _) (fun z _ => .of_forall (B.left_inv 1))
      (fun z _ => (B.smooth_at 1).contMDiff.mdifferentiable (by simp) z)
      fun z _ => (hBd _).mdifferentiableAt, map_id_picture]
  have hcov : ∀ (j : Fin row.length), ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      !₂[Canon.Skein.Encircled.lane row.length j, y, 0] ∈ G₁.1.image := fun j y hy => by
    have hm := lane_mem h hp hg'.injOn_comp_toSphereThree hwin hd hG₀ j y
    rw [RibbonValue.image_moved]
    exact ⟨_, hm, hBfix _ (ball_subset_closedBall (hd10
      ⟨by simpa using (abs_lane_lt row.length j).le, by simp, by simpa using hy⟩))
      (.inr (.inl hm))⟩
  obtain ⟨G, hGimg, hGpic, hGiso, hGloops, hGrow⟩ := exists_straight h hp hpic
    (fun x hx y hy he => by
      have := hg'.injOn_comp_toSphereThree (hGJ (hBinv x hx)) (hGJ (hBinv y hy)) he
      exact (B.right_inv 1 x).symm.trans ((congrArg (B.toFun 1) this).trans (B.right_inv 1 y)))
    hgerm hcov
  have hd₁ : Disjoint (J.stage B 1).toFramedLink.image G₁.1.image := by
    rw [SpatialFramedLink.image_stage_one, RibbonValue.image_moved,
      disjoint_image_iff (B.injective_at 1)]
    exact hd
  refine ⟨B, G, hGimg.symm ▸ hd₁, hGpic, (RibbonValue.isIsotopic_moved G₀ B).trans _ _ _ hGiso,
    fun ρ hd₀ => ?_, hGrow, ?_, ⟨hU1, fun i s => ?_, fun i => ?_⟩, fun u hu => ?_⟩
  · have hmov : (RibbonValue.redLoops ρ G₀ J hd₀).IsIsotopic
        (RibbonValue.redLoops ρ G₁ (J.stage B 1) hd₁) :=
      RibbonValue.withLoops_isIsotopic_of_motion J (J.stage B 1) (Equiv.refl _) B
        (fun i => ⟨.id, fun _ => rfl, ((J.stage B 1).isFraming i).homotopic_refl⟩)
        (RibbonValue.isCarriedBy_moved G₀ B) _ hd₀ hd₁
    exact hmov.trans _ _ _ (hGloops ρ _ hd₁ (hGimg.symm ▸ hd₁))
  · rw [SpatialFramedLink.image_stage_one]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hm
    have he := (hBgerm _ (hd10 hm) (by rw [B.left_inv]; exact .inl hy)).self_of_nhds
    rw [B.left_inv] at he
    have hyJ : y ∈ J.toLink.image := hJimg.ge (Or.inl hy)
    rw [he] at hyJ
    exact (hκ _).1 hyJ
  · show B.toFun 1 (U.curve i s) = _
    exact (congrArg (B.toFun 1) (hUc i s)).trans (hBcirc s)
  · exact (SpatialFramedLink.framingNumber_stage U B i).trans (hU0 i)
  · rcases hu with ⟨hu, hu'⟩ | hu
    · exact hBgerm u (hd10 hu') (.inr (.inl (hBinv u (hGimg ▸ hu))))
    · have h10 := hd10 (Canon.Skein.columnBox_subset (by norm_num) (by norm_num) hu)
      have hm : windowMap (columnPlace f k u) ∈ F₀ := .inr (.inr (mem_image_of_mem _ hu))
      have e : B.invFun 1 u = windowMap (columnPlace f k u) :=
        (congrArg (B.invFun 1) (hBfix u (ball_subset_closedBall h10) hm).symm).trans
          (B.left_inv 1 _)
      exact hBgerm u h10 (e ▸ hm)

end DGGPR.SphereSum

end
