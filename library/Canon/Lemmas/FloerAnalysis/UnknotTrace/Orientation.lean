/-
The surgery map of the trace of the zero-framed unknot, and the orientations of its two collars.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Collars
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The surgery map of the trace and the orientation of its collars

Off the sphere over the south pole a point of `S² × S¹` has coordinates `(a, β)` in
`ℂ × S¹`, and the surgery map sends it to the point `(a, β) / √(|a|² + 1)` of the 3-sphere off
the great circle.  The orientation of `S² × S¹` that makes this map orientation preserving is
the one for which the trace is a cobordism to it from the 3-sphere.

## Main definitions

* `FloerAnalysis.UnknotTrace.surgeryMap`: the map.
* `FloerAnalysis.UnknotTrace.belt`: the sphere off which it is defined.
* `FloerAnalysis.UnknotTrace.endOrientation`: the orientation of `S² × S¹`.

## Main results

* `FloerAnalysis.UnknotTrace.preserves_inCollar`, `FloerAnalysis.UnknotTrace.reverses_outCollar`.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Manifold (halfLineCoord halfLineMk)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

section Immersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map has injective differential where a differentiable map recovers an immersion from it. -/
theorem injective_mfderiv_of_leftInverse {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    {f : X → Y} {L : Y → F} {ι : X → F} {x : X} (hf : MDifferentiableAt I J f x)
    (hL : MDifferentiableAt J 𝓘(ℝ, F) L (f x)) (heq : L ∘ f =ᶠ[𝓝 x] ι)
    (hι : Function.Injective (mfderiv I 𝓘(ℝ, F) ι x)) :
    Function.Injective (mfderiv I J f x) := fun v w hvw => by
  apply hι
  rw [← heq.mfderiv_eq, mfderiv_comp x hL hf]
  exact congrArg (mfderiv J 𝓘(ℝ, F) L (f x)) hvw

/-- The product of two immersions into vector spaces is an immersion. -/
theorem injective_mfderiv_prodVec {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → F} {g : Y → G} {p : X × Y}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.1)
    (hfd : Function.Injective (mfderiv I 𝓘(ℝ, F) f p.1))
    (hg : MDifferentiableAt J 𝓘(ℝ, G) g p.2)
    (hgd : Function.Injective (mfderiv J 𝓘(ℝ, G) g p.2)) :
    Function.Injective
      (mfderiv (I.prod J) 𝓘(ℝ, F × G) (fun q : X × Y => (f q.1, g q.2)) p) := by
  have h1 := hf.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := I) (I' := J) (x := p))
  have h2 := hg.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := I) (I' := J) (x := p))
  have h : HasMFDerivAt (I.prod J) 𝓘(ℝ, F × G) (fun q : X × Y => (f q.1, g q.2)) p _ :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h.mfderiv]
  exact fun v w hvw => Prod.ext (hfd (Prod.ext_iff.1 hvw).1) (hgd (Prod.ext_iff.1 hvw).2)

end Immersion

/-- A point of `S² × S¹` as a point of `S² × ℂ`. -/
def sidePoint (y : N3) : Ambient := ambientDiffeo ((factors y).1, ((factors y).2 : ℂ))

/-- The sphere over the south pole. -/
def belt : Set N3 := {y | height (sidePoint y) = -1}

/-- A point of `S² × S¹` in the first chart. -/
def topVec (y : N3) : EuclideanSpace ℝ (Fin 4) := chartInv pos (sidePoint y)

/-- The surgery map. -/
def surgeryMap (y : N3) : S3 := Schoenflies.sphereRetraction 3 (topVec y)

theorem fib_sidePoint (y : N3) : fib (sidePoint y) = ((factors y).2 : ℂ) := by
  simp [fib, sidePoint]

@[simp] theorem wCoord_topVec (y : N3) : wCoord (topVec y) = ((factors y).2 : ℂ) := by
  simp [topVec, chartInv, fib_sidePoint]

theorem topVec_ne_zero (y : N3) : topVec y ≠ 0 := fun h => by
  have h1 := congrArg wCoord h
  have h2 : wCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by apply Complex.ext <;> simp [wCoord]
  rw [wCoord_topVec, h2] at h1
  simpa [h1] using Circle.norm_coe (factors y).2

theorem coe_surgeryMap (y : N3) :
    (surgeryMap y : EuclideanSpace ℝ (Fin 4)) = ‖topVec y‖⁻¹ • topVec y :=
  Schoenflies.coe_sphereRetraction (topVec_ne_zero y)

/-- Off the belt the first chart gives the point back. -/
theorem chart_topVec {y : N3} (hy : y ∉ belt) : chart pos (topVec y) = sidePoint y :=
  chart_chartInv pos fun h => hy (by simp only [pos, one_mul] at h; show height _ = -1; linarith)

/-- Off the belt the coordinates give the factors back. -/
theorem sphereVec_topVec {y : N3} (hy : y ∉ belt) :
    sphereVec 1 (zCoord (topVec y)) = (factors y).1.1 := by
  have h := ambientDiffeo.injective (chart_topVec hy)
  exact congrArg Subtype.val (Prod.ext_iff.1 h).1

theorem contMDiff_sidePoint : ContMDiff (𝓡 3) (𝓡 4) ∞ sidePoint :=
  ambientDiffeo.contMDiff.comp ((contMDiff_fst.comp factors.contMDiff).prodMk
    ((contMDiff_circleVal.comp contMDiff_snd).comp factors.contMDiff))

theorem isOpen_compl_belt : IsOpen beltᶜ :=
  (isClosed_eq (contMDiff_height.continuous.comp contMDiff_sidePoint.continuous)
    continuous_const).isOpen_compl

theorem contMDiffAt_topVec {y : N3} (hy : y ∉ belt) : ContMDiffAt (𝓡 3) (𝓡 4) ∞ topVec y :=
  (contMDiffAt_chartInv pos (by
    simp only [pos, one_mul]
    exact fun h => hy (by show height _ = -1; linarith))).comp y (contMDiff_sidePoint y)

/-- The surgery map is smooth off the belt. -/
theorem contMDiffAt_surgeryMap {y : N3} (hy : y ∉ belt) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ surgeryMap y :=
  (Manifold.contMDiffAt_sphereRetraction (m := 3) (topVec_ne_zero y)).comp y (contMDiffAt_topVec hy)

/-- The coordinates of a point of `ℝ⁴` off the plane `w = 0` in `ℝ³ × ℂ`. -/
def sideVec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℂ :=
  (sphereVec 1 (‖wCoord x‖⁻¹ • zCoord x), ‖wCoord x‖⁻¹ • wCoord x)

theorem differentiableAt_sideVec {x : EuclideanSpace ℝ (Fin 4)} (hx : wCoord x ≠ 0) :
    DifferentiableAt ℝ sideVec x := by
  have hw : DifferentiableAt ℝ wCoord x := contDiff_wCoord.differentiable (by simp) x
  have hn : DifferentiableAt ℝ (fun x => ‖wCoord x‖⁻¹) x :=
    (hw.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  exact (((contDiff_sphereVec 1).differentiable (by simp) _).comp x
    (hn.smul (contDiff_zCoord.differentiable (by simp) x))).prodMk (hn.smul hw)

/-- The coordinates of the image recover the point. -/
theorem sideVec_surgeryMap {y : N3} (hy : y ∉ belt) :
    sideVec (surgeryMap y).1 = factorsVec y := by
  have hne : ‖topVec y‖ ≠ 0 := norm_ne_zero_iff.2 (topVec_ne_zero y)
  have hn : (‖wCoord (surgeryMap y).1‖)⁻¹ = ‖topVec y‖ := by
    rw [coe_surgeryMap, wCoord_smul, norm_smul, wCoord_topVec, Circle.norm_coe, mul_one, norm_inv,
      norm_norm, inv_inv]
  rw [sideVec, hn, coe_surgeryMap, zCoord_smul, wCoord_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hne, one_smul, one_smul, wCoord_topVec, sphereVec_topVec hy]
  rfl

theorem wCoord_surgeryMap_ne_zero (y : N3) : wCoord (surgeryMap y).1 ≠ 0 := fun h => by
  rw [coe_surgeryMap, wCoord_smul, wCoord_topVec, smul_eq_zero] at h
  rcases h with h | h
  · exact topVec_ne_zero y (norm_eq_zero.1 (inv_eq_zero.1 h))
  · simpa [h] using Circle.norm_coe (factors y).2

/-- The surgery map is injective off the belt. -/
theorem injOn_surgeryMap : InjOn surgeryMap beltᶜ := fun y hy y' hy' h => by
  have e : factorsVec y = factorsVec y' := by
    rw [← sideVec_surgeryMap hy, ← sideVec_surgeryMap hy', h]
  refine factors.injective (Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) ?_)
  exact Circle.coe_injective (Prod.ext_iff.1 e).2

/-- The point of `S² × S¹` with the given coordinates. -/
def ofCoords (q : ℂ × Circle) : N3 :=
  factors.symm (⟨sphereVec 1 q.1, sphereVec_mem (one_pow 2) _⟩, q.2)

theorem continuous_ofCoords : Continuous ofCoords :=
  factors.symm.continuous.comp ((((contDiff_sphereVec 1).continuous.comp continuous_fst).subtype_mk
    _).prodMk continuous_snd)

theorem sidePoint_ofCoords (q : ℂ × Circle) :
    sidePoint (ofCoords q) = chart pos (pair q.1 q.2) := by
  simp [sidePoint, ofCoords, chart, pos]

theorem ofCoords_notMem_belt (q : ℂ × Circle) : ofCoords q ∉ belt := fun h => by
  have h1 := one_add_mul_height pos (pair q.1 q.2)
  rw [← sidePoint_ofCoords, h] at h1
  have : 0 < 2 / (1 + ‖zCoord (pair q.1 q.2)‖ ^ 2) := by positivity
  simp only [pos] at h1
  linarith

theorem topVec_ofCoords (q : ℂ × Circle) : topVec (ofCoords q) = pair q.1 q.2 := by
  rw [topVec, sidePoint_ofCoords, chartInv_chart]

theorem range_ofCoords : range ofCoords = beltᶜ := by
  refine Subset.antisymm (range_subset_iff.2 ofCoords_notMem_belt) fun y hy => ?_
  refine ⟨(zCoord (topVec y), (factors y).2), factors.injective (Prod.ext ?_ ?_)⟩
  · exact Subtype.ext (by simp [ofCoords, sphereVec_topVec hy])
  · simp [ofCoords]

theorem isPreconnected_compl_belt : IsPreconnected beltᶜ := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  rw [← range_ofCoords]
  exact isPreconnected_range continuous_ofCoords

/-- The surgery map has all points off the great circle as values. -/
theorem image_surgeryMap : surgeryMap '' beltᶜ = {x : S3 | wCoord x.1 ≠ 0} := by
  refine Subset.antisymm (image_subset_iff.2 fun y _ => wCoord_surgeryMap_ne_zero y) fun x hx => ?_
  have hn : ‖wCoord x.1‖ ≠ 0 := norm_ne_zero_iff.2 hx
  let β : Circle := ⟨‖wCoord x.1‖⁻¹ • wCoord x.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])⟩
  refine ⟨ofCoords (‖wCoord x.1‖⁻¹ • zCoord x.1, β), ofCoords_notMem_belt _, Subtype.ext ?_⟩
  have hpair : pair (‖wCoord x.1‖⁻¹ • zCoord x.1) (‖wCoord x.1‖⁻¹ • wCoord x.1) =
      ‖wCoord x.1‖⁻¹ • x.1 := by rw [pair_smul, pair_zCoord_wCoord]
  rw [coe_surgeryMap, topVec_ofCoords]
  show ‖pair _ (‖wCoord x.1‖⁻¹ • wCoord x.1)‖⁻¹ • pair _ (‖wCoord x.1‖⁻¹ • wCoord x.1) = x.1
  rw [hpair, norm_smul, norm_inv, norm_norm, norm_eq_of_mem_sphere, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

/-- The surgery map has bijective differential off the belt. -/
theorem bijective_mfderiv_surgeryMap {y : N3} (hy : y ∉ belt) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) surgeryMap y) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hS : MDifferentiableAt (𝓡 3) (𝓡 3) surgeryMap y :=
    (contMDiffAt_surgeryMap hy).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡 3) (𝓡 4) (fun x : S3 => x.1) (surgeryMap y) :=
    Manifold.mdifferentiableAt_coe_sphere (n := 3) _
  have hL : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) sideVec (surgeryMap y).1 :=
    (differentiableAt_sideVec (wCoord_surgeryMap_ne_zero y)).mdifferentiableAt
  have heq : (sideVec ∘ fun x : S3 => x.1) ∘ surgeryMap =ᶠ[𝓝 y] factorsVec := by
    filter_upwards [isOpen_compl_belt.mem_nhds hy] with z hz using sideVec_surgeryMap hz
  have hi := injective_mfderiv_of_leftInverse hS (hL.comp _ hι) heq (injective_mfderiv_factorsVec y)
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) surgeryMap y).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

theorem exists_endOrientation : ∃ o : Manifold.Orientation (𝓡 3) N3,
    ∀ y ∈ beltᶜ, o.PreservesAt (Manifold.sphereOrientation 3) surgeryMap y := by
  let o : Manifold.Orientation (𝓡 3) N3 := BordismB.SphereCircle.manifold.orientation
  have hy₀ : ofCoords (0, 1) ∈ beltᶜ := ofCoords_notMem_belt _
  have spread : ∀ o' : Manifold.Orientation (𝓡 3) N3,
      o'.PreservesAt (Manifold.sphereOrientation 3) surgeryMap (ofCoords (0, 1)) →
      ∀ y ∈ beltᶜ, o'.PreservesAt (Manifold.sphereOrientation 3) surgeryMap y := fun o' h y hy =>
    h.of_isPreconnected isPreconnected_compl_belt
      (fun z hz => (contMDiffAt_surgeryMap hz).of_le (by simp))
      (fun z hz => bijective_mfderiv_surgeryMap hz) hy₀ hy
  rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.sphereOrientation 3)
      (bijective_mfderiv_surgeryMap (ofCoords_notMem_belt (0, 1))) with h | h
  · exact ⟨o, spread o h⟩
  · refine ⟨-o, spread (-o) ?_⟩
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h

/-- The orientation of `S² × S¹` that the surgery map preserves. -/
def endOrientation : Manifold.Orientation (𝓡 3) N3 := exists_endOrientation.choose

theorem preservesAt_surgeryMap {y : N3} (hy : y ∈ beltᶜ) :
    endOrientation.PreservesAt (Manifold.sphereOrientation 3) surgeryMap y :=
  exists_endOrientation.choose_spec y hy

section Criterion

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

/-- The sign of a radial map of `[0, ∞) × X` at the bottom is that of the radial speed, when the
normalised map of `X` into the 3-sphere preserves orientation. -/
theorem preservesAt_halfLine_prod_iff (o : Manifold.Orientation (𝓡 3) X)
    {f : X → EuclideanSpace ℝ (Fin 4)} {G : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {r : ℝ → ℝ} {κ ρ : ℝ} {y : X} (hf : MDifferentiableAt (𝓡 3) (𝓡 4) f y) (hfy : ‖f y‖ = 1)
    (ho : o.PreservesAt (Manifold.sphereOrientation 3)
      (fun z => Schoenflies.sphereRetraction 3 (f z)) y)
    (hr : HasDerivAt r κ 0)
    (hG : HasFDerivAt G (ρ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 4)) +
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 4))).smulRight (f y)) (r 0, f y))
    (hρ : 0 < ρ) :
    (BordismB.halfLine.prod o).PreservesAt (Manifold.Orientation.euclidean 4)
      (fun p => G (r (halfLineCoord p.1), f p.2)) (halfLineMk 0, y) ↔ 0 < κ := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hy0 : f y ≠ 0 := fun h => by rw [h, norm_zero] at hfy; exact zero_ne_one hfy
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by omega⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation (o.toFun y)
  have hb : b.orientation = o.toFun y := Basis.orientation_adjustToOrientation _ _
  let u : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i =>
    mfderiv (𝓡 3) (𝓡 4) f y (b (Fin.cast hE.symm i))
  -- the normalised map
  have hn : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖⁻¹) (f y) :=
    (differentiableAt_id.norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)
  have hret : MDifferentiableAt (𝓡 3) (𝓡 3) (fun z => Schoenflies.sphereRetraction 3 (f z)) y :=
    ((Manifold.contMDiffAt_sphereRetraction (m := 3) hy0).mdifferentiableAt (by simp)).comp y hf
  have hpos := (Manifold.Orientation.preservesAt_sphere_iff_det_pos hE hret b hb).1 ho
  let c : Fin 3 → ℝ := fun i => -(fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖⁻¹) (f y) (u i))
  have hu : ∀ i, (mfderiv (𝓡 3) (𝓡 4)
      (fun z => (Schoenflies.sphereRetraction 3 (f z) : EuclideanSpace ℝ (Fin 4))) y
        (b (Fin.cast hE.symm i)) : EuclideanSpace ℝ (Fin 4)) = u i - c i • f y := fun i => by
    have heq : (fun z => (Schoenflies.sphereRetraction 3 (f z) : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 y]
        (fun w => ‖w‖⁻¹ • w) ∘ f := by
      filter_upwards [hf.continuousAt.eventually_ne hy0] with z hz
      exact Schoenflies.coe_sphereRetraction hz
    have hN : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖⁻¹ • w)
        (‖f y‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
          (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖⁻¹) (f y)).smulRight (f y)) (f y) :=
      hn.hasFDerivAt.smul (hasFDerivAt_id _)
    rw [heq.mfderiv_eq, (hN.hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv]
    show ‖f y‖⁻¹ • u i + fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖⁻¹) (f y) (u i) • f y = _
    rw [hfy, inv_one, one_smul]
    simp only [c, neg_smul, sub_neg_eq_add]
  have hx : (Schoenflies.sphereRetraction 3 (f y) : EuclideanSpace ℝ (Fin 4)) = f y := by
    rw [Schoenflies.coe_sphereRetraction hy0, hfy, inv_one, one_smul]
  rw [show (fun j => (mfderiv (𝓡 3) (𝓡 4)
      (fun z => (Schoenflies.sphereRetraction 3 (f z) : EuclideanSpace ℝ (Fin 4))) y
        (b (Fin.cast hE.symm j)) : EuclideanSpace ℝ (Fin 4))) = fun j => u j - c j • f y from
      funext hu, hx, Manifold.det_cons_sub_smul] at hpos
  -- the radial map
  obtain ⟨B, hB, hBo, hB0, hBi⟩ := Manifold.Orientation.exists_basis_halfLine_prod o (halfLineMk 0) y b hb
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  rw [Manifold.Orientation.preservesAt_euclidean_iff_det_pos hdim B hBo]
  let φ : EuclideanHalfSpace 1 × X → EuclideanSpace ℝ (Fin 4) :=
    fun p => G (r (halfLineCoord p.1), f p.2)
  let P : EuclideanHalfSpace 1 × X → ℝ × EuclideanSpace ℝ (Fin 4) :=
    fun p => (r (halfLineCoord p.1), f p.2)
  let p₀ : EuclideanHalfSpace 1 × X := (halfLineMk 0, y)
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hr' : HasDerivAt r κ (halfLineCoord p₀.1) := by
    rw [show halfLineCoord p₀.1 = 0 from h0]; exact hr
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : EuclideanHalfSpace 1 × X =>
      r (halfLineCoord p.1)) p₀ _ :=
    hr'.hasFDerivAt.hasMFDerivAt.comp p₀
      ((Manifold.contMDiff_halfLineCoord.mdifferentiableAt (x := p₀.1) (n := 1)
        one_ne_zero).hasMFDerivAt.comp p₀ (hasMFDerivAt_fst (x := p₀)))
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (fun p : EuclideanHalfSpace 1 × X => f p.2)
      p₀ _ :=
    (show MDifferentiableAt (𝓡 3) (𝓡 4) f p₀.2 from hf).hasMFDerivAt.comp p₀ (hasMFDerivAt_snd (x := p₀))
  have hP : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) P p₀ _ :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hGP : HasFDerivAt G (ρ • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 4)) +
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 4))).smulRight (f y)) (P p₀) := by
    rw [show P p₀ = (r 0, f y) by simp [P, p₀, h0]]
    exact hG
  have hφ := (hGP.hasMFDerivAt.comp p₀ hP).mfderiv
  have hφv : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3),
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) φ p₀ v =
        ρ • (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4) f y v.2) + (v.1 0 * κ) • f y := by
    intro v
    refine (congrArg (fun L => L v) hφ).trans ?_
    show ρ • (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4) f y v.2) +
      ((show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0) v.1) • κ) • f y = _
    rw [mfderiv_halfLineCoord]
    rfl
  let s : Fin 4 → ℝ := Fin.cons κ fun _ => ρ
  have hcols : (fun j : Fin 4 => (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) φ p₀
      (B (Fin.cast hdim.symm j)) : EuclideanSpace ℝ (Fin 4))) =
      fun j => s j • (Fin.cons (f y) u : Fin 4 → EuclideanSpace ℝ (Fin 4)) j := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have hi : Fin.cast hdim.symm (0 : Fin 4) = Fin.cast hB 0 := Fin.ext rfl
      rw [hi, hB0]
      refine (hφv (EuclideanSpace.single 0 1, 0)).trans ?_
      show ρ • (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4) f y 0) +
        ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 * κ) • f y = κ • f y
      rw [show (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4) f y 0) = 0 from map_zero _,
        smul_zero, zero_add]
      simp
    · have hi : Fin.cast hdim.symm i.succ = Fin.cast hB (Fin.cast hE.symm i).succ := Fin.ext rfl
      rw [hi, hBi]
      refine (hφv (0, b (Fin.cast hE.symm i))).trans ?_
      simp [s, u]
      rfl
  have hdet : e.det (fun j : Fin 4 => s j • (Fin.cons (f y) u : Fin 4 → _) j) =
      κ * ρ ^ 3 * e.det (Fin.cons (f y) u) := by
    rw [AlternatingMap.map_smul_univ, smul_eq_mul]
    congr 1
    simp [s, Fin.prod_univ_succ, pow_three]
  show 0 < e.det (fun j : Fin 4 => (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) φ p₀
      (B (Fin.cast hdim.symm j)) : EuclideanSpace ℝ (Fin 4))) ↔ 0 < κ
  rw [hcols, hdet, mul_assoc]
  exact ⟨fun h => pos_of_mul_pos_left h (mul_pos (pow_pos hρ 3) hpos).le,
    fun h => mul_pos h (mul_pos (pow_pos hρ 3) hpos)⟩

end Criterion

theorem preconnectedSpace_halfLine_prod (X : Type) [TopologicalSpace X] [PreconnectedSpace X] :
    PreconnectedSpace (EuclideanHalfSpace 1 × X) := by
  have : PreconnectedSpace (EuclideanHalfSpace 1) := ⟨by
    rw [show (univ : Set (EuclideanHalfSpace 1)) = range halfLineMk from
      (range_eq_univ.2 fun t => ⟨_, Manifold.halfLineMk_coord t⟩).symm]
    exact isPreconnected_range Manifold.continuous_halfLineMk⟩
  infer_instance

/-- The space `S² × S¹` is connected. -/
theorem connectedSpace_N3 : ConnectedSpace N3 := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace S2 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact factors.symm.surjective.connectedSpace factors.symm.continuous

/-- The incoming collar preserves orientation. -/
theorem preserves_inCollar :
    (BordismB.halfLine.prod (Manifold.sphereOrientation 3)).Preserves traceOrientation inCollar := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have := preconnectedSpace_halfLine_prod S3
  have hld := isLocalDiffeomorph_inCollar
  let x₀ : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : (BordismB.halfLine.prod (Manifold.sphereOrientation 3)).PreservesAt traceOrientation
      inCollar (halfLineMk 0, x₀) := by
    refine preservesAt_traceOrientation (φ := inVec)
      ((contMDiff_inCollar _).mdifferentiableAt (by simp))
      ((contMDiff_inVec _).mdifferentiableAt (by simp))
      (Eventually.of_forall val_inCollar) ?_
    refine (preservesAt_halfLine_prod_iff (Manifold.sphereOrientation 3) (f := fun z : S3 => z.1)
      (G := fun q => q.1 • q.2) (r := inRadius) (κ := 1 / 4) (ρ := 1 / 2)
      (Manifold.mdifferentiableAt_coe_sphere (n := 3) x₀) (norm_eq_of_mem_sphere x₀) ?_ ?_ ?_
      (by norm_num)).2 (by norm_num)
    · refine (Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq
        (Eventually.of_forall fun z => Subtype.ext ?_)
      rw [Schoenflies.coe_sphereRetraction (by
          intro h; simpa [h] using norm_eq_of_mem_sphere z), norm_eq_of_mem_sphere, inv_one,
        one_smul]
      rfl
    · exact (hasDerivAt_inRadius le_rfl).congr_deriv (by norm_num)
    · refine ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.smul
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt).congr_fderiv ?_
      norm_num [inRadius]
  intro p
  exact h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun q _ => hld q) (mem_univ _) (mem_univ p)

/-- The outgoing collar near a point off the belt, in the first chart. -/
def outVec (p : EuclideanHalfSpace 1 × N3) : EuclideanSpace ℝ (Fin 4) :=
  pair (zCoord (topVec p.2)) (outRadius (halfLineCoord p.1) • wCoord (topVec p.2))

theorem outPoint_eq_chart_outVec {p : EuclideanHalfSpace 1 × N3} (hp : p.2 ∉ belt) :
    outPoint p = chart pos (outVec p) := by
  refine ambientDiffeo.symm.injective ?_
  simp only [outPoint, chart, outVec, zCoord_pair, wCoord_pair, wCoord_topVec]
  exact Prod.ext (Subtype.ext (sphereVec_topVec hp).symm) rfl

/-- The outgoing collar reverses orientation. -/
theorem reverses_outCollar :
    (BordismB.halfLine.prod endOrientation).Reverses traceOrientation outCollar := by
  have := connectedSpace_N3
  have := preconnectedSpace_halfLine_prod N3
  let y₀ : N3 := ofCoords (0, 1)
  let p₀ : EuclideanHalfSpace 1 × N3 := (halfLineMk 0, y₀)
  have hy₀ : y₀ ∉ belt := ofCoords_notMem_belt _
  have hv₀ : topVec y₀ = pair 0 1 := by simp [y₀, topVec_ofCoords]
  have hnorm : ‖topVec y₀‖ = 1 := by
    have := norm_sq_eq (topVec y₀)
    rw [hv₀, zCoord_pair, wCoord_pair] at this
    rw [hv₀]
    nlinarith [norm_nonneg (pair (0 : ℂ) 1), show ‖(0 : ℂ)‖ = 0 from norm_zero,
      show ‖(1 : ℂ)‖ = 1 from norm_one]
  let proj : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => pair 0 (wCoord w)
        map_add' := fun w w' => by
          ext i; fin_cases i <;> simp [pair, wCoord]
        map_smul' := fun c w => by
          ext i; fin_cases i <;> simp [pair, wCoord] }
  have hproj : proj (topVec y₀) = topVec y₀ := by
    show pair 0 (wCoord (topVec y₀)) = topVec y₀
    rw [hv₀, wCoord_pair]
  have hG₀ : (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => pair (zCoord q.2) (q.1 • wCoord q.2)) =
      fun q => q.2 + (q.1 - 1) • proj q.2 := by
    funext q
    ext i
    fin_cases i <;> simp [pair, proj, zCoord, wCoord] <;> ring
  have hnot : ¬ (BordismB.halfLine.prod endOrientation).PreservesAt
      (Manifold.Orientation.euclidean 4) outVec p₀ := by
    intro h
    have := (preservesAt_halfLine_prod_iff endOrientation (f := topVec)
      (G := fun q => pair (zCoord q.2) (q.1 • wCoord q.2)) (r := outRadius) (κ := -(1 / 4))
      (ρ := 1) ((contMDiffAt_topVec hy₀).mdifferentiableAt (by simp)) hnorm
      (preservesAt_surgeryMap hy₀) ((hasDerivAt_outRadius le_rfl).congr_deriv (by norm_num)) ?_
      one_pos).1 h
    · norm_num at this
    · rw [hG₀]
      have hd := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt
        (x := (outRadius 0, topVec y₀))
      refine (hd.add (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.sub_const
        1).smul (proj.hasFDerivAt.comp _ hd))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q => ?_
      norm_num [outRadius, hproj]
  have hld := isLocalDiffeomorph_outCollar
  have hall := Manifold.Orientation.forall_preservesAt_or_forall_neg
    (BordismB.halfLine.prod endOrientation) traceOrientation (f := outCollar) (n := ∞) (by simp)
    isPreconnected_univ (fun q _ => hld q)
  rcases hall with h | h
  · refine absurd ?_ hnot
    have hev : ∀ᶠ p in 𝓝 p₀, (outCollar p : Ambient) = chart pos (outVec p) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_compl_belt.mem_nhds hy₀)] with p hp
      rw [val_outCollar, outPoint_eq_chart_outVec hp]
    have ho : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) outCollar p₀ :=
      (contMDiff_outCollar p₀).mdifferentiableAt (by simp)
    have h1 : (BordismB.halfLine.prod endOrientation).PreservesAt ambientOrientation
        (Subtype.val ∘ outCollar) p₀ :=
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_comap _ _ _ _ (outCollar p₀)) (h p₀ (mem_univ _))
        ((contMDiff_val _).mdifferentiableAt (by simp)) ho
    have hT : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4)
        (fun p : EuclideanHalfSpace 1 × N3 => topVec p.2) p₀ :=
      (show MDifferentiableAt (𝓡 3) (𝓡 4) topVec p₀.2 from
        (contMDiffAt_topVec hy₀).mdifferentiableAt (by simp)).comp p₀ mdifferentiableAt_snd
    have hdiff : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) outVec p₀ := by
      refine ((contDiff_pair.contMDiff _).mdifferentiableAt (by simp)).comp p₀
        (MDifferentiableAt.prodMk_space ?_ ?_)
      · exact ((contDiff_zCoord.contMDiff _).mdifferentiableAt (by simp)).comp p₀ hT
      · refine MDifferentiableAt.smul ?_
          (((contDiff_wCoord.contMDiff _).mdifferentiableAt (by simp)).comp p₀ hT)
        exact MDifferentiableAt.comp (g := outRadius) p₀
          (hasDerivAt_outRadius (Manifold.halfLineCoord_nonneg p₀.1)).differentiableAt.mdifferentiableAt
          ((contMDiff_halfLineCoord_fst p₀).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_left (preserves_chart_pos (outVec p₀))
      (h1.congr_of_eventuallyEq hev) ((contMDiff_chart pos _).mdifferentiableAt (by simp)) hdiff
  · exact fun p => h p (mem_univ p)

end FloerAnalysis.UnknotTrace
