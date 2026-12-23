/-
Velocities of bands and smooth normals along lines in families of good bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Skein.Marked.Push
import Canon.Bridge.Proofs.Skein.Marked.Untwisted
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Normals of good bands in families

The velocities of a smooth family of bands vary smoothly.  At an end of a good band the velocity
across is horizontal and tangent to the boundary, so the velocity along, the velocity across and
the upward vector are a frame.  Along a family of lines of levels in good bands a smooth normal is
found by a partition of unity among the coefficients of a spanning motion, as soon as one member
has a normal.

## Main results

* `Skein.MarkedBridge.contMDiffOn_bandDir`: the velocities of a family are smooth.
* `Skein.MarkedBridge.exists_isNormal_family`: smooth normals in a family.
* `Skein.MarkedBridge.isNormal_interpolate`: two normals along one line interpolate linearly.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### Frames and combinations -/

/-- An independent frame has nonzero determinant. -/
theorem det3_ne_zero_of_linearIndependent {a b c : Vec3} (h : LinearIndependent ℝ ![a, b, c]) :
    det3 a b c ≠ 0 := by
  let L : Vec3 →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi ![(EuclideanSpace.proj (0 : Fin 2)).toLinearMap ∘ₗ LinearMap.fst ℝ _ _,
      (EuclideanSpace.proj (1 : Fin 2)).toLinearMap ∘ₗ LinearMap.fst ℝ _ _, LinearMap.snd ℝ _ _]
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.2 fun v w hvw => by
    refine Prod.ext (PiLp.ext fun i => ?_) (congrFun hvw 2)
    fin_cases i
    exacts [congrFun hvw 0, congrFun hvw 1]
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent ℝ (Matrix.of ![L a, L b, L c]).row from by
      have e : ⇑L ∘ ![a, b, c] = (Matrix.of ![L a, L b, L c]).row := by
        funext i
        fin_cases i <;> rfl
      exact e ▸ h.map' L hL)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  rw [Matrix.det_fin_three] at hd
  intro h0
  refine hd ?_
  simp only [det3, SmoothDisc.cross] at h0
  show (a.1 0) * (b.1 1) * c.2 - (a.1 0) * b.2 * (c.1 1) - (a.1 1) * (b.1 0) * c.2 +
    (a.1 1) * b.2 * (c.1 0) + a.2 * (b.1 0) * (c.1 1) - a.2 * (b.1 1) * (c.1 0) = 0
  linear_combination h0

/-- Combinations of smooth fields over one map are smooth. -/
theorem contMDiffOn_combination [IsManifold (𝓡∂ 2) ∞ F] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {D : Set P} {y : P → F × ℝ} {v w : P → Vec3} {r r' : P → ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun x => (⟨y x, v x⟩ : FramedPoint F)) D)
    (hw : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun x => (⟨y x, w x⟩ : FramedPoint F)) D)
    (hr : ContDiffOn ℝ ∞ r D) (hr' : ContDiffOn ℝ ∞ r' D) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun x => (⟨y x, r x • v x + r' x • w x⟩ : FramedPoint F)) D := by
  intro x hx
  have h := Bundle.contMDiffWithinAt_totalSpace.1 (hv x hx)
  have h' := Bundle.contMDiffWithinAt_totalSpace.1 (hw x hx)
  refine Bundle.contMDiffWithinAt_totalSpace.2 ⟨h.1, ?_⟩
  refine ((hr.contMDiffOn x hx).smul h.2 |>.add
    ((hr'.contMDiffOn x hx).smul h'.2)).congr_of_eventuallyEq ?_ ?_
  · have hsrc : ∀ᶠ q in 𝓝[D] x, y q ∈
        (trivializationAt Vec3 (TangentSpace thickeningModel : F × ℝ → Type _) (y x)).baseSet :=
      h.1.continuousWithinAt (((trivializationAt Vec3 _ _).open_baseSet).mem_nhds
        (mem_baseSet_trivializationAt Vec3 _ _))
    filter_upwards [hsrc] with q hq
    have L := (trivializationAt Vec3 (TangentSpace thickeningModel : F × ℝ → Type _)
      (y x)).linear ℝ hq
    exact (L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _))
  · have L := (trivializationAt Vec3 (TangentSpace thickeningModel : F × ℝ → Type _)
      (y x)).linear ℝ (mem_baseSet_trivializationAt Vec3 _ (y x))
    exact (L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _))

/-! ### The velocities -/

/-- The velocity of a rectangle in the direction `v`. -/
def bandDir (g : ℝ × ℝ → F × ℝ) (v p : ℝ × ℝ) : Vec3 :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p v

theorem linearIndependent_bandVel_bandAcross {g : ℝ × ℝ → F × ℝ}
    (hg : IsRectBand (𝓡∂ 2) g) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    LinearIndependent ℝ ![bandVel g p, bandAcross g p] := by
  let T : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p
  let L : ℝ × ℝ →ₗ[ℝ] Vec3 := T.toLinearMap
  have h : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    simpa using hst
  have h' := h.map' L (LinearMap.ker_eq_bot.2 (hg.immersion p hp))
  have e : ⇑L ∘ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = ![bandVel g p, bandAcross g p] := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ h'

theorem convex_rect : Convex ℝ bandRect := (convex_Icc 0 1).prod (convex_Icc (-1) 1)

theorem uniqueDiffOn_rect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

theorem uniqueDiffOn_familyRect : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ bandRect) :=
  uniqueDiffOn_univ.prod uniqueDiffOn_rect

variable {A : ℝ → ℝ × ℝ → F × ℝ}

/-- The velocity of a member of a family is a velocity of the family. -/
theorem bandDir_eq_family
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => A z.1 z.2)
      (univ ×ˢ bandRect))
    (u : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    bandDir (A u) v p = mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel
      (fun z : ℝ × ℝ × ℝ => A z.1 z.2) (univ ×ˢ bandRect) (u, p) ((0 : ℝ), v) := by
  have hι : HasFDerivWithinAt (fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) bandRect p :=
    ((hasFDerivAt_const u p).prodMk (hasFDerivAt_id p)).hasFDerivWithinAt
  have hc := ((hA (u, p) ⟨trivial, hp⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp p
    hι.hasMFDerivWithinAt (fun q hq => show (u, q) ∈ univ ×ˢ bandRect from ⟨trivial, hq⟩)
  exact DFunLike.congr_fun (hc.mfderivWithin (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt) v

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **The velocities of a smooth family of rectangles vary smoothly.** -/
theorem contMDiffOn_bandDir
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => A z.1 z.2)
      (univ ×ˢ bandRect))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P} {q : P → ℝ × ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q D) (hm : ∀ x ∈ D, (q x).2 ∈ bandRect) (v : ℝ × ℝ) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun x => (⟨A (q x).1 (q x).2, bandDir (A (q x).1) v (q x).2⟩ : FramedPoint F)) D := by
  have hT := hA.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    uniqueDiffOn_familyRect.uniqueMDiffOn
  have hs : ContMDiffOn 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ × ℝ)).tangent ∞
      (fun x => (⟨q x, ((0 : ℝ), v)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) D :=
    fun x hx => Bundle.contMDiffWithinAt_totalSpace.2 ⟨hq.contMDiffOn x hx, by
      simpa [TangentBundle.trivializationAt_apply] using!
        (contMDiffWithinAt_const : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun _ : P => (((0 : ℝ), v) : ℝ × ℝ × ℝ)) D x)⟩
  refine (hT.comp hs fun x hx => show q x ∈ univ ×ˢ bandRect from ⟨trivial, hm x hx⟩).congr
    fun x hx => ?_
  exact framedPoint_ext rfl (bandDir_eq_family hA (q x).1 (hm x hx) v)

/-! ### The ends -/

variable {g : ℝ × ℝ → F × ℝ}

/-- Across a segment over the boundary the velocity is tangent to the boundary. -/
theorem bandAcross_fst_end (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hb : ∀ s ∈ Icc (-1 : ℝ) 1, g (p.1, s) ∈ thickeningModel.boundary (F × ℝ)) :
    (bandAcross g p).1 0 = 0 := by
  set x := (g p).1 with hx
  have hu := (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p :=
    (hg p hp).mdifferentiableWithinAt (by simp)
  have h1 := (contMDiff_fst.comp_contMDiffOn hg) p hp
  have hext : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x) x := mdifferentiableAt_extChartAt (mem_chart_source _ x)
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p with hL
  have hF : HasFDerivWithinAt (fun q => extChartAt (𝓡∂ 2) x (g q).1 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp L) bandRect p := by
    have hc := (hext.hasMFDerivAt).comp_hasMFDerivWithinAt p
      (h1.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    rw [mfderiv_extChartAt_self] at hc
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt p
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc)
  -- the segment of the end
  set ι : ℝ → ℝ × ℝ := fun s => (p.1, s) with hι
  have hι' : HasDerivWithinAt ι ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) p.2 :=
    HasDerivAt.hasDerivWithinAt
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  have hm : MapsTo ι (Icc (-1) 1) bandRect := fun s hs => ⟨hp.1, hs⟩
  have hzero : ∀ s ∈ Icc (-1 : ℝ) 1, (g (ι s)).1 ∈ (chartAt (EuclideanHalfSpace 2) x).source →
      extChartAt (𝓡∂ 2) x (g (ι s)).1 0 = 0 := fun s hs hsrc =>
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hsrc).1
      (TangleStack.mem_boundary_prod_real_iff.1 (hb s hs))
  have hd := hF.comp_hasDerivWithinAt_of_eq p.2 hι' hm rfl
  have hc : (fun s => extChartAt (𝓡∂ 2) x (g (ι s)).1 0) =ᶠ[𝓝[Icc (-1) 1] p.2]
      fun _ => (0 : ℝ) := by
    have hcont : ContinuousWithinAt (fun s => (g (ι s)).1) (Icc (-1) 1) p.2 :=
      ContinuousWithinAt.comp (g := fun q => (g q).1) (f := ι) h1.continuousWithinAt
        hι'.continuousWithinAt hm
    filter_upwards [self_mem_nhdsWithin,
      hcont ((chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds
      (mem_chart_source _ x))] with s hs hsrc
    exact hzero s hs hsrc
  have hd0 := (hasDerivWithinAt_const p.2 (Icc (-1 : ℝ) 1) (0 : ℝ)).congr_of_eventuallyEq hc
    (hzero p.2 hp.2 (mem_chart_source _ x))
  have e := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) p.2 hp.2).eq_deriv _ hd hd0
  have hv : (bandAcross g p).1 = L ((0 : ℝ), (1 : ℝ)) := by
    have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_fst hgd hu
    rw [mfderiv_fst] at hc
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (0, 1)) hc).symm
  rw [hv]
  exact e

/-- At an end with horizontal segment the velocity across is horizontal and tangent to the
boundary. -/
theorem bandAcross_end (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) :
    (bandAcross g p).1 0 = 0 ∧ (bandAcross g p).2 = 0 := by
  refine ⟨bandAcross_fst_end hg.smooth hp fun s hs =>
    (hg.boundary_iff _ (⟨hp.1, hs⟩ : (p.1, s) ∈ bandRect)).2 he, ?_⟩
  have hu := (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p :=
    (hg.smooth p hp).mdifferentiableWithinAt (by simp)
  have h2 := (contMDiff_snd.comp_contMDiffOn hg.smooth) p hp
  set M : ℝ × ℝ →L[ℝ] ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (g q).2) bandRect p with hM
  have hM' : HasFDerivWithinAt (fun q => (g q).2) M bandRect p :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (h2.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  set ι : ℝ → ℝ × ℝ := fun s => (p.1, s) with hι
  have hι' : HasDerivWithinAt ι ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) p.2 :=
    HasDerivAt.hasDerivWithinAt
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  have hm : MapsTo ι (Icc (-1) 1) bandRect := fun s hs => ⟨hp.1, hs⟩
  have hd := hM'.comp_hasDerivWithinAt_of_eq p.2 hι' hm rfl
  have hd0 := (hasDerivWithinAt_const p.2 (Icc (-1 : ℝ) 1) (g p).2).congr
    (f₁ := fun s => (g (ι s)).2) (fun s hs => hh _ (hm hs) p hp rfl he) rfl
  have e := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) p.2 hp.2).eq_deriv _ hd hd0
  have hv : (bandAcross g p).2 = M ((0 : ℝ), (1 : ℝ)) := by
    have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_snd hgd hu
    rw [mfderiv_snd] at hc
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (0, 1)) hc).symm
  rw [hv]
  exact e

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- At an end of a good band the two velocities and the upward vector form a frame. -/
theorem vol_end_ne_zero (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) :
    vol o (g p).1 (bandVel g p) (bandAcross g p) (0, 1) ≠ 0 := by
  obtain ⟨h0, h2⟩ := bandAcross_end hg hh hp he
  have h1 : (bandAcross g p).1 1 ≠ 0 := by
    intro h1
    have e : bandAcross g p = 0 := by
      refine Prod.ext (PiLp.ext fun i => ?_) h2
      fin_cases i
      exacts [h0, h1]
    exact (linearIndependent_bandVel_bandAcross hg hp).ne_zero 1 e
  refine mul_ne_zero (chartSign_ne_zero o _) ?_
  rw [det3_up, one_mul, SmoothDisc.cross, h0, mul_zero, sub_zero]
  exact mul_ne_zero (hgood p hp he) h1

/-! ### Vectors from the coefficients of a motion -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector at a point with given coefficients of a motion and given vertical part. -/
def liftVec (P : V × F → F) (y : F × ℝ) (c : V × ℝ) : FramedPoint F :=
  ⟨y, (pushVec P y.1 c.1, c.2)⟩

/-- The vector varies smoothly with the point and the coefficients. -/
theorem contMDiff_liftVec {P : V × F → F} (hP : IsMotion P) :
    ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) thickeningModel.tangent ∞
      (fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2) := by
  have hpt : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) (𝓡∂ 2) ∞
      (fun z : (F × ℝ) × (V × ℝ) => z.1.1) := contMDiff_fst.comp contMDiff_fst
  have hh : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) 𝓘(ℝ) ∞
      (fun z : (F × ℝ) × (V × ℝ) => z.1.2) := contMDiff_snd.comp contMDiff_fst
  have hc : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) 𝓘(ℝ, V) ∞
      (fun z : (F × ℝ) × (V × ℝ) => z.2.1) :=
    (contDiff_fst (𝕜 := ℝ) (E := V) (F := ℝ)).contMDiff.comp contMDiff_snd
  have hη : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) 𝓘(ℝ) ∞
      (fun z : (F × ℝ) × (V × ℝ) => z.2.2) :=
    (contDiff_snd (𝕜 := ℝ) (E := V) (F := ℝ)).contMDiff.comp contMDiff_snd
  have h1 : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) (𝓘(ℝ, V)).tangent ∞
      (fun z : (F × ℝ) × (V × ℝ) => (⟨0, z.2.1⟩ : TangentBundle 𝓘(ℝ, V) V)) := fun z =>
    Bundle.contMDiffWithinAt_totalSpace.2 ⟨contMDiffWithinAt_const, by
      simpa [TangentBundle.trivializationAt_apply] using! hc z⟩
  have h2 : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) (𝓡∂ 2).tangent ∞
      (fun z : (F × ℝ) × (V × ℝ) =>
        (⟨z.1.1, 0⟩ : TangentBundle (𝓡∂ 2) F)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2) : F → Type _)).comp hpt
  have h3 := (hP.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, V)) (M := V) (I' := 𝓡∂ 2)
      (M' := F)).comp (h1.prodMk h2))
  have h4 : ContMDiff (thickeningModel.prod 𝓘(ℝ, V × ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
      (fun z : (F × ℝ) × (V × ℝ) => (⟨z.1.2, z.2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := fun z =>
    Bundle.contMDiffWithinAt_totalSpace.2 ⟨hh z, by
      simpa [TangentBundle.trivializationAt_apply] using! hη z⟩
  have e : ∀ (x : F) (v : V), (tangentMap (𝓘(ℝ, V).prod (𝓡∂ 2)) (𝓡∂ 2) P
      ((equivTangentBundleProd 𝓘(ℝ, V) V (𝓡∂ 2) F).symm (⟨0, v⟩, ⟨x, 0⟩))) =
        (⟨x, pushVec P x v⟩ : TangentBundle (𝓡∂ 2) F) := by
    intro x v
    have hd : MDifferentiableAt (𝓘(ℝ, V).prod (𝓡∂ 2)) (𝓡∂ 2) P (0, x) :=
      hP.contMDiff.mdifferentiableAt (by simp)
    have hv := mfderiv_prod_eq_add_apply
      (v := ((v, 0) : TangentSpace (𝓘(ℝ, V).prod (𝓡∂ 2)) ((0 : V), x))) hd
    refine Bundle.TotalSpace.ext (hP.zero x) (heq_of_eq ?_)
    refine hv.trans ?_
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun z => P (0, z)) x
    show pushVec P x v + T 0 = pushVec P x v
    rw [map_zero, add_zero]
  refine ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).comp (h3.prodMk h4)).congr fun z => ?_
  simp only [comp_apply, e]
  rfl

theorem vol_liftVec_add (P : V × F → F) (x : F) (a b : Vec3) (h : ℝ) (c c' : V × ℝ) :
    vol o x a b (liftVec P (x, h) (c + c')).vector =
      vol o x a b (liftVec P (x, h) c).vector + vol o x a b (liftVec P (x, h) c').vector := by
  rw [← vol_add_right]
  congr 1
  exact Prod.ext (map_add _ _ _) rfl

theorem vol_liftVec_smul (P : V × F → F) (x : F) (a b : Vec3) (h r : ℝ) (c : V × ℝ) :
    vol o x a b (liftVec P (x, h) (r • c)).vector =
      r * vol o x a b (liftVec P (x, h) c).vector := by
  rw [← vol_smul_right]
  congr 1
  exact Prod.ext (map_smul _ _ _) rfl

/-- Positivity of the volume is convex in the coefficients. -/
theorem convex_setOf_vol_liftVec_pos (P : V × F → F) (y : F × ℝ) (a b : Vec3) (ε : ℝ) :
    Convex ℝ {c : V × ℝ | 0 < ε * vol o y.1 a b (liftVec P y c).vector} := by
  intro c hc c' hc' r r' hr hr' hrr
  simp only [mem_ofPred_eq] at hc hc' ⊢
  rw [show y = (y.1, y.2) from rfl, vol_liftVec_add, vol_liftVec_smul, vol_liftVec_smul]
  rcases hr.eq_or_lt with rfl | hr0
  · rw [zero_add] at hrr
    subst hrr
    simpa using hc'
  · nlinarith [mul_pos hr0 hc, mul_nonneg hr' hc'.le]

/-! ### Normals in families -/

include o in
/-- A normal stays on the side of the upward vector of the end `0`. -/
theorem mul_vol_normal_pos (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Icc 0 1))
    (hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {v : ℝ → Vec3} (hv : IsNormal g σ v) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      0 < vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1) *
        vol o (g (t, σ t)).1 (bandVel g (t, σ t)) (bandAcross g (t, σ t)) (v t) := by
  set ε := vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1) with hε
  have h0 : ((0 : ℝ), σ 0) ∈ bandRect :=
    ⟨left_mem_Icc.2 zero_le_one, hσm 0 (left_mem_Icc.2 zero_le_one)⟩
  have hε0 : ε ≠ 0 := vol_end_ne_zero o hg hh hgood h0 (.inl rfl)
  have hA' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => g z.2)
      (univ ×ˢ bandRect) :=
    hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  have hq : ContDiffOn ℝ ∞ (fun t : ℝ => ((0 : ℝ), t, σ t)) (Icc 0 1) :=
    contDiffOn_const.prodMk (contDiffOn_id.prodMk hσ)
  have hqm : ∀ t ∈ Icc (0 : ℝ) 1, (t, σ t) ∈ bandRect := fun t ht => ⟨ht, hσm t ht⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1,
      ε * vol o (g (t, σ t)).1 (bandVel g (t, σ t)) (bandAcross g (t, σ t)) (v t) ≠ 0 := by
    intro t ht h
    rw [mul_eq_zero] at h
    have hv' := h.resolve_left hε0
    exact det3_ne_zero_of_linearIndependent (hv.2.1 t ht)
      ((mul_eq_zero.1 hv').resolve_left (chartSign_ne_zero o _))
  have hpos : 0 < ε * vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0))
      (v 0) := by
    obtain ⟨c, hc, e⟩ := hv.2.2 false
    rw [show v 0 = c • ((0, 1) : Vec3) by rw [show v 0 = _ from e]; simp, vol_smul_right, ← hε]
    nlinarith [mul_self_pos.2 hε0]
  have hcV := contMDiffOn_bandDir (A := fun _ => g) hA' hq hqm ((1 : ℝ), (0 : ℝ))
  have hcA := contMDiffOn_bandDir (A := fun _ => g) hA' hq hqm ((0 : ℝ), (1 : ℝ))
  have := forall_vol_pos_of_isPreconnected o isPreconnected_Icc hcV.continuousOn
    hcA.continuousOn (C := fun t => (⟨g (t, σ t), ε • v t⟩ : FramedPoint F))
    ((contMDiffOn_combination hv.1 hv.1 (contDiffOn_const (c := ε))
      (contDiffOn_const (c := (0 : ℝ)))).continuousOn.congr fun t _ => by simp)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t ht => by
      show vol o _ _ _ (ε • v t) ≠ 0
      rw [vol_smul_right]; exact hne t ht)
    (left_mem_Icc.2 zero_le_one) (by
      show 0 < vol o _ _ _ (ε • v 0)
      rw [vol_smul_right]; exact hpos)
  intro t ht
  have h := this t ht
  change 0 < vol o _ _ _ (ε • v t) at h
  rwa [vol_smul_right] at h

include o in
/-- Two normals along one line, pointing up at both ends, interpolate linearly. -/
theorem isNormal_interpolate (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Icc 0 1))
    (hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {w w' : ℝ → Vec3}
    (hw : IsNormal g σ w) (hw' : IsNormal g σ w') :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun z : ℝ × ℝ => (⟨g (z.2, σ z.2), (1 - z.1) • w z.2 + z.1 • w' z.2⟩ : FramedPoint F))
        (univ ×ˢ Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsNormal g σ fun t => (1 - u) • w t + u • w' t := by
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => (⟨g (z.2, σ z.2), w z.2⟩ : FramedPoint F)) (univ ×ˢ Icc 0 1) :=
    hw.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  have hpair' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => (⟨g (z.2, σ z.2), w' z.2⟩ : FramedPoint F)) (univ ×ˢ Icc 0 1) :=
    hw'.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => (⟨g (z.2, σ z.2), (1 - z.1) • w z.2 + z.1 • w' z.2⟩ : FramedPoint F))
      (univ ×ˢ Icc 0 1) :=
    contMDiffOn_combination hpair hpair' (contDiffOn_const.sub contDiffOn_fst) contDiffOn_fst
  refine ⟨hsm, fun u hu => ⟨?_, fun t ht => ?_, fun b => ?_⟩⟩
  · exact hsm.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
      fun t ht => ⟨trivial, ht⟩
  · -- the two normals lie on the same side
    set ε := vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1)
    have side : ∀ v, IsNormal g σ v → ∀ t ∈ Icc (0 : ℝ) 1,
        0 < ε * vol o (g (t, σ t)).1 (bandVel g (t, σ t)) (bandAcross g (t, σ t)) (v t) :=
      fun v hv => mul_vol_normal_pos o hg hh hgood hσ hσm hv
    refine linearIndependent_of_vol_ne_zero o (x := (g (t, σ t)).1) ?_
    rw [vol_add_right, vol_smul_right, vol_smul_right]
    intro h
    have e := congrArg (ε * ·) h
    simp only [mul_zero] at e
    rcases hu.1.eq_or_lt with rfl | hu0
    · nlinarith [side w hw t ht]
    · nlinarith [mul_pos hu0 (side w' hw' t ht), mul_nonneg (sub_nonneg.2 hu.2) (side w hw t ht).le]
  · obtain ⟨c, hc, e⟩ := hw.2.2 b
    obtain ⟨c', hc', e'⟩ := hw'.2.2 b
    refine ⟨(1 - u) * c + u * c', ?_, by simp [e, e']⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using hc
    · nlinarith [mul_pos hu0 hc', mul_nonneg (sub_nonneg.2 hu.2) hc.le]

include o in
/-- **A family of good bands with lines of levels has smooth normals**, as soon as one member
has a normal. -/
theorem exists_isNormal_family [T2Space F] [CompactSpace F]
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => A z.1 z.2)
      (univ ×ˢ bandRect))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsRectBand (𝓡∂ 2) (A u))
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ q ∈ bandRect,
      p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (A u p).2 = (A u q).2)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsGood (A u)) {σ : ℝ → ℝ → ℝ}
    (hσ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => σ z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hσm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ u t ∈ Icc (-1 : ℝ) 1)
    {w₀ : ℝ → Vec3} (hw₀ : IsNormal (A 0) (σ 0) w₀) :
    ∃ W : ℝ → ℝ → Vec3, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun z : ℝ × ℝ => (⟨A z.1 (z.2, σ z.1 z.2), W z.1 z.2⟩ : FramedPoint F))
        (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsNormal (A u) (σ u) (W u) := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  set E : Set (ℝ × ℝ) := Icc 0 1 ×ˢ ({0, 1} : Set ℝ)
  have hD : IsClosed D := isClosed_Icc.prod isClosed_Icc
  have hEc : IsClosed E := isClosed_Icc.prod (Set.toFinite _).isClosed
  have hED : E ⊆ D := fun z hz => ⟨hz.1, by rcases hz.2 with h | h <;> rw [h] <;> simp⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ D := ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  set y : ℝ × ℝ → F × ℝ := fun z => A z.1 (z.2, σ z.1 z.2)
  set Vl : ℝ × ℝ → Vec3 := fun z => bandVel (A z.1) (z.2, σ z.1 z.2)
  set Ac : ℝ × ℝ → Vec3 := fun z => bandAcross (A z.1) (z.2, σ z.1 z.2)
  have hmem : ∀ z ∈ D, (z.2, σ z.1 z.2) ∈ bandRect := fun z hz => ⟨hz.2, hσm _ hz.1 _ hz.2⟩
  have hq : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (z.1, z.2, σ z.1 z.2)) D :=
    contDiffOn_fst.prodMk (contDiffOn_snd.prodMk hσ)
  have hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z => (⟨y z, Vl z⟩ : FramedPoint F)) D :=
    contMDiffOn_bandDir hA hq hmem ((1 : ℝ), (0 : ℝ))
  have hAc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z => (⟨y z, Ac z⟩ : FramedPoint F)) D :=
    contMDiffOn_bandDir hA hq hmem ((0 : ℝ), (1 : ℝ))
  have hy : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ y D :=
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hV
  have hlift : ∀ {c : ℝ × ℝ → (Fin N → ℝ) × ℝ}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ)
      𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ c D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun z => liftVec P (y z) (c z)) D := fun hc =>
    (contMDiff_liftVec hP).comp_contMDiffOn (hy.prodMk hc)
  set ε := vol o (y (0, 0)).1 (Vl (0, 0)) (Ac (0, 0)) (0, 1)
  have hε : ε ≠ 0 := vol_end_ne_zero o (hb 0 h00.1) (hh 0 h00.1) (hgood 0 h00.1)
    (hmem _ h00) (.inl rfl)
  -- the upward vector keeps its side along the two ends
  have hend : ∀ z ∈ E, 0 < ε * vol o (y z).1 (Vl z) (Ac z) (0, 1) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have htE : ∀ v ∈ Icc (0 : ℝ) 1, (v, t) ∈ E := fun v hv => ⟨hv, ht⟩
    have hs : ContDiffOn ℝ ∞ (fun v : ℝ => ((v, t) : ℝ × ℝ)) (Icc 0 1) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hm : MapsTo (fun v : ℝ => ((v, t) : ℝ × ℝ)) (Icc 0 1) D := fun v hv => hED (htE v hv)
    have hup : ContinuousOn (fun v => liftVec P (y (v, t)) ((0 : Fin N → ℝ), ε)) (Icc 0 1) :=
      (hlift (c := fun _ => ((0 : Fin N → ℝ), ε)) contMDiffOn_const).continuousOn.comp
        hs.continuousOn hm
    have hvec : ∀ v, (liftVec P (y (v, t)) ((0 : Fin N → ℝ), ε)).vector = ε • ((0, 1) : Vec3) :=
      fun v => Prod.ext ((map_zero (pushVec P _)).trans (smul_zero ε).symm) (mul_one ε).symm
    have h0 : 0 < ε * vol o (y (0, t)).1 (Vl (0, t)) (Ac (0, t)) (0, 1) := by
      have hside := mul_vol_normal_pos o (hb 0 h00.1) (hh 0 h00.1) (hgood 0 h00.1)
        (hσ.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs => ⟨h00.1, hs⟩)
        (hσm 0 h00.1) hw₀ t (hED (htE 0 h00.1)).2
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨c, hc, e⟩ := hw₀.2.2 b
      rw [e, show ((0, c) : Vec3) = c • ((0, 1) : Vec3) by simp, vol_smul_right,
        mul_left_comm] at hside
      exact (pos_iff_pos_of_mul_pos hside).1 hc
    have key := forall_vol_pos_of_isPreconnected o isPreconnected_Icc
      (hV.continuousOn.comp hs.continuousOn hm) (hAc.continuousOn.comp hs.continuousOn hm) hup
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => by
        show vol o _ _ _ (liftVec P (y (v, t)) ((0 : Fin N → ℝ), ε)).vector ≠ 0
        rw [hvec, vol_smul_right]
        exact mul_ne_zero hε (vol_end_ne_zero o (hb v hv) (hh v hv) (hgood v hv)
          (hmem _ (hm hv)) ht))
      h00.1 (by
        show 0 < vol o _ _ _ (liftVec P (y (0, t)) ((0 : Fin N → ℝ), ε)).vector
        rw [hvec, vol_smul_right]
        exact h0) u hu
    change 0 < vol o _ _ _ (liftVec P (y (u, t)) ((0 : Fin N → ℝ), ε)).vector at key
    rwa [hvec, vol_smul_right] at key
  -- the coefficients
  let T : ℝ × ℝ → Set ((Fin N → ℝ) × ℝ) := fun z =>
    {c | z ∈ D → 0 < ε * vol o (y z).1 (Vl z) (Ac z) (liftVec P (y z) c).vector} ∩
      {c | z ∈ E → c.1 = 0 ∧ 0 < c.2}
  have hT : ∀ z, Convex ℝ (T z) := fun z => by
    refine Convex.inter ?_ ?_
    · by_cases h : z ∈ D
      · simpa [h] using convex_setOf_vol_liftVec_pos o P (y z) (Vl z) (Ac z) ε
      · simp [h, convex_univ]
    · by_cases h : z ∈ E
      · simp only [h, forall_const]
        intro c hc c' hc' r r' hr hr' hrr
        refine ⟨by simp [hc.1, hc'.1], ?_⟩
        show 0 < r * c.2 + r' * c'.2
        rcases hr.eq_or_lt with rfl | hr0
        · simp [show r' = 1 by linarith, hc'.2]
        · nlinarith [mul_pos hr0 hc.2, mul_nonneg hr' hc'.2.le]
      · simp [h, convex_univ]
  have hloc : ∀ z, ∃ c, ∀ᶠ z' in 𝓝 z, c ∈ T z' := by
    intro z
    by_cases hz : z ∈ D
    swap
    · refine ⟨0, ?_⟩
      filter_upwards [hD.isOpen_compl.mem_nhds hz] with z' h
      exact ⟨fun h' => absurd h' h, fun h' => absurd (hED h') h⟩
    have hev : ∀ c, 0 < ε * vol o (y z).1 (Vl z) (Ac z) (liftVec P (y z) c).vector →
        ∀ᶠ z' in 𝓝 z, z' ∈ D →
          0 < ε * vol o (y z').1 (Vl z') (Ac z') (liftVec P (y z') c).vector := by
      intro c hc
      have hsm : ∀ z', vol o (y z').1 (Vl z') (Ac z') (liftVec P (y z') (ε • c)).vector =
          ε * vol o (y z').1 (Vl z') (Ac z') (liftVec P (y z') c).vector := fun z' =>
        vol_liftVec_smul o P _ _ _ _ _ _
      have h := eventually_vol_pos o (hV.continuousOn z hz) (hAc.continuousOn z hz)
        ((hlift (c := fun _ => ε • c) contMDiffOn_const).continuousOn z hz)
        (fun _ _ => rfl) (fun _ _ => rfl) ((hsm z).symm ▸ hc)
      filter_upwards [eventually_nhdsWithin_iff.1 h] with z' hz' hmem'
      rw [← hsm]
      exact hz' hmem'
    by_cases hzE : z ∈ E
    · refine ⟨(0, 1), ?_⟩
      have h1 : ∀ z', (liftVec P (y z') ((0 : Fin N → ℝ), (1 : ℝ))).vector = ((0, 1) : Vec3) :=
        fun z' => Prod.ext (map_zero (pushVec P _)) rfl
      filter_upwards [hev (0, 1) ((h1 z).symm ▸ hend z hzE)] with z' hz'
      exact ⟨hz', fun _ => ⟨rfl, one_pos⟩⟩
    · -- an interior point: some combination is transversal to the band
      have hint : (𝓡∂ 2).IsInteriorPoint (y z).1 := by
        refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hbd => hzE ?_
        refine ⟨hz.1, ?_⟩
        simpa using ((hb z.1 hz.1).boundary_iff _ (hmem z hz)).1
          (TangleStack.mem_boundary_prod_real_iff.2 hbd)
      obtain ⟨w, hw⟩ : ∃ w, vol o (y z).1 (Vl z) (Ac z) w ≠ 0 := by
        by_contra hall
        push Not at hall
        have hli := linearIndependent_bandVel_bandAcross (hb z.1 hz.1) (hmem z hz)
        obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank (n := 2) hli
          (show 2 < Module.finrank ℝ Vec3 by simp)
        have h3 : LinearIndependent ℝ ![Vl z, Ac z, w] := by
          have e : Fin.cons w ![Vl z, Ac z] ∘ ![1, 2, 0] = ![Vl z, Ac z, w] := by
            funext i
            fin_cases i <;> rfl
          exact e ▸ hw.comp ![1, 2, 0] (by decide)
        exact det3_ne_zero_of_linearIndependent h3
          ((mul_eq_zero.1 (hall w)).resolve_left (chartSign_ne_zero o _))
      obtain ⟨c, hc⟩ := (hspan (y z).1).1 hint w.1
      have hw' : (liftVec P (y z) (c, w.2)).vector = w := Prod.ext hc rfl
      set a := ε * vol o (y z).1 (Vl z) (Ac z) w with ha
      refine ⟨a • (c, w.2), ?_⟩
      have hpos : 0 < ε * vol o (y z).1 (Vl z) (Ac z) (liftVec P (y z) (a • (c, w.2))).vector := by
        rw [show y z = ((y z).1, (y z).2) from rfl, vol_liftVec_smul]
        show 0 < ε * (a * vol o (y z).1 (Vl z) (Ac z) (liftVec P (y z) (c, w.2)).vector)
        rw [hw', ← mul_left_comm, ← ha]
        exact mul_self_pos.2 (mul_ne_zero hε hw)
      filter_upwards [hev _ hpos, hEc.isOpen_compl.mem_nhds hzE] with z' hz' hE'
      exact ⟨hz', fun h => absurd h hE'⟩
  obtain ⟨c, hc⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) hT hloc
  refine ⟨fun u t => (liftVec P (y (u, t)) (c (u, t))).vector, hlift c.contMDiff.contMDiffOn,
    fun u hu => ⟨?_, fun t ht => ?_, fun b => ?_⟩⟩
  · exact (hlift c.contMDiff.contMDiffOn).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨hu, ht⟩
  · exact linearIndependent_of_vol_ne_zero o
      (right_ne_zero_of_mul ((hc (u, t)).1 ⟨hu, ht⟩).ne')
  · obtain ⟨h1, h2⟩ := (hc (u, endTime b)).2 ⟨hu, by cases b <;> simp [endTime]⟩
    exact ⟨_, h2, Prod.ext (by
      show pushVec P _ (c (u, endTime b)).1 = 0
      rw [h1, map_zero]) rfl⟩

end Skein.MarkedBridge
