import Canon.CyclicExpansion.Proofs.Existence.ChartArcs
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.TQFT.Circle

/-!
# The windows of a crossing over a chart of the surface

Space is brought into the product of a chart with the circle in two ways: seen from the circle
direction, with the coordinates turned by an eighth and scaled by `1 / 8`, for a crossing over the
chart; seen from the side, sheared, for the crossing of two tilted strands. The first window is
positive when the chart preserves orientations.

## Main results

* `Canon.Saddle.tangentMap_crossWindow`, `Canon.Saddle.tangentMap_sideWindow`: the images of the
  vertical vector over the cube.
* `Canon.Saddle.isPositiveEmbedding_crossWindow`.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon.Saddle

/-- The coordinates of the chart and the angle of the point `p` of the window seen from the
circle direction. -/
def crossFrame (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  (((p 0 - p 1) / 8, (p 0 + p 1) / 8), p 2 / 16)

/-- The coordinates of the chart and the angle of the point `p` of the window seen from the
side. -/
def sideFrame (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((-(p 2 + p 0 ^ 2 - p 1 ^ 2) / 64, (p 0 + p 1) / 8), (p 0 - p 1) / 16)

theorem contDiff_crossFrame : ContDiff ℝ ∞ crossFrame := by
  unfold crossFrame
  fun_prop

theorem contDiff_sideFrame : ContDiff ℝ ∞ sideFrame := by
  unfold sideFrame
  fun_prop

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

/-- Space in the product of the chart with the circle, through a frame. -/
def window (w : ℝ × ℝ → X) (G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) → X × Circle :=
  turn w ∘ G ∘ Skein.boxMap 1 1

/-- The window of the crossing. -/
abbrev crossWindow (w : ℝ × ℝ → X) : EuclideanSpace ℝ (Fin 3) → X × Circle := window w crossFrame

/-- The window of the tilted strands. -/
abbrev sideWindow (w : ℝ × ℝ → X) : EuclideanSpace ℝ (Fin 3) → X × Circle := window w sideFrame

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem window_apply {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.modelBox) :
    window w G p = turn w (G p) := by
  rw [window, comp_apply, comp_apply, Skein.boxMap_of_mem hp]
  refine congrArg (turn w ∘ G) ?_
  ext i; fin_cases i <;> simp

theorem abs_boxMap_lt_three (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |Skein.boxMap 1 1 p i| < 3 := by
  obtain ⟨a, b, c⟩ := Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero p
  rw [abs_one, mul_one] at a b c
  fin_cases i
  exacts [a, b, c]

theorem injective_fderiv_of_leftInverse {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ}
    (hG : ContDiff ℝ ∞ G) {H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (hH : ContDiff ℝ ∞ H)
    (h : ∀ p, H (G p) = p) (p : EuclideanSpace ℝ (Fin 3)) : Injective (fderiv ℝ G p) := by
  refine Injective.of_comp (f := fderiv ℝ H (G p)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp p (hH.differentiable (by simp) _)
    (hG.differentiable (by simp) _), show H ∘ G = id from funext h, fderiv_id]
  exact injective_id

/-- The point of space with the given coordinates in the window of the crossing. -/
def crossInverse (z : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * (z.1.1 + z.1.2), 4 * (z.1.2 - z.1.1), 16 * z.2]

/-- The point of space with the given coordinates in the window seen from the side. -/
def sideInverse (z : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * z.1.2 + 8 * z.2, 4 * z.1.2 - 8 * z.2, -64 * (z.1.1 + 2 * z.1.2 * z.2)]

theorem crossInverse_crossFrame (p : EuclideanSpace ℝ (Fin 3)) :
    crossInverse (crossFrame p) = p := by
  ext i; fin_cases i <;> simp [crossInverse, crossFrame] <;> ring

theorem sideInverse_sideFrame (p : EuclideanSpace ℝ (Fin 3)) : sideInverse (sideFrame p) = p := by
  ext i; fin_cases i <;> simp [sideInverse, sideFrame] <;> ring

theorem injective_crossFrame : Injective crossFrame :=
  LeftInverse.injective crossInverse_crossFrame

theorem injective_sideFrame : Injective sideFrame := LeftInverse.injective sideInverse_sideFrame

theorem injective_fderiv_crossFrame (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ crossFrame p) :=
  injective_fderiv_of_leftInverse contDiff_crossFrame (H := crossInverse)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [crossInverse] <;> fun_prop)
    crossInverse_crossFrame p

theorem injective_fderiv_sideFrame (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ sideFrame p) :=
  injective_fderiv_of_leftInverse contDiff_sideFrame (H := sideInverse)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [sideInverse] <;> fun_prop)
    sideInverse_sideFrame p

theorem abs_crossFrame_lt (p : EuclideanSpace ℝ (Fin 3)) :
    |(crossFrame (Skein.boxMap 1 1 p)).2| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_boxMap_lt_three p 2)
  rw [crossFrame, abs_lt]
  constructor <;> linarith

theorem abs_sideFrame_lt (p : EuclideanSpace ℝ (Fin 3)) :
    |(sideFrame (Skein.boxMap 1 1 p)).2| < 1 / 2 := by
  obtain ⟨h0, h0'⟩ := abs_lt.1 (abs_boxMap_lt_three p 0)
  obtain ⟨h1, h1'⟩ := abs_lt.1 (abs_boxMap_lt_three p 1)
  rw [sideFrame, abs_lt]
  constructor <;> linarith

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem injective_window (hw : Injective w) {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ}
    (hG : Injective G) (hb : ∀ p, |(G (Skein.boxMap 1 1 p)).2| < 1 / 2) :
    Injective (window w G) := fun p q e => by
  obtain ⟨h1, k, hk⟩ := (turn_eq_turn_iff hw (q := (G (Skein.boxMap 1 1 p)).1)
    (θ := (G (Skein.boxMap 1 1 p)).2)).1 e
  obtain ⟨a, a'⟩ := abs_lt.1 (hb p)
  obtain ⟨c, c'⟩ := abs_lt.1 (hb q)
  obtain rfl : k = 0 := by
    have h3 : (k : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < k := by linarith
    norm_cast at h3 h4
    omega
  exact Skein.injective_boxMap one_ne_zero one_ne_zero
    (hG (Prod.ext h1 (by simpa using hk)))

section

variable [IsManifold (𝓡 2) ∞ X] (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
include hws

omit [IsManifold (𝓡 2) ∞ X] in
theorem contMDiff_window {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ} (hG : ContDiff ℝ ∞ G) :
    ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ (window w G) :=
  (contMDiff_turn hws).comp (hG.comp (Skein.contDiff_boxMap 1 1)).contMDiff

omit [IsManifold (𝓡 2) ∞ X] in
theorem bijective_mfderiv_window (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
    {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ} (hG : ContDiff ℝ ∞ G)
    (hGi : ∀ p, Injective (fderiv ℝ G p)) (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) (window w G) p) := by
  have hF : ContDiff ℝ ∞ (G ∘ Skein.boxMap 1 1) := hG.comp (Skein.contDiff_boxMap 1 1)
  have hturn : ∀ z, Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) z) := by
    intro z
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' := (mfderiv_turn_apply hws z v).symm.trans hv
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (hwi z.1) _ (congrArg Prod.fst hv'))
      ((smul_eq_zero.1 (congrArg Prod.snd hv')).resolve_right (circlePush_snd_ne_zero _))
  have hinj : Injective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 1)) (window w G) p) := by
    rw [window, mfderiv_comp p ((contMDiff_turn hws).mdifferentiableAt (by simp))
      (hF.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      fderiv_comp p (hG.differentiable (by simp) _)
        ((Skein.contDiff_boxMap 1 1).differentiable (by simp) p)]
    exact (hturn _).comp ((hGi _).comp (Skein.bijective_fderiv_boxMap one_ne_zero one_ne_zero p).1)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (differential (𝓡 3) ((𝓡 2).prod (𝓡 1)) (window w G) p).toLinearMap)).1 hinj⟩

omit [IsManifold (𝓡 2) ∞ X] in
theorem isOpenEmbedding_window (hw : Injective w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
    {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ} (hG : ContDiff ℝ ∞ G) (hGinj : Injective G)
    (hb : ∀ p, |(G (Skein.boxMap 1 1 p)).2| < 1 / 2) (hGi : ∀ p, Injective (fderiv ℝ G p)) :
    IsOpenEmbedding (window w G) :=
  .of_continuous_injective_isOpenMap (contMDiff_window hws hG).continuous
    (injective_window hw hGinj hb) (isOpenMap_of_bijective_mfderiv
      ((contMDiff_window hws hG).of_le (by simp)) (bijective_mfderiv_window hws hwi hG hGi))

omit [IsManifold (𝓡 2) ∞ X] in
/-- Over the cube a window carries the vertical vector to the constant derivative along it. -/
theorem tangentMap_window {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ} (hG : ContDiff ℝ ∞ G)
    {c : (ℝ × ℝ) × ℝ} (hline : ∀ p (t : ℝ), G (p + t • Skein.vertical) = G p + t • c)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.modelBox) :
    tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) (window w G) ⟨p, Skein.vertical⟩ =
      chartPoint w (G p).1 (G p).2 c.1 c.2 := by
  have hG' : G ∘ Skein.boxMap 1 1 =ᶠ[𝓝 p] G := by
    filter_upwards [Skein.isOpen_modelBox.mem_nhds hp] with q hq
    rw [comp_apply, Skein.boxMap_of_mem hq]
    refine congrArg G ?_
    ext i; fin_cases i <;> simp
  have hd : fderiv ℝ (G ∘ Skein.boxMap 1 1) p Skein.vertical = c := by
    rw [hG'.fderiv_eq]
    have hl : HasDerivAt (fun t : ℝ => p + t • Skein.vertical) Skein.vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add p
    have h := (hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    refine h.unique ?_
    have e : G ∘ (fun t : ℝ => p + t • Skein.vertical) = fun t => G p + t • c := funext (hline p)
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (G p)
  change tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) (turn w ∘ (G ∘ Skein.boxMap 1 1)) _ = _
  rw [tangentMap_turn hws ((hG.comp (Skein.contDiff_boxMap 1 1)).differentiable (by simp) p), hd,
    show (G ∘ Skein.boxMap 1 1) p = G p from hG'.eq_of_nhds]

omit [IsManifold (𝓡 2) ∞ X] in
theorem tangentMap_crossWindow {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.modelBox) :
    tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) (crossWindow w) ⟨p, Skein.vertical⟩ =
      chartPoint w (crossFrame p).1 (crossFrame p).2 0 (1 / 16) := by
  refine tangentMap_window hws contDiff_crossFrame (c := ((0, 0), 1 / 16)) (fun q t => ?_) hp
  simp [crossFrame, Skein.vertical]
  ring

omit [IsManifold (𝓡 2) ∞ X] in
theorem tangentMap_sideWindow {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.modelBox) :
    tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) (sideWindow w) ⟨p, Skein.vertical⟩ =
      chartPoint w (sideFrame p).1 (sideFrame p).2 (-1 / 64, 0) 0 := by
  refine tangentMap_window hws contDiff_sideFrame (c := ((-1 / 64, 0), 0)) (fun q t => ?_) hp
  simp [sideFrame, Skein.vertical]
  ring

end

/-- The window of the crossing is positive when the chart preserves the orientations. -/
theorem isPositiveEmbedding_crossWindow [IsManifold (𝓡 2) ∞ X]
    {o : ManifoldOrientation (𝓡 2) X} (hw : Injective w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w) :
    Skein.IsPositiveEmbedding (o.prod TQFT.circleOrientation) (crossWindow w) := by
  have hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p) := fun p => hwp.injective_mfderiv p
  have hsm := contMDiff_window hws contDiff_crossFrame
  have hb := bijective_mfderiv_window hws hwi contDiff_crossFrame injective_fderiv_crossFrame
  -- the frame with the angle in radians, a linear map with positive determinant
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun p => (((p 0 - p 1) / 8, (p 0 + p 1) / 8), 2 * π * (p 2 / 16))
      map_add' := fun p q => by simp only [PiLp.add_apply]; ext <;> simp <;> ring
      map_smul' := fun a p => by simp only [PiLp.smul_apply]; ext <;> simp <;> ring }
  let D : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun z => !₂[4 * (z.1.1 + z.1.2), 4 * (z.1.2 - z.1.1), 8 / π * z.2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a b => by ext i; fin_cases i <;> simp <;> ring }
  have hGD : ∀ z, G (D z) = z := fun z => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [G, D] <;> field_simp <;> ring
  have hG : PreservesOrientation G.toLinearMap (euclideanOrientation 3)
      (prodOrientation Skein.Torus.planeOrientation realOrientation) := by
    have hDG : ∀ p, D (G p) = p := fun p => by
      ext i; fin_cases i <;> simp [G, D] <;> field_simp <;> ring
    refine (Skein.Torus.preservesOrientation_of_det D ?_).symm hDG
    simp [D, Matrix.det_fin_three]
    positivity
  let P : (ℝ × ℝ) × ℝ → X × Circle := Prod.map w Circle.exp
  have hPo : IsOrientationPreserving (Skein.Torus.planeManifoldOrientation.prod
      ManifoldOrientation.real) (o.prod TQFT.circleOrientation) P :=
    hwp.prodMap TQFT.isOrientationPreserving_circleExp (hws.mdifferentiable (by simp))
      ((contMDiff_circleExp (m := (∞ : ℕ∞ω))).mdifferentiable (by simp))
  have hPd : ∀ z, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) P z := fun z =>
    (hws.prodMap (contMDiff_circleExp (m := (∞ : ℕ∞ω)))).mdifferentiableAt (by simp)
  have hGd : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ G := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact G.contDiff.contMDiff
  have hBd := (Skein.contDiff_boxMap 1 1).contMDiff.mdifferentiable (by simp)
  have hz : Skein.boxMap 1 1 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [Skein.boxMap_of_mem (by simp [Skein.modelBox])]; ext i; fin_cases i <;> simp
  have h0 : PreservesOrientationAt (standardOrientation 3) (o.prod TQFT.circleOrientation)
      (crossWindow w) 0 := by
    rw [show crossWindow w = P ∘ G ∘ Skein.boxMap 1 1 from rfl]
    refine PreservesOrientationAt.comp (o' := Skein.Torus.planeManifoldOrientation.prod
      ManifoldOrientation.real) (hPo _) ?_ (hPd _) ((hGd.mdifferentiableAt (by simp)).comp _
        (hBd 0))
    refine PreservesOrientationAt.comp (o' := standardOrientation 3) ?_
      (Skein.preservesOrientationAt_boxMap one_ne_zero one_pos) (hGd.mdifferentiableAt (by simp))
      (hBd 0)
    change PreservesOrientation (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) G
      (Skein.boxMap 1 1 0)).toLinearMap (euclideanOrientation 3)
        (prodOrientation Skein.Torus.planeOrientation realOrientation)
    rw [show differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) G (Skein.boxMap 1 1 0) = G by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact G.fderiv]
    exact hG
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm
    (injective_window hw injective_crossFrame abs_crossFrame_lt) fun p => ?_
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hsm y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) h0 (mem_univ p)

end Canon.Saddle

end
