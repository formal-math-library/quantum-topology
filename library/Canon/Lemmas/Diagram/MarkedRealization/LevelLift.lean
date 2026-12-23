/-
The projection of an `I`-bundle is a submersion at interior points.
-/
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# The projection of an `I`-bundle is a submersion

Let `T` be a smooth local trivialisation of a bundle of intervals `p : M → F`.  The fibre over a
point `y` of the base set of `T` is read by `T` as the unit interval, and the open unit interval
is the line of heights through `Skein.Fibred.heightLevel`.  The point over `y` at the height
`z` is `Skein.Fibred.levelLift T y z`; it depends smoothly on `(y, z)` and lies over `y`, and
every interior point of the total space over the base set is such a point.  So through every
interior point there is a smooth local section of `p`, and the differential of `p` is onto there
(`Skein.Fibred.surjective_mfderiv_proj_of_trivialization`).
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F}

/-- The point of the total space over the point `y` of the base at the height `z`, read in the
local trivialisation `T` of a bundle of intervals: the level of the fibre is
`Skein.Fibred.heightLevel z`.  Outside the base set of `T` the value has no meaning. -/
def levelLift (T : Trivialization unitInterval p) (y : F) (z : ℝ) : M :=
  T.toOpenPartialHomeomorph.symm (y, heightLevel z)

/-- A pair of a point of the base set and a level lies in the target of the trivialisation. -/
theorem mk_heightLevel_mem_target (T : Trivialization unitInterval p) {y : F}
    (hy : y ∈ T.baseSet) (z : ℝ) : (y, heightLevel z) ∈ T.target :=
  T.mem_target.2 hy

/-- The lift of a point of the base set lies over that point. -/
theorem proj_levelLift (T : Trivialization unitInterval p) {y : F} (hy : y ∈ T.baseSet) (z : ℝ) :
    p (levelLift T y z) = y :=
  T.proj_symm_apply (mk_heightLevel_mem_target T hy z)

/-- The lift of a map into the base set to heights given by a function is smooth at a point
where the map and the heights are smooth. -/
theorem contMDiffAt_levelLift {T : Trivialization unitInterval p}
    (hTs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target)
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {f : P → F} {h : P → ℝ} {x : P}
    (hf : ContMDiffAt IP J ∞ f x) (hh : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ h x)
    (hx : f x ∈ T.baseSet) :
    ContMDiffAt IP I ∞ (fun x => levelLift T (f x) (h x)) x := by
  have h1 : ContMDiffAt IP (J.prod (𝓡∂ 1)) ∞ (fun x => (f x, heightLevel (h x))) x :=
    hf.prodMk (contMDiff_heightLevel.contMDiffAt.comp x hh)
  have h2 : ContMDiffAt (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm
      (f x, heightLevel (h x)) :=
    hTs.contMDiffAt (T.open_target.mem_nhds (mk_heightLevel_mem_target T hx _))
  exact h2.comp x h1

/-- Every interior point of the total space over the base set is the lift of its projection to
its height. -/
theorem levelLift_levelHeight {T : Trivialization unitInterval p}
    (hT : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ T T.source)
    (hTs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target) {x : M}
    (hx : x ∈ T.source) (hxi : I.IsInteriorPoint x) :
    levelLift T (p x) (levelHeight (T x).2) = x := by
  have hlev := ((isInteriorPoint_iff_of_trivialization hT hTs hx).1 hxi).2
  unfold levelLift
  rw [heightLevel_levelHeight hlev]
  have h1 : (p x, (T x).2) = T x := by
    rw [← T.coe_fst hx]
  rw [h1]
  exact T.toOpenPartialHomeomorph.left_inv hx

/-- The projection of a smooth bundle of intervals is a submersion at the interior points: its
differential is surjective there. -/
theorem surjective_mfderiv_proj_of_trivialization {T : Trivialization unitInterval p}
    (hT : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ T T.source)
    (hTs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target) {x : M}
    (hx : x ∈ T.source) (hxi : I.IsInteriorPoint x) :
    Function.Surjective (mfderiv I J p x) := by
  have hb : p x ∈ T.baseSet := T.mem_source.1 hx
  set σ : F → M := fun y => levelLift T y (levelHeight (T x).2) with hσ
  have hσx : σ (p x) = x := levelLift_levelHeight hT hTs hx hxi
  have hσsm : ContMDiffAt J I ∞ σ (p x) :=
    contMDiffAt_levelLift hTs contMDiffAt_id contMDiffAt_const hb
  have hpsm : ContMDiffAt I J ∞ p x := by
    have h1 : ContMDiffAt I (J.prod (𝓡∂ 1)) ∞ T x :=
      (hT x hx).contMDiffAt (T.open_source.mem_nhds hx)
    have h2 : ContMDiffAt I J ∞ (fun y => (T y).1) x := contMDiffAt_fst.comp x h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [T.open_source.mem_nhds hx] with y hy
    exact (T.coe_fst hy).symm
  have hpd : MDifferentiableAt I J p (σ (p x)) := by
    rw [hσx]
    exact hpsm.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (p x) hpd (hσsm.mdifferentiableAt (by simp))
  have hid : p ∘ σ =ᶠ[𝓝 (p x)] id := by
    filter_upwards [T.open_baseSet.mem_nhds hb] with y hy
    exact proj_levelLift T hy _
  rw [hid.mfderiv_eq, mfderiv_id, hσx] at hcomp
  intro w
  exact ⟨mfderiv J I σ (p x) w, (DFunLike.congr_fun hcomp w).symm⟩

end Skein.Fibred
