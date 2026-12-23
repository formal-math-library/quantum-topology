import Canon.CobordismGeneral.FramedFunctions.Proofs.ImplicitGraph
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Composites of maps smooth along fibres

By the formula of Faà di Bruno the iterated derivatives of a composite are polynomials in those of
the two maps, so composites of maps smooth along fibres are smooth along fibres, also within
subsets such as half-spaces.

## Main results

* `FurtherTheorems.TopologicalCobordism.isSmoothAlongFibres_comp`: composites.
* `FurtherTheorems.TopologicalCobordism.isSmoothAlongFibres_pair`: pairs.
* `FurtherTheorems.TopologicalCobordism.continuousOn_iteratedFDerivWithin_comp`: derivatives of
  composites with a smooth map on a set.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace FurtherTheorems.TopologicalCobordism

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]

/-- Smoothness along fibres on a smaller set. -/
theorem isSmoothAlongFibres_mono {f : E × P → F} {U V : Set (E × P)} (h : IsSmoothAlongFibres f U)
    (hV : V ⊆ U) : IsSmoothAlongFibres f V :=
  ⟨fun q hq ↦ h.1 q (hV hq), fun i ↦ (h.2 i).mono hV⟩

/-- Maps smooth along fibres are continuous. -/
theorem continuousOn_of_isSmoothAlongFibres {f : E × P → F} {U : Set (E × P)}
    (h : IsSmoothAlongFibres f U) : ContinuousOn f U :=
  ((continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn (h.2 0)).congr fun q _ ↦ by simp

/-- The Taylor coefficients of a composite depend continuously on those of the two maps. -/
theorem continuousOn_taylorComp {X : Type*} [TopologicalSpace X] {s : Set X}
    {q : X → FormalMultilinearSeries ℝ F G} {p : X → FormalMultilinearSeries ℝ E F}
    (hq : ∀ i, ContinuousOn (fun x ↦ q x i) s) (hp : ∀ i, ContinuousOn (fun x ↦ p x i) s) (n : ℕ) :
    ContinuousOn (fun x ↦ (q x).taylorComp (p x) n) s := by
  refine continuousOn_finsetSum _ fun c _ ↦ ?_
  have h : ContinuousOn (fun x ↦ fun m ↦ p x (c.partSize m)) s :=
    continuousOn_pi.2 fun m ↦ hp _
  exact ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn (hq _)).eval h

/-- Composites of maps smooth along fibres are smooth along fibres. -/
theorem isSmoothAlongFibres_comp {f : F × P → G} {g : E × P → F} {V : Set (F × P)}
    {U : Set (E × P)} (hf : IsSmoothAlongFibres f V) (hg : IsSmoothAlongFibres g U)
    (h : MapsTo (fun q ↦ (g q, q.2)) U V) : IsSmoothAlongFibres (fun q ↦ f (g q, q.2)) U := by
  have hc := continuousOn_of_isSmoothAlongFibres hg
  refine ⟨fun q hq ↦ ContDiffAt.comp (g := fun e ↦ f (e, q.2)) q.1 (hf.1 _ (h hq)) (hg.1 q hq),
    fun i ↦ ?_⟩
  refine (continuousOn_taylorComp
    (q := fun q : E × P ↦ ftaylorSeries ℝ (fun e ↦ f (e, q.2)) (g q))
    (p := fun q : E × P ↦ ftaylorSeries ℝ (fun e ↦ g (e, q.2)) q.1)
    (fun j ↦ (hf.2 j).comp (hc.prodMk continuous_snd.continuousOn) h)
    (fun j ↦ hg.2 j) i).congr fun q hq ↦ ?_
  exact iteratedFDeriv_comp (f := fun e ↦ g (e, q.2)) (g := fun e ↦ f (e, q.2)) (hf.1 _ (h hq))
    (hg.1 q hq) (mod_cast le_top)

/-- Pairs of maps smooth along fibres are smooth along fibres. -/
theorem isSmoothAlongFibres_pair {f : E × P → F} {g : E × P → G} {U : Set (E × P)}
    (hf : IsSmoothAlongFibres f U) (hg : IsSmoothAlongFibres g U) :
    IsSmoothAlongFibres (fun q ↦ (f q, g q)) U := by
  refine ⟨fun q hq ↦ (hf.1 q hq).prodMk (hg.1 q hq), fun i ↦ ?_⟩
  refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i ↦ E) F G).continuous.comp_continuousOn
    ((hf.2 i).prodMk (hg.2 i))).congr fun q hq ↦ ?_
  exact iteratedFDeriv_prodMk (hf.1 q hq) (hg.1 q hq) (mod_cast le_top)

/-- A smooth map on an open set of points is smooth along fibres. -/
theorem isSmoothAlongFibres_of_contDiffOn {g : E → F} {A : Set E} (hA : IsOpen A)
    (hg : ContDiffOn ℝ ∞ g A) : IsSmoothAlongFibres (fun q : E × P ↦ g q.1) (Prod.fst ⁻¹' A) :=
  ⟨fun _ hq ↦ hg.contDiffAt (hA.mem_nhds hq), fun i ↦ ((hg.continuousOn_iteratedFDerivWithin
    (m := i) (mod_cast le_top) hA.uniqueDiffOn).congr fun _ hx ↦
      (iteratedFDerivWithin_of_isOpen i hA hx).symm).comp continuous_fst.continuousOn fun _ h ↦ h⟩

/-- The point is smooth along fibres. -/
theorem isSmoothAlongFibres_fst (U : Set (E × P)) : IsSmoothAlongFibres (fun q ↦ q.1) U :=
  isSmoothAlongFibres_mono (isSmoothAlongFibres_of_contDiffOn isOpen_univ contDiffOn_id)
    fun _ _ ↦ trivial

/-- The derivatives, within a set, of the composite of a smooth map on the set and of a map smooth
along fibres are continuous in the point and the parameter. -/
theorem continuousOn_iteratedFDerivWithin_comp {f : F × P → G} {V : Set (F × P)}
    (hf : IsSmoothAlongFibres f V) {g : E → F} {A : Set E} (hA : UniqueDiffOn ℝ A)
    (hg : ContDiffOn ℝ ∞ g A) {B : Set (E × P)} (hB : ∀ q ∈ B, q.1 ∈ A ∧ (g q.1, q.2) ∈ V) (i : ℕ) :
    ContinuousOn (fun q : E × P ↦ iteratedFDerivWithin ℝ i (fun e ↦ f (g e, q.2)) A q.1) B := by
  have hB₁ : MapsTo Prod.fst B A := fun q hq ↦ (hB q hq).1
  refine (continuousOn_taylorComp
    (q := fun q : E × P ↦ ftaylorSeriesWithin ℝ (fun e ↦ f (e, q.2)) univ (g q.1))
    (p := fun q : E × P ↦ ftaylorSeriesWithin ℝ g A q.1) (fun j ↦ ?_) (fun j ↦ ?_) i).congr
      fun q hq ↦ ?_
  · simp only [ftaylorSeriesWithin_univ]
    exact (hf.2 j).comp ((hg.continuousOn.comp continuous_fst.continuousOn hB₁).prodMk
      continuous_snd.continuousOn) fun q hq ↦ (hB q hq).2
  · exact (hg.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hA).comp
      continuous_fst.continuousOn hB₁
  · exact iteratedFDerivWithin_comp (f := g) (g := fun e ↦ f (e, q.2)) (t := univ)
      (hf.1 _ (hB q hq).2).contDiffWithinAt (hg q.1 (hB q hq).1) uniqueDiffOn_univ hA (hB q hq).1
      (mapsTo_univ _ _) (mod_cast le_top)

end FurtherTheorems.TopologicalCobordism
