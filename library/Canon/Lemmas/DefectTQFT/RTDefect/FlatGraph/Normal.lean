/-
Positive normal fields along a part of a surface in space.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.RankOneCompletion

/-!
# Normal fields of a surface in space

Along a closed set on which a map of an oriented surface to space is immersive there is a smooth
positive normal field, and the surface is widened along it.

## Main definitions

* `FieldTheoryResults.RTDefect.FlatGraph.widened`

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_normal`
-/

open Set Filter Topology Module Function
open DefectTQFT.RTDefect (lineOrientation)
open RibbonGraphB (spaceOrientation)
open Manifold (normalExtension CarriesOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect.FlatGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {f n : M → ℝ × ℝ × ℝ}

/-- The map of the thickened surface that widens `f` along the field `n`. -/
def widened (f n : M → ℝ × ℝ × ℝ) (z : M × ℝ) : ℝ × ℝ × ℝ :=
  f z.1 + z.2 • n z.1

omit [IsManifold (𝓡 2) ∞ M] in
/-- It is smooth. -/
theorem contMDiff_widened (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (widened f n) :=
  (hf.comp contMDiff_fst).add (contMDiff_snd.smul (hn.comp contMDiff_fst))

omit [IsManifold (𝓡 2) ∞ M] in
/-- Its differential along the surface. -/
theorem hasMFDerivAt_widened (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n) (x : M) :
    HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (x, 0)
      (normalExtension (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) f x) (n x) :
        EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ) := by
  have h1 := (hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.comp (x, (0 : ℝ))
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (x, (0 : ℝ)))
  have h2 := (hn.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.comp (x, (0 : ℝ))
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (x, (0 : ℝ)))
  have h3 := hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (x, (0 : ℝ))
  have e := extChartAt_to_inv (I := (𝓡 2).prod 𝓘(ℝ)) (x, (0 : ℝ))
  have h4 := h3.2.smul h2.2
  have e1 : writtenInExtChartAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (x, (0 : ℝ)) Prod.snd
      (extChartAt ((𝓡 2).prod 𝓘(ℝ)) (x, (0 : ℝ)) (x, 0)) = 0 := congrArg Prod.snd e
  have e2 : writtenInExtChartAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (x, (0 : ℝ)) (n ∘ Prod.fst)
      (extChartAt ((𝓡 2).prod 𝓘(ℝ)) (x, (0 : ℝ)) (x, 0)) = n x := congrArg (n ∘ Prod.fst) e
  rw [e1, e2] at h4
  refine ⟨h1.1.add (h3.1.smul h2.1), (h1.2.add h4).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)⟩
  have h5 : ∀ a b c : ℝ × ℝ × ℝ, a + ((0 : ℝ) • b + c) = a + c := fun a b c => by
    rw [zero_smul, zero_add]
  exact h5 _ _ _

/-- The orientation of the thickened surface. -/
abbrev thickOrientation (o : Manifold.Orientation (𝓡 2) M) :
    Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ)) (M × ℝ) :=
  o.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)

/-- The standard orientation of space. -/
abbrev spaceOr : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation

/-- **Normal fields.** -/
theorem exists_normal [T2Space M] [SigmaCompactSpace M] (o : Manifold.Orientation (𝓡 2) M)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) {K : Set M} (hK : IsClosed K)
    (hi : ∀ x ∈ K, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) f x)) :
    ∃ n : M → ℝ × ℝ × ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n ∧
      ∀ x ∈ K, (thickOrientation o).PreservesAt spaceOr (widened f n) (x, 0) := by
  let L : M → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ := fun x =>
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) f x
  let w : M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) := fun x => (thickOrientation o).toFun (x, 0)
  let P : M → Set (ℝ × ℝ × ℝ) := fun x => {v | x ∈ K →
    CarriesOrientation (w x) spaceOrientation (normalExtension (L x) v)}
  have key : ∀ {n : M → ℝ × ℝ × ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n → ∀ x ∈ K,
      (n x ∈ P x ↔ (thickOrientation o).PreservesAt spaceOr (widened f n) (x, 0)) := by
    intro n hn x hx
    change (x ∈ K → _) ↔ CarriesOrientation (w x) spaceOrientation
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (x, 0))
    rw [(hasMFDerivAt_widened hf hn x).mfderiv]
    exact ⟨fun h => h hx, fun h _ => h⟩
  have hconv : ∀ x, Convex ℝ (P x) := fun x => by
    by_cases hx : x ∈ K
    · rw [show P x = {v | CarriesOrientation (w x) spaceOrientation (normalExtension (L x) v)} from
        Set.ext fun v => ⟨fun h => h hx, fun h _ => h⟩]
      exact Manifold.convex_setOf_carriesOrientation_smulRight
    · rw [show P x = univ from eq_univ_of_forall fun v h => (hx h).elim]
      exact convex_univ
  have hloc : ∀ x, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ P y := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨c, hc⟩ := Manifold.exists_carriesOrientation_smulRight_of_ker
        (w := w x) (w' := spaceOrientation)
        (L := (L x).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))
        (φ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (by simp)
        (e := (0, 1)) (by simp) (map_zero (L x))
        fun v hv hv' => Prod.ext (hi x hx (hv'.trans (map_zero _).symm)) hv
      refine ⟨c, ?_⟩
      have h1 := (key (n := fun _ => c) contMDiff_const x hx).1 fun _ => hc
      have h2 := Manifold.Orientation.eventually_carriesOrientation_mfderiv
        (((contMDiff_widened hf contMDiff_const).of_le (by simp)).contMDiffAt) h1
      have h3 : Tendsto (fun y : M => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
        (Continuous.prodMk_left (0 : ℝ)).tendsto x
      filter_upwards [h3.eventually h2] with y hy hyK
      exact (key (n := fun _ => c) contMDiff_const y hyK).2 hy hyK
    · exact ⟨0, by filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy h using (hy h).elim⟩
  obtain ⟨n, hn⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) (𝓡 2) hconv hloc
  exact ⟨n, n.contMDiff, fun x hx => (key n.contMDiff x hx).1 (hn x)⟩

end FieldTheoryResults.RTDefect.FlatGraph
