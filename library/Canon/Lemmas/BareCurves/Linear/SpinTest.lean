/-
The loops of frames on which a spin structure is trivial.
-/
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.TorusDiagonal
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameRotationMap

/-!
# Spin structures as tests of frames

A spin structure on a connected oriented threefold gives each loop of frames a value in `{1, -1}`.
The loops with value one pass the test `BareCurves.IsSpinTest`: the value depends on the homotopy
class only, it is multiplicative for a loop run several times, and when the plane of two vectors of
the frames is turned `k` times along the loop, the value is multiplied by `(-1) ^ k`.

## Main result

* `BareCurves.isSpinTest_spinStructure`
-/

open Manifold Module
open scoped ContDiff

namespace Manifold.SpinStructureB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M} {p₀ : OrientedFrameBundle o}

/-- Along a loop of frames the plane of two vectors is turned `k` times: the value of a spin
structure is multiplied by `(-1) ^ k`. -/
theorem apply_eq_of_turn (s : SpinStructureB o p₀) (i j : Fin (finrank ℝ E)) (h : i ≠ j) (k : ℤ)
    {c c' : C(Circle, OrientedFrameBundle o)}
    (hc : ∀ z, c' z = OrientedFrameBundle.rotationLoop (c z) i j h (z ^ k))
    {g g' : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g c) (hg' : FundamentalGroup.RepresentsLoop g' c') :
    s.1 g' = s.1 g * (-1) ^ k := by
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    { nonempty := ⟨p₀⟩, joined := OrientedFrameBundle.joined }
  let T : C(Circle × Circle, OrientedFrameBundle o) :=
    (OrientedFrameBundle.rotationMap i j h).comp
      ⟨fun x => (x.2 ^ k, c x.1), (continuous_snd.zpow k).prodMk (c.continuous.comp continuous_fst)⟩
  obtain ⟨r, hr⟩ := FundamentalGroup.exists_representsLoop p₀
    (OrientedFrameBundle.rotationLoop (c 1) i j h)
  have e1 : T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩ = c := by
    ext1 z
    change OrientedFrameBundle.rotationMap i j h (1 ^ k, c z) = c z
    rw [one_zpow, OrientedFrameBundle.rotationMap_one]
  have e2 : T.comp ⟨fun z : Circle => (z, z), by fun_prop⟩ = c' := by
    ext1 z
    exact (hc z).symm
  rw [FundamentalGroup.RepresentsLoop.map_torus_diagonal s.1 T (g₁ := g) (g₂ := r ^ k) (g₃ := g')
    (by rwa [e1]) (FundamentalGroup.representsLoop_zpow hr k) (by rwa [e2]), map_zpow,
    s.2 _ i j h r hr]

end Manifold.SpinStructureB

namespace BareCurves

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The loops of frames on which a spin structure is trivial pass the test of frames. -/
theorem isSpinTest_spinStructure [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    (s : SpinStructureB o p₀) : IsSpinTest fun c : C(Circle, OrientedFrameBundle o) =>
      ∀ g : FundamentalGroup (OrientedFrameBundle o) p₀,
        FundamentalGroup.RepresentsLoop g c → s.1 g = 1 := by
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    { nonempty := ⟨p₀⟩, joined := OrientedFrameBundle.joined }
  have key : ∀ {c : C(Circle, OrientedFrameBundle o)}
      {g : FundamentalGroup (OrientedFrameBundle o) p₀}, FundamentalGroup.RepresentsLoop g c →
      ((∀ g : FundamentalGroup (OrientedFrameBundle o) p₀,
        FundamentalGroup.RepresentsLoop g c → s.1 g = 1) ↔ s.1 g = 1) := fun hg =>
    ⟨fun h => h _ hg, fun h g' hg' => (hg'.map_eq s.1 hg).trans h⟩
  refine ⟨⟨fun _ _ γ => s.1 (Hurewicz.conjLoopClass p₀ γ), fun x y γ γ' h => ?_,
    fun x y z γ γ' => ?_, fun c => (key ?_)⟩, fun c c' hcc h g hg => h g (hg.of_homotopic hcc.symm),
    fun c k h => ?_, fun c c' k hc => ?_⟩
  · refine congrArg s.1 ?_
    rw [Hurewicz.conjLoopClass, Hurewicz.conjLoopClass, Hurewicz.mk_conjPath, Hurewicz.mk_conjPath,
      (FundamentalGroupoid.fromPath_eq_iff_homotopic γ γ').2 h]
  · exact (congrArg s.1 (Hurewicz.conjLoopClass_trans p₀ γ γ')).trans
      ((map_mul s.1 _ _).trans (mul_comm _ _))
  · refine FundamentalGroup.representsLoop_iff_exists_hom.2 ⟨FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p₀ (c 1))), ?_⟩
    rw [Hurewicz.conjLoopClass, Hurewicz.mk_conjPath]
    simp [FundamentalGroup.circleClass]
  · obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ c
    refine (key (FundamentalGroup.representsLoop_zpow hg k)).2 ?_
    rw [map_zpow, h g hg, one_zpow]
  · obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ c
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀ c'
    have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
        finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm (2 : Fin 3) := by
      simp
    rw [key hg, key hg', s.apply_eq_of_turn _ _ h12 k (fun z => Subtype.ext (hc z)) hg hg']
    obtain h | h := Int.units_eq_one_or (s.1 g) <;> obtain hk | hk := Int.even_or_odd k <;>
      simp [h, hk, hk.neg_one_zpow]

end BareCurves
