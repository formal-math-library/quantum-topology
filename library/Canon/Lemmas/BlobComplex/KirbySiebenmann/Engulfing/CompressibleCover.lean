/-
Compressible pairs below a simply connected covering.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Compressible
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.SquareHomotopy
import Mathlib.Topology.Homotopy.Lifting

/-!
# Compressible pairs below a simply connected covering

A simply connected covering in which the maps of the two-sphere are null-homotopic shows that a pair
is compressible, if the part of it over the smaller set is simply connected.

## Main results

* `KirbySiebenmann.isCompressible_of_isCoveringMap`
-/

open Set Topology Metric unitInterval

namespace KirbySiebenmann

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {O U : Set Y}

/-- Let `Z` be a covering of `O` that is simply connected and has no essential two-spheres. If the
part of `Z` over `U` is simply connected, then the pair of `O` and `U` is compressible. -/
theorem isCompressible_of_isCoveringMap [SimplyConnectedSpace Z] {q : Z → O} (hq : IsCoveringMap q)
    (hqs : Function.Surjective q)
    (hZ : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Z), f.Nullhomotopic)
    [SimplyConnectedSpace {z | (q z).1 ∈ U}] : IsCompressible O U := by
  have hp {z z' : Z} (hz : (q z).1 ∈ U) (hz' : (q z').1 ∈ U) :
      ∃ γ : Path z z', ∀ t, (q (γ t)).1 ∈ U := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨z, hz⟩ : {z | (q z).1 ∈ U}) ⟨z', hz'⟩
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
  refine ⟨fun x => ?_, fun x y γ hx hy => ?_, fun g hg => ?_⟩
  · obtain ⟨z, rfl⟩ := hqs x
    obtain ⟨a⟩ := (inferInstance : Nonempty {z | (q z).1 ∈ U})
    exact ⟨q a, a.2, ((PathConnectedSpace.joined z a.1).map hq.continuous)⟩
  · obtain ⟨z, rfl⟩ := hqs x
    obtain ⟨Γ, hΓ, hΓ0⟩ := hq.exists_path_lifts (γ : C(I, O)) z (by simp)
    have h1 : q (Γ 1) = y := (congrFun hΓ 1).trans (by simp)
    subst h1
    subst hΓ0
    obtain ⟨α, hα⟩ := hp hx hy
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)) α
    refine ⟨α.map hq.continuous, ?_, hα⟩
    have h2 : γ = (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)).map hq.continuous :=
      Path.ext (funext fun t => (congrFun hΓ t).symm)
    rw [h2]
    exact ⟨H.map ⟨q, hq.continuous⟩⟩
  · have hc : Convex ℝ (Icc (0 : Fin 2 → ℝ) 1) := convex_Icc _ _
    have : ContractibleSpace (Icc (0 : Fin 2 → ℝ) 1) :=
      hc.contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have : LocallyPathConnectedSpace (Icc (0 : Fin 2 → ℝ) 1) := hc.locallyPathConnectedSpace
    obtain ⟨z, hz⟩ := hqs (g ⟨0, le_rfl, zero_le_one⟩)
    obtain ⟨G, ⟨-, hG⟩, -⟩ := hq.existsUnique_continuousMap_lifts g ⟨0, le_rfl, zero_le_one⟩ z hz
    have hGg (x) : q (G x) = g x := congrFun hG x
    obtain ⟨F, hF⟩ := ContinuousMap.exists_extend_of_convex_body (X := {z | (q z).1 ∈ U})
      (E := Fin 2 → ℝ) (k := 1) one_pos (by simp) (fun x =>
        (HomotopyGroup.pi1EquivFundamentalGroup).subsingleton) hc isCompact_Icc
      (by
        refine ⟨fun _ => 1 / 2, ?_⟩
        rw [← pi_univ_Icc, interior_pi_set finite_univ]
        simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_univ_pi, mem_Ioo]
        norm_num) (.refl _) {x | x.1 ∈ frontier (Icc (0 : Fin 2 → ℝ) 1)} (fun _ => Iff.rfl)
      ⟨fun x => ⟨G x.1, by
        have := hg x.1 x.2
        rwa [← hGg] at this⟩, by fun_prop⟩
    have hH := (homotopicRel_frontier hZ (g := G) (g' := ⟨fun x => (F x).1, by fun_prop⟩)
      fun x hx => (congrArg Subtype.val (hF ⟨x, hx⟩)).symm).comp_continuousMap ⟨q, hq.continuous⟩
    rw [show (⟨q, hq.continuous⟩ : C(Z, O)).comp G = g from ContinuousMap.ext hGg] at hH
    exact ⟨_, hH, fun x => (F x).2⟩

end KirbySiebenmann
