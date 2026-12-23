/-
Negligibility of surface covered sets in larger open sets.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.Port.Topology.InjectiveUnion

/-!
# Negligibility in a larger open set, without flatness

A closed set covered by surfaces, negligible in a connected open set of a four-manifold, leaves
that set connected with the same fundamental group. By van Kampen it is then negligible in every
larger connected open set which adds nothing of it, also where it crosses itself.

## Main results

* `DiscEmbedding.IsNegligible.mono_open_of_isSurfaceCovered`: negligibility in the larger set.
-/

open Set Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {W W' C : Set M}

/-- **A negligible set covered by surfaces stays negligible** in a larger connected open set of
interior points which adds nothing of it. -/
theorem IsNegligible.mono_open_of_isSurfaceCovered (h : IsNegligible W C)
    (hdim : 3 < finrank ℝ EM) (hW : IsOpen W) (hW' : IsOpen W') (hint : W' ⊆ J.interior M)
    (hWW' : W ⊆ W') (hWc : IsPathConnected W) (hW'c : IsPathConnected W') (hC : IsClosed C)
    (hCs : IsSurfaceCovered J C) (hCW : C ∩ W' ⊆ W) : IsNegligible W' C := by
  obtain ⟨S, _, hO, hu, hsub⟩ := hCs.exists_family
  have hAc := isPathConnected_diff_surfaces hdim hO hu hC hsub hW' (fun x hx => hint hx) hW'c
  have heq : (W' \ C) ∩ W = W \ C :=
    Subset.antisymm (fun y hy => ⟨hy.2, hy.1.2⟩) fun y hy => ⟨⟨hWW' hy.1, hy.2⟩, hy.1⟩
  have hI : IsPathConnected ((W' \ C) ∩ W) := heq ▸
    isPathConnected_diff_surfaces hdim hO hu hC hsub hW (fun x hx => hint (hWW' hx)) hWc
  obtain ⟨c, hc⟩ := hI.nonempty
  let e : C(↥((W' \ C) ∩ W), ↥(W \ C)) := ⟨fun y => ⟨y, y.2.2, y.2.1.2⟩, by fun_prop⟩
  let e' : C(↥(W \ C), ↥((W' \ C) ∩ W)) := ⟨fun y => ⟨y, ⟨hWW' y.2.1, y.2.2⟩, y.2.1⟩, by fun_prop⟩
  -- the overlap has the group of the small set
  have hbij : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ :
        C(↥((W' \ C) ∩ W), ↥W)) ⟨c, hc⟩) := by
    refine ⟨(Port.fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_, fun g => ?_⟩
    · induction q using Path.Homotopic.Quotient.ind with | mk P =>
      have h1 : ((P.map e.continuous).map (ContinuousMap.inclusion
          (sdiff_subset : W \ C ⊆ W)).continuous).Homotopic (Path.refl _) :=
        Quotient.exact (s := Path.Homotopic.setoid _ _) hq
      have h2 : (P.map e.continuous).Homotopic (Path.refl _) :=
        Quotient.exact (s := Path.Homotopic.setoid _ _) (h.injective_map (e ⟨c, hc⟩)
          (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (P.map e.continuous)))
          (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _)))
          (Quotient.sound (s := Path.Homotopic.setoid _ _) h1))
      exact Quotient.sound (s := Path.Homotopic.setoid _ _) (h2.map e')
    · induction g using Quotient.inductionOn with
      | h P =>
      obtain ⟨Q, hQ, hPQ⟩ := exists_homotopic_off_surfaces hdim hO hu hC hsub hW
        (fun x hx => hint (hWW' hx)) (a := ⟨c, hc.2⟩) (b := ⟨c, hc.2⟩) hc.1.2 hc.1.2 P
      let Q' : Path (⟨c, hc⟩ : ↥((W' \ C) ∩ W)) ⟨c, hc⟩ :=
        { toFun := fun t => ⟨(Q t : M), ⟨hWW' (Q t).2, hQ t⟩, (Q t).2⟩
          continuous_toFun := (continuous_subtype_val.comp Q.continuous).subtype_mk _
          source' := Subtype.ext (congrArg Subtype.val Q.source :)
          target' := Subtype.ext (congrArg Subtype.val Q.target :) }
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Q'),
        Quotient.sound (s := Path.Homotopic.setoid _ _) ?_⟩
      exact hPQ.symm
  refine .of_injective fun y => Port.fundamentalGroup_map_injective_of_bijective_inter_subset
    (hW'.sdiff hC) hW sdiff_subset hWW' (fun z hz => ?_) (fun x hx O hO' => ?_) hAc hWc hI
    (c := ⟨c, hc⟩) hbij y
  · by_cases hzC : z ∈ C
    exacts [Or.inr (hCW ⟨hzC, hz⟩), Or.inl ⟨hz, hzC⟩]
  · obtain ⟨B, hB, hBo, hxB, hsc, -⟩ :=
      exists_simplyConnected_nhd_diff_surfaces hdim hO hu hsub (hint hx) hO'
    exact ⟨B, hBo, hxB, hB, hsc.simplyConnectedSpace⟩

end DiscEmbedding
