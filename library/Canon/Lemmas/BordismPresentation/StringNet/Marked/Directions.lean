import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameLegs

/-!
# String nets and the directions at the marked points

The string nets of an extended surface depend on the marked points, on their colours and on the
directions of the arcs there, but not on the arcs.

## Main results

* `BordismPresentation.StringNets.nonempty_linearEquiv_of_sameStart`: arcs with the same ends,
  directions and colours give the same string nets.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u a b

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {A : Type a} {B : Type b} {v : A → ℝ → S} {v' : B → ℝ → S}

theorem SameStart.zero {v v' : ℝ → S} (h : SameStart v v') : v' 0 = v 0 := by
  obtain ⟨ε, hε, ψ, ψ', ⟨h0, -⟩, ⟨h0', -⟩, he⟩ := h
  simpa [h0, h0'] using (he 0 ⟨le_rfl, hε.1.le⟩).symm

/-- A graph leaves the marked points along all arcs with these directions. -/
theorem IsMarkedGraph.of_sameStart {P : Set S} {V : A → C} {V' : B → C} {G : GraphData C S}
    (hG : IsMarkedGraph P v V G) (h : ∀ a, ∃ b, SameStart (v a) (v' b) ∧ V' b = V a)
    (h' : ∀ b, ∃ a, SameStart (v a) (v' b) ∧ V' b = V a) : IsMarkedGraph P v' V' G where
  leg b := by
    obtain ⟨a, hv, hV⟩ := h' b
    obtain ⟨p, e, hp, hpe, hpc, hec, hleg⟩ := hG.leg a
    exact ⟨p, e, hp.trans hv.zero.symm, hpe, hpc, hec.trans hV.symm,
      (hv.symm.trans (SameStart.of_time hleg)).exists_time⟩
  mem_range x hx hs := by
    obtain ⟨a, rfl⟩ := hG.mem_range x hx hs
    obtain ⟨b, hb, -⟩ := h a
    exact ⟨b, hb.zero⟩

variable {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C] [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {Y : A → Center C} {Y' : B → Center C}

/-- The string nets for the one family of arcs as string nets for the other. -/
theorem exists_linearMap_of_sameStart (h : ∀ a, ∃ b, SameStart (v a) (v' b) ∧ Y' b = Y a)
    (h' : ∀ b, ∃ a, SameStart (v a) (v' b) ∧ Y' b = Y a) :
    ∃ T : ExtendedSpace k σ v Y →ₗ[k] ExtendedSpace k σ v' Y',
      ∀ G : MarkedGraph σ (range fun a => v a 0) v fun a => (Y a).1,
        ∃ G' : MarkedGraph σ (range fun b => v' b 0) v' fun b => (Y' b).1, G'.1 = G.1 ∧
          T (Submodule.Quotient.mk (markedMk k G)) = Submodule.Quotient.mk (markedMk k G') := by
  have hP : (range fun a => v a 0) = range fun b => v' b 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb, -⟩ := h a
      exact ⟨b, hb.zero⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha, -⟩ := h' b
      exact ⟨a, ha.zero.symm⟩
  have hm : ∀ G : MarkedGraph σ (range fun a => v a 0) v fun a => (Y a).1,
      IsMarkedGraph (range fun b => v' b 0) v' (fun b => (Y' b).1) G.1.toGraphData := fun G =>
    hP ▸ G.2.of_sameStart (fun a => (h a).imp fun b hb => ⟨hb.1, by rw [hb.2]⟩)
      fun b => (h' b).imp fun a ha => ⟨ha.1, by rw [ha.2]⟩
  let j : MarkedGraph σ (range fun a => v a 0) v (fun a => (Y a).1) →
      MarkedGraph σ (range fun b => v' b 0) v' fun b => (Y' b).1 := fun G => ⟨G.1, hm G⟩
  let T₁ : MarkedSpace k σ (range fun a => v a 0) v (fun a => (Y a).1) →ₗ[k]
      MarkedSpace k σ (range fun b => v' b 0) v' fun b => (Y' b).1 :=
    Submodule.mapQ _ _ (Finsupp.lmapDomain k k j) (Submodule.span_le.2 (by
      rintro _ ⟨n, x, G, L, g, y, hd, hy, ha, h0, rfl⟩
      exact Submodule.subset_span ⟨n, x, fun i => j (G i), L, g, y, hP ▸ hd, hy, ha, h0,
        by simp [map_sum, Finsupp.lmapDomain_apply]⟩))
  have hT : ∀ G, T₁ (markedMk k G) = markedMk k (j G) := fun G =>
    (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk Finsupp.mapDomain_single)
  refine ⟨Submodule.mapQ _ _ T₁ (Submodule.span_le.2 ?_), fun G => ⟨j G, rfl,
    (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk (hT G))⟩⟩
  rintro _ ⟨a, G, G', hG, rfl⟩
  obtain ⟨b, hb, hY⟩ := h a
  have hG' : IsPullAcross σ (range fun b => v' b 0) (Y' b) (v' b 0) G.1.toGraphData
      G'.1.toGraphData := by
    rw [hY, hb.zero, ← hP]
    exact hG
  exact Submodule.subset_span ⟨b, j G, j G', hG', by rw [map_sub, hT, hT]⟩

/-- **The string nets depend on the directions at the marked points only**, not on the arcs. -/
theorem nonempty_linearEquiv_of_sameStart (h : ∀ a, ∃ b, SameStart (v a) (v' b) ∧ Y' b = Y a)
    (h' : ∀ b, ∃ a, SameStart (v a) (v' b) ∧ Y' b = Y a) :
    Nonempty (ExtendedSpace k σ v Y ≃ₗ[k] ExtendedSpace k σ v' Y') := by
  obtain ⟨T, hT⟩ := exists_linearMap_of_sameStart (k := k) (σ := σ) h h'
  obtain ⟨T', hT'⟩ := exists_linearMap_of_sameStart (k := k) (σ := σ) (v := v') (v' := v) (Y := Y')
    (Y' := Y) (fun b => (h' b).imp fun a ha => ⟨ha.1.symm, ha.2.symm⟩)
    fun a => (h a).imp fun b hb => ⟨hb.1.symm, hb.2.symm⟩
  refine ⟨LinearEquiv.ofLinearMap T T' ?_ ?_⟩ <;>
    refine Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G =>
      LinearMap.ext_ring ?_))
  · obtain ⟨G₁, h₁, e₁⟩ := hT' G
    obtain ⟨G₂, h₂, e₂⟩ := hT G₁
    obtain rfl : G₂ = G := Subtype.ext (h₂.trans h₁)
    exact (congrArg T e₁).trans e₂
  · obtain ⟨G₁, h₁, e₁⟩ := hT G
    obtain ⟨G₂, h₂, e₂⟩ := hT' G₁
    obtain rfl : G₂ = G := Subtype.ext (h₂.trans h₁)
    exact (congrArg T' e₁).trans e₂

end BordismPresentation.StringNets
