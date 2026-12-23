import Canon.Bridge.Proofs.Manifold3.DiscIsotopy
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Manifold3.EssentialSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TorusBoundaryCircle

/-!
# Boundary circles of essential systems on a torus boundary

In a compact irreducible 3-manifold bounded by a torus, an essential system of surfaces meets the
boundary in essential circles only: the surfaces are topological, with bicollars, and no smooth
structure on them is used.

## Main results

* `Manifold3.IsEssentialSystem.curveClass_ne_one`.
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- No boundary circle of an essential system in an irreducible manifold bounded by a torus is
null-homotopic in the boundary: otherwise the component would be a disc isotopic into the
boundary. -/
theorem IsEssentialSystem.curveClass_ne_one [T2Space M] [CompactSpace M]
    (h : IsEssentialSystem S) (hM : TopManifold.IsTopologicalManifold 3 M)
    (hirr : Canon.IsIrreducible M)
    (hT : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus))
    (c : C(Circle, Canon.manifoldBoundary 3 M)) (hc : Function.Injective c)
    (hcS : ∀ u, (c u : M) ∈ S) : Canon.curveClass c ≠ 1 := by
  obtain ⟨φ⟩ := hT
  intro h1
  have hP := h.1.isProperlyEmbeddedSurface h.2.2.1 hM
  have h2 := h.2.2.1.toOther hM (h.1.isTopologicalManifold hM)
  set C : Set M := connectedComponentIn S (c 1 : M)
  have hCP : Canon.IsProperlyEmbeddedSurface C :=
    h2.isProperlyEmbeddedSurface_connectedComponentIn hP.isSurface hP.isClosed (hcS 1)
  have hC2 : Canon.IsTwoSided C := h2.connectedComponentIn hP.isSurface (hcS 1)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcC : ∀ u, (c u : M) ∈ C := fun u =>
    (isPreconnected_range (continuous_subtype_val.comp c.continuous)).subset_connectedComponentIn
      (x := (c 1 : M)) ⟨1, rfl⟩ (by rintro _ ⟨u', rfl⟩; exact hcS u') ⟨u, rfl⟩
  have hsur : Canon.IsTopologicalManifoldWithBoundary 2 (Canon.manifoldBoundary 3 M) :=
    Canon.isTopologicalManifoldWithBoundary_torus.of_homeomorph φ.symm
  have hint : ∀ a : Canon.manifoldBoundary 3 M,
      a ∈ Canon.manifoldInterior 2 (Canon.manifoldBoundary 3 M) := fun a => by
    rw [← Canon.image_manifoldInterior φ.symm, Canon.manifoldInterior_torus]
    exact ⟨φ a, trivial, φ.symm_apply_apply a⟩
  have hdisc := Canon.boundsDiscIn_univ_range_of_curveClass_eq_one φ c hc h1
  rw [hCP.range_eq_connectedComponentIn c hc hcC] at hdisc
  obtain ⟨g, hg⟩ := hCP.exists_innermostDisc hsur (hcC 1) hdisc
  obtain ⟨hinc, -⟩ := h.2.2.2 _ (hcS 1)
  obtain ⟨-, -, -, -, -, -, -, hnodisc, hloop⟩ := hinc
  let e := Complex.closedBallHomeomorphEuclidean
  have hd : (g ∘ e) ⁻¹' C = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [preimage_comp, hg.preimage_eq]
    exact Set.ext fun z => by simp [e, Complex.norm_closedBallHomeomorphEuclidean]
  have himg : (g ∘ e) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Canon.discRim g := by
    rw [← hd, preimage_comp, image_comp, image_preimage_eq _ e.surjective, hg.preimage_eq]
    rfl
  have hbd := hloop (g ∘ e) (hg.isEmbedding.comp e.isEmbedding) hd
  rw [himg, Canon.boundsDisk_preimage_iff_boundsDiscIn
    (hg.rim_eq ▸ inter_subset_right)] at hbd
  obtain ⟨f, hf, hfC, hfrim, hfb⟩ :=
    hCP.exists_disc_eq isPreconnected_connectedComponentIn hg hbd
  obtain ⟨g', hg', hgr, hagree⟩ := Canon.exists_disc_eq_on_rim hf hg.isEmbedding hfrim
  obtain ⟨b, hb, hb0, hbg⟩ :=
    hCP.exists_bicollar_outside hC2 hsur hint hf hfC hfb hg hfrim
  obtain ⟨P⟩ := hM.toOther.nonempty_collarPush
  let D : Canon.DiscSphere C :=
    { f := f
      g := g'
      c := b
      C := P
      isEmbedding_f := hf
      range_f := hfC
      mem_boundary_f := hfb
      isEmbedding_g := hg'
      range_g := hgr ▸ hg.range_subset
      g_rim := hagree
      isProperlyEmbedded := hCP
      isOpenEmbedding_c := hb
      c_zero := hb0
      c_notMem := fun p hp ht => hgr ▸ hbg p hp ht }
  have hCC : connectedComponentIn C (c 1 : M) = C :=
    isPreconnected_connectedComponentIn.connectedComponentIn (hcC 1)
  refine hnodisc _ (hcC 1) ?_
  rw [hCC]
  exact ⟨⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hfC)).symm.trans e.symm⟩,
    D.isIsotopicIntoBoundary hM.toOther hirr⟩

end Manifold3
