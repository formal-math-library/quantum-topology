/-
Discs bounded by the circles of two cut systems of a Heegaard surface.
-/
import Canon.Bridge.Proofs.Export.Invariant.CutVertexOfCircles
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles.Core

/-!
# Discs on the circles of two cut systems

If the circles of two cut systems of a Heegaard surface bound continuous discs on the two sides,
then the two sides are those of the node of the systems.  So the circles bound embedded discs there
which meet the surface in the circles only.

## Main results

* `FloerAnalysis.MOV.exists_discs_of_cutVertices`: the embedded discs.
* `FloerAnalysis.MOV.IsPlaced.exists_discs`: those of a placed diagram with one basepoint.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

/-- **Discs on the circles of two cut systems.**  Circles of two maximal cut systems of a Heegaard
surface which bound continuous discs on the two sides bound embedded ones, and these meet the
surface in the circles only. -/
theorem exists_discs_of_cutVertices {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (a b : CutVertex g S.carrier) {T : ClosedOrientedManifold 3}
    {ι : S.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : IsHeegaardSplitting g U V) (hr : range ι = U ∩ V) {α β : Fin g → Circle → T.carrier}
    (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i))
    (ha : ∀ i, ι '' (a.curve i).range = range (α i))
    (hb : ∀ i, ι '' (b.curve i).range = range (β i))
    (hU : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, U),
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α i u)
    (hV : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, V),
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β i u) :
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → T.carrier, IsEmbedding F ∧ range F ⊆ U ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ V ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u) ∧
    ∀ i, ∃ F : closedBall (0 : ℂ) 1 → T.carrier, IsEmbedding F ∧ range F ⊆ V ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β i u := by
  obtain ⟨M, N, φ, Ψ, -, -, hL, hH, hΨ, rfl, rfl⟩ := a.exists_node_of_boundingCircles b hι h hr
    (fun i => ⟨α i, (hU i).choose, hα i, ha i, (hU i).choose_spec⟩)
    fun i => ⟨β i, (hV i).choose, hβ i, hb i, (hV i).choose_spec⟩
  have key : ∀ {A B : Set M.carrier} {c : Fin g → Set S.carrier} {γ : Circle → T.carrier} (i),
      Floer.Heegaard.BoundsDiscSystem A (A ∩ B)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' c i) → IsEmbedding γ → ι '' c i = range γ →
      ∃ F : closedBall (0 : ℂ) 1 → T.carrier, IsEmbedding F ∧ range F ⊆ Ψ '' A ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ Ψ '' B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
    intro A B c γ i hA hγ hc
    obtain ⟨F, hF, hFA, hFB, hFb⟩ := Manifold3.exists_disc_of_boundsDiscSystem hA i
      (Ψ.symm.isEmbedding.comp hγ) (by
        rw [range_comp, ← hc, image_image]
        exact image_congr' fun p => Ψ.symm_apply_eq.2 (hΨ p).symm)
    refine ⟨Ψ ∘ F, Ψ.isEmbedding.comp hF, range_comp Ψ F ▸ image_mono hFA, fun z =>
      Ψ.injective.mem_set_image.trans ⟨fun hz => (hFB z).1 ⟨hFA (mem_range_self z), hz⟩,
        fun hz => ((hFB z).2 hz).2⟩, fun z u hz => ?_⟩
    exact (congrArg Ψ (hFb z u hz)).trans (Ψ.apply_symm_apply _)
  exact ⟨fun i => key i hL (hα i) (ha i), fun i => key i (inter_comm _ _ ▸ hH) (hβ i) (hb i)⟩

/-- The circles of a diagram with one basepoint, placed on the middle surface of a splitting with
null-homotopies, bound embedded discs on the two sides which meet the surface in the circles. -/
theorem IsPlaced.exists_discs {M : ClosedOrientedManifold 3} {D : PointedDiagram}
    {K U : Set M.carrier} {e : D.Surface → M.carrier} (hpl : IsPlaced D K U e) (hk : D.k = 1)
    {S : ClosedOrientedManifold 2} (d : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S.carrier)
    (hS : IsSurfaceOfType D.genus 0 S.carrier)
    (hH : Manifold3.IsHeegaardSplitting D.genus (closure U) Uᶜ) (hr : range e = closure U ∩ Uᶜ) :
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ closure U ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ Uᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e (D.lower i u)) ∧
    ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ Uᶜ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ closure U ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e (D.upper i u) := by
  have hd : D.genus = D.d := by
    have := D.genus_add_k_sub_one
    omega
  let j : Fin D.genus ≃ Fin D.d := finCongr hd
  have hbij : Function.Bijective (d : D.Surface → S.carrier) := d.bijective
  have := hS.connectedSpace
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    exact Fin.subsingleton_one
  -- the circles are two cut systems of the surface
  have hcut : ∀ {c : Fin D.d → Circle → D.Surface},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
      (Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) →
      (∀ m, D.w m ∉ ⋃ i, range (c i)) →
      (∀ p ∉ ⋃ i, range (c i), ∃! m, D.w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      ∃ a : CutVertex D.genus S.carrier, ∀ i, (a.curve i).range = d '' range (c (j i)) := by
    intro c hc hdis hw hcomp
    let m₀ : Fin D.k := ⟨0, hk ▸ one_pos⟩
    have hconn : IsConnected (⋃ i, range (c i))ᶜ := by
      refine ⟨⟨D.w m₀, hw m₀⟩, isPreconnected_of_forall (D.w m₀) fun p hp => ?_⟩
      obtain ⟨m, hm, -⟩ := hcomp p hp
      exact ⟨_, connectedComponentIn_subset _ _, Subsingleton.elim m m₀ ▸ hm,
        mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
    obtain ⟨a, ha⟩ := Surface.exists_cutVertex_of_circles hS (Diffeomorph.refl (𝓡 2) S.carrier ∞)
      (α := fun i => d ∘ c (j i)) (fun i => Surgery.isSmoothEmbedding_symm_comp d (hc _))
      (fun i i' hii' => by
        simpa only [range_comp] using disjoint_image_of_injective hbij.injective
          (hdis (j.injective.ne hii'))) (by
        have h := hconn.image d d.continuous.continuousOn
        rw [image_compl_eq hbij, image_iUnion] at h
        simp only [range_comp]
        rwa [j.surjective.iUnion_comp fun i => d '' range (c i)])
    exact ⟨a, fun i => by rw [ha, Diffeomorph.coe_refl, image_id, range_comp]⟩
  obtain ⟨a, ha⟩ := hcut D.lower_isSmoothEmbedding D.lower_disjoint
    (fun m hm => D.w_notMem m (Or.inl hm)) D.lower_component
  obtain ⟨b, hb⟩ := hcut D.upper_isSmoothEmbedding D.upper_disjoint
    (fun m hm => D.w_notMem m (Or.inr hm)) D.upper_component
  have himg : ∀ c : Circle → D.Surface,
      (e ∘ d.symm) '' (d '' range c) = range (e ∘ c) := fun c => by
    rw [image_image, range_comp]
    exact image_congr' fun x => congrArg e (d.symm_apply_apply x)
  have key := exists_discs_of_cutVertices a b (ι := e ∘ d.symm)
    (hpl.isEmbedding.comp d.symm.toHomeomorph.isEmbedding) (Bridge.isHeegaardSplitting_toOther hH)
    ((d.symm.surjective.range_comp e).trans hr) (α := fun i => e ∘ D.lower (j i))
    (β := fun i => e ∘ D.upper (j i))
    (fun i => hpl.isEmbedding.comp (D.lower_isSmoothEmbedding _).isEmbedding)
    (fun i => hpl.isEmbedding.comp (D.upper_isSmoothEmbedding _).isEmbedding)
    (fun i => (congrArg _ (ha i)).trans (himg _)) (fun i => (congrArg _ (hb i)).trans (himg _))
    (fun i => by
      obtain ⟨F, hF, hFe⟩ := hpl.lower_null (j i)
      exact ⟨⟨fun z => ⟨F z, (hF (mem_range_self z)).1⟩, F.continuous.subtype_mk _⟩, hFe⟩)
    fun i => by
      obtain ⟨F, hF, hFe⟩ := hpl.upper_null (j i)
      exact ⟨⟨fun z => ⟨F z, (hF (mem_range_self z)).1⟩, F.continuous.subtype_mk _⟩, hFe⟩
  exact ⟨j.surjective.forall.2 key.1, j.surjective.forall.2 key.2⟩

end FloerAnalysis.MOV
