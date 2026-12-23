/-
Potentials of cocycles on the vertices of a convex part of a complex.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Topology.ClosedTilePotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Potentials in a convex part

A convex part of a finite complex is simply connected, so values mod 2 on the pairs of vertices
that add up in every simplex of the part are the changes of values at the vertices.

## Main results

* `LowDimensionalTopology.Tower.exists_vertexPotential`.

This file contains auxiliary lemmas only.
-/

open Set Topology Canon

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {A : Set E}

/-- **Closed values in a convex part are changes of values at the vertices.** -/
theorem exists_vertexPotential (hK : K.faces.Finite) (hA : IsCellUnion K A) (hconv : Convex ℝ A)
    (P : E → E → ZMod 2) (hP : ∀ σ ∈ K.faces, (σ : Set E) ⊆ A →
      ∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, P u v + P v w = P u w) :
    ∃ ψ : E → ZMod 2, ∀ σ ∈ K.faces, (σ : Set E) ⊆ A → ∀ u ∈ σ, ∀ w ∈ σ,
      ψ u + ψ w = P u w := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun σ hσ hσA u hu => absurd (hσA hu) (Set.notMem_empty u)⟩
  have : ContractibleSpace A := hconv.contractibleSpace hne
  have : LocallyPathConnectedSpace A := hconv.locallyPathConnectedSpace
  let Tf := hK.toFinset.filter fun σ : Finset E => (σ : Set E) ⊆ A
  have hTf : ∀ {σ}, σ ∈ Tf ↔ σ ∈ K.faces ∧ (σ : Set E) ⊆ A := fun {σ} => by simp [Tf]
  have hcar : ∀ x : A, ∃ s, s ∈ Tf ∧ (x : E) ∈ openFace s := fun x => by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hA.subset x.2)
    exact ⟨s, hTf.2 ⟨hs, (subset_convexHull ℝ _).trans
      (hA.convexHull_subset s hs ⟨x, hxs, x.2⟩)⟩, hxs⟩
  choose c hcT hxc using hcar
  have hnv : ∀ σ : Tf, ∃ v, v ∈ σ.1 := fun σ => K.nonempty_of_mem_faces (hTf.1 σ.2).1
  choose m hm using hnv
  obtain ⟨f, hf⟩ := exists_potential_of_closed_tiles
    (A := fun σ : Tf => ((↑) : A → E) ⁻¹' convexHull ℝ (σ.1 : Set E))
    (fun σ => (σ.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val)
    (fun x => ⟨⟨c x, hcT x⟩, openFace_subset_convexHull _ (hxc x)⟩)
    (fun σ => IsInducing.subtypeVal.isPreconnected_image.1 <| by
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (convexHull_min (hTf.1 σ.2).2 hconv)]
      exact (convex_convexHull ℝ _).isPreconnected)
    (fun u σ => u ∈ σ.1) hm (n := fun x => m ⟨c x, hcT x⟩)
    (fun σ x hx => face_subset_of_mem (hTf.1 (hcT x)).1 (hTf.1 σ.2).1 (hxc x) hx (hm _))
    fun σ a b d ha hb hd => hP σ.1 (hTf.1 σ.2).1 (hTf.1 σ.2).2 a ha b hb d hd
  refine ⟨fun v => if hv : ({v} : Finset E) ∈ Tf then f ⟨{v}, hv⟩ else 0,
    fun σ hσ hσA u hu w hw => ?_⟩
  have hσT : σ ∈ Tf := hTf.2 ⟨hσ, hσA⟩
  have key : ∀ v ∈ σ, ∃ hv : ({v} : Finset E) ∈ Tf,
      f ⟨{v}, hv⟩ + f ⟨σ, hσT⟩ = P v v + P (m ⟨σ, hσT⟩) v := fun v hv => by
    have hvK := K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hvT : ({v} : Finset E) ∈ Tf := hTf.2 ⟨hvK, by simpa using hσA hv⟩
    refine ⟨hvT, ?_⟩
    have h1 := hf ⟨v, hσA hv⟩ ⟨{v}, hvT⟩ ⟨σ, hσT⟩ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ hv)
    have hm1 : m ⟨{v}, hvT⟩ = v := Finset.mem_singleton.1 (hm ⟨{v}, hvT⟩)
    have hm2 : m ⟨c ⟨v, hσA hv⟩, hcT _⟩ = v := Finset.mem_singleton.1
      (face_subset_of_mem (hTf.1 (hcT _)).1 hvK (hxc ⟨v, hσA hv⟩)
        (subset_convexHull ℝ _ (by simp)) (hm _))
    rwa [hm1, hm2] at h1
  obtain ⟨huT, hu'⟩ := key u hu
  obtain ⟨hwT, hw'⟩ := key w hw
  simp only [dif_pos huT, dif_pos hwT]
  have h3 := hP σ hσ hσA _ (hm ⟨σ, hσT⟩) u hu w hw
  have hself : ∀ v ∈ σ, P v v = 0 := fun v hv => by
    simpa [CharTwo.add_self_eq_zero] using (hP σ hσ hσA v hv v hv v hv).symm
  rw [hself u hu, zero_add] at hu'
  rw [hself w hw, zero_add] at hw'
  revert hu' hw' h3
  generalize f ⟨{u}, huT⟩ = i, f ⟨{w}, hwT⟩ = j, f ⟨σ, hσT⟩ = k,
    P (m ⟨σ, hσT⟩) u = p, P (m ⟨σ, hσT⟩) w = q, P u w = r
  revert i j k p q r
  decide

end LowDimensionalTopology.Tower
