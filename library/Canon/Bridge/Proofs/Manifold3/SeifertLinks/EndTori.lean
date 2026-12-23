/-
The end tori in all the tubes of a Seifert fibred complement of knots in the three-sphere.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.EndTorus
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.SurfaceRegion

/-!
# End tori in all the tubes

The complement of the cores of disjoint tubes in the 3-sphere being Seifert fibred, each tube
holds a torus of fibres that bounds a connected saturated neighbourhood of its core.

## Main results

* `Manifold3.SeifertFibration.exists_endTori`
-/

noncomputable section

open Set Metric Topology Function

namespace Manifold3

namespace SeifertFibration

variable {U : Set Canon.SphereThree}

/-- In each tube about a component of a link with Seifert fibred complement lies a torus of
fibres bounding a connected saturated neighbourhood of the core inside the unit tube. -/
theorem exists_endTori (S : SeifertFibration ↥U) {n : ℕ}
    {f : Fin n → Circle × ℂ → Canon.SphereThree} (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise (Disjoint on fun i => range (f i)))
    (hU : U = (⋃ i, range fun w => f i (w, 0))ᶜ) (i : Fin n) :
    ∃ (e : Canon.Torus × ℝ → Canon.SphereThree) (Ω : Set Canon.SphereThree),
      S.IsFibredCollar e ∧ range e ⊆ f i '' (univ ×ˢ ball 0 1) ∧
      Disjoint (range e) (range fun w => f i (w, 0)) ∧ IsOpen Ω ∧ IsConnected Ω ∧
      (range fun w => f i (w, 0)) ⊆ Ω ∧ closure Ω ⊆ f i '' (univ ×ˢ ball 0 1) ∧
      frontier Ω = range (fun x => e (x, 0)) ∧ (∀ p, e p ∈ closure Ω ↔ 0 ≤ p.2) ∧
      ∀ x ∈ Ω, ∀ y, S.SameFibre x y → y ∈ Ω := by
  have hUo : IsOpen U := by
    rw [hU, isOpen_compl_iff]
    exact isClosed_iUnion_of_finite fun j =>
      (isCompact_range ((hf j).continuous.comp (by fun_prop))).isClosed
  have hM : TopManifold.boundary 3 ↥U = ∅ := boundary_eq_empty_of_isOpen_sphere hUo
  set C : Set Canon.SphereThree := (⋃ i, f i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ
  have hCc : IsCompact C :=
    (isOpen_iUnion fun j => (hf j).isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
      |>.isCompact
  have hCU : C ⊆ U := fun x hx => by
    rw [hU]
    refine fun hmem => hx ?_
    obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hmem
    exact mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩
  have hCU' : IsCompact (Subtype.val ⁻¹' C : Set ↥U) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hCU]
    exact hCc
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  have := S.locallyCompactSpace_fibreSpace hM
  obtain ⟨m, a, B₀, hB₀, hCB, ha, hadisj, hfr, hside⟩ := exists_compactRegion
    (S.exists_plane_chart hM) (hCU'.image S.continuous_fibreMk) (D := S.regularPartᶜ)
    fun K hK => (S.finite_compl_regularPart_inter hM hK).subset fun x hx => ⟨hx.2, hx.1⟩
  choose e he hpre hproj using fun j => S.exists_isFibredCollar hUo (ha j).1
    (subset_compl_iff_disjoint_right.2 (ha j).2 |>.trans_eq (compl_compl _))
  exact exists_endTorus_of_region hM hf hdisj hU (fun j => (ha j).1) hadisj hB₀
    (fun x hx => hCB ⟨x, hx, rfl⟩) hfr hside he hpre hproj i

end SeifertFibration

end Manifold3

end
