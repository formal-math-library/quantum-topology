/-
Systems of vertical bands and solid tori about a tube, radial at its rim.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.BaseArcsLift
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcExists
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Torus systems exist

On a closed manifold a fibred tube about a regular fibre has a torus system, radial at its rim. For
a common tube of two fibrations the rims of a system of one can avoid those of a given system of
the other.

## Main results

* `Manifold3.SeifertIsotopy.exists_radialSystem`: a system.
* `Manifold3.SeifertIsotopy.exists_radialSystem_disjoint`: a system with rims off those of
  another one.
-/

open Set Function Topology Metric
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S S' : SeifertFibration M} {T : S.FibredTube}
  {φ : ℂ × Circle → M}

/-- A system about a tube, radial at the rim, with the rims of its middles off finitely many given
fibres. -/
theorem exists_radialSystem_avoiding (hφ : S.IsTube T.p 1 φ)
    (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) {Q : Set (Quotient S.fibres)} (hQ : Q.Finite) :
    ∃ A : TorusSystem S T, IsRadialSystem φ A ∧
      Disjoint (S.fibreMk '' (A.frame ∩ range T.toFun)) Q := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have := S.t2Space_fibreSpace
  obtain ⟨hJ, -, -⟩ := exists_tubeDiscChart hφ hT
  have hC : (S.regularPartᶜ).Finite := by
    rw [compl_eq_univ_sdiff]
    exact S.finite_compl_regularPart_inter hM isCompact_univ
  have hd : Disjoint ((fun v => S.fibreMk (φ (v, 1))) '' closedBall 0 1) S.regularPartᶜ :=
    disjoint_compl_right_iff_subset.2 (image_subset_iff.2 fun v _ => hφ.mem_regularPart _)
  obtain ⟨A, hA⟩ := exists_arcSystem hJ hC hd hQ
  obtain ⟨W, hW, hrad⟩ := exists_torusSystem_of_arcSystem hφ hT
    (fun b hb => not_not.1 hb) A
  exact ⟨W, hrad, hA.mono_left (image_subset_iff.2 hW)⟩

/-- **A system exists.** -/
theorem exists_radialSystem (hφ : S.IsTube T.p 1 φ)
    (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) : ∃ A : TorusSystem S T, IsRadialSystem φ A :=
  (exists_radialSystem_avoiding hφ hT finite_empty).imp fun _ h => h.1

omit [CompactSpace M] [ConnectedSpace M] in
/-- The middles of a system of one fibration lie over finitely many fibres of the other on the rim
of a common tube. -/
theorem finite_fibreMk_frame_inter {T' : S'.FibredTube} (hc : IsCommonTube T T')
    (A : TorusSystem S' T') : (S.fibreMk '' (A.frame ∩ range T.toFun)).Finite := by
  have hMb : Canon.IsTopologicalManifoldWithBoundary 3 M := by
    have := S.isOrientableManifold.secondCountableTopology
    exact Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨ψ, hψ, hψ', hTψ⟩ := hc.extend
  obtain ⟨j, -, hjψ, -⟩ := hψ.exists_chart
  obtain ⟨j', hj', hj'ψ, -⟩ := hψ'.exists_chart
  have hrel : ∀ x ∈ range T.toFun, ∀ y ∈ range T.toFun,
      S'.fibreMk x = S'.fibreMk y → S.fibreMk x = S.fibreMk y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hTψ, hTψ, ← hj'ψ, ← hj'ψ] at h
    rw [hTψ, hTψ, ← hjψ, ← hjψ, hj'.injective h]
  have hend : ∀ i (a : Circle × I), (A.band i (a, 0) : M) ∈ range T.toFun →
      a.2 = 0 ∨ a.2 = 1 := by
    intro i a ha
    refine ((A.isBand_band i).mem_boundary (a, 0)).1 fun hint => ?_
    obtain ⟨e, he⟩ := hint
    have hopen := (Canon.isOpen_image_and_subset_manifoldInterior hMb e.open_target
      (f := fun v => (e.symm v : M))
      (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
      (Subtype.val_injective.comp_injOn e.symm.injOn)).1
    obtain ⟨b, hb⟩ := ha
    rw [hTψ] at hb
    have hcl : ψ ((b.1 : ℂ), b.2) ∈ closure (ψ '' (ball (0 : ℂ) 1 ×ˢ univ)) := by
      refine mem_closure_image hψ.isOpenEmbedding.continuous.continuousAt ?_
      rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]
      exact ⟨b.1.2, trivial⟩
    obtain ⟨_, ⟨v, -, rfl⟩, ⟨⟨w, z⟩, ⟨hw, -⟩, hwv⟩⟩ := mem_closure_iff.1 (hb ▸ hcl) _ hopen
      ⟨e _, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩
    have hw' := mem_ball_zero_iff.1 hw
    refine (e.symm v).2 ⟨(⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, z), hw', ?_⟩
    rw [hc.toFun_eq, hTψ]
    exact hwv
  have hsub : S.fibreMk '' (A.frame ∩ range T.toFun) ⊆
      ⋃ i, ⋃ t ∈ ({0, 1} : Set I), S.fibreMk '' (A.level i t ∩ range T.toFun) := by
    rintro _ ⟨x, ⟨hx, hxT⟩, rfl⟩
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨a.2, ?_, _, ⟨⟨a.1, rfl⟩, hxT⟩, rfl⟩⟩
    exact hend i a hxT
  refine (finite_iUnion fun i => (toFinite _).biUnion fun t _ => ?_).subset hsub
  refine Subsingleton.finite ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc'⟩ := A.fibre_band i t 0
  have h1 : x ∈ {w | S'.fibres w c} := hc' ▸ hx.1
  have h2 : y ∈ {w | S'.fibres w c} := hc' ▸ hy.1
  exact hrel x hx.2 y hy.2 (S'.fibreMk_eq_iff.2 (S'.fibres.trans' h1 (S'.fibres.symm' h2)))

/-- **A system with rims off those of a system of the other fibration.** -/
theorem exists_radialSystem_disjoint {T' : S'.FibredTube} (hc : IsCommonTube T T')
    (hφ : S.IsTube T.p 1 φ) (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2))
    (A : TorusSystem S' T') :
    ∃ B : TorusSystem S T, IsRadialSystem φ B ∧ Disjoint (A.frame ∩ range T.toFun) B.frame := by
  obtain ⟨B, hB, hd⟩ := exists_radialSystem_avoiding hφ hT (finite_fibreMk_frame_inter hc A)
  refine ⟨B, hB, disjoint_left.2 fun x hx hxB => ?_⟩
  exact disjoint_left.1 hd ⟨x, ⟨hxB, hx.2⟩, rfl⟩ ⟨x, hx, rfl⟩

end Manifold3.SeifertIsotopy

end
