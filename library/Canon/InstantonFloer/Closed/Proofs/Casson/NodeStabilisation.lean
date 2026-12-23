/-
Standard stabilisations of Heegaard splittings exist.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Moves
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Joined

/-!
# Standard stabilisations of splittings exist

The sides of a node are pierced by a plane chart in which they are half-spaces; the bend of a
birth there is the low side of a node of the next genus, and a homeomorphism carries a standard
stabilisation of the sides onto it. So every closed connected oriented three-manifold has a
splitting of genus at least two that stabilises twice to splittings.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_node_stabilisation`
* `FarTopology.InstantonClosed.Casson.exists_twice_stabilised`
-/

noncomputable section

open Set Topology Canon
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

/-- A homeomorphism carries a standard stabilisation to one. -/
theorem isStabilisation_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {U V U' V' : Set M} (h : CassonHeegaard.IsStabilisation U V U' V') (e : M ≃ₜ N) :
    CassonHeegaard.IsStabilisation (e '' U) (e '' V) (e '' U') (e '' V') := by
  obtain ⟨φ, hφ, hU, hV, rfl, rfl⟩ := h
  refine ⟨e ∘ φ, e.isOpenEmbedding.comp hφ, ?_, ?_, ?_, ?_⟩
  · rw [preimage_comp, e.preimage_image, hU]
  · rw [preimage_comp, e.preimage_image, hV]
  · rw [image_union, image_comp]
  · rw [e.image_closure, image_sdiff e.injective, image_comp]

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]

/-- The sides of a node have a standard stabilisation, which a homeomorphism carries onto the
sides of a node of the next genus. -/
theorem exists_node_stabilisation (N : SplittingNode M) :
    ∃ (N' : SplittingNode M) (U V : Set M.carrier) (φ : M.carrier ≃ₜ M.carrier),
      N'.genus = N.genus + 1 ∧
      CassonHeegaard.IsStabilisation (closure N.middle.lowSide) N.middle.lowSideᶜ U V ∧
      φ '' U = closure N'.middle.lowSide ∧ φ '' V = N'.middle.lowSideᶜ := by
  obtain ⟨K₁, K₂, φ, μ, -, -, -, -, hφ, hinj, -, hφ₂, -, -⟩ :=
    Bridge.exists_isStabilisation (Bridge.isSmoothHeegaardSplitting_node N)
  obtain ⟨e₀, he₀, he₀t, -, he₀φ⟩ := Bridge.Stable.exists_chart_of_isLocalDiffeomorph hφ hinj
  set e := e₀.transHomeomorph Bridge.HeegaardStable.modelCoord.symm
  have het : e.target = univ := by simp [e, he₀t]
  have hsymm : ∀ p, e.symm p = φ (Bridge.HeegaardStable.modelCoord p) := fun p => by
    simp [e, he₀φ]
  set U := N.middle.lowSide
  have hU : ∀ x ∈ e.source, (x ∈ U ↔ BirthModel.flat 1 (-1) (e x) < 0) := fun x hx => by
    have h2 := Set.ext_iff.1 hφ₂ (Bridge.HeegaardStable.modelCoord (e x))
    rw [mem_preimage, mem_compl_iff, ← hsymm, e.left_inv hx, mem_ofPred_eq,
      (Bridge.HeegaardStable.modelCoord_apply (e x)).2.2] at h2
    rw [← not_iff_not, h2, not_lt]
    exact mul_nonneg_iff_of_pos_left Bridge.HeegaardStable.scale_pos
  set W : Set M.carrier :=
    {x | (x ∈ e.source ∧ BirthModel.height 1 (-1) 0 (e x) < 0) ∨ (x ∉ e.source ∧ x ∈ U)}
  have hin : ∀ x ∈ e.source, (x ∈ U ↔ BirthModel.flat 1 (-1) (e x) < 0) ∧
      (x ∈ W ↔ BirthModel.height 1 (-1) 0 (e x) < 0) := fun x hx => ⟨hU x hx, by simp [W, hx]⟩
  have hout : ∀ x ∉ e.source, (x ∈ W ↔ x ∈ U) := fun x hx => by simp [W, hx]
  obtain ⟨N', hg, hW⟩ := Bridge.Stable.IsBend.exists_node
    (show IsFlowMovable 3 U U from .refl)
    ⟨e, transHomeomorph_mem_maximalAtlas_of_contDiff he₀ _
      Bridge.HeegaardStable.contDiff_modelCoord_symm Bridge.HeegaardStable.contDiff_modelCoord,
      het ▸ subset_univ _, hin, hout⟩
  obtain ⟨f, -, hf⟩ := Gauge.SplittingTorsion.exists_homeomorph_of_isFlowMovable hW
  have hbend : IsBirthBend U W :=
    ⟨e, 1, -1, one_pow 2, by norm_num, by norm_num, het ▸ subset_univ _, hin, hout⟩
  obtain ⟨ψ, -, A, B, hst, hA, hB⟩ := hbend.exists_isStabilisation M.orientation
    N.middle.closure_compl_closure_lowSide
  refine ⟨N', A, B, ψ.trans f, hg, hst, ?_, ?_⟩
  · rw [show ⇑(ψ.trans f) = f ∘ ψ from rfl, image_comp, hA, f.image_closure, hf]
  · rw [show ⇑(ψ.trans f) = f ∘ ψ from rfl, image_comp, hB, f.image_closure,
      image_compl_eq f.bijective,
      f.image_closure, hf, N'.middle.closure_compl_closure_lowSide]

/-- A splitting carried onto the sides of a node stabilises to one carried onto the sides of a
node of the next genus. -/
theorem exists_stabilisation_of_node (N : SplittingNode M) {U V : Set M.carrier}
    (φ : M.carrier ≃ₜ M.carrier) (hU : φ '' U = closure N.middle.lowSide)
    (hV : φ '' V = N.middle.lowSideᶜ) :
    ∃ (N' : SplittingNode M) (U' V' : Set M.carrier) (ψ : M.carrier ≃ₜ M.carrier),
      N'.genus = N.genus + 1 ∧ CassonHeegaard.IsStabilisation U V U' V' ∧
      IsHeegaardSplitting (N.genus + 1) U' V' ∧
      ψ '' U' = closure N'.middle.lowSide ∧ ψ '' V' = N'.middle.lowSideᶜ := by
  obtain ⟨N', A, B, χ, hg, hst, hA, hB⟩ := exists_node_stabilisation N
  have h := isStabilisation_image hst φ.symm
  simp only [← hU, ← hV, ← image_comp, Homeomorph.symm_comp_self, image_id] at h
  have hA' : (φ.trans χ) '' (φ.symm '' A) = closure N'.middle.lowSide := by
    simp [← hA, ← image_comp, Function.comp_def]
  have hB' : (φ.trans χ) '' (φ.symm '' B) = N'.middle.lowSideᶜ := by
    simp [← hB, ← image_comp, Function.comp_def]
  refine ⟨N', _, _, φ.trans χ, hg, h, ?_, hA', hB'⟩
  have := N'.isHeegaardSplitting_lowSide.image (φ.trans χ).symm
  simpa [hg, ← hA', ← hB', ← image_comp, Function.comp_def] using this

variable (M) in
/-- A closed connected oriented three-manifold has a splitting of genus at least two with two
successive standard stabilisations that are splittings, the last one the sides of a node. -/
theorem exists_twice_stabilised :
    ∃ (g : ℕ) (U₀ V₀ U₁ V₁ : Set M.carrier) (N : SplittingNode M), 2 ≤ g ∧
      IsHeegaardSplitting g U₀ V₀ ∧ IsHeegaardSplitting (g + 1) U₁ V₁ ∧ N.genus = g + 1 + 1 ∧
      CassonHeegaard.IsStabilisation U₀ V₀ U₁ V₁ ∧
      CassonHeegaard.IsStabilisation U₁ V₁ (closure N.middle.lowSide) N.middle.lowSideᶜ := by
  obtain ⟨f, X, hf, -⟩ := exists_isMorseFunction_isGradientLike 3 M.carrier
  obtain ⟨N, -⟩ := hf.exists_isMiddleOf (M := M)
  obtain ⟨N₁, _, _, _, h₁, -, -, -⟩ := exists_node_stabilisation N
  obtain ⟨N₂, _, _, _, h₂, -, -, -⟩ := exists_node_stabilisation N₁
  obtain ⟨N₃, U₁, V₁, ψ, h₃, hst₁, hs₁, hU₁, hV₁⟩ := exists_stabilisation_of_node N₂
    (Homeomorph.refl M.carrier) (image_id _) (image_id _)
  obtain ⟨N₄, U, V, χ, h₄, hst₂, -, hU, hV⟩ := exists_stabilisation_of_node N₃ ψ hU₁ hV₁
  refine ⟨N₂.genus, _, _, χ '' U₁, χ '' V₁, N₄, by omega, N₂.isHeegaardSplitting_lowSide.image χ,
    hs₁.image χ, by omega, isStabilisation_image hst₁ χ, ?_⟩
  have h := isStabilisation_image hst₂ χ
  rwa [hU, hV] at h

end FarTopology.InstantonClosed.Casson
