/-
The Walker–Wang ground space is the skein module: proof.
-/
import Canon.LatticeConjectures.WalkerWang.Skein.Statements
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.LatticeConjectures.LabelsAlong
import Canon.Lemmas.LatticeConjectures.Skein.GroundProjectors
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Dimension
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Gaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Empty
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.LoopColour
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Reflected
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.TwinExists
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Detection
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Passage
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Spanned
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion

/-!
# Proof that the Walker–Wang ground space is the skein module

The manifold, or its mirror image on each component, is thickened from the one-skeleton: a chart
of a collar body of a thickened ribbon graph, slabs for the two-cells and balls for the
three-cells. The states of the configurations span the graphs of the collar, loops round the
slabs act on them as the loop operators, and the invariant of all graphs with the classes of the
configurations as values makes the skein module the quotient by the ground relations.

* `LatticeConjectures.walkerWang_groundSpace_equiv_skeinModule_proved`: the proof.
-/

open CategoryTheory TensorCat Set RibbonGraphB
open LatticeConjectures.Skein LatticeConjectures.Modular
open scoped Manifold ContDiff

-- the proof imports more of Mathlib than the statement, whose instances are the ones to be used
attribute [local instance 10000] FiniteDimensional.finiteDimensional_self

namespace LatticeConjectures

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The Walker–Wang ground space is the skein module.**

Route: the source gives no proof, only the framework of picture theories; departure: own proof.
The projections come from the nets of the curves (`Modular.loopOp_mul_admissibleProjection_eq`,
`Modular.netOperator_mul_eq_sum`, `Skein.projections_and_groundSpace_equiv_of_nets`). A cellulated
manifold has a system of a chart, slabs and balls (`Skein.ThickGraph.exists_isTopCellSystem`,
`Skein.exists_reflected_cellSystem`); reflecting components keeps the dimension
(`Reflection.finrank_groundSpace_curves_of_nets`). The states span
(`Skein.exists_coef_stateValue`) and probes tell them apart
(`Skein.exists_stateDetection_premodular`). A loop round a slab acts as the loop operator
(`Skein.map_unionGraph_slabRing_eq_loopColumn`) and strands pass through slabs by sliding over
the Kirby colour (`Skein.IsRegionInvariant.map_eq_of_isPassage`), so the quotient by the ground
relations is the skein module (`Skein.IsCellSystem.exists_invariant`,
`Skein.IsCellSystem.nonempty_groundQuotient_equiv_skeinModule`). -/
theorem walkerWang_groundSpace_equiv_skeinModule_proved (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ dir : (e : E) → {d : D // Γ.edge d = e},
      Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
        (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v))) ∧
    (∃ dir : E → D, Γ.IsBranching dir) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
          (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
            (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
            ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A)) ∧
        Nonempty (L.groundSpace T B b ≃ₗ[ℂ] RibbonSkein.skeinModule ℂ θ o) := by
  classical
  obtain ⟨h⟩ := hY
  refine ⟨bijective_labels_along T Γ, exists_isBranching Γ L.trivalent, fun b => ?_⟩
  have hbr := fun p s => loopOp_mul_admissibleProjection_eq (L := L) (T := T) (B := B) (b := b)
    L.trivalent p s
  have hfu := fun p s t => netOperator_mul_eq_sum (L := L) (B := B) (b := b) (s := s) (t := t)
    (act := fun q => decide (q = p)) (p₀ := p) fun q => decide_eq_true_iff
  refine ⟨(projections_and_groundSpace_equiv_of_nets hbr hfu).1, ?_⟩
  cases isEmpty_or_nonempty D
  · exact L.nonempty_groundSpace_equiv_skeinModule_of_isEmpty T B b θ h o
  have hmid := L.mid_ne_zero_of_hasPassage hL.1
  obtain ⟨σ, hσ, G, ι, hι, chart, slab, ball, hbase, htail, hs⟩ :=
    exists_reflected_cellSystem h o hmid
    (fun G => ThickGraph.exists_isTopCellSystem L hL hmid G)
    (fun σ hσ G => ThickGraph.exists_isTopCellSystem (Reflection.curves σ L hσ)
      ((Reflection.isCellulation_curves_iff σ L hσ).2 hL) hmid G)
    (fun σ hσ => ThickGraph.rootDart (Reflection.isBranching_branch Γ σ b.2 hσ)
      (Reflection.isTrivalent_map Γ σ L.trivalent))
    (fun σ hσ v => (ThickGraph.rootDart_spec (Reflection.isBranching_branch Γ σ b.2 hσ)
      (Reflection.isTrivalent_map Γ σ L.trivalent) v).1)
    (fun σ _ => Reflection.branch Γ σ b.1)
    (fun σ hσ e => (Reflection.isBranching_branch Γ σ b.2 hσ).1 e)
  obtain ⟨spl⟩ := exists_splittings hC hS
  set b' : {dir : E → D // (Reflection.map Γ σ).IsBranching dir} :=
    ⟨Reflection.branch Γ σ b.1, Reflection.isBranching_branch Γ σ b.2 hσ⟩
  have hbr' := fun p s => loopOp_mul_admissibleProjection_eq (L := Reflection.curves σ L hσ)
    (T := T) (B := B) (b := b') (Reflection.isTrivalent_map Γ σ L.trivalent) p s
  have hfu' := fun p s t => netOperator_mul_eq_sum (L := Reflection.curves σ L hσ) (B := B)
    (b := b') (s := s) (t := t) (act := fun q => decide (q = p)) (p₀ := p)
    fun q => decide_eq_true_iff
  have hspan := fun K hK => exists_coef_stateValue (b := b') hC
    (Coordinates.exists_label_iso hS) G (Reflection.curves σ L hσ) spl K hK
  have hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ,
      IsRegionInvariant ℂ θ G.collarBody f →
      ∀ c, (∀ v, T.IsAdmissibleAt (Reflection.map Γ σ) b'.1 c v) →
      ∀ p s (R : InManifold C spaceManifoldOrientation),
      R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ)
        (G.slabTube (Reflection.curves σ L hσ) p)
        (shapeFigure (slabRing (S s) true 2 0)) → _ :=
    fun _ hf _ hc _ _ _ hR => map_unionGraph_slabRing_eq_loopColumn (b := b') hC hS
      (Reflection.curves σ L hσ) spl htail (congrFun hbase) hf hc hR
  obtain ⟨e₁⟩ := (projections_and_groundSpace_equiv_of_nets hbr' hfu').2
  have := hC.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hcore : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G.compress (1 / 4) t) G.core G.core := fun t _ =>
    G.mapsTo_compress_core (by norm_num) (by norm_num) t
  have hmem : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨e₂⟩ := hs.nonempty_groundQuotient_equiv_skeinModule
    (B := B) (b := b') (L := Reflection.curves σ L hσ)
    (fun p => G.isSpaceChart_slabTube _ p) hC.2 spl (ribbonDim_eq_qdim hC hS) hspan
    hloop
    (fun K => hs.exists_isLooseIsotopic_core_collarBody
      (Reflection.isTrivalent_map Γ σ L.trivalent) K)
    (hs.exists_invariant T b' (Reflection.curves σ L hσ) B
      ((G.isEmbeddingFamily_compress (ε := 1 / 4) (by norm_num) (by norm_num)).mono
        (G.isOpen_bodyAt hmem) (G.bodyAt_subset_region hmem))
      ((G.mapsTo_compress_one (Reflection.isTrivalent_map Γ σ L.trivalent)
        (by norm_num) le_rfl).mono_left (G.bodyAt_subset_region hmem))
      (fun t _ => G.mapsTo_compress_bodyAt (by norm_num) (by norm_num) hmem t) hcore
      (fun c _ => support_spaceState_subset _ spl c)
      (fun c hc => by
        obtain ⟨f, hf, hfv⟩ := exists_stateDetection_premodular hC hS G b'.2
          (Reflection.curves σ L hσ).trivalent spl hc
        exact ⟨f, hf, hfv⟩)
      (coef := fun K => if hK : K.support ⊆ G.core then (hspan K hK).choose else 0)
      (fun f hf K hK => by
        rw [dif_pos hK]; exact (hspan K hK).choose_spec f hf)
      (fun f hf c hc p i d R hR => hs.exists_loop_of_labelled
        (fun p => G.isSpaceChart_slabTube _ p) hC hS (fun c _ => support_spaceState_subset _ spl c)
        hloop f hf c hc p i d R hR)
      fun g hg hm K K' hK => hg.map_eq_of_isPassage hm hC (sum_ribbonScalarDim_sq_ne_zero hC hS) hK)
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (Reflection.finrank_groundSpace_curves_of_nets hσ
    hbr hfu hbr' hfu').symm).trans (e₁.trans e₂)⟩

end LatticeConjectures
