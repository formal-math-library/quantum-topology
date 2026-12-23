/-
Embedded diagrams followed by a map.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# An embedded diagram followed by a map

A map that is differentiable along the image of an embedded diagram, and whose composite with the
embedding embeds, carries the embedded graph onto the graph embedded by the composite.

## Main results

* `RibbonGraphB.Diagram.Realisation.isCarriedBy_comp`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.Diagram.Realisation

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M]
  {κ : Type*} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}
  (Λ : D.graph.Labelling κ Coupon) {ψ : ℝ × ℝ × ℝ → N} {U U' : Set (ℝ × ℝ × ℝ)} {f : N → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **A map carries an embedded diagram onto the diagram embedded by the composite.** -/
theorem isCarriedBy_comp (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U)
    (hψ' : IsEmbeddingOn I' (f ∘ ψ) U') (hU' : D.support ⊆ U')
    (hfree : ∀ b, ¬ D.graph.IsFree b)
    (hf : ∀ p ∈ D.support, MDifferentiableAt I I' f (ψ p)) :
    Canon.EmbeddedRibbonGraph.IsCarriedBy f (R.embedded Λ hψ hU hfree).1
      (R.embedded Λ hψ' hU' hfree).1 := by
  have hband : ∀ (r : Fin D.graph.ribbons) (t : ℝ),
      D.strand r (dirParam (D.graph.dir r) t) ∈ D.support →
      ((R.band I' (f ∘ ψ) r t).2 : E') =
        Canon.differential I I' f (R.band I ψ r t).proj (R.band I ψ r t).2 := fun r t hp => by
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I' (f ∘ ψ) _ _ = _
    rw [mfderiv_comp _ (hf _ hp)
      ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds (hU hp))).mdifferentiableAt (by simp))]
    rfl
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun c => ⟨id, contDiff_id, bijOn_id _, fun _ _ => rfl, fun q hq => ?_⟩, fun i => ?_,
    fun i => ?_⟩
  · rw [Icc_prod_eq] at hq
    show f (R.coupon hψ hU c q) = R.coupon hψ' hU' c q
    rw [R.coupon_eq hψ hU c hq, R.coupon_eq hψ' hU' c hq]
    rfl
  · have hmem : ∀ t, D.strand (loopIndex D i).1 (dirParam (D.graph.dir (loopIndex D i).1) t) ∈
        D.support := fun t => D.strand_mem_support_or _ (Or.inl (loopIndex D i).2)
    refine ⟨Canon.CircleReparam.id, fun p => R.band I' (f ∘ ψ) (loopIndex D i).1 p.2,
      ⟨fun _ _ => rfl,
        ((R.embedded Λ hψ' hU' hfree).1.isFramedLinkBand.smooth i).comp hsnd |>.contMDiffOn,
        fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨hband _ t (hmem t), rfl⟩, fun u _ t h => h.elim⟩,
      fun u t => (R.embedded Λ hψ' hU' hfree).1.isFramedLinkBand.periodic i t⟩
    show LinearIndependent ℝ (M := E')
      ![mfderivWithin 𝓘(ℝ) I' (fun v => ((R.embedded Λ hψ' hU' hfree).1.loop i v).proj) univ t
        (1 : ℝ), _]
    rw [mfderivWithin_univ]
    exact (R.embedded Λ hψ' hU' hfree).1.isFramedLinkBand.independent i t
  · refine ⟨Canon.IntervalReparam.id, fun p => R.band I' (f ∘ ψ) (edgeIndex D i).1 p.2,
      fun _ _ => rfl,
      ((R.embedded Λ hψ' hU' hfree).1.smooth_edge i).comp hsnd.contMDiffOn fun p hp => hp.2,
      fun u _ t ht => ⟨rfl, (R.embedded Λ hψ' hU' hfree).1.independent_edge i t ht⟩,
      fun t ht => ⟨hband _ t (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht))), rfl⟩,
      fun u _ t _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩

end RibbonGraphB.Diagram.Realisation
