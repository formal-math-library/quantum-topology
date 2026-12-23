/-
Deformable diagrams have isotopic graphs.
-/
import Canon.Bridge.Proofs.CGP.Graph.Figure
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy

/-!
# Deformable diagrams have isotopic graphs

A closed diagram in normal form, moved into an oriented manifold by an orientation preserving
embedding of space, gives a closed embedded ribbon graph. Diagrams with one figure give isotopic
graphs, whatever the normal forms, and so do the ends of a smooth family of diagrams, so
deformable diagrams give isotopic graphs.

## Main definitions

* `RibbonGraphB.Diagram.Family.extend`: a family over the unit interval, over all times.

## Main results

* `RibbonGraphB.Diagram.IsDeformableTo.isIsotopic`: the graphs are isotopic.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram

open Canon (EmbeddedRibbonGraph ClosedEmbeddedRibbonGraph TangleEnd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A family over the unit interval with its time clamped smoothly to that interval. -/
def Family.extend {A B : Boundary C} (F : Family A B (Icc (0 : ℝ) 1)) : Family A B univ where
  graph := F.graph
  colouring := F.colouring
  strand r p := F.strand r (Real.smoothTransition p.1, p.2)
  framing r p := F.framing r (Real.smoothTransition p.1, p.2)
  plaque c p := F.plaque c (Real.smoothTransition p.1, p.2)
  strand_contDiffOn r := (F.strand_contDiffOn r).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩
  framing_contDiffOn r := (F.framing_contDiffOn r).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩
  plaque_contDiffOn c := (F.plaque_contDiffOn c).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩
  exists_diagram t _ := F.exists_diagram (Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : ℝ × ℝ × ℝ → M} {o : Manifold.Orientation I M}
  {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
  {Lab : ∀ {Γ : RibbonGraphB}, Γ.Colouring C → Γ.Labelling κ Coupon} {F : C → κ}
  {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

omit [FiniteDimensional ℝ E] in
/-- **The ends of a family have graphs one step of isotopy apart.** -/
theorem Family.exists_isotopyStep
    (G : Family (Boundary.empty : Boundary C) Boundary.empty univ)
    (hψ : IsEmbeddingOn I ψ univ) :
    ∃ (R₀ : (G.diagram 0 (mem_univ 0)).Realisation) (R₁ : (G.diagram 1 (mem_univ 1)).Realisation),
      ClosedEmbeddedRibbonGraph.IsotopyStep
        (R₀.embedded (Lab (G.diagram 0 (mem_univ 0)).colouring) hψ (subset_univ _)
          (not_isFree_empty _))
        (R₁.embedded (Lab (G.diagram 1 (mem_univ 1)).colouring) hψ (subset_univ _)
          (not_isFree_empty _)) := by
  obtain ⟨g, hgs, hg⟩ := G.exists_shearFamily
  obtain ⟨side, hside, hR⟩ := G.exists_sideFamily hgs hg
  choose R hRg hRs using hR
  have hS : ∀ r, ContDiff ℝ ∞ (G.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using G.strand_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (G.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using G.plaque_contDiffOn c)
  let band : Fin G.graph.ribbons → ℝ × ℝ → TangentBundle I M := fun r p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ ⟨G.strand r (p.1, dirParam (G.graph.dir r) p.2),
      side r (p.1, dirParam (G.graph.dir r) p.2)⟩
  have hband : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (band r) := fun r => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, dirParam (G.graph.dir r) p.2) :=
      contDiff_fst.prodMk ((contDiff_dirParam _).comp contDiff_snd)
    have h3 := ((hS r).comp hd).contMDiff.prodMk ((hside r).comp hd).contMDiff
    rw [chartedSpaceSelf_prod] at h3
    exact ((contMDiffOn_univ.1 hψ.smooth).contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3)
  have hbandR : ∀ s r t, (R s).band I ψ r t = band r (s, t) := fun s r t => by
    show tangentMap _ _ ψ ⟨G.strand r (s, dirParam _ t), (R s).side r (dirParam _ t)⟩ = _
    rw [hRs s]
    rfl
  let sq : Fin G.graph.coupons → ℝ × ℝ × ℝ → M := fun c p =>
    ψ (G.plaque c (p.1, g c p, p.2.2))
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (sq c) := fun c =>
    (contMDiffOn_univ.1 hψ.smooth).comp ((hP c).comp
      (contDiff_fst.prodMk ((hgs c).prodMk (contDiff_snd.comp contDiff_snd)))).contMDiff
  have hsqR : ∀ s c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (R s).coupon hψ (subset_univ _) c q = sq c (s, q) := fun s c q hq => by
    rw [(R s).coupon_eq hψ _ c ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq), hRg s]
    rfl
  refine ⟨R 0, R 1, fun i => band (Realisation.loopIndex (G.diagram 0 (mem_univ 0)) i).1,
    fun i => band (Realisation.edgeIndex (G.diagram 0 (mem_univ 0)) i).1, sq,
    fun i => hband _, fun i => (hband _).contMDiffOn, hsq, fun s => ?_, fun i t => ?_,
    fun i t _ => ?_, fun c q hq => ?_, ?_⟩
  · exact ⟨(R s).embedded (Lab (G.diagram s (mem_univ s)).colouring) hψ (subset_univ _)
      (not_isFree_empty _), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => hbandR s _ t, fun i t _ => hbandR s _ t, hsqR s⟩
  · exact (hbandR 0 _ t).symm
  · exact (hbandR 0 _ t).symm
  · exact (hsqR 0 c q hq).symm
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => hbandR 1 _ t, fun i t _ => hbandR 1 _ t, hsqR 1⟩

variable [T2Space M] [BoundarylessManifold I M] (hψ : IsEmbeddingOn I ψ univ)
  (ho : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o ψ p)
  (hcol : ∀ {Γ : RibbonGraphB} (K : Γ.Colouring C) (r), (Lab K).col r = F (K.ribbon r))
  (hlab : ∀ {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C) (K' : Γ'.Colouring C) (c c'),
    (∀ top, (Γ.legs c top).map (fun b => (K.ribbon b.1, Γ.upward b !top)) =
      (Γ'.legs c' top).map fun b => (K'.ribbon b.1, Γ'.upward b !top)) →
    Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c') → (Lab K).lab c = (Lab K').lab c')
include ho hcol hlab

/-- **Diagrams with one figure have isotopic graphs.** -/
theorem Realisation.isIsotopic_of_figure_eq (R : D.Realisation) (R' : D'.Realisation)
    (h : D.figure = D'.figure) :
    (R.embedded (Lab D.colouring) hψ (subset_univ _) D.not_isFree_empty).IsIsotopic
      (R'.embedded (Lab D'.colouring) hψ (subset_univ _) D'.not_isFree_empty) :=
  (Realisation.isCarriedBy_of_image_eq (D := D') (D' := D) F (fun r => hcol _ r)
    (fun r => hcol _ r) (fun c c' => hlab _ _ c c') R R' hψ (subset_univ _) D.not_isFree_empty
    (fun p _ => ho p) hψ (subset_univ _) D'.not_isFree_empty (fun p _ => ho p)
    (congrArg (Figure.image I ψ) h)).isIsotopic

/-- **Deformable diagrams have isotopic graphs.** -/
theorem IsDeformableTo.isIsotopic (h : D.IsDeformableTo D') (R : D.Realisation)
    (R' : D'.Realisation) :
    (R.embedded (Lab D.colouring) hψ (subset_univ _) D.not_isFree_empty).IsIsotopic
      (R'.embedded (Lab D'.colouring) hψ (subset_univ _) D'.not_isFree_empty) := by
  induction h with
  | refl D => exact R.isIsotopic_of_figure_eq hψ ho hcol hlab R' rfl
  | symm D D' _ ih => exact Relation.EqvGen.symm _ _ (ih R' R)
  | trans D D'' D' _ _ ih ih' =>
    obtain ⟨R''⟩ := exists_realisation D''
    exact (ih R R'').trans _ _ _ (ih' R'' R')
  | rel D D' h =>
    rcases h with h | h
    · exact R.isIsotopic_of_figure_eq hψ ho hcol hlab R' h
    obtain ⟨G, h₀, h₁⟩ := isDeformationStep_iff_exists_family.1 h
    obtain rfl : D = G.extend.diagram 0 (mem_univ 0) :=
      G.extend.eq_diagram _ (h₀.trans (by
        show G.shapeAt 0 = G.shapeAt (Real.smoothTransition 0)
        rw [Real.smoothTransition.zero]))
    obtain rfl : D' = G.extend.diagram 1 (mem_univ 1) :=
      G.extend.eq_diagram _ (h₁.trans (by
        show G.shapeAt 1 = G.shapeAt (Real.smoothTransition 1)
        rw [Real.smoothTransition.one]))
    obtain ⟨R₀, R₁, hstep⟩ := G.extend.exists_isotopyStep (Lab := Lab) hψ
    exact (Relation.EqvGen.trans _ _ _ (R.isIsotopic_of_figure_eq hψ ho hcol hlab R₀ rfl)
      (Relation.EqvGen.rel _ _ hstep)).trans _ _ _
        (R₁.isIsotopic_of_figure_eq hψ ho hcol hlab R' rfl)

end RibbonGraphB.Diagram

end
