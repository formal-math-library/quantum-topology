/-
Ribbon graphs that differ only in a cube have common surroundings: the proof.
-/
import Canon.Export.Skein.ExistsCommonSurroundings.Statements
import Canon.Lemmas.Export.Skein.Proofs.CutSurroundings

/-!
# Proof of the common surroundings
-/

open CategoryTheory RibbonGraphB

noncomputable section

universe v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A deformation of closed ribbon graphs is an isotopy of the graphs with no marked ribbons. -/
theorem eqvGen_isMarkedStep_elim0 {G G' : Diagram (∅ : Boundary C) ∅} (h : G.IsDeformableTo G') :
    Relation.EqvGen IsMarkedStep
      (⟨G, Fin.elim0⟩ : Σ Λ : Diagram (∅ : Boundary C) ∅, Fin 0 → Fin Λ.graph.ribbons)
      ⟨G', Fin.elim0⟩ := by
  induction h with
  | rel E E' e =>
    exact .rel _ _ (e.imp (fun e => ⟨e, fun i => i.elim0⟩) fun e => ⟨e, fun i => i.elim0⟩)
  | refl E => exact .refl _
  | symm E E' _ ih => exact .symm _ _ ih
  | trans E E' E'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Proof of `Export.exists_common_surroundings`.

Route: the graphs deform into stacks of one diagram, slabs of
common vertical ribbons beside a small copy of their parts, and one diagram; the slabs are
conjugate by common diagrams to juxtapositions, whose vertical ribbons are turned round by the
zigzag and the braiding into the turned row of the source, and the two outer diagrams deform into
drawings of expressions (`Export.exists_drawn_surroundings`). -/
theorem exists_common_surroundings_proved {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (hn : 0 < n)
    (G : Fin n → RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅) (s t : List (C × Bool))
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (D : Fin n → RibbonDiagramB C
      (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
      (t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
    (hG : IsDrawnInSpaceCube ε D G) :
    ∃ (b : RibbonDiagramB C FreeMonoidalCategory.unit
        ((s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)))
      (a : RibbonDiagramB C
        ((t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
        FreeMonoidalCategory.unit),
      ∀ i, ∃ (G' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
          (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0),
        Depicts ((b.comp ((D i).tensor (RibbonDiagramB.id _))).comp a) G' Fin.elim0 (G i) L
          Fin.elim0 := by
  choose E E' hdef hfig hin using hG.2.1
  obtain ⟨b, a, hab⟩ := exists_drawn_surroundings ⟨0, hn⟩ G s t D E E' hdef hfig
    ⟨hG.1, hin, hG.2.2⟩
  refine ⟨b, a, fun i => ?_⟩
  obtain ⟨G', hG', hGG'⟩ := hab i
  let L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0 :=
    { toFun := Fin.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0
      framing := Fin.elim0
      contDiff_framing' := fun i => i.elim0
      periodic_framing' := fun i => i.elim0
      not_tangent' := fun i => i.elim0 }
  refine ⟨G', L, hG', fun i => i.elim0, fun i => i.elim0, G i, Fin.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩, eqvGen_isMarkedStep_elim0 hGG'⟩
  exact Prod.ext (Set.sep_eq_self_iff_mem_true.2 fun z _ j => j.elim0) rfl

end Export

end
