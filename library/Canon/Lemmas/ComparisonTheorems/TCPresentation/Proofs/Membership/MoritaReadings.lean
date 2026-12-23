/-
The diagrams of the Morita 3-category write the algebras of finite tensor categories and the
bimodules of finite bimodule categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellEquivalence
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.EndsLift
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.ChainTrans
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.Bimodule
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.Tensor

/-!
# The algebras that the diagrams of the Morita 3-category write

A diagram that is written by a collage is written by every equivalent collage.  Every diagram of the
Morita 3-category on a point is equivalent to that of a finite tensor category, and every one on an
edge to that of a finite bimodule category.  So these diagrams write the algebras of the finite
tensor categories and the bimodules of the finite bimodule categories.

## Main results

* `ComparisonTheorems.TCPresentation.exists_tensorReading`, `exists_bimoduleReading`.
-/

universe w

open CategoryTheory Simplicial SSet

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Published2.DuskinNerve (Diagram)

section Precomp

open Canon

variable {k : Type w} [Field k] {N : ℕ} {B B' : Collage k (Fin (N + 1))}
  {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)}

/-- A diagram that is written by a collage is written by every equivalent one. -/
def PointReading.precomp (ρ : PointReading B' X) (G : CollageHom B B')
    (hG : ∀ i j h, (G.app i j h).IsEquivalence) : PointReading B X :=
  let Ψ : CatTrans (pointDiagram B) (totalDiagram X) :=
    (pointTransFunctor.obj ((PointTrans.ofHom B B').obj G)).comp ρ.trans
  { size_eq := ρ.size_eq
    cell := fun s i => (G.restrict (chain s)).app _ _ _ ⋙ ρ.cell s i
    isRightExactLinear_cell := fun s i =>
      ((G.restrict (chain s)).rightExactLinear _ _ _).comp (ρ.isRightExactLinear_cell s i)
    isEquivalence_cell := fun s i =>
      have : ((G.restrict (chain s)).app (Fin.cast (ρ.size_eq s) i).castSucc
          (Fin.cast (ρ.size_eq s) i).succ Fin.castSucc_lt_succ.le).IsEquivalence := hG _ _ _
      have := ρ.isEquivalence_cell s i
      Functor.isEquivalence_trans _ _
    restrictIso := Ψ.naturality
    restrictIso_comp := Ψ.naturality_comp }

end Precomp

variable {k : Type w} [Field k]

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- Every diagram of the Morita 3-category on a point writes the algebra of a finite tensor
category. -/
theorem exists_tensorReading (B : Canon.Collage k (Fin 1)) (hB : B.IsMoritaDiagram) :
    ∃ C : TensorCat.FinTensorCat.{w, w, w + 1} k,
      Nonempty (PointReading B (HasRightExactComposition.strings (E := collage (.regular C))
        (hasRightExactComposition_single C))) := by
  obtain ⟨S, ⟨G⟩⟩ := Canon.exists_collageHom_point B hB
  refine ⟨.ofOther S, ⟨(tensorReading (.ofOther S)).precomp G fun i j h => ?_⟩⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  exact G.isEquivalence i

/-- Every diagram of the Morita 3-category on an edge writes the bimodule of a finite bimodule
category. -/
theorem exists_bimoduleReading (B : Canon.Collage k (Fin 2)) (hB : B.IsMoritaDiagram) :
    ∃ (C D : TensorCat.FinTensorCat.{w, w, w + 1} k) (N : TensorCat.FinBimodCat k C D),
      Nonempty (PointReading B (HasRightExactComposition.strings (E := collage N)
        (x := ![false, true]) (hasRightExactComposition_collage N))) := by
  choose S G using fun i => Canon.exists_collageHom_point _
    (Canon.Collage.IsMoritaDiagram.restrict _ hB (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom)
  obtain ⟨E, F, hF, hE⟩ := Canon.Collage.exists_lift_edge B (fun i => (S i).collage) fun i =>
    (G i).some
  obtain ⟨M, H, hH, -⟩ := Canon.exists_collageHom_edge E (hE 0).1 (hE 1).1
  refine ⟨.ofOther (S 0), .ofOther (S 1), .ofOther M, ⟨(bimoduleReading _).precomp (F.comp H) ?_⟩⟩
  intro i j h
  have := hF i j h
  have := hH i j h
  exact inferInstanceAs (F.app i j h ⋙ H.app i j h).IsEquivalence

end ComparisonTheorems.TCPresentation
