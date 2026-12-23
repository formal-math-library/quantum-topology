import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.UniversalWords
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The 1-cells of restrictions that keep steps are coCartesian

A level diagram of the Morita 3-category is restricted along maps of subsets and of indices.  If
every step of the new indices is a step of the old ones, then the 1-cell of the restriction is
universal: its coordinates are Deligne products.

## Main results

* `ComparisonTheorems.TCPresentation.Points.Place.isUniversalHom_arrow`
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve

variable {k : Type w} [Field k]

namespace Points

variable {m a : ℕ}

/-- The 1-cell of a restriction that keeps steps has universal coordinates. -/
theorem Place.isUniversalHom_arrow {L : LevelData k m (Fin (a + 1))} (hL : L.IsMoritaLevel)
    {p q : Place.{u} m a} (v : p ⟶ q)
    (hv : ∀ s : Fin q.steps, Fin.val (v.index s.succ) = v.index s.castSucc + 1) :
    RexOp.IsUniversalHom (arrow (LevelHom.id L) v) := by
  induction v using Hom.ind with
  | _ φ f e α hα =>
    exact fun c => ((LevelPoint.stepWord p.cells e (L.pullback p.colourMap p.index) φ f
      c).isUniversalOn (hL.pullback _ _) (hv (e c).2)).congr fun c' => (hα c' c).symm

end Points

end ComparisonTheorems.TCPresentation
