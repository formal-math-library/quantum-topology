import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.EquivariantNorm
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Algebra
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Families of commutative algebras

## Main results

* `ComplementaryLemmas.InducedTuple.comp_commAlgebraForget`: the underlying objects of a family.
* `ComplementaryLemmas.InducedTuple.isCocartesianEdge_commAlgebraFamily`: a family sends inert maps to
  coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

noncomputable section

namespace ComplementaryLemmas.InducedTuple

variable {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}} {B : SSet.{u}}
  (A : B ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u}))

/-- The underlying objects of a family of commutative algebras. -/
theorem comp_commAlgebraForget : A ≫ commAlgebraForget q ≫ underlyingι q =
    lift (const (finStarVertex 1)) (𝟙 _) ≫ commAlgebraFamily A := by
  have h : commAlgebraForget q ≫ underlyingι q = (operadAlgebras (𝟙 finPointedNerve.{u}) q).ι ≫
      pullback.fst _ _ ≫ lift (const (finStarVertex 1)) (𝟙 _) ≫ (ihom.ev _).app O :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
  rw [h, commAlgebraFamily, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    Category.assoc]

/-- A family of commutative algebras sends inert maps to coCartesian edges. -/
theorem isCocartesianEdge_commAlgebraFamily (b : B _⦋0⦌) {f : finPointedNerve.{u} _⦋1⦌}
    (hf : FinPointed.inert f.down.hom) :
    IsCocartesianEdge q ((commAlgebraFamily A).app _ (f, B.σ 0 b)) := by
  have h := (ArrowVertex.mem_largestWith_zero.1 (A.app _ b).2 f
    ⟨hf, isCocartesianEdge_iff.2 (InfinityCat.isCoCartesianEdge_id f)⟩).2
  have e : relativeFunctorSpace.toHom (A.app _ b).1 =
      lift (𝟙 _) (const b) ≫ commAlgebraFamily A :=
    homOfVertex_app (A ≫ (operadAlgebras (𝟙 finPointedNerve.{u}) q).ι ≫ pullback.fst _ _) b
  rw [e] at h
  refine (congrArg (fun y : B _⦋1⦌ => (commAlgebraFamily A).app _ (f, y)) ?_) ▸ h
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => B.map θ.op b) (Subsingleton.elim _ _)

end ComplementaryLemmas.InducedTuple
