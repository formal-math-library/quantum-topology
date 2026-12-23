import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.TrivialAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Published2.InfinityCat.RestrictAlgebras

/-!
# Initial algebras over the little cubes

Equivalent algebras send the same edges to coCartesian edges.  So an initial algebra over the little
cubes in a symmetric monoidal infinity-category sends all edges to coCartesian edges, as the trivial
algebra does.

## Main results

* `ComplementaryLemmas.EnAlgebra.isCoCartesianEdge_app_iff_of_invStruct`
* `ComplementaryLemmas.EnAlgebra.isCoCartesianEdge_app_of_isHomInitial`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet hiding operadAlgebras

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

variable {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}

/-- The homotopy of a family of algebras lies over pointed finite sets. -/
theorem uncurry_algebras_comp {Z : SSet.{u}} (σ : Z ⟶ (operadAlgebras p q : SSet.{u})) :
    MonoidalClosed.uncurry (σ ≫ (operadAlgebras p q).ι) ≫ q = fst _ _ ≫ p := by
  have h : (operadAlgebras p q).ι ≫ (ihom O).map q = SSet.const (homVertexEquiv O NFin.{u} p) := by
    have h' : operadAlgebras p q ≤ fibre ((ihom O).map q) (homVertexEquiv O NFin.{u} p) :=
      inf_le_left
    rw [← Subcomplex.homOfLE_ι h', Category.assoc, fibre_ι_comp]
    rfl
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, h, comp_const]
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_uncurry]
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- Equivalent algebras send the same edges to coCartesian edges. -/
theorem isCoCartesianEdge_app_iff_of_invStruct (hq : IsCoCartesianFibration q)
    {A B : (operadAlgebras p q : SSet.{u}) _⦋0⦌} {e : Edge A B} (he : Nonempty e.InvStruct)
    (f : O _⦋1⦌) : IsCoCartesianEdge q (((homVertexEquiv _ _).symm A.1).app _ f) ↔
      IsCoCartesianEdge q (((homVertexEquiv _ _).symm B.1).app _ f) := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let e' : Edge A.1 B.1 := e.map (operadAlgebras p q).ι
  obtain ⟨h₀, h₁⟩ := CatTransfer.homVertexEquiv_symm_ends e'
  rw [← h₀, ← h₁]
  refine Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hq _ p ?_ (fun x => ?_) f
  · have h := uncurry_algebras_comp (SSet.yonedaEquiv.symm e.edge)
    rwa [SSet.yonedaEquiv_symm_comp] at h
  · rw [yonedaEquiv_component_uncurry]
    exact isCoCartesianEdge_of_invStruct q (he.map fun I =>
      ((I.map (operadAlgebras p q).ι).map (SSet.evalAt P x)).ofEq rfl)

/-- The map of a restricted algebra. -/
theorem homVertexEquiv_symm_restrictAlgebras {O' : SSet.{u}} {p' : O' ⟶ NFin.{u}} {j : O' ⟶ O}
    (hj : IsOperadMap p' p j) (A : (operadAlgebras p q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((Published2.restrictAlgebras hj q).app _ A).1 =
      j ≫ (homVertexEquiv _ _).symm A.1 := by
  have h : ((Published2.restrictAlgebras hj q).app _ A).1 =
    ((MonoidalClosed.pre j).app P).app _ A.1 := rfl
  rw [h, Equiv.symm_apply_eq, ← pre_app_homVertexEquiv, Equiv.apply_symm_apply]

/-- An initial algebra over the little cubes sends all edges to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isHomInitial {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ}
    {A : (littleCubesAlgebras n C : SSet.{u}) _⦋0⦌} (hA : IsHomInitial (littleCubesAlgebras n C) A)
    (e : (LittleCubesOperad.lift.{u} n) _⦋1⦌) :
    IsCoCartesianEdge C.proj (((homVertexEquiv _ _).symm A.1).app _ e) := by
  obtain ⟨F, hF, hi, hc⟩ := exists_trivialAlgebra C n
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have : Quasicategory (littleCubesAlgebras n C : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  obtain ⟨e', he'⟩ := (isStronglyInitial_of_isHomInitial hi).exists_invStruct
    (isStronglyInitial_of_isHomInitial hA)
  refine (isCoCartesianEdge_app_iff_of_invStruct hC he' e).1 ?_
  exact (Equiv.symm_apply_apply (homVertexEquiv _ _) F).symm ▸ hc e

end ComplementaryLemmas.EnAlgebra

end
