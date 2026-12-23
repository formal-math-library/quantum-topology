import Canon.Bridge.Proofs.DerivedGeometry.FiniteHomologySmall
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.CategoryTheory.Triangulated.GluedObjectsSmall
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall

/-!
# Coherent sheaves form a small set up to isomorphism

Suppose the evaluations of quasi-coherent sheaves at finitely many affine open points have fully
faithful right adjoints, detect zero together and keep, after pushing forward from one point, the
objects that another kills.  The morphisms of quasi-coherent sheaves then form small sets, and as
the coherent modules over each point are few, so are the coherent sheaves.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.

## Main results

* `DerivedGeometry.Prestack.locallySmall_qcoh_of_cover`;
* `DerivedGeometry.Prestack.exists_small_coherentObjects_of_cover`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (v : (DGAlgebra k) _⦋0⦌)

omit [CharZero k] in
/-- The homotopy category of the modules over a vertex has small morphism sets. -/
theorem locallySmall_underlying_modProj :
    LocallySmall.{u} (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  exact locallySmall_hoFunctor (exists_small_homSpace_moduleCategory R)

omit [CharZero k] in
/-- The coherent modules over a vertex form a small set up to isomorphism. -/
theorem essentiallySmall_coherent_at : ObjectProperty.EssentiallySmall.{u}
    (fun X : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}) =>
      ∃ x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
        (∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent) ∧ Nonempty (X ≅ hoObj x)) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := essentiallySmall_hasFiniteHomology R
  refine .of_le (Q := fun X : hoFunctor.obj (moduleCategory R) => ∃ M : SemifreeModule R.1.obj,
    (∀ n, M.toDGModule.HasFiniteHomology n) ∧ Nonempty (X ≅ hoObj (moduleObject R M))) ?_
  rintro X ⟨x, hx, hX⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R (moduleObject R M),
    moduleOf_moduleObject] at hx
  exact ⟨M, (hx (⟨0, Nat.one_pos⟩ : Fin 1)).2, hX⟩

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {κ : Type w} [Finite κ] {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  [∀ i, HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})) ℤ]
  [∀ i, Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i (n : ℤ), (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})) n).Additive]
  [∀ i, Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.CommShift ℤ]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.IsTriangulated]
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor ⊣ r i)
  (hzero : ∀ X, (∀ i, IsZero ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) →
    IsZero X)
  (hker : ∀ i j X, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj X) →
    IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj
      ((r i).obj ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X))))

include adj hzero hker

/-- Quasi-coherent sheaves have small morphism sets, given the evaluations on a finite cover. -/
theorem locallySmall_qcoh_of_cover :
    LocallySmall.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
  have := fun i => locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ (y i))
  locallySmall_of_localisations adj hzero hker

/-- The coherent sheaves form a small set up to isomorphism, given the evaluations on a finite
cover by affine opens. -/
theorem exists_small_coherentObjects_of_cover (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1) :
    ∃ (ι : Type u) (g : ι → (coherentSheaves Z) _⦋0⦌),
      ∀ s ∈ coherentObjects Z, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s) := by
  have := fun i => locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ (y i))
  have := fun i => essentiallySmall_coherent_at ((dgPoints.algebra Z).app _ (y i))
  obtain ⟨Q, hQ, hle⟩ := (essentiallySmall_of_localisations adj hzero hker fun i X =>
    ∃ x : (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) _⦋0⦌,
      (∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent) ∧
        Nonempty (X ≅ hoObj x)).exists_small_le'
  let S := {q : Subtype Q // ∃ s : (coherentSheaves Z) _⦋0⦌, Nonempty (hoObj s.1 ≅ q.1)}
  refine ⟨Shrink.{u} S, fun i => ((equivShrink.{u} S).symm i).2.choose, fun s hs => ?_⟩
  obtain ⟨q, hq, ⟨e⟩⟩ := hle (hoObj s) fun i =>
    ⟨(underlyingEvaluation Z (y i)).app _ s,
      fun a => ⟨hs.1.imp fun _ => Exists.imp fun _ h n hn => h (y i) (hy i) a n hn,
        hs.2 (y i) (hy i) a⟩, ⟨Iso.refl _⟩⟩
  have hs' : s ∈ (InfinityCat.fullSubcomplex (QCoh Z : SSet.{u + 1})
      (coherentObjects Z)).obj (op ⦋0⦌) := (vertex_mem_fullSubcomplex_iff s).2 hs
  let p : S := ⟨⟨q, hq⟩, ⟨s, hs'⟩, ⟨e⟩⟩
  refine ⟨equivShrink.{u} S p, ?_⟩
  obtain ⟨e'⟩ := p.2.choose_spec
  exact ⟨eqToIso (congrArg (fun p : S => hoObj p.2.choose.1)
    ((equivShrink.{u} S).symm_apply_apply p)) ≪≫ e' ≪≫ e.symm⟩

end Prestack

end DerivedGeometry

end
