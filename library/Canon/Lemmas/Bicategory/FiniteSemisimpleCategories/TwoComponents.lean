/-
Categories graded by a set of two elements.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.MarkedModels

/-!
# A model with two simple objects

The finite semisimple categories graded by `Bool` have adjoints, a zero object and direct sums,
separable monads split among them, and they have the vector spaces in either degree as two
inequivalent simple objects.  They are the direct sum of two copies of the 2-category of finite
semisimple categories.

The categories concentrated in one of the two degrees are the two components without the sums
between them: all axioms hold but the existence of direct sums.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.Marked.finite_equivalenceClasses_of_finite`: with a finite
  set of labels there are finitely many simple objects up to equivalence.
* `CategoryTheory.FinSemisimpleLinCat.Marked.not_subsingleton_equivalenceClasses_boolGraded`:
  the categories graded by `Bool` have more than one.
* `CategoryTheory.FinSemisimpleLinCat.Marked.not_hasFiniteDirectSums_concentrated`: the vector
  spaces in the two degrees have no direct sum among the concentrated categories.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v

namespace CategoryTheory.FinSemisimpleLinCat.Marked

/-- Categories graded by `Bool`. -/
abbrev BoolGraded (k : Type v) [Field k] := Graded k Bool

variable (k : Type v) [Field k] [IsAlgClosed k]

/-- With finitely many labels there are finitely many simple objects up to equivalence: a simple
object is determined by the labels of its generator. -/
theorem finite_equivalenceClasses_of_finite (L : Type) [Finite L]
    (Q : ∀ C : FinSemisimpleLinCat.{v, v, v + 1} k, Marking L C → Prop) :
    Finite (Quot fun X Y : {X : Marked k L Q // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  refine Finite.of_injective (fun q l => ∀ A, q.out.1.marking.part l A) fun q q' hqq' => ?_
  rw [← q.out_eq, ← q'.out_eq]
  refine Quot.sound ?_
  have hX := q.out.2
  have hY := q'.out.2
  obtain ⟨S, -, -, hS⟩ := exists_generator_of_simple q.out.1
  obtain ⟨T, -, -, hT⟩ := exists_generator_of_simple q'.out.1
  have := (simple_id_iff q.out.1).1 hX
  have := (simple_id_iff q'.out.1).1 hY
  obtain ⟨e⟩ := nonempty_equivalence_of_simple_id (C := q.out.1.cat) (D := q'.out.1.cat)
  refine nonempty_equivalence e ?_ ?_ <;> intro l A hA
  · by_cases hs : q.out.1.marking.part l S
    · exact (cast (congrFun hqq' l) ((hS l).1 hs) : ∀ A, q'.out.1.marking.part l A) _
    · exact Marking.part_of_isZero _ _ (e.hom.functor.map_isZero ((hS l).2 hs A hA))
  · by_cases ht : q'.out.1.marking.part l T
    · exact (cast (congrFun hqq' l).symm ((hT l).1 ht) : ∀ A, q.out.1.marking.part l A) _
    · exact Marking.part_of_isZero _ _ (e.inv.functor.map_isZero ((hT l).2 ht A hA))

/-- The categories graded by `Bool` have a zero object and direct sums. -/
theorem hasFiniteDirectSums_boolGraded : HasFiniteDirectSums (BoolGraded k) :=
  hasFiniteDirectSums_graded k Bool

/-- Separable monads split among categories graded by `Bool`. -/
theorem exists_monadSplitting_boolGraded (a : BoolGraded k) (p : a ⟶ a) [MonObj p]
    (hp : IsSeparableMonad p) :
    ∃ (b : BoolGraded k) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
      IsSplitEpi S.adj.counit :=
  exists_monadSplitting (fun a _ _ _ hl _ _ hs => isGrading_comap a.prop hl hs) a p hp

/-- The vector spaces in the two degrees are inequivalent simple objects. -/
theorem not_subsingleton_equivalenceClasses_boolGraded :
    ¬ Subsingleton (Quot fun X Y : {X : BoolGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  intro hsub
  let deg : Quot (fun X Y : {X : BoolGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → Set Bool :=
    Quot.lift (fun X => {n | ∀ A, X.1.marking.part n A}) fun X Y ⟨e⟩ => by
      ext n
      refine ⟨fun h A => ?_, fun h A => ?_⟩
      · exact Y.1.marking.part_of_retract n (e.hom.property n _ (h (e.inv.obj.functor.obj A)))
          (NatTrans.app e.counit.inv.hom A) (NatTrans.app e.counit.hom.hom A)
          (congrArg (fun t : 𝟙 Y.1 ⟶ 𝟙 Y.1 => NatTrans.app t.hom A) e.counit.inv_hom_id)
      · exact X.1.marking.part_of_retract n (e.inv.property n _ (h (e.hom.obj.functor.obj A)))
          (NatTrans.app e.unit.hom.hom A) (NatTrans.app e.unit.inv.hom A)
          (congrArg (fun t : 𝟙 X.1 ⟶ 𝟙 X.1 => NatTrans.app t.hom A) e.unit.hom_inv_id)
  let obj : Bool → Quot (fun X Y : {X : BoolGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := fun n =>
    Quot.mk _ ⟨vecIn k n, (simple_id_iff _).2 (simple_id_fgModuleCat k)⟩
  have hm : true ∈ deg (obj false) :=
    Subsingleton.elim (obj true) (obj false) ▸ fun _ => Or.inl rfl
  exact not_isZero_vecPoint k ((hm (vecPoint k)).resolve_left Bool.noConfusion)

/-- Categories graded by `Bool` and concentrated in one degree. -/
abbrev Concentrated (k : Type v) [Field k] :=
  Marked k Bool fun _ M => M.IsGrading ∧ ∃ d, ∀ X, M.part (!d) X → IsZero X

/-- The concentrated categories have adjoints on both sides. -/
theorem hasAdjoints_concentrated {a b : Concentrated k} (f : a ⟶ b) : HasAdjoints f :=
  hasAdjoints (fun a => a.prop.1) f

/-- Separable monads split among the concentrated categories. -/
theorem exists_monadSplitting_concentrated (a : Concentrated k) (p : a ⟶ a) [MonObj p]
    (hp : IsSeparableMonad p) :
    ∃ (b : Concentrated k) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
      IsSplitEpi S.adj.counit :=
  exists_monadSplitting (fun a _ _ _ hl _ _ hs => ⟨isGrading_comap a.prop.1 hl hs,
    a.prop.2.imp fun _ hd _ hY => (IsZero.iff_id_eq_zero _).2
      (eq_zero_of_map_eq_zero hs _ ((hd _ hY).eq_of_src _ _))⟩) a p hp

/-- The vector spaces in one of the two degrees, as a concentrated category. -/
noncomputable abbrev vecConcentrated (d : Bool) : Concentrated k where
  cat := vecObj k
  marking := (vecIn k d).marking
  prop := ⟨(vecIn k d).prop, d, fun _ h => h.resolve_left (by simp)⟩

omit [IsAlgClosed k] in
/-- The vector spaces in the two degrees have no direct sum among the concentrated categories:
the degree that the sum lacks would have to vanish. -/
theorem not_hasFiniteDirectSums_concentrated : ¬ HasFiniteDirectSums (Concentrated k) := by
  intro h
  obtain ⟨S⟩ := h.nonempty_binaryDirectSum (vecConcentrated k false) (vecConcentrated k true)
  obtain ⟨d, hd⟩ := S.pt.prop.2
  have key : ∀ (ι : vecConcentrated k (!d) ⟶ S.pt) (π : S.pt ⟶ vecConcentrated k (!d)),
      IsEmpty (ι ≫ π ≅ 𝟙 (vecConcentrated k (!d))) := fun ι π => ⟨fun e => by
    have : π.obj.functor.Additive := π.obj.additive
    have hz : IsZero (ι.obj.functor.obj (vecPoint k)) :=
      hd _ (ι.property (!d) (vecPoint k) (Or.inl rfl))
    exact not_isZero_vecPoint k ((π.obj.functor.map_isZero hz).of_iso
      { hom := NatTrans.app e.inv.hom (vecPoint k)
        inv := NatTrans.app e.hom.hom (vecPoint k)
        hom_inv_id := congrArg (fun t : 𝟙 (vecConcentrated k (!d)) ⟶ 𝟙 _ =>
          NatTrans.app t.hom (vecPoint k)) e.inv_hom_id
        inv_hom_id := congrArg (fun t : ι ≫ π ⟶ ι ≫ π =>
          NatTrans.app t.hom (vecPoint k)) e.hom_inv_id })⟩
  cases d
  · exact (key S.ι₂ S.π₂).false S.ιπ₂
  · exact (key S.ι₁ S.π₁).false S.ιπ₁

end CategoryTheory.FinSemisimpleLinCat.Marked
