/-
Three bicategories, each missing one property of finite semisimple 2-categories.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Marked

/-!
# Models missing one axiom of a finite semisimple 2-category

All three have finite semisimple categories of 1-morphisms, a zero object and direct sums.

* `Marked.WithClass k`: categories with one marked class.  Separable monads split and there are at
  most two simple objects, but the identity functor from the class of zero objects to the class
  of all objects has no adjoint.
* `Marked.NatGraded k`: categories graded by `ℕ`.  Adjoints exist and separable monads split, but
  the vector spaces in each degree are pairwise inequivalent simple objects.
* `Marked.BalancedGraded k`: categories graded by `Bool` with both parts zero or neither.
  Adjoints exist and there is no simple object, but the projection of two copies of the vector
  spaces to one of them is a separable monad that does not split.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type v} [Field k] {L : Type} {C D : FinSemisimpleLinCat.{v, v, v + 1} k}

attribute [local instance] prodPreadditive prodLinear

/-- The category of finite-dimensional vector spaces. -/
noncomputable def vecObj (k : Type v) [Field k] : FinSemisimpleLinCat.{v, v, v + 1} k :=
  fgModuleCatObject k

/-- The one-dimensional space. -/
noncomputable def vecPoint (k : Type v) [Field k] : (vecObj k).carrier :=
  FGModuleCat.of k k

/-- The one-dimensional space is not zero. -/
theorem not_isZero_vecPoint (k : Type v) [Field k] : ¬ IsZero (vecPoint k) :=
  have := simple_fgModuleCat_self k
  Simple.not_isZero (FGModuleCat.of k k)

namespace Marking

/-- A marking of the zero category is a grading. -/
theorem isGrading_of_isZero (M : Marking L C) (h : ∀ X : C, IsZero X) : M.IsGrading where
  eq_zero _ _ _ A _ _ _ f := (h A).eq_of_src f 0
  generating X := IsSumRetractOf.of_isZero (h X)

variable [IsAlgClosed k]

open ZeroObject in
/-- A product of gradings is a grading. -/
theorem isGrading_prod {M : Marking L C} {N : Marking L D} (hM : M.IsGrading) (hN : N.IsGrading) :
    (M.prod N).IsGrading where
  eq_zero l m h A B hA hB f := Prod.ext (hM.eq_zero l m h _ _ hA.1 hB.1 f.1)
    (hN.eq_zero l m h _ _ hA.2 hB.2 f.2)
  generating X := by
    have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
    have : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
    obtain ⟨n, A, π, ι, hA, hsum⟩ := (hM.generating X.1).exists_fin
    obtain ⟨m, B, σ, τ, hB, hsum'⟩ := (hN.generating X.2).exists_fin
    refine IsSumRetractOf.mk_of_ne_zero (C := C.carrier × D.carrier)
      (Sum.elim (fun i => (A i, (0 : D))) fun j => ((0 : C), B j))
      (fun | .inl i => (π i, 0) | .inr j => (0, σ j))
      (fun | .inl i => (ι i, 0) | .inr j => (0, τ j))
      (fun j _ => ?_) ?_
    · rcases j with i | j
      · exact (hA i).imp fun l hl => ⟨hl, N.part_of_isZero l (isZero_zero D)⟩
      · exact (hB j).imp fun l hl => ⟨M.part_of_isZero l (isZero_zero C), hl⟩
    · rw [Fintype.sum_sum_type]
      refine Prod.ext ?_ ?_
      · refine (congrArg₂ (· + ·) Prod.fst_sum Prod.fst_sum).trans ?_
        change ∑ i, π i ≫ ι i + ∑ _j, (0 : X.1 ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ X.1) = _
        simp [hsum]
      · refine (congrArg₂ (· + ·) Prod.snd_sum Prod.snd_sum).trans ?_
        change ∑ _i, (0 : X.2 ⟶ (0 : D)) ≫ (0 : (0 : D) ⟶ X.2) + ∑ j, σ j ≫ τ j = _
        simp [hsum']

open ZeroObject in
/-- A product of balanced gradings is balanced. -/
theorem isBalanced_prod {M : Marking L C} {N : Marking L D} (hM : M.IsBalanced)
    (hN : N.IsBalanced) : (M.prod N).IsBalanced where
  toIsGrading := isGrading_prod hM.toIsGrading hN.toIsGrading
  isZero_of_isZero l m h X hX := by
    have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
    have : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
    have h₁ : ∀ Y, M.part l Y → IsZero Y := fun Y hY => (IsZero.iff_id_eq_zero _).2
      (congrArg (fun t : (Y, (0 : D)) ⟶ (Y, (0 : D)) => t.1)
        ((IsZero.iff_id_eq_zero _).1 (h (Y, 0) ⟨hY, N.part_of_isZero l (isZero_zero D)⟩)))
    have h₂ : ∀ Y, N.part l Y → IsZero Y := fun Y hY => (IsZero.iff_id_eq_zero _).2
      (congrArg (fun t : ((0 : C), Y) ⟶ ((0 : C), Y) => t.2)
        ((IsZero.iff_id_eq_zero _).1 (h (0, Y) ⟨M.part_of_isZero l (isZero_zero C), hY⟩)))
    exact (IsZero.iff_id_eq_zero _).2 (Prod.ext
      ((hM.isZero_of_isZero l m h₁ _ hX.1).eq_of_src _ _)
      ((hN.isZero_of_isZero l m h₂ _ hX.2).eq_of_src _ _))

end Marking

namespace Marked

/-- Categories with one marked class of objects. -/
abbrev WithClass (k : Type v) [Field k] := Marked k PUnit.{1} fun _ _ => True

/-- Categories graded by a set. -/
abbrev Graded (k : Type v) [Field k] (L : Type) := Marked k L fun _ M => M.IsGrading

/-- Categories graded by `ℕ`. -/
abbrev NatGraded (k : Type v) [Field k] := Graded k ℕ

/-- Categories with a balanced grading by `Bool`. -/
abbrev BalancedGraded (k : Type v) [Field k] := Marked k Bool fun _ M => M.IsBalanced

variable {Q : ∀ C : FinSemisimpleLinCat.{v, v, v + 1} k, Marking L C → Prop}

/-- The adjunction of functors under an adjunction of marked functors. -/
def adjunctionObj {a b : Marked k L Q} {F : a ⟶ b} {G : b ⟶ a}
    (adj : Bicategory.Adjunction F G) : Bicategory.Adjunction F.obj G.obj where
  unit := adj.unit.hom
  counit := adj.counit.hom
  left_triangle := by
    have h := congrArg InducedCategory.Hom.hom ((leftZigzag_eq _ _).symm.trans adj.left_triangle)
    rw [leftZigzag_eq]
    exact h
  right_triangle := by
    have h := congrArg InducedCategory.Hom.hom ((rightZigzag_eq _ _).symm.trans adj.right_triangle)
    rw [rightZigzag_eq]
    exact h

variable (k) [IsAlgClosed k]

/-- Categories with one marked class have a zero object and direct sums. -/
theorem hasFiniteDirectSums_withClass : HasFiniteDirectSums (WithClass k) :=
  hasFiniteDirectSums (fun _ _ _ => trivial) fun _ _ => trivial

/-- Categories graded by a set have a zero object and direct sums. -/
theorem hasFiniteDirectSums_graded (L : Type) : HasFiniteDirectSums (Graded k L) :=
  hasFiniteDirectSums (fun _ M h => M.isGrading_of_isZero h)
    fun a b => Marking.isGrading_prod a.prop b.prop

/-- Categories graded by `ℕ` have a zero object and direct sums. -/
theorem hasFiniteDirectSums_natGraded : HasFiniteDirectSums (NatGraded k) :=
  hasFiniteDirectSums_graded k ℕ

/-- Balanced graded categories have a zero object and direct sums. -/
theorem hasFiniteDirectSums_balancedGraded : HasFiniteDirectSums (BalancedGraded k) :=
  hasFiniteDirectSums (fun _ M h => ⟨M.isGrading_of_isZero h, fun _ _ _ X _ => h X⟩)
    fun a b => Marking.isBalanced_prod a.prop b.prop

variable {k} in
omit [IsAlgClosed k] in
/-- An equivalence of categories whose two functors preserve the parts is an equivalence of
marked categories. -/
theorem nonempty_equivalence {a b : Marked k L Q} (e : Bicategory.Equivalence a.cat b.cat)
    (h : preserving a b e.hom) (h' : preserving b a e.inv) :
    Nonempty (Bicategory.Equivalence a b) := by
  let f : a ⟶ b := ⟨e.hom, h⟩
  let g : b ⟶ a := ⟨e.inv, h'⟩
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (ObjectProperty.isoMk _ e.unit : 𝟙 a ≅ f ≫ g) (ObjectProperty.isoMk _ e.counit : g ≫ f ≅ 𝟙 b)⟩

/-- Categories with one marked class have at most two simple objects up to equivalence. -/
theorem finite_equivalenceClasses_withClass :
    Finite (Quot fun X Y : {X : WithClass k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  refine Finite.of_injective (fun q => ∀ A, q.out.1.marking.part PUnit.unit A) fun q q' hqq' => ?_
  rw [← q.out_eq, ← q'.out_eq]
  refine Quot.sound ?_
  have hX := q.out.2
  have hY := q'.out.2
  obtain ⟨S, -, -, hS⟩ := exists_generator_of_simple q.out.1
  obtain ⟨T, -, -, hT⟩ := exists_generator_of_simple q'.out.1
  have := (simple_id_iff q.out.1).1 hX
  have := (simple_id_iff q'.out.1).1 hY
  obtain ⟨e⟩ := nonempty_equivalence_of_simple_id (C := q.out.1.cat) (D := q'.out.1.cat)
  refine nonempty_equivalence e ?_ ?_ <;> rintro ⟨⟩ A hA
  · by_cases hs : q.out.1.marking.part PUnit.unit S
    · exact (cast hqq' ((hS _).1 hs) : ∀ A, q'.out.1.marking.part PUnit.unit A) _
    · exact Marking.part_of_isZero _ _ (e.hom.functor.map_isZero ((hS _).2 hs A hA))
  · by_cases ht : q'.out.1.marking.part PUnit.unit T
    · exact (cast hqq'.symm ((hT _).1 ht) : ∀ A, q.out.1.marking.part PUnit.unit A) _
    · exact Marking.part_of_isZero _ _ (e.inv.functor.map_isZero ((hT _).2 ht A hA))

/-- Separable monads split among categories with one marked class. -/
theorem exists_monadSplitting_withClass (a : WithClass k) (p : a ⟶ a) [MonObj p]
    (hp : IsSeparableMonad p) :
    ∃ (b : WithClass k) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
      IsSplitEpi S.adj.counit :=
  exists_monadSplitting (fun _ _ _ _ _ _ _ _ => trivial) a p hp

omit [IsAlgClosed k] in
/-- A functor between categories with one marked class without a right adjoint. -/
theorem exists_not_hasAdjoints_withClass :
    ∃ (a b : WithClass k) (f : a ⟶ b), ¬ HasAdjoints f := by
  let a : WithClass k :=
    ⟨vecObj k, ⟨fun _ X => IsZero X, fun _ _ h => h.isZero⟩, trivial⟩
  let b : WithClass k :=
    ⟨vecObj k, ⟨fun _ _ => True, fun _ _ _ => trivial⟩, trivial⟩
  refine ⟨a, b, ⟨𝟙 (vecObj k), fun _ _ _ => trivial⟩, ?_⟩
  rintro ⟨⟨g, ⟨adj⟩⟩, -⟩
  have h := (triangle_app (adjunctionObj adj)).1 (vecPoint k)
  have hz := g.property PUnit.unit (vecPoint k) trivial
  rw [hz.eq_of_tgt (NatTrans.app (adjunctionObj adj).unit (vecPoint k)) 0] at h
  exact not_isZero_vecPoint k
    ((IsZero.iff_id_eq_zero _).2 (h.symm.trans zero_comp))

/-- The categories graded by `ℕ` have adjoints on both sides. -/
theorem hasAdjoints_natGraded {a b : NatGraded k} (f : a ⟶ b) : HasAdjoints f :=
  hasAdjoints (fun a => a.prop) f

/-- The balanced graded categories have adjoints on both sides. -/
theorem hasAdjoints_balancedGraded {a b : BalancedGraded k} (f : a ⟶ b) : HasAdjoints f :=
  hasAdjoints (fun a => a.prop.toIsGrading) f

/-- Separable monads split among categories graded by `ℕ`. -/
theorem exists_monadSplitting_natGraded (a : NatGraded k) (p : a ⟶ a) [MonObj p]
    (hp : IsSeparableMonad p) :
    ∃ (b : NatGraded k) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
      IsSplitEpi S.adj.counit :=
  exists_monadSplitting (fun a _ _ _ hl _ _ hs => isGrading_comap a.prop hl hs) a p hp

/-- The vector spaces in degree `l`. -/
noncomputable abbrev vecIn (l : L) : Graded k L where
  cat := vecObj k
  marking :=
    { part := fun m X => m = l ∨ IsZero X
      of_sumRetract := fun m X h => by
        by_cases hm : m = l
        · exact .inl hm
        · obtain ⟨j, A, π, ι, hA, hsum⟩ := (h).exists_fin
          exact .inr (IsSumRetractOf.isZero
            (IsSumRetractOf.mk A π ι (fun i => (hA i).resolve_left hm) hsum)) }
  prop :=
    { eq_zero := fun l m hlm _ _ hA hB f => by
        rcases hA with hA | hA
        · rcases hB with hB | hB
          · exact absurd (hA.trans hB.symm) hlm
          · exact hB.eq_of_tgt f 0
        · exact hA.eq_of_src f 0
      generating := fun X => IsSumRetractOf.of_retract ⟨l, .inl rfl⟩ (𝟙 X) (𝟙 X)
        (Category.comp_id _) }

/-- Categories graded by `ℕ` have infinitely many simple objects up to equivalence. -/
theorem not_finite_equivalenceClasses_natGraded :
    ¬ Finite (Quot fun X Y : {X : NatGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  intro hfin
  let deg : Quot (fun X Y : {X : NatGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → Set ℕ :=
    Quot.lift (fun X => {n | ∀ A, X.1.marking.part n A}) fun X Y ⟨e⟩ => by
      ext n
      refine ⟨fun h A => ?_, fun h A => ?_⟩
      · exact Y.1.marking.part_of_retract n (e.hom.property n _ (h (e.inv.obj.functor.obj A)))
          (NatTrans.app e.counit.inv.hom A) (NatTrans.app e.counit.hom.hom A)
          (congrArg (fun t : 𝟙 Y.1 ⟶ 𝟙 Y.1 => NatTrans.app t.hom A) e.counit.inv_hom_id)
      · exact X.1.marking.part_of_retract n (e.inv.property n _ (h (e.hom.obj.functor.obj A)))
          (NatTrans.app e.unit.hom.hom A) (NatTrans.app e.unit.inv.hom A)
          (congrArg (fun t : 𝟙 X.1 ⟶ 𝟙 X.1 => NatTrans.app t.hom A) e.unit.hom_inv_id)
  let obj : ℕ → Quot (fun X Y : {X : NatGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := fun n =>
    Quot.mk _ ⟨vecIn k n, (simple_id_iff _).2 (simple_id_fgModuleCat k)⟩
  refine not_finite_iff_infinite.2 (Infinite.of_injective obj fun m n h => ?_) hfin
  have hm : m ∈ deg (obj n) := h ▸ fun _ => Or.inl rfl
  exact (hm (vecPoint k)).resolve_right (not_isZero_vecPoint k)

/-- A balanced graded category has no simple identity. -/
theorem isEmpty_simple_balancedGraded : IsEmpty {X : BalancedGraded k // Simple (𝟙 X)} := by
  refine ⟨fun ⟨a, _⟩ => ?_⟩
  obtain ⟨S, h0, hs, hS⟩ := exists_generator_of_simple a
  obtain ⟨l, hl⟩ := exists_part_of_scalar a.prop.toIsGrading h0 hs
  have hne : ¬ a.marking.part (!l) S := fun h =>
    h0 (a.prop.eq_zero l (!l) (by simp) S S hl h (𝟙 S))
  exact h0 ((IsZero.iff_id_eq_zero _).1
    (a.prop.isZero_of_isZero (!l) l ((hS _).2 hne) S hl))

/-- The balanced graded categories have finitely many simple objects up to equivalence. -/
theorem finite_equivalenceClasses_balancedGraded :
    Finite (Quot fun X Y : {X : BalancedGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  haveI := isEmpty_simple_balancedGraded k
  Finite.of_surjective _ Quot.mk_surjective

open ZeroObject in
/-- Two copies of the vector spaces, graded by the factor. -/
noncomputable abbrev twoVec : BalancedGraded k where
  cat := prod (vecObj k) (vecObj k)
  marking :=
    { part := fun | true, X => IsZero X.2 | false, X => IsZero X.1
      of_sumRetract := fun
        | true, _, h => by
          have : (CategoryTheory.Prod.snd (vecObj k).carrier
            (vecObj k).carrier).Additive := ⟨rfl⟩
          exact IsSumRetractOf.isZero (h.map (CategoryTheory.Prod.snd _ _) fun _ hA => hA)
        | false, _, h => by
          have : (CategoryTheory.Prod.fst (vecObj k).carrier
            (vecObj k).carrier).Additive := ⟨rfl⟩
          exact IsSumRetractOf.isZero (h.map (CategoryTheory.Prod.fst _ _) fun _ hA => hA) }
  prop :=
    { eq_zero := fun
        | true, false, _, _, _, hA, hB, f => Prod.ext (hB.eq_of_tgt _ _) (hA.eq_of_src _ _)
        | false, true, _, _, _, hA, hB, f => Prod.ext (hA.eq_of_src _ _) (hB.eq_of_tgt _ _)
        | true, true, h, _, _, _, _, _ => absurd rfl h
        | false, false, h, _, _, _, _, _ => absurd rfl h
      generating := fun X => by
        have : HasZeroObject (vecObj k).carrier :=
          hasZeroObject_of_hasFiniteBiproducts _
        refine IsSumRetractOf.mk_of_ne_zero
          (C := (vecObj k).carrier × (vecObj k).carrier)
          (fun b => cond b (X.1, 0) (0, X.2))
          (fun | true => (𝟙 X.1, 0) | false => (0, 𝟙 X.2))
          (fun | true => (𝟙 X.1, 0) | false => (0, 𝟙 X.2))
          (fun | true, _ => ⟨true, isZero_zero _⟩ | false, _ => ⟨false, isZero_zero _⟩) ?_
        rw [Fintype.sum_bool]
        refine Prod.ext ?_ ?_
        · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ 0) ≫ (0 : 0 ⟶ X.1) = 𝟙 X.1
          simp
        · change (0 : X.2 ⟶ 0) ≫ (0 : 0 ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
          simp
      isZero_of_isZero := fun l _ h => by
        have : HasZeroObject (vecObj k).carrier :=
          hasZeroObject_of_hasFiniteBiproducts _
        refine absurd ?_ (not_isZero_vecPoint k)
        rw [IsZero.iff_id_eq_zero]
        cases l
        · exact congrArg (fun t : ((0 : (vecObj k).carrier), vecPoint k) ⟶ (0, vecPoint k) => t.2)
            ((IsZero.iff_id_eq_zero _).1 (h (0, vecPoint k) (isZero_zero _)))
        · exact congrArg (fun t : (vecPoint k, (0 : (vecObj k).carrier)) ⟶ (vecPoint k, 0) => t.1)
            ((IsZero.iff_id_eq_zero _).1 (h (vecPoint k, 0) (isZero_zero _))) }

/-- The projection of two copies of the vector spaces to the first. -/
noncomputable abbrev projection : twoVec k ⟶ twoVec k :=
  haveI : HasZeroObject (vecObj k).carrier := hasZeroObject_of_hasFiniteBiproducts _
  ⟨fst (vecObj k) (vecObj k) ≫ inl (vecObj k) (vecObj k),
    fun l _ h => by cases l; exacts [h, isZero_zero _]⟩

/-- The projection applied twice is the projection. -/
noncomputable def projectionIdem : projection k ≫ projection k ≅ projection k :=
  ObjectProperty.isoMk _ (Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The projection is a monad. -/
@[reducible]
noncomputable def projectionMonad :
    MonObj (C := EndMonoidal (twoVec k)) (projection k) where
  one := ObjectProperty.homMk (idBicone (vecObj k) (vecObj k)).fst
  mul := (projectionIdem k).hom
  one_mul := ObjectProperty.hom_ext _ (hom₂_ext fun _ =>
    Prod.ext (by exact (Category.comp_id _).trans rfl) ((isZero_zero _).eq_of_tgt _ _))
  mul_one := ObjectProperty.hom_ext _ (hom₂_ext fun _ =>
    Prod.ext (by exact (Category.comp_id _).trans rfl) ((isZero_zero _).eq_of_tgt _ _))
  mul_assoc := ObjectProperty.hom_ext _ (hom₂_ext fun _ =>
    Prod.ext (by simp [projectionIdem]; rfl) ((isZero_zero _).eq_of_tgt _ _))

open ZeroObject in
/-- A separable monad on a balanced graded category that does not split. -/
theorem exists_not_monadSplitting_balancedGraded :
    ∃ (a : BalancedGraded k) (p : a ⟶ a) (_ : MonObj p), IsSeparableMonad p ∧
      ¬ ∃ (b : BalancedGraded k) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
        IsSplitEpi S.adj.counit := by
  have : HasZeroObject (vecObj k).carrier := hasZeroObject_of_hasFiniteBiproducts _
  let := projectionMonad k
  refine ⟨twoVec k, projection k, projectionMonad k, ?_, ?_⟩
  · refine ⟨(projectionIdem k).inv, ?_, ?_, (projectionIdem k).inv_hom_id⟩ <;>
      refine ObjectProperty.hom_ext _ (hom₂_ext fun _ =>
        Prod.ext ?_ ((isZero_zero _).eq_of_tgt _ _)) <;>
      · simp [projectionIdem]; rfl
  rintro ⟨b, l, r, S, ⟨⟨s⟩⟩⟩
  have : r.obj.functor.Additive := r.obj.additive
  have hs : s.section_.hom ≫ S.adj.counit.hom = 𝟙 (𝟙 b.cat) :=
    congrArg InducedCategory.Hom.hom s.id
  have hfalse : ∀ Y, b.marking.part false Y → IsZero Y := fun Y hY => by
    have hY₂ : (twoVec k).marking.part true (r.obj.functor.obj Y) :=
      (twoVec k).marking.part_of_retract true
        (A := (projection k).obj.functor.obj (r.obj.functor.obj Y))
        (isZero_zero _)
        (NatTrans.app (adjunctionObj S.adj).unit (r.obj.functor.obj Y) ≫
          NatTrans.app S.ψ.hom.hom (r.obj.functor.obj Y))
        (NatTrans.app S.ψ.inv.hom (r.obj.functor.obj Y) ≫
          r.obj.functor.map (NatTrans.app S.adj.counit.hom Y))
        (by
          have hψ : NatTrans.app S.ψ.hom.hom (r.obj.functor.obj Y) ≫
              NatTrans.app S.ψ.inv.hom (r.obj.functor.obj Y) = 𝟙 _ :=
            congrArg (fun t : l ≫ r ⟶ l ≫ r => NatTrans.app t.hom (r.obj.functor.obj Y))
              S.ψ.hom_inv_id
          rw [Category.assoc, reassoc_of% hψ]
          exact (triangle_app (adjunctionObj S.adj)).2 Y)
    refine (IsZero.iff_id_eq_zero _).2 (eq_zero_of_map_eq_zero hs _ ?_)
    exact (r.obj.functor.map_id Y).trans
      ((twoVec k).prop.eq_zero true false (by simp) _ _ hY₂ (r.property false Y hY) (𝟙 _))
  have hall : ∀ Y, IsZero Y := fun Y => by
    obtain ⟨n, A, π, ι, hA, hsum⟩ := (b.prop.generating Y).exists_fin
    exact IsSumRetractOf.isZero (IsSumRetractOf.mk A π ι (fun i => (hA i).elim fun m hm =>
      b.prop.isZero_of_isZero false m hfalse _ hm) hsum)
  have hp : IsZero ((projection k).obj.functor.obj (vecPoint k, (0 : (vecObj k).carrier))) :=
    (r.obj.functor.map_isZero (hall (l.obj.functor.obj _))).of_iso
      { hom := NatTrans.app S.ψ.inv.hom _
        inv := NatTrans.app S.ψ.hom.hom _
        hom_inv_id := congrArg (fun t : projection k ⟶ projection k =>
          NatTrans.app t.hom (vecPoint k, (0 : (vecObj k).carrier))) S.ψ.inv_hom_id
        inv_hom_id := congrArg (fun t : l ≫ r ⟶ l ≫ r =>
          NatTrans.app t.hom (vecPoint k, (0 : (vecObj k).carrier))) S.ψ.hom_inv_id }
  refine not_isZero_vecPoint k ((IsZero.iff_id_eq_zero _).2 ?_)
  exact congrArg (fun t : (vecPoint k, (0 : (vecObj k).carrier)) ⟶ (vecPoint k, 0) => t.1)
    ((IsZero.iff_id_eq_zero _).1 hp)

end Marked

end CategoryTheory.FinSemisimpleLinCat
