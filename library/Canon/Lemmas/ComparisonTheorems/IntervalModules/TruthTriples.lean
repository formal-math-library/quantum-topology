import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComparisonTheorems.EquivalentOver.Nerve
import Canon.Lemmas.FactorizationHomology.IntervalTruth
import Canon.Lemmas.InfinityCat.TruthValuesBim
import Canon.Lemmas.InfinityCat.TruthValuesPushforward

/-!
# Triples of truth values and the functors on an interval that yield them

In the symmetric monoidal ∞-category of truth values, with the disjunction as tensor product, three
propositions `M`, `A`, `N` give an algebra with two modules, and a functor on the disc-like open
subsets of `[-1, 1]`.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.truthProperty`: the property of sets of real numbers that holds for
  the intervals `[-1, x)` if `M` or `A` does, for the open intervals if `A` does, and for the
  intervals `(x, 1]` if `A` or `N` does.
* `ComparisonTheorems.IntervalModules.truthTriple`: the algebra with a right and a left module.
* `ComparisonTheorems.IntervalModules.val_iff_of_areNaturallyEquivalentOver`: the values of an algebra and
  of a functor that agree on families of intervals.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite Set InfinityCat FactorizationHomology PropFam

namespace ComparisonTheorems.IntervalModules

/-- The property of a set `U` of real numbers that `M` holds and `U` contains `-1`, or that `A`
holds and `U` is not empty, or that `N` holds and `U` contains `1`. -/
def truthProperty (M A N : Prop) (U : Set ℝ) : Prop :=
  M ∧ -1 ∈ U ∨ A ∧ U.Nonempty ∨ N ∧ 1 ∈ U

variable {M A N : Prop}

theorem truthProperty_mono ⦃U V : Set ℝ⦄ (h : U ⊆ V) (hU : truthProperty M A N U) :
    truthProperty M A N V :=
  hU.imp (And.imp_right fun h' => h h') (Or.imp (And.imp_right fun h' => h'.mono h)
    (And.imp_right fun h' => h h'))

/-- The functor of truth values on the disc-like open subsets of `[-1, 1]`. -/
noncomputable def truthFunctor (M A N : Prop) :
    (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ nerve PropFam.{1} :=
  IntervalOp.ofPred (truthProperty M A N) truthProperty_mono

theorem isSymMonFunctor_truthFunctor (M A N : Prop) :
    IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 proj.{1} (truthFunctor M A N) := by
  refine IntervalOp.isSymMonFunctor_ofPred _ _ fun I h => ?_
  rcases h with ⟨hM, h⟩ | ⟨hA, x, h⟩ | ⟨hN, h⟩
  · exact (mem_iUnion.1 h).imp fun i hi => Or.inl ⟨hM, hi⟩
  · exact (mem_iUnion.1 h).imp fun i hi => Or.inr (Or.inl ⟨hA, x, hi⟩)
  · exact (mem_iUnion.1 h).imp fun i hi => Or.inr (Or.inr ⟨hN, hi⟩)

theorem isLocallyConstant_truthFunctor (M A N : Prop) :
    IntervalOp.IsLocallyConstant (Icc (-1 : ℝ) 1) (truthFunctor M A N) := by
  intro U U' h
  refine (IntervalOp.isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).2 fun hU => ?_
  obtain ⟨k, I, I', hI, -, rfl, rfl⟩ := h
  rcases hU with ⟨hM, h⟩ | ⟨hA, x, h⟩ | ⟨hN, h⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Or.inl ⟨hM, mem_iUnion.2 ⟨i, (hI i).2.2.2 _ hi
      (Or.inl ⟨⟨le_rfl, by norm_num⟩, fun y hy => hy.1⟩)⟩⟩
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    obtain ⟨y, hy⟩ := (hI i).1.2.1
    exact Or.inr (Or.inl ⟨hA, y, mem_iUnion.2 ⟨i, hy⟩⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Or.inr (Or.inr ⟨hN, mem_iUnion.2 ⟨i, (hI i).2.2.2 _ hi
      (Or.inr ⟨⟨by norm_num, le_rfl⟩, fun y hy => hy.2⟩)⟩⟩)

/-- The truth value of a box of `[2]` for the triple `M`, `A`, `N`: a box that contains `{0, 1}` has
the value `M`, one that contains `1` has the value `A`, and one that contains `{1, 2}` has the value
`N`, so that a box with several of these properties has the disjunction. -/
def boxValue (M A N : Prop) (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) : Prop :=
  M ∧ DeltaN.lo ξ ≤ (0 : Fin 3) ∧ (1 : Fin 3) ≤ DeltaN.hi ξ ∨
    A ∧ DeltaN.lo ξ ≤ (1 : Fin 3) ∧ (1 : Fin 3) ≤ DeltaN.hi ξ ∨
      N ∧ DeltaN.lo ξ ≤ (1 : Fin 3) ∧ (2 : Fin 3) ≤ DeltaN.hi ξ

theorem boxValue_mono (ξ ξ' : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two)
    (h : DeltaN.BoxLE ξ ξ') (hξ : boxValue M A N ξ) : boxValue M A N ξ' := by
  have h' := DeltaN.boxLE_iff.1 h
  have key : ∀ {P : Prop} {i j : Fin 3}, P ∧ DeltaN.lo ξ ≤ i ∧ j ≤ DeltaN.hi ξ →
      P ∧ DeltaN.lo ξ' ≤ i ∧ j ≤ DeltaN.hi ξ' := fun h =>
    ⟨h.1, h'.1.trans h.2.1, h.2.2.trans h'.2⟩
  exact hξ.imp key (Or.imp key key)

/-- The step from `i` to `j`, as a monotone map from `[1]` to `[2]` without jumps. -/
def IntervalRow.stepCells (i j : Fin 3) (h : i ≤ j) (h' : (j : ℕ) ≤ i + 1) :
    DeltaN.CellOver.{u} DeltaN.two :=
  ⟨Over.mk (DeltaN.box.{u} (I := DeltaN.two) i j h), fun k c => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h'⟩

section Predicate

variable {Pval : (DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

/-- The algebra with two modules in truth values that a monotone predicate on the boxes of `[2]`
gives. -/
noncomputable def stepAlg : NDelta.cellOver.{1} DeltaN.two ⟶ associativeMonoidalTotal proj.{1} :=
  nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫
    boxAlg (isPullback_deltaProj.{1} 1) DeltaN.two Pval hmono

/-- The functor that sends a monotone map to `[2]` to the family of the truth values of its steps.
-/
noncomputable def stepFunctor : (DeltaN.CellOver.{1} DeltaN.two)ᵒᵖ ⥤ PropFam.{1} :=
  (DeltaN.cellular.{1} DeltaN.two).ι.op ⋙
    famFunctor (Φ := DeltaN.cut 1) (Over.forget (DeltaN.of.{1} DeltaN.two)).op
      (boxFam DeltaN.two Pval) fun f a a' h => boxFam_mono hmono f a a' h

theorem stepAlg_fst : stepAlg hmono ≫ pullback.fst _ _ = nerveMap (stepFunctor hmono) :=
  congrArg (nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ ·)
    (pullMap_comp_fst (Φ := DeltaN.cut 1) (isPullback_deltaProj.{1} 1)
      (Over.forget (DeltaN.of.{1} DeltaN.two)).op (boxFam DeltaN.two Pval)
      fun f a a' h => boxFam_mono hmono f a a' h)

theorem isDeltaAlg_stepAlg :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal proj.{1}) (stepAlg hmono) :=
  isDeltaAlg_nerveMap_comp_boxAlg (isPullback_deltaProj.{1} 1) hmono _

variable {hmono} {φ : Set ℝ → Prop} {hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V}

/-- If the algebra of a predicate on boxes and the functor of a property of subsets agree on a
category of families of disc-like open subsets, then the value of every step is the value of the
subset that it carries. -/
theorem val_iff_of_areNaturallyEquivalentOver {R : Type 1} [Category.{0} R]
    {F : R ⥤ (DeltaN.CellOver.{1} DeltaN.two)ᵒᵖ} {G : R ⥤ IntervalOp.Fam.{0} (Icc (-1 : ℝ) 1)}
    (h : AreNaturallyEquivalentOver proj.{1} (nerveMap F ≫ stepAlg hmono ≫ pullback.fst _ _)
      (nerveMap G ≫ IntervalOp.ofPred φ hφ))
    (r : R) (c : DeltaN.Cell (F.obj r).unop.obj.left.shape) (i : Fin (G.obj r).card)
    (hi : (i : ℕ) = DeltaN.cellEquiv _ c) :
    Pval (DeltaN.cellHom.{1} _ c ≫ (F.obj r).unop.obj.hom) ↔ φ ((G.obj r).mem i) := by
  rw [stepAlg_fst] at h
  obtain ⟨e, he⟩ := (areNaturallyEquivalentOver_nerveMap_iff (P := index)
    (F := F ⋙ stepFunctor hmono) (G := G ⋙ IntervalOp.Fam.predFunctor φ hφ)).1 h
  obtain ⟨h, hr⟩ := he r
  have h1 : (e.hom.app r).1 (DeltaN.cellEquiv _ c) = some i :=
    (congrFun hr _).trans ((FinPtd.eqToHom_apply h _).trans (congrArg some (Fin.ext hi.symm)))
  have h2 : (e.inv.app r).1 i = some (DeltaN.cellEquiv _ c) :=
    (congrArg (Option.bind · (e.inv.app r).1) h1).symm.trans
      (congrArg (fun f => f.1 (DeltaN.cellEquiv _ c)) (e.hom_inv_id_app r))
  have hb := congrArg (fun d => Pval (DeltaN.cellHom.{1} _ d ≫ (F.obj r).unop.obj.hom))
    ((DeltaN.cellEquiv (F.obj r).unop.obj.left.shape).symm_apply_apply c)
  exact ⟨fun hc => (e.hom.app r).2 _ _ h1 (hb.mpr hc), fun hi => hb.mp ((e.inv.app r).2 _ _ h2 hi)⟩

/-- If they agree on the family of one subset `U` that a step carries, then the value of this step
is the value of `U`. -/
theorem box_iff_of_areNaturallyEquivalentOver {R : Type 1} [Category.{0} R]
    {F : R ⥤ (DeltaN.CellOver.{1} DeltaN.two)ᵒᵖ} {G : R ⥤ IntervalOp.Fam.{0} (Icc (-1 : ℝ) 1)}
    (h : AreNaturallyEquivalentOver proj.{1} (nerveMap F ≫ stepAlg hmono ≫ pullback.fst _ _)
      (nerveMap G ≫ IntervalOp.ofPred φ hφ))
    (r : R) {i j : Fin 3} (hij : i ≤ j) (hij' : (j : ℕ) ≤ i + 1)
    (hF : F.obj r = op (IntervalRow.stepCells i j hij hij')) (hG : 0 < (G.obj r).card) {U : Set ℝ}
    (hU : (G.obj r).mem ⟨0, hG⟩ = U) : Pval (DeltaN.box.{1} (I := DeltaN.two) i j hij) ↔ φ U := by
  have key := val_iff_of_areNaturallyEquivalentOver h r
  generalize F.obj r = X at key hF
  subst hF hU
  refine (iff_of_eq (congrArg Pval ?_)).trans (key (fun _ => (0 : Fin 1)) ⟨0, hG⟩ rfl)
  exact ((congrArg (· ≫ DeltaN.box.{1} (I := DeltaN.two) i j hij)
    (DeltaN.cellHom_corolla _)).trans (Category.id_comp _)).symm

end Predicate

/-- The algebra `A` with the right module `M` and the left module `N` in truth values. -/
noncomputable def truthTriple (M A N : Prop) :
    NDelta.cellOver.{1} DeltaN.two ⟶ associativeMonoidalTotal proj.{1} :=
  stepAlg (Pval := boxValue M A N) boxValue_mono

end ComparisonTheorems.IntervalModules
