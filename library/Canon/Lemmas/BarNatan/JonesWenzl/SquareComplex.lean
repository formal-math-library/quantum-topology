/-
Two two-term complexes stacked: elimination in the square.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.ChoiceSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Elimination
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Mathlib.Algebra.Homology.Double

/-!
# The square of two stacked two-term complexes

The stack of `A₀ → B₀` on `A₁ → B₁` is the square `A₀A₁ → B₀A₁ ⊕ A₀B₁ → B₀B₁`.  When the first
edge of one of the two ways round is the inclusion of a summand and the second edge is invertible
on the other summand, the square is homotopy equivalent to the corner on the other way.

* `BarNatan.nonempty_homotopyEquiv_square_lower`: the first edge is in the lower factor.
* `BarNatan.nonempty_homotopyEquiv_square_upper`: the first edge is in the upper factor.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {a b c : ℕ} {sh : ComplexShape ℤ}

section Pair

variable {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
  {K : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
  {L : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
  {hK : boundedAbove K} {hL : boundedAbove L}

/-- Maps into the two factors as the maps into the slots. -/
def pairIn (u : ∀ p, (Mat_.embedding _).obj X ⟶ K.X p)
    (w : ∀ p, (Mat_.embedding _).obj Y ⟶ L.X p) :
    ∀ l p, (Mat_.embedding _).obj (stackSlots X Y l) ⟶ (stackFamily K L l).X p
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w

/-- Maps out of the two factors as the maps out of the slots. -/
def pairOut (u : ∀ p, K.X p ⟶ (Mat_.embedding _).obj X)
    (w : ∀ p, L.X p ⟶ (Mat_.embedding _).obj Y) :
    ∀ l p, (stackFamily K L l).X p ⟶ (Mat_.embedding _).obj (stackSlots X Y l)
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w

variable (hK hL) in
/-- Maps into the two factors as a map into a term of the stack. -/
def stackIn (u : ∀ p, (Mat_.embedding _).obj X ⟶ K.X p)
    (w : ∀ p, (Mat_.embedding _).obj Y ⟶ L.X p) (r : ℤ) :
    (Mat_.embedding _).obj (stackObj X Y) ⟶
      aboveObj (stackOp a b c R) (stackFamily K L) (boundedAbove_stackFamily hK hL) r :=
  choiceIn (stackOp a b c R) (boundedAbove_stackFamily hK hL) (pairIn u w) r

variable (hK hL) in
/-- Maps out of the two factors as a map out of a term of the stack. -/
def stackOut (u : ∀ p, K.X p ⟶ (Mat_.embedding _).obj X)
    (w : ∀ p, L.X p ⟶ (Mat_.embedding _).obj Y) (r : ℤ) :
    aboveObj (stackOp a b c R) (stackFamily K L) (boundedAbove_stackFamily hK hL) r ⟶
      (Mat_.embedding _).obj (stackObj X Y) :=
  choiceOut (stackOp a b c R) (boundedAbove_stackFamily hK hL) (pairOut u w) r

variable {u : ∀ p, (Mat_.embedding _).obj X ⟶ K.X p}
  {w : ∀ p, (Mat_.embedding _).obj Y ⟶ L.X p}
  {v : ∀ p, K.X p ⟶ (Mat_.embedding _).obj X'} {z : ∀ p, L.X p ⟶ (Mat_.embedding _).obj Y'}
  {p q : ℤ}

/-- A summand of the stack followed by a projection. -/
theorem stackIn_comp_stackOut (hu : ∀ i, i ≠ p → u i = 0) (hw : ∀ i, i ≠ q → w i = 0)
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : u p ≫ v p = (Mat_.embedding _).map f)
    (hg : w q ≫ z q = (Mat_.embedding _).map g) :
    stackIn hK hL u w (p + q) ≫ stackOut hK hL v z (p + q) =
      (Mat_.embedding _).map (stackMap f g) := by
  refine (choiceIn_comp_choiceOut (a := ![p, q]) isSlotAdditive_stackOp ?_
    (Fin.sum_univ_two ![p, q]) (pairOut v z)).trans
    (congrArg (Mat_.embedding _).map (congrArg (stackOp a b c R).map (stackSlots_hom_ext ?_ ?_)))
  · intro i
    fin_cases i
    exacts [hu, hw]
  · exact congrFun (congrFun hf PUnit.unit) PUnit.unit
  · exact congrFun (congrFun hg PUnit.unit) PUnit.unit

/-- A morphism of the chosen objects followed by a summand. -/
theorem map_comp_stackIn {X₀ : ShiftedDotted R (b + c)} {Y₀ : ShiftedDotted R (a + b)}
    (f : X₀ ⟶ X) (g : Y₀ ⟶ Y) (r : ℤ) :
    (Mat_.embedding _).map (stackMap f g) ≫ stackIn hK hL u w r =
      stackIn hK hL (fun i => (Mat_.embedding _).map f ≫ u i)
        (fun i => (Mat_.embedding _).map g ≫ w i) r := by
  have : Unique ((Mat_.embedding _).obj (stackObj X Y)).ι := inferInstanceAs (Unique PUnit)
  have : Unique ((Mat_.embedding _).obj X).ι := inferInstanceAs (Unique PUnit)
  have : Unique ((Mat_.embedding _).obj Y).ι := inferInstanceAs (Unique PUnit)
  funext s x
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_unique _).trans ?_)
  refine ((stackOp a b c R).map_comp _ _).symm.trans
    (congrArg (stackOp a b c R).map (stackSlots_hom_ext ?_ ?_))
  · exact ((Mat_.comp_apply ((Mat_.embedding _).map f) (u (x.1 0).1) PUnit.unit (x.1 0).2).trans
      (Fintype.sum_unique _)).symm
  · exact ((Mat_.comp_apply ((Mat_.embedding _).map g) (w (x.1 1).1) PUnit.unit (x.1 1).2).trans
      (Fintype.sum_unique _)).symm

/-- A summand with a zero map in one factor is zero. -/
theorem stackIn_eq_zero (h : u = 0 ∨ w = 0) (r : ℤ) : stackIn hK hL u w r = 0 := by
  funext s x
  rcases h with h | h
  · exact isSlotAdditive_stackOp.map_eq_zero _ (0 : Fin 2)
      (congrFun (congrFun (congrFun h (x.1 0).1) PUnit.unit) (x.1 0).2)
  · exact isSlotAdditive_stackOp.map_eq_zero _ (1 : Fin 2)
      (congrFun (congrFun (congrFun h (x.1 1).1) PUnit.unit) (x.1 1).2)

/-- **The differential of the stack on a summand.** -/
theorem stackIn_comp_aboveD (hu : ∀ i, i ≠ p → u i = 0) (hw : ∀ i, i ≠ q → w i = 0) (s : ℤ) :
    stackIn hK hL u w (p + q) ≫
        aboveD (stackOp a b c R) (stackFamily K L) (boundedAbove_stackFamily hK hL) (p + q) s =
      stackIn hK hL (fun i => u p ≫ K.d p i) w s +
        (p.negOnePow : ℤ) • stackIn hK hL u (fun i => w q ≫ L.d q i) s := by
  refine (choiceIn_comp_aboveD (a := ![p, q]) isSlotAdditive_stackOp ?_
    (Fin.sum_univ_two ![p, q]) s).trans ((Fin.sum_univ_two _).trans
      (congrArg₂ (· + ·) ?_ ?_))
  · intro i
    fin_cases i
    exacts [hu, hw]
  · have h0 : operationSign ![p, q] 0 = 1 := by
      rw [operationSign_eq_negOnePow]
      simp
    rw [h0, one_smul]
    refine congrArg (fun u => choiceIn (stackOp a b c R) _ u s) (funext fun i => ?_)
    fin_cases i <;> rfl
  · have h1 : operationSign ![p, q] 1 = (p.negOnePow : ℤ) := by
      rw [operationSign_eq_negOnePow, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} by decide]
      simp
    rw [h1]
    refine congrArg (fun u => (p.negOnePow : ℤ) • choiceIn (stackOp a b c R) _ u s)
      (funext fun i => ?_)
    fin_cases i <;> rfl

/-- The projection to the summands of one pair of degrees. -/
theorem stackOut_comp_stackIn (hc : StepsByOne sh) {w' : ∀ p, L.X p ⟶ (Mat_.embedding _).obj Y}
    {u' : ∀ p, K.X p ⟶ (Mat_.embedding _).obj X} (hu : ∀ i, i ≠ p → u i = 0)
    (hw : ∀ i, i ≠ q → w i = 0) (hu' : ∀ i, i ≠ p → u' i = 0) (hw' : ∀ i, i ≠ q → w' i = 0)
    (h₀ : u' p ≫ u p = 𝟙 (K.X p)) (h₁ : w' q ≫ w q = 𝟙 (L.X q)) (r : ℤ)
    (x y : AboveIndex (stackFamily K L) r) :
    (stackOut hK hL u' w' r ≫ stackIn hK hL u w r) x y =
      if ((x.1 0).1 : ℤ) = p ∧ ((x.1 1).1 : ℤ) = q then
        (𝟙 (aboveObj (stackOp a b c R) (stackFamily K L) (boundedAbove_stackFamily hK hL) r) :
          Mat_.Hom _ _) x y
      else 0 := by
  have hiff : (((x.1 0).1 : ℤ) = p ∧ ((x.1 1).1 : ℤ) = q) ↔
      (fun i => ((x.1 i).1 : ℤ)) = ![p, q] := by
    simp [funext_iff, Fin.forall_fin_two]
  refine (choiceOut_comp_choiceIn isSlotAdditive_stackOp hc (a := ![p, q]) ?_ ?_ ?_ r x y).trans
    (if_congr hiff rfl rfl).symm
  · intro i; fin_cases i; exacts [hu, hw]
  · intro i; fin_cases i; exacts [hu', hw']
  · intro i; fin_cases i; exacts [h₀, h₁]

end Pair

section Double

variable {k : ℕ} {A B : ShiftedDotted R k} (f : A ⟶ B) {p q : ℤ} (hpq : sh.Rel p q)

/-- The two-term complex of a morphism of shifted smoothings. -/
abbrev twoTermOf : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh :=
  HomologicalComplex.double ((Mat_.embedding _).map f) hpq

/-- The source as a summand of the two-term complex. -/
def sourceIn (i : ℤ) : (Mat_.embedding _).obj A ⟶ (twoTermOf f hpq).X i :=
  if h : i = p then (HomologicalComplex.doubleXIso₀ _ hpq).inv ≫
    ((twoTermOf f hpq).XIsoOfEq h.symm).hom else 0

/-- The projection of the two-term complex to its source. -/
def sourceOut (i : ℤ) : (twoTermOf f hpq).X i ⟶ (Mat_.embedding _).obj A :=
  if h : i = p then ((twoTermOf f hpq).XIsoOfEq h).hom ≫
    (HomologicalComplex.doubleXIso₀ _ hpq).hom else 0

variable (npq : p ≠ q)

/-- The target as a summand of the two-term complex. -/
def targetIn (i : ℤ) : (Mat_.embedding _).obj B ⟶ (twoTermOf f hpq).X i :=
  if h : i = q then (HomologicalComplex.doubleXIso₁ _ hpq npq).inv ≫
    ((twoTermOf f hpq).XIsoOfEq h.symm).hom else 0

/-- The projection of the two-term complex to its target. -/
def targetOut (i : ℤ) : (twoTermOf f hpq).X i ⟶ (Mat_.embedding _).obj B :=
  if h : i = q then ((twoTermOf f hpq).XIsoOfEq h).hom ≫
    (HomologicalComplex.doubleXIso₁ _ hpq npq).hom else 0

/-- Away from its degree the summand of the source is zero. -/
theorem sourceIn_of_ne : ∀ i, i ≠ p → sourceIn f hpq i = 0 := fun _ h => dif_neg h

/-- Away from its degree the projection to the source is zero. -/
theorem sourceOut_of_ne : ∀ i, i ≠ p → sourceOut f hpq i = 0 := fun _ h => dif_neg h

/-- Away from its degree the summand of the target is zero. -/
theorem targetIn_of_ne : ∀ i, i ≠ q → targetIn f hpq npq i = 0 := fun _ h => dif_neg h

/-- Away from its degree the projection to the target is zero. -/
theorem targetOut_of_ne : ∀ i, i ≠ q → targetOut f hpq npq i = 0 := fun _ h => dif_neg h

/-- The source and its projection. -/
theorem sourceIn_sourceOut :
    sourceIn f hpq p ≫ sourceOut f hpq p = (Mat_.embedding _).map (𝟙 A) ∧
      sourceOut f hpq p ≫ sourceIn f hpq p = 𝟙 _ := by
  simp [sourceIn, sourceOut, twoTermOf, HomologicalComplex.XIsoOfEq]

/-- The target and its projection. -/
theorem targetIn_targetOut :
    targetIn f hpq npq q ≫ targetOut f hpq npq q = (Mat_.embedding _).map (𝟙 B) ∧
      targetOut f hpq npq q ≫ targetIn f hpq npq q = 𝟙 _ := by
  simp [targetIn, targetOut, twoTermOf, HomologicalComplex.XIsoOfEq]

/-- The differential on the source. -/
theorem sourceIn_d :
    (fun i => sourceIn f hpq p ≫ (twoTermOf f hpq).d p i) =
      fun i => (Mat_.embedding _).map f ≫ targetIn f hpq npq i := by
  funext i
  by_cases h : i = q
  · subst h
    simp [sourceIn, targetIn, twoTermOf, HomologicalComplex.XIsoOfEq,
      HomologicalComplex.double_d _ _ npq]
  · rw [targetIn_of_ne f hpq npq i h, comp_zero,
      HomologicalComplex.double_d_eq_zero₁ _ _ _ _ h, comp_zero]

/-- The differential on the target. -/
theorem targetIn_d : (fun i => targetIn f hpq npq q ≫ (twoTermOf f hpq).d q i) = 0 := by
  funext i
  rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (Ne.symm npq), comp_zero]
  rfl

/-- A summand of a two-term complex lies in one of its two degrees. -/
theorem twoTerm_summand (x : ComplexSummand (twoTermOf f hpq)) : (x.1 : ℤ) = p ∨ (x.1 : ℤ) = q := by
  by_contra h
  exact x.1.2 (HomologicalComplex.isZero_double_X _ _ _ (fun e => h (Or.inl e))
    fun e => h (Or.inr e))

/-- A two-term complex is bounded above. -/
theorem boundedAbove_twoTermOf : boundedAbove (twoTermOf f hpq) :=
  ⟨max p q, fun i hi => HomologicalComplex.isZero_double_X _ _ i
    (by rintro rfl; exact absurd hi (not_lt.2 (le_max_left _ _)))
    (by rintro rfl; exact absurd hi (not_lt.2 (le_max_right _ _)))⟩

end Double

/-- The first summand's maps multiplied by a sign. -/
theorem exists_twoSummands_smul {V : Type*} [Category V] [Preadditive V] {B A A' : V}
    (T : TwoSummands B A A') (σ : ℤˣ) :
    ∃ T' : TwoSummands B A A', T'.inl = (σ : ℤ) • T.inl ∧ T'.inr = T.inr := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨T, by simp, rfl⟩
  · exact ⟨T.negFirst, by simp, rfl⟩

section Square

variable (hc : StepsByOne sh) {A₀ B₀ : ShiftedDotted R (b + c)} {A₁ B₁ : ShiftedDotted R (a + b)}
  (f : A₀ ⟶ B₀) (g : A₁ ⟶ B₁) {p q p' q' : ℤ} (hpq : sh.Rel p q) (hpq' : sh.Rel p' q')
  (hf : boundedAbove (twoTermOf f hpq)) (hg : boundedAbove (twoTermOf g hpq'))

/-- The product of two two-term complexes. -/
abbrev squareComplex : HomologicalComplex (Mat_ (ShiftedDotted R (a + c))) sh :=
  stackComplex hc (twoTermOf f hpq) (twoTermOf g hpq') hf hg

/-- The three terms of the square and its differentials. -/
theorem exists_square_terms : ∃ (_ : p ≠ q) (_ : p' ≠ q') (_ : p + p' ≠ q + q')
    (_ : sh.Rel (p + p') (p + q'))
    (_ : sh.Rel (p + q') (q + q'))
    (T : TwoSummands ((squareComplex hc f g hpq hpq' hf hg).X (p + q'))
      ((Mat_.embedding _).obj (stackObj B₀ A₁))
      ((Mat_.embedding _).obj (stackObj A₀ B₁)))
    (E₀ : (Mat_.embedding _).obj (stackObj A₀ A₁) ≅
      (squareComplex hc f g hpq hpq' hf hg).X (p + p'))
    (E₁ : (Mat_.embedding _).obj (stackObj B₀ B₁) ≅
      (squareComplex hc f g hpq hpq' hf hg).X (q + q')),
    (∀ r, r ≠ p + p' → r ≠ p + q' → r ≠ q + q' →
      IsZero ((squareComplex hc f g hpq hpq' hf hg).X r)) ∧
      E₀.hom ≫ (squareComplex hc f g hpq hpq' hf hg).d (p + p') (p + q') ≫ T.fst =
        (Mat_.embedding _).map (stackMap f (𝟙 A₁)) ∧
      E₀.hom ≫ (squareComplex hc f g hpq hpq' hf hg).d (p + p') (p + q') ≫ T.snd =
        (p.negOnePow : ℤ) • (Mat_.embedding _).map (stackMap (𝟙 A₀) g) ∧
      T.inl ≫ (squareComplex hc f g hpq hpq' hf hg).d (p + q') (q + q') =
        (q.negOnePow : ℤ) • (Mat_.embedding _).map (stackMap (𝟙 B₀) g) ≫ E₁.hom ∧
      T.inr ≫ (squareComplex hc f g hpq hpq' hf hg).d (p + q') (q + q') =
        (Mat_.embedding _).map (stackMap f (𝟙 B₁)) ≫ E₁.hom := by
  classical
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  have hqe := (he p q).1 hpq
  have e0 : e ≠ 0 := fun h => Int.not_odd_zero (h ▸ ho)
  have npq : p ≠ q := by omega
  have hqe' := (he p' q').1 hpq'
  have npq' : p' ≠ q' := by omega
  have hr₀ : sh.Rel (p + p') (p + q') := (he _ _).2 (by omega)
  have hr₁ : sh.Rel (p + q') (q + q') := (he _ _).2 (by omega)
  let iA₀ := sourceIn f hpq
  let iB₀ := targetIn f hpq npq
  let iA₁ := sourceIn g hpq'
  let iB₁ := targetIn g hpq' npq'
  let oA₀ := sourceOut f hpq
  let oB₀ := targetOut f hpq npq
  let oA₁ := sourceOut g hpq'
  let oB₁ := targetOut g hpq' npq'
  have hdeg : ∀ {r : ℤ} (x : AboveIndex (stackFamily (twoTermOf f hpq) (twoTermOf g hpq')) r),
      (((x.1 0).1 : ℤ) = p ∨ ((x.1 0).1 : ℤ) = q) ∧ (((x.1 1).1 : ℤ) = p' ∨ ((x.1 1).1 : ℤ) = q') ∧
        ((x.1 0).1 : ℤ) + (x.1 1).1 = r := fun x =>
    ⟨twoTerm_summand f hpq (x.1 0), twoTerm_summand g hpq' (x.1 1),
      (Fin.sum_univ_two fun i => ((x.1 i).1 : ℤ)).symm.trans x.2⟩
  let J := fun r => aboveObj (stackOp a b c R) (stackFamily (twoTermOf f hpq) (twoTermOf g hpq'))
    (boundedAbove_stackFamily hf hg) r
  have single₀ : stackOut hf hg oA₀ oA₁ (p + p') ≫ stackIn hf hg iA₀ iA₁ (p + p') = 𝟙 (J _) := by
    funext x y
    obtain ⟨h0, h1, h2⟩ := hdeg x
    exact (stackOut_comp_stackIn hc (sourceIn_of_ne _ _) (sourceIn_of_ne _ _)
      (sourceOut_of_ne _ _) (sourceOut_of_ne _ _) (sourceIn_sourceOut _ _).2
      (sourceIn_sourceOut _ _).2 _ x y).trans (if_pos (by omega))
  have single₁ : stackOut hf hg oB₀ oB₁ (q + q') ≫ stackIn hf hg iB₀ iB₁ (q + q') = 𝟙 (J _) := by
    funext x y
    obtain ⟨h0, h1, h2⟩ := hdeg x
    exact (stackOut_comp_stackIn hc (targetIn_of_ne _ _ _) (targetIn_of_ne _ _ _)
      (targetOut_of_ne _ _ _) (targetOut_of_ne _ _ _) (targetIn_targetOut _ _ _).2
      (targetIn_targetOut _ _ _).2 _ x y).trans (if_pos (by omega))
  have diag : ∀ (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)),
      (Mat_.embedding _).map (stackMap (𝟙 X) (𝟙 Y)) = 𝟙 _ := fun X Y => by
    rw [stackMap_id, CategoryTheory.Functor.map_id]
  let E₀ : (Mat_.embedding _).obj (stackObj A₀ A₁) ≅ J (p + p') :=
    ⟨stackIn hf hg iA₀ iA₁ _, stackOut hf hg oA₀ oA₁ _,
      (stackIn_comp_stackOut (sourceIn_of_ne _ _) (sourceIn_of_ne _ _)
        (sourceIn_sourceOut _ _).1 (sourceIn_sourceOut _ _).1).trans (diag _ _), single₀⟩
  let E₁ : (Mat_.embedding _).obj (stackObj B₀ B₁) ≅ J (q + q') :=
    ⟨stackIn hf hg iB₀ iB₁ _, stackOut hf hg oB₀ oB₁ _,
      (stackIn_comp_stackOut (targetIn_of_ne _ _ _) (targetIn_of_ne _ _ _)
        (targetIn_targetOut _ _ _).1 (targetIn_targetOut _ _ _).1).trans (diag _ _), single₁⟩
  have hqp : q + p' = p + q' := by omega
  have s10 := stackIn_comp_stackOut (hK := hf) (hL := hg) (targetIn_of_ne f hpq npq)
    (sourceIn_of_ne g hpq') (targetIn_targetOut _ _ _).1 (sourceIn_sourceOut _ _).1
  have s10' : stackIn hf hg iB₀ iA₁ (q + p') ≫ stackOut hf hg oA₀ oB₁ (q + p') = 0 := by
    refine (choiceIn_comp_choiceOut (a := ![q, p']) isSlotAdditive_stackOp ?_
      (Fin.sum_univ_two ![q, p']) (pairOut oA₀ oB₁)).trans ?_
    · intro i; fin_cases i
      exacts [targetIn_of_ne _ _ _, sourceIn_of_ne _ _]
    · rw [choiceValue_eq_zero isSlotAdditive_stackOp (i := (0 : Fin 2))
        (sourceOut_of_ne _ _ q npq.symm)]
      exact Functor.map_zero _ _ _
  have s01' : stackIn hf hg iA₀ iB₁ (p + q') ≫ stackOut hf hg oB₀ oA₁ (p + q') = 0 := by
    refine (choiceIn_comp_choiceOut (a := ![p, q']) isSlotAdditive_stackOp ?_
      (Fin.sum_univ_two ![p, q']) (pairOut oB₀ oA₁)).trans ?_
    · intro i; fin_cases i
      exacts [sourceIn_of_ne _ _, targetIn_of_ne _ _ _]
    · rw [choiceValue_eq_zero isSlotAdditive_stackOp (i := (0 : Fin 2))
        (targetOut_of_ne _ _ _ p npq)]
      exact Functor.map_zero _ _ _
  rw [hqp] at s10 s10'
  let T : TwoSummands (J (p + q')) ((Mat_.embedding _).obj (stackObj B₀ A₁))
      ((Mat_.embedding _).obj (stackObj A₀ B₁)) :=
    { inl := stackIn hf hg iB₀ iA₁ _
      inr := stackIn hf hg iA₀ iB₁ _
      fst := stackOut hf hg oB₀ oA₁ _
      snd := stackOut hf hg oA₀ oB₁ _
      inl_fst := s10.trans (diag _ _)
      inl_snd := s10'
      inr_fst := s01'
      inr_snd := (stackIn_comp_stackOut (sourceIn_of_ne _ _) (targetIn_of_ne _ _ _)
        (sourceIn_sourceOut _ _).1 (targetIn_targetOut _ _ _).1).trans (diag _ _)
      total := by
        funext x y
        obtain ⟨h0, h1, h2⟩ := hdeg x
        refine (congrArg₂ (· + ·)
          (stackOut_comp_stackIn hc (targetIn_of_ne f hpq npq) (sourceIn_of_ne g hpq')
            (targetOut_of_ne _ _ _) (sourceOut_of_ne _ _) (targetIn_targetOut _ _ _).2
            (sourceIn_sourceOut _ _).2 _ x y)
          (stackOut_comp_stackIn hc (sourceIn_of_ne f hpq) (targetIn_of_ne g hpq' npq')
            (sourceOut_of_ne _ _) (targetOut_of_ne _ _ _) (sourceIn_sourceOut _ _).2
            (targetIn_targetOut _ _ _).2 _ x y)).trans ?_
        by_cases h : ((x.1 0).1 : ℤ) = q
        · rw [if_pos (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_pos (by omega), zero_add] }
  have d00 : stackIn hf hg iA₀ iA₁ (p + p') ≫ (squareComplex hc f g hpq hpq' hf hg).d (p + p')
    (p + q') =
      (Mat_.embedding _).map (stackMap f (𝟙 A₁)) ≫ T.inl +
        (p.negOnePow : ℤ) • ((Mat_.embedding _).map (stackMap (𝟙 A₀) g) ≫ T.inr) := by
    refine (congrArg (stackIn hf hg iA₀ iA₁ (p + p') ≫ ·) (boundedAboveOperation_d _ _ hr₀)).trans
      ((stackIn_comp_aboveD (sourceIn_of_ne _ _) (sourceIn_of_ne _ _) _).trans ?_)
    rw [map_comp_stackIn, map_comp_stackIn, sourceIn_d f hpq npq, sourceIn_d g hpq' npq']
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  refine ⟨npq, npq', by omega, hr₀, hr₁, T, E₀, E₁, fun r h h' h'' => ?_, ?_, ?_, ?_, ?_⟩
  · have : IsEmpty (J r).ι := ⟨fun x => by
      obtain ⟨h0, h1, h2⟩ := hdeg x
      omega⟩
    refine (IsZero.iff_id_eq_zero (J r)).2 ?_
    funext x
    exact isEmptyElim x
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.fst) d00)).trans ?_
    rw [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
      T.inl_fst, T.inr_fst, comp_zero, smul_zero, add_zero, Category.comp_id]
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.snd) d00)).trans ?_
    rw [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
      T.inl_snd, T.inr_snd, comp_zero, zero_add, Category.comp_id]
  · have h := stackIn_comp_aboveD (hK := hf) (hL := hg) (targetIn_of_ne f hpq npq)
      (sourceIn_of_ne g hpq') (q + q')
    rw [hqp, stackIn_eq_zero (Or.inl (targetIn_d f hpq npq)), zero_add,
      sourceIn_d g hpq' npq'] at h
    refine ((congrArg (T.inl ≫ ·) (boundedAboveOperation_d _ _ hr₁)).trans h).trans ?_
    change _ = (q.negOnePow : ℤ) • (_ ≫ stackIn hf hg iB₀ iB₁ _)
    rw [map_comp_stackIn]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · refine ((congrArg (T.inr ≫ ·) (boundedAboveOperation_d _ _ hr₁)).trans
      (stackIn_comp_aboveD (hK := hf) (hL := hg) (sourceIn_of_ne f hpq)
        (targetIn_of_ne g hpq' npq') (q + q'))).trans ?_
    change _ = _ ≫ stackIn hf hg iB₀ iB₁ _
    rw [stackIn_eq_zero (Or.inr (targetIn_d g hpq' npq')), smul_zero, add_zero,
      sourceIn_d f hpq npq, map_comp_stackIn]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

/-- **A square cancelled along the edge of the lower factor.** -/
theorem nonempty_homotopyEquiv_square_lower {X' : ShiftedDotted R (a + c)}
    (W : TwoSummands (stackObj A₀ B₁) (stackObj A₀ A₁) X') (hW : W.inl = stackMap (𝟙 A₀) g)
    (φ : X' ≅ stackObj B₀ B₁) (hφ : W.inr ≫ stackMap f (𝟙 B₁) = φ.hom) :
    Nonempty (HomotopyEquiv (squareComplex hc f g hpq hpq' hf hg)
      ((HomologicalComplex.single _ sh (p + q')).obj
      ((Mat_.embedding _).obj (stackObj B₀ A₁)))) := by
  obtain ⟨npq, npq', npp, h₀, h₁, T, E₀, E₁, hz, -, hd, -, ht⟩ :=
    exists_square_terms hc f g hpq hpq' hf hg
  obtain ⟨W₁, hl, hr⟩ := exists_twoSummands_smul (W.map (Mat_.embedding _)) p.negOnePow
  refine TwoSummands.nonempty_homotopyEquiv_single_square h₀ h₁ (by omega) (by omega) (by omega)
    hz T (W₁.ofIso (Iso.refl _) E₀ (Iso.refl _)) ?_
    ((Mat_.embedding _).mapIso φ ≪≫ E₁) ?_
  · rw [← cancel_epi E₀.hom, hd]
    simp [hl, hW]
  · simp [hr, ht, ← hφ]

/-- **A square cancelled along the edge of the upper factor.** -/
theorem nonempty_homotopyEquiv_square_upper {X' : ShiftedDotted R (a + c)}
    (W : TwoSummands (stackObj B₀ A₁) (stackObj A₀ A₁) X') (hW : W.inl = stackMap f (𝟙 A₁))
    (φ : X' ≅ stackObj B₀ B₁) (hφ : W.inr ≫ stackMap (𝟙 B₀) g = φ.hom) :
    Nonempty (HomotopyEquiv (squareComplex hc f g hpq hpq' hf hg)
      ((HomologicalComplex.single _ sh (p + q')).obj
      ((Mat_.embedding _).obj (stackObj A₀ B₁)))) := by
  obtain ⟨npq, npq', npp, h₀, h₁, T, E₀, E₁, hz, hd, -, ht, -⟩ :=
    exists_square_terms hc f g hpq hpq' hf hg
  have hsq : (q.negOnePow : ℤ) * q.negOnePow = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let ψ : (Mat_.embedding _).obj X' ≅ (squareComplex hc f g hpq hpq' hf hg).X (q + q') :=
    { hom := (q.negOnePow : ℤ) • ((Mat_.embedding _).mapIso φ ≪≫ E₁).hom
      inv := (q.negOnePow : ℤ) • ((Mat_.embedding _).mapIso φ ≪≫ E₁).inv
      hom_inv_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hsq, one_smul,
          Iso.hom_inv_id]
      inv_hom_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hsq, one_smul,
          Iso.inv_hom_id] }
  refine TwoSummands.nonempty_homotopyEquiv_single_square h₀ h₁ (by omega) (by omega) (by omega)
    hz T.swap ((W.map (Mat_.embedding _)).ofIso (Iso.refl _) E₀ (Iso.refl _)) ?_ ψ ?_
  · rw [← cancel_epi E₀.hom, TwoSummands.swap_snd, hd]
    simp [hW]
  · simp [ψ, ht, ← hφ]

end Square

end BarNatan

end
