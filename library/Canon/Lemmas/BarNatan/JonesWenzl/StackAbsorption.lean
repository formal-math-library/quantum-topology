/-
A product of two complexes by stacking in which one summand absorbs all the others.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Absorption
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits

/-!
# Absorption in a stacking product

If all summands of `Y` but one, which is in degree `0`, make `X` contractible when stacked below
it, and `Y` is zero in positive degrees, then `X ⊗ Y` is homotopy equivalent to `X` with the
distinguished summand stacked below; and the same with the two factors exchanged.

* `BarNatan.nonempty_homotopyEquiv_stackComplex_bot` and
  `BarNatan.nonempty_homotopyEquiv_stackComplex_top`: the absorption on either side.
-/

open CategoryTheory Limits HomologicalComplex

namespace BarNatan

universe v u

/-- Identifications of the ends of a morphism pass through it. -/
theorem eqToHom_conj_comp_eqToHom {C : Type u} [Category.{v} C] {P P' Q Q' : C} (f : P ⟶ Q)
    (h₁ : P' = P) (h₂ : Q = Q') (h₃ : Q' = Q) (h₄ : P' = P) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ ≫ f := by
  subst h₁ h₂
  simp

variable {R : Type} [CommRing R] {c : ComplexShape ℤ} {a b d : ℕ}
  {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + d))) c}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c}

/-- The objects in the two holes when the upper slot is replaced. -/
theorem update_zero_eq_stackSlots (W : ∀ i, ShiftedDotted R (stackSizes a b d i))
    (Z : ShiftedDotted R (b + d)) : Function.update W 0 Z = stackSlots Z (W 1) :=
  funext fun i => match i with
    | ⟨0, _⟩ => Function.update_self 0 Z W
    | ⟨1, _⟩ => Function.update_of_ne (β := fun i => ShiftedDotted R (stackSizes a b d i))
        (a := 1) (a' := 0) (by decide) Z W

/-- The objects in the two holes when the lower slot is replaced. -/
theorem update_one_eq_stackSlots (W : ∀ i, ShiftedDotted R (stackSizes a b d i))
    (Z : ShiftedDotted R (a + b)) : Function.update W 1 Z = stackSlots (W 0) Z :=
  funext fun i => match i with
    | ⟨0, _⟩ => Function.update_of_ne (β := fun i => ShiftedDotted R (stackSizes a b d i))
        (a := 0) (a' := 1) (by decide) Z W
    | ⟨1, _⟩ => Function.update_self 1 Z W

/-- The upper slot of stacking with the lower one fixed is stacking below. -/
noncomputable def slotZeroIso (W : ∀ i, ShiftedDotted R (stackSizes a b d i)) :
    slotFunctor (stackOp a b d R) 0 W ≅ stackBot d (W 1) :=
  NatIso.ofComponents
    (fun Z => (stackOp a b d R).mapIso (eqToIso (update_zero_eq_stackSlots W Z)))
    fun {Z Z'} f => by
      change (stackOp a b d R).map _ ≫ _ = _ ≫ (stackOp a b d R).map _
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      funext i
      rw [Pi.comp_apply, Pi.comp_apply, eqToIso.hom, eqToIso.hom, Functor.eqToHom_proj,
        Functor.eqToHom_proj]
      fin_cases i
      · exact (congrArg (· ≫ _) (slotUpdateHom_self W _ f)).trans
          (eqToHom_conj_comp_eqToHom f _ _ _ _)
      · simp [slotUpdateHom_of_ne, stackSlotsHom]
        exact (eqToHom_trans _ _).trans (Category.comp_id _).symm

/-- The lower slot of stacking with the upper one fixed is stacking on top. -/
noncomputable def slotOneIso (W : ∀ i, ShiftedDotted R (stackSizes a b d i)) :
    slotFunctor (stackOp a b d R) 1 W ≅ stackTop a (W 0) :=
  NatIso.ofComponents
    (fun Z => (stackOp a b d R).mapIso (eqToIso (update_one_eq_stackSlots W Z)))
    fun {Z Z'} f => by
      change (stackOp a b d R).map _ ≫ _ = _ ≫ (stackOp a b d R).map _
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      funext i
      rw [Pi.comp_apply, Pi.comp_apply, eqToIso.hom, eqToIso.hom, Functor.eqToHom_proj,
        Functor.eqToHom_proj]
      fin_cases i
      · simp [slotUpdateHom_of_ne, stackSlotsHom]
        exact (eqToHom_trans _ _).trans (Category.comp_id _).symm
      · exact (congrArg (· ≫ _) (slotUpdateHom_self W _ f)).trans
          (eqToHom_conj_comp_eqToHom f _ _ _ _)

/-- Two complexes that are contractible in all degrees are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_isContractibleOn_univ {V : Type u} [Category.{v} V]
    [Preadditive V] {ι : Type*} {sh : ComplexShape ι} {K L : HomologicalComplex V sh}
    (hK : K.IsContractibleOn Set.univ) (hL : L.IsContractibleOn Set.univ) :
    Nonempty (HomotopyEquiv K L) := by
  obtain ⟨H⟩ := hK.nonempty_homotopy
  obtain ⟨H'⟩ := hL.nonempty_homotopy
  exact ⟨⟨0, 0, (Homotopy.ofEq (by simp)).trans H.symm, (Homotopy.ofEq (by simp)).trans H'.symm⟩⟩

/-- The image of a complex under the upper slot of stacking is that under stacking below. -/
theorem nonempty_slotZero_complexIso (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + d))) c)
    (W : ∀ i, ShiftedDotted R (stackSizes a b d i)) (Y₁ : ShiftedDotted R (a + b))
    (hY₁ : W 1 = Y₁) :
    haveI := (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := d)).additive_slotFunctor 0 W
    Nonempty (((slotFunctor (stackOp a b d R) 0 W).mapMat_.mapHomologicalComplex c).obj X ≅
      ((stackBot d Y₁).mapMat_.mapHomologicalComplex c).obj X) := by
  have := (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := d)).additive_slotFunctor 0 W
  subst hY₁
  exact ⟨@mapSummandsIso (ShiftedDotted R (stackSizes a b d 0))
    (instCategoryShiftedDotted R _) (ShiftedDotted.instPreadditive R) (ShiftedDotted R (a + d)) _ _ _
    (slotFunctor (stackOp a b d R) 0 W) (stackBot d (W 1)) this (stackBot_additive _)
    (slotZeroIso W) X⟩

/-- The image of a complex under the lower slot of stacking is that under stacking on top. -/
theorem nonempty_slotOne_complexIso (Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c)
    (W : ∀ i, ShiftedDotted R (stackSizes a b d i)) (X₁ : ShiftedDotted R (b + d))
    (hX₁ : W 0 = X₁) :
    haveI := (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := d)).additive_slotFunctor 1 W
    Nonempty (((slotFunctor (stackOp a b d R) 1 W).mapMat_.mapHomologicalComplex c).obj Y ≅
      ((stackTop a X₁).mapMat_.mapHomologicalComplex c).obj Y) := by
  have := (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := d)).additive_slotFunctor 1 W
  subst hX₁
  exact ⟨@mapSummandsIso (ShiftedDotted R (stackSizes a b d 1))
    (instCategoryShiftedDotted R _) (ShiftedDotted.instPreadditive R) (ShiftedDotted R (a + d)) _ _ _
    (slotFunctor (stackOp a b d R) 1 W) (stackTop a (W 0)) this (stackTop_additive _)
    (slotOneIso W) Y⟩

/-- Stacking a summand of a zero object below makes every complex contractible. -/
theorem isContractibleOn_stackBot_of_isZero {M : Mat_ (ShiftedDotted R (a + b))} (h : IsZero M)
    (i : M.ι) (U : Set ℤ) :
    (((stackBot d (M.X i)).mapMat_.mapHomologicalComplex c).obj X).IsContractibleOn U := by
  refine IsContractibleOn.of_isZero fun p _ => (IsZero.iff_id_eq_zero _).2 ?_
  ext j k
  exact ((stackTop a ((X.X p).X j)).map_isZero (Mat_.isZero_summand h i)).eq_of_src _ _

/-- Stacking a summand of a zero object on top makes every complex contractible. -/
theorem isContractibleOn_stackTop_of_isZero {M : Mat_ (ShiftedDotted R (b + d))} (h : IsZero M)
    (i : M.ι) (U : Set ℤ) :
    (((stackTop a (M.X i)).mapMat_.mapHomologicalComplex c).obj Y).IsContractibleOn U := by
  refine IsContractibleOn.of_isZero fun p _ => (IsZero.iff_id_eq_zero _).2 ?_
  ext j k
  exact ((stackBot d ((Y.X p).X j)).map_isZero (Mat_.isZero_summand h i)).eq_of_src _ _

/-- **Absorption of the lower factor.**  If `Y` is zero in positive degrees and every summand of
`Y` but `z` in degree `0` makes `X` contractible when stacked below it, `X ⊗ Y` is homotopy
equivalent to `X` with `z` stacked below. -/
theorem nonempty_homotopyEquiv_stackComplex_bot (hc : StepsByOne c) (hX : boundedAbove X)
    (hY : boundedAbove Y) (hpos : ∀ p, 0 < p → IsZero (Y.X p)) (z : (Y.X 0).ι)
    (h : ∀ y : Σ p, (Y.X p).ι, y ≠ ⟨0, z⟩ →
      (((stackBot d ((Y.X y.1).X y.2)).mapMat_.mapHomologicalComplex c).obj X).IsContractibleOn
        Set.univ) :
    Nonempty (HomotopyEquiv (stackComplex hc X Y hX hY)
      (((stackBot d ((Y.X 0).X z)).mapMat_.mapHomologicalComplex c).obj X)) := by
  have hF : IsSlotAdditive (stackOp a b d R) := isSlotAdditive_stackOp
  have col : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l),
      haveI := hF.additive_slotFunctor 0 (chosenObj (stackFamily X Y) x)
      Nonempty
        (((slotFunctor (stackOp a b d R) 0
            (chosenObj (stackFamily X Y) x)).mapMat_.mapHomologicalComplex c).obj X ≅
          ((stackBot d ((Y.X (x 1).1).X (x 1).2)).mapMat_.mapHomologicalComplex c).obj X) := fun x => by
    exact nonempty_slotZero_complexIso X _ _ rfl
  have others : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l),
      (⟨(x 1).1, (x 1).2⟩ : Σ p, (Y.X p).ι) ≠ ⟨0, z⟩ →
      haveI := hF.additive_slotFunctor 0 (chosenObj (stackFamily X Y) x)
      (((slotFunctor (stackOp a b d R) 0
        (chosenObj (stackFamily X Y) x)).mapMat_.mapHomologicalComplex c).obj X).IsContractibleOn
          Set.univ := fun x hx => by
    obtain ⟨e⟩ := col x
    exact (h _ hx).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)
  by_cases h0 : IsZero (Y.X 0)
  · refine nonempty_homotopyEquiv_of_isContractibleOn_univ
      (isContractibleOn_boundedAboveOperation hF hc 0 (fun _ _ _ _ => Set.mem_univ _) fun x =>
        (others x fun e => (x 1).1.2 ?_).mono (Set.subset_univ _))
      (isContractibleOn_stackBot_of_isZero h0 z _)
    have e' : ((x 1).1 : ℤ) = 0 := congrArg Sigma.fst e
    rw [e']
    exact h0
  by_cases hne : Nonempty (ComplexSummand X)
  · obtain ⟨w⟩ := hne
    let z' : ComplexSummand (stackFamily X Y 1) := ⟨⟨0, h0⟩, z⟩
    let x₀ : ∀ l, ComplexSummand (stackFamily X Y l) := fun l => match l with
      | ⟨0, _⟩ => w
      | ⟨1, _⟩ => z'
    have hne' : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l), x 1 ≠ x₀ 1 →
        (⟨(x 1).1, (x 1).2⟩ : Σ p, (Y.X p).ι) ≠ ⟨0, z⟩ := fun x hx e => by
      have key : ∀ (y : ComplexSummand Y), (⟨y.1, y.2⟩ : Σ p, (Y.X p).ι) = ⟨0, z⟩ →
          y = ⟨⟨0, h0⟩, z⟩ := by
        rintro ⟨⟨p, hp⟩, y⟩ e'
        obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e'
        subst e₁
        rw [show y = z from eq_of_heq e₂]
      exact hx (key (x 1) e)
    obtain ⟨e⟩ := nonempty_homotopyEquiv_topColumn_two (G := stackOp a b d R)
      (Θ := stackFamily X Y) (hΘ := boundedAbove_stackFamily hX hY) hF hc (i := 0) (j := 1)
      (by decide) x₀ rfl hpos fun x hx => others x (hne' x hx)
    obtain ⟨e'⟩ := col x₀
    exact ⟨e.trans (HomotopyEquiv.ofIso e')⟩
  · have hX0 : ∀ p, IsZero (X.X p) := fun p => by
      by_contra hp
      by_cases hi : Nonempty (X.X p).ι
      · obtain ⟨i⟩ := hi
        exact hne ⟨⟨⟨p, hp⟩, i⟩⟩
      · refine hp ((IsZero.iff_id_eq_zero _).2 ?_)
        ext i
        exact absurd ⟨i⟩ hi
    refine nonempty_homotopyEquiv_of_isContractibleOn_univ
      (IsContractibleOn.of_isZero fun r _ => (IsZero.iff_id_eq_zero _).2 ?_)
      (IsContractibleOn.of_isZero fun p _ => (stackBot d _).mapMat_.map_isZero (hX0 p))
    ext x
    exact absurd ⟨x.1 0⟩ hne

/-- **Absorption of the upper factor.**  If `X` is zero in positive degrees and every summand of
`X` but `z` in degree `0` makes `Y` contractible when stacked on top of it, `X ⊗ Y` is homotopy
equivalent to `Y` with `z` stacked on top. -/
theorem nonempty_homotopyEquiv_stackComplex_top (hc : StepsByOne c) (hX : boundedAbove X)
    (hY : boundedAbove Y) (hpos : ∀ p, 0 < p → IsZero (X.X p)) (z : (X.X 0).ι)
    (h : ∀ y : Σ p, (X.X p).ι, y ≠ ⟨0, z⟩ →
      (((stackTop a ((X.X y.1).X y.2)).mapMat_.mapHomologicalComplex c).obj Y).IsContractibleOn
        Set.univ) :
    Nonempty (HomotopyEquiv (stackComplex hc X Y hX hY)
      (((stackTop a ((X.X 0).X z)).mapMat_.mapHomologicalComplex c).obj Y)) := by
  have hF : IsSlotAdditive (stackOp a b d R) := isSlotAdditive_stackOp
  have col : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l),
      haveI := hF.additive_slotFunctor 1 (chosenObj (stackFamily X Y) x)
      Nonempty
        (((slotFunctor (stackOp a b d R) 1
            (chosenObj (stackFamily X Y) x)).mapMat_.mapHomologicalComplex c).obj Y ≅
          ((stackTop a ((X.X (x 0).1).X (x 0).2)).mapMat_.mapHomologicalComplex c).obj Y) := fun x => by
    exact nonempty_slotOne_complexIso Y _ _ rfl
  have others : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l),
      (⟨(x 0).1, (x 0).2⟩ : Σ p, (X.X p).ι) ≠ ⟨0, z⟩ →
      haveI := hF.additive_slotFunctor 1 (chosenObj (stackFamily X Y) x)
      (((slotFunctor (stackOp a b d R) 1
        (chosenObj (stackFamily X Y) x)).mapMat_.mapHomologicalComplex c).obj Y).IsContractibleOn
          Set.univ := fun x hx => by
    obtain ⟨e⟩ := col x
    exact (h _ hx).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)
  by_cases h0 : IsZero (X.X 0)
  · refine nonempty_homotopyEquiv_of_isContractibleOn_univ
      (isContractibleOn_boundedAboveOperation hF hc 1 (fun _ _ _ _ => Set.mem_univ _) fun x =>
        (others x fun e => (x 0).1.2 ?_).mono (Set.subset_univ _))
      (isContractibleOn_stackTop_of_isZero h0 z _)
    have e' : ((x 0).1 : ℤ) = 0 := congrArg Sigma.fst e
    rw [e']
    exact h0
  by_cases hne : Nonempty (ComplexSummand Y)
  · obtain ⟨w⟩ := hne
    let z' : ComplexSummand (stackFamily X Y 0) := ⟨⟨0, h0⟩, z⟩
    let x₀ : ∀ l, ComplexSummand (stackFamily X Y l) := fun l => match l with
      | ⟨0, _⟩ => z'
      | ⟨1, _⟩ => w
    have hne' : ∀ x : ∀ l, ComplexSummand (stackFamily X Y l), x 0 ≠ x₀ 0 →
        (⟨(x 0).1, (x 0).2⟩ : Σ p, (X.X p).ι) ≠ ⟨0, z⟩ := fun x hx e => by
      have key : ∀ (y : ComplexSummand X), (⟨y.1, y.2⟩ : Σ p, (X.X p).ι) = ⟨0, z⟩ →
          y = ⟨⟨0, h0⟩, z⟩ := by
        rintro ⟨⟨p, hp⟩, y⟩ e'
        obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e'
        subst e₁
        rw [show y = z from eq_of_heq e₂]
      exact hx (key (x 0) e)
    obtain ⟨e⟩ := nonempty_homotopyEquiv_topColumn_two (G := stackOp a b d R)
      (Θ := stackFamily X Y) (hΘ := boundedAbove_stackFamily hX hY) hF hc (i := 1) (j := 0)
      (by decide) x₀ rfl hpos fun x hx => others x (hne' x hx)
    obtain ⟨e'⟩ := col x₀
    exact ⟨e.trans (HomotopyEquiv.ofIso e')⟩
  · have hY0 : ∀ p, IsZero (Y.X p) := fun p => by
      by_contra hp
      by_cases hi : Nonempty (Y.X p).ι
      · obtain ⟨i⟩ := hi
        exact hne ⟨⟨⟨p, hp⟩, i⟩⟩
      · refine hp ((IsZero.iff_id_eq_zero _).2 ?_)
        ext i
        exact absurd ⟨i⟩ hi
    refine nonempty_homotopyEquiv_of_isContractibleOn_univ
      (IsContractibleOn.of_isZero fun r _ => (IsZero.iff_id_eq_zero _).2 ?_)
      (IsContractibleOn.of_isZero fun p _ => (stackTop a _).mapMat_.map_isZero (hY0 p))
    ext x
    exact absurd ⟨x.1 1⟩ hne

end BarNatan
