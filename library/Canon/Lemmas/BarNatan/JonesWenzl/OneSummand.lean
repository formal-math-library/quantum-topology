/-
Complexes with a single summand, and their stacks.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Model
import Canon.Lemmas.BarNatan.JonesWenzl.SummandBound

/-!
# Complexes with one summand

`BarNatan.oneSummand r X` is the complex whose only summand is `X`, in degree `r`.  Unlike a
complex concentrated in one degree, its chain objects in the other degrees have no summand.

## Main results

* `BarNatan.diagramIsoOneSummand`: the complex of a smoothing in degree `0` has one summand.
* `BarNatan.nonempty_stack_oneSummand`: the stack of two complexes with one summand is the complex
  of the stacked objects in the sum of the degrees.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

universe v u

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

variable (c) in
/-- The complex whose only summand is `X`, in degree `r`. -/
def oneSummand (r : ℤ) (X : C) : HomologicalComplex (Mat_ C) c where
  X i := ⟨PLift (i = r), fun _ => X⟩
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- A formal direct sum without summands is a zero object. -/
theorem isZero_mat_of_isEmpty (M : Mat_ C) [IsEmpty M.ι] : IsZero M :=
  ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by ext i; exact isEmptyElim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by ext _ j; exact isEmptyElim j⟩⟩⟩

/-- The complex of one summand is zero outside its degree. -/
theorem isZero_oneSummand {r i : ℤ} (X : C) (h : i ≠ r) : IsZero ((oneSummand c r X).X i) :=
  haveI : IsEmpty ((oneSummand c r X).X i).ι := ⟨fun x => h x.down⟩
  isZero_mat_of_isEmpty _

/-- The complex of one summand is bounded above. -/
theorem boundedAbove_oneSummand (r : ℤ) (X : C) : boundedAbove (oneSummand c r X) :=
  ⟨r, fun _ hi => isZero_oneSummand X (ne_of_gt hi)⟩

/-- The complex of one summand has summands in one degree only. -/
theorem finite_support_oneSummand (r : ℤ) (X : C) :
    {i | Nonempty ((oneSummand c r X).X i).ι}.Finite :=
  (Set.finite_singleton r).subset fun _ ⟨x⟩ => x.down

/-- Isomorphic objects give isomorphic complexes of one summand. -/
def oneSummandMapIso (r : ℤ) {X Y : C} (e : X ≅ Y) : oneSummand c r X ≅ oneSummand c r Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i =>
      { hom := fun _ _ => e.hom
        inv := fun _ _ => e.inv
        hom_inv_id := by
          ext a b
          obtain rfl : a = b := Subsingleton.elim (α := PLift (i = r)) _ _
          rw [Mat_.id_apply_self]
          exact (Fintype.sum_subsingleton (fun _ : PLift (i = r) => e.hom ≫ e.inv) a).trans
            e.hom_inv_id
        inv_hom_id := by
          ext a b
          obtain rfl : a = b := Subsingleton.elim (α := PLift (i = r)) _ _
          rw [Mat_.id_apply_self]
          exact (Fintype.sum_subsingleton (fun _ : PLift (i = r) => e.inv ≫ e.hom) a).trans
            e.inv_hom_id })
    fun _ _ _ => comp_zero.trans zero_comp.symm

end

section Stack

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ}

/-- The bounds of a complex of one summand are those of its object. -/
theorem within_oneSummand {σ A B r : ℤ} {k : ℕ} {X : ShiftedDotted R k}
    (h : Within σ A B r X) : ∀ i x, Within σ A B i (((oneSummand sh r X).X i).X x) :=
  fun i x => by
    obtain rfl : i = r := x.down
    exact h

/-- The formal sum with the one summand in degree `0`, as the chain object of the complex of one
summand. -/
def embeddingIsoOneSummand {k : ℕ} (X : ShiftedDotted R k) :
    (Mat_.embedding (ShiftedDotted R k)).obj X ≅ (oneSummand sh 0 X).X 0 where
  hom := fun _ _ => 𝟙 X
  inv := fun _ _ => 𝟙 X
  hom_inv_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PUnit) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PLift ((0 : ℤ) = 0) => 𝟙 X ≫ 𝟙 X) ⟨rfl⟩).trans
      (Category.id_comp (𝟙 X))
  inv_hom_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PLift ((0 : ℤ) = 0)) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PUnit => 𝟙 X ≫ 𝟙 X) PUnit.unit).trans
      (Category.id_comp (𝟙 X))

/-- The complex of a smoothing in degree `0` is the complex of one summand. -/
def diagramIsoOneSummand {k : ℕ} (O : Smoothing k) :
    diagramComplex R sh O ≅ oneSummand sh 0 (ShiftedDotted.of R O 0) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => if h : i = 0 then
      HomologicalComplex.singleObjXIsoOfEq sh 0 _ i h ≪≫ embeddingIsoOneSummand _ ≪≫
        (oneSummand sh 0 (ShiftedDotted.of R O 0)).XIsoOfEq h.symm
      else (HomologicalComplex.isZero_single_obj_X sh 0 _ i h).iso (isZero_oneSummand _ h))
    fun i j _ => by
      rw [show (diagramComplex R sh O).d i j = 0 from HomologicalComplex.single_obj_d _ _ _ _ _,
        show (oneSummand sh 0 (ShiftedDotted.of R O 0)).d i j = 0 from rfl, comp_zero, zero_comp]

/-- Stacking with a zero object gives a zero object. -/
theorem id_stackObj_eq_zero {X : ShiftedDotted R (b + c)} {Y : ShiftedDotted R (a + b)}
    (h : 𝟙 X = 0 ∨ 𝟙 Y = 0) : 𝟙 (stackObj X Y) = 0 := by
  rw [← stackMap_id]
  rcases h with h | h
  · rw [h]
    exact add_eq_left.1 ((stackMap_add_left (0 : X ⟶ X) 0 (𝟙 Y)).symm.trans (by rw [add_zero]))
  · rw [h]
    exact add_eq_left.1 ((stackMap_add_right (𝟙 X) (0 : Y ⟶ Y) 0).symm.trans (by rw [add_zero]))

/-- The object of a choice of summands in a stack of two complexes of one summand. -/
theorem stackOp_obj_chosen (r r' : ℤ) (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b))
    (z : ∀ i, ComplexSummand (stackFamily (oneSummand sh r X) (oneSummand sh r' Y) i)) :
    (stackOp a b c R).obj (fun i =>
      ((stackFamily (oneSummand sh r X) (oneSummand sh r' Y) i).X (z i).1).X (z i).2) =
      stackObj X Y :=
  congrArg (stackOp a b c R).obj (funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl)

/-- The formal sum of one summand vanishes only if the identity of the summand does. -/
theorem id_eq_zero_of_isZero {k : ℕ} (r : ℤ) (X : ShiftedDotted R k)
    (h : IsZero ((oneSummand sh r X).X r)) : 𝟙 X = 0 := by
  have e := congrFun (congrFun (h.eq_of_src (𝟙 ((oneSummand sh r X).X r)) 0) ⟨rfl⟩) ⟨rfl⟩
  exact (Mat_.id_apply_self ((oneSummand sh r X).X r) ⟨rfl⟩).symm.trans e

/-- **The stack of two complexes of one summand.** -/
theorem nonempty_stack_oneSummand (hc : StepsByOne sh) (r r' : ℤ) (X : ShiftedDotted R (b + c))
    (Y : ShiftedDotted R (a + b)) :
    Nonempty (stackComplex hc (oneSummand sh r X) (oneSummand sh r' Y)
      (boundedAbove_oneSummand r X) (boundedAbove_oneSummand r' Y) ≅
        oneSummand sh (r + r') (stackObj X Y)) := by
  classical
  let T := stackComplex hc (oneSummand sh r X) (oneSummand sh r' Y)
    (boundedAbove_oneSummand r X) (boundedAbove_oneSummand r' Y)
  let U := oneSummand sh (r + r') (stackObj X Y)
  have hdeg : ∀ s (z : (T.X s).ι), s = r + r' := by
    rintro s ⟨z, hz⟩
    rw [← hz, Fin.sum_univ_two, show ((z 0).1 : ℤ) = r from (z 0).2.down,
      show ((z 1).1 : ℤ) = r' from (z 1).2.down]
  have hne : ∀ s, s ≠ r + r' → IsZero (T.X s) := fun s hs =>
    haveI : IsEmpty (T.X s).ι := ⟨fun z => hs (hdeg s z)⟩
    isZero_mat_of_isEmpty _
  have hsub : ∀ s, Subsingleton (T.X s).ι := by
    refine fun s => ⟨fun z w => Subtype.ext (funext fun i => ?_)⟩
    match i with
    | ⟨0, _⟩ =>
      obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := z.1 ⟨0, by omega⟩
      obtain ⟨⟨q, hq⟩, ⟨v⟩⟩ := w.1 ⟨0, by omega⟩
      obtain rfl : p = r := u
      obtain rfl : q = p := v
      rfl
    | ⟨1, _⟩ =>
      obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := z.1 ⟨1, by omega⟩
      obtain ⟨⟨q, hq⟩, ⟨v⟩⟩ := w.1 ⟨1, by omega⟩
      obtain rfl : p = r' := u
      obtain rfl : q = p := v
      rfl
  have key : Nonempty (T.X (r + r') ≅ U.X (r + r')) := by
    by_cases h0 : 𝟙 X = 0 ∨ 𝟙 Y = 0
    · have hz := id_stackObj_eq_zero h0
      refine ⟨IsZero.iso ((IsZero.iff_id_eq_zero _).2 ?_) ((IsZero.iff_id_eq_zero _).2 ?_)⟩
      · ext z w
        obtain rfl : z = w := (hsub _).elim _ _
        have e : 𝟙 ((T.X (r + r')).X z) = 0 := by
          change 𝟙 ((stackOp a b c R).obj _) = 0
          rw [stackOp_obj_chosen r r' X Y z.1]
          exact hz
        exact (Mat_.id_apply_self _ z).trans e
      · ext z w
        obtain rfl : z = w := Subsingleton.elim (α := PLift _) _ _
        exact (Mat_.id_apply_self _ z).trans hz
    · push Not at h0
      let z₀ : (T.X (r + r')).ι := ⟨fun i => match i with
        | ⟨0, _⟩ => ⟨⟨r, fun h => h0.1 (id_eq_zero_of_isZero r X h)⟩, ⟨rfl⟩⟩
        | ⟨1, _⟩ => ⟨⟨r', fun h => h0.2 (id_eq_zero_of_isZero r' Y h)⟩, ⟨rfl⟩⟩,
        Fin.sum_univ_two _⟩
      let u₀ : (U.X (r + r')).ι := ⟨rfl⟩
      have := hsub (r + r')
      have : Subsingleton (U.X (r + r')).ι := inferInstanceAs (Subsingleton (PLift _))
      refine ⟨{ hom := fun z _ => eqToHom (stackOp_obj_chosen r r' X Y z.1)
                inv := fun _ z => eqToHom (stackOp_obj_chosen r r' X Y z.1).symm
                hom_inv_id := ?_, inv_hom_id := ?_ }⟩
      · ext z w
        obtain rfl : z = w := Subsingleton.elim _ _
        rw [Mat_.id_apply_self]
        exact (Fintype.sum_subsingleton _ u₀).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
      · ext u v
        obtain rfl : u = v := Subsingleton.elim (α := PLift _) _ _
        rw [Mat_.id_apply_self]
        exact (Fintype.sum_subsingleton _ z₀).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  obtain ⟨key⟩ := key
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun s => if h : s = r + r' then T.XIsoOfEq h ≪≫ key ≪≫ U.XIsoOfEq h.symm
      else (hne s h).iso (isZero_oneSummand _ h)) fun i j hij => ?_⟩
  obtain ⟨e, he, hrel⟩ := hc.exists_step
  rw [show U.d i j = 0 from rfl, comp_zero]
  by_cases hi : i = r + r'
  · have hj : j ≠ r + r' := by
      obtain ⟨k, hk⟩ := he
      have := hrel i j hij
      omega
    rw [(hne j hj).eq_of_tgt (T.d i j) 0, zero_comp]
  · exact (hne i hi).eq_of_src _ _

end Stack

end BarNatan

end
