/-
Morphisms that keep members of pairs and triples of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedProjections

/-!
# Keeping members of pairs and triples

The covering morphisms that keep the first or the last two of three marked surfaces, exchange two,
drop all members when none has marks, and create one from none, with their composites with the
morphisms to the members.

* `FactorizationHomology.Bridge.inertTo_val`: the morphism to a member keeps it by the identity.
* `keepFirstTwo`, `keepLastTwo`, `crossHom`, `addEmpty`, `dropMembers`, `emptyTo`.
* `joinFirst_inertTo_zero`, `joinLast_inertTo_one` and the others: the composites.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B C A' B' : MarkedPointSurface.{w + 1}}

/-- The morphism to a member keeps it by the identity. -/
theorem inertTo_val (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    (inertTo X i).1 = Fam.memberHom X.fam i := by
  refine Subtype.ext (funext fun l => ?_)
  by_cases h : l = i
  · subst h
    rw [slot_spec (inertTo X l).1 (index_inertTo_eq_some (j := (0 : Fin 1)).2 rfl), slot_inertTo]
    exact (Fam.memberHom_apply_self X.fam l).symm
  · rw [Fam.Hom.eq_inl_of_index_eq_none _ ((congrFun (index_inertTo X i) l).trans (if_neg h))]
    exact (Fam.memberHom_apply_of_ne X.fam h).symm

/-- The components of keeping the first two of three. -/
def keepFirstComponent :
    ∀ i : Fin 3, Fam.Component (markedTriple A B C).fam (markedPair A B).fam i
  | 0 => Sum.inr ⟨(0 : Fin 2), 𝟙 A⟩
  | 1 => Sum.inr ⟨(1 : Fin 2), 𝟙 B⟩
  | 2 => Sum.inl PUnit.unit

theorem index_eq_of_keepFirst {i : Fin 3} {j : Fin 2} {f}
    (h : keepFirstComponent (A := A) (B := B) (C := C) i = Sum.inr ⟨j, f⟩) : i.val = j.val := by
  revert f
  fin_cases i <;> intro f h
  · exact congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
  · exact congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
  · exact absurd h Sum.inl_ne_inr

/-- Keeping the first two of three. -/
def keepFirstTwo (A B C : MarkedPointSurface.{w + 1}) : markedTriple A B C ⟶ markedPair A B :=
  ⟨⟨keepFirstComponent, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext ((index_eq_of_keepFirst h).trans
        (index_eq_of_keepFirst h').symm)) hne⟩,
    fun j q _ => by
      fin_cases j
      exacts [⟨(0 : Fin 3), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩,
        ⟨(1 : Fin 3), 𝟙 B, rfl, q, MarkedPointSurface.forget.map_id_apply B q⟩]⟩

/-- The components of keeping the last two of three. -/
def keepLastComponent :
    ∀ i : Fin 3, Fam.Component (markedTriple A B C).fam (markedPair B C).fam i
  | 0 => Sum.inl PUnit.unit
  | 1 => Sum.inr ⟨(0 : Fin 2), 𝟙 B⟩
  | 2 => Sum.inr ⟨(1 : Fin 2), 𝟙 C⟩

theorem index_eq_of_keepLast {i : Fin 3} {j : Fin 2} {f}
    (h : keepLastComponent (A := A) (B := B) (C := C) i = Sum.inr ⟨j, f⟩) :
    i.val = j.val + 1 := by
  revert f
  fin_cases i <;> intro f h
  · exact absurd h Sum.inl_ne_inr
  · rw [← (Sigma.mk.inj (Sum.inr.inj h)).1]; rfl
  · rw [← (Sigma.mk.inj (Sum.inr.inj h)).1]; rfl

/-- Keeping the last two of three. -/
def keepLastTwo (A B C : MarkedPointSurface.{w + 1}) : markedTriple A B C ⟶ markedPair B C :=
  ⟨⟨keepLastComponent, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext ((index_eq_of_keepLast h).trans
        (index_eq_of_keepLast h').symm)) hne⟩,
    fun j q _ => by
      fin_cases j
      exacts [⟨(1 : Fin 3), 𝟙 B, rfl, q, MarkedPointSurface.forget.map_id_apply B q⟩,
        ⟨(2 : Fin 3), 𝟙 C, rfl, q, MarkedPointSurface.forget.map_id_apply C q⟩]⟩

/-- The components of exchanging two. -/
def crossComponent : ∀ i : Fin 2, Fam.Component (markedPair A B).fam (markedPair B A).fam i
  | 0 => Sum.inr ⟨(1 : Fin 2), 𝟙 A⟩
  | 1 => Sum.inr ⟨(0 : Fin 2), 𝟙 B⟩

theorem index_eq_of_cross {i : Fin 2} {j : Fin 2} {f}
    (h : crossComponent (A := A) (B := B) i = Sum.inr ⟨j, f⟩) : i.val + j.val = 1 := by
  revert f
  fin_cases i <;> intro f h
  · rw [← (Sigma.mk.inj (Sum.inr.inj h)).1]; rfl
  · rw [← (Sigma.mk.inj (Sum.inr.inj h)).1]; rfl

/-- Exchanging two. -/
def crossHom (A B : MarkedPointSurface.{w + 1}) : markedPair A B ⟶ markedPair B A :=
  ⟨⟨crossComponent, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext (Nat.add_right_cancel
        ((index_eq_of_cross h).trans (index_eq_of_cross h').symm))) hne⟩,
    fun j q _ => by
      fin_cases j
      exacts [⟨(1 : Fin 2), 𝟙 B, rfl, q, MarkedPointSurface.forget.map_id_apply B q⟩,
        ⟨(0 : Fin 2), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩]⟩

/-- A surface beside an empty one without marks. -/
def addEmpty (A : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    markedOne A ⟶ markedPair A (unmarked D) :=
  ⟨Fam.Hom.ofIndexed (X := (markedOne A).fam) (Y := (markedPair A (unmarked D)).fam)
      (fun _ => (0 : Fin 2)) (fun _ => 𝟙 A) (fun _ => injective_markedForget_map _)
      fun _ _ h => absurd h Mfld2Op.fin_one_not_lt,
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 1), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩
      · exact absurd hq (Finset.notMem_empty _)⟩

/-- The family of no surface. -/
abbrev noMembers : coveringClass.{w + 1}.Wide :=
  ⟨⟨0, fun i => i.elim0⟩⟩

/-- Dropping every member. -/
def dropMembers (X : coveringClass.{w + 1}.Wide) : X ⟶ noMembers :=
  ⟨⟨fun _ => Sum.inl PUnit.unit, fun _ _ _ h => absurd h (by simp),
    fun _ _ _ _ _ _ h => absurd h (by simp)⟩, fun j => j.elim0⟩

/-- A surface without marks from none. -/
def emptyTo (D : Surface.{w + 1} false) : noMembers ⟶ markedOne (unmarked D) :=
  ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    coversMarks_of_marks_eq_empty _ fun _ => rfl⟩

theorem markedHom_ext {X : coveringClass.{w + 1}.Wide} {Y : coveringClass.{w + 1}.Wide}
    {F G : X ⟶ Y} (h : ∀ i, F.1.1 i = G.1.1 i) : F = G :=
  FamClass.wide_ext (Subtype.ext (funext h))

theorem comp_inertTo_apply {X Y : coveringClass.{w + 1}.Wide} (F : X ⟶ Y) (j : Fin Y.fam.1)
    (i : Fin X.fam.1) :
    (F ≫ inertTo Y j).1.1 i = Fam.compComponent (F.1.1 i) (Fam.memberHom Y.fam j).1 :=
  congrArg (fun G : Y.fam ⟶ _ => Fam.compComponent (F.1.1 i) G.1) (inertTo_val Y j)

theorem comp_member_self {X Y : coveringClass.{w + 1}.Wide} {i : Fin X.fam.1} {j : Fin Y.fam.1}
    (f : X.fam.2 i ⟶ Y.fam.2 j) :
    Fam.compComponent (Sum.inr ⟨j, f⟩ : Fam.Component X.fam Y.fam i) (Fam.memberHom Y.fam j).1 =
      Sum.inr ⟨(0 : Fin 1), f⟩ :=
  (Fam.compComponent_inr_of_eq_inr f (Fam.memberHom_apply_self Y.fam j)).trans
    (congrArg (fun g : X.fam.2 i ⟶ Y.fam.2 j =>
      (Sum.inr ⟨(0 : Fin 1), g⟩ : Fam.Component X.fam
        (coveredSingle.obj (memberSurface Y j)).fam i)) (Category.comp_id f))

theorem comp_member_ne {X Y : coveringClass.{w + 1}.Wide} {i : Fin X.fam.1} {j j' : Fin Y.fam.1}
    (h : j' ≠ j) (f : X.fam.2 i ⟶ Y.fam.2 j') :
    Fam.compComponent (Sum.inr ⟨j', f⟩ : Fam.Component X.fam Y.fam i) (Fam.memberHom Y.fam j).1 =
      Sum.inl PUnit.unit :=
  Fam.compComponent_inr_of_eq_inl f (Fam.memberHom_apply_of_ne Y.fam h)

theorem comp_pairTo_zero {T : coveringClass.{w + 1}.Wide} {i : Fin T.fam.1}
    {D : MarkedPointSurface.{w + 1}} (f : A ⟶ D) (g : B ⟶ D) (hd hc) (e : T.fam.2 i ⟶ A)
    {k : T.fam.2 i ⟶ D} (he : e ≫ f = k) :
    Fam.compComponent (Sum.inr ⟨(0 : Fin 2), e⟩ : Fam.Component T.fam (markedPair A B).fam i)
        (pairTo f g hd hc).1.1 = Sum.inr ⟨(0 : Fin 1), k⟩ := by
  subst he
  exact Fam.compComponent_inr_of_eq_inr (X := T.fam) (Y := (markedPair A B).fam)
    (Z := (markedOne D).fam) (i := i) (j := (0 : Fin 2)) (G := (pairTo f g hd hc).1.1)
    (m := (0 : Fin 1)) (g := f) e rfl

theorem comp_pairTo_one {T : coveringClass.{w + 1}.Wide} {i : Fin T.fam.1}
    {D : MarkedPointSurface.{w + 1}} (f : A ⟶ D) (g : B ⟶ D) (hd hc) (e : T.fam.2 i ⟶ B)
    {k : T.fam.2 i ⟶ D} (he : e ≫ g = k) :
    Fam.compComponent (Sum.inr ⟨(1 : Fin 2), e⟩ : Fam.Component T.fam (markedPair A B).fam i)
        (pairTo f g hd hc).1.1 = Sum.inr ⟨(0 : Fin 1), k⟩ := by
  subst he
  exact Fam.compComponent_inr_of_eq_inr (X := T.fam) (Y := (markedPair A B).fam)
    (Z := (markedOne D).fam) (i := i) (j := (1 : Fin 2)) (G := (pairTo f g hd hc).1.1)
    (m := (0 : Fin 1)) (g := g) e rfl

theorem crossHom_inertTo_zero (A B : MarkedPointSurface.{w + 1}) :
    crossHom A B ≫ inertTo (markedPair B A) (0 : Fin 2) = inertTo (markedPair A B) (1 : Fin 2) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
    · exact comp_member_self _

theorem crossHom_inertTo_one (A B : MarkedPointSurface.{w + 1}) :
    crossHom A B ≫ inertTo (markedPair B A) (1 : Fin 2) = inertTo (markedPair A B) (0 : Fin 2) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_self _
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _

theorem keepFirstTwo_inertTo_zero (A B C : MarkedPointSurface.{w + 1}) :
    keepFirstTwo A B C ≫ inertTo (markedPair A B) (0 : Fin 2) =
      inertTo (markedTriple A B C) (0 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_self _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
    · rfl

theorem keepFirstTwo_inertTo_one (A B C : MarkedPointSurface.{w + 1}) :
    keepFirstTwo A B C ≫ inertTo (markedPair A B) (1 : Fin 2) =
      inertTo (markedTriple A B C) (1 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_self _
    · rfl

theorem keepLastTwo_inertTo_zero (A B C : MarkedPointSurface.{w + 1}) :
    keepLastTwo A B C ≫ inertTo (markedPair B C) (0 : Fin 2) =
      inertTo (markedTriple A B C) (1 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · rfl
    · exact comp_member_self _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem keepLastTwo_inertTo_one (A B C : MarkedPointSurface.{w + 1}) :
    keepLastTwo A B C ≫ inertTo (markedPair B C) (1 : Fin 2) =
      inertTo (markedTriple A B C) (2 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · rfl
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_self _

theorem addEmpty_inertTo_zero (A : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    addEmpty A D ≫ inertTo (markedPair A (unmarked D)) (0 : Fin 2) = 𝟙 (markedOne A) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_member_self _

theorem addEmpty_inertTo_one (A : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    addEmpty A D ≫ inertTo (markedPair A (unmarked D)) (1 : Fin 2) =
      dropMembers (markedOne A) ≫ emptyTo D :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _

theorem joinFirst_inertTo_zero (f : A ⟶ A') (g : B ⟶ A') (hd hfg hh hd' hc') :
    joinFirst f g (𝟙 C) hd hfg hh ≫ inertTo (markedPair A' C) (0 : Fin 2) =
      keepFirstTwo A B C ≫ pairTo f g hd' hc' :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    · exact (comp_member_self _).trans
        (comp_pairTo_zero _ _ hd' hc' _ (Category.id_comp _)).symm
    · exact (comp_member_self _).trans
        (comp_pairTo_one _ _ hd' hc' _ (Category.id_comp _)).symm
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem joinFirst_inertTo_one (f : A ⟶ A') (g : B ⟶ A') (hd hfg hh) :
    joinFirst f g (𝟙 C) hd hfg hh ≫ inertTo (markedPair A' C) (1 : Fin 2) =
      inertTo (markedTriple A B C) (2 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_self _

theorem joinLast_inertTo_zero (g : B ⟶ B') (h : C ⟶ B') (hd hf hgh) :
    joinLast (𝟙 A) g h hd hf hgh ≫ inertTo (markedPair A B') (0 : Fin 2) =
      inertTo (markedTriple A B C) (0 : Fin 3) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_self _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem joinLast_inertTo_one (g : B ⟶ B') (h : C ⟶ B') (hd hf hgh hd' hc') :
    joinLast (𝟙 A) g h hd hf hgh ≫ inertTo (markedPair A B') (1 : Fin 2) =
      keepLastTwo A B C ≫ pairTo g h hd' hc' :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact (comp_member_self _).trans
        (comp_pairTo_zero _ _ hd' hc' _ (Category.id_comp _)).symm
    · exact (comp_member_self _).trans
        (comp_pairTo_one _ _ hd' hc' _ (Category.id_comp _)).symm

end FactorizationHomology.Bridge

end
