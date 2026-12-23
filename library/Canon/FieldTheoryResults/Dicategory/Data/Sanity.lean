/-
Tests for the data of a dicategory object.
-/
import Canon.FieldTheoryResults.Dicategory.Data
import Canon.Lemmas.FurtherNotions.ArrowDicategory
import Canon.Lemmas.FurtherNotions.IdentityTwoCells
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.Models.CategoryTheory.SignedLine
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Tests for the data of a dicategory object

Three examples fix the conventions. Paths between two points labelled by a bit, with the pairs of
parallel paths as 2-cells, show which composite has which source and target. The arrows of a
monoidal category, such as that of words with brackets, tell left from right: whiskers tensor with
an object on one side, and the upper identities are the two unitors. Their horizontal associator is
that of the monoidal category, so 1-cells need not compose associatively. A braided monoidal
category shows the eighteen 2-data: vertical composition is the tensor product and the switch is the
braiding. Numbers and groups give operations for which a part of the 2-data exists and the next does
not. Naturality makes the 3-cells of an identity 2-cell commute; where only identities are
2-morphisms, the 2-data are strict.
-/

noncomputable section

namespace FieldTheoryResults.Dicategory.Data.Sanity

open CategoryTheory MonoidalCategory ConcreteTwoCategory Dicategory BraidedDicategory

/-! ### Identities of equal objects -/

/-- An identity of equal objects is one. -/
theorem isEqToHom_eqToHom {C : Type} [Category.{0} C] {x y : C} (h : x = y) :
    IsEqToHom (eqToHom h) :=
  ⟨h, rfl⟩

/-- Identities of equal objects compose. -/
theorem isEqToHom_comp {C : Type} [Category.{0} C] {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (hf : IsEqToHom f) (hg : IsEqToHom g) : IsEqToHom (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', by simp⟩

/-- An endomorphism is an identity of equal objects exactly when it is the identity. -/
theorem isEqToHom_iff_eq_id {C : Type} [Category.{0} C] {x : C} (f : x ⟶ x) :
    IsEqToHom f ↔ f = 𝟙 x :=
  ⟨fun ⟨h, hf⟩ => hf.trans (eqToHom_refl x h), fun h => ⟨rfl, h⟩⟩

/-- Some automorphism is no identity of equal objects: the sign of a line. -/
theorem exists_not_isEqToHom :
    ∃ (C : Type) (_ : Category.{0} C) (x : C) (f : x ⟶ x), ¬ IsEqToHom f :=
  ⟨SignedLine, inferInstance, ⟨true⟩, ⟨true, rfl⟩, fun h => by
    obtain ⟨h₁, h₂⟩ := h
    exact absurd (congrArg Subtype.val h₂) (by simp only [eqToHom_refl]; decide)⟩

/-- The two signs of a line are not equal up to equalities of their ends. -/
theorem exists_not_isEqUpTo :
    ∃ (C : Type) (_ : Category.{0} C) (x : C) (f : x ⟶ x), ¬ IsEqUpTo f (𝟙 x) :=
  ⟨SignedLine, inferInstance, ⟨true⟩, ⟨true, rfl⟩, fun h => by
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact absurd (congrArg Subtype.val h₃)
      (by simp only [eqToHom_refl, Category.id_comp]; decide)⟩

/-! ### Paths between two points -/

/-- A type as a discrete category. -/
abbrev disc (β : Type) : ConcreteTwoCategory.cat.{0, 0}.Obj :=
  { carrier := Discrete β, str := ⟨⟩ }

/-- A morphism to a discrete category from a function constant along arrows. -/
def toDisc {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type} (f : X.carrier → β)
    (h : ∀ {x y : X.carrier}, (x ⟶ y) → f x = f y) : X ⟶ disc β :=
  ⟨{ obj := fun x => ⟨f x⟩, map := fun m => eqToHom (congrArg Discrete.mk (h m)) }, ⟨⟩⟩

/-- Morphisms to a discrete category with the same values are equal. -/
theorem disc_ext {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type} (f g : X ⟶ disc β)
    (h : ∀ x, (Hom.obj f x).as = (Hom.obj g x).as) : f = g :=
  hom_eq_of_sigma (Sigma.ext (CategoryTheory.Functor.ext (fun x => Discrete.ext (h x))
    (fun _ _ _ => Subsingleton.elim _ _)) HEq.rfl)

/-- An arrow of a discrete category is invertible. -/
theorem isIso_disc {β : Type} {a b : (disc β).carrier} (f : a ⟶ b) : IsIso f :=
  ⟨⟨eqToHom (Discrete.ext (Discrete.eq_of_hom f).symm), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩

/-- A labelled path: its source, its target and its label. -/
abbrev Path : Type := Bool × Bool × Bool

/-- A pair of parallel paths: source, target and the two labels. -/
abbrev Square : Type := Bool × Bool × Bool × Bool

/-- Points, labelled paths and pairs of parallel paths. -/
abbrev pathCells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := disc Bool
  C₁ := disc Path
  C₂ := disc Square
  s₀ := toDisc (fun p => p.as.1) fun m => by rw [Discrete.eq_of_hom m]
  t₀ := toDisc (fun p => p.as.2.1) fun m => by rw [Discrete.eq_of_hom m]
  s₁ := toDisc (fun q => (q.as.1, q.as.2.1, q.as.2.2.1)) fun m => by rw [Discrete.eq_of_hom m]
  t₁ := toDisc (fun q => (q.as.1, q.as.2.1, q.as.2.2.2)) fun m => by rw [Discrete.eq_of_hom m]
  target_source := disc_ext _ _ fun _ => rfl
  target_target := disc_ext _ _ fun _ => rfl
  isIso₀ := isIso_disc
  isIso₁ := isIso_disc
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Paths are concatenated, the labels added; squares are pasted. -/
abbrev pathOperations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := pathCells
  id₁ := toDisc (fun a => (a.as, a.as, false)) fun m => by rw [Discrete.eq_of_hom m]
  id₁_source := disc_ext _ _ fun _ => rfl
  id₁_target := disc_ext _ _ fun _ => rfl
  hcomp := toDisc (fun x => (x.fst.as.1, x.snd.as.2.1, xor x.fst.as.2.2 x.snd.as.2.2))
    fun m => by rw [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  hcomp_source := disc_ext _ _ fun _ => rfl
  hcomp_target := disc_ext _ _ fun _ => rfl
  id₂ := toDisc (fun p => (p.as.1, p.as.2.1, p.as.2.2, p.as.2.2))
    fun m => by rw [Discrete.eq_of_hom m]
  id₂_source := disc_ext _ _ fun _ => rfl
  id₂_target := disc_ext _ _ fun _ => rfl
  vcomp := toDisc (fun x => (x.fst.as.1, x.fst.as.2.1, x.fst.as.2.2.1, x.snd.as.2.2.2))
    fun m => by rw [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  vcomp_source := disc_ext _ _ fun _ => rfl
  vcomp_target := disc_ext _ _ fun x => by
    have e := congrArg Discrete.as x.eq
    simp only [Prod.ext_iff] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 rfl)
  whiskerR := toDisc (fun x => (x.fst.as.1, x.snd.as.2.1, xor x.fst.as.2.2.1 x.snd.as.2.2,
      xor x.fst.as.2.2.2 x.snd.as.2.2))
    fun m => by rw [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  whiskerR_source := disc_ext _ _ fun _ => rfl
  whiskerR_target := disc_ext _ _ fun _ => rfl
  whiskerL := toDisc (fun x => (x.fst.as.1, x.snd.as.2.1, xor x.fst.as.2.2 x.snd.as.2.2.1,
      xor x.fst.as.2.2 x.snd.as.2.2.2))
    fun m => by rw [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  whiskerL_source := disc_ext _ _ fun _ => rfl
  whiskerL_target := disc_ext _ _ fun _ => rfl
  leftId := toDisc (fun p => (p.as.1, p.as.2.1, p.as.2.2, p.as.2.2))
    fun m => by rw [Discrete.eq_of_hom m]
  leftId_source := disc_ext _ _ fun x => Prod.ext rfl (Prod.ext rfl (Bool.false_xor _).symm)
  leftId_target := disc_ext _ _ fun _ => rfl
  rightId := toDisc (fun p => (p.as.1, p.as.2.1, p.as.2.2, p.as.2.2))
    fun m => by rw [Discrete.eq_of_hom m]
  rightId_source := disc_ext _ _ fun x => Prod.ext rfl (Prod.ext rfl (Bool.xor_false _).symm)
  rightId_target := disc_ext _ _ fun _ => rfl

/-- An arrow of a discrete category is an identity of equal objects. -/
theorem isEqToHom_disc {β : Type} {a b : (disc β).carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨Discrete.ext (Discrete.eq_of_hom f), Subsingleton.elim _ _⟩

/-- Arrows of a discrete category with equal ends are equal up to equalities of their ends. -/
theorem isEqUpTo_disc {β : Type} {a b a' b' : (disc β).carrier} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : a = a') (h' : b' = b) : IsEqUpTo f g :=
  ⟨h, h', Subsingleton.elim _ _⟩

/-- A family of isomorphisms between morphisms to a discrete category is natural. -/
theorem isTwoIso_disc {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type} (f g : X ⟶ disc β)
    (φ : ∀ x, Hom.obj f x ≅ Hom.obj g x) : IsTwoIso f g φ :=
  isTwoIso_of_natural fun _ => Subsingleton.elim _ _

/-- A square is determined by its two sides. -/
theorem square_ext {x y : pathOperations.C₂.carrier}
    (hs : pathOperations.src₁ x = pathOperations.src₁ y)
    (ht : pathOperations.tgt₁ x = pathOperations.tgt₁ y) : x = y := by
  obtain ⟨⟨a, b, i, j⟩⟩ := x
  obtain ⟨⟨a', b', i', j'⟩⟩ := y
  cases congrArg Discrete.as hs
  cases congrArg Discrete.as ht
  rfl

/-- Concatenation of paths is associative. -/
theorem path_assoc (D E F : pathOperations.C₁.carrier)
    (e : pathOperations.tgt₀ D = pathOperations.src₀ E)
    (e' : pathOperations.tgt₀ E = pathOperations.src₀ F) :
    pathOperations.compH (pathOperations.compH D E e) F (Operations.compH_left e e') =
      pathOperations.compH D (pathOperations.compH E F e') (Operations.compH_right e e') :=
  Discrete.ext (Prod.ext rfl (Prod.ext rfl (Bool.xor_assoc _ _ _)))

/-- The strict data of paths. -/
abbrev pathTransformations : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := pathOperations
  topId _ := eqToIso (square_ext (by simp) (by simp))
  bottomId _ := eqToIso (square_ext (by simp) (by simp))
  vassoc _ _ _ _ _ := eqToIso (square_ext (by simp) (by simp))
  expandR _ _ _ := eqToIso (square_ext (by simp) (by simp))
  expandL _ _ _ := eqToIso (square_ext (by simp) (by simp))
  bottomId_source _ := isEqToHom_disc _
  bottomId_target _ := isEqToHom_disc _
  expandR_source _ _ _ := isEqToHom_disc _
  expandR_target _ _ _ := isEqToHom_disc _
  expandL_source _ _ _ := isEqToHom_disc _
  expandL_target _ _ _ := isEqToHom_disc _
  topId_source _ := isEqToHom_disc _
  topId_target _ := isEqToHom_disc _
  vassoc_source _ _ _ _ _ := isEqToHom_disc _
  vassoc_target _ _ _ _ _ := isEqToHom_disc _
  topId_isTwoIso := isTwoIso_disc _ _ _
  bottomId_isTwoIso := isTwoIso_disc _ _ _
  vassoc_isTwoIso := isTwoIso_disc _ _ _
  expandR_isTwoIso := isTwoIso_disc _ _ _
  expandL_isTwoIso := isTwoIso_disc _ _ _
  dewhiskerR _ _ _ _ _ := eqToIso (square_ext (by simp) (by simp))
  dewhiskerL _ _ _ _ _ := eqToIso (square_ext (by simp) (by simp))
  switch _ _ _ := eqToIso (square_ext (by simp) (by simp))
  dewhiskerL_source _ _ _ _ _ := isEqToHom_disc _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_disc _
  dewhiskerR_source _ _ _ _ _ := isEqToHom_disc _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_disc _
  switch_source _ _ _ := isEqToHom_disc _
  switch_target _ _ _ := isEqToHom_disc _
  dewhiskerR_isTwoIso := isTwoIso_disc _ _ _
  dewhiskerL_isTwoIso := isTwoIso_disc _ _ _
  switch_isTwoIso := isTwoIso_disc _ _ _
  whiskerAssocR _ _ _ _ _ := eqToIso (square_ext
    (by simpa using path_assoc _ _ _ _ _)
    (by simpa using path_assoc _ _ _ _ _))
  whiskerAssocL _ _ _ _ _ := eqToIso (square_ext
    (by simpa using path_assoc _ _ _ _ _)
    (by simpa using path_assoc _ _ _ _ _))
  whiskerAssocM _ _ _ _ _ := eqToIso (square_ext
    (by simpa using path_assoc _ _ _ _ _)
    (by simpa using path_assoc _ _ _ _ _))
  hassoc D E F _ _ := eqToIso (path_assoc D E F _ _)
  hassoc_source _ _ _ _ _ := isEqToHom_disc _
  hassoc_target _ _ _ _ _ := isEqToHom_disc _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_disc rfl rfl
  whiskerAssocR_isTwoIso := isTwoIso_disc _ _ _
  whiskerAssocL_isTwoIso := isTwoIso_disc _ _ _
  whiskerAssocM_isTwoIso := isTwoIso_disc _ _ _
  hassoc_isTwoIso := isTwoIso_disc _ _ _
  passL _ := eqToIso (square_ext (by simp) (by simp))
  passR _ := eqToIso (square_ext (by simp) (by simp))
  swap _ := eqToIso (square_ext (by simp) (by simp))
  idExpandL _ _ _ := eqToIso (square_ext
    (by simpa using path_assoc _ _ _ _ _) (by simp))
  idExpandR _ _ _ := eqToIso (square_ext
    (by simpa using (path_assoc _ _ _ _ _).symm) (by simp))
  flip _ _ _ := eqToIso (square_ext rfl rfl)
  passL_source _ := isEqToHom_disc _
  passL_target _ := isEqToHom_disc _
  swap_source _ := isEqToHom_disc _
  swap_target _ := isEqToHom_disc _
  passR_source _ := isEqToHom_disc _
  passR_target _ := isEqToHom_disc _
  idExpandL_source _ _ _ := isEqUpTo_disc
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl
      (congrArg (fun l => xor l _) (Bool.false_xor _).symm))))
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl (Bool.false_xor _))))
  idExpandL_target _ _ _ := isEqToHom_disc _
  idExpandR_source _ _ _ := isEqUpTo_disc
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl (congrArg (xor _) (Bool.xor_false _).symm))))
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl (Bool.xor_false _))))
  idExpandR_target _ _ _ := isEqToHom_disc _
  flip_source _ _ _ := isEqUpTo_disc
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl
      (congrArg (fun l => xor l _) (Bool.xor_false _).symm))))
    (Discrete.ext (Prod.ext rfl (Prod.ext rfl (congrArg (xor _) (Bool.false_xor _)))))
  flip_target _ _ _ := isEqToHom_disc _
  passL_isTwoIso := isTwoIso_disc _ _ _
  passR_isTwoIso := isTwoIso_disc _ _ _
  swap_isTwoIso := isTwoIso_disc _ _ _
  idExpandL_isTwoIso := isTwoIso_disc _ _ _
  idExpandR_isTwoIso := isTwoIso_disc _ _ _
  flip_isTwoIso := isTwoIso_disc _ _ _

/-- The whole 2-data exist over 0-cells and 1-cells that differ. -/
theorem exists_transformations_distinct :
    ∃ (C : Transformations ConcreteTwoCategory.cat.{0, 0}) (h : C.C₂.carrier),
      C.src₁ h ≠ C.tgt₁ h ∧ C.src₀ (C.src₁ h) ≠ C.tgt₀ (C.src₁ h) :=
  ⟨pathTransformations, ⟨(false, true, false, true)⟩,
    fun h => Bool.false_ne_true (congrArg (fun p => p.as.2.2) h),
    fun h => Bool.false_ne_true (congrArg Discrete.as h)⟩

/-- The horizontal composite puts the first path on the left. -/
theorem path_compH :
    pathOperations.compH ⟨(false, true, true)⟩ ⟨(true, false, false)⟩ rfl =
      ⟨(false, false, true)⟩ :=
  rfl

/-- The vertical composite puts the first square on top. -/
theorem path_compV :
    pathOperations.compV ⟨(false, true, false, true)⟩ ⟨(false, true, true, true)⟩ rfl =
      ⟨(false, true, false, true)⟩ :=
  rfl

/-- Whiskers add the label of the path to both sides. -/
theorem path_whiskers :
    pathOperations.whR ⟨(false, true, false, true)⟩ ⟨(true, true, true)⟩ rfl =
        ⟨(false, true, true, false)⟩ ∧
      pathOperations.whL ⟨(true, false, true)⟩ ⟨(false, true, false, true)⟩ rfl =
        ⟨(true, true, true, false)⟩ :=
  ⟨rfl, rfl⟩

/-- A 1-cell need not be a loop. -/
theorem exists_src₀_ne_tgt₀ :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (D : C.C₁.carrier),
      C.src₀ D ≠ C.tgt₀ D :=
  ⟨pathOperations, ⟨(false, true, false)⟩,
    fun h => Bool.false_ne_true (congrArg Discrete.as h)⟩

/-- A 2-cell need not join a 1-cell to itself. -/
theorem exists_src₁_ne_tgt₁ :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (h : C.C₂.carrier),
      C.src₁ h ≠ C.tgt₁ h :=
  ⟨pathOperations, ⟨(false, false, false, true)⟩,
    fun h => Bool.false_ne_true (congrArg (fun p => p.as.2.2) h)⟩

/-! ### Laws of cells and operations -/

/-- Arrows of 0-cells can be reversed. -/
theorem zeroCells_reversible (C : Cells ConcreteTwoCategory.cat.{0, 0}) (a b : C.C₀.carrier)
    (f : a ⟶ b) : Nonempty (b ⟶ a) :=
  haveI := C.isIso₀ f
  ⟨inv f⟩

/-- Arrows of 1-cells can be reversed. -/
theorem oneCells_reversible (C : Cells ConcreteTwoCategory.cat.{0, 0}) (a b : C.C₁.carrier)
    (f : a ⟶ b) : Nonempty (b ⟶ a) :=
  haveI := C.isIso₁ f
  ⟨inv f⟩

/-- The target of a 1-cell lifts isomorphisms. -/
theorem target₀_lifts (C : Cells ConcreteTwoCategory.cat.{0, 0}) :
    IsIsofibration C.t₀.toFunctor where
  exists_lift D b ψ := by
    obtain ⟨D', e, -, hb, -, he⟩ := C.fibration₁ D (Iso.refl _) ψ
    exact ⟨D', e, hb, he⟩

/-- The target of a 2-cell lifts isomorphisms. -/
theorem target₁_lifts (C : Cells ConcreteTwoCategory.cat.{0, 0}) :
    IsIsofibration C.t₁.toFunctor where
  exists_lift h E ψ := by
    have es := Hom.congr_obj C.target_source h
    have et := Hom.congr_obj C.target_target h
    obtain ⟨D, φ, ha, hb, hφs, hφt⟩ := C.fibration₁ (Hom.obj C.s₁ h)
      (eqToIso es.symm ≪≫ C.s₀.toFunctor.mapIso ψ) (eqToIso et.symm ≪≫ C.t₀.toFunctor.mapIso ψ)
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom] at hφs hφt
    obtain ⟨h', e, -, ht, -, he⟩ := C.fibration₂ h φ ψ
      ⟨es.symm, ha.symm, by rw [← cancel_mono (eqToHom ha), hφs]; simp⟩
      ⟨et.symm, hb.symm, by rw [← cancel_mono (eqToHom hb), hφt]; simp⟩
    exact ⟨h', e, ht, he⟩

/-- Isomorphic 0-cells have the same 1-cells between them. -/
theorem exists_oneCell_iff (C : Cells ConcreteTwoCategory.cat.{0, 0}) {a b a' b' : C.C₀.carrier}
    (φ : a ≅ a') (ψ : b ≅ b') :
    (∃ D, Hom.obj C.s₀ D = a ∧ Hom.obj C.t₀ D = b) ↔
      ∃ D, Hom.obj C.s₀ D = a' ∧ Hom.obj C.t₀ D = b' := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    obtain ⟨D', -, ha, hb, -⟩ := C.fibration₁ D φ ψ
    exact ⟨D', ha, hb⟩
  · rintro ⟨D, rfl, rfl⟩
    obtain ⟨D', -, ha, hb, -⟩ := C.fibration₁ D φ.symm ψ.symm
    exact ⟨D', ha, hb⟩

/-- Isomorphisms that agree up to equalities of their ends have inverses that do. -/
theorem isEqUpTo_inv {X : Type} [Category.{0} X] {x y x' y' : X} {i : x ≅ y} {j : x' ≅ y'}
    (h : IsEqUpTo i.hom j.hom) : IsEqUpTo i.inv j.inv := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨rfl, rfl, by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [Iso.ext h]⟩

/-- Isomorphic pairs of parallel 1-cells have the same 2-cells between them, if the two
isomorphisms agree on 0-cells. -/
theorem exists_twoCell_iff (C : Cells ConcreteTwoCategory.cat.{0, 0}) {D E D' E' : C.C₁.carrier}
    (φ : D ≅ D') (ψ : E ≅ E') (hs : IsEqUpTo (Hom.map C.s₀ φ.hom) (Hom.map C.s₀ ψ.hom))
    (ht : IsEqUpTo (Hom.map C.t₀ φ.hom) (Hom.map C.t₀ ψ.hom)) :
    (∃ h, Hom.obj C.s₁ h = D ∧ Hom.obj C.t₁ h = E) ↔
      ∃ h, Hom.obj C.s₁ h = D' ∧ Hom.obj C.t₁ h = E' := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    obtain ⟨h', -, hD, hE, -⟩ := C.fibration₂ h φ ψ hs ht
    exact ⟨h', hD, hE⟩
  · rintro ⟨h, rfl, rfl⟩
    obtain ⟨h', -, hD, hE, -⟩ := C.fibration₂ h φ.symm ψ.symm
      (isEqUpTo_inv (i := C.s₀.toFunctor.mapIso φ) (j := C.s₀.toFunctor.mapIso ψ) hs)
      (isEqUpTo_inv (i := C.t₀.toFunctor.mapIso φ) (j := C.t₀.toFunctor.mapIso ψ) ht)
    exact ⟨h', hD, hE⟩

/-- The 0-cells need not be discrete: with one arrow between any two points, pairs of points for
1-cells and 2-cells that are identities, a 2-cell starts at a point isomorphic to another one. -/
theorem exists_src₀_ne_isomorphic :
    ∃ (C : Cells ConcreteTwoCategory.cat.{0, 0}) (h : C.C₂.carrier) (a : C.C₀.carrier),
      Hom.obj C.s₀ (Hom.obj C.s₁ h) ≠ a ∧ Nonempty (Hom.obj C.s₀ (Hom.obj C.s₁ h) ≅ a) :=
  ⟨{ C₀ := { carrier := Codiscrete Bool, str := ⟨⟩ }
     C₁ := { carrier := Codiscrete (Bool × Bool), str := ⟨⟩ }
     C₂ := { carrier := Codiscrete (Bool × Bool), str := ⟨⟩ }
     s₀ := ⟨Codiscrete.functorOfFun Prod.fst, ⟨⟩⟩
     t₀ := ⟨Codiscrete.functorOfFun Prod.snd, ⟨⟩⟩
     s₁ := 𝟙 _
     t₁ := 𝟙 _
     target_source := rfl
     target_target := rfl
     isIso₀ := fun _ => ⟨(), rfl, rfl⟩
     isIso₁ := fun _ => ⟨(), rfl, rfl⟩
     fibration₁ := fun _ a b _ _ => ⟨⟨(a.as, b.as)⟩, Codiscrete.iso _ _, rfl, rfl, rfl, rfl⟩
     fibration₂ := fun _ D _ _ _ hs ht => ⟨D, Codiscrete.iso _ _, rfl,
       Codiscrete.ext (Prod.ext (congrArg Codiscrete.as hs.2.1.symm)
         (congrArg Codiscrete.as ht.2.1.symm)), rfl, rfl⟩ },
    ⟨(false, false)⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg Codiscrete.as h),
    ⟨Codiscrete.iso _ _⟩⟩

/-- A 2-cell may also end at a point isomorphic to another one, as source and target of the 1-cells
can be exchanged. -/
theorem exists_tgt₀_ne_isomorphic :
    ∃ (C : Cells ConcreteTwoCategory.cat.{0, 0}) (h : C.C₂.carrier) (b : C.C₀.carrier),
      Hom.obj C.t₀ (Hom.obj C.s₁ h) ≠ b ∧ Nonempty (Hom.obj C.t₀ (Hom.obj C.s₁ h) ≅ b) := by
  obtain ⟨C, h, b, hb⟩ := exists_src₀_ne_isomorphic
  exact ⟨{ C with
    s₀ := C.t₀
    t₀ := C.s₀
    target_source := C.target_target
    target_target := C.target_source
    fibration₁ := fun D _ _ φ ψ =>
      let ⟨D', e, ha, hb, hφ, hψ⟩ := C.fibration₁ D ψ φ
      ⟨D', e, hb, ha, hψ, hφ⟩
    fibration₂ := fun h _ _ φ ψ hs ht => C.fibration₂ h φ ψ ht hs }, h, b, hb⟩

/-- An order is no category of 0-cells: its one strict arrow has no inverse. -/
theorem not_cells_order :
    ¬ ∃ C : Cells ConcreteTwoCategory.cat.{0, 0},
      C.C₀ = ({ carrier := Bool, str := ⟨⟩ } : ConcreteTwoCategory.cat.{0, 0}.Obj) := by
  rintro ⟨C, h⟩
  have key : ∀ X : ConcreteTwoCategory.cat.{0, 0}.Obj,
      X = { carrier := Bool, str := ⟨⟩ } →
        ¬ ∀ a b : X.carrier, (a ⟶ b) → Nonempty (b ⟶ a) := by
    rintro X rfl hrev
    obtain ⟨g⟩ := hrev false true (homOfLE (by decide))
    exact absurd (leOfHom g) (by decide)
  exact key C.C₀ h (zeroCells_reversible C)

/-- The 2-cells need not form a groupoid: over a point they may be an order. -/
theorem exists_twoCells_not_reversible :
    ∃ (C : Cells ConcreteTwoCategory.cat.{0, 0}) (h k : C.C₂.carrier),
      Nonempty (h ⟶ k) ∧ IsEmpty (k ⟶ h) :=
  ⟨cells Bool, false, true, ⟨homOfLE (by decide)⟩, ⟨fun f => absurd (leOfHom f) (by decide)⟩⟩

/-- Cells without 1-cells over a point have no operations. -/
theorem exists_cells_without_operations :
    ∃ C : Cells ConcreteTwoCategory.cat.{0, 0},
      ¬ ∃ O : Operations ConcreteTwoCategory.cat.{0, 0}, O.toCells = C := by
  refine ⟨{ C₀ := point, C₁ := disc Empty, C₂ := disc Empty
            s₀ := toPoint _, t₀ := toPoint _
            s₁ := toDisc (fun x => x.as) (fun m => Discrete.eq_of_hom m)
            t₁ := toDisc (fun x => x.as) (fun m => Discrete.eq_of_hom m)
            target_source := toPoint_ext _ _, target_target := toPoint_ext _ _
            isIso₀ := fun _ => ⟨⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _,
              Subsingleton.elim _ _⟩⟩
            isIso₁ := isIso_disc
            fibration₁ := fun D => D.as.elim
            fibration₂ := fun h => h.as.elim }, ?_⟩
  rintro ⟨O, hO⟩
  have key : ∀ C : Cells ConcreteTwoCategory.cat.{0, 0}, O.toCells = C →
      C.C₀.carrier → Nonempty C.C₁.carrier := by
    rintro C rfl a
    exact ⟨O.idCell₁ a⟩
  obtain ⟨D⟩ := key _ hO ⟨⟨⟩⟩
  exact D.as.elim

/-! ### The arrows of a monoidal category -/

section Arrows

open FurtherNotions

variable {M : Type} [Category.{0} M] [MonoidalCategory M] {a b c : M}

/-- An arrow of a monoidal category as a 2-cell. -/
abbrev arrowCell (f : a ⟶ b) : (ArrowDicategory.operations M).C₂.carrier := ⟨⟨a⟩, ⟨b⟩, f⟩

/-- The horizontal composite of two objects is their tensor product, the first on the left, and the
vertical composite of two arrows is their composite, the first on top. -/
theorem arrow_composites (f : a ⟶ b) (g : b ⟶ c) :
    (ArrowDicategory.operations M).compH ⟨a⟩ ⟨b⟩ rfl = ⟨a ⊗ b⟩ ∧
      (ArrowDicategory.operations M).compV (arrowCell f) (arrowCell g) rfl = arrowCell (f ≫ g) :=
  ⟨rfl, congrArg (fun k => arrowCell (f ≫ k)) (Category.id_comp g)⟩

/-- Whiskering an arrow on the right tensors it with an object on its right, and on the left with
one on its left. -/
theorem arrow_whiskers (f : a ⟶ b) :
    (ArrowDicategory.operations M).whR (arrowCell f) ⟨c⟩ rfl = arrowCell (f ▷ c) ∧
      (ArrowDicategory.operations M).whL ⟨c⟩ (arrowCell f) rfl = arrowCell (c ◁ f) :=
  ⟨rfl, rfl⟩

/-- The upper left identity is the left unitor, and the upper right identity the right one. -/
theorem arrow_upperIdentities (a : M) :
    (ArrowDicategory.operations M).leftIdCell ⟨a⟩ = arrowCell (λ_ a).hom ∧
      (ArrowDicategory.operations M).rightIdCell ⟨a⟩ = arrowCell (ρ_ a).hom :=
  ⟨rfl, rfl⟩

/-- Words with brackets in two letters. -/
abbrev Words : Type := FreeMonoidalCategory Bool

/-- Horizontal composition is not commutative: two letters give two words. -/
theorem exists_compH_ne :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (D E : C.C₁.carrier)
      (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ D), C.compH D E e ≠ C.compH E D e' :=
  ⟨ArrowDicategory.operations Words, ⟨.of false⟩, ⟨.of true⟩, rfl, rfl,
    fun h => by cases congrArg Core.of h⟩

/-- Identities are not strict: a letter with the unit on its left is another word. -/
theorem exists_compH_idCell₁_ne :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (D : C.C₁.carrier),
      C.compH (C.idCell₁ (C.src₀ D)) D (C.tgt₀_idCell₁ _) ≠ D :=
  ⟨ArrowDicategory.operations Words, ⟨.of true⟩, fun h => by cases congrArg Core.of h⟩

/-- The upper left and the upper right identity of a letter differ: their sources have the unit on
different sides. -/
theorem exists_leftIdCell_ne_rightIdCell :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (D : C.C₁.carrier),
      C.leftIdCell D ≠ C.rightIdCell D :=
  ⟨ArrowDicategory.operations Words, ⟨.of true⟩, fun h => by
    cases congrArg (fun k : ArrowDicategory.Cell Words => k.left.of) h⟩

/-- Whiskering on the left differs from whiskering on the right. -/
theorem exists_whL_ne_whR :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (D : C.C₁.carrier) (h : C.C₂.carrier)
      (e : C.tgt₀ D = C.src₀ (C.src₁ h)) (e' : C.tgt₀ (C.src₁ h) = C.src₀ D),
      C.whL D h e ≠ C.whR h D e' :=
  ⟨ArrowDicategory.operations Words, ⟨.of true⟩, ⟨⟨.of false⟩, ⟨.of false⟩, 𝟙 _⟩, rfl, rfl,
    fun h => by cases congrArg (fun k : ArrowDicategory.Cell Words => k.left.of) h⟩

end Arrows

/-! ### The associators of the arrows of a monoidal category -/

section ArrowAssociators

open FurtherNotions

variable {M : Type} [Category.{0} M] [MonoidalCategory M]

/-- The horizontal associator of the arrows is the associator of the monoidal category. -/
theorem arrow_hassoc (a b c : M) :
    ((ArrowDicategory.transformations M).hassoc ⟨a⟩ ⟨b⟩ ⟨c⟩ rfl rfl).hom.iso = α_ a b c :=
  rfl

/-- The associator of two right whiskers of an arrow is a square with associators as its sides. -/
theorem arrow_whiskerAssocR {a b : M} (f : a ⟶ b) (c d : M) :
    let s := (ArrowDicategory.transformations M).whiskerAssocR (arrowCell f) ⟨c⟩ ⟨d⟩ rfl rfl
    s.hom.left.iso = α_ a c d ∧ s.hom.right.iso = α_ b c d :=
  ⟨rfl, rfl⟩

/-- So is that of two left whiskers. -/
theorem arrow_whiskerAssocL {a b : M} (f : a ⟶ b) (c d : M) :
    let s := (ArrowDicategory.transformations M).whiskerAssocL ⟨c⟩ ⟨d⟩ (arrowCell f) rfl rfl
    s.hom.left.iso = α_ c d a ∧ s.hom.right.iso = α_ c d b :=
  ⟨rfl, rfl⟩

/-- So is that of a left and a right whisker. -/
theorem arrow_whiskerAssocM {a b : M} (f : a ⟶ b) (c d : M) :
    let s := (ArrowDicategory.transformations M).whiskerAssocM ⟨c⟩ (arrowCell f) ⟨d⟩ rfl rfl
    s.hom.left.iso = α_ c a d ∧ s.hom.right.iso = α_ c b d :=
  ⟨rfl, rfl⟩

/-- The upper sides of the identity expansions are the associator with the unit on the left, its
inverse with the unit on the right, and the associator with the unit in the middle. -/
theorem arrow_identityExpansions (a b : M) :
    ((ArrowDicategory.transformations M).idExpandL ⟨a⟩ ⟨b⟩ rfl).hom.left.iso = α_ (𝟙_ M) a b ∧
      ((ArrowDicategory.transformations M).idExpandR ⟨a⟩ ⟨b⟩ rfl).hom.left.iso =
        (α_ a b (𝟙_ M)).symm ∧
      ((ArrowDicategory.transformations M).flip ⟨a⟩ ⟨b⟩ rfl).hom.left.iso = α_ a (𝟙_ M) b :=
  ⟨rfl, rfl, rfl⟩

/-- The first twelve 2-data do not make horizontal composition associative: the two composites of
three letters have different brackets. So the sources and targets of the associators of whiskers
tell the horizontal associator from its inverse. -/
theorem exists_compH_not_assoc :
    ∃ (O : Operations ConcreteTwoCategory.cat.{0, 0}) (_ : CompositionTransformations O)
      (_ : AssociatorTransformations O) (D E F : O.C₁.carrier) (e : O.tgt₀ D = O.src₀ E)
      (e' : O.tgt₀ E = O.src₀ F),
      O.compH (O.compH D E e) F (Operations.compH_left e e') ≠
        O.compH D (O.compH E F e') (Operations.compH_right e e') :=
  ⟨ArrowDicategory.operations Words,
    (ArrowDicategory.transformations Words).toComposition,
    (ArrowDicategory.transformations Words).toAssociator,
    ⟨.of true⟩, ⟨.of true⟩, ⟨.of true⟩, rfl, rfl, fun h => by cases congrArg Core.of h⟩

/-- So the horizontal associator need not be an identity. -/
theorem exists_hassoc_not_isEqToHom :
    ∃ (O : Operations ConcreteTwoCategory.cat.{0, 0}) (C : AssociatorTransformations O)
      (D E F : O.C₁.carrier) (e : O.tgt₀ D = O.src₀ E) (e' : O.tgt₀ E = O.src₀ F),
      ¬ IsEqToHom (C.hassoc D E F e e').hom :=
  ⟨ArrowDicategory.operations Words,
    (ArrowDicategory.transformations Words).toAssociator,
    ⟨.of true⟩, ⟨.of true⟩, ⟨.of true⟩, rfl, rfl,
    fun ⟨h, _⟩ => by cases congrArg Core.of h⟩

/-- Nor do all eighteen make it associative, even with an identity on the left. So the source of the
left identity expansion tells the associator from its inverse. -/
theorem exists_idCell₁_compH_not_assoc :
    ∃ (C : Transformations ConcreteTwoCategory.cat.{0, 0}) (D E : C.C₁.carrier)
      (e : C.tgt₀ D = C.src₀ E),
      C.compH (C.compH (C.idCell₁ (C.src₀ D)) D (C.tgt₀_idCell₁ _)) E
          (Operations.compH_left (C.tgt₀_idCell₁ _) e) ≠
        C.compH (C.idCell₁ (C.src₀ D)) (C.compH D E e)
          (Operations.compH_right (C.tgt₀_idCell₁ _) e) :=
  ⟨ArrowDicategory.transformations Words, ⟨.of true⟩, ⟨.of true⟩, rfl,
    fun h => by cases congrArg Core.of h⟩

/-- Nor with an identity in the middle. So the source of the flip tells the associator from its
inverse. -/
theorem exists_compH_idCell₁_compH_not_assoc :
    ∃ (C : Transformations ConcreteTwoCategory.cat.{0, 0}) (D E : C.C₁.carrier)
      (e : C.tgt₀ D = C.src₀ E),
      C.compH (C.compH D (C.idCell₁ (C.tgt₀ D)) (C.src₀_idCell₁ _).symm) E
          (Operations.compH_left (C.src₀_idCell₁ _).symm ((C.tgt₀_idCell₁ _).trans e)) ≠
        C.compH D (C.compH (C.idCell₁ (C.tgt₀ D)) E ((C.tgt₀_idCell₁ _).trans e))
          (Operations.compH_right (C.src₀_idCell₁ _).symm ((C.tgt₀_idCell₁ _).trans e)) :=
  ⟨ArrowDicategory.transformations Words, ⟨.of true⟩, ⟨.of true⟩, rfl,
    fun h => by cases congrArg Core.of h⟩

/-- Nor with an identity on the right. So the source of the right identity expansion tells the
associator from its inverse. -/
theorem exists_compH_idCell₁_not_assoc :
    ∃ (C : Transformations ConcreteTwoCategory.cat.{0, 0}) (D E : C.C₁.carrier)
      (e : C.tgt₀ D = C.src₀ E),
      C.compH (C.compH D E e) (C.idCell₁ (C.tgt₀ E))
          (Operations.compH_left e (C.src₀_idCell₁ _).symm) ≠
        C.compH D (C.compH E (C.idCell₁ (C.tgt₀ E)) (C.src₀_idCell₁ _).symm)
          (Operations.compH_right e (C.src₀_idCell₁ _).symm) :=
  ⟨ArrowDicategory.transformations Words, ⟨.of true⟩, ⟨.of true⟩, rfl,
    fun h => by cases congrArg Core.of h⟩

end ArrowAssociators

/-! ### The ends of the horizontal associator -/

section Ends

variable {K : ConcreteTwoCategory.{0, 0}} {O : Operations K}

/-- An arrow of 1-cells can be set beside a further 1-cell on its right, which stays as it is,
exactly when its target is an identity. -/
theorem exists_beside_iff {D D' : O.C₁.carrier} (f : D ⟶ D') (G : O.C₁.carrier)
    (e : O.tgt₀ D = O.src₀ G) (e' : O.tgt₀ D' = O.src₀ G) :
    (∃ m : (⟨D, G, e⟩ : O.H.carrier) ⟶ ⟨D', G, e'⟩, m.fst = f ∧ m.snd = 𝟙 G) ↔
      IsEqToHom (Hom.map O.t₀ f) := by
  constructor
  · rintro ⟨m, rfl, hm⟩
    have w := m.w
    rw [hm, CategoryTheory.Functor.map_id, Category.comp_id] at w
    exact ⟨e.trans e'.symm, by rw [← cancel_mono (eqToHom e'), eqToHom_trans]; exact w⟩
  · rintro ⟨h, hf⟩
    refine ⟨{ fst := f, snd := 𝟙 G, w := ?_ }, rfl, rfl⟩
    have hf' : O.t₀.toFunctor.map f = eqToHom h := hf
    rw [hf', CategoryTheory.Functor.map_id, Category.comp_id, eqToHom_trans]

/-- The horizontal associator of three 1-cells can be set beside a fourth, on its right or on its
left, as the pentagon does. -/
theorem hassoc_beside (C : AssociatorTransformations O) (A D E F G : O.C₁.carrier)
    (a : O.tgt₀ A = O.src₀ D) (e : O.tgt₀ D = O.src₀ E) (e' : O.tgt₀ E = O.src₀ F)
    (e'' : O.tgt₀ F = O.src₀ G) :
    (∃ m : (⟨O.compH (O.compH D E e) F (Operations.compH_left e e'), G,
          (O.tgt₀_compH _ _ _).trans e''⟩ : O.H.carrier) ⟶
        ⟨O.compH D (O.compH E F e') (Operations.compH_right e e'), G,
          (O.tgt₀_compH _ _ _).trans ((O.tgt₀_compH _ _ _).trans e'')⟩,
      m.fst = (C.hassoc D E F e e').hom ∧ m.snd = 𝟙 G) ∧
    ∃ m : (⟨A, O.compH (O.compH D E e) F (Operations.compH_left e e'),
          a.trans ((O.src₀_compH _ _ _).trans (O.src₀_compH _ _ _)).symm⟩ : O.H.carrier) ⟶
        ⟨A, O.compH D (O.compH E F e') (Operations.compH_right e e'),
          a.trans (O.src₀_compH _ _ _).symm⟩,
      m.fst = 𝟙 A ∧ m.snd = (C.hassoc D E F e e').hom := by
  refine ⟨(exists_beside_iff _ _ _ _).2 (C.hassoc_target D E F e e'), ?_⟩
  obtain ⟨h, hf⟩ := C.hassoc_source D E F e e'
  refine ⟨{ fst := 𝟙 A, snd := (C.hassoc D E F e e').hom, w := ?_ }, rfl, rfl⟩
  have hf' : O.s₀.toFunctor.map (C.hassoc D E F e e').hom = eqToHom h := hf
  rw [hf', CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]

end Ends

/-! ### The example of a braided monoidal category -/

section Braided

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- Its operations: vertical composition is the tensor product, identities are the unit and
whiskers do nothing. -/
theorem braided_operations (h k : M) :
    (transformations M).compV h k rfl = h ⊗ k ∧ (transformations M).idCell₂ ⟨⟨⟩⟩ = 𝟙_ M ∧
      (transformations M).whR h ⟨⟨⟩⟩ rfl = h ∧ (transformations M).whL ⟨⟨⟩⟩ h rfl = h :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Its top and bottom identities are the unitors. -/
theorem braided_units (h : M) :
    ((transformations M).topId h).hom = (λ_ h).hom ∧
      ((transformations M).bottomId h).hom = (ρ_ h).hom :=
  ⟨rfl, rfl⟩

/-- Its vertical associator is the associator and its switch the braiding. -/
theorem braided_associator_switch (h k l : M) :
    ((transformations M).vassoc h k l rfl rfl).hom = (α_ h k l).hom ∧
      ((transformations M).switch h k rfl).hom = (β_ h k).hom :=
  ⟨rfl, rfl⟩

/-- Its left pass exchanges the unitors. -/
theorem braided_passL (h : M) :
    ((transformations M).passL h).hom = (ρ_ h).hom ≫ (λ_ h).inv :=
  rfl

end Braided

/-- Vertical identities are not strict: with the tensor product of words as vertical composition, a
letter with the unit above it is another word. -/
theorem exists_compV_idCell₂_ne :
    ∃ (C : Operations ConcreteTwoCategory.cat.{0, 0}) (h : C.C₂.carrier),
      C.compV (C.idCell₂ (C.src₁ h)) h (C.tgt₁_idCell₂ _) ≠ h :=
  ⟨operations Words, (.of true : Words), fun h => by cases h⟩

/-- The switch need not be an identity of equal objects. -/
theorem exists_switch_not_isEqToHom :
    ∃ (C : Transformations ConcreteTwoCategory.cat.{0, 0}) (h k : C.C₂.carrier)
      (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)), ¬ IsEqToHom (C.switch h k e).hom :=
  ⟨transformations SignedLine, (⟨true⟩ : SignedLine), (⟨true⟩ : SignedLine), rfl, fun h => by
    obtain ⟨h₁, h₂⟩ := h
    exact absurd ((congrArg Subtype.val h₂).trans
      (congrArg Subtype.val (eqToHom_refl _ h₁))) (by decide)⟩

/-! ### Boundaries of the inverse components -/

/-- The inverse of an identity of equal objects is one. -/
theorem isEqToHom_inv {C : Type*} [Category C] {x y : C} (i : x ≅ y) (h : IsEqToHom i.hom) :
    IsEqToHom i.inv := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.symm, by subst h₁; simpa [h₂] using i.hom_inv_id⟩

/-- The inverse of an image of a component with identity image has identity image. -/
theorem map_inv {X Y : ConcreteTwoCategory.cat.{0, 0}.Obj} (F : X ⟶ Y) {x y : X.carrier}
    (i : x ≅ y) (h : IsEqToHom (Hom.map F i.hom)) : IsEqToHom (Hom.map F i.inv) :=
  isEqToHom_inv (F.toFunctor.mapIso i) h

/-- The inverse top identity keeps the target. -/
theorem topId_inv_target {O : Operations ConcreteTwoCategory.cat.{0, 0}}
    (C : VerticalTransformations O) (h : O.C₂.carrier) :
    IsEqToHom (Hom.map O.t₁ (C.topId h).inv) :=
  map_inv _ _ (C.topId_target h)

section Boundaries

variable {O : Operations ConcreteTwoCategory.cat.{0, 0}}

/-- A 3-cell whose source and target are identities of equal 1-cells. -/
def FixesSides {h k : O.C₂.carrier} (m : h ⟶ k) : Prop :=
  IsEqToHom (Hom.map O.s₁ m) ∧ IsEqToHom (Hom.map O.t₁ m)

/-- So does the inverse of such a 3-cell. -/
theorem fixesSides_inv {h k : O.C₂.carrier} (i : h ≅ k) (hi : FixesSides i.hom) :
    FixesSides i.inv :=
  ⟨map_inv _ _ hi.1, map_inv _ _ hi.2⟩

/-- The inverses of the vertical units and of the vertical associator keep source and target. -/
theorem vertical_inv_boundaries (C : VerticalTransformations O) (h k l : O.C₂.carrier)
    (e : O.tgt₁ h = O.src₁ k) (e' : O.tgt₁ k = O.src₁ l) :
    FixesSides (C.topId h).inv ∧ FixesSides (C.bottomId h).inv ∧
      FixesSides (C.vassoc h k l e e').inv :=
  ⟨fixesSides_inv _ ⟨C.topId_source h, C.topId_target h⟩,
    fixesSides_inv _ ⟨C.bottomId_source h, C.bottomId_target h⟩,
    fixesSides_inv _ ⟨C.vassoc_source h k l e e', C.vassoc_target h k l e e'⟩⟩

/-- The inverse expansions keep source and target. -/
theorem expand_inv_boundaries (C : VerticalTransformations O) (D E : O.C₁.carrier)
    (e : O.tgt₀ D = O.src₀ E) :
    FixesSides (C.expandR D E e).inv ∧ FixesSides (C.expandL D E e).inv :=
  ⟨fixesSides_inv _ ⟨C.expandR_source D E e, C.expandR_target D E e⟩,
    fixesSides_inv _ ⟨C.expandL_source D E e, C.expandL_target D E e⟩⟩

/-- The inverse dewhiskers keep source and target. -/
theorem dewhisker_inv_boundaries (C : CompositionTransformations O) (h k : O.C₂.carrier)
    (D E : O.C₁.carrier) (e : O.tgt₁ h = O.src₁ k) (eD : O.tgt₀ D = O.src₀ (O.src₁ h))
    (eE : O.tgt₀ (O.src₁ h) = O.src₀ E) :
    FixesSides (C.dewhiskerR h k E e eE).inv ∧ FixesSides (C.dewhiskerL D h k e eD).inv :=
  ⟨fixesSides_inv _ ⟨C.dewhiskerR_source h k E e eE, C.dewhiskerR_target h k E e eE⟩,
    fixesSides_inv _ ⟨C.dewhiskerL_source D h k e eD, C.dewhiskerL_target D h k e eD⟩⟩

/-- The inverse switch keeps source and target. -/
theorem switch_inv_boundaries (C : CompositionTransformations O) (h k : O.C₂.carrier)
    (e : O.tgt₀ (O.src₁ h) = O.src₀ (O.src₁ k)) : FixesSides (C.switch h k e).inv :=
  fixesSides_inv _ ⟨C.switch_source h k e, C.switch_target h k e⟩

/-- The inverses of the passes and of the swap keep source and target. -/
theorem pass_inv_boundaries (C : Transformations ConcreteTwoCategory.cat.{0, 0})
    (h : C.C₂.carrier) (a : C.C₀.carrier) :
    FixesSides (C.passL h).inv ∧ FixesSides (C.passR h).inv ∧ FixesSides (C.swap a).inv :=
  ⟨fixesSides_inv _ ⟨C.passL_source h, C.passL_target h⟩,
    fixesSides_inv _ ⟨C.passR_source h, C.passR_target h⟩,
    fixesSides_inv _ ⟨C.swap_source a, C.swap_target a⟩⟩

/-- The inverses of the identity expansions and of the flip keep the target. -/
theorem idExpand_inv_targets (C : Transformations ConcreteTwoCategory.cat.{0, 0})
    (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (Hom.map C.t₁ (C.idExpandL D E e).inv) ∧
      IsEqToHom (Hom.map C.t₁ (C.idExpandR D E e).inv) ∧
      IsEqToHom (Hom.map C.t₁ (C.flip D E e).inv) :=
  ⟨map_inv _ _ (C.idExpandL_target D E e), map_inv _ _ (C.idExpandR_target D E e),
    map_inv _ _ (C.flip_target D E e)⟩

/-- The inverse horizontal associator keeps both ends. -/
theorem hassoc_inv_boundaries (C : AssociatorTransformations O) (D E F : O.C₁.carrier)
    (e : O.tgt₀ D = O.src₀ E) (e' : O.tgt₀ E = O.src₀ F) :
    IsEqToHom (Hom.map O.s₀ (C.hassoc D E F e e').inv) ∧
      IsEqToHom (Hom.map O.t₀ (C.hassoc D E F e e').inv) :=
  ⟨map_inv _ _ (C.hassoc_source D E F e e'), map_inv _ _ (C.hassoc_target D E F e e')⟩

/-- The horizontal associators are identities of equal 1-cells. -/
def IsStrict (C : AssociatorTransformations O) : Prop :=
  ∀ D E F e e', IsEqToHom (C.hassoc D E F e e').hom

/-- An arrow equal to an identity up to its ends is an identity of equal objects. -/
theorem isEqToHom_of_isEqUpTo {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {a b a' b' : X.carrier}
    {f : a ⟶ b} {g : a' ⟶ b'} (h : IsEqUpTo f g) (hg : IsEqToHom g) : IsEqToHom f := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, by simpa [hk] using h⟩

/-- Where the horizontal associator is an identity, the associators of whiskers keep source and
target. -/
theorem associator_boundaries_of_strict (C : AssociatorTransformations O) (hs : IsStrict C)
    (h : O.C₂.carrier) (D E F : O.C₁.carrier) (e₀ : O.tgt₀ D = O.src₀ E)
    (e : O.tgt₀ (O.src₁ h) = O.src₀ E) (e' : O.tgt₀ E = O.src₀ F)
    (d : O.tgt₀ E = O.src₀ (O.src₁ h)) (d' : O.tgt₀ (O.src₁ h) = O.src₀ F) :
    FixesSides (C.whiskerAssocR h E F e e').hom ∧ FixesSides (C.whiskerAssocL D E h e₀ d).hom ∧
      FixesSides (C.whiskerAssocM E h F d d').hom :=
  ⟨⟨isEqToHom_of_isEqUpTo (C.whiskerAssocR_source h E F e e') (hs _ _ _ _ _),
      isEqToHom_of_isEqUpTo (C.whiskerAssocR_target h E F e e') (hs _ _ _ _ _)⟩,
    ⟨isEqToHom_of_isEqUpTo (C.whiskerAssocL_source D E h e₀ d) (hs _ _ _ _ _),
      isEqToHom_of_isEqUpTo (C.whiskerAssocL_target D E h e₀ d) (hs _ _ _ _ _)⟩,
    isEqToHom_of_isEqUpTo (C.whiskerAssocM_source E h F d d') (hs _ _ _ _ _),
    isEqToHom_of_isEqUpTo (C.whiskerAssocM_target E h F d d') (hs _ _ _ _ _)⟩

/-- There the identity expansions and the flip keep source and target. -/
theorem idExpand_boundaries_of_strict (C : Transformations ConcreteTwoCategory.cat.{0, 0})
    (hs : IsStrict C.toAssociator) (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    FixesSides (C.idExpandL D E e).hom ∧ FixesSides (C.idExpandR D E e).hom ∧
      FixesSides (C.flip D E e).hom :=
  ⟨⟨isEqToHom_of_isEqUpTo (C.idExpandL_source D E e) (hs _ _ _ _ _), C.idExpandL_target D E e⟩,
    ⟨isEqToHom_of_isEqUpTo (C.idExpandR_source D E e) (isEqToHom_inv _ (hs _ _ _ _ _)),
      C.idExpandR_target D E e⟩,
    isEqToHom_of_isEqUpTo (C.flip_source D E e) (hs _ _ _ _ _), C.flip_target D E e⟩

end Boundaries

/-! ### Elements with a composition -/

/-- Operations on a type of 2-cells: a vertical composition with a chosen element as identity, and a
right whisker. -/
abbrev elementOperations {M : Type} (u : M) (v : M → M → M) (r : M → M) :
    Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells (Discrete M)
  id₁ := toPoint _
  id₁_source := toPoint_ext _ _
  id₁_target := toPoint_ext _ _
  hcomp := toPoint _
  hcomp_source := toPoint_ext _ _
  hcomp_target := toPoint_ext _ _
  id₂ := toDisc (fun _ => u) fun _ => rfl
  id₂_source := toPoint_ext _ _
  id₂_target := toPoint_ext _ _
  vcomp := toDisc (fun x => v x.fst.as x.snd.as)
    fun m => by rw [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  vcomp_source := toPoint_ext _ _
  vcomp_target := toPoint_ext _ _
  whiskerR := toDisc (fun x => r x.fst.as) fun m => by rw [Discrete.eq_of_hom m.fst]
  whiskerR_source := toPoint_ext _ _
  whiskerR_target := toPoint_ext _ _
  whiskerL := ⟨StrictPullback.π₂ _ _, ⟨⟩⟩
  whiskerL_source := toPoint_ext _ _
  whiskerL_target := toPoint_ext _ _
  leftId := toDisc (fun _ => u) fun _ => rfl
  leftId_source := toPoint_ext _ _
  leftId_target := toPoint_ext _ _
  rightId := toDisc (fun _ => u) fun _ => rfl
  rightId_source := toPoint_ext _ _
  rightId_target := toPoint_ext _ _

/-- Without a unit for vertical composition there is no top identity: here the upper cell is the
composite. -/
theorem exists_operations_without_vertical :
    ∃ O : Operations ConcreteTwoCategory.cat.{0, 0}, IsEmpty (VerticalTransformations O) :=
  ⟨elementOperations false (fun a _ => a) id, ⟨fun C => Bool.false_ne_true
    (Discrete.eq_of_hom (α := Bool) (C.topId (⟨true⟩ : Discrete Bool)).hom)⟩⟩

/-- Numbers with their sums as composites; the right whisker squares. -/
abbrev squareOperations : Operations ConcreteTwoCategory.cat.{0, 0} :=
  elementOperations (0 : ℕ) (· + ·) (· ^ 2)

/-- Sums are associative and zero is their unit. -/
def squareVertical : VerticalTransformations squareOperations where
  topId h := eqToIso (Discrete.ext (Nat.zero_add h.as))
  bottomId h := eqToIso (Discrete.ext (Nat.add_zero h.as))
  vassoc h k l _ _ := eqToIso (Discrete.ext (Nat.add_assoc h.as k.as l.as))
  expandR _ _ _ := eqToIso rfl
  expandL _ _ _ := eqToIso rfl
  topId_source _ := isEqToHom_point _
  topId_target _ := isEqToHom_point _
  bottomId_source _ := isEqToHom_point _
  bottomId_target _ := isEqToHom_point _
  vassoc_source _ _ _ _ _ := isEqToHom_point _
  vassoc_target _ _ _ _ _ := isEqToHom_point _
  expandR_source _ _ _ := isEqToHom_point _
  expandR_target _ _ _ := isEqToHom_point _
  expandL_source _ _ _ := isEqToHom_point _
  expandL_target _ _ _ := isEqToHom_point _
  topId_isTwoIso := isTwoIso_disc _ _ _
  bottomId_isTwoIso := isTwoIso_disc _ _ _
  vassoc_isTwoIso := isTwoIso_disc _ _ _
  expandR_isTwoIso := isTwoIso_disc _ _ _
  expandL_isTwoIso := isTwoIso_disc _ _ _

/-- The 2-data on vertical composition do not give those on whiskers: the square of a sum is not the
sum of the squares. -/
theorem exists_vertical_without_composition :
    ∃ O : Operations ConcreteTwoCategory.cat.{0, 0},
      Nonempty (VerticalTransformations O) ∧ IsEmpty (CompositionTransformations O) :=
  ⟨squareOperations, ⟨squareVertical⟩, ⟨fun C => by
    have h : ((1 : ℕ) + 1) ^ 2 = 1 ^ 2 + 1 ^ 2 :=
      Discrete.eq_of_hom (α := ℕ) (C.dewhiskerR ⟨1⟩ ⟨1⟩ ⟨⟨⟩⟩ rfl rfl).hom
    exact absurd h (by decide)⟩⟩

/-! ### Groups with one object -/

/-- The cyclic group of order three. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- A generator of the group of order three. -/
abbrev gen : C3 := Multiplicative.ofAdd 1

/-- The cells of the group of order three with one object in each degree. -/
abbrev groupCells : Cells ConcreteTwoCategory.cat.{0, 0} := cells (SingleObj C3)

/-- A morphism out of an element and an arrow of the point. -/
def leftMap {P : Type} [Category.{0} P] (F : SingleObj C3 ⥤ P) (G : point.carrier ⥤ P)
    (r : C3 →* C3) : StrictPullback F G ⥤ SingleObj C3 :=
  StrictPullback.π₁ F G ⋙ SingleObj.mapHom C3 C3 r

/-- A morphism out of an arrow of the point and an element. -/
def rightMap {P : Type} [Category.{0} P] (F : point.carrier ⥤ P) (G : SingleObj C3 ⥤ P)
    (l : C3 →* C3) : StrictPullback F G ⥤ SingleObj C3 :=
  StrictPullback.π₂ F G ⋙ SingleObj.mapHom C3 C3 l

/-- Operations from a vertical composition and two whiskers, identities constant. -/
abbrev groupOperations (v : C3 × C3 →* C3) (r l : C3 →* C3) :
    Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := groupCells
  id₁ := toPoint _
  id₁_source := toPoint_ext _ _
  id₁_target := toPoint_ext _ _
  hcomp := toPoint _
  hcomp_source := toPoint_ext _ _
  hcomp_target := toPoint_ext _ _
  id₂ := ⟨(Functor.const _).obj (SingleObj.star C3), ⟨⟩⟩
  id₂_source := toPoint_ext _ _
  id₂_target := toPoint_ext _ _
  vcomp := ⟨pairMap groupCells.t₁.toFunctor groupCells.s₁.toFunctor v, ⟨⟩⟩
  vcomp_source := toPoint_ext _ _
  vcomp_target := toPoint_ext _ _
  whiskerR := ⟨leftMap (groupCells.t₁ ≫ groupCells.t₀).toFunctor groupCells.s₀.toFunctor r, ⟨⟩⟩
  whiskerR_source := toPoint_ext _ _
  whiskerR_target := toPoint_ext _ _
  whiskerL := ⟨rightMap groupCells.t₀.toFunctor (groupCells.s₁ ≫ groupCells.s₀).toFunctor l, ⟨⟩⟩
  whiskerL_source := toPoint_ext _ _
  whiskerL_target := toPoint_ext _ _
  leftId := ⟨(Functor.const _).obj (SingleObj.star C3), ⟨⟩⟩
  leftId_source := toPoint_ext _ _
  leftId_target := toPoint_ext _ _
  rightId := ⟨(Functor.const _).obj (SingleObj.star C3), ⟨⟩⟩
  rightId_source := toPoint_ext _ _
  rightId_target := toPoint_ext _ _

/-- The product of two elements as a homomorphism. -/
abbrev product : C3 × C3 →* C3 := MonoidHom.fst C3 C3 * MonoidHom.snd C3 C3

section Identities

variable (r l : C3 →* C3)

/-- With the product as vertical composition the first five 2-data are identities. -/
def groupVertical : VerticalTransformations (groupOperations product r l) where
  topId _ := Iso.refl _
  bottomId _ := Iso.refl _
  vassoc _ _ _ _ _ := Iso.refl _
  expandR _ _ _ := Iso.refl _
  expandL _ _ _ := Iso.refl _
  topId_source _ := isEqToHom_point _
  topId_target _ := isEqToHom_point _
  bottomId_source _ := isEqToHom_point _
  bottomId_target _ := isEqToHom_point _
  vassoc_source _ _ _ _ _ := isEqToHom_point _
  vassoc_target _ _ _ _ _ := isEqToHom_point _
  expandR_source _ _ _ := isEqToHom_point _
  expandR_target _ _ _ := isEqToHom_point _
  expandL_source _ _ _ := isEqToHom_point _
  expandL_target _ _ _ := isEqToHom_point _
  topId_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m => one_mul (element m)
  bottomId_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m => mul_one (element m)
  vassoc_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m =>
    mul_assoc (element m.fst.fst) (element m.fst.snd) (element m.snd)
  expandR_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} _ => map_one r
  expandL_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} _ => map_one l

/-- The next three are identities too, as the whiskers are homomorphisms. -/
def groupComposition : CompositionTransformations (groupOperations product r l) where
  toVertical := groupVertical r l
  dewhiskerR _ _ _ _ _ := Iso.refl _
  dewhiskerL _ _ _ _ _ := Iso.refl _
  switch _ _ _ := Iso.refl _
  dewhiskerR_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_point _
  switch_source _ _ _ := isEqToHom_point _
  switch_target _ _ _ := isEqToHom_point _
  dewhiskerR_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m =>
    map_mul r (element m.fst.fst) (element m.fst.snd)
  dewhiskerL_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m =>
    map_mul l (element m.fst.snd) (element m.snd)
  switch_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} m =>
    mul_comm (r (element m.fst)) (l (element m.snd))

/-- With the left whisker trivial and the right one the identity, so are the associators. -/
def trivialAssociator :
    AssociatorTransformations (groupOperations product (MonoidHom.id C3) 1) where
  whiskerAssocR _ _ _ _ _ := Iso.refl _
  whiskerAssocL _ _ _ _ _ := Iso.refl _
  whiskerAssocM _ _ _ _ _ := Iso.refl _
  hassoc _ _ _ _ _ := Iso.refl _
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocR_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} _ => rfl
  whiskerAssocL_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} _ => rfl
  whiskerAssocM_isTwoIso := isTwoIso_refl _ _ _ (fun _ => rfl) fun {_ _} _ => rfl
  hassoc_isTwoIso := isTwoIso_of_natural fun _ => Subsingleton.elim _ _

end Identities

/-! ### Naturality -/

universe u v

section EckmannHilton

variable {K : ConcreteTwoCategory.{u, v}} {O : Operations K} (C : VerticalTransformations O)
  {u : O.C₂.carrier} (e : O.tgt₁ u = O.src₁ u)

/-- Two 3-cells on one 2-cell, the first above the second. -/
def pair (f g : u ⟶ u) (hf : Hom.map O.t₁ f = 𝟙 _) (hg : Hom.map O.s₁ g = 𝟙 _) :
    (⟨u, u, e⟩ : O.V.carrier) ⟶ ⟨u, u, e⟩ :=
  { fst := f, snd := g, w := by simp only [Hom.map] at hf hg; simp [hf, hg] }

include C

/-- Composition with an identity above conjugates the 3-cells by one isomorphism. -/
theorem exists_lower (hu : O.idCell₂ (O.src₁ u) = u) :
    ∃ a : O.compV u u e ≅ u, ∀ f h hf, Hom.map O.vcomp (pair e (𝟙 u) f h hf) ≫ a.hom =
      a.hom ≫ f := by
  obtain ⟨α, -, hα⟩ := C.topId_isTwoIso
  have q : (⟨u, u, e⟩ : O.V.carrier) = ⟨O.idCell₂ (O.src₁ u), u, O.tgt₁_idCell₂ _⟩ :=
    StrictPullback.ext hu.symm rfl
  refine ⟨O.vcomp.toFunctor.mapIso (eqToIso q) ≪≫ C.topId u, fun f hi hf => ?_⟩
  simp only [Hom.map] at hf
  let m : (⟨O.idCell₂ (O.src₁ u), u, O.tgt₁_idCell₂ _⟩ : O.V.carrier) ⟶
      ⟨O.idCell₂ (O.src₁ u), u, O.tgt₁_idCell₂ _⟩ :=
    { fst := Hom.map O.id₂ (Hom.map O.s₁ f), snd := f, w := by simp [hf] }
  have hm : pair e (𝟙 u) f hi hf ≫ eqToHom q = eqToHom q ≫ m := by
    ext
    · simp [pair, m, StrictPullback.eqToHom_fst, hf]
    · simp [pair, m, StrictPullback.eqToHom_snd]
  have h : Hom.map O.vcomp m ≫ (C.topId u).hom = (C.topId u).hom ≫ f := by
    rw [← hα u]
    exact α.hom.naturality f
  have hv := congrArg (Hom.map O.vcomp) hm
  simp only [Hom.map, Functor.map_comp] at hv h ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc, hv, Category.assoc, h]

/-- Composition with an identity below conjugates the 3-cells by one isomorphism. -/
theorem exists_upper (hu : O.idCell₂ (O.tgt₁ u) = u) :
    ∃ a : O.compV u u e ≅ u, ∀ f hf h, Hom.map O.vcomp (pair e f (𝟙 u) hf h) ≫ a.hom =
      a.hom ≫ f := by
  obtain ⟨α, -, hα⟩ := C.bottomId_isTwoIso
  have q : (⟨u, u, e⟩ : O.V.carrier) = ⟨u, O.idCell₂ (O.tgt₁ u), (O.src₁_idCell₂ _).symm⟩ :=
    StrictPullback.ext rfl hu.symm
  refine ⟨O.vcomp.toFunctor.mapIso (eqToIso q) ≪≫ C.bottomId u, fun f hf hi => ?_⟩
  simp only [Hom.map] at hf
  let m : (⟨u, O.idCell₂ (O.tgt₁ u), (O.src₁_idCell₂ _).symm⟩ : O.V.carrier) ⟶
      ⟨u, O.idCell₂ (O.tgt₁ u), (O.src₁_idCell₂ _).symm⟩ :=
    { fst := f, snd := Hom.map O.id₂ (Hom.map O.t₁ f), w := by simp [hf] }
  have hm : pair e f (𝟙 u) hf hi ≫ eqToHom q = eqToHom q ≫ m := by
    ext
    · simp [pair, m, StrictPullback.eqToHom_fst]
    · simp [pair, m, StrictPullback.eqToHom_snd, hf]
  have h : Hom.map O.vcomp m ≫ (C.bottomId u).hom = (C.bottomId u).hom ≫ f := by
    rw [← hα u]
    exact α.hom.naturality f
  have hv := congrArg (Hom.map O.vcomp) hm
  simp only [Hom.map, Functor.map_comp] at hv h ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc, hv, Category.assoc, h]

/-- The 3-cells of an identity 2-cell that keep its source and target commute: the argument of
Eckmann and Hilton. -/
theorem idCell₂_endomorphisms_commute (D : O.C₁.carrier) (f g : O.idCell₂ D ⟶ O.idCell₂ D)
    (hf : Hom.map O.s₁ f = 𝟙 _) (hg : Hom.map O.t₁ g = 𝟙 _) : f ≫ g = g ≫ f := by
  have hs : O.idCell₂ (O.src₁ (O.idCell₂ D)) = O.idCell₂ D := by simp
  have ht : O.idCell₂ (O.tgt₁ (O.idCell₂ D)) = O.idCell₂ D := by simp
  have e : O.tgt₁ (O.idCell₂ D) = O.src₁ (O.idCell₂ D) := by simp
  generalize O.idCell₂ D = u at *
  obtain ⟨a, ha⟩ := exists_lower C e hs
  obtain ⟨b, hb⟩ := exists_upper C e ht
  let g' : u ⟶ u := (b.inv ≫ a.hom) ≫ g ≫ a.inv ≫ b.hom
  have hg' : Hom.map O.t₁ g' = 𝟙 _ := by
    simp only [Hom.map] at hg
    simp only [Hom.map, g', Functor.map_comp, hg, Category.id_comp, Category.assoc]
    simp only [← Functor.map_comp]
    simp
  have hs₁ : Hom.map O.s₁ (𝟙 u) = 𝟙 _ := by simp [Hom.map]
  have ht₁ : Hom.map O.t₁ (𝟙 u) = 𝟙 _ := by simp [Hom.map]
  have hc : pair e (𝟙 u) f ht₁ hf ≫ pair e g' (𝟙 u) hg' hs₁ =
      pair e g' (𝟙 u) hg' hs₁ ≫ pair e (𝟙 u) f ht₁ hf := by
    ext <;> simp [pair]
  have hv := congrArg (Hom.map O.vcomp) hc
  have hlower := ha f ht₁ hf
  have hupper := hb g' hg' hs₁
  simp only [Hom.map, Functor.map_comp] at hv hlower hupper
  rw [← Iso.eq_comp_inv] at hlower hupper
  rw [hlower, hupper] at hv
  simpa [g'] using hv

end EckmannHilton

/-- Naturally isomorphic functors identify the same arrows. -/
theorem map_eq_map_iff {K : ConcreteTwoCategory.{u, v}} {X Y : K.Obj} {F G : X ⟶ Y}
    {φ : ∀ x, Hom.obj F x ≅ Hom.obj G x} (h : IsTwoIso F G φ) {x y : X.carrier} (f g : x ⟶ y) :
    Hom.map F f = Hom.map F g ↔ Hom.map G f = Hom.map G g := by
  obtain ⟨a, -⟩ := h
  have hf := a.hom.naturality f
  have hg := a.hom.naturality g
  constructor <;> intro e
  · rw [← cancel_epi (a.hom.app x)]
    exact hf.symm.trans ((congrArg (· ≫ a.hom.app y) e).trans hg)
  · rw [← cancel_mono (a.hom.app y)]
    exact hf.trans ((congrArg (a.hom.app x ≫ ·) e).trans hg.symm)

/-- Two 3-cells agree beside two 1-cells exactly when they agree beside their composite. -/
theorem whiskerR_twice_eq_iff {K : ConcreteTwoCategory.{u, v}} {O : Operations K}
    (C : AssociatorTransformations O) {x y : O.RR.carrier} (f g : x ⟶ y) :
    Hom.map O.whiskerAssocRSrc f = Hom.map O.whiskerAssocRSrc g ↔
      Hom.map O.whiskerAssocRTgt f = Hom.map O.whiskerAssocRTgt g :=
  map_eq_map_iff C.whiskerAssocR_isTwoIso f g

/-- Two 3-cells agree beside an identity, above a left identity, exactly when they agree below a
left identity. -/
theorem passL_eq_iff {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) {h k : C.C₂.carrier}
    (f g : h ⟶ k) : Hom.map C.passLSrc f = Hom.map C.passLSrc g ↔
      Hom.map C.passLTgt f = Hom.map C.passLTgt g :=
  map_eq_map_iff C.passL_isTwoIso f g

/-! ### Identities as the only 2-morphisms -/

section Identities

open FurtherNotions.IdentityTwoCells

/-- Where only identities are 2-morphisms, an invertible 2-morphism consists of identities. -/
theorem isEqToHom_of_isTwoIso {X Y : identities.{u, v}.Obj} {F G : X ⟶ Y}
    {φ : ∀ x, Hom.obj F x ≅ Hom.obj G x} (h : IsTwoIso F G φ) (x : X.carrier) :
    IsEqToHom (φ x).hom := by
  obtain ⟨a, ⟨hFG, ha⟩, hφ⟩ := h
  refine ⟨Functor.congr_obj hFG x, ?_⟩
  rw [← hφ x, Iso.app_hom, ha, eqToHom_app]

variable {O : Operations identities.{u, v}}

/-- There a 2-cell is strictly its composite with an identity above. -/
theorem topId_isEqToHom (C : VerticalTransformations O) (h : O.C₂.carrier) :
    IsEqToHom (C.topId h).hom :=
  isEqToHom_of_isTwoIso C.topId_isTwoIso h

/-- There 2-cells side by side switch strictly. -/
theorem switch_isEqToHom (C : CompositionTransformations O) (h k : O.C₂.carrier)
    (e : O.tgt₀ (O.src₁ h) = O.src₀ (O.src₁ k)) : IsEqToHom (C.switch h k e).hom :=
  isEqToHom_of_isTwoIso C.switch_isTwoIso ⟨h, k, (O.tgt₀_tgt₁ h).trans e⟩

/-- There two whiskers on the right are strictly the whisker with the composite. -/
theorem whiskerAssocR_isEqToHom (C : AssociatorTransformations O)
    (h : O.C₂.carrier) (E F : O.C₁.carrier) (e : O.tgt₀ (O.src₁ h) = O.src₀ E)
    (e' : O.tgt₀ E = O.src₀ F) : IsEqToHom (C.whiskerAssocR h E F e e').hom :=
  isEqToHom_of_isTwoIso C.whiskerAssocR_isTwoIso ⟨⟨h, E, (O.tgt₀_tgt₁ h).trans e⟩, F, e'⟩

/-- There 2-cells pass left identities strictly. -/
theorem passL_isEqToHom (C : Transformations identities.{u, v}) (h : C.C₂.carrier) :
    IsEqToHom (C.passL h).hom :=
  isEqToHom_of_isTwoIso C.passL_isTwoIso h

/-- There the other 2-data on vertical composition are strict. -/
theorem vertical_isEqToHom (C : VerticalTransformations O) :
    (∀ h, IsEqToHom (C.bottomId h).hom) ∧
      (∀ h k l e e', IsEqToHom (C.vassoc h k l e e').hom) ∧
      (∀ D E e, IsEqToHom (C.expandR D E e).hom) ∧ ∀ D E e, IsEqToHom (C.expandL D E e).hom :=
  ⟨isEqToHom_of_isTwoIso C.bottomId_isTwoIso,
    fun h k l e e' => isEqToHom_of_isTwoIso C.vassoc_isTwoIso ⟨⟨h, k, e⟩, l, e'⟩,
    fun D E e => isEqToHom_of_isTwoIso C.expandR_isTwoIso ⟨D, E, e⟩,
    fun D E e => isEqToHom_of_isTwoIso C.expandL_isTwoIso ⟨D, E, e⟩⟩

/-- There a vertical composite is whiskered factor by factor, on either side. -/
theorem dewhisker_isEqToHom (C : CompositionTransformations O) :
    (∀ h k E e eE, IsEqToHom (C.dewhiskerR h k E e eE).hom) ∧
      ∀ D h k e eD, IsEqToHom (C.dewhiskerL D h k e eD).hom :=
  ⟨fun h k E e eE => isEqToHom_of_isTwoIso C.dewhiskerR_isTwoIso
      ⟨⟨h, k, e⟩, E, Operations.tgt_left (Operations.lower_left e eE)⟩,
    fun D h k e eD => isEqToHom_of_isTwoIso C.dewhiskerL_isTwoIso ⟨⟨D, h, eD⟩, k, e⟩⟩

/-- There 1-cells compose associatively, and so do the other two pairs of whiskers. -/
theorem associator_isEqToHom (C : AssociatorTransformations O) :
    (∀ D E F e e', IsEqToHom (C.hassoc D E F e e').hom) ∧
      (∀ D E k e e', IsEqToHom (C.whiskerAssocL D E k e e').hom) ∧
      ∀ D h F e e', IsEqToHom (C.whiskerAssocM D h F e e').hom :=
  ⟨fun D E F e e' => isEqToHom_of_isTwoIso C.hassoc_isTwoIso ⟨⟨D, E, e⟩, F, e'⟩,
    fun D E k e e' => isEqToHom_of_isTwoIso C.whiskerAssocL_isTwoIso ⟨⟨D, E, e⟩, k, e'⟩,
    fun D h F e e' => isEqToHom_of_isTwoIso C.whiskerAssocM_isTwoIso
      ⟨⟨D, h, e⟩, F, (O.tgt₀_tgt₁ h).trans e'⟩⟩

/-- There the other 2-data on upper identities are strict. -/
theorem identity_isEqToHom (C : Transformations identities.{u, v}) :
    (∀ h, IsEqToHom (C.passR h).hom) ∧ (∀ a, IsEqToHom (C.swap a).hom) ∧
      (∀ D E e, IsEqToHom (C.idExpandL D E e).hom) ∧
      (∀ D E e, IsEqToHom (C.idExpandR D E e).hom) ∧ ∀ D E e, IsEqToHom (C.flip D E e).hom :=
  ⟨isEqToHom_of_isTwoIso C.passR_isTwoIso, isEqToHom_of_isTwoIso C.swap_isTwoIso,
    fun D E e => isEqToHom_of_isTwoIso C.idExpandL_isTwoIso ⟨D, E, e⟩,
    fun D E e => isEqToHom_of_isTwoIso C.idExpandR_isTwoIso ⟨D, E, e⟩,
    fun D E e => isEqToHom_of_isTwoIso C.flip_isTwoIso ⟨D, E, e⟩⟩

end Identities

section Functors

variable {K : ConcreteTwoCategory.{u, v}} {O : Operations K}

/-- The 2-data on vertical composition give natural isomorphisms between the composite morphisms. -/
theorem vertical_functors_isomorphic (C : VerticalTransformations O) :
    Nonempty (O.topIdSrc.toFunctor ≅ (𝟙 O.C₂ : O.C₂ ⟶ O.C₂).toFunctor) ∧
      Nonempty (O.bottomIdSrc.toFunctor ≅ (𝟙 O.C₂ : O.C₂ ⟶ O.C₂).toFunctor) ∧
      Nonempty (O.vassocSrc.toFunctor ≅ O.vassocTgt.toFunctor) ∧
      Nonempty (O.expandRSrc.toFunctor ≅ (O.hcomp ≫ O.id₂).toFunctor) ∧
      Nonempty (O.expandLSrc.toFunctor ≅ (O.hcomp ≫ O.id₂).toFunctor) := by
  obtain ⟨a₁, -⟩ := C.topId_isTwoIso
  obtain ⟨a₂, -⟩ := C.bottomId_isTwoIso
  obtain ⟨a₃, -⟩ := C.vassoc_isTwoIso
  obtain ⟨a₄, -⟩ := C.expandR_isTwoIso
  obtain ⟨a₅, -⟩ := C.expandL_isTwoIso
  exact ⟨⟨a₁⟩, ⟨a₂⟩, ⟨a₃⟩, ⟨a₄⟩, ⟨a₅⟩⟩

/-- The 2-data on whiskers of vertical composites give natural isomorphisms between the composite
morphisms. -/
theorem composition_functors_isomorphic (C : CompositionTransformations O) :
    Nonempty (O.dewhiskerRSrc.toFunctor ≅ O.dewhiskerRTgt.toFunctor) ∧
      Nonempty (O.dewhiskerLSrc.toFunctor ≅ O.dewhiskerLTgt.toFunctor) ∧
      Nonempty (O.switchSrc.toFunctor ≅ O.switchTgt.toFunctor) := by
  obtain ⟨a₁, -⟩ := C.dewhiskerR_isTwoIso
  obtain ⟨a₂, -⟩ := C.dewhiskerL_isTwoIso
  obtain ⟨a₃, -⟩ := C.switch_isTwoIso
  exact ⟨⟨a₁⟩, ⟨a₂⟩, ⟨a₃⟩⟩

/-- The associators give natural isomorphisms between the composite morphisms. -/
theorem associator_functors_isomorphic (C : AssociatorTransformations O) :
    Nonempty (O.whiskerAssocRSrc.toFunctor ≅ O.whiskerAssocRTgt.toFunctor) ∧
      Nonempty (O.whiskerAssocLSrc.toFunctor ≅ O.whiskerAssocLTgt.toFunctor) ∧
      Nonempty (O.whiskerAssocMSrc.toFunctor ≅ O.whiskerAssocMTgt.toFunctor) ∧
      Nonempty (O.hassocSrc.toFunctor ≅ O.hassocTgt.toFunctor) := by
  obtain ⟨a₁, -⟩ := C.whiskerAssocR_isTwoIso
  obtain ⟨a₂, -⟩ := C.whiskerAssocL_isTwoIso
  obtain ⟨a₃, -⟩ := C.whiskerAssocM_isTwoIso
  obtain ⟨a₄, -⟩ := C.hassoc_isTwoIso
  exact ⟨⟨a₁⟩, ⟨a₂⟩, ⟨a₃⟩, ⟨a₄⟩⟩

/-- The passes and the swap give natural isomorphisms between the composite morphisms. -/
theorem pass_functors_isomorphic (C : Transformations K) :
    Nonempty (C.passLSrc.toFunctor ≅ C.passLTgt.toFunctor) ∧
      Nonempty (C.passRSrc.toFunctor ≅ C.passRTgt.toFunctor) ∧
      Nonempty ((C.id₁ ≫ C.leftId).toFunctor ≅ (C.id₁ ≫ C.rightId).toFunctor) := by
  obtain ⟨a₁, -⟩ := C.passL_isTwoIso
  obtain ⟨a₂, -⟩ := C.passR_isTwoIso
  obtain ⟨a₃, -⟩ := C.swap_isTwoIso
  exact ⟨⟨a₁⟩, ⟨a₂⟩, ⟨a₃⟩⟩

/-- So do the identity expansions and the flip. -/
theorem idExpand_functors_isomorphic (C : Transformations K) :
    Nonempty (C.idExpandLSrc.toFunctor ≅ (C.hcomp ≫ C.leftId).toFunctor) ∧
      Nonempty (C.idExpandRSrc.toFunctor ≅ (C.hcomp ≫ C.rightId).toFunctor) ∧
      Nonempty (C.flipSrc.toFunctor ≅ C.flipTgt.toFunctor) := by
  obtain ⟨a₁, -⟩ := C.idExpandL_isTwoIso
  obtain ⟨a₂, -⟩ := C.idExpandR_isTwoIso
  obtain ⟨a₃, -⟩ := C.flip_isTwoIso
  exact ⟨⟨a₁⟩, ⟨a₂⟩, ⟨a₃⟩⟩

end Functors

/-- Isomorphisms need not be natural: with the upper cell as the composite, every composite with an
identity above is isomorphic to the lower cell, but not naturally. -/
theorem exists_isomorphic_without_vertical :
    ∃ O : Operations ConcreteTwoCategory.cat.{0, 0},
      (∀ h, Nonempty (O.compV (O.idCell₂ (O.src₁ h)) h (O.tgt₁_idCell₂ _) ≅ h)) ∧
        IsEmpty (VerticalTransformations O) := by
  refine ⟨groupOperations (MonoidHom.fst C3 C3) 1 1, fun _ => ⟨Iso.refl _⟩, ⟨fun C => ?_⟩⟩
  have h : gen = (1 : C3) :=
    (map_eq_map_iff C.topId_isTwoIso (x := SingleObj.star C3) (y := SingleObj.star C3) gen
      (𝟙 _)).1 rfl
  exact absurd h (by decide)

/-- The first eight 2-data do not give associators: here the right whisker inverts. -/
theorem exists_composition_without_associator :
    ∃ O : Operations ConcreteTwoCategory.cat.{0, 0},
      Nonempty (CompositionTransformations O) ∧ IsEmpty (AssociatorTransformations O) := by
  refine ⟨groupOperations product (MonoidHom.id C3)⁻¹ (MonoidHom.id C3),
    ⟨groupComposition _ _⟩, ⟨fun C => ?_⟩⟩
  obtain ⟨a⟩ := (associator_functors_isomorphic C).1
  let p : (groupOperations product (MonoidHom.id C3)⁻¹ (MonoidHom.id C3)).RR.carrier :=
    ⟨⟨SingleObj.star C3, ⟨⟨⟩⟩, rfl⟩, ⟨⟨⟩⟩, rfl⟩
  have h : element (a.hom.app p) * (gen⁻¹)⁻¹ = gen⁻¹ * element (a.hom.app p) :=
    a.hom.naturality (X := p) (Y := p)
      { fst := { fst := gen, snd := 𝟙 _, w := point_hom_ext _ _ }, snd := 𝟙 _,
        w := point_hom_ext _ _ }
  exact absurd (mul_right_cancel ((mul_comm _ _).trans h)) (by decide)

/-- The first twelve 2-data do not give the passes: here the left whisker is trivial. -/
theorem exists_associator_without_transformations :
    ∃ O : Operations ConcreteTwoCategory.cat.{0, 0},
      Nonempty (CompositionTransformations O) ∧ Nonempty (AssociatorTransformations O) ∧
        ¬ ∃ T : Transformations ConcreteTwoCategory.cat.{0, 0}, T.toOperations = O := by
  refine ⟨groupOperations product (MonoidHom.id C3) 1, ⟨groupComposition _ _⟩,
    ⟨trivialAssociator⟩, ?_⟩
  rintro ⟨T, hT⟩
  have key : ∀ O : Operations ConcreteTwoCategory.cat.{0, 0}, T.toOperations = O →
      ∀ {h k : O.C₂.carrier} (f g : h ⟶ k), Hom.map O.passLSrc f = Hom.map O.passLSrc g →
        Hom.map O.passLTgt f = Hom.map O.passLTgt g := by
    rintro O rfl h k f g
    exact (passL_eq_iff T f g).1
  have h : (1 : C3) * gen = 1 * 1 :=
    key _ hT (h := SingleObj.star C3) (k := SingleObj.star C3) gen (𝟙 _) rfl
  exact absurd h (by decide)

end FieldTheoryResults.Dicategory.Data.Sanity

end
