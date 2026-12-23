import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.SingleObj

/-!
# Tests for homology and cohomology of local systems

Over a point the homology and the cohomology of a local system are its value at the point.  On
the empty simplicial set a local system with values in the nerve of a category `D` has a homology
and a cohomology exactly when `D` has an initial and a terminal object, and the homology is then
an initial object and the cohomology a terminal one.  On the nerve of a small category they are
the colimit and the limit of a functor; for a group acting on a set these are the orbits and the
fixed points.  Pushforward along the map to a point is
homology and cohomology, and pushforward along an identity is the identity.
-/

namespace SSet.LocalSystemSanity

universe u v w

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Limits Simplicial MonoidalCategory
open InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- In a strict bicategory mutually inverse 1-cells are adjoint. -/
def adjOfEq {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) : Bicategory.Adjunction f g where
  unit := eqToHom h₁.symm
  counit := eqToHom h₂
  left_triangle := by
    simp [Bicategory.leftZigzag, bicategoricalComp, Bicategory.Strict.associator_eqToIso,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  right_triangle := by
    simp [Bicategory.rightZigzag, bicategoricalComp, Bicategory.Strict.associator_eqToIso,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]

section Nerves

variable {A D : Type w} [Category.{v} A] [Category.{v} D] {F : A ⥤ D} {G : D ⥤ A}

/-- An adjunction of functors gives one of the nerves in the homotopy 2-category. -/
noncomputable def nerveAdj (a : F ⊣ G) :
    Bicategory.Adjunction (nerveQCatMap F) (nerveQCatMap G) where
  unit := TwoCells.twoCell (nerveHomotopy a.unit) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
  counit := TwoCells.twoCell (nerveHomotopy a.counit) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
  left_triangle :=
    (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 (exists_prisms_of_adjunction a).1
  right_triangle :=
    (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 (exists_prisms_of_adjunction a).2

/-- An adjunction of nerves in the homotopy 2-category comes from one of functors. -/
theorem nonempty_adj_of_nerveAdj
    (adj : Bicategory.Adjunction (nerveQCatMap F) (nerveQCatMap G)) : Nonempty (F ⊣ G) := by
  obtain ⟨η, ε, hl, hr⟩ := adj
  obtain ⟨v, v₀, v₁, rfl⟩ := TwoCells.exists_twoCell_eq η
  obtain ⟨c, c₀, c₁, rfl⟩ := TwoCells.exists_twoCell_eq ε
  obtain ⟨a, -⟩ := exists_adjunction_of_prisms v c v₀ v₁ c₀ c₁
    ((TwoCells.leftZigzag_twoCell_iff v c v₀ v₁ c₀ c₁).1 hl)
    ((TwoCells.rightZigzag_twoCell_iff v c v₀ v₁ c₀ c₁).1 hr)
  exact ⟨a⟩

end Nerves

/-- Local systems on a point are objects: evaluation at the point is inverse to the constant
local systems. -/
theorem constLocalSystem_eval_point (C : QCat.{u}) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    constLocalSystem Δ[0] C ≫ localSystemEval Δ[0] C x = 𝟙 C ∧
      localSystemEval Δ[0] C x ≫ constLocalSystem Δ[0] C = 𝟙 _ := by
  constructor
  · refine ObjectProperty.hom_ext _ ?_
    change curry (snd Δ[0] C.obj) ≫ lift (SSet.const x) (𝟙 _) ≫ (ihom.ev Δ[0]).app C.obj = 𝟙 _
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [Functor.id_obj, lift_snd]
  · refine ObjectProperty.hom_ext _ ?_
    change (lift (SSet.const x) (𝟙 _) ≫ (ihom.ev Δ[0]).app C.obj) ≫ curry (snd Δ[0] C.obj) = 𝟙 _
    apply uncurry_injective
    erw [uncurry_natural_left]
    rw [uncurry_curry]
    erw [whiskerLeft_snd, uncurry_id_eq_ev]
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    ext : 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

/-- **A real example.** On a point the homology and the cohomology of a local system are its
value at the point. -/
theorem exists_homology_point (C : QCat.{u}) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ∃ H : LocalSystemHomology Δ[0] C,
      H.homology = localSystemEval Δ[0] C x ∧ H.cohomology = localSystemEval Δ[0] C x :=
  ⟨{ homology := localSystemEval Δ[0] C x
     cohomology := localSystemEval Δ[0] C x
     homologyAdj := adjOfEq (constLocalSystem_eval_point C x).2 (constLocalSystem_eval_point C x).1
     cohomologyAdj :=
      adjOfEq (constLocalSystem_eval_point C x).1 (constLocalSystem_eval_point C x).2 }, rfl, rfl⟩

/-- The empty simplicial set. -/
abbrev noPoints : SSet.{u} := nerve (Discrete PEmpty.{u + 1})

/-- The empty simplicial set has no simplices. -/
theorem isEmpty_noPoints (n : SimplexCategoryᵒᵖ) : IsEmpty (noPoints.{u}.obj n) :=
  ⟨fun x => (x.obj 0).as.elim⟩

/-- There is one local system on the empty simplicial set. -/
noncomputable def isTerminalLocalSystems (C : QCat.{u}) :
    IsTerminal (localSystems noPoints C).obj :=
  IsTerminal.ofUniqueHom
    (fun _ => curry
      { app := fun n => ↾fun p => ((isEmpty_noPoints n).false p.1).elim
        naturality := fun n _ _ => by
          ext p
          exact ((isEmpty_noPoints n).false p.1).elim })
    fun _ _ => uncurry_injective (by
      ext n p
      exact ((isEmpty_noPoints n).false p.1).elim)

/-- The point, as the nerve of the category with one object and its identity. -/
abbrev point : QCat.{u} := nerveQCat (Discrete PUnit.{u + 1})

/-- The nerve of the category with one object and its identity is terminal. -/
noncomputable def isTerminalPoint : IsTerminal point.{u}.obj :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun _ => (Functor.const _).obj ⟨PUnit.unit⟩
                naturality := fun _ _ _ => by
                  ext
                  exact CategoryTheory.Functor.ext fun _ => Subsingleton.elim _ _ })
    fun _ _ => by ext; exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)

/-- The point to the local systems on the empty simplicial set. -/
noncomputable def fromPoint (C : QCat.{u}) : point ⟶ localSystems noPoints C :=
  ObjectProperty.homMk ((isTerminalLocalSystems C).from _)

/-- The local systems on the empty simplicial set to the point. -/
noncomputable def toPoint (C : QCat.{u}) : localSystems noPoints C ⟶ point :=
  ObjectProperty.homMk (isTerminalPoint.from _)

/-- The vertex of the point. -/
noncomputable abbrev pointVertex : point.{u}.obj _⦋0⦌ := nerveEquiv.symm ⟨PUnit.unit⟩

/-- The two maps to and from the point are inverse. -/
theorem fromPoint_toPoint (C : QCat.{u}) :
    fromPoint C ≫ toPoint C = 𝟙 _ ∧ toPoint C ≫ fromPoint C = 𝟙 _ :=
  ⟨ObjectProperty.hom_ext _ (isTerminalPoint.hom_ext _ _),
    ObjectProperty.hom_ext _ ((isTerminalLocalSystems C).hom_ext _ _)⟩

variable {D : Type u} [SmallCategory D]

/-- The functor from the category with one object given by a map out of the point. -/
theorem exists_pointFunctor (g : point ⟶ nerveQCat D) :
    ∃ F : Discrete PUnit.{u + 1} ⥤ D, g = nerveQCatMap F :=
  ⟨(nerveFunctor.preimage (X := Cat.of (Discrete PUnit.{u + 1})) (Y := Cat.of D) g.hom).toFunctor,
    ObjectProperty.hom_ext _ (nerveFunctor.map_preimage
      (X := Cat.of (Discrete PUnit.{u + 1})) (Y := Cat.of D) g.hom).symm⟩

/-- A left adjoint of the map to the point picks out an initial object. -/
theorem isInitial_of_adjunction {F : Discrete PUnit.{u + 1} ⥤ D}
    {G : D ⥤ Discrete PUnit.{u + 1}} (a : F ⊣ G) : Nonempty (IsInitial (F.obj ⟨PUnit.unit⟩)) :=
  have : ∀ y, Unique (F.obj ⟨PUnit.unit⟩ ⟶ y) := fun y =>
    { default := (a.homEquiv _ y).symm (eqToHom (Subsingleton.elim _ _))
      uniq := fun _ => (a.homEquiv _ y).injective (Subsingleton.elim _ _) }
  ⟨IsInitial.ofUnique _⟩

/-- A right adjoint of the map to the point picks out a terminal object. -/
theorem isTerminal_of_adjunction {F : Discrete PUnit.{u + 1} ⥤ D}
    {G : D ⥤ Discrete PUnit.{u + 1}} (a : G ⊣ F) : Nonempty (IsTerminal (F.obj ⟨PUnit.unit⟩)) :=
  have : ∀ y, Unique (y ⟶ F.obj ⟨PUnit.unit⟩) := fun y =>
    { default := a.homEquiv y _ (eqToHom (Subsingleton.elim _ _))
      uniq := fun _ => (a.homEquiv y _).symm.injective (Subsingleton.elim _ _) }
  ⟨IsTerminal.ofUnique _⟩

/-- **Values.** On the empty simplicial set the homology of the local system is an initial object
and its cohomology a terminal one: the empty colimit and the empty limit. -/
theorem homology_noPoints (H : LocalSystemHomology noPoints (nerveQCat D))
    (v : (localSystems noPoints (nerveQCat D)).obj _⦋0⦌) :
    Nonempty (IsInitial (nerveEquiv (H.homology.hom.app _ v))) ∧
      Nonempty (IsTerminal (nerveEquiv (H.cohomology.hom.app _ v))) := by
  obtain ⟨e₁, e₂⟩ := fromPoint_toPoint (nerveQCat D)
  obtain ⟨F, hF⟩ := exists_pointFunctor (fromPoint (nerveQCat D) ≫ H.homology)
  obtain ⟨F', hF'⟩ := exists_pointFunctor (fromPoint (nerveQCat D) ≫ H.cohomology)
  have hc : constLocalSystem noPoints (nerveQCat D) ≫ toPoint (nerveQCat D) =
      nerveQCatMap ((Functor.const D).obj ⟨PUnit.unit⟩) :=
    ObjectProperty.hom_ext _ (isTerminalPoint.hom_ext _ _)
  have a := (adjOfEq e₁ e₂).comp H.homologyAdj
  have a' := H.cohomologyAdj.comp (adjOfEq e₂ e₁)
  rw [hc, hF] at a
  rw [hc, hF'] at a'
  obtain ⟨b⟩ := nonempty_adj_of_nerveAdj a
  obtain ⟨b'⟩ := nonempty_adj_of_nerveAdj a'
  obtain rfl : v = (fromPoint (nerveQCat D)).hom.app _ pointVertex :=
    SSet.yonedaEquiv.symm.injective ((isTerminalLocalSystems _).hom_ext _ _)
  constructor
  · change Nonempty (IsInitial (nerveEquiv ((fromPoint (nerveQCat D) ≫ H.homology).hom.app _
      pointVertex)))
    rw [hF]
    exact isInitial_of_adjunction b
  · change Nonempty
      (IsTerminal (nerveEquiv ((fromPoint (nerveQCat D) ≫ H.cohomology).hom.app _
        pointVertex)))
    rw [hF']
    exact isTerminal_of_adjunction b'

/-- The adjunction from the category with one object given by an initial object. -/
noncomputable def initialAdj {i : D} (hi : IsInitial i) :
    (Functor.const (Discrete PUnit.{u + 1})).obj i ⊣
      (Functor.const D).obj (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
          invFun := fun _ => hi.to Y
          left_inv := fun _ => hi.hom_ext _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => hi.hom_ext _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- The adjunction to the category with one object given by a terminal object. -/
noncomputable def terminalAdj {t : D} (ht : IsTerminal t) :
    (Functor.const D).obj (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ⊣
      (Functor.const (Discrete PUnit.{u + 1})).obj t :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun _ => ht.from X
          invFun := fun _ => eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => ht.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => ht.hom_ext _ _ }

/-- **The source's hypothesis on the empty simplicial set.** There are a homology and a
cohomology of the local systems on it exactly when `D` has an initial and a terminal object. -/
theorem nonempty_homology_noPoints_iff :
    Nonempty (LocalSystemHomology noPoints (nerveQCat D)) ↔ HasInitial D ∧ HasTerminal D := by
  constructor
  · rintro ⟨H⟩
    obtain ⟨⟨hi⟩, ⟨ht⟩⟩ := homology_noPoints H
      ((fromPoint (nerveQCat D)).hom.app _ pointVertex)
    exact ⟨hi.hasInitial, ht.hasTerminal⟩
  · rintro ⟨_, _⟩
    obtain ⟨e₁, e₂⟩ := fromPoint_toPoint (nerveQCat D)
    have hc : nerveQCatMap ((Functor.const D).obj (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1})) ≫
        fromPoint (nerveQCat D) = constLocalSystem noPoints (nerveQCat D) :=
      ObjectProperty.hom_ext _ ((isTerminalLocalSystems _).hom_ext _ _)
    have a := (adjOfEq e₂ e₁).comp (nerveAdj (initialAdj (initialIsInitial (C := D))))
    have a' := (nerveAdj (terminalAdj (terminalIsTerminal (C := D)))).comp (adjOfEq e₁ e₂)
    rw [hc] at a a'
    exact ⟨{ homology := _, cohomology := _, homologyAdj := a, cohomologyAdj := a' }⟩

/-- **Non-examples.** Neither two objects without arrows between them nor the natural numbers
have a homology and a cohomology of the local systems on the empty simplicial set; the natural
numbers have a least element and no greatest one. -/
theorem isEmpty_homology_noPoints :
    IsEmpty (LocalSystemHomology noPoints.{0} (nerveQCat (Discrete Bool))) ∧
      IsEmpty (LocalSystemHomology noPoints.{0} (nerveQCat ℕ)) := by
  refine ⟨⟨fun H => ?_⟩, ⟨fun H => ?_⟩⟩
  · obtain ⟨_, _⟩ := nonempty_homology_noPoints_iff.1 ⟨H⟩
    exact Bool.false_ne_true ((initial.to (⟨false⟩ : Discrete Bool)).1.1.symm.trans
      (initial.to (⟨true⟩ : Discrete Bool)).1.1)
  · obtain ⟨-, _⟩ := nonempty_homology_noPoints_iff.1 ⟨H⟩
    exact Nat.not_succ_le_self _ (terminal.from ((⊤_ ℕ) + 1)).1.1

/-- Constant local systems on a point pulled back along the map to it are constant. -/
theorem localSystemPullback_toPoint {X : SSet.{u}} (f : X ⟶ Δ[0]) (C : QCat.{u})
    (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    localSystemPullback f C = localSystemEval Δ[0] C x ≫ constLocalSystem X C := by
  have e : constLocalSystem Δ[0] C ≫ localSystemPullback f C = constLocalSystem X C := by
    refine ObjectProperty.hom_ext _ ?_
    change curry (snd Δ[0] C.obj) ≫ (pre f).app C.obj = curry (snd X C.obj)
    rw [curry_pre_app, whiskerRight_snd]
  exact ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (constLocalSystem_eval_point C x).2.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e))

/-- The pushforwards to a point are the homology and the cohomology, as local systems on the
point. -/
theorem exists_pushforward_toPoint {X : SSet.{u}} (f : X ⟶ Δ[0]) {C : QCat.{u}}
    (H : LocalSystemHomology X C) : ∃ E : LocalSystemPushforward f C,
      E.pushLeft = H.homology ≫ constLocalSystem Δ[0] C ∧
        E.pushRight = H.cohomology ≫ constLocalSystem Δ[0] C := by
  obtain ⟨e₁, e₂⟩ := constLocalSystem_eval_point C (stdSimplex.obj₀Equiv.symm 0)
  have hp := localSystemPullback_toPoint f C (stdSimplex.obj₀Equiv.symm 0)
  have a := H.homologyAdj.comp (adjOfEq e₁ e₂)
  have a' := (adjOfEq e₂ e₁).comp H.cohomologyAdj
  exact ⟨{ pushLeft := _, pushRight := _, leftAdj := hp ▸ a, rightAdj := hp ▸ a' }, rfl, rfl⟩

/-- **Pushforward to a point is homology and cohomology.** -/
theorem nonempty_pushforward_toPoint_iff {X : SSet.{u}} (f : X ⟶ Δ[0]) (C : QCat.{u}) :
    Nonempty (LocalSystemPushforward f C) ↔ Nonempty (LocalSystemHomology X C) := by
  obtain ⟨e₁, e₂⟩ := constLocalSystem_eval_point C (stdSimplex.obj₀Equiv.symm 0)
  have hp := localSystemPullback_toPoint f C (stdSimplex.obj₀Equiv.symm 0)
  have hc : constLocalSystem Δ[0] C ≫ localSystemPullback f C = constLocalSystem X C :=
    (congrArg (_ ≫ ·) hp).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) e₁).trans (Category.id_comp _)))
  constructor
  · rintro ⟨E⟩
    have a := E.leftAdj.comp (adjOfEq e₂ e₁)
    have a' := (adjOfEq e₁ e₂).comp E.rightAdj
    exact ⟨{ homology := _, cohomology := _, homologyAdj := hc ▸ a, cohomologyAdj := hc ▸ a' }⟩
  · rintro ⟨H⟩
    exact ⟨(exists_pushforward_toPoint f H).choose⟩

/-- Pushforward from the empty simplicial set to a point exists exactly when `D` has an initial
and a terminal object. -/
theorem nonempty_pushforward_noPoints_iff (f : noPoints.{u} ⟶ Δ[0]) :
    Nonempty (LocalSystemPushforward f (nerveQCat D)) ↔ HasInitial D ∧ HasTerminal D :=
  (nonempty_pushforward_toPoint_iff f _).trans nonempty_homology_noPoints_iff

/-- Pushforward along an identity is the identity. -/
theorem exists_pushforward_id (X : SSet.{u}) (C : QCat.{u}) :
    ∃ E : LocalSystemPushforward (𝟙 X) C, E.pushLeft = 𝟙 _ ∧ E.pushRight = 𝟙 _ := by
  have e : localSystemPullback (𝟙 X) C = 𝟙 (localSystems X C) :=
    ObjectProperty.hom_ext _ (congrArg (fun t => t.app C.obj) (pre_id X))
  exact ⟨{ pushLeft := 𝟙 _
           pushRight := 𝟙 _
           leftAdj := adjOfEq ((Category.id_comp _).trans e) ((Category.comp_id _).trans e)
           rightAdj := adjOfEq ((Category.comp_id _).trans e) ((Category.id_comp _).trans e) },
    rfl, rfl⟩

/-- A map along which there is no pushforward. -/
theorem isEmpty_pushforward (f : noPoints.{0} ⟶ Δ[0]) :
    IsEmpty (LocalSystemPushforward f (nerveQCat ℕ)) :=
  ⟨fun E => isEmpty_homology_noPoints.2.false
    ((nonempty_pushforward_toPoint_iff f _).1 ⟨E⟩).some⟩

section FunctorCategories

open FunctorNerve

variable (A : Type) [Category.{u} A] (D : Type (u + 1)) [Category.{u} D]

/-- Functors as local systems on the nerve of a small category. -/
noncomputable def ofFunctors :
    nerveQCat (A ⥤ D) ⟶ localSystems (smallNerve.{u} A) (nerveQCat D) :=
  ObjectProperty.homMk (ofFunctorNerve A D)

/-- Local systems on the nerve of a small category as functors. -/
noncomputable def toFunctors :
    localSystems (smallNerve.{u} A) (nerveQCat D) ⟶ nerveQCat (A ⥤ D) :=
  ObjectProperty.homMk (toFunctorNerve A D)

/-- The two maps are inverse. -/
theorem ofFunctors_toFunctors : ofFunctors A D ≫ toFunctors A D = 𝟙 _ ∧
    toFunctors A D ≫ ofFunctors A D = 𝟙 _ :=
  ⟨ObjectProperty.hom_ext _ ofFunctorNerve_toFunctorNerve,
    ObjectProperty.hom_ext _ toFunctorNerve_ofFunctorNerve⟩

/-- Constant functors are constant local systems. -/
theorem const_ofFunctors : nerveQCatMap.{u, u + 1} (Functor.const A) ≫ ofFunctors A D =
    constLocalSystem (smallNerve.{u} A) (nerveQCat D) := by
  refine ObjectProperty.hom_ext _ ?_
  change (nerveMap (Functor.const A) : (nerve D : SSet.{u + 1}) ⟶ (nerve (A ⥤ D) : SSet.{u + 1})) ≫
    curry (evalNerve A D) = curry (snd _ _)
  rw [← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (Category.comp_id _)

variable {A D}

/-- **The source's hypothesis.** For a category with limits and colimits of the shape of a small
category, homology on its nerve is the colimit and cohomology the limit. -/
theorem exists_homology_colim [Limits.HasColimitsOfShape A D] [HasLimitsOfShape A D] :
    ∃ H : LocalSystemHomology (smallNerve.{u} A) (nerveQCat D),
      H.homology = toFunctors A D ≫ nerveQCatMap.{u, u + 1} colim ∧
        H.cohomology = toFunctors A D ≫ nerveQCatMap.{u, u + 1} lim := by
  obtain ⟨e₁, e₂⟩ := ofFunctors_toFunctors A D
  have a := (adjOfEq e₂ e₁).comp (nerveAdj (colimConstAdj (J := A) (C := D)))
  have a' := (nerveAdj (constLimAdj (J := A) (C := D))).comp (adjOfEq e₁ e₂)
  rw [const_ofFunctors] at a a'
  exact ⟨⟨_, _, a, a'⟩, rfl, rfl⟩

/-- A functor on a small category, as a local system on its nerve. -/
noncomputable abbrev systemOf (F : A ⥤ D) :
    (localSystems (smallNerve.{u} A) (nerveQCat D)).obj _⦋0⦌ :=
  (ofFunctorNerve A D).app _ (nerveEquiv.symm F)

/-- **Values.** The homology of a functor is a colimit of it and its cohomology is a limit. -/
theorem homology_systemOf (H : LocalSystemHomology (smallNerve.{u} A) (nerveQCat D))
    (F : A ⥤ D) :
    (∃ c : Cocone F, c.pt = nerveEquiv (H.homology.hom.app _ (systemOf F)) ∧
        Nonempty (IsColimit c)) ∧
      ∃ c : Cone F, c.pt = nerveEquiv (H.cohomology.hom.app _ (systemOf F)) ∧
        Nonempty (IsLimit c) := by
  obtain ⟨e₁, e₂⟩ := ofFunctors_toFunctors A D
  obtain ⟨L, hL⟩ : ∃ L : (A ⥤ D) ⥤ D, ofFunctors A D ≫ H.homology = nerveQCatMap.{u, u + 1} L :=
    ⟨_, ObjectProperty.hom_ext _ (nerveMap_functorOfNerveMap _).symm⟩
  obtain ⟨R, hR⟩ : ∃ R : (A ⥤ D) ⥤ D, ofFunctors A D ≫ H.cohomology = nerveQCatMap.{u, u + 1} R :=
    ⟨_, ObjectProperty.hom_ext _ (nerveMap_functorOfNerveMap _).symm⟩
  have hc : constLocalSystem (smallNerve.{u} A) (nerveQCat D) ≫ toFunctors A D =
      nerveQCatMap.{u, u + 1} (Functor.const A) :=
    (congrArg (· ≫ toFunctors A D) (const_ofFunctors A D).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (Category.comp_id _)))
  have a := (adjOfEq e₁ e₂).comp H.homologyAdj
  have a' := H.cohomologyAdj.comp (adjOfEq e₂ e₁)
  rw [hc, hL] at a
  rw [hc, hR] at a'
  obtain ⟨b⟩ := nonempty_adj_of_nerveAdj a
  obtain ⟨b'⟩ := nonempty_adj_of_nerveAdj a'
  have hp : nerveEquiv (H.homology.hom.app _ (systemOf F)) = L.obj F :=
    congrArg (fun t : nerveQCat (A ⥤ D) ⟶ nerveQCat D =>
      nerveEquiv (t.hom.app (Opposite.op ⦋0⦌) (nerveEquiv.symm F))) hL
  have hp' : nerveEquiv (H.cohomology.hom.app _ (systemOf F)) = R.obj F :=
    congrArg (fun t : nerveQCat (A ⥤ D) ⟶ nerveQCat D =>
      nerveEquiv (t.hom.app (Opposite.op ⦋0⦌) (nerveEquiv.symm F))) hR
  refine ⟨⟨⟨L.obj F, b.unit.app F⟩, hp.symm, ⟨?_⟩⟩, ⟨⟨R.obj F, b'.counit.app F⟩, hp'.symm, ⟨?_⟩⟩⟩
  · exact
      { desc := fun s => (b.homEquiv F s.pt).symm s.ι
        fac := fun s => NatTrans.congr_app ((b.homEquiv_unit _ _ _).symm.trans
          ((b.homEquiv F s.pt).apply_symm_apply s.ι))
        uniq := fun s m hm => (b.homEquiv F s.pt).eq_symm_apply.2
          ((b.homEquiv_unit _ _ _).trans (NatTrans.ext (funext hm))) }
  · exact
      { lift := fun s => b'.homEquiv s.pt F s.π
        fac := fun s => NatTrans.congr_app ((b'.homEquiv_counit _ _ _).symm.trans
          ((b'.homEquiv s.pt F).symm_apply_apply s.π))
        uniq := fun s m hm => (b'.homEquiv s.pt F).symm_apply_eq.1
          ((b'.homEquiv_counit _ _ _).trans (NatTrans.ext (funext hm))) }

/-- **Over the classifying space of a group** the homology of a set with an action is its set of
orbits, and the cohomology the set of fixed points. -/
theorem homology_group {G : Type} [Group G]
    (H : LocalSystemHomology (smallNerve.{0} (SingleObj G)) (nerveQCat Type))
    (F : SingleObj G ⥤ Type) :
    Nonempty (nerveEquiv (H.homology.hom.app _ (systemOf F)) ≃
        MulAction.orbitRel.Quotient G (F.obj (SingleObj.star G))) ∧
      Nonempty (nerveEquiv (H.cohomology.hom.app _ (systemOf F)) ≃
        MulAction.fixedPoints G (F.obj (SingleObj.star G))) := by
  obtain ⟨⟨c, hc, ⟨h⟩⟩, d, hd, ⟨h'⟩⟩ := homology_systemOf H F
  rw [← hc, ← hd]
  exact ⟨⟨(h.coconePointUniqueUpToIso (colimit.isColimit F)).toEquiv.trans
      (SingleObj.Types.colimitEquivQuotient F)⟩,
    ⟨(h'.conePointUniqueUpToIso (limit.isLimit F)).toEquiv.trans
      (SingleObj.Types.limitEquivFixedPoints F)⟩⟩

/-- **Homology is not cohomology.** When the group of permutations acts on a set with two elements,
there is one orbit and no fixed point. -/
theorem homology_perm_bool
    (H : LocalSystemHomology (smallNerve.{0} (SingleObj (Equiv.Perm Bool))) (nerveQCat Type)) :
    Nonempty (nerveEquiv (H.homology.hom.app _ (systemOf (actionAsFunctor _ Bool)))) ∧
      IsEmpty (nerveEquiv (H.cohomology.hom.app _ (systemOf (actionAsFunctor _ Bool)))) := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := homology_group H (actionAsFunctor (Equiv.Perm Bool) Bool)
  have h : ∀ b, Equiv.swap true false b ≠ b := by decide
  exact ⟨⟨e.symm ⟦true⟧⟩, ⟨fun x => h (e' x).1 ((e' x).2 (Equiv.swap true false))⟩⟩

end FunctorCategories

end SSet.LocalSystemSanity
