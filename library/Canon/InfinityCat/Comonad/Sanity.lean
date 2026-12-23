/-
Tests of comonads on infinity-categories and of their comodules.
-/
import Canon.InfinityCat.Comonad
import Canon.InfinityCat.Monad.Sanity
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.Monadicity.MonadUnit
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Orders
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Tests of comonads

On the nerve of a category an endofunctor underlies a comonad exactly when it underlies an ordinary
comonad; the coalgebras of an ordinary comonad are comodules, and the comodules over a comonad are
coalgebras.  So comonads on a partial order are its interior operators, with the open elements as
comodules, and the comonad on types that pairs with a label, which is not idempotent, has the types
whose elements can be labelled as comodules.

On any infinity-category an adjunction has a comonad, whose endofunctor is the composite, and the
forgetful functor of the comodules over a comonad is conservative and has a right adjoint, the
cofree comodules, whose objects are the values of the comonad.

Every comonad has a counit, an edge from its value at each object to that object.  The identity
is a comonad, for which every object carries a comodule.  On the opposite of the nerve of the
two-element order there are a comonad other than the identity, an object that carries no
comodule over it, and an endofunctor that underlies no comonad.
-/

namespace InfinityCat

namespace ComonadSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Monadicity EndomorphismMonoidalSanity MonadSanity

noncomputable section

variable (D : SSet.{u})

/-- The value of the endofunctor of a comonad at an object. -/
theorem comonadEndofunctor_app_zero (T : (comonads D) _⦋0⦌) (x : D _⦋0⦌) :
    (comonadEndofunctor D T).app _ x =
      opObjEquiv ((monadEndofunctor D.op (opObjEquiv T)).app _ (opObjEquiv.symm x)) :=
  rfl

/-- **Every comonad has a counit.** -/
theorem exists_counit (T : (comonads D) _⦋0⦌) (x : D _⦋0⦌) :
    Nonempty (Edge ((comonadEndofunctor D T).app _ x) x) := by
  obtain ⟨e⟩ := nonempty_edge_unit (opObjEquiv T) (opObjEquiv.symm x)
  refine ⟨Edge.mk (opObjEquiv e.edge) ?_ ?_⟩
  · rw [δ_opObjEquiv]
    exact congrArg opObjEquiv e.tgt_eq
  · rw [δ_opObjEquiv]
    exact congrArg opObjEquiv e.src_eq

/-- The identity is a comonad, and every object carries a comodule over it. -/
theorem exists_identity_comonad [Quasicategory D.op] :
    ∃ T : (comonads D) _⦋0⦌, comonadEndofunctor D T = 𝟙 D ∧
      ∀ x : D _⦋0⦌, ∃ M : (comonadComodules D T) _⦋0⦌,
        (comonadComodulesForget D T).app _ M = x := by
  refine ⟨opObjEquiv.symm (idMonad D.op), ?_, fun x => ?_⟩
  · change (opFunctorCompOpFunctorIso.app D).inv ≫
      opFunctor.map (monadEndofunctor D.op (idMonad D.op)) ≫ _ = _
    rw [monadEndofunctor_idMonad, CategoryTheory.Functor.map_id]
    exact (congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)
  · obtain ⟨M, hM⟩ := exists_idModule D.op (opObjEquiv.symm x)
    exact ⟨opObjEquiv.symm M, congrArg opObjEquiv hM⟩

variable {D}

/-- A monad on a simplicial set equal to the opposite of `D` gives a comonad on `D`, with the
same values and the same objects that carry modules. -/
theorem exists_comonad_of_monad {X : SSet.{u}} (h : D.op = X) (T : (monads X) _⦋0⦌) :
    ∃ T' : (comonads D) _⦋0⦌,
      (∀ x : D _⦋0⦌, (eqToHom h).app _ (opObjEquiv.symm ((comonadEndofunctor D T').app _ x)) =
        (monadEndofunctor X T).app _ ((eqToHom h).app _ (opObjEquiv.symm x))) ∧
      ∀ M : (comonadComodules D T') _⦋0⦌, ∃ M₀ : (monadModules X T) _⦋0⦌,
        (eqToHom h).app _ (opObjEquiv.symm ((comonadComodulesForget D T').app _ M)) =
          (monadModulesForget X T).app _ M₀ := by
  subst h
  exact ⟨opObjEquiv.symm T, fun _ => rfl, fun M => ⟨opObjEquiv M, rfl⟩⟩

/-- On the opposite of the nerve of the two-element order a comonad moves the lesser element to
the greater, against the edge between them. -/
theorem exists_comonad_moves :
    ∃ T : (comonads (nerve (ULift.{u} (Fin 2))).op) _⦋0⦌,
      (comonadEndofunctor _ T).app (op ⦋0⦌)
          (opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2)))) =
        opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (1 : Fin 2))) := by
  let L := ULift.{u} (Fin 2)
  let _ : OrderTop L := { top := ⟨1⟩, le_top := fun a => Fin.le_last a.down }
  let h : (nerve L).op.op = nerve L := LeftExactCone.op_op (nerve L)
  obtain ⟨T, hT, -⟩ := exists_comonad_of_monad h (topMonad L)
  have hc : ∀ {X Y : SSet.{u}} (h : X = Y) (n : SimplexCategoryᵒᵖ) (a : X.obj n) (b : Y.obj n),
      a ≍ b → (eqToHom h).app n a = b := by
    rintro X Y rfl n a b hab
    exact eq_of_heq hab
  refine ⟨T, ?_⟩
  have hp : ∀ x : L, (eqToHom h).app _ (opObjEquiv.symm (opObjEquiv.symm (point L x))) =
      point L x := fun x => hc h _ _ _ HEq.rfl
  have heq : ∀ {X Y : SSet.{u}} (h : X = Y) (a b : X _⦋0⦌),
      (eqToHom h).app _ a = (eqToHom h).app _ b → a = b := by
    rintro X Y rfl a b hab
    exact hab
  have h₀ := hT (opObjEquiv.symm (point L ⟨0⟩))
  rw [hp, monadEndofunctor_topMonad] at h₀
  exact opObjEquiv.symm.injective
    (heq h _ _ ((h₀.trans (const_app_zero _ _)).trans (hp ⟨1⟩).symm))

/-- A morphism of monads is, read backwards, one of comonads. -/
theorem exists_edge_of_monad {X : SSet.{u}} (h : D.op = X) {T₀ T₁ : (monads X) _⦋0⦌}
    (e : Edge T₀ T₁) :
    ∃ T T' : (comonads D) _⦋0⦌,
      (∀ x : D _⦋0⦌, (eqToHom h).app _ (opObjEquiv.symm ((comonadEndofunctor D T).app _ x)) =
          (monadEndofunctor X T₁).app _ ((eqToHom h).app _ (opObjEquiv.symm x))) ∧
        (∀ x : D _⦋0⦌, (eqToHom h).app _ (opObjEquiv.symm ((comonadEndofunctor D T').app _ x)) =
          (monadEndofunctor X T₀).app _ ((eqToHom h).app _ (opObjEquiv.symm x))) ∧
        Nonempty (Edge T T') := by
  subst h
  exact ⟨opObjEquiv.symm T₁, opObjEquiv.symm T₀, fun _ => rfl, fun _ => rfl, ⟨opEdge e⟩⟩

/-- The counit is a morphism of comonads to the identity: on the opposite of the nerve of the
two-element order it starts at a comonad that moves an element. -/
theorem exists_edge_to_identity :
    ∃ T T' : (comonads (nerve (ULift.{u} (Fin 2))).op) _⦋0⦌,
      (comonadEndofunctor _ T).app (op ⦋0⦌)
          (opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2)))) =
        opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (1 : Fin 2))) ∧
      (comonadEndofunctor _ T').app (op ⦋0⦌)
          (opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2)))) =
        opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2))) ∧
      Nonempty (Edge T T') := by
  let L := ULift.{u} (Fin 2)
  let _ : OrderTop L := { top := ⟨1⟩, le_top := fun a => Fin.le_last a.down }
  let h : (nerve L).op.op = nerve L := LeftExactCone.op_op (nerve L)
  obtain ⟨e⟩ := nonempty_edge_idMonad_topMonad L
  obtain ⟨T, T', hT, hT', he⟩ := exists_edge_of_monad h e
  have hp : ∀ x : L, (eqToHom h).app _ (opObjEquiv.symm (opObjEquiv.symm (point L x))) =
      point L x := fun x => by
    have hc : ∀ {X Y : SSet.{u}} (h : X = Y) (n : SimplexCategoryᵒᵖ) (a : X.obj n) (b : Y.obj n),
        a ≍ b → (eqToHom h).app n a = b := by
      rintro X Y rfl n a b hab
      exact eq_of_heq hab
    exact hc h _ _ _ HEq.rfl
  have heq : ∀ {X Y : SSet.{u}} (h : X = Y) (a b : X _⦋0⦌),
      (eqToHom h).app _ a = (eqToHom h).app _ b → a = b := by
    rintro X Y rfl a b hab
    exact hab
  have h₀ := hT (opObjEquiv.symm (point L ⟨0⟩))
  have h₁ := hT' (opObjEquiv.symm (point L ⟨0⟩))
  rw [hp, monadEndofunctor_topMonad] at h₀
  rw [hp, monadEndofunctor_idMonad] at h₁
  exact ⟨T, T', opObjEquiv.symm.injective
      (heq h _ _ ((h₀.trans (const_app_zero _ _)).trans (hp ⟨1⟩).symm)),
    opObjEquiv.symm.injective (heq h _ _ (h₁.trans (hp ⟨0⟩).symm)), he⟩

/-- On the opposite of the nerve of the two-element order there are a comonad other than the
identity, an object carrying no comodule over it, and an endofunctor underlying no comonad. -/
theorem two_element_examples :
    (∃ T : (comonads (nerve (ULift.{u} (Fin 2))).op) _⦋0⦌,
      comonadEndofunctor _ T ≠ 𝟙 _ ∧
        ∀ M : (comonadComodules _ T) _⦋0⦌,
          (comonadComodulesForget _ T).app _ M ≠
            opObjEquiv.symm (ComposableArrows.mk₀ ⟨0⟩)) ∧
      ∃ f : (nerve (ULift.{u} (Fin 2))).op ⟶ (nerve (ULift.{u} (Fin 2))).op,
        ∀ T, comonadEndofunctor _ T ≠ f := by
  let L := ULift.{u} (Fin 2)
  let _ : OrderTop L := { top := ⟨1⟩, le_top := fun a => Fin.le_last a.down }
  let h : (nerve L).op.op = nerve L := LeftExactCone.op_op (nerve L)
  obtain ⟨T, hT, hM⟩ := exists_comonad_of_monad h (topMonad L)
  have heq : ∀ {X Y : SSet.{u}} (h : X = Y) (a b : X _⦋0⦌),
      (eqToHom h).app _ a = (eqToHom h).app _ b → a = b := by
    rintro X Y rfl a b hab
    exact hab
  have hp : ∀ x : L, (eqToHom h).app _ (opObjEquiv.symm (opObjEquiv.symm (point L x))) =
      point L x := fun x => by
    have hc : ∀ {X Y : SSet.{u}} (h : X = Y) (n : SimplexCategoryᵒᵖ) (a : X.obj n) (b : Y.obj n),
        a ≍ b → (eqToHom h).app n a = b := by
      rintro X Y rfl n a b hab
      exact eq_of_heq hab
    exact hc h _ _ _ HEq.rfl
  have hne : ∀ {x y : Fin 2}, point L ⟨x⟩ = point L ⟨y⟩ → x = y := fun h =>
    congrArg (fun s : ComposableArrows L 0 => (s.obj 0).down) h
  refine ⟨⟨T, fun hid => ?_, fun M hM₀ => ?_⟩, SSet.const (opObjEquiv.symm (point L ⟨0⟩)),
    fun T' hT' => ?_⟩
  · have h₀ := hT (opObjEquiv.symm (point L ⟨0⟩))
    rw [hid, hp, monadEndofunctor_topMonad] at h₀
    exact absurd (hne ((hp ⟨0⟩).symm.trans h₀)) (by decide)
  · obtain ⟨M', hM'⟩ := hM M
    rw [hM₀, hp, monadModulesForget_topMonad] at hM'
    exact absurd (hne hM') (by decide)
  · obtain ⟨e⟩ := exists_counit _ T' (opObjEquiv.symm (point L ⟨1⟩))
    have he₁ : (nerve L).op.δ 1 e.edge = opObjEquiv.symm (point L ⟨0⟩) :=
      e.src_eq.trans ((congrArg (fun f : (nerve L).op ⟶ (nerve L).op =>
        f.app (op ⦋0⦌) (opObjEquiv.symm (point L ⟨1⟩))) hT').trans
        (const_app_zero _ _))
    have k := le_of_edge L (opObjEquiv e.edge)
    rw [δ_opObjEquiv, δ_opObjEquiv] at k
    change (show ComposableArrows L 0 from opObjEquiv ((nerve L).op.δ 0 e.edge)).obj 0 ≤
      (show ComposableArrows L 0 from opObjEquiv ((nerve L).op.δ 1 e.edge)).obj 0 at k
    rw [he₁, e.tgt_eq] at k
    exact absurd (show (1 : Fin 2) ≤ 0 from k) (by decide)

/-! ### Comonads and adjunctions -/

/-- An adjunction `F ⊣ G` gives a comonad whose endofunctor is `G` followed by `F`, and the source
of `F` maps to its comodules over `F`. -/
theorem exists_comonad_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (a : InfinityCat.Adjunction F G) :
    ∃ (T : (comonads D.obj) _⦋0⦌) (K : C.obj ⟶ comonadComodules D.obj T),
      comonadEndofunctor D.obj T = G.hom ≫ F.hom ∧
        K ≫ comonadComodulesForget D.obj T = F.hom :=
  OrdinaryMonads.exists_comonad_of_adjunction a

/-- Over every comonad there are cofree comodules: the forgetful functor has a right adjoint, and
the composite of that with it is the endofunctor of the comonad. -/
theorem exists_cofree {D : SSet.QCat.{u}} (T : (comonads D.obj) _⦋0⦌) :
    ∃ (hM : Quasicategory (comonadComodules D.obj T)) (cofree : D ⟶ ⟨comonadComodules D.obj T, hM⟩),
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (comonadComodulesForget D.obj T) : _ ⟶ D) cofree) ∧
      AreNaturallyEquivalent (cofree.hom ≫ comonadComodulesForget D.obj T)
        (comonadEndofunctor D.obj T) :=
  ⟨_, OrdinaryMonads.exists_cofree T⟩

/-- A morphism of comodules is invertible as soon as the morphism of objects is. -/
theorem isConservative_forget (D : SSet.{u}) [Quasicategory D] (T : (comonads D) _⦋0⦌) :
    IsConservative (comonadComodulesForget D T) :=
  OrdinaryMonads.isConservative_comonadComodulesForget (D := ⟨D, inferInstance⟩) T

/-! ### Comonads on the nerve of a category -/

/-- The endofunctors of a category that underlie comonads on its nerve are those that underlie
ordinary comonads. -/
theorem exists_comonad_iff {C : Type u} [SmallCategory C] (F : C ⥤ C) :
    (∃ T : (comonads (nerve C)) _⦋0⦌, comonadEndofunctor (nerve C) T = nerveMap F) ↔
      ∃ W : CategoryTheory.Comonad C, W.toFunctor = F :=
  OrdinaryMonads.exists_comonadEndofunctor_iff F

/-- The coalgebras of an ordinary comonad are comodules over a comonad on the nerve, on the same
objects. -/
theorem exists_coalgebras {C : Type u} [SmallCategory C] (W : CategoryTheory.Comonad C) :
    ∃ (T : (comonads (nerve C)) _⦋0⦌) (K : nerve W.Coalgebra ⟶ comonadComodules (nerve C) T),
      comonadEndofunctor (nerve C) T = nerveMap W.toFunctor ∧
        K ≫ comonadComodulesForget (nerve C) T = nerveMap W.forget :=
  OrdinaryMonads.exists_comonad_of_ordinary W

/-- Every comodule over a comonad on a nerve is a coalgebra of an ordinary comonad, on the same
object. -/
theorem exists_toCoalgebras {C : Type u} [SmallCategory C] (T : (comonads (nerve C)) _⦋0⦌) :
    ∃ (W : CategoryTheory.Comonad C) (L : comonadComodules (nerve C) T ⟶ nerve W.Coalgebra),
      comonadEndofunctor (nerve C) T = nerveMap W.toFunctor ∧
        L ≫ nerveMap W.forget = comonadComodulesForget (nerve C) T :=
  OrdinaryMonads.exists_ordinaryComonad T

/-- Pairing with a label in `A`, as an ordinary comonad. -/
def labelComonad (A : Type) : CategoryTheory.Comonad Type where
  obj X := A × X
  map f := ↾fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  ε := { app := fun _ => ↾fun p => p.2 }
  δ := { app := fun _ => ↾fun p => (p.1, p) }
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl

/-- A type with labels, as a coalgebra of the comonad that pairs with a label. -/
def labelledCoalgebra {A X : Type} (f : X → A) : (labelComonad A).Coalgebra where
  A := X
  a := ↾fun x => (f x, x)
  counit := rfl
  coassoc := rfl

/-- **The comonad that pairs with a label** in `A`: a type underlies a comodule over it exactly when
its elements can be labelled. -/
theorem exists_labelComonad (A : Type) :
    ∃ T : (comonads (nerve Type)) _⦋0⦌,
      (∀ X : Type, (comonadEndofunctor (nerve Type) T).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
        ComposableArrows.mk₀ (A × X)) ∧
      ∀ X : Type, (∃ m : (comonadComodules (nerve Type) T) _⦋0⦌,
        (comonadComodulesForget (nerve Type) T).app _ m = ComposableArrows.mk₀ X) ↔
          Nonempty (X → A) := by
  obtain ⟨T, K, hT, hK⟩ := OrdinaryMonads.exists_comonad_of_ordinary.{0, 1} (labelComonad A)
  refine ⟨T, fun X => ?_, fun X => ⟨?_, fun ⟨f⟩ => ?_⟩⟩
  · rw [hT]
    exact nerveEquiv.injective rfl
  · rintro ⟨m, hm⟩
    obtain ⟨W, L, hW, hL⟩ := OrdinaryMonads.exists_ordinaryComonad.{0, 1} T
    have h : (nerveEquiv (L.app _ m)).A = X := congrArg nerveEquiv
      ((congrArg (fun φ : comonadComodules (nerve Type) T ⟶ nerve Type => φ.app _ m) hL).trans hm)
    have h' : W.obj (nerveEquiv (L.app _ m)).A = (A × (nerveEquiv (L.app _ m)).A) :=
      congrArg (fun φ : nerve Type ⟶ nerve Type =>
        nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv (L.app _ m)).A))) (hW.symm.trans hT)
    exact ⟨fun x => (cast h' ((nerveEquiv (L.app _ m)).a (cast h.symm x))).1⟩
  · refine ⟨K.app (op ⦋0⦌) (nerveEquiv.symm (labelledCoalgebra f)), ?_⟩
    refine (congrArg (fun φ : nerve (labelComonad A).Coalgebra ⟶ nerve Type =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm (labelledCoalgebra f))) hK).trans ?_
    exact nerveEquiv.injective rfl

/-- A monotone map of a partial order underlies a comonad exactly when it is idempotent and lies
below the identity. -/
theorem exists_comonad_order_iff {P : Type u} [PartialOrder P] (f : P →o P) :
    (∃ T : (comonads (nerve P)) _⦋0⦌,
        comonadEndofunctor (nerve P) T = nerveMap f.monotone.functor) ↔
      (∀ x, f x ≤ x) ∧ ∀ x, f (f x) = f x :=
  OrdinaryMonads.exists_comonad_order_iff f

/-- Over a comonad on the nerve of a partial order exactly the fixed elements carry comodules. -/
theorem exists_comodule_iff {P : Type u} [PartialOrder P] (T : (comonads (nerve P)) _⦋0⦌)
    (x : (nerve P) _⦋0⦌) :
    (∃ M : (comonadComodules (nerve P) T) _⦋0⦌,
        (comonadComodulesForget (nerve P) T).app _ M = x) ↔
      (comonadEndofunctor (nerve P) T).app _ x = x :=
  OrdinaryMonads.exists_comodule_iff T x

/-- On the natural numbers the predecessor lies below the identity but underlies no comonad. -/
theorem predecessor_no_comonad (T : (comonads (nerve ℕ)) _⦋0⦌) :
    comonadEndofunctor (nerve ℕ) T ≠
      nerveMap (Monotone.functor (f := Nat.pred) fun _ _ => Nat.pred_le_pred) := fun h =>
  absurd (((exists_comonad_order_iff ⟨Nat.pred, fun _ _ => Nat.pred_le_pred⟩).1 ⟨T, h⟩).2 2)
    (by decide)

end

end ComonadSanity

end InfinityCat
