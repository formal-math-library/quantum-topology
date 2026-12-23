import Canon.AlgebraicGeometry.Prestack.PseudoProper
import Canon.AlgebraicGeometry.RanSpace.Crystal.Sanity
import Mathlib.CategoryTheory.Limits.IsConnected

noncomputable section

universe w v₂ u₂ v u u'

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Prestack
open AffineScheme

/-- A functor with empty values is initial. -/
def isInitialOfIsEmpty {J : Type*} [Category J] (F : J ⥤ Type w) (h : ∀ j, IsEmpty (F.obj j)) :
    IsInitial F :=
  IsInitial.ofUniqueHom
    (fun _ => { app j := TypeCat.ofHom fun x => (h j).elim x
                naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => (h _).elim x })
    (fun _ _ => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => (h j).elim x))

/-- Morphisms of a discrete category are equal. -/
theorem discrete_hom_eq {α : Type*} {a b : Discrete α} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim f g

/-- No string of composable arrows in the empty category. -/
theorem isEmpty_composableArrows (n : ℕ) : IsEmpty (ComposableArrows (Discrete PEmpty.{u + 1}) n) :=
  ⟨fun F => (F.obj 0).as.elim⟩

/-- `(Maps_B(-, X))_dR = Maps_B(-, X_dR)`: the de Rham prestack of `X` is its reduced points. -/
theorem deRhamOver_pointsOver {X B : Scheme.{u}} (p : X ⟶ B) :
    (deRhamOver B (Type u)).obj (pointsOver p) = redPointsOver p := rfl

/-- The de Rham prestack of the Ran space `colim X^I` is the de Rham Ran space. -/
theorem deRhamOver_ranPoints {X B : Scheme.{u}} (p : X ⟶ B) :
    (deRhamOver B (Type u)).obj (ranPoints p) = ran p := rfl

/-- Degenerate: the de Rham prestack of a constant prestack is that constant prestack. -/
theorem deRhamOver_const (B : Scheme.{u}) {C : Type u'} [Category.{v} C] (c : C) :
    (deRhamOver B C).obj ((Functor.const (AffineOver B)ᵒᵖ).obj c) =
      (Functor.const (AffineOver B)ᵒᵖ).obj c :=
  rfl

/-- A scheme proper over `B` is a pseudo-proper prestack. -/
theorem isPseudoProper_overPoints (B : Scheme.{u}) (Z : ProperScheme B) :
    IsPseudoProper B ((overPoints B).obj Z.obj) :=
  ⟨uliftYoneda.{u + 1}.obj Z, ⟨(Presheaf.isExtensionAlongULiftYoneda.{u} (properPoints B)).app Z⟩⟩

/-- (C.13) of a presheaf with empty values is initial. -/
def isInitialRealizationOfIsEmpty (B : Scheme.{u}) (F : PseudoProperPrestack B)
    (hF : ∀ Z, IsEmpty (F.obj Z)) : IsInitial ((PseudoProperPrestack.realization B).obj F) :=
  haveI h := Presheaf.preservesColimitsOfSize_leftKanExtension.{u + 1, u, u + 1, 0, u + 1, u + 2, 0}
    (properPoints B)
  haveI : PreservesColimit (Functor.empty.{0} (PseudoProperPrestack B))
      (PseudoProperPrestack.realization B) :=
    (h.preservesColimitsOfShape (J := Discrete PEmpty.{1})).preservesColimit
  (isInitialOfIsEmpty F hF).isInitialObj (PseudoProperPrestack.realization B)

/-- (C.13) of the empty presheaf is initial. -/
def isInitialRealizationEmpty (B : Scheme.{u}) :
    IsInitial ((PseudoProperPrestack.realization B).obj
      ((Functor.const (ProperScheme B)ᵒᵖ).obj PEmpty.{u + 2})) :=
  isInitialRealizationOfIsEmpty B _ fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The empty prestack (the empty colimit) is pseudo-proper. -/
theorem isPseudoProper_empty (B : Scheme.{u}) :
    IsPseudoProper B ((Functor.const (AffineOver B)ᵒᵖ).obj PEmpty.{u + 1}) :=
  ⟨_, ⟨(isInitialRealizationEmpty B).uniqueUpToIso
    (isInitialOfIsEmpty _ fun _ => inferInstanceAs (IsEmpty (ULift PEmpty)))⟩⟩

/-- The empty categorical prestack is pseudo-proper: `Mor_•(∅)` is the nerve of the empty
`Cat`-valued presheaf on `Sch^proper_B`, realised. -/
theorem isPseudoProperCategorical_empty (B : Scheme.{u}) :
    IsPseudoProperCategorical B
      ((Functor.const (AffineOver B)ᵒᵖ).obj (Cat.of (Discrete PEmpty.{u + 1}))) := by
  have hL := fun n : SimplexCategoryᵒᵖ => isInitialRealizationOfIsEmpty B
    (((PseudoProperCatPrestack.toSimplicial B).obj
      ((Functor.const _).obj (Cat.of (Discrete PEmpty.{u + 2})))).obj n)
    fun _ => isEmpty_composableArrows _
  exact ⟨(Functor.const _).obj (Cat.of (Discrete PEmpty.{u + 2})),
    ⟨NatIso.ofComponents (fun n => (hL n).uniqueUpToIso
      (isInitialOfIsEmpty _ fun _ => ⟨fun x => (isEmpty_composableArrows _).false (ULift.down x)⟩))
      fun _ => (hL _).hom_ext _ _⟩⟩

/-- A presheaf of singletons is terminal. -/
def isTerminalOfSubsingleton {J : Type*} [Category J] (F : J ⥤ Type u) (d : ∀ S, F.obj S)
    (hs : ∀ S, Subsingleton (F.obj S)) : IsTerminal F :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun S => TypeCat.ofHom fun _ => d S
                naturality := fun _ _ _ => by ext; exact @Subsingleton.elim _ (hs _) _ _ })
    (fun _ _ => by ext; exact @Subsingleton.elim _ (hs _) _ _)

/-- `B` over itself as a proper `B`-scheme. -/
def baseProper (B : Scheme.{u}) : ProperScheme.{u} B :=
  ⟨Over.mk (𝟙 B), inferInstanceAs (IsProper (𝟙 B))⟩

/-- The functor of points of `B` over `B` is terminal. -/
def isTerminal_overPoints_base (B : Scheme.{u}) :
    IsTerminal ((overPoints B).obj (baseProper B).obj) :=
  isTerminalOfSubsingleton _
    (fun _ => show _ ⟶ Over.mk (𝟙 B) from Over.mkIdTerminal.from _)
    (fun _ => ⟨fun a b => (Over.mkIdTerminal (X := B)).hom_ext
      (show _ ⟶ Over.mk (𝟙 B) from a) b⟩)

instance (n : ℕ) : Unique (ComposableArrows (Discrete PUnit.{u + 1}) n) where
  default := (Functor.const _).obj ⟨⟨⟩⟩
  uniq _ := Functor.punit_ext' _ _

/-- The categorical point. -/
abbrev catPoint (B : Scheme.{u}) : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{u + 1}))

/-- Each `Mor_n` of the categorical point is terminal. -/
def isTerminal_morPrestack_catPoint (B : Scheme.{u}) (n : SimplexCategoryᵒᵖ) :
    IsTerminal ((morPrestack B (catPoint B)).obj n) :=
  isTerminalOfSubsingleton _
    (fun _ => (default : ComposableArrows (Discrete PUnit.{u + 1}) n.unop.len))
    (fun _ => ⟨fun a b => Functor.punit_ext' (C := Fin (n.unop.len + 1)) a b⟩)

/-- The categorical point of `CatPreStk^{ps-proper}_B`, constant at `[0]`. -/
abbrev catPointProper (B : Scheme.{u}) : PseudoProperCatPrestack B :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{u + 2}))

/-- The presheaf represented by `B` over `B` on `Sch^proper_B` is terminal. -/
def isTerminal_uliftYoneda_baseProper (B : Scheme.{u}) :
    IsTerminal (uliftYoneda.{u + 1}.obj (baseProper B)) :=
  isTerminalOfSubsingleton _
    (fun Z => ULift.up (ObjectProperty.homMk
      (show Z.unop.obj ⟶ Over.mk (𝟙 B) from Over.mkIdTerminal.from _)))
    (fun _ => ⟨fun a b => ULift.ext _ _ (ObjectProperty.hom_ext _
      ((Over.mkIdTerminal (X := B)).hom_ext (show _ ⟶ Over.mk (𝟙 B) from a.down.hom) b.down.hom))⟩)

/-- (C.13) of the presheaf represented by `B` over `B` is terminal. -/
def isTerminalRealization_base (B : Scheme.{u}) :
    IsTerminal ((PseudoProperPrestack.realization B).obj
      (uliftYoneda.{u + 1}.obj (baseProper B))) :=
  ((isTerminal_overPoints_base B).isTerminalObj
    ((Functor.whiskeringRight (AffineOver B)ᵒᵖ (Type u) (Type (u + 1))).obj
      uliftFunctor.{u + 1})).ofIso
    ((Presheaf.isExtensionAlongULiftYoneda.{u + 1} (properPoints B)).app (baseProper B)).symm

/-- (C.13) of a terminal presheaf on `Sch^proper_B` is terminal. -/
def isTerminalRealization_of_isTerminal (B : Scheme.{u}) {F : PseudoProperPrestack B}
    (hF : IsTerminal F) : IsTerminal ((PseudoProperPrestack.realization B).obj F) :=
  (isTerminalRealization_base B).ofIso ((PseudoProperPrestack.realization B).mapIso
    ((isTerminal_uliftYoneda_baseProper B).uniqueUpToIso hF))

/-- The categorical point is a pseudo-proper categorical prestack: `Mor_•(pt)` is (C.13) of the
nerve of the constant point of `CatPreStk^{ps-proper}_B`, levelwise the proper `B`-scheme `B`. -/
theorem isPseudoProperCategorical_catPoint (B : Scheme.{u}) :
    IsPseudoProperCategorical B (catPoint B) := by
  have hL := fun n : SimplexCategoryᵒᵖ => isTerminalRealization_of_isTerminal B
    (isTerminalOfSubsingleton (((PseudoProperCatPrestack.toSimplicial B).obj
        (catPointProper B)).obj n)
      (fun _ => (default : ComposableArrows (Discrete PUnit.{u + 2}) n.unop.len))
      (fun _ => ⟨fun a b => Functor.punit_ext' (C := Fin (n.unop.len + 1)) a b⟩))
  have hR := fun n => (isTerminal_morPrestack_catPoint B n).isTerminalObj
      ((Functor.whiskeringRight (AffineOver B)ᵒᵖ (Type u) (Type (u + 1))).obj uliftFunctor.{u + 1})
  exact ⟨catPointProper B, ⟨NatIso.ofComponents (fun n => (hL n).uniqueUpToIso (hR n))
    (fun _ => (hR _).hom_ext _ _)⟩⟩

/-- (C.12) of the categorical point of `CatPreStk^{ps-proper}_B` is non-empty at every `S`: its
objects are the `0`-simplices, here the unique `S`-point of `B`. -/
theorem nonempty_pseudoProperCatRealization_base (B : Scheme.{u}) (S : (AffineOver B)ᵒᵖ) :
    Nonempty (((PseudoProperCatPrestack.realization B).obj (catPointProper B)).obj S) :=
  ⟨SSet.Truncated.HomotopyCategory.mk
    (((isTerminalRealization_of_isTerminal B (isTerminalOfSubsingleton
      (((PseudoProperCatPrestack.toSimplicial B).obj (catPointProper B)).obj
        (op (SimplexCategory.mk 0)))
      (fun _ => (default : ComposableArrows (Discrete PUnit.{u + 2}) 0))
      (fun _ => ⟨fun a b => Functor.punit_ext' (C := Fin 1) a b⟩))).from
        ((Functor.const _).obj PUnit.{u + 2})).app S PUnit.unit)⟩

/-- A string of arrows in a discrete category is constant. -/
theorem composableArrows_discrete_obj {T : Type w} {n : ℕ} (c : ComposableArrows (Discrete T) n)
    (i : Fin (n + 1)) : c.obj i = c.obj 0 :=
  (Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le i))))).symm

/-- The nerve of a discrete category is the constant simplicial set. -/
def nerveDiscreteIso : typeToCat.{w} ⋙ nerveFunctor.{w, w} ≅ Functor.const SimplexCategoryᵒᵖ :=
  NatIso.ofComponents (fun T => NatIso.ofComponents (fun n =>
    { hom := TypeCat.ofHom fun c => (c.obj 0).as
      inv := TypeCat.ofHom fun t => (Functor.const _).obj ⟨t⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows (Discrete T) _) =>
        show (Functor.const _).obj (c.obj 0) = c from
        (CategoryTheory.Functor.ext (fun i => composableArrows_discrete_obj c i)
          fun _ _ _ => Subsingleton.elim _ _).symm
      inv_hom_id := rfl })
    fun {n n'} θ => by
      exact ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows (Discrete T) _) =>
        congrArg Discrete.as (composableArrows_discrete_obj c _))
    fun f => rfl

/-- The discrete `Cat`-valued presheaf `Z' ↦ Discrete (ULift (Z' ⟶ Z))` on `Sch^proper_B`
represented by `Z`. -/
abbrev discreteProper {B : Scheme.{u}} (Z : ProperScheme B) : PseudoProperCatPrestack B :=
  uliftYoneda.{u + 1}.obj Z ⋙ typeToCat.{u + 1}

/-- The levelwise nerve of `discreteProper Z` is constant at the presheaf represented by
`Z`. -/
def toSimplicialDiscreteProperIso {B : Scheme.{u}} (Z : ProperScheme B) :
    (PseudoProperCatPrestack.toSimplicial B).obj (discreteProper Z) ≅
      (Functor.const _).obj (uliftYoneda.{u + 1}.obj Z) :=
  (flipFunctor _ _ _).mapIso (Functor.isoWhiskerLeft (uliftYoneda.{u + 1}.obj Z) nerveDiscreteIso)

/-- (C.12) extends `Sch^proper ↪ CatPreStk`: for `Z` proper over `B`, (C.12) of the discrete
presheaf `Z' ↦ Discrete (ULift (Z' ⟶ Z))` is the discrete prestack `S ↦ Maps_B(S, Z)`. -/
def realizationDiscreteIso {B : Scheme.{u}} (Z : ProperScheme B) :
    (PseudoProperCatPrestack.realization B).obj (discreteProper Z) ≅
      (properPoints B).obj Z ⋙ typeToCat :=
  let e : (PseudoProperCatPrestack.toSimplicial B).obj (discreteProper Z) ⋙
      PseudoProperPrestack.realization B ≅ (Functor.const _).obj ((properPoints B).obj Z) :=
    Functor.isoWhiskerRight (toSimplicialDiscreteProperIso Z) _ ≪≫ Functor.constComp _ _ _ ≪≫
      (Functor.const _).mapIso
        ((Presheaf.isExtensionAlongULiftYoneda.{u + 1} (properPoints B)).app Z)
  let e' : ((PseudoProperCatPrestack.toSimplicial B).obj (discreteProper Z) ⋙
      PseudoProperPrestack.realization B).flip ≅
        ((properPoints B).obj Z ⋙ typeToCat) ⋙ nerveFunctor :=
    (flipFunctor _ _ _).mapIso e ≪≫
      (Functor.isoWhiskerLeft ((properPoints B).obj Z) nerveDiscreteIso).symm
  Functor.isoWhiskerRight e' SSet.hoFunctor ≪≫
    Functor.isoWhiskerLeft ((properPoints B).obj Z ⋙ typeToCat) nerveFunctorCompHoFunctorIso

/-- (C.12) of the discrete presheaf of a scheme `Z` proper over `B` is, at every `S`, the discrete
category on `Maps_B(S, Z)`. -/
theorem nonempty_pseudoProperCatRealization_discrete {B : Scheme.{u}} (Z : ProperScheme B)
    (S : (AffineOver B)ᵒᵖ) :
    Nonempty ((((PseudoProperCatPrestack.realization B).obj (discreteProper Z)).obj S) ≌
      Discrete (ULift.{u + 1} (((overPoints B).obj Z.obj).obj S))) :=
  ⟨Cat.equivOfIso ((realizationDiscreteIso Z).app S)⟩

section RanExample

/-- Finite non-empty sets `Fin (n + 1)` and surjections, reversed: a morphism `m ⟶ n` is
a surjection `Fin (n + 1) → Fin (m + 1)` (the index category `(fSet^surj)ᵒᵖ` of `Ran X`). -/
structure FinSurjOp : Type where
  /-- `Fin (len + 1)`. -/
  len : ℕ

instance : Category FinSurjOp where
  Hom m n := {f : Fin (n.len + 1) → Fin (m.len + 1) // Function.Surjective f}
  id _ := ⟨id, Function.surjective_id⟩
  comp f g := ⟨f.1 ∘ g.1, f.2.comp g.2⟩

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- The fibre power `X^{n+1} = X ×_B ⋯ ×_B X` over `B`. -/
def fibrePow : ℕ → Over B
  | 0 => Over.mk p
  | n + 1 => Over.mk (pullback.fst (fibrePow n).hom p ≫ (fibrePow n).hom)

/-- Fibre powers of a proper map are proper. -/
theorem isProper_fibrePow [IsProper p] : ∀ n, IsProper (fibrePow p n).hom
  | 0 => ‹_›
  | n + 1 => by
    have := isProper_fibrePow n
    exact inferInstanceAs (IsProper (pullback.fst (fibrePow p n).hom p ≫ (fibrePow p n).hom))

/-- The projections `X^{n+1} → X` over `B`. -/
def fibrePowProj : ∀ n, Fin (n + 1) → (fibrePow p n ⟶ Over.mk p)
  | 0, _ => 𝟙 _
  | n + 1, i => Fin.lastCases
      (Over.homMk (pullback.snd (fibrePow p n).hom p) pullback.condition.symm)
      (fun j => (Over.homMk (pullback.fst (fibrePow p n).hom p) rfl :
        fibrePow p (n + 1) ⟶ fibrePow p n) ≫ fibrePowProj n j) i

/-- The map `W → X^{n+1}` over `B` with components `a i : W → X`. -/
def fibrePowLift {W : Over B} : ∀ n, (Fin (n + 1) → (W ⟶ Over.mk p)) → (W ⟶ fibrePow p n)
  | 0, a => a 0
  | n + 1, a => Over.homMk (pullback.lift (fibrePowLift n (Fin.init a)).left
      (a (Fin.last _)).left ((Over.w _).trans (Over.w (a (Fin.last _))).symm))
      (by
        change _ ≫ pullback.fst _ _ ≫ _ = _
        rw [pullback.lift_fst_assoc]
        exact Over.w _)

@[simp]
theorem fibrePowLift_proj {W : Over B} :
    ∀ n (a : Fin (n + 1) → (W ⟶ Over.mk p)) i, fibrePowLift p n a ≫ fibrePowProj p n i = a i
  | 0, a, i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Category.comp_id _
  | n + 1, a, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fibrePowProj, Fin.lastCases_last]
      ext
      exact pullback.lift_snd _ _ _
    · simp only [fibrePowProj, Fin.lastCases_castSucc]
      rw [← Category.assoc]
      have : fibrePowLift p (n + 1) a ≫ (Over.homMk (pullback.fst (fibrePow p n).hom p) rfl :
          fibrePow p (n + 1) ⟶ fibrePow p n) = fibrePowLift p n (Fin.init a) := by
        ext
        exact pullback.lift_fst _ _ _
      rw [this, fibrePowLift_proj n]
      rfl

theorem fibrePow_hom_ext {W : Over B} :
    ∀ n (t t' : W ⟶ fibrePow p n), (∀ i, t ≫ fibrePowProj p n i = t' ≫ fibrePowProj p n i) →
      t = t'
  | 0, t, t', h => by
    have h₀ := h 0
    simp only [fibrePowProj] at h₀
    exact (Category.comp_id t).symm.trans (h₀.trans (Category.comp_id t'))
  | n + 1, t, t', h => by
    have h₁ := fibrePow_hom_ext n
      (t ≫ (Over.homMk (pullback.fst (fibrePow p n).hom p) rfl :
        fibrePow p (n + 1) ⟶ fibrePow p n))
      (t' ≫ (Over.homMk (pullback.fst (fibrePow p n).hom p) rfl :
        fibrePow p (n + 1) ⟶ fibrePow p n)) fun j => by
      simpa only [Category.assoc, fibrePowProj, Fin.lastCases_castSucc] using h (Fin.castSucc j)
    have h₂ := h (Fin.last _)
    simp only [fibrePowProj, Fin.lastCases_last] at h₂
    ext
    apply pullback.hom_ext
    · exact congrArg (fun φ => φ.left) h₁
    · exact congrArg (fun φ => φ.left) h₂

/-- `n ↦ X^{n+1}` on `(fSet^surj)ᵒᵖ`; a surjection `g` acts by `(x_j)_j ↦ (x_{g i})_i`. -/
def fibrePowFunctor : FinSurjOp ⥤ Over B where
  obj n := fibrePow p n.len
  map {m n} g := fibrePowLift p n.len fun i => fibrePowProj p m.len (g.1 i)
  map_id m := fibrePow_hom_ext p _ _ _ fun i => by
    rw [fibrePowLift_proj, Category.id_comp]
    rfl
  map_comp f g := fibrePow_hom_ext p _ _ _ fun i => by
    rw [fibrePowLift_proj, Category.assoc, fibrePowLift_proj, fibrePowLift_proj]
    rfl

/-- `n ↦ X^{n+1}` as a diagram of proper `B`-schemes. -/
def properPowFunctor [IsProper p] : FinSurjOp ⥤ ProperScheme B :=
  ObjectProperty.lift _ (fibrePowFunctor p) fun n => isProper_fibrePow p n.len

/-- A map `S → X` over `B` as a point of `Maps_B(S, X)`. -/
def toPointsOver {S : AffineOver B} (a : Over.mk S.hom ⟶ Over.mk p) : (pointsOver p).obj (op S) :=
  ⟨a.left, Over.w a⟩

theorem fibrePowFunctor_map_proj {m n : FinSurjOp} (φ : m ⟶ n) (i : Fin (n.len + 1)) :
    (fibrePowFunctor p).map φ ≫ fibrePowProj p n.len i = fibrePowProj p m.len (φ.1 i) :=
  fibrePowLift_proj p _ _ _

/-- `X^{n+1}(S) → Ran X(S)`, `(x_i)_i ↦ {x_i}`. -/
def ranOfPow {S : AffineOver B} (n : ℕ) (t : Over.mk S.hom ⟶ fibrePow p n) :
    (ranPoints p).obj (op S) :=
  ⟨Set.range fun i => toPointsOver p (t ≫ fibrePowProj p n i), Set.finite_range _,
    Set.range_nonempty _⟩

theorem ranOfPow_map {S : AffineOver B} {m n : FinSurjOp} (φ : m ⟶ n)
    (t : Over.mk S.hom ⟶ fibrePow p m.len) :
    ranOfPow p n.len (t ≫ (fibrePowFunctor p).map φ) = ranOfPow p m.len t := by
  have h (i : Fin (n.len + 1)) : (t ≫ (fibrePowFunctor p).map φ) ≫ fibrePowProj p n.len i =
      t ≫ fibrePowProj p m.len (φ.1 i) :=
    (Category.assoc t _ _).trans (congrArg (t ≫ ·) (fibrePowFunctor_map_proj p φ i))
  exact Subtype.ext ((congrArg Set.range (funext fun i => congrArg (toPointsOver p) (h i))).trans
    (φ.2.range_comp fun i => toPointsOver p (t ≫ fibrePowProj p m.len i)))

theorem ranOfPow_precomp {S S' : AffineOver B} (g : S' ⟶ S) (h : Over.mk S'.hom ⟶ Over.mk S.hom)
    (hh : h.left = forgetToScheme.map g.left) {n : ℕ} (t : Over.mk S.hom ⟶ fibrePow p n) :
    ranOfPow p n (h ≫ t) = (ranPoints p).map g.op (ranOfPow p n t) := by
  apply Subtype.ext
  refine (congrArg Set.range (funext fun i => ?_)).trans
    (Set.range_comp' ((pointsOver p).map g.op) _)
  apply Subtype.ext
  change ((h ≫ t) ≫ fibrePowProj p n i).left =
    forgetToScheme.map g.left ≫ (t ≫ fibrePowProj p n i).left
  simp only [Over.comp_left, hh, Category.assoc]

/-- The cocone `X^{n+1} → Ran X`, `(x_i)_i ↦ {x_i}`. -/
def ranCocone [IsProper p] : Cocone (properPowFunctor p ⋙ properPoints B) where
  pt := ranPoints p ⋙ uliftFunctor.{u + 1}
  ι :=
    { app n :=
        { app S := TypeCat.ofHom fun t => ULift.up (ranOfPow p n.len t.down)
          naturality S S' g := by
            ext t
            exact ULift.ext _ _ (ranOfPow_precomp p g.unop _ rfl t.down) }
      naturality m n φ := by
        ext S t
        exact ULift.ext _ _ (ranOfPow_map p φ t.down) }

theorem exists_equiv_fin_succ {α : Type*} (A : Set α) (h : A.Finite ∧ A.Nonempty) :
    ∃ n : ℕ, Nonempty (Fin (n + 1) ≃ A) := by
  have := h.1.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  cases k with
  | zero => exact absurd (e ⟨_, h.2.some_mem⟩).elim0 id
  | succ n => exact ⟨n, ⟨e.symm⟩⟩

/-- An enumeration `Fin (n + 1) ≃ A` of a point `A` of `Ran X`. -/
def ranEnum {S : AffineOver B} (A : (ranPoints p).obj (op S)) : Σ n : ℕ, Fin (n + 1) ≃ A.1 :=
  ⟨(exists_equiv_fin_succ A.1 A.2).choose, (exists_equiv_fin_succ A.1 A.2).choose_spec.some⟩

/-- A point of `Maps_B(S, X)` as a map `S → X` over `B`. -/
def ofPointsOver {S : AffineOver B} (a : (pointsOver p).obj (op S)) :
    Over.mk S.hom ⟶ Over.mk p :=
  Over.homMk a.1 a.2

/-- The tuple `S → X^{n+1}` enumerating a point `A` of `Ran X`. -/
def ranRep {S : AffineOver B} (A : (ranPoints p).obj (op S)) :
    Over.mk S.hom ⟶ fibrePow p (ranEnum p A).1 :=
  fibrePowLift p _ fun k => ofPointsOver p ((ranEnum p A).2 k).1

theorem ranOfPow_ranRep {S : AffineOver B} (A : (ranPoints p).obj (op S)) :
    ranOfPow p _ (ranRep p A) = A := by
  apply Subtype.ext
  simp only [ranOfPow, ranRep, fibrePowLift_proj]
  exact ((ranEnum p A).2.surjective.range_comp Subtype.val).trans Subtype.range_coe

theorem ranRep_ranOfPow {S : AffineOver B} {n : ℕ} (t : Over.mk S.hom ⟶ fibrePow p n) :
    ∃ φ : (⟨(ranEnum p (ranOfPow p n t)).1⟩ : FinSurjOp) ⟶ ⟨n⟩,
      ranRep p (ranOfPow p n t) ≫ (fibrePowFunctor p).map φ = t := by
  set e := (ranEnum p (ranOfPow p n t)).2
  have he (i : Fin (n + 1)) : e (e.symm ⟨_, Set.mem_range_self i⟩) =
      ⟨toPointsOver p (t ≫ fibrePowProj p n i), Set.mem_range_self i⟩ := e.apply_symm_apply _
  refine ⟨⟨fun i => e.symm ⟨_, Set.mem_range_self i⟩, fun k => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := (e k).2
    exact ⟨i, e.symm_apply_eq.2 (Subtype.ext hi)⟩
  · refine fibrePow_hom_ext p _ _ _ fun i => ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (fibrePowFunctor_map_proj p _ i)).trans ?_
    refine (fibrePowLift_proj p _ _ _).trans ?_
    change ofPointsOver p (e (e.symm ⟨_, Set.mem_range_self i⟩)).1 = _
    rw [he]
    ext
    rfl

/-- `Ran X = colim_{(fSet^surj)ᵒᵖ} X^I`, pointwise. -/
def ranCoconeIsColimit [IsProper p] : IsColimit (ranCocone p) :=
  evaluationJointlyReflectsColimits _ fun S =>
    { desc s := TypeCat.ofHom fun A =>
        s.ι.app ⟨(ranEnum p A.down).1⟩ (ULift.up (ranRep p A.down))
      fac s n := by
        ext t
        obtain ⟨φ, hφ⟩ := ranRep_ranOfPow p t.down
        refine (ConcreteCategory.congr_hom (s.w φ) _).symm.trans ?_
        exact congrArg (s.ι.app n) (ULift.ext _ _ hφ)
      uniq s m hm := by
        ext A
        have hA : ((ranCocone p).ι.app ⟨(ranEnum p A.down).1⟩).app S
            (ULift.up (ranRep p A.down)) = A := ULift.ext _ _ (ranOfPow_ranRep p A.down)
        exact (congrArg m hA).symm.trans (ConcreteCategory.congr_hom (hm _) _) }

/-- Example C.4.4 (without the de Rham prestack): for `X` proper over `B`, `Ran X = colim X^I` is
pseudo-proper. -/
theorem isPseudoProper_ranPoints {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] :
    IsPseudoProper B (ranPoints p) := by
  have h := Presheaf.preservesColimitsOfSize_leftKanExtension.{u + 1, u, u + 1, 0, u + 1, u + 2, 0}
    (properPoints B)
  have : PreservesColimit (properPowFunctor p ⋙ uliftYoneda.{u + 1})
      (PseudoProperPrestack.realization B) :=
    (h.preservesColimitsOfShape (J := FinSurjOp)).preservesColimit
  exact ⟨colimit (properPowFunctor p ⋙ uliftYoneda.{u + 1}),
    ⟨preservesColimitIso _ _ ≪≫
      HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (properPowFunctor p)
        (Presheaf.isExtensionAlongULiftYoneda.{u} (properPoints B))) ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso (ranCoconeIsColimit p)⟩⟩

end RanExample

/-- The poset of non-empty finite subsets of `α`. -/
abbrev NEFinSet (α : Type w) : Type w := {s : Set α // s.Finite ∧ s.Nonempty}

/-- The image functor `NEFinSet α ⥤ NEFinSet β` of `f : α → β`. -/
def NEFinSet.image {α : Type w} {β : Type u'} (f : α → β) : NEFinSet α ⥤ NEFinSet β :=
  Monotone.functor (f := fun s => ⟨f '' s.1, s.2.1.image f, s.2.2.image f⟩)
    fun _ _ h => Set.image_mono h

/-- Two functors into a preorder with the same values on objects are equal. -/
theorem functor_ext_of_preorder {C : Type*} [Category C] {P : Type w} [Preorder P]
    {F G : C ⥤ P} (h : ∀ c, F.obj c = G.obj c) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- `T ↦` the poset of non-empty finite subsets of `T`, functorial by images. -/
def finSubsetsCat : Type w ⥤ Cat.{w, w} where
  obj T := Cat.of (NEFinSet T)
  map f := (NEFinSet.image f).toCatHom
  map_id _ := Cat.Hom.ext (functor_ext_of_preorder (P := NEFinSet _)
    fun _ => Subtype.ext (Set.image_id _))
  map_comp f g := Cat.Hom.ext (functor_ext_of_preorder (P := NEFinSet _)
    fun s => Subtype.ext (Set.image_comp g f s.1))

section RanUntlExample

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- `Ran^untl`: `S ↦` the poset of non-empty finite subsets of `Maps_B(S, X)`, functorial by
image. -/
def ranUntl : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u} :=
  pointsOver p ⋙ finSubsetsCat.{u}

/-- `Ran^untl` on `Sch^proper_B`, `Z ↦` the poset of non-empty finite subsets of
`Maps_B(Z, X)`. -/
def ranUntlProper : PseudoProperCatPrestack B :=
  (ObjectProperty.ι _).op ⋙ uliftYoneda.{u + 1}.obj (Over.mk p) ⋙ finSubsetsCat.{u + 1}

/-- `Maps_B(Z, X) → Maps_B(S, X)`, `a ↦ a ∘ s`, for `s : S → Z` over `B`. -/
def restrictPts {S : AffineOver B} {Z : Over B} (s : Over.mk S.hom ⟶ Z)
    (a : ULift.{u + 1} (Z ⟶ Over.mk p)) : (pointsOver p).obj (op S) :=
  ⟨(s ≫ a.down).left, Over.w (s ≫ a.down)⟩

/-- The comparison `Mor_•(M) → Mor_•(Ran^untl)`, a chain of `M(Z)` pulled back along
each `s : S → Z`, adjoint to the map from (C.13) of the nerve. -/
def ranUntlComparison : (PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p) ⟶
    morPrestack B (ranUntl p) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1} ⋙
      Presheaf.restrictedULiftYoneda.{u + 1} (properPoints B) where
  app n :=
    { app Z := TypeCat.ofHom fun c => ULift.up
        { app S := TypeCat.ofHom fun s => ULift.up
            ((c : ComposableArrows (NEFinSet (ULift.{u + 1} (Z.unop.obj ⟶ Over.mk p))) _) ⋙
              NEFinSet.image (restrictPts p s.down))
          naturality S S' g := by
            ext s
            refine ULift.ext _ _ (functor_ext_of_preorder (P := NEFinSet _) fun i => ?_)
            refine Subtype.ext ?_
            change restrictPts p (((properPoints B).obj Z.unop).map g s).down '' (c.obj i).1 =
              (pointsOver p).map g '' (restrictPts p s.down '' (c.obj i).1)
            rw [Set.image_image]
            refine Set.image_congr fun a _ => Subtype.ext ?_
            change ((CostructuredArrow.pre forgetToScheme (𝟭 Scheme) B).map g.unop ≫
              s.down).left ≫ a.down.left =
                forgetToScheme.map g.unop.left ≫ s.down.left ≫ a.down.left
            exact Category.assoc ((CostructuredArrow.pre forgetToScheme (𝟭 Scheme) B).map
              g.unop).left s.down.left a.down.left }
      naturality Z Z' g := by
        ext c
        refine ULift.ext _ _ (NatTrans.ext (funext fun S => ?_))
        ext s
        refine ULift.ext _ _ (functor_ext_of_preorder (P := NEFinSet _) fun i => Subtype.ext ?_)
        change restrictPts p s.down '' ((fun a : ULift.{u + 1} (Z.unop.obj ⟶ Over.mk p) =>
            (ULift.up (g.unop.hom ≫ a.down) : ULift.{u + 1} (Z'.unop.obj ⟶ Over.mk p))) ''
              (c.obj i).1) = restrictPts p (s.down ≫ g.unop.hom) '' (c.obj i).1
        exact (Set.image_image _ _ _).trans (Set.image_congr fun a _ => Subtype.ext
          (congrArg (fun f => Over.Hom.left f) (Category.assoc _ _ _).symm)) }
  naturality n n' θ := by
    ext Z c
    rfl

/-- (C.13) is left adjoint to restriction along `Sch^proper ↪ PreStk`. -/
abbrev realizationAdj (B : Scheme.{u}) : PseudoProperPrestack.realization B ⊣
    Presheaf.restrictedULiftYoneda.{u + 1} (properPoints B) :=
  Presheaf.uliftYonedaAdjunction.{u + 1} (PseudoProperPrestack.realization B)
    (uliftYoneda.{u + 1}.leftKanExtensionUnit (properPoints B))

/-- The comparison `(C.13)(Mor_•(M)) → Mor_•(Ran^untl)`. -/
def ranUntlMap : (PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p) ⋙
    PseudoProperPrestack.realization B ⟶
      morPrestack B (ranUntl p) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1} :=
  Functor.whiskerRight (ranUntlComparison p) _ ≫ Functor.whiskerLeft
    (morPrestack B (ranUntl p) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1})
    (realizationAdj B).counit

/-- The leg `Z → (C.13)(F)` of the colimit computing (C.13) at `j = (Z, Z → F)`. -/
def realizationLeg {B : Scheme.{u}} {F : PseudoProperPrestack B}
    (j : CostructuredArrow uliftYoneda.{u + 1} F) :
    (properPoints B).obj j.left ⟶ (PseudoProperPrestack.realization B).obj F :=
  (uliftYoneda.{u + 1}.leftKanExtensionUnit (properPoints B)).app j.left ≫
    (PseudoProperPrestack.realization B).map j.hom

theorem realizationLeg_naturality {B : Scheme.{u}} {F : PseudoProperPrestack B}
    {j j' : CostructuredArrow uliftYoneda.{u + 1} F} (f : j ⟶ j') :
    realizationLeg j = (properPoints B).map f.left ≫ realizationLeg j' := by
  rw [realizationLeg, realizationLeg, ← CostructuredArrow.w f, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact ((uliftYoneda.{u + 1}.leftKanExtensionUnit (properPoints B)).naturality f.left).symm

theorem realizationLeg_app_eq {B : Scheme.{u}} {F : PseudoProperPrestack B}
    {j j' : CostructuredArrow uliftYoneda.{u + 1} F} (f : j ⟶ j') (S : (AffineOver B)ᵒᵖ) (x) :
    (realizationLeg j).app S x =
      (realizationLeg j').app S (((properPoints B).map f.left).app S x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (realizationLeg_naturality f) S) x

theorem exists_realizationLeg {B : Scheme.{u}} (F : PseudoProperPrestack B)
    (S : (AffineOver B)ᵒᵖ) (y : ((PseudoProperPrestack.realization B).obj F).obj S) :
    ∃ (j : CostructuredArrow uliftYoneda.{u + 1} F) (x : ((properPoints B).obj j.left).obj S),
      (realizationLeg j).app S x = y := by
  have h := Presheaf.preservesColimitsOfSize_leftKanExtension.{u + 1, u, u + 1, u, u + 1, u + 2,
    u + 1} (properPoints B)
  have hc := isColimitOfPreserves ((evaluation _ _).obj S)
    (isColimitOfPreserves (PseudoProperPrestack.realization B)
      (Presheaf.isColimitTautologicalCocone'.{u + 1} F))
  obtain ⟨j, y', hy⟩ := Types.jointly_surjective_of_isColimit hc y
  refine ⟨j, ((Presheaf.isExtensionAlongULiftYoneda.{u + 1} (properPoints B)).hom.app
    j.left).app S y', ?_⟩
  rw [← hy]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Presheaf.isExtensionAlongULiftYoneda.{u + 1} (properPoints B)).hom_inv_id_app j.left) S) y'
  exact congrArg (fun t => ((PseudoProperPrestack.realization B).map j.hom).app S t) e

theorem realizationLeg_comp_ranUntlMap (n : SimplexCategoryᵒᵖ)
    (j : CostructuredArrow uliftYoneda.{u + 1}
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n)) :
    realizationLeg j ≫ (ranUntlMap p).app n =
      (((ranUntlComparison p).app n).app (op j.left) (uliftYonedaEquiv j.hom)).down := by
  have h := Presheaf.uliftYonedaAdjunction_homEquiv_app.{u + 1}
    (PseudoProperPrestack.realization B)
    (uliftYoneda.{u + 1}.leftKanExtensionUnit (properPoints B)) ((ranUntlMap p).app n)
    (Z := op j.left) (uliftYonedaEquiv j.hom)
  have h0 : (ranUntlMap p).app n =
      ((realizationAdj B).homEquiv _ _).symm ((ranUntlComparison p).app n) := by
    rw [Adjunction.homEquiv_counit]
    rfl
  have h1 : (realizationAdj B).homEquiv _ _ ((ranUntlMap p).app n) = (ranUntlComparison p).app n :=
    ((realizationAdj B).homEquiv _ _).eq_symm_apply.1 h0
  have h2 := congrArg ULift.down h
  rw [Equiv.symm_apply_apply] at h2
  have h3 := congrArg (fun t => ULift.down ((t.app (op j.left)) (uliftYonedaEquiv j.hom))) h1
  exact (Category.assoc _ _ _).trans (h2.symm.trans h3)

/-- An enumeration `Fin (m + 1) ≃ s` of a non-empty finite set `s`. -/
def NEFinSet.enum {T : Type w} (s : NEFinSet T) : Σ m : ℕ, Fin (m + 1) ≃ s.1 :=
  ⟨(exists_equiv_fin_succ s.1 s.2).choose, (exists_equiv_fin_succ s.1 s.2).choose_spec.some⟩

theorem NEFinSet.range_enum {T : Type w} (s : NEFinSet T) :
    Set.range (fun k => (s.enum.2 k).1) = s.1 :=
  (s.enum.2.surjective.range_comp Subtype.val).trans Subtype.range_coe

theorem chain_subset_last {T : Type w} {N : ℕ} (A : ComposableArrows (NEFinSet T) N)
    (i : Fin (N + 1)) : (A.obj i).1 ⊆ (A.obj (Fin.last N)).1 :=
  leOfHom (A.map (homOfLE (Fin.le_last i)))

/-- The chain `i ↦ {pr k | e k ∈ A_i}`, for `e` the enumeration of the last set of the
chain `A`. -/
def indexChain {T : Type w} {N : ℕ} (A : ComposableArrows (NEFinSet T) N) {V : Type u'}
    (pr : Fin ((A.obj (Fin.last N)).enum.1 + 1) → V) : ComposableArrows (NEFinSet V) N :=
  Monotone.functor (f := fun i => ⟨pr '' {k | ((A.obj (Fin.last N)).enum.2 k).1 ∈ (A.obj i).1},
      (Set.toFinite _).image pr, by
        obtain ⟨a, ha⟩ := (A.obj i).2.2
        have h : a ∈ Set.range _ := (A.obj (Fin.last N)).range_enum.symm ▸ chain_subset_last A i ha
        obtain ⟨k, hk⟩ := h
        exact ⟨pr k, k, show ((A.obj (Fin.last N)).enum.2 k).1 ∈ (A.obj i).1 from
          (congrArg (· ∈ (A.obj i).1) hk).mpr ha, rfl⟩⟩)
    fun _ _ h => Set.image_mono fun _ hk => leOfHom (A.map (homOfLE h)) hk

theorem indexChain_comp_image {T : Type w} {N : ℕ} (A : ComposableArrows (NEFinSet T) N)
    {V W : Type*} (pr : Fin ((A.obj (Fin.last N)).enum.1 + 1) → V) (f : V → W) :
    indexChain A pr ⋙ NEFinSet.image f = indexChain A (f ∘ pr) :=
  functor_ext_of_preorder (P := NEFinSet W) fun _ => Subtype.ext (Set.image_image f pr _)

theorem indexChain_enum {T : Type w} {N : ℕ} (A : ComposableArrows (NEFinSet T) N)
    (pr : Fin ((A.obj (Fin.last N)).enum.1 + 1) → T)
    (hpr : ∀ k, pr k = ((A.obj (Fin.last N)).enum.2 k).1) : indexChain A pr = A := by
  obtain rfl : pr = fun k => ((A.obj (Fin.last N)).enum.2 k).1 := funext hpr
  refine functor_ext_of_preorder (P := NEFinSet T) fun i => Subtype.ext ?_
  refine Set.image_preimage_eq_inter_range.trans ?_
  rw [NEFinSet.range_enum]
  exact Set.inter_eq_left.2 (chain_subset_last A i)

theorem indexChain_reindex {T : Type w} {T' : Type u'} {N : ℕ}
    (A : ComposableArrows (NEFinSet T) N) (r : T → T') {V : Type*}
    (pr : Fin (((A ⋙ NEFinSet.image r).obj (Fin.last N)).enum.1 + 1) → V)
    (σ : Fin ((A.obj (Fin.last N)).enum.1 + 1) →
      Fin (((A ⋙ NEFinSet.image r).obj (Fin.last N)).enum.1 + 1))
    (hσ : ∀ j, (((A ⋙ NEFinSet.image r).obj (Fin.last N)).enum.2 (σ j)).1 =
      r ((A.obj (Fin.last N)).enum.2 j).1) :
    indexChain A (pr ∘ σ) = indexChain (A ⋙ NEFinSet.image r) pr := by
  refine functor_ext_of_preorder (P := NEFinSet V) fun i => Subtype.ext ?_
  refine (Set.image_comp pr σ _).trans (congrArg (pr '' ·) ?_)
  ext i'
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hj, (hσ j).symm⟩
  · rintro ⟨a, ha, hab⟩
    have h : a ∈ Set.range _ := (A.obj (Fin.last N)).range_enum.symm ▸ chain_subset_last A i ha
    obtain ⟨j, rfl⟩ := h
    refine ⟨j, ha, ((A ⋙ NEFinSet.image r).obj (Fin.last N)).enum.2.injective
      (Subtype.ext ((hσ j).trans hab))⟩

theorem ranUntlMap_leg (n : SimplexCategoryᵒᵖ)
    (j : CostructuredArrow uliftYoneda.{u + 1}
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n))
    (S : (AffineOver B)ᵒᵖ) (x : ((properPoints B).obj j.left).obj S) :
    ((ranUntlMap p).app n).app S ((realizationLeg j).app S x) =
      ULift.up ((uliftYonedaEquiv j.hom :
        ComposableArrows (NEFinSet (ULift.{u + 1} (j.left.obj ⟶ Over.mk p))) n.unop.len) ⋙
          NEFinSet.image (restrictPts p x.down)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (realizationLeg_comp_ranUntlMap p n j) S) x

section ProperRanUntl

variable [IsProper p]

/-- The projections `X^{m+1} → X` as points of `Maps_B(X^{m+1}, X)`. -/
def powProj (m : ℕ) (k : Fin (m + 1)) :
    ULift.{u + 1} (((properPowFunctor p).obj ⟨m⟩).obj ⟶ Over.mk p) :=
  ULift.up (fibrePowProj p m k)

/-- The canonical object `(X^{k+1}, i ↦ {pr_l | b l ∈ A_i})` over a chain `A` of
`Ran^untl(S)`, for `b` the enumeration of the last set of `A`. -/
def canonObj (n : SimplexCategoryᵒᵖ) {S : AffineOver B}
    (A : ComposableArrows (NEFinSet ((pointsOver p).obj (op S))) n.unop.len) :
    CostructuredArrow uliftYoneda.{u + 1}
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n) :=
  CostructuredArrow.mk (Y := (properPowFunctor p).obj ⟨(A.obj (Fin.last _)).enum.1⟩)
    (uliftYonedaEquiv.symm (indexChain A (powProj p _)))

/-- The canonical `S`-point `(b l)_l` of `X^{k+1}` over a chain `A` of `Ran^untl(S)`. -/
def canonPt (n : SimplexCategoryᵒᵖ) {S : AffineOver B}
    (A : ComposableArrows (NEFinSet ((pointsOver p).obj (op S))) n.unop.len) :
    ((properPoints B).obj (canonObj p n A).left).obj (op S) :=
  ULift.up (fibrePowLift p _ fun k => ofPointsOver p ((A.obj (Fin.last _)).enum.2 k).1)

theorem restrictPts_canonPt (n : SimplexCategoryᵒᵖ) {S : AffineOver B}
    (A : ComposableArrows (NEFinSet ((pointsOver p).obj (op S))) n.unop.len)
    (k : Fin ((A.obj (Fin.last _)).enum.1 + 1)) :
    restrictPts p (canonPt p n A).down (powProj p _ k) = ((A.obj (Fin.last _)).enum.2 k).1 :=
  Subtype.ext (congrArg (fun f => Over.Hom.left f) (fibrePowLift_proj p _ _ k))

theorem ranUntlMap_canon (n : SimplexCategoryᵒᵖ) {S : AffineOver B}
    (A : ComposableArrows (NEFinSet ((pointsOver p).obj (op S))) n.unop.len) :
    ((ranUntlMap p).app n).app (op S) ((realizationLeg (canonObj p n A)).app (op S)
      (canonPt p n A)) = ULift.up A := by
  rw [ranUntlMap_leg]
  refine ULift.ext _ _ ?_
  have h : (uliftYonedaEquiv (canonObj p n A).hom : ComposableArrows (NEFinSet (ULift.{u + 1}
      ((canonObj p n A).left.obj ⟶ Over.mk p))) n.unop.len) = indexChain A (powProj p _) :=
    Equiv.apply_symm_apply _ _
  change (uliftYonedaEquiv (canonObj p n A).hom : ComposableArrows (NEFinSet (ULift.{u + 1}
      ((canonObj p n A).left.obj ⟶ Over.mk p))) n.unop.len) ⋙ _ = A
  rw [h]
  exact (indexChain_comp_image A _ _).trans (indexChain_enum A _ (restrictPts_canonPt p n A))

theorem realizationLeg_eq_canon (n : SimplexCategoryᵒᵖ)
    (j : CostructuredArrow uliftYoneda.{u + 1}
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n))
    {S : AffineOver B} (x : ((properPoints B).obj j.left).obj (op S)) :
    (realizationLeg j).app (op S) x = (realizationLeg (canonObj p n ((uliftYonedaEquiv j.hom :
      ComposableArrows (NEFinSet (ULift.{u + 1} (j.left.obj ⟶ Over.mk p))) n.unop.len) ⋙
        NEFinSet.image (restrictPts p x.down)))).app (op S) (canonPt p n _) := by
  let c : ComposableArrows (NEFinSet (ULift.{u + 1} (j.left.obj ⟶ Over.mk p))) n.unop.len :=
    uliftYonedaEquiv j.hom
  let A := c ⋙ NEFinSet.image (restrictPts p x.down)
  let E := c.obj (Fin.last _)
  let m := E.enum.1
  let e : Fin (m + 1) → ULift.{u + 1} (j.left.obj ⟶ Over.mk p) := fun k => (E.enum.2 k).1
  let g : j.left ⟶ (properPowFunctor p).obj ⟨m⟩ :=
    ObjectProperty.homMk (fibrePowLift p m fun k => (e k).down)
  let C : (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n).obj
      (op ((properPowFunctor p).obj ⟨m⟩)) :=
    indexChain c (powProj p m)
  have hgC :
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n).map g.op C = c := by
    change indexChain c (powProj p m) ⋙ NEFinSet.image _ = c
    exact (indexChain_comp_image c _ _).trans
      (indexChain_enum c _ fun k => ULift.ext _ _ (fibrePowLift_proj p m _ k))
  let j₁ : CostructuredArrow uliftYoneda.{u + 1}
      (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n) :=
    CostructuredArrow.mk (uliftYonedaEquiv.symm C)
  let f₁ : j ⟶ j₁ := CostructuredArrow.homMk g ((uliftYonedaEquiv_symm_map g.op C).symm.trans
    ((congrArg _ hgC).trans (Equiv.symm_apply_apply _ _)))
  let EA := A.obj (Fin.last _)
  let σ : Fin (m + 1) → Fin (EA.enum.1 + 1) := fun k =>
    EA.enum.2.symm ⟨restrictPts p x.down (e k), ⟨e k, (E.enum.2 k).2, rfl⟩⟩
  have hσ : ∀ k, (EA.enum.2 (σ k)).1 = restrictPts p x.down (e k) := fun k =>
    congrArg Subtype.val (EA.enum.2.apply_symm_apply _)
  let δ : (properPowFunctor p).obj ⟨EA.enum.1⟩ ⟶ (properPowFunctor p).obj ⟨m⟩ :=
    ObjectProperty.homMk (fibrePowLift p m fun k => fibrePowProj p _ (σ k))
  have hδC : (((PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p)).obj n).map δ.op C =
      indexChain A (powProj p _) := by
    change indexChain c (powProj p m) ⋙ NEFinSet.image _ = _
    refine (indexChain_comp_image c _ _).trans ?_
    refine Eq.trans ?_ (indexChain_reindex c (restrictPts p x.down) (powProj p _) σ hσ)
    exact congrArg (indexChain c) (funext fun k => ULift.ext _ _ (fibrePowLift_proj p m _ k))
  let f₂ : canonObj p n A ⟶ j₁ := CostructuredArrow.homMk δ
    ((uliftYonedaEquiv_symm_map δ.op C).symm.trans (congrArg _ hδC))
  have hpt : ((properPoints B).map g).app (op S) x =
      ((properPoints B).map δ).app (op S) (canonPt p n A) := by
    refine ULift.ext _ _ (fibrePow_hom_ext p m _ _ fun k => ?_)
    change (x.down ≫ fibrePowLift p m _) ≫ fibrePowProj p m k =
      (fibrePowLift p _ _ ≫ fibrePowLift p m _) ≫ fibrePowProj p m k
    exact ((Category.assoc _ _ _).trans (congrArg (x.down ≫ ·) (fibrePowLift_proj p m _ k))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibrePowLift_proj p m _ k)).trans
        ((fibrePowLift_proj p _ _ (σ k)).trans
          (Over.OverMorphism.ext (congrArg Subtype.val (hσ k)))))).symm
  exact (realizationLeg_app_eq f₁ (op S) x).trans
    ((congrArg _ hpt).trans (realizationLeg_app_eq f₂ (op S) _).symm)

theorem ranUntlMap_app_bijective (n : SimplexCategoryᵒᵖ) (S : AffineOver B) :
    Function.Bijective (((ranUntlMap p).app n).app (op S)) := by
  refine ⟨fun y₁ y₂ h => ?_, fun A => ⟨_, ranUntlMap_canon p n A.down⟩⟩
  obtain ⟨j₁, x₁, rfl⟩ := exists_realizationLeg _ (op S) y₁
  obtain ⟨j₂, x₂, rfl⟩ := exists_realizationLeg _ (op S) y₂
  rw [ranUntlMap_leg, ranUntlMap_leg] at h
  rw [realizationLeg_eq_canon p n j₁ x₁, realizationLeg_eq_canon p n j₂ x₂]
  exact congrArg (fun A => (realizationLeg (canonObj p n A)).app (op S) (canonPt p n A))
    (ULift.up_inj.1 h)

end ProperRanUntl

/-- For `X` proper over `B`, `Mor_•(Ran^untl)` is (C.13) of the nerve of `Ran^untl`
restricted to `Sch^proper_B`. -/
def ranUntlIso {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] :
    (PseudoProperCatPrestack.toSimplicial B).obj (ranUntlProper p) ⋙
      PseudoProperPrestack.realization B ≅
        morPrestack B (ranUntl p) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1} :=
  have : ∀ n S, IsIso (((ranUntlMap p).app n).app S) := fun n S =>
    (isIso_iff_bijective _).2 (ranUntlMap_app_bijective p n S.unop)
  have : ∀ n, IsIso ((ranUntlMap p).app n) := fun _ => NatIso.isIso_of_isIso_app _
  have : IsIso (ranUntlMap p) := NatIso.isIso_of_isIso_app _
  asIso (ranUntlMap p)

/-- Example C.4.4 for the categorical prestack: for `X` proper over `B`, `Ran^untl` is
pseudo-proper. -/
theorem isPseudoProperCategorical_ranUntl {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] :
    IsPseudoProperCategorical B (ranUntl p) :=
  ⟨ranUntlProper p, ⟨ranUntlIso p⟩⟩

end RanUntlExample

section SheavesOnPseudoProper

/-- The nerve of `C`, its sets lifted to the next universe, is the nerve of `C` lifted. -/
def nerveAsSmallIso : nerveFunctor.{u, u} ⋙
    (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1} ≅
      Cat.asSmallFunctor.{u + 1, u, u} ⋙ nerveFunctor.{u + 1, u + 1} :=
  NatIso.ofComponents (fun C => NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom fun c => (c.down : ComposableArrows C _) ⋙ AsSmall.up
      inv := TypeCat.ofHom fun c => ULift.up (c ⋙ AsSmall.down)
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl) fun _ => rfl

variable {B : Scheme.{u}}

/-- If `M` exhibits the categorical prestack `Y` as pseudo-proper, (C.12) of `M` is `Y`. -/
def realizationIso {M : PseudoProperCatPrestack B} {Y : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u}}
    (e : (PseudoProperCatPrestack.toSimplicial B).obj M ⋙ PseudoProperPrestack.realization B ≅
      morPrestack B Y ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1}) :
    (PseudoProperCatPrestack.realization B).obj M ≅ Y ⋙ Cat.asSmallFunctor.{u + 1} :=
  Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso e ≪≫ Functor.isoWhiskerLeft Y nerveAsSmallIso)
    SSet.hoFunctor ≪≫
    Functor.isoWhiskerLeft (Y ⋙ Cat.asSmallFunctor.{u + 1}) nerveFunctorCompHoFunctorIso

variable (D : (AffineOver B)ᵒᵖ ⥤ Cat.{v₂, u₂})

/-- `D-mod` of a scheme `Z` proper over `B`, as an object of `CatPreStk^{ps-proper}`, is `D-mod` of
the prestack `S ↦ Maps_B(S, Z)`. -/
theorem dmodPseudoProper_discreteProper (Z : ProperScheme B) :
    Nonempty ((dmodPseudoProper D).obj (op (discreteProper Z)) ≌
      DMod D ((properPoints B).obj Z ⋙ typeToCat)) :=
  ⟨Cat.equivOfIso ((dmodFunctor D).mapIso (realizationDiscreteIso Z).op.symm)⟩

/-- An affine scheme `S` over `B` with `S → B` proper, as an object of `Sch^proper_B`. -/
abbrev properOfAffine (S : AffineOver B) (hS : IsProper S.hom) : ProperScheme B :=
  ⟨Over.mk S.hom, hS⟩

/-- `S` represents the prestack `T ↦ Maps_B(T, S)`. -/
def properPointsRepresentableBy (S : AffineOver B) (hS : IsProper S.hom) :
    ((properPoints B).obj (properOfAffine S hS)).RepresentableBy S where
  homEquiv := ((Functor.FullyFaithful.ofFullyFaithful
    (CostructuredArrow.pre forgetToScheme (𝟭 _) B)).homEquiv).trans Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

/-- If `S` is affine and `S → B` is proper, `D-mod` of `S` as an object of `CatPreStk^{ps-proper}`
is the given `D-mod(S)`. -/
theorem dmodPseudoProper_affine (S : AffineOver B) (hS : IsProper S.hom) :
    Nonempty ((dmodPseudoProper D).obj (op (discreteProper (properOfAffine S hS))) ≌
      D.obj (op S)) := by
  obtain ⟨e⟩ := dmodPseudoProper_discreteProper D (properOfAffine S hS)
  obtain ⟨e'⟩ := dmod_representable D (properPointsRepresentableBy S hS)
  exact ⟨e.trans e'⟩

/-- For `X` proper over `B`, `D-mod` of the pseudo-proper categorical prestack `Ran^untl` is
`D-mod(Ran^untl)`. -/
theorem dmodPseudoProper_ranUntl {X : Scheme.{u}} (p : X ⟶ B) [IsProper p] :
    Nonempty ((dmodPseudoProper D).obj (op (ranUntlProper p)) ≌
      DMod D (ranUntl p ⋙ Cat.asSmallFunctor.{u + 1})) :=
  ⟨Cat.equivOfIso ((dmodFunctor D).mapIso (realizationIso (ranUntlIso p)).op.symm)⟩

variable [∀ S : (AffineOver B)ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : (AffineOver B)ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- Crystals of categories on a scheme `Z` proper over `B`, as an object of `CatPreStk^{ps-proper}`,
are those on the prestack `S ↦ Maps_B(S, Z)`. -/
theorem crystCatPseudoProper_discreteProper (Z : ProperScheme B) :
    Nonempty ((crystCatPseudoProper D).obj (op (discreteProper Z)) ≌
      CrystalOfCategories D ((properPoints B).obj Z ⋙ typeToCat)) :=
  ⟨Cat.equivOfIso ((crystCatFunctor D).mapIso (realizationDiscreteIso Z).op.symm)⟩

/-- For `X` proper over `B`, crystals of categories on the pseudo-proper categorical prestack
`Ran^untl` are those on `Ran^untl`. -/
theorem crystCatPseudoProper_ranUntl {X : Scheme.{u}} (p : X ⟶ B) [IsProper p] :
    Nonempty ((crystCatPseudoProper D).obj (op (ranUntlProper p)) ≌
      CrystalOfCategories D (ranUntl p ⋙ Cat.asSmallFunctor.{u + 1})) :=
  ⟨Cat.equivOfIso ((crystCatFunctor D).mapIso (realizationIso (ranUntlIso p)).op.symm)⟩

end SheavesOnPseudoProper

/-- If `Y` is pseudo-proper, each `Mor_n(Y)` is a pseudo-proper prestack. -/
theorem IsPseudoProperCategorical.isPseudoProper_mor {B : Scheme.{u}}
    {Y : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u}} (h : IsPseudoProperCategorical B Y)
    (n : SimplexCategoryᵒᵖ) : IsPseudoProper B ((morPrestack B Y).obj n) := by
  obtain ⟨M, ⟨e⟩⟩ := h
  exact ⟨((PseudoProperCatPrestack.toSimplicial B).obj M).obj n, ⟨e.app n⟩⟩

/-- If `Y₁(S)` is empty, so is `Y_{2,f/}(S)`. -/
theorem isEmpty_slice_obj {𝒜 : Type u'} [Category.{v} 𝒜] {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{w, w}}
    (f : Y₁ ⟶ Y₂) (S : 𝒜ᵒᵖ) (h : IsEmpty (Y₁.obj S)) : IsEmpty ((slice f).obj S) :=
  ⟨fun x => h.false (((slice.proj f).app S).toFunctor.obj x)⟩

/-- A point of `Y_{2,f/}` carries an arrow out of `f(y₁)`. -/
theorem slice_condition {𝒜 : Type u'} [Category.{v} 𝒜] {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{w, w}}
    (f : Y₁ ⟶ Y₂) (S : 𝒜ᵒᵖ) (x : (slice f).obj S) :
    ((slice.proj f ≫ f).app S).toFunctor.obj x =
      (((pullback.snd _ _ : slice f ⟶ Y₂ ⋙ arrowCat).app S).toFunctor.obj x).left :=
  congrArg (fun φ => (φ.app S).toFunctor.obj x) (pullback.condition (f := f)
    (g := Functor.whiskerLeft Y₂ ({ app C := (Arrow.leftFunc (C := C)).toCatHom } :
      arrowCat ⟶ 𝟭 _) ≫ Y₂.rightUnitor.hom))

/-- For `f : pt → [False ≤ True]` picking `True`, no point of `Y_{2,f/}` lies over `False`: the
slice is under `f`, not over it. -/
theorem slice_tgt_ne_false {𝒜 : Type u'} [Category.{v} 𝒜] (S : 𝒜ᵒᵖ)
    (t : (Functor.const 𝒜ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})) ⟶
      slice ((Functor.const 𝒜ᵒᵖ).map (Functor.fromPUnit.{0} True).toCatHom :
        (Functor.const 𝒜ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})) ⟶
          (Functor.const 𝒜ᵒᵖ).obj (Cat.of Prop))) :
    ((t ≫ slice.tgt _).app S).toFunctor.obj ⟨⟨⟩⟩ ≠ False := by
  intro h
  have hl := slice_condition _ S ((t.app S).toFunctor.obj ⟨⟨⟩⟩)
  exact cast h (leOfHom (X := Prop) (((pullback.snd _ _ : slice _ ⟶ _).app S).toFunctor.obj
    ((t.app S).toFunctor.obj ⟨⟨⟩⟩)).hom (cast hl trivial))

/-- For constant `f = F : C₁ → C₂`, every triple `(c₁, c₂, a : F(c₁) → c₂)` is a point of
`Y_{2,f/}(S)` with `pr_f = c₁` and `f̃ = c₂`. -/
theorem exists_slice_obj_const {𝒜 : Type u'} [Category.{v} 𝒜] {C₁ C₂ : Cat.{w, w}}
    (F : C₁ ⟶ C₂) (c₁ : C₁) (c₂ : C₂) (a : F.toFunctor.obj c₁ ⟶ c₂) (S : 𝒜ᵒᵖ) :
    ∃ x : (slice ((Functor.const 𝒜ᵒᵖ).map F)).obj S,
      ((slice.proj _).app S).toFunctor.obj x = c₁ ∧ ((slice.tgt _).app S).toFunctor.obj x = c₂ := by
  let t₁ : (Functor.const 𝒜ᵒᵖ).obj (Cat.of (Discrete PUnit.{w + 1})) ⟶
      (Functor.const 𝒜ᵒᵖ).obj C₁ := (Functor.const _).map (Functor.fromPUnit c₁).toCatHom
  let t₂ : (Functor.const 𝒜ᵒᵖ).obj (Cat.of (Discrete PUnit.{w + 1})) ⟶
      (Functor.const 𝒜ᵒᵖ).obj C₂ ⋙ arrowCat :=
    { app _ := (Functor.fromPUnit (Arrow.mk a)).toCatHom
      naturality _ _ _ := rfl }
  have hw : t₁ ≫ (Functor.const 𝒜ᵒᵖ).map F = t₂ ≫ Functor.whiskerLeft _
      ({ app C := (Arrow.leftFunc (C := C)).toCatHom } : arrowCat ⟶ 𝟭 _) ≫
        ((Functor.const 𝒜ᵒᵖ).obj C₂).rightUnitor.hom := by
    refine NatTrans.ext (funext fun _ => Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl)
      fun X Y f => ?_))
    change F.toFunctor.map (𝟙 c₁) = eqToHom rfl ≫ 𝟙 (F.toFunctor.obj c₁) ≫ eqToHom rfl
    simp only [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id]
  refine ⟨((pullback.lift t₁ t₂ hw).app S).toFunctor.obj ⟨⟨⟩⟩,
    congrArg (fun φ => (φ.app S).toFunctor.obj ⟨⟨⟩⟩) (pullback.lift_fst t₁ t₂ hw), ?_⟩
  have h : pullback.lift t₁ t₂ hw ≫ slice.tgt ((Functor.const 𝒜ᵒᵖ).map F) =
      t₂ ≫ Functor.whiskerLeft _
        ({ app C := (Arrow.rightFunc (C := C)).toCatHom } : arrowCat ⟶ 𝟭 _) ≫
          ((Functor.const 𝒜ᵒᵖ).obj C₂).rightUnitor.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd t₁ t₂ hw))
  exact congrArg (fun φ => (φ.app S).toFunctor.obj ⟨⟨⟩⟩) h

/-- A constant simplicial object is a groupoid object. -/
theorem isGroupoidObject_const {C : Type u'} [Category.{v} C] (X : C) :
    SimplicialObject.IsGroupoidObject ((Functor.const SimplexCategoryᵒᵖ).obj X) := by
  unfold SimplicialObject.IsGroupoidObject
  intros
  exact IsPullback.id_horiz (𝟙 X)

open Simplicial in
/-- `Δ¹` (the nerve of `[1]`) is not a groupoid object: `0 → 1`, `0 → 0` do not span a 2-simplex. -/
theorem not_isGroupoidObject_stdSimplex_one :
    ¬ SimplicialObject.IsGroupoidObject (yoneda.obj ⦋1⦌ : SimplexCategoryᵒᵖ ⥤ Type) := by
  intro h
  have hp := h (n := 2) (k := 1) (l := 1) (SimplexCategory.δ 2) (SimplexCategory.δ 1) 0 0
    inferInstance inferInstance
    (by ext x; fin_cases x <;> simp only [Set.mem_union, Set.mem_range, Set.mem_univ] <;> decide)
    (by ext x; fin_cases x <;> simp only [Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff] <;> decide) (by decide)
  obtain ⟨z, hz₁, hz₂⟩ :=
    Types.exists_of_isPullback hp (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) rfl
  have e₁ : z.toOrderHom 1 = 1 := congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom 1) hz₁
  have e₂ : z.toOrderHom 2 = 0 := congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom 1) hz₂
  have hm := z.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- A strict section of a discrete `W` over `X`, from a map `π : X → W`. -/
def discreteLaxSection {𝒜 : Type u'} [Category.{v} 𝒜] {X : 𝒜ᵒᵖ ⥤ Cat.{v, v}}
    {W : 𝒜ᵒᵖ ⥤ Type v} (π : X ⟶ W ⋙ typeToCat) :
    LaxSection (Grothendieck.forget X ⋙ W ⋙ typeToCat) where
  obj j := (π.app j.base).toFunctor.obj j.fiber
  map {j j'} φ := eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (π.naturality φ.base)) j.fiber).symm ≫ (π.app j'.base).toFunctor.map φ.fiber
  map_id _ := discrete_hom_eq _ _
  map_comp _ _ := discrete_hom_eq _ _

/-- `discreteLaxSection π` as a map of prestacks `X → W`. -/
def discreteSection {𝒜 : Type u'} [Category.{v} 𝒜] {X : 𝒜ᵒᵖ ⥤ Cat.{v, v}}
    {W : 𝒜ᵒᵖ ⥤ Type v} (π : X ⟶ W ⋙ typeToCat) : DMod (W ⋙ typeToCat) X :=
  ⟨discreteLaxSection π, fun _ _ φ _ => ⟨⟨Discrete.eqToHom
    (Discrete.eq_of_hom ((discreteLaxSection π).map φ)).symm,
    discrete_hom_eq _ _, discrete_hom_eq _ _⟩⟩⟩

/-- `Maps(X, Spec T)(T)` has the tautological point `S × X → S = T`. -/
theorem mappingPrestack_yoneda_nonempty {𝒜 : Type u'} [Category.{v} 𝒜]
    (X : 𝒜ᵒᵖ ⥤ Cat.{v, v}) (S : 𝒜) :
    Nonempty ((mappingPrestack X (yoneda.obj S ⋙ typeToCat)).obj (op S)) :=
  ⟨discreteSection (CartesianMonoidalCategory.fst (yoneda.obj S ⋙ typeToCat) X)⟩

/-- `Bun_G(X)` for `pt/G := X` discrete has the projection point `S × X → X`. -/
theorem bunG_self_nonempty (B : Scheme.{u}) (X : (AffineOver B)ᵒᵖ ⥤ Type u)
    (S : (AffineOver B)ᵒᵖ) : Nonempty ((bunG B (X ⋙ typeToCat) (X ⋙ typeToCat)).obj S) :=
  ⟨discreteSection (CartesianMonoidalCategory.snd _ _)⟩

/-- Degenerate: `Maps(∅, Y)(S)` is a single point (the empty strict section). -/
theorem mappingPrestack_empty {𝒜 : Type u'} [Category.{v} 𝒜] (Y : 𝒜ᵒᵖ ⥤ Cat.{w, w})
    (S : 𝒜ᵒᵖ) :
    Nonempty (Unique ((mappingPrestack ((Functor.const 𝒜ᵒᵖ).obj
      (Cat.of (Discrete PEmpty.{v + 1}))) Y).obj S)) := by
  let X := (Functor.const 𝒜ᵒᵖ).obj (Cat.of (Discrete PEmpty.{v + 1}))
  have hT : IsEmpty (Grothendieck ((yoneda.obj S.unop ⋙ typeToCat) ⊗ X)) :=
    ⟨fun j => (((CartesianMonoidalCategory.snd _ X).app j.base).toFunctor.obj j.fiber).as.elim⟩
  let s : DMod Y ((yoneda.obj S.unop ⋙ typeToCat) ⊗ X) :=
    ⟨{ obj j := hT.elim j
       map {j} := hT.elim j
       map_id j := hT.elim j
       map_comp {j} := hT.elim j }, by intro j; exact hT.elim j⟩
  exact ⟨{ default := s
           uniq t := ObjectProperty.FullSubcategory.ext
             (LaxSection.ext_of_heq (funext fun j => hT.elim j) fun j => hT.elim j) }⟩

end AlgebraicGeometry.Prestack

end
