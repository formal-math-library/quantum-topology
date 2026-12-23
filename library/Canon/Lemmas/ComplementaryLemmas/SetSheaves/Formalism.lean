import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.Lemmas.ComplementaryLemmas.SetSheaves.Families
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The sheaf formalism of sets

Sheaves on sets with values in a monoidal category with shifts and coproducts form a formalism with
inverse images and direct images with compact supports.
-/

open CategoryTheory Limits MonoidalCategory

universe w v u

noncomputable section

namespace ComplementaryLemmas.SetSheaves

section Shift

variable {X : Type v} {V : Type w} [Category.{u} V]

theorem eqToHom_stalk {K L : X → V} (h : K = L) (x : X) :
    (eqToHom h : K ⟶ L) x = eqToHom (congrFun h x) := by
  subst h
  rfl

variable (X V) [HasShift V ℤ]

/-- The shift of families, stalk by stalk. -/
def shiftCore : ShiftMkCore (X → V) ℤ where
  F n := Functor.pi fun _ ↦ shiftFunctor V n
  zero := NatIso.ofComponents (fun K ↦ Pi.isoMk fun x ↦ (shiftFunctorZero V ℤ).app (K x))
    fun φ ↦ funext fun x ↦ (shiftFunctorZero V ℤ).hom.naturality (φ x)
  add m n := NatIso.ofComponents (fun K ↦ Pi.isoMk fun x ↦ (shiftFunctorAdd V m n).app (K x))
    fun φ ↦ funext fun x ↦ (shiftFunctorAdd V m n).hom.naturality (φ x)
  assoc_hom_app a b c K := funext fun x ↦ by
    refine (shiftFunctorAdd_assoc_hom_app a b c (K x)).trans ?_
    simp only [Pi.comp_apply, eqToHom_stalk, shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app,
      eqToIso.hom, eqToHom_app, Category.assoc]
    rfl
  zero_add_hom_app n K := funext fun x ↦ by
    rw [Pi.comp_apply, eqToHom_stalk]
    exact shiftFunctorAdd_zero_add_hom_app n (K x)
  add_zero_hom_app n K := funext fun x ↦ by
    rw [Pi.comp_apply, eqToHom_stalk]
    exact shiftFunctorAdd_add_zero_hom_app n (K x)

/-- Families of objects are shifted stalk by stalk. -/
@[instance_reducible]
def familyShift : HasShift (X → V) ℤ := hasShiftMk _ _ (shiftCore X V)

end Shift

attribute [local instance] familyShift

section PushShift

variable {V : Type w} [Category.{u} V] [HasShift V ℤ] [HasCoproducts.{v} V]

/-- The shift commutes with coproducts over the fibres, as it is an equivalence. -/
def pushShiftIso {X Y : Type v} (f : X → Y) (n : ℤ) (K : X → V) :
    (push f).obj (K⟦n⟧) ≅ ((push f).obj K)⟦n⟧ :=
  Pi.isoMk fun y ↦ (PreservesCoproduct.iso (shiftFunctor V n) fun x : {x // f x = y} ↦ K x).symm

/-- The shift of a direct image is the identity on the stalks `K_x[n]`. -/
@[reassoc (attr := simp)]
theorem inc_pushShiftIso {X Y : Type v} (f : X → Y) (n : ℤ) (K : X → V) (x : X) :
    inc f (K⟦n⟧) x ≫ (pushShiftIso f n K).hom (f x) =
      (shiftFunctor V n).map (inc f K x) :=
  ι_comp_sigmaComparison (shiftFunctor V n) (fun x' : {x' // f x' = f x} ↦ K x') ⟨x, rfl⟩

/-- `f_!` commutes with the shift. -/
def pushShift {X Y : Type v} (f : X → Y) (n : ℤ) :
    shiftFunctor (X → V) n ⋙ push f ≅ push f ⋙ shiftFunctor (Y → V) n :=
  NatIso.ofComponents (fun K ↦ pushShiftIso f n K) fun {K K'} φ ↦ push_hom_ext fun x ↦ by
    refine (inc_map_assoc f ((shiftFunctor (X → V) n).map φ) x _).trans ?_
    refine (congrArg ((shiftFunctor V n).map (φ x) ≫ ·) (inc_pushShiftIso f n K' x)).trans ?_
    refine Eq.trans ?_ (inc_pushShiftIso_assoc f n K x _).symm
    refine ((shiftFunctor V n).map_comp _ _).symm.trans ?_
    refine (congrArg (shiftFunctor V n).map (inc_map f φ x)).symm.trans ?_
    exact (shiftFunctor V n).map_comp _ _

end PushShift

variable (V : Type w) [SmallCategory V] [MonoidalCategory V] [HasShift V ℤ] [HasCoproducts.{v} V]
  [∀ (J : Type v) (B : V), PreservesColimitsOfShape (Discrete J) (tensorLeft B)]
  [∀ (J : Type v) (B : V), PreservesColimitsOfShape (Discrete J) (tensorRight B)]

/-- Sheaves on sets with values in `V`: reindexing of families and coproducts over the fibres. All
maps of sets are compactifiable. -/
def formalism : ShriekSheafFormalism.{max v w} (Type v) where
  D X := X → V
  pull f := pull f
  pushShriek f := push f
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId X := pushId X
  compactifiable := ⊤
  compactifiable_comp _ _ := trivial
  compactifiable_baseChange _ _ := trivial
  compactifiable_section _ _ := trivial
  pushShriekComp {_ _ _ f g} _ _ := ⟨pushComp f g⟩
  pushShriekShift {_ _ f} _ n := ⟨pushShift f n⟩
  baseChange {_ _ _ _ g' f' f g} sq _ := ⟨(baseChange (f := f) (f' := f') (g := g) (g' := g')
    (fun x ↦ ConcreteCategory.congr_hom sq.w x) fun x y h ↦
      let ⟨x', hx'⟩ := Types.exists_of_isPullback sq x y h
      ⟨x', hx', fun _ h' ↦ Types.ext_of_isPullback sq (h'.1.trans hx'.1.symm)
        (h'.2.trans hx'.2.symm)⟩).symm⟩
  projectionRight {_ _ f} _ := ⟨NatIso.ofComponents (fun K ↦ projectionIso f K.1 K.2) fun φ ↦
    projectionIso_natural f φ.1 φ.2⟩
  projectionLeft {_ _ f} _ := ⟨NatIso.ofComponents (fun K ↦ projectionLeftIso f K.1 K.2) fun φ ↦
    projectionLeftIso_natural f φ.1 φ.2⟩

end ComplementaryLemmas.SetSheaves
