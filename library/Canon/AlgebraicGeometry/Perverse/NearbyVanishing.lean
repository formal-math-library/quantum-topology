import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Canon.AlgebraicGeometry.Perverse.Recollement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Nilpotent.Basic

universe w v u u' v'

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace TopCat

set_option linter.checkUnivs false in
structure PullPushFormalism where
  D : TopCat.{0} → Type w
  [category : ∀ X, Category.{v} (D X)]
  pull {X Y : TopCat.{0}} (f : X ⟶ Y) : D Y ⥤ D X
  push {X Y : TopCat.{0}} (f : X ⟶ Y) : D X ⥤ D Y
  adj {X Y : TopCat.{0}} (f : X ⟶ Y) : pull f ⊣ push f
  pullId (X : TopCat.{0}) : pull (𝟙 X) ≅ 𝟭 (D X)
  pullComp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f

attribute [instance] PullPushFormalism.category

structure DeckCover (X : TopCat.{0}) where
  space : TopCat.{0}
  proj : space ⟶ X
  deck : space ⟶ space
  deck_proj : deck ≫ proj = proj

variable {X : TopCat.{0}} (f : C(X, ℂ))

def zeroFibre : TopCat.{0} := of {x : X // f x = 0}

def zeroFibreι : zeroFibre f ⟶ X := ofHom ⟨Subtype.val, continuous_subtype_val⟩

def expCover : TopCat.{0} := of {p : X × ℂ // f p.1 = Complex.exp (2 * Real.pi * Complex.I * p.2)}

def expDeckCover : DeckCover X where
  space := expCover f
  proj := ofHom ⟨fun p => p.1.1, by fun_prop⟩
  deck := ofHom ⟨fun p => ⟨(p.1.1, p.1.2 + 1), p.2.trans (by
    dsimp only; rw [mul_add, mul_one]; exact (Complex.exp_periodic _).symm)⟩, by fun_prop⟩
  deck_proj := rfl

namespace PullPushFormalism

variable (F : PullPushFormalism.{w, v})

def nearbyCyclesAlong (c : DeckCover X) : F.D X ⥤ F.D (zeroFibre f) :=
  (F.pull c.proj ⋙ F.push c.proj) ⋙ F.pull (zeroFibreι f)

def nearbyCycles : F.D X ⥤ F.D (zeroFibre f) := F.nearbyCyclesAlong f (expDeckCover f)

def specializationMap : F.pull (zeroFibreι f) ⟶ F.nearbyCycles f :=
  Functor.whiskerRight (F.adj _).unit (F.pull (zeroFibreι f))

def deckAction {Y : TopCat.{0}} (c : DeckCover Y) :
    F.pull c.proj ⋙ F.push c.proj ⟶ F.pull c.proj ⋙ F.push c.proj :=
  Functor.whiskerLeft (F.pull c.proj ⋙ F.push c.proj) (F.adj c.proj).unit ≫
    Functor.whiskerLeft (F.pull c.proj ⋙ F.push c.proj) (Functor.whiskerRight
      (eqToHom (congrArg F.pull c.deck_proj.symm) ≫ (F.pullComp c.deck c.proj).hom)
        (F.push c.proj)) ≫
    Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerLeft (F.pull c.proj)
      (F.adj c.proj).counit) (F.pull c.deck)) (F.push c.proj) ≫
    Functor.whiskerRight ((F.pullComp c.deck c.proj).inv ≫
      eqToHom (congrArg F.pull c.deck_proj)) (F.push c.proj)

def monodromy : F.nearbyCycles f ⟶ F.nearbyCycles f :=
  Functor.whiskerRight (F.deckAction _) (F.pull (zeroFibreι f))

variable [∀ X, Preadditive (F.D X)] [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]

structure VanishingCycles where
  functor : F.D X ⥤ F.D (zeroFibre f)
  can : F.nearbyCycles f ⟶ functor ⋙ shiftFunctor _ (1 : ℤ)
  δ : functor ⋙ shiftFunctor _ (1 : ℤ) ⟶ F.pull (zeroFibreι f) ⋙ shiftFunctor _ (1 : ℤ)
  distinguished (K : F.D X) :
    Triangle.mk ((F.specializationMap f).app K) (can.app K) (δ.app K) ∈ distTriang _
  monodromy : functor ⟶ functor
  can_monodromy (K : F.D X) :
    can.app K ≫ (monodromy.app K)⟦(1 : ℤ)⟧' = (F.monodromy f).app K ≫ can.app K
  monodromy_δ (K : F.D X) : (monodromy.app K)⟦(1 : ℤ)⟧' ≫ δ.app K = δ.app K

end PullPushFormalism

end TopCat

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {A : C}

def unipotentKernelChain (T : End A) : ℕ →o Subobject A where
  toFun N := kernelSubobject ((T - 1) ^ N)
  monotone' := monotone_nat_of_le_succ fun N => by
    show kernelSubobject ((T - 1) ^ N) ≤ kernelSubobject ((T - 1) ^ (N + 1))
    rw [pow_succ']
    exact kernelSubobject_comp_le _ _

open Classical in
def unipotentPart (T : End A) [IsNoetherianObject A] : Subobject A :=
  unipotentKernelChain T
    (Nat.find (monotone_chain_condition_of_isNoetherianObject (unipotentKernelChain T)))

end CategoryTheory

namespace TopCat.PullPushFormalism

variable (F : PullPushFormalism.{w, v}) {X : TopCat.{0}} (f : C(X, ℂ))
  [∀ X, Preadditive (F.D X)] [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]
  {H : Type u'} [Category.{v'} H] [Abelian H] (ι : H ⥤ F.D (zeroFibre f))

def unipotentNearbyCycles (hι : ι.FullyFaithful) (K : F.D X) (P : H) [IsNoetherianObject P]
    (e : ι.obj P ≅ ((F.nearbyCycles f).obj K)⟦(-1 : ℤ)⟧) : Subobject P :=
  unipotentPart (hι.preimage (e.hom ≫ ((F.monodromy f).app K)⟦(-1 : ℤ)⟧' ≫ e.inv))

def unipotentVanishingCycles (hι : ι.FullyFaithful) (V : F.VanishingCycles f) (K : F.D X)
    (P : H) [IsNoetherianObject P] (e : ι.obj P ≅ V.functor.obj K) : Subobject P :=
  unipotentPart (hι.preimage (e.hom ≫ V.monodromy.app K ≫ e.inv))

end TopCat.PullPushFormalism

def Module.End.jordanShift (R : Type u) [CommRing R] (n : ℕ) : Module.End R (Fin n → R) where
  toFun v i := if h : (i : ℕ) + 1 < n then v ⟨i + 1, h⟩ else 0
  map_add' v w := by ext i; simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
  map_smul' c v := by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;>
    simp only [smul_eq_mul, mul_zero]

def Representation.jordanBlockSheaf (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Representation ℚ_[ℓ] (Multiplicative ℤ) (Fin n → ℚ_[ℓ]) :=
  (Units.coeHom _).comp (zpowersHom _ (IsNilpotent.isUnit_one_add
    (r := Module.End.jordanShift ℚ_[ℓ] n) ⟨n, by
      have key : ∀ k (v : Fin n → ℚ_[ℓ]) (i : Fin n), (Module.End.jordanShift ℚ_[ℓ] n ^ k) v i =
          if h : (i : ℕ) + k < n then v ⟨i + k, h⟩ else 0 := by
        intro k
        induction k with
        | zero =>
          intro v i
          simp only [pow_zero, Module.End.one_apply, add_zero, Fin.is_lt, ↓reduceDIte, Fin.eta]
        | succ k ih =>
          intro v i
          rw [pow_succ, Module.End.mul_apply, ih]
          simp only [Module.End.jordanShift, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> first | rfl | omega
      exact LinearMap.ext fun v => funext fun i => by rw [key, dif_neg (by omega)]; rfl⟩).unit)
