import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Yoneda
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The bicategory of Cauchy complete linear categories

For a field `k`, `CategoryTheory.TwoVect k` has the Cauchy complete `k`-linear categories as
objects, the linear functors as 1-cells and all natural transformations as 2-cells; its hom
categories are `k`-linear. The completed tensor product, which makes this bicategory symmetric
monoidal, is treated in `Canon.HandleCalculus.CompletedTensor`.
-/

universe w v u u₁ v₁

namespace CategoryTheory

open Limits _root_.CategoryTheory.Bicategory Opposite

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def Bicategory.corepresentable {B : Type u} [Bicategory.{w, v} B] (x : B) :
    Pseudofunctor B Cat.{w, v} where
  toPrelaxFunctor :=
    PrelaxFunctor.mkOfHomFunctors (fun a => Cat.of (x ⟶ a)) (fun a b => postcomposingCat x a b)
  mapId a := rightUnitorNatIsoCat x a
  mapComp f g := (associatorNatIsoLeftCat x f g).symm

set_option linter.checkUnivs false in
structure CauchyCompleteLinCat (k : Type w) [Field k] where
  carrier : Type u
  [str : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [isCauchyComplete : IsCauchyComplete carrier]

namespace CauchyCompleteLinCat

attribute [instance] str preadditive linear isCauchyComplete

variable (k : Type w) [Field k]

def linearClass :
    OneCellPredicate (InducedBicategory Cat.{v, u} fun C : CauchyCompleteLinCat.{w, v, u} k =>
      Cat.of C.carrier) where
  mem {C D : CauchyCompleteLinCat.{w, v, u} k} F :=
    ∃ _ : ((Functor.equivCatHom C.carrier D.carrier).symm F.hom).Additive,
      ((Functor.equivCatHom C.carrier D.carrier).symm F.hom).Linear k
  id_mem (C : CauchyCompleteLinCat.{w, v, u} k) :=
    ⟨inferInstanceAs (𝟭 C.carrier).Additive, inferInstanceAs ((𝟭 C.carrier).Linear k)⟩
  comp_mem {C D E : CauchyCompleteLinCat.{w, v, u} k} F G := fun ⟨_, _⟩ ⟨_, _⟩ =>
    ⟨inferInstanceAs (((Functor.equivCatHom C.carrier D.carrier).symm F.hom ⋙
      (Functor.equivCatHom D.carrier E.carrier).symm G.hom).Additive),
     inferInstanceAs ((((Functor.equivCatHom C.carrier D.carrier).symm F.hom ⋙
      (Functor.equivCatHom D.carrier E.carrier).symm G.hom)).Linear k)⟩

end CauchyCompleteLinCat

set_option linter.checkUnivs false in
/-- The bicategory underlying `2Vect_k`: Cauchy complete `k`-linear categories, `k`-linear
functors between them and all natural transformations between those. A symmetric monoidal
structure on it by the completed tensor product is separate data,
`HandleCalculus.CompletedTensor.CompletedSymMonBicat k`.

See more: bdsv-modular-categories-bordism p.10
See more: bdsv-modular-categories-bordism p.10
Convention: only the 2-category, as the domain of (−)_* on bdsv p.10; the monoidal product ⊗̂ is no part of this notion but of CompletedSymMonBicat; linear functors are additive and k-linear; carriers and morphisms lie in fixed universes. -/
abbrev TwoVect (k : Type w) [Field k] :=
  PredicateSubbicategory (CauchyCompleteLinCat.linearClass.{w, v, u} k)

end CategoryTheory

namespace Bimod

open CategoryTheory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A B : Mon C} {M N : Bimod A B}

open MonoidalCategory in
def homAddSubgroup (M N : Bimod A B) : AddSubgroup (M.X ⟶ N.X) where
  carrier := {h | M.actLeft ≫ h = (A.X ◁ h) ≫ N.actLeft ∧
    M.actRight ≫ h = (h ▷ B.X) ≫ N.actRight}
  zero_mem' := ⟨by simp only [comp_zero, MonoidalPreadditive.whiskerLeft_zero, zero_comp],
    by simp only [comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]⟩
  add_mem' ha hb := ⟨by simp only [Preadditive.comp_add, ha.1, hb.1,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp],
    by simp only [Preadditive.comp_add, ha.2, hb.2, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]⟩
  neg_mem' {h} ha := by
    have hl : A.X ◁ (-h) = -(A.X ◁ h) := (tensorLeft A.X).map_neg
    have hr : (-h) ▷ B.X = -(h ▷ B.X) := (tensorRight B.X).map_neg
    exact ⟨by simp only [Preadditive.comp_neg, ha.1, hl, Preadditive.neg_comp],
      by simp only [Preadditive.comp_neg, ha.2, hr, Preadditive.neg_comp]⟩

instance homAddCommGroup : AddCommGroup (M ⟶ N) :=
  have mem (f : M ⟶ N) : f.hom ∈ homAddSubgroup M N := ⟨f.left_act_hom, f.right_act_hom⟩
  letI : Zero (M ⟶ N) := ⟨⟨0, (zero_mem (homAddSubgroup M N)).1,
    (zero_mem (homAddSubgroup M N)).2⟩⟩
  letI : Add (M ⟶ N) := ⟨fun f g => ⟨f.hom + g.hom, (add_mem (mem f) (mem g)).1,
    (add_mem (mem f) (mem g)).2⟩⟩
  letI : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, (neg_mem (mem f)).1, (neg_mem (mem f)).2⟩⟩
  letI : Sub (M ⟶ N) := ⟨fun f g => ⟨f.hom - g.hom, (sub_mem (mem f) (mem g)).1,
    (sub_mem (mem f) (mem g)).2⟩⟩
  letI : SMul ℕ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, (nsmul_mem (mem f) n).1,
    (nsmul_mem (mem f) n).2⟩⟩
  letI : SMul ℤ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, (zsmul_mem (mem f) n).1,
    (zsmul_mem (mem f) n).2⟩⟩
  Function.Injective.addCommGroup Bimod.Hom.hom (fun _ _ h => Bimod.Hom.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance preadditive : Preadditive (Bimod A B) where
  add_comp _ _ _ f f' g := by
    apply Bimod.Hom.ext
    change (f.hom + f'.hom) ≫ g.hom = f.hom ≫ g.hom + f'.hom ≫ g.hom
    exact Preadditive.add_comp _ _ _ f.hom f'.hom g.hom
  comp_add _ _ _ f g g' := by
    apply Bimod.Hom.ext
    change f.hom ≫ (g.hom + g'.hom) = f.hom ≫ g.hom + f.hom ≫ g'.hom
    exact Preadditive.comp_add _ _ _ f.hom g.hom g'.hom

variable (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]

open MonoidalCategory in
instance homModule : Module R (M ⟶ N) :=
  letI : SMul R (M ⟶ N) := ⟨fun r f => ⟨r • f.hom,
    by simp only [Linear.comp_smul, f.left_act_hom, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp],
    by simp only [Linear.comp_smul, f.right_act_hom, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]⟩⟩
  Function.Injective.module R (⟨⟨Bimod.Hom.hom, rfl⟩, fun _ _ => rfl⟩ : (M ⟶ N) →+ (M.X ⟶ N.X))
    (fun _ _ h => Bimod.Hom.ext h) (fun _ _ => rfl)

instance linear : Linear R (Bimod A B) where
  smul_comp _ _ _ r f g := by
    apply Bimod.Hom.ext
    change (r • f.hom) ≫ g.hom = r • (f.hom ≫ g.hom)
    exact Linear.smul_comp _ _ _ r f.hom g.hom
  comp_smul _ _ _ f r g := by
    apply Bimod.Hom.ext
    change f.hom ≫ (r • g.hom) = r • (f.hom ≫ g.hom)
    exact Linear.comp_smul _ _ _ f.hom r g.hom

end Bimod

namespace CategoryTheory

open Limits _root_.CategoryTheory.Bicategory Opposite

namespace Bicategory.InducedBicategory

variable {B : Type*} {C : Type*} [Bicategory C] {F : B → C} {X Y : InducedBicategory C F}
  [Preadditive (F X ⟶ F Y)] {f g : X ⟶ Y}

instance homAddCommGroup : AddCommGroup (f ⟶ g) :=
  letI : Zero (f ⟶ g) := ⟨mkHom₂ 0⟩
  letI : Add (f ⟶ g) := ⟨fun η θ => mkHom₂ (η.hom + θ.hom)⟩
  letI : Neg (f ⟶ g) := ⟨fun η => mkHom₂ (-η.hom)⟩
  letI : Sub (f ⟶ g) := ⟨fun η θ => mkHom₂ (η.hom - θ.hom)⟩
  letI : SMul ℕ (f ⟶ g) := ⟨fun n η => mkHom₂ (n • η.hom)⟩
  letI : SMul ℤ (f ⟶ g) := ⟨fun n η => mkHom₂ (n • η.hom)⟩
  Function.Injective.addCommGroup Hom₂.hom (fun _ _ h => Hom₂.ext h) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance homPreadditive : Preadditive (X ⟶ Y) where
  add_comp _ _ _ η η' θ := Hom₂.ext (Preadditive.add_comp _ _ _ η.hom η'.hom θ.hom :)
  comp_add _ _ _ η θ θ' := Hom₂.ext (Preadditive.comp_add _ _ _ η.hom θ.hom θ'.hom :)

variable (R : Type w) [Semiring R] [Linear R (F X ⟶ F Y)]

instance homModule : Module R (f ⟶ g) :=
  letI : SMul R (f ⟶ g) := ⟨fun r η => mkHom₂ (r • η.hom)⟩
  Function.Injective.module R (⟨⟨Hom₂.hom, rfl⟩, fun _ _ => rfl⟩ : (f ⟶ g) →+ (f.hom ⟶ g.hom))
    (fun _ _ h => Hom₂.ext h) (fun _ _ => rfl)

instance homLinear : Linear R (X ⟶ Y) where
  smul_comp _ _ _ r η θ := Hom₂.ext (Linear.smul_comp _ _ _ r η.hom θ.hom :)
  comp_smul _ _ _ η r θ := Hom₂.ext (Linear.comp_smul _ _ _ η.hom r θ.hom :)

end Bicategory.InducedBicategory

namespace Bicategory.PredicateSubbicategory

variable {B : Type*} [Bicategory B] {P : OneCellPredicate B} {a b : PredicateSubbicategory P}
  [Preadditive (a.as ⟶ b.as)]

instance homPreadditive : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.1 ⟶ g.1))
  add_comp _ _ _ η η' θ := Preadditive.add_comp (C := a.as ⟶ b.as) _ _ _ η η' θ
  comp_add _ _ _ η θ θ' := Preadditive.comp_add (C := a.as ⟶ b.as) _ _ _ η θ θ'

instance homLinear (R : Type w) [Semiring R] [Linear R (a.as ⟶ b.as)] : Linear R (a ⟶ b) where
  homModule f g := inferInstanceAs (Module R (f.1 ⟶ g.1))
  smul_comp _ _ _ r η θ := Linear.smul_comp (C := a.as ⟶ b.as) _ _ _ r η θ
  comp_smul _ _ _ η r θ := Linear.comp_smul (C := a.as ⟶ b.as) _ _ _ η r θ

end Bicategory.PredicateSubbicategory

namespace MoritaAlg

attribute [local instance] Bimod.monBicategory

variable (K : Type u) [Field K]

noncomputable instance monHomPreadditive (A B : Mon (ModuleCat.{u} K)) : Preadditive (A ⟶ B) :=
  inferInstanceAs (Preadditive (Bimod A B))

noncomputable instance monHomLinear (A B : Mon (ModuleCat.{u} K)) : Linear K (A ⟶ B) :=
  inferInstanceAs (Linear K (Bimod A B))

noncomputable def hat : Pseudofunctor (LeftAdj K) Cat.{u, u + 1} :=
  corepresentable (⟨AlgCat.of K K⟩ : LeftAdj K)

noncomputable instance hatObjPreadditive (A : LeftAdj K) : Preadditive ((hat K).obj A) :=
  inferInstanceAs (Preadditive ((⟨AlgCat.of K K⟩ : LeftAdj K) ⟶ A))

noncomputable instance hatObjLinear (A : LeftAdj K) : Linear K ((hat K).obj A) :=
  inferInstanceAs (Linear K ((⟨AlgCat.of K K⟩ : LeftAdj K) ⟶ A))

end MoritaAlg

end CategoryTheory
