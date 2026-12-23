import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Data.Fintype.Perm

namespace MateWidening.WrinkleDual

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The objects: natural numbers. -/
structure NatObj : Type where
  /-- The natural number. -/
  n : ℕ

/-- The 1-morphisms `m ⟶ k`: one when `m ≤ k`, none otherwise. -/
structure NatCell (m k : ℕ) : Type where
  /-- The inequality. -/
  le : m ≤ k

/-- 2-morphisms between parallel 1-morphisms are permutations of `Bool`. -/
instance cellCategory (m k : ℕ) : Category.{0} (NatCell m k) where
  Hom _ _ := Equiv.Perm Bool
  id _ := 1
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

/-- One 1-morphism `m ⟶ k` when `m ≤ k`; 2-cells `Perm Bool`; identity structure cells. -/
instance bicategory : Bicategory.{0, 0} NatObj where
  Hom a b := NatCell a.n b.n
  id _ := ⟨le_refl _⟩
  comp f g := ⟨f.le.trans g.le⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, k) ↦ m + k` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def tensorPF : NatObj × NatObj ⥤ᵖ NatObj where
  obj p := ⟨p.1.n + p.2.n⟩
  map f := ⟨Nat.add_le_add (NatCell.le f.1) (NatCell.le f.2)⟩
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity cells between pseudofunctors into `NatObj` that agree
on objects (`hO`), on 2-morphisms (`h₂`) and in the comparison cells `mapId`, `mapComp` (`hI`,
`hC`). -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ NatObj)
    (hO : ∀ a : C, (F.obj a).n = (G.obj a).n)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app a := ⟨(hO a).le⟩
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ NatObj)
    (hO : ∀ a : C, (F.obj a).n = (G.obj a).n)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trivTrans F G hO h₂ hI hC)
    (g := trivTrans G F (fun a => (hO a).symm) (fun η => (h₂ η).symm) (fun a => (hI a).symm)
      fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor `+` and associator. -/
def natTensorAssociator : TensorAssociator NatObj :=
  ⟨tensorPF, trivEquiv _ _
    (fun x => by
      show x.1.1.n + x.1.2.n + x.2.n = x.1.1.n + (x.1.2.n + x.2.n)
      exact Nat.add_assoc _ _ _)
    (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors. -/
def natTensorUnit : TensorUnit natTensorAssociator :=
  ⟨⟨0⟩,
    trivEquiv _ _ (fun x => by show 0 + x.n = x.n; exact Nat.zero_add _) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun x => by show x.n + 0 = x.n; exact Nat.add_zero _) (fun _ => rfl)
      (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure on `NatObj`, identity structure cells. -/
def natMonoidal : MonoidalBicategory NatObj where
  toTensorAssociator := natTensorAssociator
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := natTensorUnit
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The dual pair `⟨0, 0⟩`: the unique 1-cells as `e`, `c`, identity cusps. -/
def zeroDualPair : natMonoidal.DualPair where
  left := ⟨0⟩
  right := ⟨0⟩
  ev := ⟨le_refl _⟩
  coev := ⟨le_refl _⟩
  cuspLeft := Iso.refl _
  cuspRight := Iso.refl _

/-- The swap, a non-identity 2-endomorphism of `𝟙 0`. -/
def swapCell : 𝟙 zeroDualPair.right ⟶ 𝟙 zeroDualPair.right :=
  (Equiv.swap false true : Equiv.Perm Bool)

/-- Fact one: the wrinkle dual of the swap `β : 𝟙 0 ⟶ 𝟙 0` for the dual pair `⟨0, 0⟩` of
`natMonoidal` is the swap (not the identity: `swapCell_ne_id`).
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem wrinkleDual_swapCell : zeroDualPair.wrinkleDual swapCell = swapCell := by
  show @Eq (Equiv.Perm Bool) _ _
  decide

/-- The swap is not the identity 2-morphism.
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem swapCell_ne_id : swapCell ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) _ _
  decide

/-- Fact two: in `natMonoidal` the object `1` is the left object of no dual pair (`e : 1 + R ⟶ 0`
would need
`1 + R ≤ 0`).
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem no_dualPair_one : ¬ ∃ P : natMonoidal.DualPair, P.left = ⟨1⟩ := by
  rintro ⟨P, hP⟩
  have h : P.left.n + P.right.n ≤ 0 := NatCell.le P.ev
  have h1 : P.left.n = 1 := by rw [hP]
  omega

/-- Fact two, as the source's assumption reads: `natMonoidal` carries no pivotal structure, for
any strictness instance and any Gray-monoid datum, since a pivotal structure chooses a dual pair
`⟨A, A#⟩` for every object `A`.
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem isEmpty_monoidalPivotal [Bicategory.Strict NatObj]
    (hG : IsGrayMonoid natMonoidal.toTensorAssociator natMonoidal.pentagonator
      natMonoidal.twoUnitors) :
    IsEmpty (MonoidalPivotal NatObj natMonoidal hG) :=
  ⟨fun P => no_dualPair_one ⟨P.pair ⟨1⟩, P.pair_left _⟩⟩

end MateWidening.WrinkleDual
