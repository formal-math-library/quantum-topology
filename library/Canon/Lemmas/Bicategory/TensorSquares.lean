/-
The modification law for the constraints of a tensor product, between tensored squares.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# The modification law for the constraints of a tensor product

A 2-morphism assembled from constraints is natural as soon as each constraint satisfies
`SquareComm` between squares of the same shape, since `SquareComm` is closed under the operations
of a bicategory.  We give these atoms in both directions, so that a chain can be checked by going
forward from its first square.

* `StrongTrans.naturality_squareComm`: naturality cells satisfy the law, from the image of a
  square to the image of a square.
* `TensorAssociator.assocNat_squareComm`, `TensorAssociator.assocInvNat_squareComm`,
  `TensorAssociator.tensorIdIso_squareComm`, `Pentagonator.app_squareComm`.
* `SquareComm.of_legsComm_iso`: the law is transported along invertible 2-cells of the legs.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}

/-- Identity squares commute with 2-cells between their legs. -/
theorem LegsComm.idNat {p q : a ⟶ b} (s : p ⟶ q) :
    LegsComm (Bicategory.idNat p) (Bicategory.idNat q) s s := by
  simp [LegsComm, Bicategory.idNat]

/-- Pasting along a common leg preserves commuting 2-cells between legs. -/
theorem LegsComm.pasteNat {c c' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'} {n : u ≫ x' ≅ x ≫ v}
    {m : u₂ ≫ x' ≅ x ≫ v₂} {n' : v ≫ y' ≅ y ≫ w} {m' : v₂ ≫ y' ≅ y ≫ w₂}
    {r : u ⟶ u₂} {s : v ⟶ v₂} {t : w ⟶ w₂} (h : LegsComm n m r s) (h' : LegsComm n' m' s t) :
    LegsComm (Bicategory.pasteNat n n') (Bicategory.pasteNat m m') r t :=
  sqPaste2_legs h h'

/-- The modification law is transported along invertible 2-cells between the legs. -/
theorem SquareComm.of_legsComm_iso {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {m₁ : u₂ ≫ x' ≅ x ≫ v₂}
    {m₂ : u₂ ≫ y' ≅ y ≫ v₂} (r : u ≅ u₂) (t : v ≅ v₂) (h₁ : LegsComm n₁ m₁ r.hom t.hom)
    (h₂ : LegsComm n₂ m₂ r.hom t.hom) {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm n₁ n₂ σ σ') : SquareComm m₁ m₂ σ σ' := by
  unfold SquareComm LegsComm at *
  rw [← cancel_epi (r.hom ▷ x'), ← whisker_exchange_assoc, h₂, reassoc_of% h₁, reassoc_of% h,
    whisker_exchange]

/-- Naturality cells of a strong transformation satisfy the modification law, between the images
of a square. -/
theorem _root_.CategoryTheory.Pseudofunctor.StrongTrans.naturality_squareComm {C : Type u₁}
    [Bicategory.{w₁, v₁} C] {F G : B ⥤ᵖ C} (η : Pseudofunctor.StrongTrans F G) {u : a ⟶ a'}
    {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} (σ : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (F.mapSquare σ) (η.naturality v))
      (pasteNat (η.naturality u) (G.mapSquare σ)) (η.naturality x).hom (η.naturality x').hom := by
  have h₁ := η.naturality_sqVPaste u x'
  have h₂ := η.naturality_sqVPaste x v
  have h₃ := η.naturality_naturality σ.hom
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at h₁ h₂
  unfold SquareComm
  simp only [Pseudofunctor.mapSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc
    _ = (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ F.map u ◁ (η.naturality x').hom ≫ (α_ _ _ _).inv ≫
          (η.naturality u).hom ▷ G.map x' ≫ (α_ _ _ _).hom ≫ η.app a ◁ (G.mapComp u x').inv) ≫
          η.app a ◁ G.map₂ σ.hom ≫ η.app a ◁ (G.mapComp x v).hom ≫ (α_ _ _ _).inv := by
      bicategory
    _ = (α_ _ _ _).inv ≫ ((F.mapComp u x').inv ▷ η.app b' ≫ (η.naturality (u ≫ x')).hom ≫
          η.app a ◁ G.map₂ σ.hom) ≫ η.app a ◁ (G.mapComp x v).hom ≫ (α_ _ _ _).inv := by
      rw [← h₁]; simp only [Category.assoc]
    _ = (α_ _ _ _).inv ≫ (F.mapComp u x').inv ▷ η.app b' ≫ F.map₂ σ.hom ▷ η.app b' ≫
          (η.naturality (x ≫ v)).hom ≫ η.app a ◁ (G.mapComp x v).hom ≫ (α_ _ _ _).inv := by
      rw [← h₃]; simp only [Category.assoc]
    _ = (α_ _ _ _).inv ≫ (F.mapComp u x').inv ▷ η.app b' ≫ F.map₂ σ.hom ▷ η.app b' ≫
          (F.mapComp x v).hom ▷ η.app b' ≫ ((F.mapComp x v).inv ▷ η.app b' ≫
            (η.naturality (x ≫ v)).hom) ≫ η.app a ◁ (G.mapComp x v).hom ≫ (α_ _ _ _).inv := by
      simp only [Category.assoc, hom_inv_whiskerRight_assoc]
    _ = _ := by
      rw [h₂]; simp

/-- The inverses of naturality cells satisfy the modification law. -/
theorem _root_.CategoryTheory.Pseudofunctor.StrongTrans.naturality_inv_squareComm {C : Type u₁}
    [Bicategory.{w₁, v₁} C] {F G : B ⥤ᵖ C} (η : Pseudofunctor.StrongTrans F G) {u : a ⟶ a'}
    {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} (σ : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (η.naturality u) (G.mapSquare σ))
      (pasteNat (F.mapSquare σ) (η.naturality v)) (η.naturality x).inv (η.naturality x').inv :=
  (η.naturality_squareComm σ).inv _ _

end Plain

namespace TensorAssociator

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

section

variable {X Y Z X' Y' Z' X₁ Y₁ Z₁ X₁' Y₁' Z₁' : M} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
  {p₁ : X₁ ⟶ X₁'} {q₁ : Y₁ ⟶ Y₁'} {r₁ : Z₁ ⟶ Z₁'} {x : X ⟶ X₁} {y : Y ⟶ Y₁} {z : Z ⟶ Z₁}
  {x' : X' ⟶ X₁'} {y' : Y' ⟶ Y₁'} {z' : Z' ⟶ Z₁'}
  (σ : p ≫ x' ≅ x ≫ p₁) (τ : q ≫ y' ≅ y ≫ q₁) (υ : r ≫ z' ≅ z ≫ r₁)

/-- Three squares as one square of `(M × M) × M`. -/
def triple :
    ((p ×ₘ q) ×ₘ r : ((X, Y), Z) ⟶ ((X', Y'), Z')) ≫
        ((x' ×ₘ y') ×ₘ z' : ((X', Y'), Z') ⟶ ((X₁', Y₁'), Z₁')) ≅
      ((x ×ₘ y) ×ₘ z : ((X, Y), Z) ⟶ ((X₁, Y₁), Z₁)) ≫
        ((p₁ ×ₘ q₁) ×ₘ r₁ : ((X₁, Y₁), Z₁) ⟶ ((X₁', Y₁'), Z₁')) :=
  Iso.prod (Iso.prod σ τ) υ

/-- The image of three squares under `(− ⊗ −) ⊗ −`. -/
theorem tensorLeftAssoc_mapSquare :
    (tensorLeftAssoc S.tensor).mapSquare (triple σ τ υ) =
      S.tensorNat (S.tensorNat σ τ) υ := by
  ext
  show ((S.tensor.mapComp (S.tensorHom p q ×ₘ r) (S.tensorHom x' y' ×ₘ z')).inv ≫
      S.tensor.map₂ ((S.tensor.mapComp (p ×ₘ q) (x' ×ₘ y')).inv ×ₘ 𝟙 (r ≫ z'))) ≫
      S.tensor.map₂ (S.tensor.map₂ (σ.hom ×ₘ τ.hom) ×ₘ υ.hom) ≫
      S.tensor.map₂ ((S.tensor.mapComp (x ×ₘ y) (p₁ ×ₘ q₁)).hom ×ₘ 𝟙 (z ≫ r₁)) ≫
      (S.tensor.mapComp (S.tensorHom x y ×ₘ z) (S.tensorHom p₁ q₁ ×ₘ r₁)).hom = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _)
    (Prod.ext (Category.assoc _ _ _) (by simp [Category.assoc]))

/-- The image of three squares under `− ⊗ (− ⊗ −)`. -/
theorem tensorRightAssoc_mapSquare :
    (tensorRightAssoc S.tensor).mapSquare (triple σ τ υ) =
      S.tensorNat σ (S.tensorNat τ υ) := by
  ext
  have hi := S.tensorRightAssoc_mapComp_inv p q r x' y' z'
  have he : (tensorRightAssoc S.tensor).mapComp ((x ×ₘ y) ×ₘ z) ((p₁ ×ₘ q₁) ×ₘ r₁) =
      (tensorator S.tensor x p₁ (S.tensorHom y z) (S.tensorHom q₁ r₁) ≪≫
        S.tensorHomIso (Iso.refl (x ≫ p₁)) (tensorator S.tensor y q₁ z r₁)).symm :=
    Iso.ext_inv (S.tensorRightAssoc_mapComp_inv x y z p₁ q₁ r₁)
  refine (congrArg₂
    (fun A B => A ≫ S.tensor.map₂ (σ.hom ×ₘ S.tensor.map₂ (τ.hom ×ₘ υ.hom)) ≫ B)
    hi (congrArg Iso.hom he)).trans ?_
  show ((tensorator S.tensor p x' (S.tensorHom q r) (S.tensorHom y' z')).hom ≫
      S.tensor.map₂ (𝟙 (p ≫ x') ×ₘ (tensorator S.tensor q y' r z').hom)) ≫
      S.tensor.map₂ (σ.hom ×ₘ S.tensor.map₂ (τ.hom ×ₘ υ.hom)) ≫
      S.tensor.map₂ (𝟙 (x ≫ p₁) ×ₘ (tensorator S.tensor y q₁ z r₁).inv) ≫
      (tensorator S.tensor x p₁ (S.tensorHom y z) (S.tensorHom q₁ r₁)).inv = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _)
    (Prod.ext (by simp [Category.assoc]) (Category.assoc _ _ _))

/-- The naturality cells of the associator satisfy the modification law. -/
theorem assocNat_squareComm :
    SquareComm (pasteNat (S.tensorNat (S.tensorNat σ τ) υ) (S.assocNat p₁ q₁ r₁))
      (pasteNat (S.assocNat p q r) (S.tensorNat σ (S.tensorNat τ υ)))
      (S.assocNat x y z).hom (S.assocNat x' y' z').hom := by
  rw [← tensorLeftAssoc_mapSquare, ← tensorRightAssoc_mapSquare]
  exact S.associator.hom.naturality_squareComm _

/-- The inverse naturality cells of the associator satisfy the modification law. -/
theorem assocNat_inv_squareComm :
    SquareComm (pasteNat (S.assocNat p q r) (S.tensorNat σ (S.tensorNat τ υ)))
      (pasteNat (S.tensorNat (S.tensorNat σ τ) υ) (S.assocNat p₁ q₁ r₁))
      (S.assocNat x y z).inv (S.assocNat x' y' z').inv :=
  (S.assocNat_squareComm σ τ υ).inv _ _

/-- The naturality cells of the inverse associator satisfy the modification law. -/
theorem assocInvNat_squareComm :
    SquareComm (pasteNat (S.tensorNat σ (S.tensorNat τ υ)) (S.assocInvNat p₁ q₁ r₁))
      (pasteNat (S.assocInvNat p q r) (S.tensorNat (S.tensorNat σ τ) υ))
      (S.assocInvNat x y z).hom (S.assocInvNat x' y' z').hom := by
  rw [← tensorLeftAssoc_mapSquare, ← tensorRightAssoc_mapSquare]
  exact S.associator.inv.naturality_squareComm _

/-- The inverse naturality cells of the inverse associator satisfy the modification law. -/
theorem assocInvNat_inv_squareComm :
    SquareComm (pasteNat (S.assocInvNat p q r) (S.tensorNat (S.tensorNat σ τ) υ))
      (pasteNat (S.tensorNat σ (S.tensorNat τ υ)) (S.assocInvNat p₁ q₁ r₁))
      (S.assocInvNat x y z).inv (S.assocInvNat x' y' z').inv :=
  (S.assocInvNat_squareComm σ τ υ).inv _ _

end

/-- The naturality cells of the associator respect 2-morphisms between the legs. -/
theorem assocNat_legsComm {X Y Z X' Y' Z' : M} {f f₂ : X ⟶ X'} {g g₂ : Y ⟶ Y'} {h h₂ : Z ⟶ Z'}
    (s : f ⟶ f₂) (t : g ⟶ g₂) (r : h ⟶ h₂) :
    LegsComm (S.assocNat f g h) (S.assocNat f₂ g₂ h₂)
      (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ t) ×ₘ r))
      (S.tensor.map₂ (s ×ₘ S.tensor.map₂ (t ×ₘ r))) :=
  S.associator.hom.naturality_naturality (f := (f ×ₘ g) ×ₘ h) (g := (f₂ ×ₘ g₂) ×ₘ h₂)
    ((s ×ₘ t) ×ₘ r)

/-- The naturality cells of the inverse associator respect 2-morphisms between the legs. -/
theorem assocInvNat_legsComm {X Y Z X' Y' Z' : M} {f f₂ : X ⟶ X'} {g g₂ : Y ⟶ Y'}
    {h h₂ : Z ⟶ Z'} (s : f ⟶ f₂) (t : g ⟶ g₂) (r : h ⟶ h₂) :
    LegsComm (S.assocInvNat f g h) (S.assocInvNat f₂ g₂ h₂)
      (S.tensor.map₂ (s ×ₘ S.tensor.map₂ (t ×ₘ r)))
      (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ t) ×ₘ r)) :=
  S.associator.inv.naturality_naturality (f := (f ×ₘ g) ×ₘ h) (g := (f₂ ×ₘ g₂) ×ₘ h₂)
    ((s ×ₘ t) ×ₘ r)

variable {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'}
  {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d} {y' y₂' : c' ⟶ d'}

/-- The tensor of invertible 2-cells that satisfy the modification law satisfies it. -/
theorem tensorHomIso_squareComm {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'}
    {τ : v ≫ y' ≅ y ≫ v'} {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {e : x ≅ x₂} {e' : x' ≅ x₂'} {f : y ≅ y₂}
    {f' : y' ≅ y₂'} (he : SquareComm σ σ₂ e.hom e'.hom) (hf : SquareComm τ τ₂ f.hom f'.hom) :
    SquareComm (S.tensorNat σ τ) (S.tensorNat σ₂ τ₂) (S.tensorHomIso e f).hom
      (S.tensorHomIso e' f').hom :=
  S.tensorNat_squareComm he hf

/-- The same for the inverse, read forward from the target. -/
theorem tensorHomIso_inv_squareComm {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'}
    {τ : v ≫ y' ≅ y ≫ v'} {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {e : x₂ ≅ x} {e' : x₂' ≅ x'} {f : y₂ ≅ y}
    {f' : y₂' ≅ y'} (he : SquareComm σ σ₂ e.inv e'.inv) (hf : SquareComm τ τ₂ f.inv f'.inv) :
    SquareComm (S.tensorNat σ τ) (S.tensorNat σ₂ τ₂) (S.tensorHomIso e f).inv
      (S.tensorHomIso e' f').inv :=
  S.tensorNat_squareComm he hf

omit u u' v v' in
/-- The unit comparisons of the tensor satisfy the modification law. -/
theorem tensorIdIso_squareComm {u : a ⟶ a'} {v : c ⟶ c'} :
    SquareComm (S.tensorNat (idNat u) (idNat v)) (idNat (S.tensorHom u v))
      (S.tensorIdIso a c).hom (S.tensorIdIso a' c').hom :=
  SquareComm.mapId_hom S.tensor (u ×ₘ v)

/-- The inverse unit comparisons of the tensor satisfy the modification law. -/
theorem tensorIdIso_inv_squareComm :
    SquareComm (idNat (S.tensorHom u v)) (S.tensorNat (idNat u) (idNat v))
      (S.tensorIdIso a c).inv (S.tensorIdIso a' c').inv :=
  (S.tensorIdIso_squareComm).inv _ _

/-- The inverse unit of the associator satisfies the modification law. -/
theorem assocUnitIso_inv_squareComm {X Y Z X' Y' Z' : M} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    SquareComm (pasteNat (S.assocNat f g h) (S.assocInvNat f g h))
      (idNat (S.tensorHom (S.tensorHom f g) h)) (S.assocUnitIso X Y Z).inv
      (S.assocUnitIso X' Y' Z').inv :=
  (S.assocUnitIso_squareComm f g h).inv _ _

/-- The inverse counit of the associator satisfies the modification law. -/
theorem assocCounitIso_inv_squareComm {X Y Z X' Y' Z' : M} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    SquareComm (idNat (S.tensorHom f (S.tensorHom g h)))
      (pasteNat (S.assocInvNat f g h) (S.assocNat f g h)) (S.assocCounitIso X Y Z).inv
      (S.assocCounitIso X' Y' Z').inv :=
  (S.assocCounitIso_squareComm f g h).inv _ _

omit u u' v v' in
/-- The inverse tensorators satisfy the modification law. -/
theorem tensorator_inv_squareComm {e e' k k' : M} {u : a ⟶ a'} {u₁ : b ⟶ b'} {u₂ : e ⟶ e'}
    {v : c ⟶ c'} {v₁ : d ⟶ d'} {v₂ : k ⟶ k'} {x₁ : a ⟶ b} {x₂ : b ⟶ e} {x₁' : a' ⟶ b'}
    {x₂' : b' ⟶ e'} {y₁ : c ⟶ d} {y₂ : d ⟶ k} {y₁' : c' ⟶ d'} {y₂' : d' ⟶ k'}
    (σ₁ : u ≫ x₁' ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ x₂' ≅ x₂ ≫ u₂) (τ₁ : v ≫ y₁' ≅ y₁ ≫ v₁)
    (τ₂ : v₁ ≫ y₂' ≅ y₂ ≫ v₂) :
    SquareComm (S.tensorNat (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂))
      (pasteNat (S.tensorNat σ₁ τ₁) (S.tensorNat σ₂ τ₂))
      (tensorator S.tensor x₁ x₂ y₁ y₂).inv (tensorator S.tensor x₁' x₂' y₁' y₂').inv :=
  (S.tensorator_squareComm σ₁ σ₂ τ₁ τ₂).inv _ _

end TensorAssociator

/-- The components of a pentagonator satisfy the modification law. -/
theorem Pentagonator.app_squareComm {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}
    (π : Pentagonator S) {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :
    SquareComm
      (pasteNat (S.tensorNat (S.assocNat f g h) (idNat k))
        (pasteNat (S.assocNat f (S.tensorHom g h) k) (S.tensorNat (idNat f) (S.assocNat g h k))))
      (pasteNat (S.assocNat (S.tensorHom f g) h k) (S.assocNat f g (S.tensorHom h k)))
      (π.app A B C D).hom (π.app A' B' C' D').hom :=
  π.naturality f g h k

/-- The inverse components of a pentagonator satisfy the modification law. -/
theorem Pentagonator.app_inv_squareComm {M : Type u} [Bicategory.{w, v} M]
    {S : TensorAssociator M} (π : Pentagonator S) {A B C D A' B' C' D' : M} (f : A ⟶ A')
    (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    SquareComm
      (pasteNat (S.assocNat (S.tensorHom f g) h k) (S.assocNat f g (S.tensorHom h k)))
      (pasteNat (S.tensorNat (S.assocNat f g h) (idNat k))
        (pasteNat (S.assocNat f (S.tensorHom g h) k) (S.tensorNat (idNat f) (S.assocNat g h k))))
      (π.app A B C D).inv (π.app A' B' C' D').inv :=
  (π.app_squareComm f g h k).inv _ _

end CategoryTheory.Bicategory
