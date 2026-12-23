/-
Homomorphisms and comparisons that preserve 1-cells on the nose and not the coherence 2-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Equalities of 1-cells with non-canonical 2-cells

* `DiscDeloop.shift t`: the homomorphism of `DiscDeloop (ℤ/2) (ℤ/2)` that is the identity on
  objects, 1-cells and 2-cells and has the composition constraint `t * b` at a middle object `b`
  and the unit constraint `-(t * a)`. It commutes strictly with the sum (`DiscDeloop.shiftComparison t`).
* `ConnectedIntegerModel.productComparison t`: the comparison of the identity of the connected
  bicategory of integers with the tensor whose components are identities and whose naturality
  cell along `(A, B) ⟶ (A', B')` is `t * (A' * B' - A * B)`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DiscDeloop

/-- The identity of `DiscDeloop (ZMod 2) (ZMod 2)` on objects, 1-cells and 2-cells, with
composition constraint `t * b` at the middle object `b` and unit constraint `-(t * a)`. -/
def shift (t : ZMod 2) : DiscDeloop (ZMod 2) (ZMod 2) ⥤ᵖ DiscDeloop (ZMod 2) (ZMod 2) where
  obj x := x
  map f := f
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId x := isoOf (-(t * x.pt))
  mapComp {_ b _} _ _ := isoOf (t * b.pt)
  map₂_whisker_left f _ _ η := by
    obtain ⟨rfl⟩ := f
    exact val_injective (by simp)
  map₂_whisker_right η h := by
    obtain ⟨rfl⟩ := h
    exact val_injective (by simp)
  map₂_associator f g h := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    obtain ⟨rfl⟩ := h
    exact val_injective (by simp)
  map₂_left_unitor f := by
    obtain ⟨rfl⟩ := f
    exact val_injective (by simp)
  map₂_right_unitor f := by
    obtain ⟨rfl⟩ := f
    exact val_injective (by simp)

/-- `shift t` commutes with the sum, by identities: both constraints are additive in the
object. -/
def shiftComparison (t : ZMod 2) :
    Bicategory.Equivalence
      (((shift t).prod (shift t)).comp (tensorAssociator (ZMod 2) (ZMod 2)).tensor)
      ((tensorAssociator (ZMod 2) (ZMod 2)).tensor.comp (shift t)) :=
  equivOfEq _ _ (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      show (-(t * x.1.pt) + -(t * x.2.pt)) + 0 = 0 + -(t * (x.1.pt + x.2.pt))
      ring)
    fun {_ b _} _ _ => by
      show (t * b.1.pt + t * b.2.pt) + 0 = 0 + t * (b.1.pt + b.2.pt)
      ring

end CategoryTheory.Bicategory.DiscDeloop

namespace CategoryTheory.Bicategory.ConnectedIntegerModel

/-- The transformation with identity components between two copies of the tensor of the connected
model whose naturality cell along `(A, B) ⟶ (A', B')` is `t * (A' * B' - A * B)`. -/
def productTrans (t : ℤ) (F G : KObj × KObj ⥤ᵖ KObj)
    (hk : ∀ {a b : KObj × KObj} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : KObj × KObj} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : KObj × KObj} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F ⟶ G where
  app _ := KCell₁.mk 0
  naturality {a b} f :=
    isoOfInt (show deg (F.map f) + 0 = 0 + deg (G.map f) by simp [hk f])
      (t * (b.1.n * b.2.n - a.1.n * a.2.n))
  naturality_naturality {a b f g} η := by
    apply hom₂_ext
    show val (F.map₂ η) + t * (b.1.n * b.2.n - a.1.n * a.2.n) =
      t * (b.1.n * b.2.n - a.1.n * a.2.n) + val (G.map₂ η)
    rw [hv η, add_comm]
  naturality_id x := by
    apply hom₂_ext
    show t * (x.1.n * x.2.n - x.1.n * x.2.n) + val (G.mapId x).hom
      = val (F.mapId x).hom + (0 + 0)
    rw [hid x]
    ring
  naturality_comp {a b c} f g := by
    apply hom₂_ext
    show t * (c.1.n * c.2.n - a.1.n * a.2.n) + val (G.mapComp f g).hom
      = val (F.mapComp f g).hom + (0 + (t * (c.1.n * c.2.n - b.1.n * b.2.n) +
          (0 + (t * (b.1.n * b.2.n - a.1.n * a.2.n) + 0))))
    rw [hcomp f g]
    ring

/-- The comparison `A ⊗ B ⟶ A ⊗ B` of the identity with the tensor: components of degree `0`,
naturality cell `t * (A' * B' - A * B)` along `(A, B) ⟶ (A', B')`. -/
def productComparison (t : ℤ) :
    ((Pseudofunctor.id KObj).prod (Pseudofunctor.id KObj)).comp kS.tensor ≌
      kS.tensor.comp (Pseudofunctor.id KObj) :=
  Equivalence.mkOfAdjointifyCounit
    (f := productTrans t _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl)
    (g := productTrans (-t) _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl)
    (kModIso _ _ (fun _ => rfl) fun {a b} f => by
      show (0 : ℤ) = 0 + (t * (b.1.n * b.2.n - a.1.n * a.2.n) +
        (0 + (-t * (b.1.n * b.2.n - a.1.n * a.2.n) + 0)))
      ring)
    (kModIso _ _ (fun _ => rfl) fun {a b} f => by
      show 0 + (-t * (b.1.n * b.2.n - a.1.n * a.2.n) +
        (0 + (t * (b.1.n * b.2.n - a.1.n * a.2.n) + 0))) = (0 : ℤ)
      ring)

/-- Value rule: a vertical composite has the sum of the values. -/
theorem val_comp_sum {a b : KObj} {f g h : a ⟶ b} {x : f ⟶ g} {y : g ⟶ h} {p q : ℤ}
    (hx : val x = p) (hy : val y = q) : val (x ≫ y) = p + q :=
  congrArg₂ (· + ·) hx hy

/-- Value rule: a pasting of two naturality squares has the sum of their values. -/
theorem val_pasteNat_sum {a b c a' b' c' : KObj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {n₁ : u ≫ x₁' ≅ x₁ ≫ v}
    {n₂ : v ≫ x₂' ≅ x₂ ≫ w} {p q : ℤ} (h₁ : val n₁.hom = p) (h₂ : val n₂.hom = q) :
    val (pasteNat n₁ n₂).hom = p + q := by
  show 0 + (val n₁.hom + (0 + (val n₂.hom + 0))) = p + q
  omega

/-- Value rule: the tensor of two naturality squares has the sum of their values. -/
theorem val_tensorNat_sum {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} {σ : u ≫ x' ≅ x ≫ u'}
    {τ : v ≫ y' ≅ y ≫ v'} {p q : ℤ} (hσ : val σ.hom = p) (hτ : val τ.hom = q) :
    val (kS.tensorNat σ τ).hom = p + q := by
  show 0 + ((val σ.hom + val τ.hom) + 0) = p + q
  omega

/-- The naturality cell of `productComparison t`. -/
theorem val_productComparison_naturality (t : ℤ) {X Y : KObj × KObj} (f : X ⟶ Y) :
    val ((productComparison t).hom.naturality f).hom = t * (Y.1.n * Y.2.n - X.1.n * X.2.n) :=
  rfl

/-- Value rule: the identity homomorphism keeps the value of a square. -/
theorem val_mapSquare_id_sum {a b c d : KObj} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    {n : p ≫ x' ≅ x ≫ q} {v : ℤ} (h : val n.hom = v) :
    val ((Pseudofunctor.id KObj).mapSquare n).hom = v := by
  show 0 + (val n.hom + 0) = v
  omega

end CategoryTheory.Bicategory.ConnectedIntegerModel
