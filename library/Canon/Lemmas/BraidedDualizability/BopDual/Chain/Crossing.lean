/-
Crossings between objects and their transport along monoidal functors.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Crossings along monoidal functors

A crossing of `z` past `p` is a morphism `z ⊗ p ⟶ p ⊗ z`. A monoidal functor carries crossings
to crossings (`BraidedDualizability.Chain.conjMap`), and two crossings agree along morphisms of
the crossed objects when the evident square commutes (`BraidedDualizability.Chain.CrossesSquare`).
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {W : Type u₃} [Category.{v₃} W] [MonoidalCategory W]

/-- The image of a crossing under a monoidal functor, read between the images of the crossed
objects. -/
def conjMap (F : X ⥤ Y) [F.Monoidal] {z p : X} (f : z ⊗ p ⟶ p ⊗ z) :
    F.obj z ⊗ F.obj p ⟶ F.obj p ⊗ F.obj z :=
  μ F z p ≫ F.map f ≫ δ F p z

/-- The crossings `f` and `g` agree along `e` and `d`. -/
def CrossesSquare {z z' p p' : X} (e : z ⟶ z') (d : p ⟶ p') (f : z ⊗ p ⟶ p ⊗ z)
    (g : z' ⊗ p' ⟶ p' ⊗ z') : Prop :=
  f ≫ (d ⊗ₘ e) = (e ⊗ₘ d) ≫ g

/-- A crossing agrees with itself along identities. -/
theorem CrossesSquare.refl {z p : X} (f : z ⊗ p ⟶ p ⊗ z) : CrossesSquare (𝟙 z) (𝟙 p) f f := by
  simp [CrossesSquare]

/-- Agreement of crossings composes. -/
theorem CrossesSquare.comp {z z' z'' p p' p'' : X} {e : z ⟶ z'} {e' : z' ⟶ z''} {d : p ⟶ p'}
    {d' : p' ⟶ p''} {f : z ⊗ p ⟶ p ⊗ z} {g : z' ⊗ p' ⟶ p' ⊗ z'}
    {h : z'' ⊗ p'' ⟶ p'' ⊗ z''} (h₁ : CrossesSquare e d f g) (h₂ : CrossesSquare e' d' g h) :
    CrossesSquare (e ≫ e') (d ≫ d') f h := by
  unfold CrossesSquare at *
  rw [← tensorHom_comp_tensorHom, reassoc_of% h₁, h₂, tensorHom_comp_tensorHom_assoc]

/-- Agreement of crossings along isomorphisms is symmetric. -/
theorem CrossesSquare.symm {z z' p p' : X} {e : z ≅ z'} {d : p ≅ p'} {f : z ⊗ p ⟶ p ⊗ z}
    {g : z' ⊗ p' ⟶ p' ⊗ z'} (h : CrossesSquare e.hom d.hom f g) :
    CrossesSquare e.inv d.inv g f := by
  unfold CrossesSquare at *
  have := (e.inv ⊗ₘ d.inv) ≫= (h =≫ (d.inv ⊗ₘ e.inv))
  simpa using this.symm

/-- Monoidal functors preserve the agreement of crossings. -/
theorem CrossesSquare.map (F : X ⥤ Y) [F.Monoidal] {z z' p p' : X} {e : z ⟶ z'} {d : p ⟶ p'}
    {f : z ⊗ p ⟶ p ⊗ z} {g : z' ⊗ p' ⟶ p' ⊗ z'} (h : CrossesSquare e d f g) :
    CrossesSquare (F.map e) (F.map d) (conjMap F f) (conjMap F g) := by
  unfold CrossesSquare at *
  simp only [conjMap, Category.assoc]
  rw [δ_natural, μ_natural_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, h]

/-- A monoidal isomorphism of functors intertwines the images of a crossing. -/
theorem CrossesSquare.natTrans {F G : X ⥤ Y} [F.Monoidal] [G.Monoidal] (θ : F ⟶ G)
    [NatTrans.IsMonoidal θ] {z p : X} (f : z ⊗ p ⟶ p ⊗ z) :
    CrossesSquare (θ.app z) (θ.app p) (conjMap F f) (conjMap G f) := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := θ) z p
  have h₂ : δ F p z ≫ (θ.app p ⊗ₘ θ.app z) = θ.app (p ⊗ z) ≫ δ G p z := by
    rw [← cancel_epi (μ F p z), Functor.Monoidal.μ_δ_assoc,
      NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  unfold CrossesSquare
  simp only [conjMap, Category.assoc]
  rw [h₂, θ.naturality_assoc, reassoc_of% h₁]

/-- The image under a composite is the image of the image. -/
theorem conjMap_comp (F : X ⥤ Y) [F.Monoidal] (G : Y ⥤ W) [G.Monoidal] {z p : X}
    (f : z ⊗ p ⟶ p ⊗ z) : conjMap (F ⋙ G) f = conjMap G (conjMap F f) := by
  simp [conjMap]

/-- The crossing of a tensor product of two crossed objects, one after the other. -/
def tensorCross {z z' p : X} (f : z ⊗ p ⟶ p ⊗ z) (g : z' ⊗ p ⟶ p ⊗ z') :
    (z ⊗ z') ⊗ p ⟶ p ⊗ (z ⊗ z') :=
  (α_ z z' p).hom ≫ z ◁ g ≫ (α_ z p z').inv ≫ f ▷ z' ≫ (α_ p z z').hom

/-- The crossing past a tensor product of two objects, one after the other. -/
def crossPair {z p q : X} (f : z ⊗ p ⟶ p ⊗ z) (g : z ⊗ q ⟶ q ⊗ z) :
    z ⊗ (p ⊗ q) ⟶ (p ⊗ q) ⊗ z :=
  (α_ z p q).inv ≫ f ▷ q ≫ (α_ p z q).hom ≫ p ◁ g ≫ (α_ p q z).inv

/-- The agreement of crossings is compatible with tensor products of the crossed objects. -/
theorem CrossesSquare.tensor {a a' b b' p p' : X} {e : a ⟶ b} {e' : a' ⟶ b'} {d : p ⟶ p'}
    {f : a ⊗ p ⟶ p ⊗ a} {f' : a' ⊗ p ⟶ p ⊗ a'} {g : b ⊗ p' ⟶ p' ⊗ b}
    {g' : b' ⊗ p' ⟶ p' ⊗ b'} (h : CrossesSquare e d f g) (h' : CrossesSquare e' d f' g') :
    CrossesSquare (e ⊗ₘ e') d (tensorCross f f') (tensorCross g g') := by
  unfold CrossesSquare at *
  simp only [tensorCross, Category.assoc]
  have e₁ : (e ⊗ₘ e' ⊗ₘ d) ≫ b ◁ g' = a ◁ f' ≫ (e ⊗ₘ d ⊗ₘ e') := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h',
      Category.comp_id, Category.id_comp]
  have e₂ : ((e ⊗ₘ d) ⊗ₘ e') ≫ g ▷ b' = f ▷ a' ≫ ((d ⊗ₘ e) ⊗ₘ e') := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  rw [associator_naturality_assoc, reassoc_of% e₁, associator_inv_naturality_assoc,
    reassoc_of% e₂, associator_naturality]

/-- A monoidal functor carries the crossing of a tensor product to that of the images. -/
theorem conjMap_tensorCross (F : X ⥤ Y) [F.Monoidal] {z z' p : X} (f : z ⊗ p ⟶ p ⊗ z)
    (g : z' ⊗ p ⟶ p ⊗ z') :
    CrossesSquare (μ F z z') (𝟙 (F.obj p)) (tensorCross (conjMap F f) (conjMap F g))
      (conjMap F (tensorCross f g)) := by
  unfold CrossesSquare
  simp only [tensorCross, conjMap, id_tensorHom, tensorHom_id, Functor.map_comp, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Category.comp_id]

/-- The agreement of crossings at a tensor product follows from the agreement at the factors
when the two families of crossings and the morphisms are multiplicative. -/
theorem CrossesSquare.of_tensor {a a' a'' b b' b'' p : X} {f : a ⊗ p ⟶ p ⊗ a}
    {f' : a' ⊗ p ⟶ p ⊗ a'} {f'' : a'' ⊗ p ⟶ p ⊗ a''} {g : b ⊗ p ⟶ p ⊗ b}
    {g' : b' ⊗ p ⟶ p ⊗ b'} {g'' : b'' ⊗ p ⟶ p ⊗ b''} {μ₁ : a ⊗ a' ⟶ a''} [Epi (μ₁ ▷ p)]
    {μ₂ : b ⊗ b' ⟶ b''} {e : a ⟶ b} {e' : a' ⟶ b'} {e'' : a'' ⟶ b''}
    (hμ₁ : CrossesSquare μ₁ (𝟙 p) (tensorCross f f') f'')
    (hμ₂ : CrossesSquare μ₂ (𝟙 p) (tensorCross g g') g'') (h : CrossesSquare e (𝟙 p) f g)
    (h' : CrossesSquare e' (𝟙 p) f' g') (he : μ₁ ≫ e'' = (e ⊗ₘ e') ≫ μ₂) :
    CrossesSquare e'' (𝟙 p) f'' g'' := by
  have h₁ := (h.tensor h').comp hμ₂
  rw [← he] at h₁
  unfold CrossesSquare at *
  simp only [id_tensorHom, tensorHom_id, Category.comp_id] at *
  rw [← cancel_epi (μ₁ ▷ p), ← reassoc_of% hμ₁, ← MonoidalCategory.whiskerLeft_comp, h₁,
    comp_whiskerRight, Category.assoc]

/-- A monoidal functor carries the unit isomorphism past an object to that past its image. -/
theorem conjMap_unit (F : X ⥤ Y) [F.Monoidal] (p : X) :
    CrossesSquare (η F) (𝟙 (F.obj p)) (conjMap F ((λ_ p).hom ≫ (ρ_ p).inv))
      ((λ_ (F.obj p)).hom ≫ (ρ_ (F.obj p)).inv) := by
  unfold CrossesSquare
  simp only [conjMap, id_tensorHom, tensorHom_id, Functor.map_comp, Category.assoc]
  simp

section Center

/-- The crossing of the image of an object of the centre by its half-braiding is natural. -/
theorem crossesSquare_halfBraiding {Z Z' : Center X} (φ : Z ⟶ Z') (p : X) :
    CrossesSquare φ.f (𝟙 p) (Z.2.β p).hom (Z'.2.β p).hom := by
  unfold CrossesSquare
  rw [id_tensorHom, tensorHom_id]
  exact (φ.comm p).symm

/-- The half-braiding of an object of the centre is natural in the crossed object. -/
theorem crossesSquare_halfBraiding_natural (Z : Center X) {p p' : X} (g : p ⟶ p') :
    CrossesSquare (𝟙 Z.1) g (Z.2.β p).hom (Z.2.β p').hom := by
  unfold CrossesSquare
  rw [id_tensorHom, tensorHom_id]
  exact (Z.2.naturality g).symm

/-- The half-braiding of a tensor product in the centre is the crossing one after the other. -/
theorem tensorCross_halfBraiding (Z Z' : Center X) (p : X) :
    tensorCross (Z.2.β p).hom (Z'.2.β p).hom = ((Z ⊗ Z').2.β p).hom := by
  simp [tensorCross]

end Center

section Braided

variable [BraidedCategory X]

/-- The braiding agrees with itself along all morphisms. -/
theorem CrossesSquare.braiding {z z' p p' : X} (e : z ⟶ z') (d : p ⟶ p') :
    CrossesSquare e d (β_ z p).hom (β_ z' p').hom :=
  (BraidedCategory.braiding_naturality e d).symm

/-- The inverse braiding agrees with itself along all morphisms. -/
theorem CrossesSquare.braiding_inv {z z' p p' : X} (e : z ⟶ z') (d : p ⟶ p') :
    CrossesSquare e d (β_ p z).inv (β_ p' z').inv := by
  unfold CrossesSquare
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  exact BraidedCategory.braiding_naturality d e

/-- Crossing by the braiding past both factors is the braiding. -/
theorem crossPair_braiding (z p q : X) :
    crossPair (β_ z p).hom (β_ z q).hom = (β_ z (p ⊗ q)).hom :=
  (BraidedCategory.braiding_tensor_right_hom z p q).symm

/-- Crossing by the inverse braiding past both factors is the inverse braiding. -/
theorem crossPair_braiding_inv (z p q : X) :
    crossPair (β_ p z).inv (β_ q z).inv = (β_ (p ⊗ q) z).inv := by
  rw [BraidedCategory.braiding_tensor_left_inv]
  rfl

/-- In a product of two tensor factors, crossing an object standing in the first factor past a
pair is crossing it past the first member and then by the inverse braiding past the second. -/
theorem conjMap_tensor_left {z p : X} (f : z ⊗ p ⟶ p ⊗ z) (q : X) :
    CrossesSquare (ρ_ z).hom (𝟙 (p ⊗ q))
      (conjMap (tensor X) (z := (z, 𝟙_ X)) (p := (p, q)) (Prod.mkHom f (β_ (𝟙_ X) q).hom))
      (crossPair f (β_ q z).inv) := by
  unfold CrossesSquare
  simp only [conjMap, crossPair, tensor_μ, tensor_δ, tensorμ, tensorδ, tensor_map,
    braiding_tensorUnit_left,
    tensorHom_def]
  monoidal

/-- In a product of two tensor factors, crossing an object standing in the second factor past a
pair is crossing it by the braiding past the first member and then past the second. -/
theorem conjMap_tensor_right {w q : X} (g : w ⊗ q ⟶ q ⊗ w) (p : X) :
    CrossesSquare (λ_ w).hom (𝟙 (p ⊗ q))
      (conjMap (tensor X) (z := (𝟙_ X, w)) (p := (p, q)) (Prod.mkHom (β_ (𝟙_ X) p).hom g))
      (crossPair (β_ w p).hom g) := by
  unfold CrossesSquare
  simp only [conjMap, crossPair, tensor_μ, tensor_δ, tensorμ, tensorδ, tensor_map,
    braiding_tensorUnit_left, braiding_inv_tensorUnit_right,
    tensorHom_def]
  monoidal

/-- In a product of two tensor factors, crossing a pair past a pair is crossing the second
member, by the braiding past the first factor and then past the second, and then the first
member, past the first factor and then by the inverse braiding past the second. -/
theorem conjMap_tensor_pair {a b p q : X} (f : a ⊗ p ⟶ p ⊗ a) (g : b ⊗ q ⟶ q ⊗ b) :
    conjMap (tensor X) (z := (a, b)) (p := (p, q)) (Prod.mkHom f g) =
      tensorCross (crossPair f (β_ q a).inv) (crossPair (β_ b p).hom g) := by
  simp only [conjMap, crossPair, tensorCross, tensor_μ, tensor_δ, tensorμ, tensorδ, tensor_map]
  dsimp [tensor]
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b p).hom ▷ q ⊗≫ ((a ⊗ p) ◁ g ≫ f ▷ (q ⊗ b)) ⊗≫
        p ◁ (β_ q a).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, tensorHom_def]; monoidal
    _ = _ := by monoidal

end Braided

end BraidedDualizability.Chain
