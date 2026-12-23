import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

namespace PseudofunctorAgreement

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The source's associativity hexagon, in the source's orientation: for a `Pseudofunctor` `F`
with `φ_{g,f} = (F.mapComp f g).inv`, the two pastings from `(Fh ∘ Fg) ∘ Ff` to `F(h ∘ (g ∘ f))`
agree: `φ ∘ (1_{Fh} ∗ φ) ∘ a^B` equals `F(a^A) ∘ φ ∘ (φ ∗ 1_{Ff})`. Here the source's
`(Fh ∘ Fg) ∘ Ff` is `F.map f ≫ (F.map g ≫ F.map h)` and `a` is `(α_ ..).inv`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. A.5.
Catalogue: qt-def-2-functor-pseudofunctor-between-bicategories. -/
theorem homomorphism_hexagon (F : Pseudofunctor B C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv ≫ F.map₂ (α_ f g h).inv =
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
        (F.mapComp (f ≫ g) h).inv := by
  rw [Pseudofunctor.mapComp_assoc_right_inv_assoc]
  simp only [PrelaxFunctor.map₂_hom_inv, Category.comp_id]

/-- The source's unit square for `r`: for `f : a ⟶ b` (the source's `f ∘ I_a`), the pasting
`F(r^A) ∘ φ ∘ (1_{Ff} ∗ φ_a)` from `Ff ∘ I_{Fa}` to `Ff` is `r^B`. Here `r` is `λ_`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. A.5.
Catalogue: qt-def-2-functor-pseudofunctor-between-bicategories. -/
theorem homomorphism_unit_r (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom =
      (λ_ (F.map f)).hom := by
  rw [Pseudofunctor.mapComp_id_left_inv]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, PrelaxFunctor.map₂_inv_hom,
    Category.comp_id]

/-- The source's unit square for `ℓ`: for `f : a ⟶ b` (the source's `I_b ∘ f`), the pasting
`F(ℓ^A) ∘ φ ∘ (φ_b ∗ 1_{Ff})` from `I_{Fb} ∘ Ff` to `Ff` is `ℓ^B`. Here `ℓ` is `ρ_`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. A.5.
Catalogue: qt-def-2-functor-pseudofunctor-between-bicategories. -/
theorem homomorphism_unit_l (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv ≫ F.map₂ (ρ_ f).hom =
      (ρ_ (F.map f)).hom := by
  rw [Pseudofunctor.mapComp_id_right_inv]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, PrelaxFunctor.map₂_inv_hom,
    Category.comp_id]

/-- A homomorphism in the source's sense, a lax functor `F` whose `φ_{g,f} = F.mapComp f g` and
`φ_a = F.mapId a` are invertible (the inverses given by `h : F.PseudoCore`), is the
`Pseudofunctor` `mkOfLax F h`, and that `Pseudofunctor` gives back `F` with the same `φ`'s:
`(mkOfLax F h).toLax = F`, so `((mkOfLax F h).mapComp f g).inv = F.mapComp f g` and
`((mkOfLax F h).mapId a).inv = F.mapId a`. This pins the orientation: the source's `φ` is the
inverse of Mathlib's `mapComp`, `mapId`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. A.5.
Catalogue: qt-def-2-functor-pseudofunctor-between-bicategories. -/
theorem mkOfLax_toLax (F : LaxFunctor B C) (h : F.PseudoCore) :
    (Pseudofunctor.mkOfLax F h).toLax = F ∧
      (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
        ((Pseudofunctor.mkOfLax F h).mapComp f g).inv = F.mapComp f g) ∧
      ∀ a : B, ((Pseudofunctor.mkOfLax F h).mapId a).inv = F.mapId a := by
  refine ⟨?_, fun f g => h.mapCompIso_inv f g, fun a => h.mapIdIso_inv⟩
  cases F
  dsimp [Pseudofunctor.toLax, Pseudofunctor.mkOfLax]
  congr
  · funext a
    exact h.mapIdIso_inv
  · funext a b c f g
    exact h.mapCompIso_inv f g

/-- Every `Pseudofunctor` `P` is a homomorphism in the source's sense: its lax functor `P.toLax`
(with `φ`'s `(P.mapComp f g).inv`, `(P.mapId a).inv`) has invertible `φ`'s, and for every
choice `h` of their inverses, `mkOfLax P.toLax h = P`. So nothing of `P` lies outside the
source's data `(F, F_{ab}, φ_{abc}, φ_a)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. A.5.
Catalogue: qt-def-2-functor-pseudofunctor-between-bicategories. -/
theorem eq_mkOfLax_toLax (P : Pseudofunctor B C) :
    Nonempty P.toLax.PseudoCore ∧
      ∀ h : P.toLax.PseudoCore, Pseudofunctor.mkOfLax P.toLax h = P := by
  refine ⟨⟨{ mapIdIso := P.mapId, mapCompIso := P.mapComp }⟩, fun h => ?_⟩
  cases P
  dsimp [Pseudofunctor.toLax, Pseudofunctor.mkOfLax]
  congr
  · funext a
    exact Iso.ext_inv h.mapIdIso_inv
  · funext a b c f g
    exact Iso.ext_inv (h.mapCompIso_inv f g)

end PseudofunctorAgreement
