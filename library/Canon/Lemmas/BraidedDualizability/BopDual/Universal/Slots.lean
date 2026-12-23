/-
Balanced transformations out of a chain of two module categories from their values on one slot.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Universal.Section
import Canon.Lemmas.BraidedDualizability.Dense.Basic
import Canon.PrTensor.Bimodule

/-!
# Transformations out of a chain

`ChainSlots σ U V` records how the acting category `W`, with generators `U`, the module category
`M`, with generators `V (a, d)`, and the section `σ` of the action on `N` fit in a chain of
two factors: isomorphisms of objects that move each slot to the first slot `V (a, d₀)`. Balanced
transformations of cocontinuous balanced functors are then the same as transformations of their
values at `(V (a, d₀), e)` (`ChainSlots.hom_ext`, `ChainSlots.exists_hom`).
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u v₀ u₀ v₁ u₁ v₂ u₂

variable {k : Type u} [Field k]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W]
  {M : Type (u + 1)} [Category.{u} M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [MonoidalLeftAction W N]
  {X : Type u₀} [Category.{v₀} X] {A : Type u₁} [Category.{v₁} A]
  {D : Type u₂} [Category.{v₂} D]

/-- An isomorphism in the acting category, acting on an object from the right. -/
@[simps]
def rightActIso (m : M) {w w' : W} (i : w ≅ w') : m ⊙ᵣ w ≅ m ⊙ᵣ w' where
  hom := m ⊴ᵣ i.hom
  inv := m ⊴ᵣ i.inv

/-- An isomorphism in the acting category, acting on an object from the left. -/
@[simps]
def leftActIso {w w' : W} (i : w ≅ w') (n : N) : w ⊙ₗ n ≅ w' ⊙ₗ n where
  hom := i.hom ⊵ₗ n
  inv := i.inv ⊵ₗ n

/-- The slots of a chain: generators `V (a, d)` of `M` that split as `V (a, d₀) ⊙ᵣ j d`, the
move of the second slot into the first one through the section `σ`, and the isomorphisms of
objects by which every place of a balanced functor reduces to these. -/
structure ChainSlots (σ : ActionSection W N) (U : X ⥤ W) (V : A × D ⥤ M) where
  /-- The middle slot of the acting category. -/
  j : D ⥤ W
  /-- The neutral value of the second slot. -/
  d₀ : D
  /-- The second slot comes from the acting category. -/
  split (a : A) (d : D) : V.obj (a, d) ≅ V.obj (a, d₀) ⊙ᵣ j.obj d
  /-- The splitting is natural. -/
  split_naturality {a a' : A} {d d' : D} (f : a ⟶ a') (g : d ⟶ d') :
    V.map (Prod.mkHom f g) ≫ (split a' d').hom =
      (split a d).hom ≫ (V.map (Prod.mkHom f (𝟙 d₀)) ⊙ᵣₘ j.map g)
  /-- The product of the two slots. -/
  mult : A × D ⥤ A
  /-- The middle slot slides into the first one. -/
  slide (a : A) (d : D) :
    V.obj (a, d₀) ⊙ᵣ σ.ι.obj (j.obj d ⊙ₗ σ.e) ≅ V.obj (mult.obj (a, d), d₀)
  /-- The slide is natural. -/
  slide_naturality {a a' : A} {d d' : D} (f : a ⟶ a') (g : d ⟶ d') :
    (V.map (Prod.mkHom f (𝟙 d₀)) ⊙ᵣₘ σ.ι.map (j.map g ⊵ₗ σ.e)) ≫ (slide a' d').hom =
      (slide a d).hom ≫ V.map (Prod.mkHom (mult.map (Prod.mkHom f g)) (𝟙 d₀))
  /-- The neutral value is a unit of the product. -/
  multUnit (a : A) : mult.obj (a, d₀) ≅ a
  /-- The unit law of the product is natural. -/
  multUnit_naturality {a a' : A} (f : a ⟶ a') :
    mult.map (Prod.mkHom f (𝟙 d₀)) ≫ (multUnit a').hom = (multUnit a).hom ≫ f
  /-- The object of the section at the neutral slot. -/
  n₀ : N
  /-- The neutral middle slot is a value of the section. -/
  unitIso : j.obj d₀ ≅ σ.ι.obj n₀
  /-- The values of the section are closed under tensor products. -/
  tensor_ι (n n' : N) : ∃ n'', Nonempty (σ.ι.obj n ⊗ σ.ι.obj n' ≅ σ.ι.obj n'')
  /-- The middle slots are closed under tensor products. -/
  tensor_j (d d' : D) : ∃ d'', Nonempty (j.obj d ⊗ j.obj d' ≅ j.obj d'')
  /-- A middle slot passes a value of the section that keeps the first slot. -/
  swap (d d' : D) : ∃ n d'', Nonempty (j.obj d ⊗ σ.ι.obj (j.obj d' ⊙ₗ σ.e) ≅
      σ.ι.obj n ⊗ j.obj d'') ∧
    ∀ a, ∃ a', Nonempty (V.obj (a, d₀) ⊙ᵣ σ.ι.obj n ≅ V.obj (a', d₀))
  /-- The generators are values of the section times middle slots. -/
  decompose (x : X) (n : N) :
    ∃ n' d, Nonempty (U.obj x ⊗ σ.ι.obj n ≅ σ.ι.obj n' ⊗ j.obj d)

namespace ChainSlots

variable {σ : ActionSection W N} {U : X ⥤ W} {V : A × D ⥤ M} (S : ChainSlots σ U V)

/-- The image of a morphism in the first slot. -/
abbrev fstMap {a a' : A} (f : a ⟶ a') : V.obj (a, S.d₀) ⟶ V.obj (a', S.d₀) :=
  V.map (Prod.mkHom f (𝟙 S.d₀))

/-- The image of an isomorphism in the first slot. -/
abbrev fstIso {a a' : A} (f : a ≅ a') : V.obj (a, S.d₀) ≅ V.obj (a', S.d₀) :=
  V.mapIso (Iso.prod f (Iso.refl S.d₀))

/-- The first slot respects composition. -/
theorem fstMap_comp {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a'') :
    S.fstMap (f ≫ g) = S.fstMap f ≫ S.fstMap g := by
  rw [fstMap, fstMap, fstMap, ← Functor.map_comp]
  exact congrArg V.map (Prod.ext rfl (Category.id_comp _).symm)

/-- The neutral middle slot as the value of the section at its own action on `e`. -/
def unitSlot : S.j.obj S.d₀ ≅ σ.ι.obj (S.j.obj S.d₀ ⊙ₗ σ.e) :=
  S.unitIso ≪≫ σ.ι.mapIso ((σ.iso S.n₀).symm ≪≫ leftActIso S.unitIso.symm σ.e)

/-- Acting on `e`, the neutral slot is the section isomorphism. -/
theorem unitSlot_hom :
    S.unitSlot.hom ⊵ₗ σ.e = (σ.iso (S.j.obj S.d₀ ⊙ₗ σ.e)).inv := by
  rw [← cancel_mono (σ.iso _).hom, Iso.inv_hom_id]
  simp only [unitSlot, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, leftActIso_hom,
    Functor.map_comp, MonoidalLeftAction.comp_actionHomLeft, Category.assoc, σ.iso_naturality]
  rw [reassoc_of% σ.iso_naturality (σ.iso S.n₀).inv, Iso.hom_inv_id_assoc]
  simp

/-- The automorphism of the first slot by which the slide is normalised. -/
def correction (a : A) : V.obj (a, S.d₀) ≅ V.obj (a, S.d₀) :=
  S.split a S.d₀ ≪≫
    rightActIso (V.obj (a, S.d₀)) S.unitSlot ≪≫
      S.slide a S.d₀ ≪≫ S.fstIso (S.multUnit a)

/-- The correction is natural. -/
theorem correction_naturality {a a' : A} (f : a ⟶ a') :
    S.fstMap f ≫ (S.correction a').hom = (S.correction a).hom ≫ S.fstMap f := by
  have h₁ : (V.map (Prod.mkHom f (𝟙 S.d₀)) ⊙ᵣₘ S.j.map (𝟙 S.d₀)) ≫
      (V.obj (a', S.d₀) ⊴ᵣ S.unitSlot.hom) =
        (V.obj (a, S.d₀) ⊴ᵣ S.unitSlot.hom) ≫
          (V.map (Prod.mkHom f (𝟙 S.d₀)) ⊙ᵣₘ σ.ι.map (S.j.map (𝟙 S.d₀) ⊵ₗ σ.e)) := by
    simp [MonoidalRightAction.action_exchange]
  have h₂ : V.map (Prod.mkHom (S.mult.map (Prod.mkHom f (𝟙 S.d₀))) (𝟙 S.d₀)) ≫
      S.fstMap (S.multUnit a').hom = S.fstMap (S.multUnit a).hom ≫ S.fstMap f := by
    rw [← S.fstMap_comp, S.multUnit_naturality, S.fstMap_comp]
  simp only [correction, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, rightActIso_hom,
    Iso.prod_hom, Iso.refl_hom]
  rw [reassoc_of% (S.split_naturality f (𝟙 S.d₀)), reassoc_of% h₁,
    reassoc_of% (S.slide_naturality f (𝟙 S.d₀)), h₂]

/-- The slide, normalised. -/
def slideIso (a : A) (d : D) :
    V.obj (a, S.d₀) ⊙ᵣ σ.ι.obj (S.j.obj d ⊙ₗ σ.e) ≅ V.obj (S.mult.obj (a, d), S.d₀) :=
  S.slide a d ≪≫ (S.correction _).symm

/-- The normalised slide is natural. -/
theorem slideIso_naturality {a a' : A} {d d' : D} (f : a ⟶ a') (g : d ⟶ d') :
    (V.map (Prod.mkHom f (𝟙 S.d₀)) ⊙ᵣₘ σ.ι.map (S.j.map g ⊵ₗ σ.e)) ≫ (S.slideIso a' d').hom =
      (S.slideIso a d).hom ≫ S.fstMap (S.mult.map (Prod.mkHom f g)) := by
  simp only [slideIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (S.slide_naturality f g)]
  have h := S.correction_naturality (S.mult.map (Prod.mkHom f g))
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- At the neutral slot the normalised slide is the unit law. -/
theorem split_slideIso (a : A) :
    (S.split a S.d₀).hom ≫ (V.obj (a, S.d₀) ⊴ᵣ S.unitSlot.hom) ≫ (S.slideIso a S.d₀).hom =
      S.fstMap (S.multUnit a).inv := by
  have h := S.correction_naturality (S.multUnit a).inv
  have h' : S.fstMap (S.multUnit a).hom ≫ S.fstMap (S.multUnit a).inv = 𝟙 _ := by
    rw [← S.fstMap_comp, Iso.hom_inv_id, fstMap]
    exact V.map_id _
  rw [← cancel_mono (S.correction _).hom, h]
  simp only [slideIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  change _ = ((S.split a S.d₀).hom ≫ (V.obj (a, S.d₀) ⊴ᵣ S.unitSlot.hom) ≫
    (S.slide a S.d₀).hom ≫ S.fstMap (S.multUnit a).hom) ≫ S.fstMap (S.multUnit a).inv
  simp only [Category.assoc, h', Category.comp_id]

end ChainSlots

end BraidedDualizability.BrDual
