/-
The smash product of symmetric spectra as a functor, with its unit and its symmetry.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.FlatObject
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Exists
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Symmetry

/-!
# The smash product of symmetric spectra as a functor

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.smashFunctor`: the smash product as a functor of both entries.
* `ComplementaryLemmas.SymmetricSmash.symmetry`: `X ∧ Y ≅ Y ∧ X`.
* `ComplementaryLemmas.SymmetricSmash.unitor`: `S ∧ X ≅ X`.
* `ComplementaryLemmas.SymmetricSmash.zeroIso`: `∗ ∧ X ≅ ∗`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.SymmetricSpectrum FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {X X' X'' Y Y' Z : SSet.SymmetricSpectrum.{u}}

/-- A morphism commutes with the permutations, read on simplices. -/
theorem hom_act_apply (f : X ⟶ Y) (n : ℕ) (γ : Equiv.Perm (Fin n)) (j : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj j) :
    (Hom.app f n).app j ((X.act n γ).hom.app j x) = (Y.act n γ).hom.app j ((Hom.app f n).app j x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.act f n γ) j) x

/-- The bimorphism `(x, y) ↦ b(f x, y)`. -/
def precompLeft (b : Bimorphism X' Y Z) (f : X ⟶ X') : Bimorphism X Y Z where
  b p q k h := (Hom.app f p ▷ Y.X q) ≫ b.b p q k h
  base_left p q k h := by
    rw [← comp_whiskerRight_assoc, Hom.base f p, b.base_left]
  base_right p q k h := by
    rw [whisker_exchange_assoc, b.base_right, comp_toUnit_assoc]
  equivariant p q k h γ τ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (b.equivariant p q k h γ τ) j) ⟨(Hom.app f p).app j x, y⟩)
    exact congrArg (fun z => (b.b p q k h).app j ⟨z, (Y.act q τ).hom.app j y⟩)
      (hom_act_apply f p γ j x)
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_right p q) j)
      ⟨(Hom.app f p).app j x, y, t⟩
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_left p q) j)
      ⟨⟨(Hom.app f p).app j x, y⟩, t⟩).trans ?_
    exact congrArg (fun z => (Z.act _ _).hom.app j ((b.b (p + 1) q (p + q + 1) _).app j ⟨z, y⟩))
      (SymmetricRing.hom_σ_apply f p j x t).symm

/-- The maps out of a smash product are the bimorphisms. -/
def homEquiv (X Y Z : SSet.SymmetricSpectrum.{u}) : (smash X Y ⟶ Z) ≃ Bimorphism X Y Z :=
  (bimorphisms X Y).corepresentableBy.homEquiv

variable (X Y) in
/-- The simplex `x ∧ y` of the smash product. -/
def pair {p q : ℕ} {j : SimplexCategoryᵒᵖ} (x : (X.X p).obj j) (y : (Y.X q).obj j) :
    ((smash X Y).X (p + q)).obj j :=
  (Bimorphism.b (smashBimorphism X Y) p q (p + q) rfl).app j ⟨x, y⟩

/-- The map of a bimorphism, read on simplices. -/
theorem homEquiv_symm_pair (b : Bimorphism X Y Z) {p q : ℕ} {j : SimplexCategoryᵒᵖ}
    (x : (X.X p).obj j) (y : (Y.X q).obj j) :
    (Hom.app ((homEquiv X Y Z).symm b) (p + q)).app j (pair X Y x y) =
      (b.b p q (p + q) rfl).app j ⟨x, y⟩ := by
  have h : Bimorphism.comp (smashBimorphism X Y) ((homEquiv X Y Z).symm b) = b :=
    ((bimorphisms X Y).corepresentableBy.homEquiv_eq _).symm.trans (Equiv.apply_symm_apply _ b)
  exact congrArg (fun c : Bimorphism X Y Z => (c.b p q (p + q) rfl).app j ⟨x, y⟩) h

/-- Maps out of a smash product that agree on the simplices `x ∧ y` are equal. -/
theorem smash_hom_ext {f g : smash X Y ⟶ Z}
    (h : ∀ (p q : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X p).obj j) (y : (Y.X q).obj j),
      (Hom.app f (p + q)).app j (pair X Y x y) = (Hom.app g (p + q)).app j (pair X Y x y)) :
    f = g := by
  refine (homEquiv X Y Z).injective ?_
  refine ((bimorphisms X Y).corepresentableBy.homEquiv_eq f).trans
    (Eq.trans ?_ ((bimorphisms X Y).corepresentableBy.homEquiv_eq g).symm)
  exact SymmetricRing.bimorphism_ext fun p q j x y => h p q j x y

/-- The map `f ∧ Y : X ∧ Y ⟶ X' ∧ Y`. -/
def smashWhiskerRight (f : X ⟶ X') (Y : SSet.SymmetricSpectrum.{u}) : smash X Y ⟶ smash X' Y :=
  (homEquiv X Y _).symm (precompLeft (smashBimorphism X' Y) f)

theorem smashWhiskerRight_pair (f : X ⟶ X') {p q : ℕ} {j : SimplexCategoryᵒᵖ}
    (x : (X.X p).obj j) (y : (Y.X q).obj j) :
    (Hom.app (smashWhiskerRight f Y) (p + q)).app j (pair X Y x y) =
      pair X' Y ((Hom.app f p).app j x) y :=
  homEquiv_symm_pair _ x y

theorem smashWhiskerLeft_pair (g : Y ⟶ Y') {p q : ℕ} {j : SimplexCategoryᵒᵖ}
    (x : (X.X p).obj j) (y : (Y.X q).obj j) :
    (Hom.app (smashWhiskerLeft X g) (p + q)).app j (pair X Y x y) =
      pair X Y' x ((Hom.app g q).app j y) :=
  homEquiv_symm_pair _ x y

theorem comp_app_apply (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj j) :
    (Hom.app (f ≫ g) n).app j x = (Hom.app g n).app j ((Hom.app f n).app j x) :=
  rfl

theorem id_app_apply (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j) :
    (Hom.app (𝟙 X) n).app j x = x :=
  rfl

theorem smashWhiskerLeft_id (X Y : SSet.SymmetricSpectrum.{u}) :
    smashWhiskerLeft X (𝟙 Y) = 𝟙 (smash X Y) :=
  smash_hom_ext fun _ _ _ x y => by rw [smashWhiskerLeft_pair, id_app_apply, id_app_apply]

theorem smashWhiskerLeft_comp (X : SSet.SymmetricSpectrum.{u})
    {Y Y' Y'' : SSet.SymmetricSpectrum.{u}} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    smashWhiskerLeft X (f ≫ g) = smashWhiskerLeft X f ≫ smashWhiskerLeft X g :=
  smash_hom_ext fun _ _ _ x y => by
    rw [comp_app_apply, smashWhiskerLeft_pair, smashWhiskerLeft_pair, smashWhiskerLeft_pair,
      comp_app_apply]

theorem smashWhiskerRight_id (X Y : SSet.SymmetricSpectrum.{u}) :
    smashWhiskerRight (𝟙 X) Y = 𝟙 (smash X Y) :=
  smash_hom_ext fun _ _ _ x y => by rw [smashWhiskerRight_pair, id_app_apply, id_app_apply]

theorem smashWhiskerRight_comp (f : X ⟶ X') (g : X' ⟶ X'') (Y : SSet.SymmetricSpectrum.{u}) :
    smashWhiskerRight (f ≫ g) Y = smashWhiskerRight f Y ≫ smashWhiskerRight g Y :=
  smash_hom_ext fun _ _ _ x y => by
    rw [comp_app_apply, smashWhiskerRight_pair, smashWhiskerRight_pair, smashWhiskerRight_pair,
      comp_app_apply]

theorem smashWhisker_exchange (f : X ⟶ X') (g : Y ⟶ Y') :
    smashWhiskerLeft X g ≫ smashWhiskerRight f Y' =
      smashWhiskerRight f Y ≫ smashWhiskerLeft X' g :=
  smash_hom_ext fun _ _ _ x y => by
    rw [comp_app_apply, comp_app_apply, smashWhiskerLeft_pair, smashWhiskerRight_pair,
      smashWhiskerRight_pair, smashWhiskerLeft_pair]

/-- **The smash product of symmetric spectra** as a functor of both entries. -/
def smashFunctor : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} ⥤
    SSet.SymmetricSpectrum.{u} where
  obj X :=
    { obj Y := smash X Y
      map g := smashWhiskerLeft X g
      map_id Y := smashWhiskerLeft_id X Y
      map_comp f g := smashWhiskerLeft_comp X f g }
  map f :=
    { app Y := smashWhiskerRight f Y
      naturality _ _ g := smashWhisker_exchange f g }
  map_id X := NatTrans.ext (funext fun Y => smashWhiskerRight_id X Y)
  map_comp f g := NatTrans.ext (funext fun Y => smashWhiskerRight_comp f g Y)

/-! ### The symmetry -/

variable (X Y) in
/-- The universal bimorphism `(x, y) ↦ x ∧ y`. -/
def univ : Bimorphism X Y (smash X Y) :=
  smashBimorphism X Y

theorem univ_comp_symm (b : Bimorphism X Y Z) : (univ X Y).comp ((homEquiv X Y Z).symm b) = b :=
  SymmetricRing.bimorphism_ext fun _ _ _ x y => homEquiv_symm_pair b x y

/-- Maps out of a smash product that give the same bimorphism are equal. -/
theorem hom_ext_univ {f g : smash X Y ⟶ Z} (h : (univ X Y).comp f = (univ X Y).comp g) : f = g :=
  smash_hom_ext fun p q j x y =>
    congrArg (fun c : Bimorphism X Y Z => (c.b p q (p + q) rfl).app j ⟨x, y⟩) h

theorem comp_comp {W : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z) (f : Z ⟶ W) {W' : _}
    (g : W ⟶ W') : b.comp (f ≫ g) = (b.comp f).comp g :=
  SymmetricRing.bimorphism_ext fun _ _ _ _ _ => rfl

theorem swap_comp (b : Bimorphism X Y Z) {W : SSet.SymmetricSpectrum.{u}} (f : Z ⟶ W) :
    SymmetricRing.swap (b.comp f) = (SymmetricRing.swap b).comp f :=
  SymmetricRing.bimorphism_ext fun _ _ _ _ _ => (hom_act_apply f _ _ _ _).symm

/-- The map `X ∧ Y ⟶ Y ∧ X`. -/
def symmetryHom (X Y : SSet.SymmetricSpectrum.{u}) : smash X Y ⟶ smash Y X :=
  (homEquiv X Y _).symm (SymmetricRing.swap (univ Y X))

theorem univ_comp_symmetryHom (X Y : SSet.SymmetricSpectrum.{u}) :
    (univ X Y).comp (symmetryHom X Y) = SymmetricRing.swap (univ Y X) :=
  univ_comp_symm _

theorem symmetryHom_comp (X Y : SSet.SymmetricSpectrum.{u}) :
    symmetryHom X Y ≫ symmetryHom Y X = 𝟙 (smash X Y) :=
  hom_ext_univ <| by
    rw [comp_comp, univ_comp_symmetryHom, ← swap_comp, univ_comp_symmetryHom,
      SymmetricRing.swap_swap]
    exact SymmetricRing.bimorphism_ext fun _ _ _ _ _ => rfl

theorem smashWhiskerLeft_symmetryHom (X : SSet.SymmetricSpectrum.{u}) (g : Y ⟶ Y') :
    smashWhiskerLeft X g ≫ symmetryHom X Y' = symmetryHom X Y ≫ smashWhiskerRight g X := by
  have h₁ : (univ X Y).comp (smashWhiskerLeft X g) = (univ X Y').precompRight g := univ_comp_symm _
  have h₂ : (univ Y X).comp (smashWhiskerRight g X) = precompLeft (univ Y' X) g := univ_comp_symm _
  have h₃ : ((univ X Y').precompRight g).comp (symmetryHom X Y') =
      ((univ X Y').comp (symmetryHom X Y')).precompRight g :=
    SymmetricRing.bimorphism_ext fun _ _ _ _ _ => rfl
  refine hom_ext_univ ?_
  rw [comp_comp, comp_comp, h₁, h₃, univ_comp_symmetryHom, univ_comp_symmetryHom, ← swap_comp, h₂]
  exact SymmetricRing.bimorphism_ext fun _ _ _ _ _ => rfl

theorem smashWhiskerRight_symmetryHom (f : X ⟶ X') (Y : SSet.SymmetricSpectrum.{u}) :
    smashWhiskerRight f Y ≫ symmetryHom X' Y = symmetryHom X Y ≫ smashWhiskerLeft Y f := by
  have h := smashWhiskerLeft_symmetryHom Y f
  calc smashWhiskerRight f Y ≫ symmetryHom X' Y
      = symmetryHom X Y ≫ (symmetryHom Y X ≫ smashWhiskerRight f Y) ≫ symmetryHom X' Y := by
        rw [Category.assoc, ← Category.assoc (symmetryHom X Y), symmetryHom_comp, Category.id_comp]
    _ = symmetryHom X Y ≫ smashWhiskerLeft Y f := by
        rw [← h, Category.assoc, symmetryHom_comp, Category.comp_id]

/-- The smash product is symmetric: `X ∧ Y ≅ Y ∧ X`, naturally in both entries. -/
def symmetry : smashFunctor.{u} ≅ smashFunctor.flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => ⟨symmetryHom X Y, symmetryHom Y X, symmetryHom_comp X Y, symmetryHom_comp Y X⟩)
    (fun g => smashWhiskerLeft_symmetryHom X g))
    (fun f => NatTrans.ext (funext fun Y => smashWhiskerRight_symmetryHom f Y))

/-! ### The unit -/

theorem toHom_comp (b : Bimorphism X sphereSpectrum.{u} Y) (f : Y ⟶ Z) :
    SymmetricRing.toHom (b.comp f) = SymmetricRing.toHom b ≫ f :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

theorem toHom_ofHom (f : X ⟶ Z) : SymmetricRing.toHom (SymmetricRing.ofHom f) = f :=
  SymmetricRing.bimorphismSphereEquiv.apply_symm_apply f

theorem toHom_precompLeft (b : Bimorphism Y sphereSpectrum.{u} Z) (f : X ⟶ Y) :
    SymmetricRing.toHom (precompLeft b f) = f ≫ SymmetricRing.toHom b :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- Maps out of `X ∧ S` are determined on the simplices `x ∧ ⋆`. -/
theorem hom_ext_toHom {f g : smash X sphereSpectrum.{u} ⟶ Z}
    (h : SymmetricRing.toHom (univ X sphereSpectrum.{u}) ≫ f =
      SymmetricRing.toHom (univ X sphereSpectrum.{u}) ≫ g) : f = g :=
  hom_ext_univ <| SymmetricRing.bimorphismSphereEquiv.injective <|
    (toHom_comp _ f).trans (h.trans (toHom_comp _ g).symm)

/-- The sphere spectrum is a unit: `X ∧ S ≅ X`. -/
def rightUnitIso (X : SSet.SymmetricSpectrum.{u}) : smash X sphereSpectrum.{u} ≅ X where
  hom := (homEquiv X sphereSpectrum.{u} X).symm (SymmetricRing.ofHom (𝟙 X))
  inv := SymmetricRing.toHom (univ X sphereSpectrum.{u})
  hom_inv_id := hom_ext_toHom <| by
    rw [← Category.assoc, ← toHom_comp, univ_comp_symm, toHom_ofHom, Category.id_comp,
      Category.comp_id]
  inv_hom_id := by
    rw [← toHom_comp, univ_comp_symm, toHom_ofHom]

theorem smashWhiskerRight_rightUnitIso (f : X ⟶ Y) :
    smashWhiskerRight f sphereSpectrum.{u} ≫ (rightUnitIso Y).hom = (rightUnitIso X).hom ≫ f := by
  have h : (univ X sphereSpectrum.{u}).comp (smashWhiskerRight f sphereSpectrum.{u}) =
      precompLeft (univ Y sphereSpectrum.{u}) f := univ_comp_symm _
  have e (W : SSet.SymmetricSpectrum.{u}) :
      SymmetricRing.toHom (univ W sphereSpectrum.{u}) ≫ (rightUnitIso W).hom = 𝟙 W :=
    (rightUnitIso W).inv_hom_id
  refine hom_ext_toHom ?_
  rw [← Category.assoc, ← toHom_comp, h, toHom_precompLeft, Category.assoc, e, Category.comp_id,
    ← Category.assoc, e, Category.id_comp]

/-- The sphere spectrum is a unit: `S ∧ X ≅ X`, naturally in `X`. -/
def unitor : smashFunctor.{u}.obj sphereSpectrum.{u} ≅ 𝟭 _ :=
  symmetry.app sphereSpectrum.{u} ≪≫ NatIso.ofComponents rightUnitIso
    (fun f => smashWhiskerRight_rightUnitIso f)

/-! ### The trivial spectrum -/

/-- The map to the trivial spectrum. -/
def toTrivial (X : SSet.SymmetricSpectrum.{u}) : X ⟶ SSet.SymmetricSpectrum.trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

theorem trivial_hom_ext {f g : SSet.SymmetricSpectrum.trivial.{u} ⟶ X} : f = g :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun n =>
    ((Category.id_comp _).symm.trans (Hom.base f n)).trans
      ((Category.id_comp _).symm.trans (Hom.base g n)).symm)

/-- A simplex `∗ ∧ x` is the base point, so there is one map out of `∗ ∧ X`. -/
theorem smash_trivial_hom_ext {f g : smash SSet.SymmetricSpectrum.trivial.{u} X ⟶ Z} : f = g := by
  refine hom_ext_univ (SymmetricRing.bimorphism_ext fun p q j x y => ?_)
  exact (app_eq (((univ _ X).comp f).base_left p q _ rfl) j ⟨x, y⟩).trans
    (app_eq (((univ _ X).comp g).base_left p q _ rfl) j ⟨x, y⟩).symm

/-- `∗ ∧ X ≅ ∗`. -/
def zeroIso (X : SSet.SymmetricSpectrum.{u}) :
    smash SSet.SymmetricSpectrum.trivial.{u} X ≅ SSet.SymmetricSpectrum.trivial.{u} where
  hom := toTrivial _
  inv := fromTrivial _
  hom_inv_id := smash_trivial_hom_ext
  inv_hom_id := trivial_hom_ext

/-! ### Flat spectra -/

/-- Isomorphisms of symmetric spectra are levelwise isomorphisms. -/
instance isIso_app (f : X ⟶ Y) [IsIso f] (n : ℕ) : IsIso (Hom.app f n) :=
  ⟨Hom.app (inv f) n, congrArg (fun g : X ⟶ X => Hom.app g n) (IsIso.hom_inv_id f),
    congrArg (fun g : Y ⟶ Y => Hom.app g n) (IsIso.inv_hom_id f)⟩

/-- The sphere spectrum is flat. -/
theorem isFlat_sphereSpectrum : IsFlat sphereSpectrum.{u} := by
  intro X Y f _ _ h n
  have e : smashWhiskerLeft sphereSpectrum.{u} f =
      unitor.hom.app X ≫ f ≫ unitor.inv.app Y :=
    (NatIso.naturality_2 unitor f).symm
  rw [e]
  have := h n
  exact mono_comp (Hom.app (unitor.hom.app X) n) (Hom.app f n ≫ Hom.app (unitor.inv.app Y) n)

/-- The trivial spectrum is flat. -/
theorem isFlat_trivial : IsFlat SSet.SymmetricSpectrum.trivial.{u} := by
  intro X Y f _ _ _ n
  have e : smashWhiskerLeft SSet.SymmetricSpectrum.trivial.{u} f =
      (zeroIso X).hom ≫ (zeroIso Y).inv :=
    smash_trivial_hom_ext
  rw [e]
  infer_instance

end ComplementaryLemmas.SymmetricSmash
