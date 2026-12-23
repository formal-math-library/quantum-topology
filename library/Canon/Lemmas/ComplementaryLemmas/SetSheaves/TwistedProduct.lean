import Canon.Lemmas.ComplementaryLemmas.SetSheaves.Equivariant
import Canon.RepresentationTheory.GeometricLanglands.Satake

/-!
# Twisted products of families of modules

Let `K ⟶ G` be an injective map of functors of groups, and let `G` act on `Y`. A family `M` of
modules over `G/K` and a `K`-equivariant family `A` over `Y` have a twisted product, a family over
`G ×^K Y = G/K × Y`, with stalk `M(g K) ⊗ A(y)` at `[g, y]`.

## Main definitions

* `ComplementaryLemmas.SetSheaves.twistedProduct`: the twisted product.
* `ComplementaryLemmas.SetSheaves.twistedStalkIso`: the stalks of any twisted product.
* `ComplementaryLemmas.SetSheaves.grassmannianTwistedProduct k H`: the case of the affine Grassmannian.
-/

universe u v u₁

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace ComplementaryLemmas.SetSheaves

open ModuleFamilies ShriekSheafFormalism

attribute [local instance] objAction

section Tensor

variable {V : Type*} [Category V] [MonoidalCategory V] {A A' B B' C C' D : V}

theorem tensorHom_whiskerLeft_eq (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (a : B ⟶ C) (b : B' ⟶ C')
    (w : g ≫ b = a ≫ h) : (f ⊗ₘ g) ≫ A' ◁ b = A ◁ a ≫ (f ⊗ₘ h) := by
  rw [tensorHom_def, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, w]

theorem whiskerLeft_eqToHom_eq (hA : A = A') (hB : B = B') (f : B ⟶ C) (g : C ⟶ D) (f' : B' ⟶ D)
    (w : f ≫ g = eqToHom hB ≫ f') (h : A ⊗ B = A' ⊗ B') :
    A ◁ f ≫ (eqToHom hA ⊗ₘ g) = eqToHom h ≫ A' ◁ f' := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp] at w ⊢
  rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp, w]

end Tensor

variable {k : Type u} [CommRing k] {J : Type u₁} [Category.{v} J] {j : J}

/-- The isomorphism of stalks of a twisted product at `[l, y]`. -/
theorem balancedFibre_apply {K L Y X Z : J ⥤ Type u} [GrpObj K] [RightActObj K L] [ModObj K Y]
    (d : BalancedQuotient K L Y X Z) {N : (valueFormalism k j).D Z} {M : (valueFormalism k j).D X}
    {A : (valueFormalism k j).D Y} (e : ((valueFormalism k j).pull d.q).obj N ≅
      ((valueFormalism k j).pull (fst L Y)).obj (((valueFormalism k j).pull d.π).obj M) ⊗
        ((valueFormalism k j).pull (snd L Y)).obj A)
    {T : J ⥤ Type u} (l : T ⟶ L) (y : T ⟶ Y) (t : T.obj j) :
    (balancedFibre d e l y).hom t = e.hom (l.app j t, y.app j t) := by
  let φ : stalkAt N (d.q.app j (l.app j t, y.app j t)) ⟶
    stalkAt M (d.π.app j (l.app j t)) ⊗ stalkAt A (y.app j t) := e.hom (l.app j t, y.app j t)
  have : (balancedFibre d e l y).hom t =
      𝟙 _ ≫ φ ≫ (𝟙 _ ≫ ((𝟙 _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ 𝟙 _))) ≫ (𝟙 _ ▷ _) := rfl
  rw [this]
  simp only [Category.id_comp, Category.comp_id, id_tensorHom_id, id_whiskerRight]
  rfl

variable {K G : J ⥤ GrpCat.{u}} (i : K ⟶ G)

/-- The representative of a coset. -/
def representative (x : (cosetFunctor i).obj j) : G.obj j :=
  Quotient.out (show G.obj j ⧸ (i.app j).hom.range from x)

theorem toCosets_representative (x : (cosetFunctor i).obj j) :
    (toCosets i).app j (representative i x) = x :=
  Quotient.out_eq' _

theorem toCosets_mul (g : G.obj j) (a : K.obj j) :
    (toCosets i).app j (g * (i.app j).hom a) = (toCosets i).app j g :=
  QuotientGroup.mk_mul_of_mem g ⟨a, rfl⟩

/-- The element `a` of `K` with `g = s a`, for the representative `s` of the coset of `g`. -/
def offset (g : G.obj j) : K.obj j :=
  (exists_of_mk_eq i (toCosets_representative i ((toCosets i).app j g)).symm).choose

theorem representative_mul_offset (g : G.obj j) :
    representative i ((toCosets i).app j g) * (i.app j).hom (offset i g) = g :=
  (exists_of_mk_eq i (toCosets_representative i ((toCosets i).app j g)).symm).choose_spec

variable (hi : Function.Injective (i.app j).hom)

include hi in
theorem offset_mul (g : G.obj j) (a : K.obj j) :
    offset i (g * (i.app j).hom a) = offset i g * a := by
  refine hi (mul_left_cancel (a := representative i ((toCosets i).app j g)) ?_)
  rw [map_mul, ← mul_assoc, representative_mul_offset, ← toCosets_mul i g a,
    representative_mul_offset]

variable (Y : J ⥤ Type u) [ModObj (functorGrp G).X Y]

/-- `s⁻¹ g y = a y` for `g = s a`. -/
theorem offset_smul (g : G.obj j) (y : Y.obj j) :
    (i.app j).hom (offset i g) • y =
      (representative i ((toCosets i).app j g))⁻¹ • g • y := by
  conv_rhs => rw [← representative_mul_offset i g]
  rw [mul_smul, representative_mul_offset, inv_smul_smul]

theorem inv_offset_smul (g : G.obj j) (y : Y.obj j) :
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    (offset i g)⁻¹ • ((representative i ((toCosets i).app j g))⁻¹ • g • y : Y.obj j) = y := by
  let := Mod.scalarRestriction (functorGrpMap i) Y
  rw [← offset_smul]
  exact inv_smul_smul (offset i g) y

theorem representative_smul (g : G.obj j) (a : K.obj j) (y : Y.obj j) :
    ((representative i ((toCosets i).app j (g * (i.app j).hom a)))⁻¹ •
      (g * (i.app j).hom a) • y : Y.obj j) =
        (representative i ((toCosets i).app j g))⁻¹ • g • (i.app j).hom a • y := by
  rw [toCosets_mul, mul_smul]

variable (k j) in
/-- `(M ⊠ A)(x, z) = M(x) ⊗ A(s⁻¹ z)` for the representative `s` of the coset `x`. -/
def twistedFamily :
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    (valueFormalism k j).D (cosetFunctor i) ×
        (valueFormalism k j).CategoricalHecke (functorGrp K).X (X := Y) ⊤ ⥤
      (valueFormalism k j).D (cosetFunctor i ⊗ Y) :=
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  { obj p := fun z : (cosetFunctor i).obj j × Y.obj j =>
      stalkAt p.1 z.1 ⊗ stalk p.2 ((representative i z.1)⁻¹ • z.2 : Y.obj j)
    map {p p'} φ := fun z : (cosetFunctor i).obj j × Y.obj j =>
      (show ∀ x, stalkAt p.1 x ⟶ stalkAt p'.1 x from φ.1) z.1 ⊗ₘ
        mapStalk φ.2 ((representative i z.1)⁻¹ • z.2 : Y.obj j)
    map_id _ := funext fun _ => id_tensorHom_id _ _
    map_comp _ _ := funext fun _ => (tensorHom_comp_tensorHom _ _ _ _).symm }

/-- `A(s⁻¹ g y) ≅ A(y)` for the representative `s` of the coset of `g`. -/
def offsetIso :
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    ∀ (A : (valueFormalism k j).CategoricalHecke (functorGrp K).X (X := Y) ⊤) (g : G.obj j)
      (y : Y.obj j),
      stalk A ((representative i ((toCosets i).app j g))⁻¹ • g • y : Y.obj j) ≅ stalk A y :=
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  fun A g y =>
    { hom := stalkMap A (offset i g)⁻¹ _ y (inv_offset_smul i Y g y)
      inv := stalkMap A (offset i g) y _ (offset_smul i Y g y)
      hom_inv_id := (stalkMap_comp A _ _ _ _ _ _ _).trans
        (stalkMap_one A _ _ (one_smul _ _) _ (mul_inv_cancel _))
      inv_hom_id := (stalkMap_comp A _ _ _ _ _ _ _).trans
        (stalkMap_one A _ _ (one_smul _ _) _ (inv_mul_cancel _)) }

theorem offsetIso_naturality :
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    ∀ {A B : (valueFormalism k j).CategoricalHecke (functorGrp K).X (X := Y) ⊤} (φ : A ⟶ B)
      (g : G.obj j) (y : Y.obj j), mapStalk φ _ ≫ (offsetIso i Y B g y).hom =
        (offsetIso i Y A g y).hom ≫ mapStalk φ y :=
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  fun φ g y => mapStalk_stalkMap φ (offset i g)⁻¹ _ y (inv_offset_smul i Y g y)

include hi in
theorem offsetIso_smul :
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    ∀ (A : (valueFormalism k j).CategoricalHecke (functorGrp K).X (X := Y) ⊤) (g : G.obj j)
      (a : K.obj j) (y : Y.obj j),
      (offsetIso i Y A (g * (i.app j).hom a) y).hom ≫ stalkMap A a y (a • y) rfl =
        eqToHom (congrArg (stalk A) (representative_smul i Y g a y)) ≫
          (offsetIso i Y A g (a • y)).hom :=
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  fun A g a y => (stalkMap_comp A _ _ _ _ _ (inv_offset_smul i Y _ y) _).trans
    (stalkMap_congr A (by rw [offset_mul i hi, mul_inv_rev, mul_inv_cancel_left])
      (representative_smul i Y g a y) _)

variable (k j) in
/-- The twisted product of families of modules on the quotients of a functor of groups. -/
def twistedProduct :
    letI := rightTranslations i
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    (valueFormalism k j).TwistedProduct (cosetQuotient i Y) ⊤ :=
  letI := rightTranslations i
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  { obj := twistedFamily k j i Y
    pullIso := NatIso.ofComponents (fun p => Pi.isoMk fun z : G.obj j × Y.obj j =>
      whiskerLeftIso _ (offsetIso i Y p.2 z.1 z.2)) fun φ => funext fun z : G.obj j × Y.obj j =>
        tensorHom_whiskerLeft_eq _ _ _ _ _ (offsetIso_naturality i Y φ.2 z.1 z.2)
    pullIso_smul M A {T} l g y := funext fun t => by
      refine (congrArg₂ (fun a b => a ≫ b) (balancedFibre_apply (cosetQuotient i Y) _ _ _ t)
        (congrArg₂ (fun a b => a ⊗ₘ b) (eqToHom_stalk _ t) (hom_apply A g y _ rfl t))).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) (eqToHom_stalk _ t)
        (balancedFibre_apply (cosetQuotient i Y) _ _ _ t)).symm
      exact whiskerLeft_eqToHom_eq _ _ _ _ _
        (offsetIso_smul i hi Y A (l.app j t) (g.app j t) (y.app j t)) _ }

/-- Every twisted product has the stalk `M(x) ⊗ A(g⁻¹ z)` at `(x, z)`, for `g` in the coset `x`. -/
def twistedStalkIso {P : ObjectProperty ((valueFormalism k j).D Y)} :
    letI := rightTranslations i
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    ∀ (T : (valueFormalism k j).TwistedProduct (cosetQuotient i Y) P)
      (M : (valueFormalism k j).D (cosetFunctor i))
      (A : (valueFormalism k j).CategoricalHecke (functorGrp K).X P) (g : G.obj j) (z : Y.obj j),
      stalkAt (T.obj.obj (M, A)) ((toCosets i).app j g, z) ≅
        stalkAt M ((toCosets i).app j g) ⊗ stalk A (g⁻¹ • z : Y.obj j) :=
  letI := rightTranslations i
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  fun T M A g z =>
    eqToIso (congrArg (fun z : Y.obj j => stalkAt (T.obj.obj (M, A)) ((toCosets i).app j g, z))
        (smul_inv_smul g z).symm) ≪≫
      (Pi.eval _ ((g, g⁻¹ • z) : G.obj j × Y.obj j)).mapIso (T.pullIso.app (M, A))

/-- The twisted product of spherical sheaves on the affine Grassmannian. -/
def grassmannianTwistedProduct (H : Type u) [CommRing H] [HopfAlgebra k H] :
    (valueFormalism k (CommAlgCat.of k k)).TwistedProduct (convolutionGrassmannian k H) ⊤ :=
  twistedProduct k (CommAlgCat.of k k) (AlgebraicGeometry.arcGroupToLoopGroup k H) (fun _ _ h =>
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => HahnSeries.ofPowerSeries_injective
      (AlgHom.congr_fun (congrArg
        (fun g : AlgebraicGeometry.LoopGroup k H k => g.val.ofConv) h) x))))
    (AlgebraicGeometry.loopCosetFunctor k H)

end ComplementaryLemmas.SetSheaves
