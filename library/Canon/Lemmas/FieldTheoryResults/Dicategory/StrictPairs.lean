/-
Tensor products of pairs with one image under strictly monoidal functors.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Tensor products of pairs with one image

A functor is strictly monoidal when it takes tensor products to tensor products on the nose and
its comparisons are these equalities. For two such functors into one category the tensor product
of two pairs with one image is, by an isomorphism that is the identity on the first components,
the pair of the tensor products; through it the constraints of pairs are those of the components.

## Main definitions

* `FieldTheoryResults.IsStrictlyMonoidal`: strictly monoidal functors.
* `FieldTheoryResults.StrictPullback.tensorIso`: the comparison of pairs.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open Functor.LaxMonoidal (ε μ μ_natural)

noncomputable section

namespace FieldTheoryResults

universe u v

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]

/-- A monoidal functor whose comparisons are identities of equal objects. -/
class IsStrictlyMonoidal [MonoidalCategory A] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] :
    Prop where
  /-- The unit goes to the unit. -/
  obj_unit : 𝟙_ B = F.obj (𝟙_ A)
  /-- Tensor products go to tensor products. -/
  obj_tensor : ∀ x y, F.obj x ⊗ F.obj y = F.obj (x ⊗ y)
  /-- The comparison of units is the identity. -/
  ε_eq : ε F = eqToHom obj_unit
  /-- The comparison of tensor products is the identity. -/
  μ_eq : ∀ x y, μ F x y = eqToHom (obj_tensor x y)

/-- A tensor product of identities of equal objects is one. -/
theorem eqToHom_tensorHom [MonoidalCategory B] {a b a' b' : B} (e : a = b) (e' : a' = b') :
    eqToHom e ⊗ₘ eqToHom e' = eqToHom (congrArg₂ (· ⊗ ·) e e') := by
  subst e e'
  exact id_tensorHom_id a a'

namespace IsStrictlyMonoidal

variable [MonoidalCategory A] [MonoidalCategory B] {F : A ⥤ B} [F.Monoidal]
  [IsStrictlyMonoidal F]

/-- The inverse comparison is an identity too. -/
theorem δ_eq (x y : A) :
    Functor.OplaxMonoidal.δ F x y = eqToHom (obj_tensor x y).symm := by
  rw [← cancel_epi (μ F x y), Functor.Monoidal.μ_δ, μ_eq, eqToHom_trans, eqToHom_refl]

/-- The inverse comparison of units is an identity too. -/
theorem η_eq : Functor.OplaxMonoidal.η F = eqToHom (obj_unit (F := F)).symm := by
  rw [← cancel_epi (ε F), Functor.Monoidal.ε_η, ε_eq, eqToHom_trans, eqToHom_refl]

/-- A strictly monoidal functor takes tensor products of morphisms to tensor products. -/
theorem map_tensorHom {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    F.map (f ⊗ₘ g) =
      eqToHom (obj_tensor x y).symm ≫ (F.map f ⊗ₘ F.map g) ≫ eqToHom (obj_tensor x' y') := by
  rw [← μ_eq, μ_natural, μ_eq, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A composite of strictly monoidal functors is strictly monoidal. -/
instance comp [MonoidalCategory C] {G : B ⥤ C} [G.Monoidal] [IsStrictlyMonoidal G] :
    IsStrictlyMonoidal (F ⋙ G) where
  obj_unit := (obj_unit (F := G)).trans (congrArg G.obj (obj_unit (F := F)))
  obj_tensor x y := (obj_tensor (F.obj x) (F.obj y)).trans (congrArg G.obj (obj_tensor x y))
  ε_eq := by
    show ε G ≫ G.map (ε F) = _
    rw [ε_eq, ε_eq, eqToHom_map, eqToHom_trans]
  μ_eq x y := by
    show μ G _ _ ≫ G.map (μ F x y) = _
    rw [μ_eq, μ_eq, eqToHom_map]
    exact eqToHom_trans _ _

end IsStrictlyMonoidal

namespace StrictPullback

open IsStrictlyMonoidal

attribute [local instance] ConcreteTwoCategory.pullbackMonoidal
  ConcreteTwoCategory.pullbackBraided ConcreteTwoCategory.pseudoFstBraided
  ConcreteTwoCategory.pseudoSndBraided ConcreteTwoCategory.toPseudoMonoidal
  ConcreteTwoCategory.toPseudoBraided

variable [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B]
  [MonoidalCategory C] [SymmetricCategory C] {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided]
  [IsStrictlyMonoidal F] [IsStrictlyMonoidal G]

/-- Tensor products of squares over equal images are squares over equal images. -/
theorem tensorHom_w {a a' b b' : A} {c c' d d' : C} (f : a ⟶ a') (g : b ⟶ b') (p : c ⟶ c')
    (q : d ⟶ d') {e : F.obj a = G.obj c} {e' : F.obj a' = G.obj c'} {i : F.obj b = G.obj d}
    {i' : F.obj b' = G.obj d'} (w : F.map f ≫ eqToHom e' = eqToHom e ≫ G.map p)
    (w' : F.map g ≫ eqToHom i' = eqToHom i ≫ G.map q) (k : F.obj (a ⊗ b) = G.obj (c ⊗ d))
    (k' : F.obj (a' ⊗ b') = G.obj (c' ⊗ d')) :
    F.map (f ⊗ₘ g) ≫ eqToHom k' = eqToHom k ≫ G.map (p ⊗ₘ q) := by
  have h : (F.map f ⊗ₘ F.map g) ≫ (eqToHom e' ⊗ₘ eqToHom i') =
      (eqToHom e ⊗ₘ eqToHom i) ≫ (G.map p ⊗ₘ G.map q) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w, w']
  rw [eqToHom_tensorHom, eqToHom_tensorHom] at h
  rw [map_tensorHom, map_tensorHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← eqToHom_trans (congrArg₂ (· ⊗ ·) e' i') (obj_tensor c' d'), reassoc_of% h,
    eqToHom_trans_assoc]

/-- The comparison of a tensor product of two equalities is an equality. -/
theorem comparison_eq {a b : A} {c d : C} (e : F.obj a = G.obj c)
    (i : F.obj b = G.obj d) (k : F.obj (a ⊗ b) = G.obj (c ⊗ d)) :
    ((Functor.Monoidal.μIso F a b).symm ≪≫ MonoidalCategory.tensorIso (eqToIso e) (eqToIso i) ≪≫
      Functor.Monoidal.μIso G c d).hom = eqToHom k := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, δ_eq, μ_eq]
  rw [eqToHom_tensorHom, eqToHom_trans, eqToHom_trans]

/-- The pair of the tensor products of two pairs. -/
def tensorPair (x y : StrictPullback F G) : StrictPullback F G :=
  ⟨x.fst ⊗ y.fst, x.snd ⊗ y.snd,
    (obj_tensor x.fst y.fst).symm.trans
      ((congrArg₂ (· ⊗ ·) x.eq y.eq).trans (obj_tensor x.snd y.snd))⟩

/-- The pair of the tensor products of two morphisms of pairs. -/
def tensorPairMap {x x' y y' : StrictPullback F G} (f : x ⟶ x') (g : y ⟶ y') :
    tensorPair x y ⟶ tensorPair x' y' where
  fst := f.fst ⊗ₘ g.fst
  snd := f.snd ⊗ₘ g.snd
  w := tensorHom_w f.fst g.fst f.snd g.snd f.w g.w _ _

/-- The pair of the units. -/
def unitPair : StrictPullback F G :=
  ⟨𝟙_ A, 𝟙_ C, (obj_unit (F := F)).symm.trans (obj_unit (F := G))⟩

variable [IsIsofibration G]

/-- The second component of a tensor product of pairs is the tensor product, up to the chosen
isomorphism. -/
abbrev sndIso (x y : StrictPullback F G) : (x ⊗ y).snd ≅ x.snd ⊗ y.snd :=
  strictifySnd ((toPseudo F G).obj x ⊗ (toPseudo F G).obj y)

/-- The second component of the unit of pairs is the unit, up to the chosen isomorphism. -/
abbrev unitSndIso : (𝟙_ (StrictPullback F G)).snd ≅ 𝟙_ C :=
  strictifySnd (𝟙_ (CategoricalPullback F G))

/-- The tensor product of two pairs is the pair of tensor products. -/
def tensorIso (x y : StrictPullback F G) : x ⊗ y ≅ tensorPair x y :=
  isoMk (Iso.refl _) (sndIso x y) (by
    have h := (exists_strictify
      ((toPseudo F G).obj x ⊗ (toPseudo F G).obj y)).choose_spec.choose_spec.choose_spec
    refine Eq.trans ?_ h.symm
    show F.map (𝟙 _) ≫ eqToHom (tensorPair x y).eq =
      (ConcreteTwoCategory.pullbackTensorIso F G ((toPseudo F G).obj x)
        ((toPseudo F G).obj y)).hom
    rw [F.map_id]
    exact (Category.id_comp _).trans (comparison_eq x.eq y.eq (tensorPair x y).eq).symm)

/-- The unit of pairs is the pair of units. -/
def unitIso : 𝟙_ (StrictPullback F G) ≅ unitPair :=
  isoMk (Iso.refl _) unitSndIso (by
    have h := (exists_strictify
      (𝟙_ (CategoricalPullback F G))).choose_spec.choose_spec.choose_spec
    refine Eq.trans ?_ h.symm
    show F.map (𝟙 _) ≫ eqToHom unitPair.eq =
      ((Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
      Functor.Monoidal.εIso_hom, η_eq, ε_eq]
    rw [F.map_id]
    exact (Category.id_comp _).trans (eqToHom_trans _ _).symm)

/-- The reassociation of pairs of tensor products. -/
def reassociation (x y z : StrictPullback F G) :
    tensorPair (tensorPair x y) z ⟶ tensorPair x (tensorPair y z) :=
  tensorPairMap (tensorIso x y).inv (𝟙 z) ≫ (tensorIso (x ⊗ y) z).inv ≫ (α_ x y z).hom ≫
    (tensorIso x (y ⊗ z)).hom ≫ tensorPairMap (𝟙 x) (tensorIso y z).hom

/-- The exchange of pairs of tensor products. -/
def exchange (x y : StrictPullback F G) : tensorPair x y ⟶ tensorPair y x :=
  (tensorIso x y).inv ≫ (β_ x y).hom ≫ (tensorIso y x).hom

/-- The removal of the pair of units on the right. -/
def removal (x : StrictPullback F G) : tensorPair x unitPair ⟶ x :=
  tensorPairMap (𝟙 x) unitIso.inv ≫ (tensorIso x (𝟙_ _)).inv ≫ (ρ_ x).hom

/-- A product of morphisms, through pairs of tensor products. -/
theorem tensorPairMap_comp_inv {x x' y y' : StrictPullback F G} (f : x ⟶ x') (g : y ⟶ y') :
    tensorPairMap f g ≫ (tensorIso x' y').inv = (tensorIso x y).inv ≫ (f ⊗ₘ g) := by
  refine hom_ext ?_ ?_
  · show (f.fst ⊗ₘ g.fst) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ≫ (f.fst ⊗ₘ g.fst) ≫ 𝟙 _)
    simp
  · show (f.snd ⊗ₘ g.snd) ≫ (sndIso x' y').inv =
      (sndIso x y).inv ≫ ((sndIso x y).hom ≫ (f.snd ⊗ₘ g.snd) ≫ (sndIso x' y').inv)
    rw [Iso.inv_hom_id_assoc]

/-- The reassociation is that of the first components. -/
theorem reassociation_fst (x y z : StrictPullback F G) :
    (reassociation x y z).fst = (α_ x.fst y.fst z.fst).hom := by
  show (𝟙 (x.fst ⊗ y.fst) ⊗ₘ 𝟙 z.fst) ≫ 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 (x.fst ⊗ y.fst) ▷ z.fst) ≫
      (α_ x.fst y.fst z.fst).hom ≫ (x.fst ◁ 𝟙 (y.fst ⊗ z.fst)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (𝟙 x.fst ⊗ₘ 𝟙 (y.fst ⊗ z.fst)) = _
  simp

/-- The reassociation is that of the second components. -/
theorem reassociation_snd (x y z : StrictPullback F G) :
    (reassociation x y z).snd = (α_ x.snd y.snd z.snd).hom := by
  show ((sndIso x y).inv ⊗ₘ 𝟙 z.snd) ≫ (sndIso (x ⊗ y) z).inv ≫ ((sndIso (x ⊗ y) z).hom ≫
      ((sndIso x y).hom ▷ z.snd) ≫ (α_ x.snd y.snd z.snd).hom ≫ (x.snd ◁ (sndIso y z).inv) ≫
        (sndIso x (y ⊗ z)).inv) ≫ (sndIso x (y ⊗ z)).hom ≫
          (𝟙 x.snd ⊗ₘ (sndIso y z).hom) = _
  simp

/-- The exchange is that of the first components. -/
theorem exchange_fst (x y : StrictPullback F G) :
    (exchange x y).fst = (β_ x.fst y.fst).hom := by
  show 𝟙 _ ≫ (𝟙 _ ≫ (β_ x.fst y.fst).hom ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

/-- The exchange is that of the second components. -/
theorem exchange_snd (x y : StrictPullback F G) :
    (exchange x y).snd = (β_ x.snd y.snd).hom := by
  show (sndIso x y).inv ≫ ((sndIso x y).hom ≫ (β_ x.snd y.snd).hom ≫ (sndIso y x).inv) ≫
    (sndIso y x).hom = _
  simp

/-- The removal is that of the first components. -/
theorem removal_fst (x : StrictPullback F G) : (removal x).fst = (ρ_ x.fst).hom := by
  show (𝟙 x.fst ⊗ₘ 𝟙 (𝟙_ A)) ≫ 𝟙 _ ≫ (𝟙 _ ≫ (x.fst ◁ 𝟙 (𝟙_ A)) ≫ (ρ_ x.fst).hom) = _
  simp

/-- The removal is that of the second components. -/
theorem removal_snd (x : StrictPullback F G) : (removal x).snd = (ρ_ x.snd).hom := by
  show (𝟙 x.snd ⊗ₘ unitSndIso.inv) ≫ (sndIso x (𝟙_ _)).inv ≫
    ((sndIso x (𝟙_ _)).hom ≫ (x.snd ◁ unitSndIso.hom) ≫ (ρ_ x.snd).hom) = _
  simp

/-- The comparison of units of the first projection. -/
theorem ε_fst : ε (π₁ F G) = (unitIso (F := F) (G := G)).inv.fst :=
  (Category.id_comp _).trans rfl

/-- The comparison of units of the second projection. -/
theorem ε_snd : ε (π₂ F G) = (unitIso (F := F) (G := G)).inv.snd :=
  (Category.id_comp _).trans rfl

/-- The comparison of products of the first projection. -/
theorem μ_fst (x y : StrictPullback F G) : μ (π₁ F G) x y = (tensorIso x y).inv.fst :=
  (Category.id_comp _).trans rfl

/-- The comparison of products of the second projection. -/
theorem μ_snd (x y : StrictPullback F G) : μ (π₂ F G) x y = (tensorIso x y).inv.snd :=
  (Category.id_comp _).trans rfl

end StrictPullback

end FieldTheoryResults
