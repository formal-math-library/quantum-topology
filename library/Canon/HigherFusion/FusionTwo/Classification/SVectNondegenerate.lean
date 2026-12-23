import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Nondegenerate braided fusion categories over super vector spaces

A braided fusion category over `sVect` that is nondegenerate comes with an equivalence of `sVect`
with its Müger centre.  Braided equivalences compatible with these identifications form a
category whose classifying space is the 2-groupoid `BMF1C^ndeg(sVect)`, a superspace by
precomposing the identifications with the parity of `sVect`.

## Main definitions

* `HigherFusion.SVectNondegenerate k`: braided fusion categories with Müger centre `sVect`.
* `HigherFusion.bmfNondegenerate k`: the superspace `BMF1C^ndeg(sVect)`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace HigherFusion

open TensorCat

variable (k : Type u) [Field k]

/-- A braided fusion category over `k` with an identification of its Müger centre with `sVect`:
a fully faithful braided linear functor from super vector spaces whose essential image is the
class of transparent objects.

See more: dhjnppry-classification-fusion-2 p.9
Convention: an identification with the Müger centre is given by the functor into the category. -/
structure SVectNondegenerate where
  /-- The objects of the category. -/
  carrier : Type u
  /-- The category. -/
  [category : Category.{u} carrier]
  /-- Addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- Scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory carrier]
  /-- The braiding. -/
  [braidedCategory : BraidedCategory carrier]
  /-- It is a fusion category. -/
  [isFusion : IsFusion k carrier]
  /-- The functor from `sVect`. -/
  embedding : (SuperVec k).1 ⥤ carrier
  /-- The functor is braided. -/
  [braided : embedding.Braided]
  /-- The functor is linear, full and faithful. -/
  embedding_linear :
    embedding.Additive ∧ embedding.Linear k ∧ embedding.Full ∧ embedding.Faithful
  /-- Its essential image is the Müger centre. -/
  essImage_embedding : embedding.essImage = mugerCenter carrier

namespace SVectNondegenerate

variable {k}

instance instCategory (A : SVectNondegenerate k) : Category.{u} A.carrier := A.category

instance instPreadditive (A : SVectNondegenerate k) : Preadditive A.carrier := A.preadditive

instance instLinear (A : SVectNondegenerate k) : Linear k A.carrier := A.linear

instance instMonoidal (A : SVectNondegenerate k) : MonoidalCategory A.carrier := A.monoidal

instance instBraidedCategory (A : SVectNondegenerate k) : BraidedCategory A.carrier :=
  A.braidedCategory

instance instIsFusion (A : SVectNondegenerate k) : IsFusion k A.carrier := A.isFusion

instance instBraided (A : SVectNondegenerate k) : A.embedding.Braided := A.braided

/-- A braided linear equivalence together with a monoidal isomorphism between the
identifications of the Müger centres with `sVect`.

See more: dhjnppry-classification-fusion-2 p.9 -/
structure Hom (A B : SVectNondegenerate k) where
  /-- The functor. -/
  functor : A.carrier ⥤ B.carrier
  /-- It is braided. -/
  [braided : functor.Braided]
  /-- It is linear and an equivalence. -/
  equivalence : functor.Additive ∧ functor.Linear k ∧ functor.IsEquivalence
  /-- The compatibility with the identifications. -/
  iso : A.embedding ⋙ functor ≅ B.embedding
  /-- The compatibility is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom

instance Hom.instBraided {A B : SVectNondegenerate k} (f : Hom A B) : f.functor.Braided :=
  f.braided

/-- Morphisms with the same functor, tensor cells and compatibility are equal. -/
theorem Hom.ext' {A B : SVectNondegenerate k} {f g : Hom A B} (h : f.functor = g.functor)
    (hε : HEq (Functor.LaxMonoidal.ε f.functor) (Functor.LaxMonoidal.ε g.functor))
    (hμ : ∀ X Y, HEq (Functor.LaxMonoidal.μ f.functor X Y) (Functor.LaxMonoidal.μ g.functor X Y))
    (h' : ∀ e, HEq (f.iso.hom.app e) (g.iso.hom.app e)) : f = g := by
  rcases f with @⟨F, bF, hF, i, hi⟩
  rcases g with @⟨G, bG, hG, j, hj⟩
  dsimp only at h hε hμ h'
  subst h
  obtain rfl : bF = bG := Functor.Braided.toMonoidal_injective F
    (Functor.Monoidal.toLaxMonoidal_injective F (Functor.LaxMonoidal.ext (eq_of_heq hε)
      (funext fun X => funext fun Y => eq_of_heq (hμ X Y))))
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext fun e => eq_of_heq (h' e)))
  rfl

/-- The identity morphism. -/
protected def Hom.id (A : SVectNondegenerate k) : Hom A A where
  functor := 𝟭 A.carrier
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := Functor.rightUnitor A.embedding
  isMonoidal := inferInstance

/-- The composite of two morphisms. -/
def Hom.comp {A B C : SVectNondegenerate k} (f : Hom A B) (g : Hom B C) : Hom A C where
  functor := f.functor ⋙ g.functor
  equivalence := by
    obtain ⟨h₁, h₂, h₃⟩ := f.equivalence
    obtain ⟨h₄, h₅, h₆⟩ := g.equivalence
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f.iso g.functor ≪≫ g.iso
  isMonoidal := by
    have := f.isMonoidal
    have := g.isMonoidal
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance

/-- The unit cell of a composite morphism. -/
theorem Hom.comp_ε {A B C : SVectNondegenerate k} (f : Hom A B) (g : Hom B C) :
    Functor.LaxMonoidal.ε (f.comp g).functor =
      Functor.LaxMonoidal.ε g.functor ≫ g.functor.map (Functor.LaxMonoidal.ε f.functor) := rfl

/-- The tensor cells of a composite morphism. -/
theorem Hom.comp_μ {A B C : SVectNondegenerate k} (f : Hom A B) (g : Hom B C) (X Y : A.carrier) :
    Functor.LaxMonoidal.μ (f.comp g).functor X Y =
      Functor.LaxMonoidal.μ g.functor (f.functor.obj X) (f.functor.obj Y) ≫
        g.functor.map (Functor.LaxMonoidal.μ f.functor X Y) := rfl

/-- The compatibility of a composite morphism. -/
theorem Hom.comp_iso {A B C : SVectNondegenerate k} (f : Hom A B) (g : Hom B C)
    (e : (SuperVec k).1) :
    (f.comp g).iso.hom.app e = g.functor.map (f.iso.hom.app e) ≫ g.iso.hom.app e :=
  Category.id_comp _

instance category' : Category (SVectNondegenerate k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {A B} f := Hom.ext' rfl
    (heq_of_eq ((Hom.comp_ε _ _).trans
      ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _))))
    (fun X Y => heq_of_eq ((Hom.comp_μ _ _ X Y).trans
      ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _))))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans
      ((congrArg (· ≫ _) (f.functor.map_id _)).trans (Category.id_comp _))))
  comp_id {A B} f := Hom.ext' rfl
    (heq_of_eq ((Hom.comp_ε _ _).trans (Category.id_comp _)))
    (fun X Y => heq_of_eq ((Hom.comp_μ _ _ X Y).trans (Category.id_comp _)))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans (Category.comp_id _)))
  assoc {A B C D} f g h := Hom.ext' rfl
    (heq_of_eq (by
      simp only [Hom.comp_ε]
      exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm))
    (fun X Y => heq_of_eq (by
      simp only [Hom.comp_μ]
      exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm))
    (fun e => heq_of_eq (by
      simp only [Hom.comp_iso]
      exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)))

/-- The identity functor with the identification of the Müger centre twisted by parity. -/
def twist (A : SVectNondegenerate k) : Hom A A where
  functor := 𝟭 A.carrier
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := Functor.rightUnitor A.embedding ≪≫ (Functor.leftUnitor A.embedding).symm ≪≫
    Functor.isoWhiskerRight (parity k).natIso A.embedding ≪≫ Functor.leftUnitor A.embedding
  isMonoidal := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance

/-- The component of a twist. -/
theorem twist_app (A : SVectNondegenerate k) (e : (SuperVec k).1) :
    (twist A).iso.hom.app e = A.embedding.map ((parity k).natIso.hom.app e) :=
  (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Precomposition of the identifications with the parity of `sVect`. -/
def parityAction : IdInvolution (SVectNondegenerate k) where
  app := twist
  naturality {A B} f := Hom.ext' rfl
    (heq_of_eq ((Hom.comp_ε f (twist B)).trans (Eq.trans
      ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (f.functor.map_id _).symm)))
      (Hom.comp_ε (twist A) f).symm)))
    (fun X Y => heq_of_eq ((Hom.comp_μ f (twist B) X Y).trans (Eq.trans
      ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (f.functor.map_id _).symm)))
      (Hom.comp_μ (twist A) f X Y).symm)))
    (fun e => heq_of_eq ((Hom.comp_iso f (twist B) e).trans (Eq.trans (by
      rw [twist_app, twist_app]
      exact (f.iso.hom.naturality ((parity k).natIso.hom.app e)).symm)
      (Hom.comp_iso (twist A) f e).symm)))
  square A := Hom.ext' rfl (heq_of_eq ((Hom.comp_ε _ _).trans (Category.id_comp _)))
    (fun X Y => heq_of_eq ((Hom.comp_μ _ _ X Y).trans (Category.id_comp _)))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans (by
      rw [twist_app]
      change A.embedding.map _ ≫ A.embedding.map _ = 𝟙 _
      rw [← Functor.map_comp]
      exact (congrArg _ ((parity k).toIdInvolution.square e)).trans (A.embedding.map_id e))))

end SVectNondegenerate

/-- The superspace `BMF1C^ndeg(sVect)`: the 2-groupoid of braided fusion categories with an
identification of their Müger centre with `sVect`, compatible braided equivalences and natural
isomorphisms, with `Aut^br(sVect)` acting by precomposing the identifications.

See more: dhjnppry-classification-fusion-2 p.9
Convention: the 2-groupoid as a space, the nerve of the category of compatible equivalences; monoidal natural isomorphisms are not cells but homotopies: two edges agree in every groupoid exactly when one joins them. Any field, the source's being ℂ; in characteristic two the action is trivial. -/
noncomputable def bmfNondegenerate : Superspace.{u + 1} :=
  (SVectNondegenerate.parityAction (k := k)).superspace

end HigherFusion
