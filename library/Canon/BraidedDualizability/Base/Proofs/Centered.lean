import Canon.Bridge.Proofs.PrTensor.Central
import Canon.BraidedDualizability.Base.Proofs.Crossing
import Canon.Lemmas.PrTensor.CenteredUnit
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.PrTensor.CenteredComposite

/-!
# Centered bimodule categories in the two parts of the library

A centered bimodule category of this library has one centered structure on pairs; the other
part of the library keeps its restrictions to the two factors.

* `BraidedDualizability.centered`: the restrictions.
* `BraidedDualizability.centeredBack`: the structure on pairs built from two restrictions, the
  tensor product of their families carried along the decomposition of the central functors.
* `BraidedDualizability.centeredBack_centered`, `BraidedDualizability.centered_centeredBack`: the
  translations are inverse to each other.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells TensorCat.BimoduleCategory

namespace Crossing

variable {Z C D M : Type (u + 1)} [Category.{u} Z] [MonoidalCategory Z] [Category.{u} C]
  [MonoidalCategory C] [Category.{u} D] [MonoidalCategory D] [Category.{u} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]
  {F : Z ⥤ Center C} [F.Monoidal] {G : Z ⥤ Center D} [G.Monoidal]

/-- The identities of a monoidal functor to a centre, on underlying morphisms. -/
theorem μ_δ_f (a b : Z) : (μ F a b).f ≫ (δ F a b).f = 𝟙 _ :=
  congrArg Center.Hom.f (Functor.Monoidal.μ_δ F a b)

/-- The identities of a monoidal functor to a centre, on underlying morphisms. -/
theorem δ_μ_f (a b : Z) : (δ F a b).f ≫ (μ F a b).f = 𝟙 _ :=
  congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a b)

/-- The formula of a multiplicative family says that the tensor constraints intertwine. -/
theorem intertwines_μ (e : ∀ (p : Z) (m : M), (F.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj p).1) (a b : Z)
    (h : ∀ m : M, (e (a ⊗ b) m).hom = ((δ F a b).f ⊵ₗ m) ≫
      (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ ((F.obj a).1 ⊴ₗ (e b m).hom) ≫
        (middleAssocIso (F.obj a).1 m (G.obj b).1).inv ≫ ((e a m).hom ⊵ᵣ (G.obj b).1) ≫
          (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ (m ⊴ᵣ (μ G a b).f)) :
    Intertwines (μ F a b).f (μ G a b).f (tensor (e a) (e b)) (e (a ⊗ b)) := by
  intro m
  erw [h m, tensor_hom, ← MonoidalLeftAction.comp_actionHomLeft_assoc, μ_δ_f,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  repeat erw [Category.assoc]
  rfl

/-- Intertwined tensor constraints give the formula of a multiplicative family. -/
theorem hom_tensor_eq {e : ∀ (p : Z) (m : M), (F.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj p).1} {a b : Z}
    (h : Intertwines (μ F a b).f (μ G a b).f (tensor (e a) (e b)) (e (a ⊗ b))) (m : M) :
    (e (a ⊗ b) m).hom = ((δ F a b).f ⊵ₗ m) ≫
      (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ ((F.obj a).1 ⊴ₗ (e b m).hom) ≫
        (middleAssocIso (F.obj a).1 m (G.obj b).1).inv ≫ ((e a m).hom ⊵ᵣ (G.obj b).1) ≫
          (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ (m ⊴ᵣ (μ G a b).f) := by
  have h' := congrArg ((δ F a b).f ⊵ₗ m ≫ ·) (h m)
  rw [tensor_hom] at h'
  erw [← MonoidalLeftAction.comp_actionHomLeft_assoc, δ_μ_f,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at h'
  refine h'.trans ?_
  repeat erw [Category.assoc]
  rfl

/-- At the unit a multiplicative natural family is the one of the unit isomorphisms of the two
actions. -/
theorem intertwines_η (e : ∀ (p : Z) (m : M), (F.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj p).1)
    (hn : ∀ {p q : Z} (f : p ⟶ q), Intertwines (F.map f).f (G.map f).f (e p) (e q))
    (hμ : Intertwines (μ F (𝟙_ Z) (𝟙_ Z)).f (μ G (𝟙_ Z) (𝟙_ Z)).f
      (tensor (e (𝟙_ Z)) (e (𝟙_ Z))) (e (𝟙_ Z ⊗ 𝟙_ Z))) :
    Intertwines (η F).f (η G).f (e (𝟙_ Z)) (fun m => λₗ m ≪≫ (ρᵣ m).symm) := by
  have hl : ∀ {V : Type (u + 1)} [Category.{u} V] [MonoidalCategory V] (H : Z ⥤ Center V)
      [H.Monoidal], (H.map (λ_ (𝟙_ Z)).hom).f = (δ H (𝟙_ Z) (𝟙_ Z)).f ≫
        ((η H).f ▷ (H.obj (𝟙_ Z)).1) ≫ (λ_ (H.obj (𝟙_ Z)).1).hom :=
    fun H _ => congrArg Center.Hom.f (Functor.Monoidal.map_leftUnitor H (𝟙_ Z))
  have hw : (η G).f ≫ (ε G).f = 𝟙 _ := congrArg Center.Hom.f (Functor.Monoidal.η_ε G)
  have hw' : (ε G).f ≫ (η G).f = 𝟙 _ := congrArg Center.Hom.f (Functor.Monoidal.ε_η G)
  intro m
  have h := PrTensorLemmas.unit_composite_eq (η F).f (η G).f (ε G).f hw hw'
    (e (𝟙_ Z) m).hom (δ F _ _).f (μ F _ _).f (δ_μ_f _ _) (μ_δ_f _ _)
    (F.map (λ_ (𝟙_ Z)).hom).f (hl F) (μ G _ _).f (G.map (λ_ (𝟙_ Z)).hom).f
    (by
      rw [hl G]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ _) (μ_δ_f _ _)).trans (Category.id_comp _)))
    (e (𝟙_ Z ⊗ 𝟙_ Z) m).hom (hom_tensor_eq hμ m) (hn (λ_ (𝟙_ Z)).hom m)
  rw [h]
  repeat erw [Category.assoc]
  erw [← MonoidalRightAction.actionHomRight_comp, hw', MonoidalRightAction.actionHomRight_id,
    Category.comp_id]
  rfl

end Crossing

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory

/-- The tensor product of a translated algebra is additive. -/
theorem carrier_monoidalPreadditive (E : PrTensor.CentralAlg A B) :
    MonoidalPreadditive E.carrier :=
  E.toTensCat.isPrTensor.monoidalPreadditiveB

attribute [local instance] carrier_monoidalPreadditive

/-- The tensor product of a translated algebra is linear. -/
theorem carrier_monoidalLinear (E : PrTensor.CentralAlg A B) : MonoidalLinear k E.carrier :=
  E.toTensCat.isPrTensor.monoidalLinear

attribute [local instance] carrier_monoidalLinear

/-- The monoidal structure of the restriction of a central functor to the first factor. -/
@[instance_reducible]
noncomputable def leftFunctorMonoidal (E : PrTensor.CentralAlg A B) : E.left.Monoidal :=
  inferInstance

/-- The monoidal structure of the restriction of a central functor to the second factor. -/
@[instance_reducible]
noncomputable def rightFunctorMonoidal (E : PrTensor.CentralAlg A B) : E.right.Monoidal :=
  inferInstance

attribute [local instance] leftFunctorMonoidal rightFunctorMonoidal

/-- The monoidal structure of the first central functor of a translated algebra. -/
@[reducible]
noncomputable def algLeftMonoidal (E : PrTensor.CentralAlg A B) : (alg E).central.left.Monoidal :=
  inferInstanceAs E.left.Monoidal

/-- The monoidal structure of the second central functor of a translated algebra. -/
@[reducible]
noncomputable def algRightMonoidal (E : PrTensor.CentralAlg A B) :
    (alg E).central.right.Monoidal :=
  inferInstanceAs E.right.Monoidal

attribute [local instance] algLeftMonoidal algRightMonoidal

section Forward

variable (M : PrTensor.CenteredBimod C D)

/-- The centered structure is carried along morphisms of pairs. -/
theorem intertwines_centering {p q : A.carrier × B.bop.carrier} (f : p ⟶ q) :
    Crossing.Intertwines (C.functor.map f).f (D.functor.map f).f (M.centering p)
      (M.centering q) :=
  fun m => M.actionHomLeft_comp_centering f m

/-- The tensor constraints of the restrictions of the central functors to the first factor
carry the centered structures along. -/
theorem intertwines_centering_left_tensor (a b : A.carrier) :
    Crossing.Intertwines (μ C.left a b).f (μ D.left a b).f
      (Crossing.tensor (M.centering (a, 𝟙_ B.bop.carrier)) (M.centering (b, 𝟙_ B.bop.carrier)))
      (M.centering (a ⊗ b, 𝟙_ B.bop.carrier)) :=
  (Crossing.intertwines_μ (F := C.functor) (G := D.functor) M.centering _ _
    fun m => M.centering_tensor _ _ m).comp
    (intertwines_centering M
      (μ (Prod.sectL A.carrier (𝟙_ B.bop.carrier)) a b))

/-- The tensor constraints of the restrictions of the central functors to the second factor
carry the centered structures along. -/
theorem intertwines_centering_right_tensor (a b : B.bop.carrier) :
    Crossing.Intertwines (μ C.right a b).f (μ D.right a b).f
      (Crossing.tensor (M.centering (𝟙_ A.carrier, a)) (M.centering (𝟙_ A.carrier, b)))
      (M.centering (𝟙_ A.carrier, a ⊗ b)) :=
  (Crossing.intertwines_μ (F := C.functor) (G := D.functor) M.centering _ _
    fun m => M.centering_tensor _ _ m).comp
    (intertwines_centering M
      (μ (Prod.sectR (𝟙_ A.carrier) B.bop.carrier) a b))

/-- A centered bimodule category as one of the other part of the library: the same bimodule category, with
the restrictions of the centered structure to the two factors. -/
@[reducible]
noncomputable def centered : Canon.CenteredBimodule (alg C) (alg D) where
  toTensorCatBimodule := bimod M.toBimodCatB
  centeredLeft :=
    { iso := fun a m => M.centering (a, 𝟙_ B.bop.carrier) m
      naturality_left := fun f m => intertwines_centering M (Prod.mkHom f (𝟙 _)) m
      naturality_right := fun _ _ _ g => M.actionHomRight_comp_centering _ g
      iso_left_action := fun _ c m => M.centering_left _ c m
      iso_right_action := fun _ m d => M.centering_right _ m d
      iso_tensor := fun a b m => Crossing.hom_tensor_eq (F := C.left) (G := D.left)
        (e := fun a => M.centering (a, 𝟙_ B.bop.carrier))
        (intertwines_centering_left_tensor M a b) m }
  centeredRight :=
    { iso := fun b m => M.centering (𝟙_ A.carrier, b) m
      naturality_left := fun f m => intertwines_centering M (Prod.mkHom (𝟙 _) f) m
      naturality_right := fun _ _ _ g => M.actionHomRight_comp_centering _ g
      iso_left_action := fun _ c m => M.centering_left _ c m
      iso_right_action := fun _ m d => M.centering_right _ m d
      iso_tensor := fun a b m => Crossing.hom_tensor_eq (F := C.right) (G := D.right)
        (e := fun b => M.centering (𝟙_ A.carrier, b))
        (intertwines_centering_right_tensor M a b) m }

end Forward


section Back

variable (M : PrTensor.BimodCatB C.toTensCat D.toTensCat)
  (L : Canon.CenteredStructure k (alg C).central.left (alg D).central.left M.carrier)
  (R : Canon.CenteredStructure k (alg C).central.right (alg D).central.right M.carrier)

/-- The family of a centered bimodule category of the other part of the library at a pair: that of the first
object tensor that of the second. -/
noncomputable def pairFamily (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    ((C.left.obj p.1) ⊗ (C.right.obj p.2)).1 ⊙ₗ m ≅
      m ⊙ᵣ ((D.left.obj p.1) ⊗ (D.right.obj p.2)).1 :=
  Crossing.tensor (M := M.carrier)
    (fun m => L.iso p.1 m) (fun m => R.iso p.2 m) m

/-- The first restriction satisfies the conditions of a centered structure. -/
theorem isCentered_left (a : A.carrier) :
    Crossing.IsCentered (M := M.carrier) (C.left.obj a)
      (D.left.obj a) (fun m => L.iso a m) :=
  ⟨fun g => L.naturality_right a g, fun c m => L.iso_left_action a c m,
    fun m d => L.iso_right_action a m d⟩

/-- The second restriction satisfies the conditions of a centered structure. -/
theorem isCentered_right (b : B.bop.carrier) :
    Crossing.IsCentered (M := M.carrier) (C.right.obj b)
      (D.right.obj b) (fun m => R.iso b m) :=
  ⟨fun g => R.naturality_right b g,
    fun c m => R.iso_left_action b c m,
    fun m d => R.iso_right_action b m d⟩

/-- The centered structure at a pair, built from the two restrictions. -/
noncomputable def pairCentering (p : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1 where
  hom := (((PrTensorLemmas.prodSectIso C.functor).inv.app p).f ⊵ₗ m) ≫ (pairFamily M L R p m).hom ≫
    (m ⊴ᵣ ((PrTensorLemmas.prodSectIso D.functor).hom.app p).f)
  inv := (m ⊴ᵣ ((PrTensorLemmas.prodSectIso D.functor).inv.app p).f) ≫ (pairFamily M L R p m).inv ≫
    (((PrTensorLemmas.prodSectIso C.functor).hom.app p).f ⊵ₗ m)
  hom_inv_id := by
    have h := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso D.functor).hom_inv_id_app p)
    have h' := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C.functor).inv_hom_id_app p)
    rw [Center.comp_f] at h h'
    simp only [Category.assoc]
    rw [← MonoidalRightAction.actionHomRight_comp_assoc]
    erw [h, MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft, h', MonoidalLeftAction.id_actionHomLeft]
  inv_hom_id := by
    have h := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C.functor).hom_inv_id_app p)
    have h' := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso D.functor).inv_hom_id_app p)
    rw [Center.comp_f] at h h'
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
    erw [h, MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalRightAction.actionHomRight_comp, h', MonoidalRightAction.actionHomRight_id]

/-- The decomposition of the central functors carries the tensor product of the restrictions to
the centered structure at a pair. -/
theorem intertwines_pairCentering (p : A.carrier × B.bop.carrier) :
    Crossing.Intertwines ((PrTensorLemmas.prodSectIso C.functor).hom.app p).f
      ((PrTensorLemmas.prodSectIso D.functor).hom.app p).f (pairFamily M L R p)
      (pairCentering M L R p) := by
  intro m
  have h := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C.functor).hom_inv_id_app p)
  rw [Center.comp_f] at h
  simp only [pairCentering]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  erw [h, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- The inverse decomposition carries the centered structure at a pair back. -/
theorem intertwines_pairCentering_inv (p : A.carrier × B.bop.carrier) :
    Crossing.Intertwines ((PrTensorLemmas.prodSectIso C.functor).inv.app p).f
      ((PrTensorLemmas.prodSectIso D.functor).inv.app p).f (pairCentering M L R p)
      (pairFamily M L R p) :=
  (intertwines_pairCentering M L R p).of_inverse
    (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso C.functor).inv_hom_id_app p))
    (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso D.functor).hom_inv_id_app p))

/-- The centered structure at pairs satisfies the conditions at every pair. -/
theorem isCentered_pairCentering (p : A.carrier × B.bop.carrier) :
    Crossing.IsCentered (C.functor.obj p) (D.functor.obj p) (pairCentering M L R p) :=
  ((isCentered_left M L p.1).tensor (isCentered_right M R p.2)).of_intertwines
    ((PrTensorLemmas.prodSectIso C.functor).app p) ((PrTensorLemmas.prodSectIso D.functor).app p)
    (intertwines_pairCentering M L R p)

/-- The centered structure at pairs is carried along morphisms of pairs. -/
theorem intertwines_pairCentering_map {p q : A.carrier × B.bop.carrier} (f : p ⟶ q) :
    Crossing.Intertwines (C.functor.map f).f (D.functor.map f).f (pairCentering M L R p)
      (pairCentering M L R q) := by
  have h := (intertwines_pairCentering_inv M L R p).comp
    ((Crossing.Intertwines.tensorHom
      (M := M.carrier)
      (fun m => L.naturality_left f.1 m)
      (fun m => R.naturality_left f.2 m)).comp
      (intertwines_pairCentering M L R q))
  convert h using 1
  · exact congrArg Center.Hom.f
      (NatIso.naturality_1 (PrTensorLemmas.prodSectIso C.functor) f).symm
  · exact congrArg Center.Hom.f
      (NatIso.naturality_1 (PrTensorLemmas.prodSectIso D.functor) f).symm

/-- The tensor constraints of the central functors carry the centered structure at pairs
along. -/
theorem intertwines_pairCentering_tensor (p q : A.carrier × B.bop.carrier) :
    Crossing.Intertwines (μ C.functor p q).f (μ D.functor p q).f
      (Crossing.tensor (pairCentering M L R p) (pairCentering M L R q))
      (pairCentering M L R (p ⊗ q)) := by
  have hC := PrTensorLemmas.isMonoidal_prodSectIso C.functor rfl (fun _ _ => rfl) rfl
    (fun _ _ => rfl) C.isProdBraided
  have hD := PrTensorLemmas.isMonoidal_prodSectIso D.functor rfl (fun _ _ => rfl) rfl
    (fun _ _ => rfl) D.isProdBraided
  have h₁ := Crossing.intertwines_μ (M := M.carrier)
    (F := C.left) (G := D.left) (fun a m => L.iso a m) p.1 q.1
    fun m => L.iso_tensor p.1 q.1 m
  have h₂ := Crossing.intertwines_μ (M := M.carrier)
    (F := C.right) (G := D.right) (fun b m => R.iso b m) p.2 q.2
    fun m => R.iso_tensor p.2 q.2 m
  have h := ((intertwines_pairCentering_inv M L R p).tensorHom
      (intertwines_pairCentering_inv M L R q)).comp
    ((Crossing.intertwines_tensorμ (M := M.carrier)
        (fun m => L.iso p.1 m) (isCentered_right M R p.2)
        (fun m => L.iso q.1 m) (fun m => R.iso q.2 m)).comp
      ((h₁.tensorHom h₂).comp (intertwines_pairCentering M L R (p ⊗ q))))
  have key : ∀ (E : PrTensor.CentralAlg A B)
      (hE : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso E.functor).hom),
      μ E.functor p q =
        ((PrTensorLemmas.prodSectIso E.functor).inv.app p ⊗ₘ
          (PrTensorLemmas.prodSectIso E.functor).inv.app q) ≫
        tensorμ (E.left.obj p.1) (E.right.obj p.2) (E.left.obj q.1) (E.right.obj q.2) ≫
          (μ E.left p.1 q.1 ⊗ₘ μ E.right p.2 q.2) ≫
            (PrTensorLemmas.prodSectIso E.functor).hom.app (p ⊗ q) := by
    intro E hE
    have ht := hE.tensor p q
    have e : μ (E.left.prod E.right ⋙ MonoidalCategory.tensor (Center E.carrier)) p q =
        tensorμ (E.left.obj p.1) (E.right.obj p.2) (E.left.obj q.1) (E.right.obj q.2) ≫
          (μ E.left p.1 q.1 ⊗ₘ μ E.right p.2 q.2) := rfl
    rw [e, Category.assoc] at ht
    rw [ht, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app,
      id_tensorHom_id, Category.id_comp]
  rw [key C hC, key D hD]
  exact h

/-- Two centered structures for the factors on a bimodule category give a centered bimodule
category. -/
@[reducible]
noncomputable def centeredOfPair : PrTensor.CenteredBimod C D where
  toBimodCatB := M
  centering := pairCentering M L R
  centering_naturality {p q m m'} f g := by
    rw [MonoidalLeftAction.actionHom_def', MonoidalRightAction.actionHom_def,
      Category.assoc, intertwines_pairCentering_map M L R f m',
      reassoc_of% ((isCentered_pairCentering M L R p).naturality g)]
  centering_left p c m := (isCentered_pairCentering M L R p).left c m
  centering_right p m d := (isCentered_pairCentering M L R p).right m d
  centering_tensor p q m :=
    Crossing.hom_tensor_eq (F := C.functor) (G := D.functor) (e := pairCentering M L R)
      (intertwines_pairCentering_tensor M L R p q) m

end Back

/-- A centered bimodule category of the other part of the library in this library: the same bimodule
category, with the centered structure at pairs built from the two restrictions. -/
@[reducible]
noncomputable def centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    PrTensor.CenteredBimod C D :=
  centeredOfPair (bimodBack U.toTensorCatBimodule) U.centeredLeft U.centeredRight

section RoundTrip

/-- Right unitality of a monoidal functor, with the inverse of its unit constraint. -/
theorem μ_map_rightUnitor {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ Y) [F.Monoidal] (x : X) :
    μ F x (𝟙_ X) ≫ F.map (ρ_ x).hom = F.obj x ◁ η F ≫ (ρ_ (F.obj x)).hom := by
  rw [Functor.LaxMonoidal.right_unitality, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Left unitality of a monoidal functor, with the inverse of its unit constraint. -/
theorem μ_map_leftUnitor {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ Y) [F.Monoidal] (x : X) :
    μ F (𝟙_ X) x ≫ F.map (λ_ x).hom = η F ▷ F.obj x ≫ (λ_ (F.obj x)).hom := by
  rw [Functor.LaxMonoidal.left_unitality, ← MonoidalCategory.comp_whiskerRight_assoc,
    Functor.Monoidal.η_ε, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Centered structures of the other part of the library with the same isomorphisms are equal. -/
theorem centeredStructure_ext {Z X Y M : Type (u + 1)} [Category.{u} Z] [MonoidalCategory Z]
    [Category.{u} X] [MonoidalCategory X] [Preadditive X] [Linear k X] [Category.{u} Y]
    [MonoidalCategory Y] [Preadditive Y] [Linear k Y] {F : Z ⥤ Canon.DrinfeldCenter X}
    [F.Monoidal] {G : Z ⥤ Canon.DrinfeldCenter Y} [G.Monoidal] [Category.{u} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction X M] [MonoidalRightAction Y M]
    [Canon.BimoduleCategory k X Y M] {S T : Canon.CenteredStructure k F G M}
    (h : S.iso = T.iso) : S = T := by
  cases S
  cases T
  cases h
  rfl

/-- A family that the decomposition of the central functors carries the tensor product of the
restrictions to is the centered structure built from them. -/
theorem pairCentering_eq {M : PrTensor.BimodCatB C.toTensCat D.toTensCat}
    {L : Canon.CenteredStructure k (alg C).central.left (alg D).central.left M.carrier}
    {R : Canon.CenteredStructure k (alg C).central.right (alg D).central.right M.carrier}
    {p : A.carrier × B.bop.carrier}
    {e : ∀ m : M.carrier, (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1}
    (h : Crossing.Intertwines ((PrTensorLemmas.prodSectIso C.functor).hom.app p).f
      ((PrTensorLemmas.prodSectIso D.functor).hom.app p).f (pairFamily M L R p) e) :
    pairCentering M L R p = e := by
  refine Crossing.Intertwines.ext ?_
  have h' := (intertwines_pairCentering_inv M L R p).comp h
  convert h' using 1
  · exact (congrArg Center.Hom.f
      ((PrTensorLemmas.prodSectIso C.functor).inv_hom_id_app p)).symm
  · exact (congrArg Center.Hom.f
      ((PrTensorLemmas.prodSectIso D.functor).inv_hom_id_app p)).symm

/-- Restricting and building again gives the centered bimodule category back. -/
theorem centeredBack_centered (M : PrTensor.CenteredBimod C D) :
    centeredBack (centered M) = M := by
  have h : pairCentering M.toBimodCatB (centered M).centeredLeft (centered M).centeredRight =
      M.centering := by
    funext p
    refine pairCentering_eq ?_
    exact (Crossing.intertwines_μ (F := C.functor) (G := D.functor) M.centering _ _
      fun m => M.centering_tensor _ _ m).comp
        (intertwines_centering M (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom :
          (p.1, 𝟙_ B.bop.carrier) ⊗ (𝟙_ A.carrier, p.2) ⟶ p))
  obtain ⟨Q, η, _, _, _, _⟩ := M
  dsimp only [centeredBack, centeredOfPair, centered]
  congr 1

/-- On the pairs of the first factor the built structure is the given one. -/
theorem pairCentering_left (M : PrTensor.BimodCatB C.toTensCat D.toTensCat)
    (L : Canon.CenteredStructure k (alg C).central.left (alg D).central.left M.carrier)
    (R : Canon.CenteredStructure k (alg C).central.right (alg D).central.right M.carrier)
    (a : A.carrier) : pairCentering M L R (a, 𝟙_ B.bop.carrier) = fun m => L.iso a m := by
  refine pairCentering_eq ?_
  have hR := Crossing.intertwines_η (M := M.carrier) (F := C.right) (G := D.right)
    (fun b m => R.iso b m) (fun f m => R.naturality_left f m)
    (Crossing.intertwines_μ _ _ _ fun m => R.iso_tensor _ _ m)
  have h := (hR.tensorLeft fun m => L.iso a m).comp
    (Crossing.intertwines_rightUnitor fun m => L.iso a m)
  have key : ∀ E : PrTensor.CentralAlg A B,
      (PrTensorLemmas.prodSectIso E.functor).hom.app (a, 𝟙_ B.bop.carrier) =
        (E.left.obj a ◁ η E.right) ≫ (ρ_ (E.left.obj a)).hom := by
    intro E
    have he : η E.right = η E.functor := by
      change E.functor.map (η (Prod.sectR (𝟙_ A.carrier) B.bop.carrier)) ≫ η E.functor = _
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have hr : Prod.mkHom (ρ_ a).hom (λ_ (𝟙_ B.bop.carrier)).hom =
        (ρ_ ((a, 𝟙_ B.bop.carrier) : A.carrier × B.bop.carrier)).hom :=
      Prod.ext rfl unitors_equal
    change μ E.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, 𝟙_ B.bop.carrier) ≫
      E.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (𝟙_ B.bop.carrier)).hom) = _
    rw [hr, he]
    exact μ_map_rightUnitor E.functor _
  rw [key C, key D]
  exact h

/-- On the pairs of the second factor the built structure is the given one. -/
theorem pairCentering_right (M : PrTensor.BimodCatB C.toTensCat D.toTensCat)
    (L : Canon.CenteredStructure k (alg C).central.left (alg D).central.left M.carrier)
    (R : Canon.CenteredStructure k (alg C).central.right (alg D).central.right M.carrier)
    (b : B.bop.carrier) : pairCentering M L R (𝟙_ A.carrier, b) = fun m => R.iso b m := by
  refine pairCentering_eq ?_
  have hL := Crossing.intertwines_η (M := M.carrier) (F := C.left) (G := D.left)
    (fun a m => L.iso a m) (fun f m => L.naturality_left f m)
    (Crossing.intertwines_μ _ _ _ fun m => L.iso_tensor _ _ m)
  have h := (hL.tensorRight fun m => R.iso b m).comp
    (Crossing.intertwines_leftUnitor fun m => R.iso b m)
  have key : ∀ E : PrTensor.CentralAlg A B,
      (PrTensorLemmas.prodSectIso E.functor).hom.app (𝟙_ A.carrier, b) =
        (η E.left ▷ E.right.obj b) ≫ (λ_ (E.right.obj b)).hom := by
    intro E
    have he : η E.left = η E.functor := by
      change E.functor.map (η (Prod.sectL A.carrier (𝟙_ B.bop.carrier))) ≫ η E.functor = _
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have hr : Prod.mkHom (ρ_ (𝟙_ A.carrier)).hom (λ_ b).hom =
        (λ_ ((𝟙_ A.carrier, b) : A.carrier × B.bop.carrier)).hom :=
      Prod.ext unitors_equal.symm rfl
    change μ E.functor (𝟙_ A.carrier, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b) ≫
      E.functor.map (Prod.mkHom (ρ_ (𝟙_ A.carrier)).hom (λ_ b).hom) = _
    rw [hr, he]
    exact μ_map_leftUnitor E.functor _
  rw [key C, key D]
  exact h

/-- Building and restricting again gives the two centered structures back. -/
theorem centered_centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    centered (centeredBack U) = U := by
  obtain ⟨T, L, R⟩ := U
  dsimp only [centered]
  congr 1
  · let _ := T.leftAction
    let _ := T.rightAction
    let _ := T.bimodule
    exact centeredStructure_ext
      (funext fun a => pairCentering_left (bimodBack T) L R a)
  · let _ := T.leftAction
    let _ := T.rightAction
    let _ := T.bimodule
    exact centeredStructure_ext
      (funext fun b => pairCentering_right (bimodBack T) L R b)

/-- The identity centered bimodule categories of the two parts of the library agree. -/
theorem centered_regular :
    centered (PrTensor.CenteredBimod.regular C) = (alg C).identityBimodule :=
  rfl

/-- The identity centered bimodule category of the other part of the library is the one of this library. -/
theorem centeredBack_identityBimodule :
    centeredBack (alg C).identityBimodule = PrTensor.CenteredBimod.regular C :=
  centered_regular (C := C) ▸ centeredBack_centered (PrTensor.CenteredBimod.regular C)

end RoundTrip

end BraidedDualizability
