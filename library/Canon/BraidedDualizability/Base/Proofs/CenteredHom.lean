import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.TensorCat.BimoduleFunctor

/-!
# Functors of centered bimodule categories in the two parts of the library

A bimodule functor that commutes with the centered structures at the pairs of the two factors
commutes with them at every pair, as commuting passes to tensor products of acting objects.

* `BraidedDualizability.Crossing.Commutes`: a functor commutes with two families.
* `BraidedDualizability.centeredHom`, `BraidedDualizability.centeredHomBack`: the translations.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells TensorCat TensorCat.BimoduleCategory

namespace Crossing

variable {C D M N : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M] [Category.{u} N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N] (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]

/-- The functor commutes with the families `e` and `e'`, through its lineators. -/
def Commutes {x : C} {y : D} (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y) (e' : ∀ n : N, x ⊙ₗ n ≅ n ⊙ᵣ y) :
    Prop :=
  ∀ m, F.map (e m).hom ≫ δᵣ F m y = δₗ F x m ≫ (e' (F.obj m)).hom

variable {F}

/-- Commuting passes to tensor products of acting objects. -/
theorem Commutes.tensor
    (hF : ∀ (c : C) (m : M) (d : D),
      F.map (middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d) =
        δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫ (middleAssocIso c (F.obj m) d).hom)
    {x x' : C} {y y' : D} {e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y} {e' : ∀ n : N, x ⊙ₗ n ≅ n ⊙ᵣ y}
    {d : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y'} {d' : ∀ n : N, x' ⊙ₗ n ≅ n ⊙ᵣ y'}
    (h : Commutes F e e') (h' : Commutes F d d') :
    Commutes F (Crossing.tensor e d) (Crossing.tensor e' d') := by
  intro m
  rw [tensor_hom, tensor_hom]
  have hmid : F.map (middleAssocIso x m y').inv ≫ δᵣ F (x ⊙ₗ m) y' ≫ (δₗ F x m ⊵ᵣ y') =
      δₗ F x (m ⊙ᵣ y') ≫ (x ⊴ₗ δᵣ F m y') ≫ (middleAssocIso x (F.obj m) y').inv := by
    rw [← cancel_mono (middleAssocIso x (F.obj m) y').hom]
    simp only [Category.assoc, ← hF, ← F.map_comp_assoc, Iso.inv_hom_id]
    simp
  have ha : F.map (αᵣ m y y').inv ≫ δᵣ F m (y ⊗ y') =
      δᵣ F (m ⊙ᵣ y) y' ≫ (δᵣ F m y ⊵ᵣ y') ≫ (αᵣ (F.obj m) y y').inv := by
    rw [← cancel_mono (αᵣ (F.obj m) y y').hom, Category.assoc, δᵣ_associativity]
    simp
  have hb : δᵣ F (x ⊙ₗ m) y' ≫ (F.map (e m).hom ⊵ᵣ y') =
      F.map ((e m).hom ⊵ᵣ y') ≫ δᵣ F (m ⊙ᵣ y) y' := by
    simp
  simp only [Functor.map_comp, Category.assoc]
  rw [ha, ← reassoc_of% hb, ← MonoidalRightAction.comp_actionHomLeft_assoc, h m,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hmid]
  rw [reassoc_of% (δₗ_naturality_right F x (d m).hom),
    ← MonoidalLeftAction.actionHomRight_comp_assoc, h' m,
    MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% (δₗ_associativity F x x' m)]

omit [BimoduleCategory C D M] [BimoduleCategory C D N] in
/-- Commuting passes along intertwined pairs of families. -/
theorem Commutes.of_intertwines {x x' : C} {y y' : D} {f : x ⟶ x'} {g : y ⟶ y'}
    (hf : IsIso f) {e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y} {e' : ∀ n : N, x ⊙ₗ n ≅ n ⊙ᵣ y}
    {d : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y'} {d' : ∀ n : N, x' ⊙ₗ n ≅ n ⊙ᵣ y'}
    (h : Commutes F e e') (hi : Intertwines f g e d) (hi' : Intertwines f g e' d') :
    Commutes F d d' := by
  intro m
  rw [← cancel_epi (F.map (f ⊵ₗ m)), ← F.map_comp_assoc, hi m, F.map_comp, Category.assoc,
    δᵣ_naturality_right, reassoc_of% (h m), ← hi', δₗ_naturality_left_assoc]

end Crossing

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N : PrTensor.CenteredBimod C D}

/-- The two forms of commuting with centered structures, through lineators and through their
inverses, agree. -/
theorem μ_comm_iff_δ_comm {X Y : Type (u + 1)} [Category.{u} X] [Category.{u} Y]
    {P Q : Type (u + 1)} [Category.{u} P] [MonoidalCategory P] [Category.{u} Q] [MonoidalCategory Q]
    [MonoidalLeftAction P X] [MonoidalRightAction Q X] [MonoidalLeftAction P Y]
    [MonoidalRightAction Q Y] (F : X ⥤ Y) [F.LeftLinear P] [F.RightLinear Q] (p : P) (q : Q)
    (x : X) (e : p ⊙ₗ x ⟶ x ⊙ᵣ q) (e' : p ⊙ₗ F.obj x ⟶ F.obj x ⊙ᵣ q) :
    μₗ F p x ≫ F.map e = e' ≫ μᵣ F x q ↔ F.map e ≫ δᵣ F x q = δₗ F p x ≫ e' := by
  constructor
  · intro h
    rw [← cancel_epi (μₗ F p x), reassoc_of% h, Functor.RightLinear.μᵣ_comp_δᵣ,
      Category.comp_id, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  · intro h
    rw [← cancel_mono (δᵣ F x q), Category.assoc, Category.assoc, h,
      Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id, Functor.LeftLinear.μₗ_comp_δₗ_assoc]

/-- A centered bimodule functor as one of the other part of the library. -/
noncomputable abbrev centeredHom (F : M ⟶ N) :
    Canon.CenteredBimodule.Hom (centered M) (centered N) where
  functor := bimodHom F.toHom
  preservesColimits := F.toHom.preservesColimits
  centered_left _ m :=
    (μ_comm_iff_δ_comm F.toHom.toBimoduleFunctor.toFunctor _ _ m _ _).2 (F.centering_comm _ m)
  centered_right _ m :=
    (μ_comm_iff_δ_comm F.toHom.toBimoduleFunctor.toFunctor _ _ m _ _).2 (F.centering_comm _ m)

/-- A bimodule functor that commutes with the centered structures at the pairs of the two factors
commutes with them at every pair. -/
theorem centering_comm_of_restrictions (F : M.toBimodCatB ⟶ N.toBimodCatB)
    (hl : ∀ a : A.carrier, Crossing.Commutes F.toBimoduleFunctor.toFunctor
      (M.centering (a, 𝟙_ B.bop.carrier)) (N.centering (a, 𝟙_ B.bop.carrier)))
    (hr : ∀ b : B.bop.carrier, Crossing.Commutes F.toBimoduleFunctor.toFunctor
      (M.centering (𝟙_ A.carrier, b)) (N.centering (𝟙_ A.carrier, b)))
    (p : A.carrier × B.bop.carrier) :
    Crossing.Commutes F.toBimoduleFunctor.toFunctor (M.centering p) (N.centering p) := by
  have hi := fun P : PrTensor.CenteredBimod C D =>
    (Crossing.intertwines_μ (F := C.functor) (G := D.functor) P.centering
      (p.1, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, p.2) fun m => P.centering_tensor _ _ m).comp
      (intertwines_centering P (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom :
        (p.1, 𝟙_ B.bop.carrier) ⊗ (𝟙_ A.carrier, p.2) ⟶ p))
  refine ((hl p.1).tensor F.toBimoduleFunctor.middle (hr p.2)).of_intertwines ?_ (hi M) (hi N)
  exact inferInstanceAs (IsIso ((Center.forget C.carrier).map
    ((PrTensorLemmas.prodSectIso C.functor).hom.app p)))

/-- A functor of centered bimodule categories of the other part of the library in this library. -/
noncomputable abbrev centeredHomBack (F : Canon.CenteredBimodule.Hom (centered M) (centered N)) :
    M ⟶ N where
  toHom := bimodHomBack F.functor F.preservesColimits
  centering_comm p m :=
    centering_comm_of_restrictions (bimodHomBack F.functor F.preservesColimits)
      (fun a m => (μ_comm_iff_δ_comm _ _ _ m _ _).1 (F.centered_left a m))
      (fun b m => (μ_comm_iff_δ_comm _ _ _ m _ _).1 (F.centered_right b m)) p m

end BraidedDualizability
