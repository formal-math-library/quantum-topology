/-
Linearity on the right determines centred functors out of algebras with dense central functor.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Balance

/-!
# Right linear functors of cells out of a product algebra

When the central functor of `C` is dense for cocontinuous functors, as it is for a product
algebra, the left action of a centred bimodule category out of `C` is determined by the right
action and the centred structure, so every cocontinuous functor linear on the right is centred.

* `BraidedDualizability.LevelOne.pairLineator`: the lineator at the images of pairs.
* `BraidedDualizability.LevelOne.exists_hom_of_rightLinear`: the centred functor.
* `BraidedDualizability.LevelOne.exists_hom_productAlg`: the case of a product algebra.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxRightLinear Functor.OplaxRightLinear

namespace BraidedDualizability.LevelOne

section Expansion

variable {E : Type*} [Category E] [MonoidalCategory E] {M : Type*} [Category M]
  [MonoidalRightAction E M] {N : Type*} [Category N] [MonoidalRightAction E N] (Φ : M ⥤ N)
  [Φ.RightLinear E] {x₀ x₁ x₂ : M}

/-- The image of a composite ending in an acting morphism, followed by a lineator. -/
theorem map_comp_actionHomRight {x₃ x₄ : M} {m : M} {z y : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂)
    (c : x₂ ⟶ x₃) (e : x₃ ⟶ x₄) {x₅ : M} (f : x₄ ⟶ x₅) (g : x₅ ⟶ m ⊙ᵣ z) (v : z ⟶ y) :
    Φ.map (a ≫ b ≫ c ≫ e ≫ f ≫ g ≫ m ⊴ᵣ v) ≫ δᵣ Φ m y =
      Φ.map (a ≫ b) ≫ Φ.map c ≫ Φ.map e ≫ Φ.map f ≫ Φ.map g ≫ δᵣ Φ m z ≫ Φ.obj m ⊴ᵣ v := by
  simp

/-- The image of a composite through a unitor, followed by a lineator. -/
theorem map_comp_unitor {m : M} {y : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ m) (v : 𝟙_ E ⟶ y) :
    Φ.map (a ≫ b ≫ (ρᵣ m).inv ≫ m ⊴ᵣ v) ≫ δᵣ Φ m y =
      Φ.map (a ≫ b) ≫ (ρᵣ (Φ.obj m)).inv ≫ Φ.obj m ⊴ᵣ v := by
  simp

end Expansion

variable {k : Type u} [Field k] {X Y : BrTensCat k} {C D : CentralAlg X Y}
  {M N : CenteredBimod C D} (Φ : M.carrier ⥤ N.carrier) [Φ.RightLinear D.carrier]

/-- The lineator of a right linear functor at the image of a pair. -/
def pairLineator (p : X.carrier × Y.bop.carrier) (m : M.carrier) :
    Φ.obj ((C.functor.obj p).1 ⊙ₗ m) ≅ (C.functor.obj p).1 ⊙ₗ Φ.obj m :=
  Φ.mapIso (M.centering p m) ≪≫ (Functor.RightLinear.μᵣIso Φ m (D.functor.obj p).1).symm ≪≫
    (N.centering p (Φ.obj m)).symm

/-- The lineator commutes with the centred structures. -/
theorem pairLineator_centering (p : X.carrier × Y.bop.carrier) (m : M.carrier) :
    (pairLineator Φ p m).hom ≫ (N.centering p (Φ.obj m)).hom =
      Φ.map (M.centering p m).hom ≫ δᵣ Φ m (D.functor.obj p).1 := by
  simp [pairLineator]

/-- The lineator is natural in the pair. -/
theorem pairLineator_naturality {p q : X.carrier × Y.bop.carrier} (f : p ⟶ q) (m : M.carrier) :
    Φ.map ((C.functor.map f).f ⊵ₗ m) ≫ (pairLineator Φ q m).hom =
      (pairLineator Φ p m).hom ≫ (C.functor.map f).f ⊵ₗ Φ.obj m := by
  rw [← cancel_mono (N.centering q (Φ.obj m)).hom, Category.assoc, Category.assoc,
    pairLineator_centering, N.actionHomLeft_comp_centering,
    reassoc_of% (pairLineator_centering Φ p m),
    ← Φ.map_comp_assoc, M.actionHomLeft_comp_centering, Φ.map_comp, Category.assoc,
    δᵣ_naturality_right]

/-- The lineator is natural in the object. -/
theorem pairLineator_naturality_right (p : X.carrier × Y.bop.carrier) {m m' : M.carrier}
    (g : m ⟶ m') :
    Φ.map ((C.functor.obj p).1 ⊴ₗ g) ≫ (pairLineator Φ p m').hom =
      (pairLineator Φ p m).hom ≫ (C.functor.obj p).1 ⊴ₗ Φ.map g := by
  rw [← cancel_mono (N.centering p (Φ.obj m')).hom, Category.assoc, Category.assoc,
    pairLineator_centering, N.actionHomRight_comp_centering,
    reassoc_of% (pairLineator_centering Φ p m), ← Φ.map_comp_assoc,
    M.actionHomRight_comp_centering, Φ.map_comp, Category.assoc, δᵣ_naturality_left]

/-- The lineator is compatible with the right actions. -/
theorem pairLineator_middle (p : X.carrier × Y.bop.carrier) (m : M.carrier) (d : D.carrier) :
    Φ.map (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).hom ≫
        (pairLineator Φ p (m ⊙ᵣ d)).hom ≫ (C.functor.obj p).1 ⊴ₗ δᵣ Φ m d =
      δᵣ Φ ((C.functor.obj p).1 ⊙ₗ m) d ≫ (pairLineator Φ p m).hom ⊵ᵣ d ≫
        (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 (Φ.obj m) d).hom := by
  let b := ((D.functor.obj p).2.β d).hom
  rw [← cancel_mono (N.centering p (Φ.obj m ⊙ᵣ d)).hom]
  simp only [Category.assoc]
  rw [N.actionHomRight_comp_centering, reassoc_of% (pairLineator_centering Φ p (m ⊙ᵣ d)),
    M.centering_right, N.centering_right]
  simp only [Iso.hom_inv_id_assoc, ← Φ.map_comp_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, pairLineator_centering,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← δᵣ_naturality_left_assoc Φ (M.centering p m).hom d]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  have h₂ : Φ.map (αᵣ m (D.functor.obj p).1 d).inv ≫ δᵣ Φ m ((D.functor.obj p).1 ⊗ d) =
      δᵣ Φ (m ⊙ᵣ (D.functor.obj p).1) d ≫ δᵣ Φ m (D.functor.obj p).1 ⊵ᵣ d ≫
        (αᵣ (Φ.obj m) (D.functor.obj p).1 d).inv := by
    rw [← cancel_mono (αᵣ (Φ.obj m) (D.functor.obj p).1 d).hom, Category.assoc,
      δᵣ_associativity, ← Φ.map_comp_assoc, Iso.inv_hom_id, Φ.map_id, Category.id_comp]
    simp
  rw [← reassoc_of% h₂, ← δᵣ_naturality_right_assoc]
  congr 1
  congr 1
  exact (δᵣ_associativity Φ m d (D.functor.obj p).1).symm

/-- The lineator of a product of pairs is that of the factors. -/
theorem pairLineator_tensor (p q : X.carrier × Y.bop.carrier) (m : M.carrier) :
    (pairLineator Φ (p ⊗ q) m).hom ≫ (δ C.functor p q).f ⊵ₗ Φ.obj m ≫
        (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom =
      Φ.map ((δ C.functor p q).f ⊵ₗ m ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom) ≫
        (pairLineator Φ p ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
          (C.functor.obj p).1 ⊴ₗ (pairLineator Φ q m).hom := by
  let R : (C.functor.obj p).1 ⊙ₗ (C.functor.obj q).1 ⊙ₗ Φ.obj m ⟶
      Φ.obj m ⊙ᵣ (D.functor.obj (p ⊗ q)).1 :=
    (C.functor.obj p).1 ⊴ₗ (N.centering q (Φ.obj m)).hom ≫
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 (Φ.obj m)
        (D.functor.obj q).1).inv ≫ (N.centering p (Φ.obj m)).hom ⊵ᵣ (D.functor.obj q).1 ≫
          (αᵣ (Φ.obj m) (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
            Φ.obj m ⊴ᵣ (μ D.functor p q).f
  have hN : (N.centering (p ⊗ q) (Φ.obj m)).hom = (δ C.functor p q).f ⊵ₗ Φ.obj m ≫
      (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom ≫ R :=
    N.centering_tensor p q (Φ.obj m)
  let t : (C.functor.obj (p ⊗ q)).1 ⟶ (C.functor.obj p).1 ⊗ (C.functor.obj q).1 :=
    (δ C.functor p q).f
  have : IsIso t := (Center.forget _).map_isIso (δ C.functor p q)
  have hN' : (N.centering (p ⊗ q) (Φ.obj m)).hom = (t ⊵ₗ Φ.obj m ≫
      (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom) ≫ R :=
    hN.trans (Category.assoc _ _ _).symm
  have : IsIso (t ⊵ₗ Φ.obj m ≫
      (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom) := inferInstance
  have : IsIso ((t ⊵ₗ Φ.obj m ≫
      (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom) ≫ R) := by
    rw [← hN']
    infer_instance
  have : IsIso R := IsIso.of_isIso_comp_left
    (t ⊵ₗ Φ.obj m ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 (Φ.obj m)).hom) R
  refine (cancel_mono R).1 ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (fun x => (pairLineator Φ (p ⊗ q) m).hom ≫ x)
    hN'.symm).trans (pairLineator_centering Φ (p ⊗ q) m))).trans ?_
  simp only [Category.assoc]
  rw [M.centering_tensor]
  dsimp only [R]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, pairLineator_centering,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    ← reassoc_of% (pairLineator_naturality_right Φ p (M.centering q m).hom)]
  have hmid : (pairLineator Φ p (m ⊙ᵣ (D.functor.obj q).1)).hom ≫
      (C.functor.obj p).1 ⊴ₗ δᵣ Φ m (D.functor.obj q).1 ≫
        (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 (Φ.obj m)
          (D.functor.obj q).1).inv =
      Φ.map (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
          (D.functor.obj q).1).inv ≫ δᵣ Φ ((C.functor.obj p).1 ⊙ₗ m) (D.functor.obj q).1 ≫
        (pairLineator Φ p m).hom ⊵ᵣ (D.functor.obj q).1 := by
    rw [← cancel_mono (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 (Φ.obj m)
      (D.functor.obj q).1).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← pairLineator_middle, ← Φ.map_comp_assoc, Iso.inv_hom_id, Φ.map_id, Category.id_comp]
  have h₂ : Φ.map (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
      δᵣ Φ m ((D.functor.obj p).1 ⊗ (D.functor.obj q).1) =
      δᵣ Φ (m ⊙ᵣ (D.functor.obj p).1) (D.functor.obj q).1 ≫
        δᵣ Φ m (D.functor.obj p).1 ⊵ᵣ (D.functor.obj q).1 ≫
          (αᵣ (Φ.obj m) (D.functor.obj p).1 (D.functor.obj q).1).inv := by
    rw [← cancel_mono (αᵣ (Φ.obj m) (D.functor.obj p).1 (D.functor.obj q).1).hom, Category.assoc,
      δᵣ_associativity, ← Φ.map_comp_assoc, Iso.inv_hom_id, Φ.map_id, Category.id_comp]
    simp
  rw [reassoc_of% hmid, ← MonoidalRightAction.comp_actionHomLeft_assoc, pairLineator_centering,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← δᵣ_naturality_left_assoc Φ (M.centering p m).hom, ← reassoc_of% h₂]
  exact map_comp_actionHomRight Φ ((δ C.functor p q).f ⊵ₗ m) _ _ _ _ _ (μ D.functor p q).f

/-- The lineator at the unit pair is given by the unitors. -/
theorem pairLineator_unit (m : M.carrier) :
    (pairLineator Φ (𝟙_ (X.carrier × Y.bop.carrier)) m).hom ≫
        (η C.functor).f ⊵ₗ Φ.obj m ≫ (λₗ (Φ.obj m)).hom =
      Φ.map ((η C.functor).f ⊵ₗ m ≫ (λₗ m).hom) := by
  let t : 𝟙_ D.carrier ⟶ (D.functor.obj (𝟙_ (X.carrier × Y.bop.carrier))).1 := (ε D.functor).f
  have : IsIso t := (Center.forget _).map_isIso (ε D.functor)
  refine (cancel_mono ((ρᵣ (Φ.obj m)).inv ≫ Φ.obj m ⊴ᵣ t)).1 ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (fun x => (pairLineator Φ _ m).hom ≫ x)
    ((Category.assoc _ _ _).trans (N.centering_unit (Φ.obj m)).symm)).trans
      (pairLineator_centering Φ _ m))).trans ?_
  refine (congrArg (fun x => Φ.map x ≫ _) (M.centering_unit m)).trans ?_
  exact map_comp_unitor Φ ((η C.functor).f ⊵ₗ m) _ (ε D.functor).f

section Dense

variable (hC : TensDual.IsCocontDense k (C.functor ⋙ Center.forget C.carrier))
  (hΦ : IsCocontinuousLinear k Φ)

include hC hΦ

/-- Right linear cocontinuous functors are centred. -/
theorem exists_hom_of_rightLinear :
    ∃ G : M ⟶ N, G.toHom.toBimoduleFunctor.toFunctor = Φ := by
  have := N.toBimodCatB.isLocallyPresentable
  have hM := M.toBimodCatB.leftAction_bilinear
  have hN := N.toBimodCatB.leftAction_bilinear
  have tens := C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hF (m : M.carrier) : IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight C.carrier m ⋙ Φ) := (hM.2 m).comp k hΦ
  obtain ⟨l, nl, hl⟩ : ∃ l : ∀ (c : C.carrier) (m : M.carrier),
      Φ.obj (c ⊙ₗ m) ≅ c ⊙ₗ Φ.obj m,
      (∀ {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier),
        Φ.map (f ⊵ₗ m) ≫ (l c' m).hom = (l c m).hom ≫ f ⊵ₗ Φ.obj m) ∧
      ∀ (p : X.carrier × Y.bop.carrier) (m : M.carrier),
        (l (C.functor.obj p).1 m).hom = (pairLineator Φ p m).hom := by
    choose θ hθ using fun m => hC.exists_natIso
      (F := MonoidalLeftAction.actionRight C.carrier m ⋙ Φ)
      (G := MonoidalLeftAction.actionRight C.carrier (Φ.obj m)) (hF m) (hN.2 _)
      (fun p => pairLineator Φ p m) (fun {p q} f => pairLineator_naturality Φ f m)
    exact ⟨fun c m => (θ m).app c, fun f m => (θ m).hom.naturality f, fun p m => hθ m p⟩
  have nr : ∀ (c : C.carrier) {m m' : M.carrier} (g : m ⟶ m'),
      Φ.map (c ⊴ₗ g) ≫ (l c m').hom = (l c m).hom ≫ c ⊴ₗ Φ.map g := by
    intro c m m' g
    let γ : MonoidalLeftAction.actionRight C.carrier m ⋙ Φ ⟶
        MonoidalLeftAction.actionRight C.carrier (Φ.obj m') :=
      { app := fun a => Φ.map (a ⊴ₗ g) ≫ (l a m').hom
        naturality := fun a b f => by
          change Φ.map (f ⊵ₗ m) ≫ Φ.map (b ⊴ₗ g) ≫ (l b m').hom =
            (Φ.map (a ⊴ₗ g) ≫ (l a m').hom) ≫ f ⊵ₗ Φ.obj m'
          rw [← Φ.map_comp_assoc, ← MonoidalLeftAction.action_exchange, Φ.map_comp_assoc, nl,
            Category.assoc] }
    let γ' : MonoidalLeftAction.actionRight C.carrier m ⋙ Φ ⟶
        MonoidalLeftAction.actionRight C.carrier (Φ.obj m') :=
      { app := fun a => (l a m).hom ≫ a ⊴ₗ Φ.map g
        naturality := fun a b f => by
          change Φ.map (f ⊵ₗ m) ≫ (l b m).hom ≫ b ⊴ₗ Φ.map g =
            ((l a m).hom ≫ a ⊴ₗ Φ.map g) ≫ f ⊵ₗ Φ.obj m'
          rw [reassoc_of% (nl f m), ← MonoidalLeftAction.action_exchange, Category.assoc] }
    refine congrArg (fun t => t.app c) (hC.natTrans_ext (hF m) (hN.2 _) (γ := γ) (γ' := γ')
      fun p => ?_)
    change Φ.map ((C.functor.obj p).1 ⊴ₗ g) ≫ (l (C.functor.obj p).1 m').hom =
      (l (C.functor.obj p).1 m).hom ≫ (C.functor.obj p).1 ⊴ₗ Φ.map g
    rw [hl, hl, pairLineator_naturality_right]
  have assoc : ∀ (c c' : C.carrier) (m : M.carrier),
      (l (c ⊗ c') m).hom ≫ (αₗ c c' (Φ.obj m)).hom =
        Φ.map (αₗ c c' m).hom ≫ (l c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (l c' m).hom := by
    intro c c' m
    have na : ∀ {a a' : C.carrier} (f : a ⟶ a') (b : C.carrier),
        Φ.map ((f ▷ b) ⊵ₗ m) ≫ (l (a' ⊗ b) m).hom ≫ (αₗ a' b (Φ.obj m)).hom =
          ((l (a ⊗ b) m).hom ≫ (αₗ a b (Φ.obj m)).hom) ≫ f ⊵ₗ (b ⊙ₗ Φ.obj m) := by
      intro a a' f b
      rw [reassoc_of% (nl (f ▷ b) m), MonoidalLeftAction.whiskerRight_actionHomLeft]
      simp
    have nb : ∀ {a a' : C.carrier} (f : a ⟶ a') (b : C.carrier),
        Φ.map ((f ▷ b) ⊵ₗ m) ≫ Φ.map (αₗ a' b m).hom ≫ (l a' (b ⊙ₗ m)).hom ≫
            a' ⊴ₗ (l b m).hom =
          (Φ.map (αₗ a b m).hom ≫ (l a (b ⊙ₗ m)).hom ≫ a ⊴ₗ (l b m).hom) ≫
            f ⊵ₗ (b ⊙ₗ Φ.obj m) := by
      intro a a' f b
      simp only [Category.assoc]
      rw [MonoidalLeftAction.action_exchange, ← reassoc_of% (nl f (b ⊙ₗ m)),
        ← Φ.map_comp_assoc, ← Φ.map_comp_assoc (αₗ a b m).hom,
        MonoidalLeftAction.whiskerRight_actionHomLeft]
      simp
    have step : ∀ (b : C.carrier),
        (∀ p : X.carrier × Y.bop.carrier,
          (l ((C.functor.obj p).1 ⊗ b) m).hom ≫
              (αₗ (C.functor.obj p).1 b (Φ.obj m)).hom =
            Φ.map (αₗ (C.functor.obj p).1 b m).hom ≫ (l (C.functor.obj p).1 (b ⊙ₗ m)).hom ≫
              (C.functor.obj p).1 ⊴ₗ (l b m).hom) →
        ∀ a, (l (a ⊗ b) m).hom ≫ (αₗ a b (Φ.obj m)).hom =
          Φ.map (αₗ a b m).hom ≫ (l a (b ⊙ₗ m)).hom ≫ a ⊴ₗ (l b m).hom := by
      intro b h a
      let F := (curriedTensor C.carrier).flip.obj b ⋙
        (MonoidalLeftAction.actionRight C.carrier m ⋙ Φ)
      let G := MonoidalLeftAction.actionRight C.carrier (b ⊙ₗ Φ.obj m)
      let γ : F ⟶ G :=
        { app := fun a => (l (a ⊗ b) m).hom ≫ (αₗ a b (Φ.obj m)).hom
          naturality := fun a a' f => na f b }
      let γ' : F ⟶ G :=
        { app := fun a => Φ.map (αₗ a b m).hom ≫ (l a (b ⊙ₗ m)).hom ≫
            a ⊴ₗ (l b m).hom
          naturality := fun a a' f => nb f b }
      exact congrArg (fun t : F ⟶ G => t.app a)
        (hC.natTrans_ext ((tens.2 b).comp k (hF m)) (hN.2 _) (γ := γ) (γ' := γ') h)
    refine step c' (fun p => ?_) c
    let a := (C.functor.obj p).1
    let F := (curriedTensor C.carrier).obj a ⋙ (MonoidalLeftAction.actionRight C.carrier m ⋙ Φ)
    let G := MonoidalLeftAction.actionRight C.carrier (Φ.obj m) ⋙
      (MonoidalLeftAction.curriedAction C.carrier N.carrier).obj a
    let γ : F ⟶ G :=
      { app := fun b => (l (a ⊗ b) m).hom ≫ (αₗ a b (Φ.obj m)).hom
        naturality := fun b b' f => by
          change Φ.map ((a ◁ f) ⊵ₗ m) ≫ (l (a ⊗ b') m).hom ≫ (αₗ a b' (Φ.obj m)).hom =
            ((l (a ⊗ b) m).hom ≫ (αₗ a b (Φ.obj m)).hom) ≫ a ⊴ₗ (f ⊵ₗ Φ.obj m)
          rw [reassoc_of% (nl (a ◁ f) m), MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp }
    let γ' : F ⟶ G :=
      { app := fun b => Φ.map (αₗ a b m).hom ≫ (l a (b ⊙ₗ m)).hom ≫ a ⊴ₗ (l b m).hom
        naturality := fun b b' f => by
          change Φ.map ((a ◁ f) ⊵ₗ m) ≫ Φ.map (αₗ a b' m).hom ≫ (l a (b' ⊙ₗ m)).hom ≫
              a ⊴ₗ (l b' m).hom =
            (Φ.map (αₗ a b m).hom ≫ (l a (b ⊙ₗ m)).hom ≫ a ⊴ₗ (l b m).hom) ≫
              a ⊴ₗ (f ⊵ₗ Φ.obj m)
          simp only [Category.assoc]
          rw [← MonoidalLeftAction.actionHomRight_comp, ← nl f m,
            MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% (nr a (f ⊵ₗ m)),
            ← Φ.map_comp_assoc, ← Φ.map_comp_assoc (αₗ a b m).hom,
            MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp }
    refine congrArg (fun t : F ⟶ G => t.app c')
      (hC.natTrans_ext ((tens.1 a).comp k (hF m)) ((hN.2 _).comp k (hN.1 a)) (γ := γ) (γ' := γ')
        fun q => ?_)
    change (l (a ⊗ (C.functor.obj q).1) m).hom ≫ (αₗ a (C.functor.obj q).1 (Φ.obj m)).hom =
      Φ.map (αₗ a (C.functor.obj q).1 m).hom ≫ (l a ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
        a ⊴ₗ (l (C.functor.obj q).1 m).hom
    let t : (C.functor.obj (p ⊗ q)).1 ⟶ a ⊗ (C.functor.obj q).1 := (δ C.functor p q).f
    have : IsIso t := (Center.forget _).map_isIso (δ C.functor p q)
    refine (cancel_epi (Φ.map (t ⊵ₗ m))).1 ?_
    rw [reassoc_of% (nl t m), hl, hl, hl, ← Φ.map_comp_assoc]
    exact pairLineator_tensor Φ p q m
  have unit : ∀ m : M.carrier, (l (𝟙_ C.carrier) m).hom ≫ (λₗ (Φ.obj m)).hom =
      Φ.map (λₗ m).hom := by
    intro m
    let t : (C.functor.obj (𝟙_ (X.carrier × Y.bop.carrier))).1 ⟶ 𝟙_ C.carrier :=
      (η C.functor).f
    have : IsIso t := (Center.forget _).map_isIso (η C.functor)
    refine (cancel_epi (Φ.map (t ⊵ₗ m))).1 ?_
    rw [reassoc_of% (nl t m), ← Φ.map_comp, hl]
    exact pairLineator_unit Φ m
  have mid : ∀ (c : C.carrier) (m : M.carrier) (d : D.carrier),
      Φ.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫
          (l c (m ⊙ᵣ d)).hom ≫ c ⊴ₗ δᵣ Φ m d =
        δᵣ Φ (c ⊙ₗ m) d ≫ (l c m).hom ⊵ᵣ d ≫
          (TensorCat.BimoduleCategory.middleAssocIso c (Φ.obj m) d).hom := by
    intro c m d
    let F := MonoidalLeftAction.actionRight C.carrier m ⋙
      (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d ⋙ Φ
    let G := MonoidalLeftAction.actionRight C.carrier (Φ.obj m ⊙ᵣ d)
    have hm : ∀ {a b : C.carrier} (f : a ⟶ b),
        (f ⊵ₗ m) ⊵ᵣ d ≫ (TensorCat.BimoduleCategory.middleAssocIso b m d).hom =
          (TensorCat.BimoduleCategory.middleAssocIso a m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := fun f => by
      simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
    have hn : ∀ {a b : C.carrier} (f : a ⟶ b),
        (f ⊵ₗ Φ.obj m) ⊵ᵣ d ≫ (TensorCat.BimoduleCategory.middleAssocIso b (Φ.obj m) d).hom =
          (TensorCat.BimoduleCategory.middleAssocIso a (Φ.obj m) d).hom ≫
            f ⊵ₗ (Φ.obj m ⊙ᵣ d) := fun f => by
      simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 (Φ.obj m)) (𝟙 d)
    have n₁ : ∀ {a b : C.carrier} (f : a ⟶ b),
        Φ.map ((f ⊵ₗ m) ⊵ᵣ d) ≫ Φ.map (TensorCat.BimoduleCategory.middleAssocIso b m d).hom ≫
            (l b (m ⊙ᵣ d)).hom ≫ b ⊴ₗ δᵣ Φ m d =
          (Φ.map (TensorCat.BimoduleCategory.middleAssocIso a m d).hom ≫
            (l a (m ⊙ᵣ d)).hom ≫ a ⊴ₗ δᵣ Φ m d) ≫ f ⊵ₗ (Φ.obj m ⊙ᵣ d) := fun {a b} f => by
      rw [← Φ.map_comp_assoc, hm, Φ.map_comp_assoc, reassoc_of% (nl f (m ⊙ᵣ d)),
        Category.assoc, Category.assoc, MonoidalLeftAction.action_exchange]
    have n₂ : ∀ {a b : C.carrier} (f : a ⟶ b),
        Φ.map ((f ⊵ₗ m) ⊵ᵣ d) ≫ δᵣ Φ (b ⊙ₗ m) d ≫ (l b m).hom ⊵ᵣ d ≫
            (TensorCat.BimoduleCategory.middleAssocIso b (Φ.obj m) d).hom =
          (δᵣ Φ (a ⊙ₗ m) d ≫ (l a m).hom ⊵ᵣ d ≫
            (TensorCat.BimoduleCategory.middleAssocIso a (Φ.obj m) d).hom) ≫
              f ⊵ₗ (Φ.obj m ⊙ᵣ d) := fun {a b} f => by
      rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, nl,
        MonoidalRightAction.comp_actionHomLeft_assoc, hn, Category.assoc, Category.assoc]
    let γ : F ⟶ G :=
      { app := fun a => Φ.map (TensorCat.BimoduleCategory.middleAssocIso a m d).hom ≫
          (l a (m ⊙ᵣ d)).hom ≫ a ⊴ₗ δᵣ Φ m d
        naturality := fun _ _ f => n₁ f }
    let γ' : F ⟶ G :=
      { app := fun a => δᵣ Φ (a ⊙ₗ m) d ≫ (l a m).hom ⊵ᵣ d ≫
          (TensorCat.BimoduleCategory.middleAssocIso a (Φ.obj m) d).hom
        naturality := fun _ _ f => n₂ f }
    refine congrArg (fun t : F ⟶ G => t.app c)
      (hC.natTrans_ext ((hM.2 m).comp k ((M.toBimodCatB.rightAction_bilinear.1 d).comp k hΦ))
        (hN.2 _) (γ := γ) (γ' := γ') fun p => ?_)
    change Φ.map (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).hom ≫
        (l (C.functor.obj p).1 (m ⊙ᵣ d)).hom ≫ (C.functor.obj p).1 ⊴ₗ δᵣ Φ m d =
      δᵣ Φ ((C.functor.obj p).1 ⊙ₗ m) d ≫ (l (C.functor.obj p).1 m).hom ⊵ᵣ d ≫
        (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 (Φ.obj m) d).hom
    rw [hl, hl]
    exact pairLineator_middle Φ p m d
  let r : Φ.RightLinear D.carrier := inferInstance
  let G : M.toBimodCatB ⟶ N.toBimodCatB :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          leftLinear := TensorCat.leftLinearOfLineator Φ l nl nr assoc unit
          rightLinear := r
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := mid }
      preservesColimits := hΦ.2.2 }
  refine ⟨⟨G, fun p m => ?_⟩, rfl⟩
  change Φ.map (M.centering p m).hom ≫ δᵣ Φ m (D.functor.obj p).1 =
    (l (C.functor.obj p).1 m).hom ≫ (N.centering p (Φ.obj m)).hom
  rw [hl, pairLineator_centering]

end Dense

/-- Out of a product algebra right linear cocontinuous functors are centred. -/
theorem exists_hom_productAlg {W : BrTensCat k} (π : BrTensCat.Product X Y.bop W)
    {M N : CenteredBimod (TwoCells.productAlg π) D} (Φ : M.carrier ⥤ N.carrier)
    [Φ.RightLinear D.carrier] (hΦ : IsCocontinuousLinear k Φ) :
    ∃ G : M ⟶ N, G.toHom.toBimoduleFunctor.toFunctor = Φ :=
  exists_hom_of_rightLinear Φ (TwoCells.isCocontDense_pairs π) hΦ

end BraidedDualizability.LevelOne

end
