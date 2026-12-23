/-
The unit constraints of composition of central algebras on the presentations by actions.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.PrTensor.RegularAlgebra

/-!
# Unit constraints of the action presentations

* `BraidedDualizability.exists_rightUnitConstraint`: on the presentation of a central algebra
  `C` as `C ⊠ B` by the right action, the unit constraint `f ⊠ 𝟙 ≅ f` of that action is
  monoidal and carries the identification of central functors to the passage of `b` across
  the balancing.
* `BraidedDualizability.exists_leftUnitConstraint`: for the regular central algebra, the
  same for `𝟙 ⊠ f ≅ f` and the passage of `a`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂ u

section Regular

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

attribute [local instance] CentralAlg.Regular.leftFunctorMonoidal
  CentralAlg.Regular.rightFunctorMonoidal

variable {A B : BrTensCat k}

/-- The isomorphism of the left regular endofunctor with the identity is the right unitor. -/
theorem regularLeftIso_hom_app (X : B.carrier) :
    (CentralAlg.Regular.canonical B).leftFunctorIso.hom.app X = (ρ_ X).hom := by
  change (X ◁ 𝟙 (𝟙_ B.carrier)) ≫ (ρ_ X).hom = _
  simp

/-- The isomorphism of the right regular endofunctor with the identity is the left unitor. -/
theorem regularRightIso_hom_app (X : B.carrier) :
    (CentralAlg.Regular.canonical B).rightFunctorIso.hom.app X = (λ_ X).hom := by
  change (𝟙 (𝟙_ B.carrier) ▷ X) ≫ (λ_ X).hom = _
  simp

/-- The unit constraint of the right action through a central functor. -/
theorem actionUnit_hom (C : CentralAlg A B) (f : C.carrier) :
    (ρᵣ[B.carrier] f).hom = f ◁ (η C.right).f ≫ (ρ_ f).hom := by
  change f ◁ ((η C.right).f ≫ 𝟙 _) ≫ (ρ_ f).hom = _
  rw [Category.comp_id]

/-- The tensor constraint of the action of the Drinfeld centre at objects over the unit is the
tensor product of the unit constraints. -/
theorem actCenterμ_unit_aux {M : Type*} [Category M] [MonoidalCategory M] (f f' : M) (z : Center M)
    (e : z ⟶ 𝟙_ (Center M)) :
    actCenterμ f z f' z ≫ (f ⊗ f') ◁ (e.f ⊗ₘ e.f) ≫
        (f ⊗ f') ◁ (λ_ (𝟙_ M)).hom ≫ (ρ_ (f ⊗ f')).hom =
      (f ◁ e.f ≫ (ρ_ f).hom) ⊗ₘ (f' ◁ e.f ≫ (ρ_ f').hom) := by
  have h := actCenterμ_natural (𝟙 f) e (𝟙 f') e
  simp only [id_tensorHom] at h
  rw [MonoidalCategory.whiskerLeft_id, id_tensorHom] at h
  rw [← reassoc_of% h]
  refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _)
  refine congrArg (_ ≫ ·) ?_
  simp [actCenterμ, Center.tensorUnit_β]
  monoidal

/-- A strong monoidal functor at two unit objects: multiply and then forget is forget and then
multiply. -/
theorem μ_map_leftUnitor_η {E Z : Type*} [Category E] [MonoidalCategory E] [Category Z]
    [MonoidalCategory Z] (F : E ⥤ Z) [F.Monoidal] :
    μ F (𝟙_ E) (𝟙_ E) ≫ F.map (λ_ (𝟙_ E)).hom ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ Z)).hom := by
  have h := Functor.LaxMonoidal.left_unitality F (𝟙_ E)
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, h]
  simp [← comp_whiskerRight_assoc]

/-- Whiskering of an equation between morphisms into the unit object. -/
theorem whiskerLeft_unit_aux {M : Type*} [Category M] [MonoidalCategory M] (g : M) {z zz P : M}
    (act : P ⟶ g ⊗ (z ⊗ z)) (m : z ⊗ z ⟶ zz) (l : zz ⟶ z) (n : z ⟶ 𝟙_ M)
    (h : m ≫ l ≫ n = (n ⊗ₘ n) ≫ (λ_ (𝟙_ M)).hom) :
    (act ≫ g ◁ m) ≫ g ◁ l ≫ g ◁ n ≫ (ρ_ g).hom =
      act ≫ g ◁ (n ⊗ₘ n) ≫ g ◁ (λ_ (𝟙_ M)).hom ≫ (ρ_ g).hom := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]

/-- A unit constraint followed by its inverse, whiskered by the unit object. -/
theorem unit_aux {M : Type*} [Category M] [MonoidalCategory M] {z : M} (e : 𝟙_ M ⟶ z)
    (n : z ⟶ 𝟙_ M) (h : e ≫ n = 𝟙 _) :
    ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ e) ≫ 𝟙_ M ◁ n ≫ (ρ_ (𝟙_ M)).hom = 𝟙 _ := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp [← unitors_equal]

/-- For a right action, passing an object across the unit is the left unitor. -/
theorem actionUnit_unitor_aux {E M : Type*} [Category E] [MonoidalCategory E] [Category M]
    [MonoidalRightAction E M] (X : M) (b : E) {Y : M} (rest : X ⊙ᵣ b ⟶ Y) :
    X ⊴ᵣ (λ_ b).hom ≫ rest = X ⊴ᵣ ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ E)) ≫
      (X ⊴ᵣ ((ρ_ b).hom ▷ 𝟙_ E) ≫ (αᵣ X b (𝟙_ E)).hom) ≫ (ρᵣ[E] (X ⊙ᵣ b)).hom ≫ rest := by
  simp only [Category.assoc]
  rw [← reassoc_of% (MonoidalRightAction.actionHom_rightUnitor b X)]
  simp only [← MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc]
  simp

/-- The action presentation of a central algebra `C` as `C ⊠ B` is the right unit constraint of the
composition. -/
theorem exists_rightUnitConstraint (C : CentralAlg A B) :
    let r := CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)
    ∃ ψ : ∀ f : C.carrier,
        (r.balanced.functor.obj f).obj (𝟙_ B.carrier) ≅ f,
      (∀ {f f' : C.carrier} (u : f ⟶ f'),
        (r.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ f').hom = (ψ f).hom ≫ u) ∧
      (∀ f f' : C.carrier,
        μ (Functor.uncurry.obj r.balanced.functor) (f, 𝟙_ B.carrier) (f', 𝟙_ B.carrier) ≫
            (Functor.uncurry.obj r.balanced.functor).map
                (Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ B.carrier)).hom) ≫
              (ψ (f ⊗ f')).hom =
          (ψ f).hom ⊗ₘ (ψ f').hom) ∧
      (ε (Functor.uncurry.obj r.balanced.functor) ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧
      ∀ (a : A.carrier) (b : B.carrier),
        r.centralIso.hom.app (a, b) =
          (r.balanced.functor.obj (C.left.obj a).1).map
              ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)) ≫
            (r.balanced.balancing (C.left.obj a).1 b (𝟙_ B.carrier)).inv ≫
              (ψ ((C.left.obj a).1 ⊙ᵣ b)).hom ≫
                (μ C.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                  (C.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f := by
  intro r
  refine ⟨fun f => ρᵣ[B.carrier] f, ?_, ?_, ?_, ?_⟩
  · intro f f' u
    exact MonoidalRightAction.actionUnitIso_hom_naturality (C := B.carrier) u |>.symm
  · intro f f'
    have hh := congrArg Center.Hom.f (μ_map_leftUnitor_η C.right)
    have hμ := actFunctorMonoidal_μ C.right f (𝟙_ B.carrier) f' (𝟙_ B.carrier)
    have hm := actFunctor_map_snd C.right (f ⊗ f') (λ_ (𝟙_ B.bop.carrier)).hom
    rw [actionUnit_hom, actionUnit_hom, actionUnit_hom]
    refine (congrArg₂ (fun s t => s ≫ t ≫ _) hμ hm).trans ?_
    exact (whiskerLeft_unit_aux (f ⊗ f') _ _ _ _ hh).trans
      (actCenterμ_unit_aux f f' _ (η C.right))
  · rw [actionUnit_hom]
    refine (congrArg (· ≫ _) (actFunctorMonoidal_ε C.right)).trans ?_
    exact unit_aux _ _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.right))
  · intro a b
    refine (centerCentralIso_hom_app C.left C.right C.functor (prodSectIso C.functor) _
      (CentralAlg.Regular.canonical B).rightFunctorIso (a, b)).trans ?_
    have hb : ((CentralAlg.Composite.rightUnit C
        (CentralAlg.Regular.canonical B)).balanced.balancing
        (C.left.obj a).1 b (𝟙_ B.carrier)).inv =
      (C.left.obj a).1 ⊴ᵣ
          ((CentralAlg.Regular.canonical B).leftFunctorIso.hom.app b ▷ 𝟙_ B.carrier) ≫
        (αᵣ (C.left.obj a).1 b (𝟙_ B.carrier)).hom := rfl
    rw [hb, regularLeftIso_hom_app]
    refine Eq.trans ?_ (actionUnit_unitor_aux (E := B.carrier) (C.left.obj a).1 b _)
    rw [regularRightIso_hom_app]
    rfl

/-- The tensor constraint of the action at unit objects in the first and third places. -/
theorem left_tensor_aux {M : Type*} [Category M] [MonoidalCategory M] (z z' : Center M)
    {zz y y' : M} (m : z.1 ⊗ z'.1 ⟶ zz) (r : zz ⟶ y ⊗ y') (s : z.1 ⟶ y) (s' : z'.1 ⟶ y')
    (h : m ≫ r = s ⊗ₘ s') :
    (actCenterμ (𝟙_ M) z (𝟙_ M) z' ≫ (𝟙_ M ⊗ 𝟙_ M) ◁ m) ≫ (λ_ (𝟙_ M)).hom ▷ zz ≫
        𝟙_ M ◁ r ≫ (λ_ (y ⊗ y')).hom =
      (𝟙_ M ◁ s ≫ (λ_ y).hom) ⊗ₘ (𝟙_ M ◁ s' ≫ (λ_ y').hom) := by
  simp only [leftUnitor_naturality, actCenterμ]
  rw [halfBraiding_tensorUnit]
  refine Eq.trans (b := ((λ_ z.1).hom ⊗ₘ (λ_ z'.1).hom) ≫ m ≫ r) ?_ ?_
  · monoidal
  · rw [h, tensorHom_comp_tensorHom]

/-- A unit constraint followed by its inverse under the left unitor. -/
theorem left_unit_aux {M : Type*} [Category M] [MonoidalCategory M] {z : M} (e : 𝟙_ M ⟶ z)
    (n : z ⟶ 𝟙_ M) (h : e ≫ n = 𝟙 _) :
    ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ e) ≫ 𝟙_ M ◁ n ≫ (λ_ (𝟙_ M)).hom = 𝟙 _ := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp

/-- Passing an object across the unit from the left, in the regular action. -/
theorem leftUnitor_tensor_aux {M : Type*} [Category M] [MonoidalCategory M] (a b : M) {S : M}
    (P : (𝟙_ M ⊗ a) ⊗ (𝟙_ M ⊗ (𝟙_ M ⊗ b)) ⟶ S) (r : S ⟶ (a ⊗ 𝟙_ M) ⊗ (𝟙_ M ⊗ b))
    (h : P ≫ r = ((λ_ a).hom ⊗ₘ (λ_ (𝟙_ M ⊗ b)).hom) ≫ (ρ_ a).inv ▷ (𝟙_ M ⊗ b)) :
    (a ⊗ 𝟙_ M) ◁ (𝟙_ M ◁ (λ_ b).hom) =
      ((ρ_ a).hom ≫ (λ_ a).inv ≫ 𝟙_ M ◁ (λ_ a).inv) ▷ (𝟙_ M ⊗ (𝟙_ M ⊗ b)) ≫
        ((α_ (𝟙_ M) (𝟙_ M ⊗ a) (𝟙_ M ⊗ (𝟙_ M ⊗ b))).hom ≫ 𝟙_ M ◁ P) ≫
          𝟙_ M ◁ r ≫ (λ_ _).hom := by
  have e : 𝟙_ M ◁ (λ_ b).hom = (λ_ (𝟙_ M ⊗ b)).hom := by monoidal
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h, e]
  monoidal

/-- The inverse of the isomorphism of the left regular endofunctor with the identity. -/
theorem regularLeftIso_inv_app (X : A.carrier) :
    (CentralAlg.Regular.canonical A).leftFunctorIso.inv.app X = (ρ_ X).inv := by
  exact (Iso.inv_eq_inv ((CentralAlg.Regular.canonical A).leftFunctorIso.app X) (ρ_ X)).2
    (regularLeftIso_hom_app X)

/-- A monoidal transformation to the identity functor on a tensor product after a morphism of the
first factor. -/
theorem map_isMonoidal_aux {E : Type*} [Category E] [MonoidalCategory E] {F : E ⥤ E}
    [F.LaxMonoidal] (τ : F ⟶ 𝟭 E) (h : NatTrans.IsMonoidal τ) (x y : E) {x' : E} (u : x ⟶ x') :
    μ F x y ≫ F.map (u ▷ y) ≫ τ.app (x' ⊗ y) = (τ.app x ⊗ₘ τ.app y) ≫ u ▷ y := by
  have h' := h.tensor x y
  simp only [Functor.LaxMonoidal.id_μ, Category.comp_id] at h'
  rw [τ.naturality, ← Category.assoc, h']
  rfl

/-- The two conditions on a monoidal transformation to the identity functor. -/
theorem app_isMonoidal_aux {E : Type*} [Category E] [MonoidalCategory E] {F : E ⥤ E}
    [F.LaxMonoidal] (τ : F ⟶ 𝟭 E) (h : NatTrans.IsMonoidal τ) :
    (∀ x y : E, μ F x y ≫ τ.app (x ⊗ y) = τ.app x ⊗ₘ τ.app y) ∧
      ε F ≫ τ.app (𝟙_ E) = 𝟙 _ :=
  ⟨fun x y => (h.tensor x y).trans (Category.comp_id _), h.unit⟩

/-- Naturality of the unit constraint built from a transformation to the identity functor. -/
theorem natural_unit_aux {E : Type*} [Category E] [MonoidalCategory E] {F : E ⥤ E}
    (τ : F ⟶ 𝟭 E) {x y : E} (u : x ⟶ y) :
    𝟙_ E ◁ F.map u ≫ 𝟙_ E ◁ τ.app y ≫ (λ_ y).hom =
      (𝟙_ E ◁ τ.app x ≫ (λ_ x).hom) ≫ u := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, τ.naturality]
  simp

/-- The action presentation of the regular central algebra as its own square is also the left unit
constraint of the composition. -/
theorem exists_leftUnitConstraint (A : BrTensCat k) :
    let l := CentralAlg.Composite.rightUnit (CentralAlg.regular A) (CentralAlg.Regular.canonical A)
    ∃ ψ : ∀ f : (CentralAlg.regular A).carrier,
        (l.balanced.functor.obj (𝟙_ A.carrier)).obj f ≅ f,
      (∀ {f f' : (CentralAlg.regular A).carrier} (u : f ⟶ f'),
        (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ f').hom = (ψ f).hom ≫ u) ∧
      (∀ f f' : (CentralAlg.regular A).carrier,
        μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ A.carrier, f) (𝟙_ A.carrier, f') ≫
            (Functor.uncurry.obj l.balanced.functor).map
                (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (f ⊗ f'))) ≫
              (ψ (f ⊗ f')).hom =
          (ψ f).hom ⊗ₘ (ψ f').hom) ∧
      (ε (Functor.uncurry.obj l.balanced.functor) ≫ (ψ (𝟙_ (CentralAlg.regular A).carrier)).hom =
        𝟙 (𝟙_ (CentralAlg.regular A).carrier)) ∧
      ∀ (a : A.carrier) (b : A.carrier),
        l.centralIso.hom.app (a, b) =
          (l.balanced.functor.map ((ρ_ a).hom ≫ (λ_ a).inv ≫
                (𝟙_ A.carrier ◁ (λ_ a).inv))).app ((CentralAlg.regular A).right.obj b).1 ≫
            (l.balanced.balancing (𝟙_ A.carrier) a ((CentralAlg.regular A).right.obj b).1).hom ≫
              (ψ (a ⊙ₗ ((CentralAlg.regular A).right.obj b).1)).hom ≫
                (μ (CentralAlg.regular A).functor (a, 𝟙_ A.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                  ((CentralAlg.regular A).functor.map
                    (Prod.mkHom (ρ_ a).hom (λ_ (b : A.bop.carrier)).hom)).f := by
  intro l
  let R := CentralAlg.Regular.canonical A
  have hR := R.rightFunctorIso_isMonoidal
  obtain ⟨hμ', hε'⟩ := app_isMonoidal_aux R.rightFunctorIso.hom hR
  refine ⟨fun f => whiskerLeftIso (𝟙_ A.carrier) (R.rightFunctorIso.app f) ≪≫ λ_ f, ?_, ?_, ?_, ?_⟩
  · intro (f : A.carrier) (f' : A.carrier) (u : f ⟶ f')
    exact natural_unit_aux R.rightFunctorIso.hom u
  · intro (f : A.carrier) (f' : A.carrier)
    have hh : (μ (CentralAlg.regular A).right f f').f ≫ R.rightFunctorIso.hom.app (f ⊗ f') =
        R.rightFunctorIso.hom.app f ⊗ₘ R.rightFunctorIso.hom.app f' :=
      (congrArg (· ≫ _) (Category.id_comp _).symm).trans (hμ' f f')
    have hμ := actFunctorMonoidal_μ (CentralAlg.regular A).right (𝟙_ A.carrier) f
      (𝟙_ A.carrier) f'
    have hm := actFunctor_map_fst (CentralAlg.regular A).right (λ_ (𝟙_ A.carrier)).hom (f ⊗ f')
    refine (congrArg₂ (fun s t => s ≫ t ≫ _) hμ hm).trans ?_
    exact left_tensor_aux _ _ _ _ _ _ hh
  · refine (congrArg (· ≫ _) (actFunctorMonoidal_ε (CentralAlg.regular A).right)).trans ?_
    exact left_unit_aux _ _ ((congrArg (· ≫ _) (Category.id_comp _).symm).trans hε')
  · intro (a : A.carrier) (b : A.carrier)
    refine (centerCentralIso_hom_app (CentralAlg.regular A).left (CentralAlg.regular A).right
      (CentralAlg.regular A).functor (prodSectIso (CentralAlg.regular A).functor) _
      R.rightFunctorIso (a, b)).trans ?_
    have h0 := map_isMonoidal_aux R.rightFunctorIso.hom hR a
      (((CentralAlg.regular A).right.obj b).1 : A.carrier) (R.leftFunctorIso.inv.app a)
    have h1 : (μ (CentralAlg.regular A).right a ((CentralAlg.regular A).right.obj b).1 ≫
          (CentralAlg.regular A).right.map
            (R.leftFunctorIso.inv.app a ▷ ((CentralAlg.regular A).right.obj b).1)).f ≫
        R.rightFunctorIso.hom.app
          (((CentralAlg.regular A).left.obj a).1 ⊗ ((CentralAlg.regular A).right.obj b).1) =
        (R.rightFunctorIso.hom.app a ⊗ₘ
          R.rightFunctorIso.hom.app ((CentralAlg.regular A).right.obj b).1) ≫
        R.leftFunctorIso.inv.app a ▷ ((CentralAlg.regular A).right.obj b).1 :=
      ((congrArg (fun t => (t ≫ ((CentralAlg.regular A).right.map _).f) ≫ _)
        (Category.id_comp _).symm).trans (Category.assoc _ _ _)).trans h0
    have e1 := regularRightIso_hom_app a
    have e2 := regularRightIso_hom_app (((CentralAlg.regular A).right.obj b).1 : A.carrier)
    have e3 := regularLeftIso_inv_app a
    have key := leftUnitor_tensor_aux (M := A.carrier) a b _ _
      (h1.trans (congrArg₂ (fun s t => s ≫ t ▷ _) (congrArg₂ (· ⊗ₘ ·) e1 e2) e3))
    have hbal := centralRightAction_twistedBalancing_hom (CentralAlg.regular A).right R.leftFunctor
      R.leftFunctorIso (𝟙_ A.carrier) a ((CentralAlg.regular A).right.obj b).1
    have e5 : ((CentralAlg.regular A).right.map (R.rightFunctorIso.hom.app b)).f =
        𝟙_ A.carrier ◁ (λ_ b).hom :=
      (Category.comp_id _).symm.trans
        (((congrArg (fun t => ((CentralAlg.regular A).right.map t).f ≫ 𝟙 _)
          (regularRightIso_hom_app b))).trans ?_)
    · refine (congrArg (fun t => (((CentralAlg.regular A).left.obj a).1 ◁ t) ≫ _) e5).trans ?_
      refine Eq.trans (congrArg (· ≫ _) key) ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (fun t => t ≫ _) hbal.symm
    · simp only [Category.comp_id]
      exact MonoidalCategory.id_tensorHom (𝟙_ A.carrier) (λ_ b).hom

end Regular

end BraidedDualizability
