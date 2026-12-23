/-
The representations of the gadget quiver as a finite bimodule category.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Generators
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.TC.Vect

/-!
# The gadget as a finite bimodule category

Over a semisimple finite tensor category, with a label `G` that detects zero objects, the
representations of the gadget form a finite bimodule category from vector spaces to the tensor
category.

* `FieldTheoryResults.Spherical.Gadget.Rep.isFiniteAbelian`: the finite linear abelian structure.
* `FieldTheoryResults.Spherical.Gadget.bimodule`: the bimodule category.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

noncomputable section

namespace Rep

universe v u

variable {n : ℕ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {G : C}
  {f : Fin n → (G ⊗ G ⟶ G)}

/-- Morphisms of representations form finite-dimensional spaces. -/
theorem finite_hom (hfin : ∀ a b : C, Module.Finite k (a ⟶ b)) (X Y : Rep G f) :
    Module.Finite k (X ⟶ Y) := by
  have := fun p => hfin (X.obj p) (Y.obj p)
  let φ : (X ⟶ Y) →ₗ[k] ∀ p, X.obj p ⟶ Y.obj p :=
    { toFun := fun ψ p => ψ.app p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun _ _ h => hom_ext (congrFun h)

attribute [local instance] rightAction

variable [HasFiniteBiproducts C] [PreservesFiniteColimits (tensorLeft G)]

/-- The representations of the gadget form a finite linear abelian category when every object is
projective and `G` detects zero objects. -/
theorem isFiniteAbelian (hfin : ∀ a b : C, Module.Finite k (a ⟶ b))
    (hproj : ∀ x : C, Projective x) (hG : ∀ x : C, (∀ g : G ⟶ x, g = 0) → IsZero x) :
    IsFiniteAbelian k (Rep G f) := by
  let : Abelian (Rep G f) := Rep.abelian
  -- the free representations on `G` and their descents
  have key : ∀ p : Vert n, ∃ (P : Rep G f) (ι : G ⟶ P.obj p),
      (∀ X (h : G ⟶ X.obj p), ∃ φ : P ⟶ X, ι ≫ φ.app p = h) ∧
      ∀ (X : Rep G f) (φ ψ : P ⟶ X), ι ≫ φ.app p = ι ≫ ψ.app p → φ = ψ := by
    intro p
    cases p with
    | top =>
      refine ⟨single .top G, eqToHom (single_obj_self _ _).symm, fun X h => ?_,
        fun X φ ψ h => (isSupported_single _ G).hom_ext_src ((cancel_epi _).1 h)⟩
      exact ⟨fromSupported (isSupported_single _ G) (eqToHom (single_obj_self _ _) ≫ h)
        fun q hq => absurd hq (not_lt.2 (Vert.depth_le q)), by simp⟩
    | node u =>
      cases u with
      | s =>
        refine ⟨hat (tensorObj (atS G f) G), (λ_ G).inv, fun X h => ⟨hatDesc
          (fun
            | .s => (λ_ G).hom ≫ h
            | .s' => 0
            | .c => G ◁ h ≫ X.act .uc
            | .d => G ◁ h ≫ X.act .ud
            | .d' => 0
            | .y i => G ◁ h ≫ X.act .ud ≫ X.arr (.b i))
          (fun e => ?_) (fun e => ?_), by simp⟩, fun X φ ψ h => ?_⟩
        · cases e with
          | uc =>
            change G ◁ ((λ_ G).hom ≫ h) ≫ X.act .uc =
              ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ G ◁ h ≫ X.act .uc
            simp
          | ud =>
            change G ◁ ((λ_ G).hom ≫ h) ≫ X.act .ud =
              ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ G ◁ h ≫ X.act .ud
            simp
          | ud' => exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
          | a i =>
            change G ◁ (G ◁ h ≫ X.act .uc) ≫ X.act (.a i) =
              ((α_ G G G).inv ≫ f i ▷ G) ≫ G ◁ h ≫ X.act .ud ≫ X.arr (.b i)
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, X.rel i,
              associator_inv_naturality_right_assoc, whisker_exchange_assoc, Category.assoc]
        · cases e with
          | w => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | b i =>
            change (G ◁ h ≫ X.act .ud) ≫ X.arr (.b i) =
              𝟙 G ▷ G ≫ G ◁ h ≫ X.act .ud ≫ X.arr (.b i)
            simp
          | b' i => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
        · have h' : φ.app (.node .s) = ψ.app (.node .s) := (cancel_epi _).1 h
          have hd : φ.app (.node .d) = ψ.app (.node .d) := by
            have hφ := φ.comm_act .ud
            rw [h', ψ.comm_act .ud] at hφ
            exact ((cancel_epi ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G)).1 hφ).symm
          refine hat_hom_ext fun q => ?_
          cases q with
          | s => exact h'
          | s' => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | c =>
            have hφ := φ.comm_act .uc
            rw [h', ψ.comm_act .uc] at hφ
            exact ((cancel_epi ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G)).1 hφ).symm
          | d => exact hd
          | d' => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | y i =>
            have hφ := φ.comm_arr (.b i)
            rw [hd, ψ.comm_arr (.b i)] at hφ
            exact ((cancel_epi (𝟙 G ▷ G)).1 hφ).symm
      | s' =>
        refine ⟨hat (tensorObj (atS' G f) G), (λ_ G).inv, fun X h => ⟨hatDesc
          (fun
            | .s => 0
            | .s' => (λ_ G).hom ≫ h
            | .c => (λ_ G).hom ≫ h ≫ X.arr .w
            | .d => 0
            | .d' => G ◁ h ≫ X.act .ud'
            | .y i => G ◁ h ≫ X.act .ud' ≫ X.arr (.b' i))
          (fun e => ?_) (fun e => ?_), by simp⟩, fun X φ ψ h => ?_⟩
        · cases e with
          | uc => exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
          | ud => exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
          | ud' =>
            change G ◁ ((λ_ G).hom ≫ h) ≫ X.act .ud' =
              ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ G ◁ h ≫ X.act .ud'
            simp
          | a i =>
            change G ◁ ((λ_ G).hom ≫ h ≫ X.arr .w) ≫ X.act (.a i) =
              ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ G ◁ h ≫ X.act .ud' ≫ X.arr (.b' i)
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, X.rel' i]
            simp
        · cases e with
          | w =>
            change ((λ_ G).hom ≫ h) ≫ X.arr .w = 𝟙 (𝟙_ C) ▷ G ≫ (λ_ G).hom ≫ h ≫ X.arr .w
            simp
          | b i => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | b' i =>
            change (G ◁ h ≫ X.act .ud') ≫ X.arr (.b' i) =
              𝟙 G ▷ G ≫ G ◁ h ≫ X.act .ud' ≫ X.arr (.b' i)
            simp
        · have h' : φ.app (.node .s') = ψ.app (.node .s') := (cancel_epi _).1 h
          have hd : φ.app (.node .d') = ψ.app (.node .d') := by
            have hφ := φ.comm_act .ud'
            rw [h', ψ.comm_act .ud'] at hφ
            exact ((cancel_epi ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G)).1 hφ).symm
          refine hat_hom_ext fun q => ?_
          cases q with
          | s => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | s' => exact h'
          | c =>
            have hφ := φ.comm_arr .w
            rw [h', ψ.comm_arr .w] at hφ
            exact ((cancel_epi (𝟙 (𝟙_ C) ▷ G)).1 hφ).symm
          | d => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
          | d' => exact hd
          | y i =>
            have hφ := φ.comm_arr (.b' i)
            rw [hd, ψ.comm_arr (.b' i)] at hφ
            exact ((cancel_epi (𝟙 G ▷ G)).1 hφ).symm
      | c =>
        refine ⟨hat (tensorObj (atC G f) G), (λ_ G).inv, fun X h => ⟨hatDesc
          (fun
            | .s => 0
            | .s' => 0
            | .c => (λ_ G).hom ≫ h
            | .d => 0
            | .d' => 0
            | .y i => G ◁ h ≫ X.act (.a i))
          (fun e => ?_) (fun e => by
            cases e <;> exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _),
          by simp⟩, fun X φ ψ h => ?_⟩
        · cases e with
          | a i =>
            change G ◁ ((λ_ G).hom ≫ h) ≫ X.act (.a i) =
              ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ G ◁ h ≫ X.act (.a i)
            simp
          | _ => exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
        · have h' : φ.app (.node .c) = ψ.app (.node .c) := (cancel_epi _).1 h
          refine hat_hom_ext fun q => ?_
          cases q with
          | c => exact h'
          | y i =>
            have hφ := φ.comm_act (.a i)
            rw [h', ψ.comm_act (.a i)] at hφ
            exact ((cancel_epi ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G)).1 hφ).symm
          | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
      | d =>
        refine ⟨hat (tensorObj (atD G f) G), (λ_ G).inv, fun X h => ⟨hatDesc
          (fun
            | .d => (λ_ G).hom ≫ h
            | .y i => (λ_ G).hom ≫ h ≫ X.arr (.b i)
            | .s => 0
            | .s' => 0
            | .c => 0
            | .d' => 0)
          (fun e => by
            cases e <;>
              exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _)
          (fun e => ?_), by simp⟩, fun X φ ψ h => ?_⟩
        · cases e with
          | b i =>
            change ((λ_ G).hom ≫ h) ≫ X.arr (.b i) =
              𝟙 (𝟙_ C) ▷ G ≫ (λ_ G).hom ≫ h ≫ X.arr (.b i)
            simp
          | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
        · have h' : φ.app (.node .d) = ψ.app (.node .d) := (cancel_epi _).1 h
          refine hat_hom_ext fun q => ?_
          cases q with
          | d => exact h'
          | y i =>
            have hφ := φ.comm_arr (.b i)
            rw [h', ψ.comm_arr (.b i)] at hφ
            exact ((cancel_epi (𝟙 (𝟙_ C) ▷ G)).1 hφ).symm
          | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
      | d' =>
        refine ⟨hat (tensorObj (atD' G f) G), (λ_ G).inv, fun X h => ⟨hatDesc
          (fun
            | .d' => (λ_ G).hom ≫ h
            | .y i => (λ_ G).hom ≫ h ≫ X.arr (.b' i)
            | .s => 0
            | .s' => 0
            | .c => 0
            | .d => 0)
          (fun e => by
            cases e <;>
              exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _)
          (fun e => ?_), by simp⟩, fun X φ ψ h => ?_⟩
        · cases e with
          | b' i =>
            change ((λ_ G).hom ≫ h) ≫ X.arr (.b' i) =
              𝟙 (𝟙_ C) ▷ G ≫ (λ_ G).hom ≫ h ≫ X.arr (.b' i)
            simp
          | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
        · have h' : φ.app (.node .d') = ψ.app (.node .d') := (cancel_epi _).1 h
          refine hat_hom_ext fun q => ?_
          cases q with
          | d' => exact h'
          | y i =>
            have hφ := φ.comm_arr (.b' i)
            rw [h', ψ.comm_arr (.b' i)] at hφ
            exact ((cancel_epi (𝟙 (𝟙_ C) ▷ G)).1 hφ).symm
          | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
      | y i =>
        let S : Rep G f := single (.node (.y i)) G
        have hS : S.IsSupported (.node (.y i)) := isSupported_single _ G
        refine ⟨hat S, eqToHom (single_obj_self _ _).symm, fun X h => ⟨hatDesc
          (fun q => spot (X := S) (Y := X) (.node (.y i))
            (eqToHom (single_obj_self _ _) ≫ h) (.node q))
          (fun e => ?_) (fun e => ?_), by simp; exact (eqToHom_trans_assoc _ _ _).trans (by simp)⟩,
              fun X φ ψ h => ?_⟩
        · exact (isZero_tensor (hS _ (by cases e <;> simp))).eq_of_src _ _
        · exact (hS _ (by cases e <;> simp)).eq_of_src _ _
        · refine hat_hom_ext fun q => ?_
          by_cases hq : Vert.node q = .node (.y i)
          · obtain rfl : q = .y i := by simpa using hq
            exact (cancel_epi _).1 h
          · exact (hS _ hq).eq_of_src _ _
  choose P ι hP hP' using key
  have hP0 : ∀ p, Projective (P p) := fun p => by
    refine ⟨fun {E X} g e he => ?_⟩
    have := epi_app e p
    have := hproj G
    obtain ⟨φ, hφ⟩ := hP p E (Projective.factorThru (ι p ≫ g.app p) (e.app p))
    refine ⟨φ, hP' p X _ _ ?_⟩
    rw [comp_app, ← Category.assoc, hφ, Projective.factorThru_comp]
  have : HasFiniteBiproducts (Rep G f) := HasFiniteBiproducts.of_hasFiniteProducts
  have hQ : Projective (⨁ P) := ⟨fun g e _ => ⟨biproduct.desc fun p =>
    Projective.factorThru (biproduct.ι P p ≫ g) e,
      biproduct.hom_ext' _ _ fun p => by simp⟩⟩
  have hdet : ∀ X : Rep G f, (∀ g : ⨁ P ⟶ X, g = 0) → IsZero X := fun X hX =>
    isZero_of_obj fun p => hG _ fun h => by
      obtain ⟨φ, hφ⟩ := hP p X h
      have h0 : φ = 0 := by
        have := congrArg (fun t => biproduct.ι P p ≫ t) (hX (biproduct.π P p ≫ φ))
        simpa using this
      rw [← hφ, h0, zero_app, comp_zero]
  exact IsFiniteAbelian.of_projective_detecting k (finite_hom hfin) (⨁ P) hdet

end Rep

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The abelian structure of a finite tensor category on its given preadditive structure. -/
@[reducible]
def abelianCarrier : Abelian C.carrier :=
  IsLocallyFinite.toAbelian k C.carrier

attribute [local instance] abelianCarrier Rep.rightAction

variable {C} {n : ℕ} {G : C.carrier} (f : Fin n → (G ⊗ G ⟶ G))

/-- The right action on representations is right exact and linear in each variable. -/
theorem isRightExactBilinear_rightAction :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction C.carrier (Rep G f)) := by
  have : PreservesFiniteColimits (tensorLeft G) := (C.tensor_bilinear.1 G).2.2
  refine ⟨fun c => ?_, fun X => ?_⟩
  · let T : Rep G f ⥤ Rep G f := (MonoidalRightAction.curriedAction C.carrier (Rep G f)).obj c
    have : ∀ p, PreservesFiniteColimits (Rep.ev p : Rep G f ⥤ C.carrier) := fun p => by
      have : HasFiniteBiproducts (Rep G f) := HasFiniteBiproducts.of_hasFiniteProducts
      have : HasCoequalizers (Rep G f) := Preadditive.hasCoequalizers_of_hasCokernels
      exact (Rep.ev p).preservesFiniteColimits_of_preservesCokernels
    have : ∀ p, PreservesFiniteColimits (T ⋙ Rep.ev p) := fun p =>
      have : PreservesFiniteColimits (tensorRight c) := (C.tensor_bilinear.2 c).2.2
      comp_preservesFiniteColimits (Rep.ev p : Rep G f ⥤ C.carrier) (tensorRight c)
    exact ⟨⟨fun {_ _ φ ψ} => Rep.hom_ext fun _ => MonoidalPreadditive.add_whiskerRight ..⟩,
      ⟨fun φ r => Rep.hom_ext fun _ => MonoidalLinear.smul_whiskerRight ..⟩,
      Rep.preservesFiniteColimits_of_ev T⟩
  · let T : C.carrier ⥤ Rep G f :=
      (MonoidalRightAction.curriedAction C.carrier (Rep G f)).flip.obj X
    have : ∀ p, PreservesFiniteColimits (T ⋙ Rep.ev p) := fun p =>
      (C.tensor_bilinear.1 (X.obj p)).2.2
    exact ⟨⟨fun {_ _ φ ψ} => Rep.hom_ext fun _ => MonoidalPreadditive.whiskerLeft_add ..⟩,
      ⟨fun φ r => Rep.hom_ext fun _ => MonoidalLinear.whiskerLeft_smul ..⟩,
      Rep.preservesFiniteColimits_of_ev T⟩

/-- An object detects the zero objects when no other object receives only zero morphisms from
it. -/
def Detects (G : C.carrier) : Prop :=
  ∀ x : C.carrier, (∀ g : G ⟶ x, g = 0) → IsZero x

variable [IsSemisimple C.carrier] (hG : Detects G)

include hG in
/-- Over a semisimple finite tensor category the gadget is a finite linear abelian category. -/
theorem isFiniteAbelian_rep : IsFiniteAbelian k (Rep G f) :=
  have : PreservesFiniteColimits (tensorLeft G) := (C.tensor_bilinear.1 G).2.2
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  Rep.isFiniteAbelian C.isFiniteAbelian.finite_hom
    (projective_of_isSemisimple_of_isLocallyFinite k) hG

/-- A tensoring of the gadget by vector spaces. -/
def tensoring : Rep G f ⥤ FGModuleCat.{w} k ⥤ Rep G f :=
  haveI := isFiniteAbelian_rep f hG
  (IsFiniteAbelian.exists_vectTensoring k (Rep G f)).choose

/-- The tensoring of the gadget is right exact and linear in each variable. -/
theorem isRightExactBilinear_tensoring : IsRightExactBilinear k (tensoring f hG) :=
  haveI := isFiniteAbelian_rep f hG
  (IsFiniteAbelian.exists_vectTensoring k (Rep G f)).choose_spec.1

/-- The unit of the tensoring of the gadget. -/
def tensoringUnit :
    (tensoring f hG).flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 (Rep G f) :=
  haveI := isFiniteAbelian_rep f hG
  (IsFiniteAbelian.exists_vectTensoring k (Rep G f)).choose_spec.2.some

/-- The gadget as a finite bimodule category from vector spaces to the tensor category. -/
@[reducible]
def bimodule : FinBimodCat k (FinTensorCat.vect k) C :=
  letI : MonoidalLeftAction (FGModuleCat.{w} k) (Rep G f) :=
    vectLeftActionOfTensoring (isRightExactBilinear_tensoring f hG)
      (fun X => (tensoringUnit f hG).app X) (fun φ => (tensoringUnit f hG).hom.naturality φ)
  have hl : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) (Rep G f)) :=
    isRightExactBilinear_vectLeftActionOfTensoring (isRightExactBilinear_tensoring f hG)
      (fun X => (tensoringUnit f hG).app X) (fun φ => (tensoringUnit f hG).hom.naturality φ)
  { carrier := Rep G f
    leftAction := (inferInstance : MonoidalLeftAction (FGModuleCat.{w} k) (Rep G f))
    rightAction := Rep.rightAction
    bimodule := vectBimoduleCategoryLeft hl (fun c => (isRightExactBilinear_rightAction f).1 c)
    isFiniteAbelian := isFiniteAbelian_rep f hG
    leftAction_bilinear := hl
    rightAction_bilinear := isRightExactBilinear_rightAction f }

end

end FieldTheoryResults.Spherical.Gadget
