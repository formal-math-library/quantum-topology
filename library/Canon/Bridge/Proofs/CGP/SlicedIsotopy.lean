import Canon.Bridge.Proofs.CGP.SlicedExpression
import Canon.RibbonDiagram.Renormalized

/-!
# Classes of sliced diagrams of isotopic expressions

Isotopic expressions in elementary graphs have equal classes of sliced diagrams, and the class of
a closure is the class of the closed up representative. So a renormalised value of a closed
expression is a renormalised value of every sliced diagram of its class.

## Main results

* `RibbonDiagramB.OtherBridge.sliced_eq_of_isotopic`.
* `RibbonDiagramB.OtherBridge.isRenormalizedValue_of_sliced`.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon.RenormalizedInvariant (couponColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A rebracketing of rows does not change the line of ends. -/
theorem exists_project_map_eq_eqToHom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    ∃ h : line X = line Y,
      (FreeMonoidalCategory.project (point (C := C))).map s = eqToHom h := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact ⟨rfl, by simp⟩
  | α_hom X Y Z => exact ⟨_, associator_hom_eq⟩
  | α_inv X Y Z => exact ⟨_, associator_inv_eq⟩
  | l_hom X => exact ⟨_, (leftUnitor_hom_eq : (λ_ (line X)).hom = eqToHom _)⟩
  | l_inv X => exact ⟨_, (leftUnitor_inv_eq : (λ_ (line X)).inv = eqToHom _)⟩
  | ρ_hom X => exact ⟨_, (rightUnitor_hom_eq : (ρ_ (line X)).hom = eqToHom _)⟩
  | ρ_inv X => exact ⟨_, (rightUnitor_inv_eq : (ρ_ (line X)).inv = eqToHom _)⟩
  | @comp X Y Z a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p.trans q, by rw [Functor.map_comp, hp, hq, eqToHom_trans]⟩
  | @whiskerLeft W Y Z a ha =>
    obtain ⟨p, hp⟩ := ha
    refine ⟨congrArg (line W ⊗ ·) p, ?_⟩
    rw [project_map_whiskerLeft, hp, whiskerLeft_eqToHom]
    rfl
  | @whiskerRight Y Z a W ha =>
    obtain ⟨p, hp⟩ := ha
    refine ⟨congrArg (· ⊗ line W) p, ?_⟩
    rw [project_map_whiskerRight, hp, eqToHom_whiskerRight]
    rfl

/-- The functor of a free monoidal category carries products of rebracketings to products. -/
theorem project_map_tensor {C : Type u} {D : Type*} [Category D] [MonoidalCategory D] (f : C × Bool → D)
    {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁) (s' : X₂ ⟶ Y₂) :
    (FreeMonoidalCategory.project f).map (s ⊗ₘ s') =
      ((FreeMonoidalCategory.project f).map s ⊗ₘ (FreeMonoidalCategory.project f).map s' :
        (FreeMonoidalCategory.project f).obj X₁ ⊗ (FreeMonoidalCategory.project f).obj X₂ ⟶
          (FreeMonoidalCategory.project f).obj Y₁ ⊗ (FreeMonoidalCategory.project f).obj Y₂) := by
  induction s using Quotient.inductionOn
  induction s' using Quotient.inductionOn
  rfl

/-- Two squares of morphisms read round a middle morphism. -/
theorem conj_comp_eq {D : Type*} [Category D] {P P' Q Q' A A' B B' : D} {u : P' ⟶ P}
    {v : Q ⟶ Q'} {l : P ≅ A} {l' : P' ≅ A'} {r : Q ≅ B} {r' : Q' ≅ B'} {s : A' ⟶ A} {t : B ⟶ B'}
    (hu : u ≫ l.hom = l'.hom ≫ s) (hv : v ≫ r'.hom = r.hom ≫ t) (f : A ⟶ B) :
    l'.hom ≫ (s ≫ f ≫ t) ≫ r'.inv = u ≫ (l.hom ≫ f ≫ r.inv) ≫ v := by
  have h : r.inv ≫ v = t ≫ r'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc, h]
  rw [reassoc_of% hu]

/-- A morphism read through an isomorphism. -/
theorem eq_inv_comp_comp_hom {D : Type*} [Category D] {P V : D} (r : P ≅ V) {a : P ⟶ P}
    {g : V ⟶ V} (h : a ≫ r.hom ≫ 𝟙 V = (r.hom ≫ 𝟙 V) ≫ g) : g = r.inv ≫ a ≫ r.hom := by
  rw [Category.comp_id] at h
  rw [h, Iso.inv_hom_id_assoc]

/-- A coupon between equal lines is the coupon with the colour carried along the equalities. -/
theorem eqToHom_comp_coupon_comp_eqToHom {A A' B B' : DiagramCategory C (CouponColour C)}
    (h : A' = A) (h' : B = B') (g : CouponColour C A.ends B.ends)
    (g' : CouponColour C A'.ends B'.ends)
    (e : (g' : endsObject (_root_.id : C → C) A'.ends ⟶ endsObject (_root_.id : C → C) B'.ends) =
      eqToHom (congrArg (fun Z => endsObject (_root_.id : C → C) Z.ends) h) ≫
        (g : endsObject (_root_.id : C → C) A.ends ⟶ endsObject (_root_.id : C → C) B.ends) ≫
          eqToHom (congrArg (fun Z => endsObject (_root_.id : C → C) Z.ends) h')) :
    eqToHom h ≫ homMk (X := A) (Y := B) (ofGenerator (Generator.coupon g)) ≫ eqToHom h' =
      homMk (X := A') (Y := B') (ofGenerator (Generator.coupon g')) := by
  subst h h'
  obtain rfl : g' = g := e.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact (Category.id_comp _).trans (Category.comp_id _)

variable [BraidedCategory C] [RibbonCategory C]

/-- Isotopic expressions have equal classes of sliced diagrams. -/
theorem sliced_eq_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D') : sliced D = sliced D' := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => exact (FreeMonoidalCategory.project point).map_id X
  | struct_comp s s' => exact (FreeMonoidalCategory.project point).map_comp s s'
  | struct_tensor s s' => exact project_map_tensor point s s'
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | @coupon_struct X X' Y Y' s f s' =>
    obtain ⟨p, hp⟩ := exists_project_map_eq_eqToHom s
    obtain ⟨q, hq⟩ := exists_project_map_eq_eqToHom s'
    show (FreeMonoidalCategory.project point).map s ≫ _ ≫
      (FreeMonoidalCategory.project point).map s' = _
    rw [hp, hq]
    refine eqToHom_comp_coupon_comp_eqToHom p q _ _ ?_
    have hs := evalFunctor_map_project s
    have hs' := evalFunctor_map_project s'
    rw [hp, eqToHom_map] at hs
    rw [hq, eqToHom_map] at hs'
    exact conj_comp_eq hs hs' f
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (line X) (line Y) (line Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (line X) (line Y) (line Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id _
  | twistInv_twist X => exact Iso.inv_hom_id _
  | twist_naturality f => exact RibbonCategory.twist_naturality (sliced f)
  | twist_tensor X Y => exact RibbonCategory.twist_tensor _ _
  | cup_cap V =>
    have h := ExactPairing.evaluation_coevaluation (point (V, true)) (point (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := ExactPairing.coevaluation_evaluation (point (V, true)) (point (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have h := coevaluation_comp_rightAdjointMate (RibbonCategory.twist (point (V, true))).hom
    rw [← RibbonCategory.twist_rightDual, ← tensorHom_id, ← id_tensorHom] at h
    exact h.symm

/-- The class of the closure of a graph is the class of the closed up representative. -/
theorem sliced_closure {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (T' : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)])
    (hT : homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T' = sliced T) :
    sliced (closure T) = homMk (X := 𝟙_ _) (Y := 𝟙_ _) T'.closeUp := by
  let A : DiagramCategory C (CouponColour C) := point (V, true)
  change η_ A Aᘁ ≫ ((sliced T ≫ (RibbonCategory.twist A).hom) ⊗ₘ 𝟙 Aᘁ) ≫
    (β_ A Aᘁ).hom ≫ ε_ A Aᘁ = _
  rw [← hT]
  refine Eq.trans (b := η_ A Aᘁ ≫ (homMk (X := A) (Y := A) T' ▷ Aᘁ) ≫
    RibbonCategory.leftEvaluation A) ?_ ?_
  · change η_ A Aᘁ ≫ ((homMk (X := A) (Y := A) T' ≫ (RibbonCategory.twist A).hom) ⊗ₘ 𝟙 Aᘁ) ≫
      (β_ A Aᘁ).hom ≫ ε_ A Aᘁ =
        η_ A Aᘁ ≫ homMk (X := A) (Y := A) T' ▷ Aᘁ ≫ RibbonCategory.leftEvaluation A
    simp [RibbonCategory.leftEvaluation]
  erw [← generatorHom_cup_up, ← generatorHom_cap_up]
  rfl

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {I : ObjectProperty C}

/-- A renormalised value of a closed expression in elementary graphs is a renormalised value of
every sliced diagram of its class. -/
theorem isRenormalizedValue_of_sliced (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom)
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (hx : RibbonDiagramB.IsRenormalizedValue θ I t L x) {d : ClosedRibbonGraphDiagram C}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced L) :
    Canon.IsRenormalizedValue k I (fun P hP => t ⟨P, hP⟩) d x := by
  obtain ⟨-, V, hV, T, hiso, rfl⟩ := hx
  obtain ⟨T', hT⟩ : ∃ T' : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)],
      homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T' = sliced T :=
    Quotient.exists_rep (sliced T)
  refine ⟨V, hV, T', ?_, ?_⟩
  · refine Quotient.exact (?_ : homMk (X := 𝟙_ _) (Y := 𝟙_ _) T'.closeUp =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) d)
    exact (sliced_closure T T' hT).symm.trans ((sliced_eq_of_isotopic hiso).trans hd.symm)
  · have h := evaluation_map_sliced θ hθ T
    rw [← hT] at h
    have h' : T'.eval (_root_.id : C → C) couponColour ≫ (ρ_ V).hom ≫ 𝟙 V =
        ((ρ_ V).hom ≫ 𝟙 V) ≫ eval θ T := h
    refine congrArg (t ⟨V, hV⟩) ?_
    show eval θ T = (ρ_ V).inv ≫ T'.eval (_root_.id : C → C) couponColour ≫ (ρ_ V).hom
    exact eq_inv_comp_comp_hom (ρ_ V) h'

end RibbonDiagramB.OtherBridge
