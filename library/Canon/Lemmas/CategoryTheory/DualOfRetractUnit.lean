/-
Duals of objects that a right adjoint and retractions of the unit provide.
-/
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Yoneda

/-!
# Duals from retractions of the unit

In a monoidal category let `R` be right adjoint to `- ⊗ Y`.  The map
`Z ⊗ R X ⟶ R (Z ⊗ X)` is invertible when `Z` has a right dual, and so it is when the unit is a
retract of some `V ⊗ W` and some `W' ⊗ V'` with `Z ⊗ V` and `V' ⊗ Z` having right duals.  If it is
invertible for `Z = Y`, then `R 𝟙` is a right dual of `Y`.

* `CategoryTheory.actMap`, `CategoryTheory.isIso_actMap`: the map and its invertibility.
* `CategoryTheory.nonempty_hasRightDual_of_retract_unit`,
  `CategoryTheory.nonempty_hasLeftDual_of_retract_unit`: the duals.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {Y : A} {R : A ⥤ A}
  (adj : tensorRight Y ⊣ R)

/-- The map by which a right adjoint of `- ⊗ Y` commutes with tensoring on the left. -/
def actMap (Z X : A) : Z ⊗ R.obj X ⟶ R.obj (Z ⊗ X) :=
  adj.homEquiv _ _ ((α_ Z (R.obj X) Y).hom ≫ Z ◁ adj.counit.app X)

theorem homEquiv_symm_comp_actMap {Q Z X : A} (f : Q ⟶ Z ⊗ R.obj X) :
    (adj.homEquiv _ _).symm (f ≫ actMap adj Z X) =
      f ▷ Y ≫ (α_ Z (R.obj X) Y).hom ≫ Z ◁ adj.counit.app X := by
  rw [Adjunction.homEquiv_naturality_left_symm, actMap, Equiv.symm_apply_apply]
  rfl

theorem homEquiv_symm_actMap (Z X : A) :
    (adj.homEquiv _ _).symm (actMap adj Z X) =
      (α_ Z (R.obj X) Y).hom ≫ Z ◁ adj.counit.app X :=
  (adj.homEquiv _ _).symm_apply_apply _

@[reassoc]
theorem actMap_naturality_right (Z : A) {X X' : A} (f : X ⟶ X') :
    Z ◁ R.map f ≫ actMap adj Z X' = actMap adj Z X ≫ R.map (Z ◁ f) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_comp_actMap, Adjunction.homEquiv_naturality_right_symm, homEquiv_symm_actMap,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun t => (α_ Z (R.obj X) Y).hom ≫ Z ◁ t) (adj.counit.naturality f)

@[reassoc]
theorem actMap_assoc (Z Z' X : A) :
    (α_ Z Z' (R.obj X)).hom ≫ Z ◁ actMap adj Z' X ≫ actMap adj Z (Z' ⊗ X) =
      actMap adj (Z ⊗ Z') X ≫ R.map (α_ Z Z' X).hom := by
  apply (adj.homEquiv _ _).symm.injective
  rw [← Category.assoc, homEquiv_symm_comp_actMap, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_actMap]
  have h : actMap adj Z' X ▷ Y ≫ adj.counit.app (Z' ⊗ X) =
      (α_ Z' (R.obj X) Y).hom ≫ Z' ◁ adj.counit.app X :=
    (adj.homEquiv_counit _ _ _).symm.trans (homEquiv_symm_actMap adj Z' X)
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, h]
  simp

/-- For an object with a right dual the map is invertible. -/
theorem isIso_actMap_of_exactPairing (c d : A) [ExactPairing c d] (X : A) :
    IsIso (actMap adj c X) := by
  refine isIso_of_yoneda_map_bijective _ fun Q => ?_
  let e : (Q ⟶ c ⊗ R.obj X) ≃ (Q ⟶ R.obj (c ⊗ X)) :=
    (tensorLeftHomEquiv Q c d (R.obj X)).symm.trans
      ((adj.homEquiv _ _).symm.trans
        (((α_ d Q Y).homFromEquiv).trans
          ((tensorLeftHomEquiv (Q ⊗ Y) c d X).trans (adj.homEquiv Q (c ⊗ X)))))
  convert e.bijective using 1
  funext f
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_comp_actMap]
  obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv Q c d (R.obj X)).surjective f
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp [tensorLeftHomEquiv, Iso.homFromEquiv]

/-- The map is invertible at `Z` when the unit is a retract of `V ⊗ W` and of `W' ⊗ V'` and it is
invertible at `Z ⊗ V` and `V' ⊗ Z`. -/
theorem isIso_actMap {Z V W V' W' : A} (r : Retract (𝟙_ A) (V ⊗ W))
    (r' : Retract (𝟙_ A) (W' ⊗ V')) [∀ X, IsIso (actMap adj (Z ⊗ V) X)]
    [∀ X, IsIso (actMap adj (V' ⊗ Z) X)] (X : A) : IsIso (actMap adj Z X) := by
  have hepi : IsSplitEpi (actMap adj Z X) := by
    let i : X ⟶ V ⊗ (W ⊗ X) := (λ_ X).inv ≫ r.i ▷ X ≫ (α_ V W X).hom
    let q : V ⊗ (W ⊗ X) ⟶ X := (α_ V W X).inv ≫ r.r ▷ X ≫ (λ_ X).hom
    have hiq : i ≫ q = 𝟙 X := by
      simp [i, q, ← comp_whiskerRight_assoc]
    have h : (inv (actMap adj (Z ⊗ V) (W ⊗ X) ≫ R.map (α_ Z V (W ⊗ X)).hom) ≫
        (α_ Z V (R.obj (W ⊗ X))).hom ≫ Z ◁ actMap adj V (W ⊗ X)) ≫
          actMap adj Z (V ⊗ (W ⊗ X)) = 𝟙 _ := by
      simp only [Category.assoc, actMap_assoc]
      exact IsIso.inv_hom_id _
    refine IsSplitEpi.mk' ⟨R.map (Z ◁ i) ≫
      (inv (actMap adj (Z ⊗ V) (W ⊗ X) ≫ R.map (α_ Z V (W ⊗ X)).hom) ≫
        (α_ Z V (R.obj (W ⊗ X))).hom ≫ Z ◁ actMap adj V (W ⊗ X)) ≫ Z ◁ R.map q, ?_⟩
    simp only [Category.assoc] at h ⊢
    rw [actMap_naturality_right, reassoc_of% h, ← R.map_comp,
      ← MonoidalCategory.whiskerLeft_comp, hiq]
    simp
  have hmono : IsSplitMono (actMap adj Z X) := by
    let ρ : V' ⊗ R.obj (Z ⊗ X) ⟶ V' ⊗ (Z ⊗ R.obj X) :=
      actMap adj V' (Z ⊗ X) ≫ inv ((α_ V' Z (R.obj X)).inv ≫ actMap adj (V' ⊗ Z) X ≫
        R.map (α_ V' Z X).hom)
    have hρ : V' ◁ actMap adj Z X ≫ ρ = 𝟙 _ := by
      have h : (α_ V' Z (R.obj X)).inv ≫ actMap adj (V' ⊗ Z) X ≫ R.map (α_ V' Z X).hom =
          V' ◁ actMap adj Z X ≫ actMap adj V' (Z ⊗ X) := by
        rw [← actMap_assoc, Iso.inv_hom_id_assoc]
      simp only [ρ, h]
      rw [← Category.assoc, IsIso.hom_inv_id]
    refine IsSplitMono.mk' ⟨(λ_ _).inv ≫ r'.i ▷ R.obj (Z ⊗ X) ≫ (α_ W' V' _).hom ≫ W' ◁ ρ ≫
      (α_ W' V' _).inv ≫ r'.r ▷ (Z ⊗ R.obj X) ≫ (λ_ _).hom, ?_⟩
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hρ]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, r'.retract, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  exact isIso_of_epi_of_isSplitMono _

/-- If the map is invertible at `Y`, the value of the right adjoint at the unit is a right dual
of `Y`. -/
@[instance_reducible]
def exactPairingOfActMap [IsIso (actMap adj Y (𝟙_ A))] : ExactPairing Y (R.obj (𝟙_ A)) where
  coevaluation' :=
    adj.homEquiv _ _ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ inv (actMap adj Y (𝟙_ A))
  evaluation' := adj.counit.app (𝟙_ A)
  evaluation_coevaluation' := by
    rw [← homEquiv_symm_comp_actMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Equiv.symm_apply_apply]
  coevaluation_evaluation' := by
    let D := R.obj (𝟙_ A)
    let ev : D ⊗ Y ⟶ 𝟙_ A := adj.counit.app (𝟙_ A)
    let c : 𝟙_ A ⟶ Y ⊗ D :=
      adj.homEquiv _ _ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ inv (actMap adj Y (𝟙_ A))
    have hc : c ▷ Y ≫ (α_ Y D Y).hom ≫ Y ◁ ev = (λ_ Y).hom ≫ (ρ_ Y).inv := by
      rw [← homEquiv_symm_comp_actMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Equiv.symm_apply_apply]
    change D ◁ c ≫ (α_ D Y D).inv ≫ ev ▷ D = (ρ_ D).hom ≫ (λ_ D).inv
    rw [← cancel_mono (λ_ D).hom]
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    change ((D ◁ c ≫ (α_ D Y D).inv ≫ ev ▷ D) ≫ (λ_ D).hom) ▷ Y ≫ ev =
      (((ρ_ D).hom ≫ (λ_ D).inv) ≫ (λ_ D).hom) ▷ Y ≫ ev
    calc
      _ = 𝟙 _ ⊗≫ D ◁ c ▷ Y ⊗≫ (ev ▷ (D ⊗ Y) ≫ 𝟙_ A ◁ ev) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ D ◁ c ▷ Y ⊗≫ ((D ⊗ Y) ◁ ev ≫ ev ▷ 𝟙_ A) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ D ◁ (c ▷ Y ≫ (α_ Y D Y).hom ≫ Y ◁ ev) ⊗≫ ev ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [hc]; monoidal

/-- An object `Y` has a right dual when `- ⊗ Y` has a right adjoint and the unit is a retract of
some `V ⊗ W` and some `W' ⊗ V'` with `Y ⊗ V` and `V' ⊗ Y` having right duals. -/
theorem nonempty_hasRightDual_of_retract_unit {Y V W V' W' : A}
    (hR : ∃ R, Nonempty (tensorRight Y ⊣ R)) (r : Retract (𝟙_ A) (V ⊗ W))
    (r' : Retract (𝟙_ A) (W' ⊗ V')) [HasRightDual (Y ⊗ V)] [HasRightDual (V' ⊗ Y)] :
    Nonempty (HasRightDual Y) := by
  obtain ⟨R, ⟨adj⟩⟩ := hR
  have : ∀ X, IsIso (actMap adj (Y ⊗ V) X) := isIso_actMap_of_exactPairing adj _ (Y ⊗ V)ᘁ
  have : ∀ X, IsIso (actMap adj (V' ⊗ Y) X) := isIso_actMap_of_exactPairing adj _ (V' ⊗ Y)ᘁ
  have := isIso_actMap adj (Z := Y) r r' (𝟙_ A)
  exact ⟨@HasRightDual.mk _ _ _ Y _ (exactPairingOfActMap adj)⟩

/-- An object `Y` has a left dual when `Y ⊗ -` has a right adjoint and the unit is a retract of
some `V ⊗ W` and some `W' ⊗ V'` with `Y ⊗ V` and `V' ⊗ Y` having left duals. -/
theorem nonempty_hasLeftDual_of_retract_unit {Y V W V' W' : A}
    (hR : ∃ R, Nonempty (tensorLeft Y ⊣ R)) (r : Retract (𝟙_ A) (V ⊗ W))
    (r' : Retract (𝟙_ A) (W' ⊗ V')) [HasLeftDual (Y ⊗ V)] [HasLeftDual (V' ⊗ Y)] :
    Nonempty (HasLeftDual Y) := by
  have h : ∀ Z : A, [HasLeftDual Z] → HasRightDual (MonoidalOpposite.mop Z) := fun Z _ =>
    { rightDual := MonoidalOpposite.mop (ᘁZ)
      exact :=
        { coevaluation' := (η_ (ᘁZ) Z).mop
          evaluation' := (ε_ (ᘁZ) Z).mop
          coevaluation_evaluation' :=
            Quiver.Hom.unmop_inj (ExactPairing.evaluation_coevaluation (ᘁZ) Z)
          evaluation_coevaluation' :=
            Quiver.Hom.unmop_inj (ExactPairing.coevaluation_evaluation (ᘁZ) Z) } }
  have hR' : ∃ R, Nonempty (tensorRight (MonoidalOpposite.mop Y) ⊣ R) := by
    obtain ⟨R, ⟨adj⟩⟩ := hR
    exact ⟨_, ⟨(((MonoidalOpposite.unmopEquiv A).toAdjunction.comp adj).comp
      (MonoidalOpposite.mopEquiv A).toAdjunction).ofNatIsoLeft
        (NatIso.ofComponents (fun X => Iso.refl _) fun {_ _} f =>
          Quiver.Hom.unmop_inj ((Category.comp_id _).trans (Category.id_comp _).symm))⟩⟩
  have : HasRightDual (MonoidalOpposite.mop Y ⊗ MonoidalOpposite.mop V') := h (V' ⊗ Y)
  have : HasRightDual (MonoidalOpposite.mop V ⊗ MonoidalOpposite.mop Y) := h (Y ⊗ V)
  obtain ⟨d⟩ := nonempty_hasRightDual_of_retract_unit hR'
    (V := MonoidalOpposite.mop V') (W := MonoidalOpposite.mop W')
    (V' := MonoidalOpposite.mop V) (W' := MonoidalOpposite.mop W)
    (r'.map (mopFunctor A)) (r.map (mopFunctor A))
  let D := (MonoidalOpposite.mop Y)ᘁ
  exact ⟨{ leftDual := D.unmop
           exact :=
            { coevaluation' := (η_ (MonoidalOpposite.mop Y) D).unmop
              evaluation' := (ε_ (MonoidalOpposite.mop Y) D).unmop
              coevaluation_evaluation' := congrArg Quiver.Hom.unmop
                (ExactPairing.evaluation_coevaluation (MonoidalOpposite.mop Y) D)
              evaluation_coevaluation' := congrArg Quiver.Hom.unmop
                (ExactPairing.coevaluation_evaluation (MonoidalOpposite.mop Y) D) } }⟩

end CategoryTheory

end
