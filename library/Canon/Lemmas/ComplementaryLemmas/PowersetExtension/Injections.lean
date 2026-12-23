import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.FiniteSets

/-!
# Power sets with inverse images along injections

On sets, with all maps admissible and the injections co-admissible, the power sets with direct and
inverse images satisfy the base-change condition, and they extend to the injections.
-/

universe u

open CategoryTheory Limits Opposite Bicategory

namespace ComplementaryLemmas.PowersetExtension

open SupLattice

/-- Sets with all maps admissible and the injections co-admissible. -/
def injections : CoAdmissibleClass (setTriple (⊤ : MorphismProperty (Type u))) where
  coAdm := MorphismProperty.monomorphisms (Type u)
  coAdm_le_horiz := le_top
  mono_of_adm_of_coAdm := inf_le_right
  coAdm_isStableUnderBaseChangeAgainst :=
    ⟨fun _ _ _ _ => ⟨fun h hf => MorphismProperty.of_isPullback h hf⟩⟩
  horiz_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  coAdm_hasOfPostcompProperty := ⟨fun f g _ h => @mono_of_mono _ _ _ _ _ f g h⟩

/-- Power sets with direct images along all maps and inverse images along injections. -/
noncomputable abbrev powersets :
    Corr (injections.{u}).coAdmTriple.toCorrespondenceClasses ⥤ᵖ SupLattice.{u} :=
  pullPush _

theorem apply_star {X Y : Type u} (f : X ⟶ Y) (hf : Mono f) (A : Set Y) :
    apply ((injections.starCoAdm powersets).map (injections.coAdm.locHomOp f hf)) A = f ⁻¹' A :=
  Set.image_id _

/-- Direct image along a map is left adjoint to inverse image. -/
noncomputable def vertAdjunction {X Y : Type u} (f : X ⟶ Y) : (Corr.restrictVert powersets).map
    ((setTriple (⊤ : MorphismProperty (Type u))).vert.locHom f trivial) ⊣ preimage f where
  unit := homOfApplyLE fun A : Set X => Set.subset_preimage_image f A
  counit := homOfApplyLE fun A : Set Y => Set.image_preimage_subset f A
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- The extension of `powersets` to the injections. -/
noncomputable def powersetsExtension : injections.AdmExtension powersets.{u} where
  adj {X Y} δ hδ :=
    { unit := homOfApplyLE fun A : Set X =>
        (Set.subset_preimage_image δ A).trans (apply_star δ hδ.2 _).ge
      counit := homOfApplyLE fun A : Set Y =>
        (Set.image_mono (apply_star δ hδ.2 A).le).trans (Set.image_preimage_subset δ A)
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
  unit_eq _ _ := Subsingleton.elim _ _

theorem baseChangeCondition_powersets : injections.BaseChangeCondition powersets.{u} := by
  intro X₀₁ X₀₀ X₁₁ X₁₀ ε₀ γ₁ γ₀ ε₁ h hε₀ hε₁ hγ₀ hγ₁ r₁ r₂ adj₁ adj₂
  obtain rfl := rightAdjoint_eq adj₁ (vertAdjunction γ₀)
  obtain rfl := rightAdjoint_eq adj₂ (vertAdjunction γ₁)
  refine isIso_of_apply_le _ fun A : Set X₁₀ => ?_
  intro x hx
  have h₁ : ε₁ (γ₁ x) ∈ A := (apply_star ε₁ hε₁ A).le hx
  refine (apply_star ε₀ hε₀ (γ₀ ⁻¹' A)).ge ?_
  exact (congrArg (· ∈ A) (ConcreteCategory.congr_hom h.w x)).mpr h₁

/-- Let `γ₁ ∘ ε₀⁻¹ → ε₁⁻¹ ∘ γ₀` be invertible for a commutative square of sets whose maps `ε₀` and
`ε₁` are injective. Then the square is Cartesian. -/
theorem isPullback_of_isIso {X Y Z W : Type u} {ε₀ : X ⟶ Z} {γ₁ : X ⟶ Y} {γ₀ : Z ⟶ W} {ε₁ : Y ⟶ W}
    (hε₀ : Mono ε₀) (hε₁ : Mono ε₁) (w : ε₀ ≫ γ₀ = γ₁ ≫ ε₁)
    (θ : (injections.starCoAdm powersets.{u}).map (injections.coAdm.locHomOp ε₀ hε₀) ≫
        (Corr.restrictVert powersets).map
          ((setTriple (⊤ : MorphismProperty (Type u))).vert.locHom γ₁ trivial) ⟶
      (Corr.restrictVert powersets).map
          ((setTriple (⊤ : MorphismProperty (Type u))).vert.locHom γ₀ trivial) ≫
        (injections.starCoAdm powersets).map (injections.coAdm.locHomOp ε₁ hε₁)) [IsIso θ] :
    IsPullback ε₀ γ₁ γ₀ ε₁ := by
  rw [Types.isPullback_iff]
  refine ⟨w, fun x x' ⟨h, _⟩ => (mono_iff_injective ε₀).1 hε₀ h, fun z y hzy => ?_⟩
  have h₁ : y ∈ ε₁ ⁻¹' (γ₀ '' {z}) := ⟨z, rfl, hzy⟩
  obtain ⟨x, hx, hxy⟩ := (apply_eq_of_iso (asIso θ) ({z} : Set Z)).ge
    ((apply_star ε₁ hε₁ (γ₀ '' {z})).ge h₁)
  exact ⟨x, (apply_star ε₀ hε₀ {z}).le hx, hxy⟩

end ComplementaryLemmas.PowersetExtension
