/-
The twists of a surface on the space of a theory of Reshetikhin–Turaev type.
-/
import Canon.Bridge.Proofs.Surface.HandleTwists
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelDiffeo
import Canon.DefectTQFT.Proofs.RT.Handlebody.ModelOperators
import Canon.DefectTQFT.Proofs.RT.Handlebody.RimTwist
import Canon.DefectTQFT.Proofs.RT.Handlebody.SphereSpace
import Canon.Lemmas.DefectTQFT.AGS.ActionAssembly

/-!
# The twists of a surface on the space of a theory

On a closed surface with a fat graph the space of a theory of Reshetikhin–Turaev type is that of
the invariants of a handle family, and its quantum representation sends the twists about the loops
of the handles and over the gaps between neighbouring handles to their twist elements.

## Main results

* `DefectTQFT.exists_rtTwistOperators`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open DGGPR DGGPR.Spanning Canon.StandardSurface DefectTQFT.HandlebodyModel
open FactorizationHomology hiding Surface
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ)
  (F : CoendAlgebra C) {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) (Z : RTTheory ℂ θ D)

include hD in
/-- **The operators of the twists of the standard surface.** -/
theorem exists_modelTwistOperators (g : ℕ) :
    ∃ (Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X)
      (hφ : _root_.AGS.IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) (g + 1)
        (loopSlotFamily F Ψ (g + 1)))
      (L₀ : (𝟙_ C ⟶ GluingPattern.tensorPow F.X (g + 1)) ≃ₗ[ℂ] Z.obj (handleSurface g)),
      (∀ j : Fin (g + 1), HasTwistOperator Z.map L₀ (rimCircle (g + 1) j)
        (twistAut hθ F (hφ.action (2 * j) (by omega)))) ∧
      (∀ j : Fin (g + 1), HasTwistOperator Z.map L₀ (arcCurve (g + 1) true j.2).range
        (twistAut hθ F (hφ.action (2 * j + 1) (by omega)))) ∧
      ∀ (i : Fin g) (h : (i.castSucc : ℕ) < i.succ),
        HasTwistOperator Z.map L₀ (gapOval (g + 1) (i + 1))
          (gapImplementer F hθ hφ i.succ * twistAut hθ F (isActionFamily_chain hφ h) *
            (gapImplementer F hθ hφ i.succ)⁻¹) := by
  obtain ⟨e, he⟩ := _root_.AGS.exists_biproduct_iso_coend ℂ F
  obtain ⟨Ψ, hΨa, hΨ⟩ := _root_.AGS.exists_loopFamily F
  obtain ⟨B, hB⟩ := _root_.AGS.exists_action_of_natural F Ψ hΨa.natural
  obtain ⟨loop, pairing, hloop, hpairing⟩ := _root_.AGS.exists_loopPairing F
  have htw := _root_.AGS.coevaluation_comp_twist_sq hθ.1.2
  have hφ := isHandleFamily_loopSlotFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) hΨa hΨ hB
    (_root_.AGS.isFaithfulAction_torus F hΨ hB hloop hpairing
      (_root_.AGS.bijective_linkPairing hθ F e he loop pairing hloop hpairing)) htw (g + 1)
  obtain ⟨L, hL'⟩ := exists_handleVectors F Z g (exists_closing hθ F hD Z g)
    (finrank_obj_le hθ hD Z (handleSurface g) rfl
      (Canon.StandardSurface.closedOriented (g + 1)).isOfType)
  have hcast : ∀ {P Q : C} (h : Q = P) (L : (𝟙_ C ⟶ P) ≃ₗ[ℂ] Z.obj (handleSurface g)),
      ∃ L₀ : (𝟙_ C ⟶ Q) ≃ₗ[ℂ] Z.obj (handleSurface g),
        ∀ {T : C} (φ : 𝟙_ C ⟶ T) (l : T ⟶ P), L₀ (φ ≫ l ≫ eqToHom h.symm) = L (φ ≫ l) := by
    rintro _ _ rfl L
    exact ⟨L, fun φ l => by rw [eqToHom_refl, Category.comp_id]⟩
  obtain ⟨L₀, hL₀⟩ := hcast (tensorPow_eq_rec F (g + 1)) L
  have hL : ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
      L₀ (φ ≫ powLegs F (g + 1) X) = fillingVector Z.map Z.unit (handleFilling g X φ) :=
    fun X φ => (hL₀ φ (pairLegs F (g + 1) X)).trans (hL' X φ)
  have hcongr : ∀ {W : C} {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (_ : φ = ψ)
      (a : _root_.AGS.IsActionFamily φ) (b : _root_.AGS.IsActionFamily ψ),
      twistAut hθ F a = twistAut hθ F b := by
    rintro _ _ _ rfl _ _
    rfl
  refine ⟨_, hφ, L₀, fun j => ?_, fun j => ?_, fun i h => ?_⟩
  · have hs : loopSlotFamily F Ψ (g + 1) (2 * (j : ℕ)) =
        slotFamily F (_root_.AGS.regular F) (g + 1) j := by
      funext V
      simp [loopSlotFamily]
    rw [hcongr hs _ (hs ▸ hφ.action (2 * j) (by omega))]
    refine hasTwistOperator_of_closing Z hL (fun ψ => ?_) fun t ht => ?_
    · obtain ⟨Λ, c, hc, hΛ⟩ := exists_closing hθ F hD Z g
        (eqToHom (tensorPow_eq_rec F (g + 1)).symm ≫ ψ)
      exact ⟨Λ, c, hc, fun X φ => (hΛ X φ).trans
        (congrArg (fun f : _ ⟶ 𝟙_ C => c • (φ ≫ f)) (Category.assoc (pairLegs F (g + 1) X)
          (eqToHom (tensorPow_eq_rec F (g + 1)).symm) ψ).symm)⟩
    exact exists_rimTwist hθ F hD Z g (closedOriented (g + 1)).isOfType j
      (hs ▸ hφ.action (2 * j) (by omega)) ht
  · have hs : loopSlotFamily F Ψ (g + 1) (2 * (j : ℕ) + 1) = slotFamily F Ψ (g + 1) j := by
      funext V
      simp [loopSlotFamily, show (2 * (j : ℕ) + 1) % 2 = 1 by omega,
        show (2 * (j : ℕ) + 1) / 2 = j by omega]
    rw [hcongr hs _ (hs ▸ hφ.action (2 * j + 1) (by omega))]
    exact hasTwistOperator_meridian hθ hD Z hL hΨ j _
  · exact hasTwistOperator_gap hθ hD Z hL hΨ hΨa htw hφ i h

include hD in
/-- **The twist operators on a closed surface with a fat graph.** -/
theorem exists_rtTwistOperators (S : DecoratedSurface C) (hS : S.marks = ∅) {g : ℕ}
    (hg : Surface.IsOfType S.surface.carrier g 0 0)
    (e : AGS.FatGraph (AGS.standardPattern g) S.surface.orientation) :
    ∃ (W : C) (φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W)
      (hφ : _root_.AGS.IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)
      (L : (𝟙_ C ⟶ W) ≃ₗ[ℂ] Z.obj S)
      (r' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (Z.obj S ≃ₗ[ℂ] Z.obj S) ⧸ Subgroup.center (Z.obj S ≃ₗ[ℂ] Z.obj S)),
      IsQuantumRepresentation Z.map S hS r' ∧ ImplementsTwists hθ hφ e.toMap L r' := by
  have hZ := Z.isGraphTQFT.1
  obtain ⟨r', hr', -⟩ := MappingCylinder.existsUnique_isQuantumRepresentation hZ S hS
  rcases g with _ | n
  · obtain ⟨hfin, hle⟩ := finrank_obj_le hθ hD Z S hS hg
    have := nontrivial_obj_of_genus_zero hθ hD Z S hS hg
    let u : ℂ ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) :=
      LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C))) IsFusion.unit_end
    have h0 : Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ C 0) = 1 :=
      u.finrank_eq.symm.trans (Module.finrank_self ℂ)
    have h1 : Module.finrank ℂ (Z.obj S) = 1 :=
      le_antisymm (hle.trans h0.le) (Module.finrank_pos (R := ℂ) (M := Z.obj S))
    have : Module.Finite ℂ (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
    refine ⟨𝟙_ C, _, _root_.AGS.isHandleFamily_zero F _,
      LinearEquiv.ofFinrankEq _ _ ((u.finrank_eq.symm.trans (Module.finrank_self ℂ)).trans h1.symm),
      r', hr', ?_⟩
    rintro τ K (⟨i, -, -⟩ | ⟨i, -, -⟩ | ⟨i, -, -, -, -, -, -⟩) <;> exact i.elim0
  obtain ⟨Ψ, hφ, L₀, hrim, hmer, hgap⟩ := exists_modelTwistOperators hθ F hD Z n
  obtain ⟨Δ, hΔ, hA, hB, hC⟩ := AGS.exists_modelDiffeo hg e
  obtain ⟨B, hBop, -⟩ := MappingCylinder.exists_isCylinderOperator hZ
    (S := handleSurface (C := C) n) (T := S) Δ hΔ (by rw [hS]; exact Set.image_empty _)
  obtain ⟨hex, hexgap⟩ :=
    exists_isDehnTwist_handleCurves (g := n) (handleSurface (C := C) n).surface.orientation
  refine ⟨_, _, hφ, L₀ ≪≫ₗ B.toLinearEquiv, r', hr', ?_⟩
  have key : ∀ (c : Set (handleSurface (C := C) n).surface.carrier)
      (K : Aut (GluingPattern.tensorPow F.X (n + 1)))
      (τ : MulAut (FreeGroup (Fin (2 * (n + 1))))),
      HasTwistOperator Z.map L₀ c K →
      (∃ t₀, Surface.IsDehnTwist (handleSurface (C := C) n).surface.orientation ∅ c t₀) →
      (∀ t, Surface.IsDehnTwist S.surface.orientation ∅ (Δ '' c) t →
        ∃ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
          QuotientGroup.mk f = t ∧
            AGS.IsLiftAlong (n + 1) e.toMap (f : S.surface.carrier ≃ₜ S.surface.carrier) τ⁻¹) →
      ∀ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
        AGS.IsLiftAlong (n + 1) e.toMap (f : S.surface.carrier ≃ₜ S.surface.carrier) τ →
        ∃ (h : Z.obj S ≃ₗ[ℂ] Z.obj S) (a : ℂ), a ≠ 0 ∧
          r' (QuotientGroup.mk f) = QuotientGroup.mk h ∧
            ∀ v, h ((L₀ ≪≫ₗ B.toLinearEquiv) v) =
              a • (L₀ ≪≫ₗ B.toLinearEquiv) (v ≫ K.hom) := by
    rintro c K τ hc ⟨t₀, ht₀⟩ hlift f hf
    obtain ⟨h, a, ha, hh, hv⟩ :=
      hc.exists_implementer hZ rfl hΔ hBop hr' ht₀
    obtain ⟨f₁, hf₁, hl₁⟩ := hlift _ (isDehnTwist_modCongr Δ hΔ ht₀)
    refine ⟨h, a, ha, ?_, hv⟩
    have h1 := hl₁.diffeoGroup_mul hf
    rw [inv_mul_cancel] at h1
    have h2 := AGS.mk_eq_of_isLift n.succ_pos hg e h1
      (f' := (1 : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)))
      ((AGS.isLift_iff_induces e.toMap).2 ⟨rfl, Homeomorph.induces_one⟩)
    rw [QuotientGroup.mk_mul, hf₁, QuotientGroup.mk_one] at h2
    rw [← hh, eq_inv_of_mul_eq_one_right h2, _root_.map_inv]
  rintro τ K (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, i', h, h', hi, rfl, rfl⟩)
  · exact key _ _ _ (hrim i) (hex i).2 (hA i)
  · exact key _ _ _ (hmer i) (hex i).1 (hB i)
  · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩
    obtain rfl : i' = j.succ := Fin.ext hi
    exact key _ _ _ (hgap j h') (hexgap j) (hC j h)

end DefectTQFT

end
