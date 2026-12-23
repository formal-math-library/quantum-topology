import Canon.DGGPR.Proofs.StateSpace.Cylinder.Action
import Canon.DGGPR.StateSpace.Proofs.Assembly
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.Comparison
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.FormHandles
import Canon.DGGPR.StateSpace.Proofs.Normalisation
import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.PointRepresentation
import Canon.Surface.HandleCycles.Proofs.ModelSurface

/-!
# The actions on the state spaces from models

The mapping classes of the standard surface act on the forms on the power of the coend through the
dual of a handle model, so on the points, where the twists about the cycles of the handles act
inversely as Lyubashenko's operators.  A diffeomorphism carries this action to every surface of that
genus.

## Main results

* `FieldTheoryResults.DGGPR.exists_contragredient`: the action on a space from the one on its dual.
* `FieldTheoryResults.DGGPR.exists_lyubashenkoAction`: the actions on the spaces of a TQFT from a model.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal
  DGGPR.StateSpace Canon
open Canon.StandardSurface (arcCurve rimCircle gapOval isHandleCurves_arcCurve)
open DefectTQFT.HandlebodyModel (handleSurface)
open StatementNotions.DGGPR (autCongr projCongr)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k]

/-- **The contragredient action.** A projective action on `W` read through the inverse transposes
is one on a finite-dimensional space with dual `W`. -/
theorem exists_contragredient {G : Type*} {W : Type v} [Group G] [AddCommGroup W] [Module k W]
    {A : FGModuleCat.{v} k} (φ : Module.Dual k A ≃ₗ[k] W)
    (ρ : G →* LinearEquiv.ProjGenLinGroup k W) :
    ∃ ρV : G →* LinearEquiv.ProjGenLinGroup k A,
      (∀ s (e : A ≅ A), ρ s = QuotientGroup.mk (conjDual φ e) →
        ρV s = QuotientGroup.mk (FGModuleCat.isoToLinearEquiv e)) ∧
      ∀ s (B : W ≃ₗ[k] W), ρ s = QuotientGroup.mk B → ρV s = QuotientGroup.mk
        ((((Module.evalEquiv k A).trans φ.symm.dualMap).trans B.symm.dualMap).trans
          ((Module.evalEquiv k A).trans φ.symm.dualMap).symm) := by
  set ψ := (Module.evalEquiv k A).trans φ.symm.dualMap with hψ
  let c : (W ≃ₗ[k] W) →* (A ≃ₗ[k] A) :=
    { toFun := fun B => (ψ.trans B.symm.dualMap).trans ψ.symm
      map_one' := LinearEquiv.ext fun x => ψ.symm_apply_apply x
      map_mul' := fun B B' => LinearEquiv.ext fun x => by
        show ψ.symm ((B * B').symm.dualMap (ψ x)) =
          ψ.symm (B.symm.dualMap (ψ (ψ.symm (B'.symm.dualMap (ψ x)))))
        rw [ψ.apply_symm_apply]
        rfl }
  have hc : ∀ e : A ≅ A, c (conjDual φ e) = FGModuleCat.isoToLinearEquiv e := fun e =>
    LinearEquiv.ext fun x => ψ.injective <| (ψ.apply_symm_apply _).trans <|
      LinearMap.ext fun y => by
      show φ.symm ((conjDual φ e).symm y) x = φ.symm y (FGModuleCat.isoToLinearEquiv e x)
      simp only [conjDual, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
      rfl
  have hcentre : Subgroup.center (W ≃ₗ[k] W) ≤ (Subgroup.center (A ≃ₗ[k] A)).comap c :=
    fun B hB => Subgroup.mem_center_iff.2 fun g => by
      obtain ⟨e, rfl⟩ : ∃ e : A ≅ A, FGModuleCat.isoToLinearEquiv e = g :=
        ⟨g.toFGModuleCatIso, rfl⟩
      rw [← hc, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hB]
  refine ⟨(QuotientGroup.map _ _ c hcentre).comp ρ, fun s e h => ?_, fun s B h => ?_⟩
  · rw [MonoidHom.comp_apply, h, ← hc e]
    rfl
  · rw [MonoidHom.comp_apply, h]
    rfl

/-- An automorphism with the class of the contragredient of `B` transposes to a multiple of
`B`. -/
theorem exists_smul_of_contragredient {W : Type v} [AddCommGroup W] [Module k W]
    {A : FGModuleCat.{v} k} (φ : Module.Dual k A ≃ₗ[k] W) {q : A ≃ₗ[k] A} {B : W ≃ₗ[k] W}
    (h : (QuotientGroup.mk q : LinearEquiv.ProjGenLinGroup k A) = QuotientGroup.mk
      ((((Module.evalEquiv k A).trans φ.symm.dualMap).trans B.symm.dualMap).trans
        ((Module.evalEquiv k A).trans φ.symm.dualMap).symm)) :
    ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k A, φ (x ∘ₗ q.symm.toLinearMap) = c • B (φ x) := by
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 h.symm
  set ψ := (Module.evalEquiv k A).trans φ.symm.dualMap with hψ
  refine ⟨(c : k)⁻¹, inv_ne_zero c.ne_zero, fun x => ?_⟩
  have hX : ∀ a, φ.symm (B (φ x)) (ψ.symm (B.symm.dualMap (ψ a))) = x a := fun a => by
    show ψ (ψ.symm (B.symm.dualMap (ψ a))) (B (φ x)) = x a
    rw [ψ.apply_symm_apply]
    show φ.symm (B.symm (B (φ x))) a = x a
    rw [B.symm_apply_apply, φ.symm_apply_apply]
  have key : φ.symm (B (φ x)) = (c : k) • (x ∘ₗ q.symm.toLinearMap) := by
    refine LinearMap.ext fun b => ?_
    obtain ⟨a, rfl⟩ := q.surjective b
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, q.symm_apply_apply,
      ← hX a]
    have ha := hc a
    simp only [LinearEquiv.trans_apply] at ha
    rw [ha, Units.smul_def, map_smul]
  refine φ.symm.injective ?_
  rw [map_smul, key, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul, φ.symm_apply_apply]

/-- The contragredient of an action, read on an isomorphic space. -/
theorem exists_smul_of_equiv {V A W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup A]
    [Module k A] [AddCommGroup W] [Module k W] (ψ : A ≃ₗ[k] V) {G : Type*} [Group G]
    {ρA : G →* LinearEquiv.ProjGenLinGroup k A} {ρ : G →* LinearEquiv.ProjGenLinGroup k W}
    (h : ∃ φ : Module.Dual k A ≃ₗ[k] W, ∀ f (q : A ≃ₗ[k] A) (B : W ≃ₗ[k] W),
      ρA f = QuotientGroup.mk q → ρ f = QuotientGroup.mk B →
        ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k A, φ (x ∘ₗ q.symm.toLinearMap) = c • B (φ x)) :
    ∃ φ : Module.Dual k V ≃ₗ[k] W, ∀ f (q : V ≃ₗ[k] V) (B : W ≃ₗ[k] W),
      (projCongr ψ).toMonoidHom.comp ρA f = QuotientGroup.mk q → ρ f = QuotientGroup.mk B →
        ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k V, φ (x ∘ₗ q.symm.toLinearMap) = c • B (φ x) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨ψ.dualMap.trans φ, fun f q B hq hB => ?_⟩
  obtain ⟨c, hc, h⟩ := hφ f ((ψ.trans q).trans ψ.symm) B
    ((projCongr ψ).injective (hq.trans (congrArg QuotientGroup.mk (LinearEquiv.ext fun x => by
      show q x = ψ (ψ.symm (q (ψ (ψ.symm x))))
      rw [ψ.apply_symm_apply, ψ.apply_symm_apply])))) hB
  refine ⟨c, hc, fun x => ?_⟩
  refine (congrArg φ (LinearMap.ext fun a => ?_)).trans (h (ψ.dualMap x))
  show x (q.symm (ψ a)) = x (ψ (ψ.symm (q.symm (ψ a))))
  rw [ψ.apply_symm_apply]

section Action

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}

/-- The action through mapping cylinders, read on an isomorphic space. -/
theorem isCylinderAction_congr {W W' : Type v} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] {S : DecoratedSurface C} {φ : Module.Dual k (obj S) ≃ₗ[k] W}
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k W} (h : IsCylinderAction map S φ ρ) (κ : W ≃ₗ[k] W') :
    IsCylinderAction map S (φ.trans κ) ((projCongr κ).toMonoidHom.comp ρ) := fun f hf M hM hMf => by
  obtain ⟨e, he, h⟩ := h f hf M hM hMf
  exact ⟨e, he, congrArg (projCongr κ) h⟩

end Action

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]

section Model

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C}
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
  {w : F ⊗ F ⟶ 𝟙_ C} (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F} {c : k} {TL SL : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}
  (hop : Lyubashenko.IsHandleOperators θ i w Δ (c • Λ) TL SL J)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  {L : CobordismLaws C} (hpres : HasPresentations L)
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}
  {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

include hC h1 hF hu hop ht ht0 hpres in
/-- **The actions from a model.** When the vectors of the standard surface are those of a handle
model, the mapping classes of every surface of that genus act on the space of the surface, and the
contragredient action is Lyubashenko's representation. -/
theorem exists_lyubashenkoAction (htq : IsAdmissibleTQFT obj map μ u) {g : ℕ}
    (hmodel : HasHandleModel τ TL SL J g)
    (E : (pointedKernel τ).Space (⟨handleSurface g⟩ : Cob L) ≃ₗ[k] obj (handleSurface g))
    (hnat : ∀ (N : DecoratedCobordism (handleSurface g) (handleSurface g)) (h : N.IsAdmissible) y,
      map N h (E y) = E (FillingKernel.map
        (Cob.homMk (S := (⟨handleSurface g⟩ : Cob L)) (T := ⟨handleSurface g⟩) N h) y))
    {S : DecoratedSurface C} (hS : S.marks = ∅ ∧ Surface.IsOfType S.surface.carrier (g + 1) 0 0)
    {V : Type*} [AddCommGroup V] [Module k V] (ψ : obj S ≃ₗ[k] V)
    {mapV : ∀ M : DecoratedCobordism S S, M.IsAdmissible → V →ₗ[k] V}
    (hψ : ∀ M h x, mapV M h (ψ x) = ψ (map M h x)) :
    let X := S.surface.carrier
    let o : Manifold.Orientation (𝓡 2) X := S.surface.orientation
    let W := 𝟙_ C ⟶ BraidRep.tensorPow F (g + 1)
    let G := ↥(Surface.Mod o (∅ : Set X))
    let IsLyu := fun ρ : G →* LinearEquiv.ProjGenLinGroup k W =>
      StatementNotions.IsLyubashenkoRepresentation θ hF Λ o ρ
    ∃ ρV : G →* LinearEquiv.ProjGenLinGroup k V,
    (∀ (f : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X) (hf : f.toHomeomorph ∈ Surface.diffeoGroup o (∅ : Set X)),
      (∃ (M : DecoratedCobordism S S) (_ : M.IsAdmissible), M.IsMappingCylinder f) ∧
      ∀ (M : DecoratedCobordism S S) (h : M.IsAdmissible), M.IsMappingCylinder f →
        ∃ q : V ≃ₗ[k] V, q.toLinearMap = mapV M h ∧
          ρV (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk q) ∧
    (∃ ρ, IsLyu ρ) ∧
    ∀ ρ, IsLyu ρ → ∃ φ : Module.Dual k V ≃ₗ[k] W, ∀ f (q : V ≃ₗ[k] V) (A : W ≃ₗ[k] W),
      ρV f = QuotientGroup.mk q → ρ f = QuotientGroup.mk A →
        ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k V,
          φ (x ∘ₗ q.symm.toLinearMap) = c • A (φ x) := by
  obtain ⟨P, M, hab, hc⟩ := hmodel
  obtain ⟨E₁, hE₁⟩ := M.exists_dualEquiv hC h1 hu ht ht0 (hpres _ P)
  let S₀ : DecoratedSurface C := handleSurface g
  have hS₀ : S₀.marks = ∅ := rfl
  let φ₀ : Module.Dual k (obj S₀) ≃ₗ[k] (BraidRep.tensorPow F (g + 1) ⟶ 𝟙_ C) :=
    E.dualMap.trans E₁
  obtain ⟨ρ₀, hρ₀⟩ := htq.exists_isCylinderAction hS₀ φ₀
  have key : ∀ {γ : Set S₀.surface.carrier}
      {A : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)}, M.TwistActs γ A →
      (∃ s, Surface.IsDehnTwist S₀.surface.orientation ∅ γ s) ∧
        ∀ s, Surface.IsDehnTwist S₀.surface.orientation ∅ γ s →
          ρ₀ s = QuotientGroup.mk (Linear.homCongr k A (Iso.refl (𝟙_ C))) := by
    rintro γ A ⟨hex, hA⟩
    refine ⟨hex, fun s hs => ?_⟩
    obtain ⟨f, hf, N, h, rfl, hN', hacts⟩ := hA s hs
    obtain ⟨el, hel, hρ⟩ := hρ₀ f hf N h hN'
    obtain ⟨d, hd', hEA⟩ := hE₁ _ A hacts
    rw [hρ]
    refine mk_eq_mk_of_forall_smul d fun x => ?_
    obtain ⟨α, rfl⟩ := φ₀.surjective x
    rw [Linear.homCongr_apply]
    show _ = d • φ₀ ((FGModuleCat.isoToLinearEquiv el).symm.dualMap (φ₀.symm (φ₀ α)))
    rw [φ₀.symm_apply_apply, Iso.refl_hom, Category.comp_id]
    set β := (FGModuleCat.isoToLinearEquiv el).symm.dualMap α with hβ
    have hα : E.dualMap α = E.dualMap β ∘ₗ FillingKernel.map
        (Cob.homMk (S := (⟨S₀⟩ : Cob L)) (T := ⟨S₀⟩) N h) :=
      LinearMap.ext fun y => by
      show α (E y) = β (E _)
      rw [← hnat N h y, hβ]
      show α (E y) = α ((FGModuleCat.isoToLinearEquiv el).symm (map N h (E y)))
      rw [← show el.hom = map N h from hel]
      exact congrArg α ((FGModuleCat.isoToLinearEquiv el).symm_apply_apply _).symm
    show A.inv ≫ E₁ (E.dualMap α) = d • E₁ (E.dualMap β)
    rw [hα, hEA, Linear.comp_smul, Iso.inv_hom_id_assoc]
  obtain ⟨κ, A, B, D', E', hcop, hA0, hA, hBDE⟩ :=
    StatementNotions.DGGPR.exists_formsEquivPoints hC h1 hF hop g
  have he := StatementNotions.DGGPR.map_prefixTwist hC h1 hF hop ρ₀ (fun j => (key (hab j).1).2)
    (fun j => (key (hab j).2).2) fun j => (key (hc j)).2
  simp only [Fin.val_eq_zero_iff] at he
  obtain ⟨U, hcyc⟩ := FurtherTheory.HandleCycles.exists_isHandleCycles_arcCurve g
  obtain ⟨Df, hDf⟩ := Surface.ClosedOriented.exists_diffeomorph_preserves
    ⟨S₀.surface.orientation, (isHandleCurves_arcCurve g).isOfType⟩ ⟨S.surface.orientation, hS.2⟩
  obtain ⟨φ, ρ, hρ, htw⟩ := htq.exists_isCylinderAction_transport hS₀ hS.1 Df hDf
    (isCylinderAction_congr hρ₀ κ)
  have acts : ∀ {γ : Set S₀.surface.carrier} {x : LinearEquiv.ProjGenLinGroup k _}
      {z : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)},
      ((∃ s, Surface.IsDehnTwist S₀.surface.orientation ∅ γ s) ∧
        ∀ s, Surface.IsDehnTwist S₀.surface.orientation ∅ γ s → ρ₀ s = x) →
      (projCongr κ x)⁻¹ = QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) z) →
      (∃ s, Surface.IsDehnTwist S.surface.orientation ∅ (Df.symm ⁻¹' γ) s) ∧
        ∀ s, Surface.IsDehnTwist S.surface.orientation ∅ (Df.symm ⁻¹' γ) s →
          ρ s⁻¹ = QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) z) := by
    intro γ x z h hz
    have h' := htw γ (projCongr κ x) h.1 fun s hs => congrArg (projCongr κ) (h.2 s hs)
    rw [show Df '' γ = Df.symm ⁻¹' γ from Df.toEquiv.image_eq_preimage_symm γ] at h'
    exact ⟨h'.1, fun s hs => by rw [map_inv, h'.2 s hs, hz]⟩
  have hlyu : StatementNotions.IsLyubashenkoRepresentation θ hF Λ S.surface.orientation ρ := by
    refine ⟨A, B, D', E', _, _, _, _, _, hcop, hcyc.preimage Df.symm.toHomeomorph,
      fun j => ⟨?_, acts (key (hab j).2) (hBDE j).1, acts (key (hab j).1) (hBDE j).2.1,
        acts (he j) (hBDE j).2.2⟩⟩
    cases j using Fin.cases with
    | zero => exact hA0 ▸ acts (key (hab 0).1) (hBDE 0).2.1
    | succ j => exact acts (key (hc j)) (hA j)
  obtain ⟨ρV, hρV, hconj⟩ := exists_contragredient φ ρ
  refine ⟨(projCongr ψ).toMonoidHom.comp ρV, fun f hf => ⟨?_, fun N hN hNf => ?_⟩, ⟨ρ, hlyu⟩,
    fun ρ' hρ' => exists_smul_of_equiv ψ (hρ'.exists_equiv hlyu fun s q A hq hA =>
      exists_smul_of_contragredient φ (hq.symm.trans (hconj s A hA)))⟩
  · exact (DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS.1 hS.1 f
      hf.1.1.2.2).imp fun N hN' => ⟨hN'.1, hN'.2⟩
  · obtain ⟨el, hel, h⟩ := hρ f hf N hN hNf
    refine ⟨autCongr ψ (FGModuleCat.isoToLinearEquiv el), LinearMap.ext fun x => ?_,
      congrArg (projCongr ψ) (hρV _ el h)⟩
    obtain ⟨y, rfl⟩ := ψ.surjective x
    show ψ (el.hom (ψ.symm (ψ y))) = _
    rw [ψ.symm_apply_apply, hel, hψ]

end Model

end FieldTheoryResults.DGGPR

end
