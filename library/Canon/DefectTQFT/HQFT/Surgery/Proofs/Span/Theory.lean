/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Coherence
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData

/-!
# The surgery theory of a family of intertwiners

The spaces of intertwiners of a family, with the action by conjugation and the operators made by
gluing, form a theory with gluing anomaly, and the intertwiners of the fillings are vectors that
make it the surgery theory with gluing anomaly.

## Main definitions

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.theory`: the theory.

## Main results

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.isSurgeryExtendedHQFT_theory`: it is the surgery
  theory with gluing anomaly.
* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.exists_isSurgeryExtendedHQFT`: one exists.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {V H : ExtendedHQFT X x k} {M N L : ExtendedXSurface X x} {D : k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}
  (hΦ : IsIntertwiningFamily V H D Φ)
include hΦ

omit hΦ [RightRigidCategory C] [PivotalCategoryB C] in
/-- The action carries a carried intertwiner along the composite. -/
theorem actIntertwiners_mk (f : M.Iso N) (P : ExtendedFilling S φ) (e : P.surface.Iso M) :
    actIntertwiners Φ f ⟨_, conjIso_mem P e⟩ = ⟨_, conjIso_mem P (isoTrans e f)⟩ :=
  Subtype.ext (conjIso_isoTrans e f (Φ P)).symm

/-- The operators commute with homeomorphisms of cobordisms. -/
theorem IsIntertwiningFamily.transfer_natural {W W' : WeightedXCobordism X x} (F : W.Iso W') :
    hΦ.transfer W' ∘ₗ (actIntertwiners Φ F.base₀).toLinearMap =
      (actIntertwiners Φ F.base₁).toLinearMap ∘ₗ hΦ.transfer W := by
  refine intertwiners_hom_ext fun P f => ?_
  obtain ⟨Q, e, h⟩ := exists_isGlued P W f
  have h' : IsGlued P W' (isoTrans f F.base₀) Q (isoTrans (isoSymm F.base₁) e) :=
    isGlued_of_iso h F _ _ (fun _ => rfl) fun m => congrArg e.toXHomeomorph.toDiffeomorph
      (F.toXHomeomorph.base₁.toDiffeomorph.symm_apply_apply m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ.transfer_apply h, actIntertwiners_mk,
    hΦ.transfer_apply h']
  exact Subtype.ext (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
    (conjIso_congr fun _ => rfl)) (Φ Q))

/-- The operators multiply under disjoint unions. -/
theorem IsIntertwiningFamily.transfer_union {W₁ W₂ W : WeightedXCobordism X x}
    (E : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (E₀ : W₁.base₀.DisjointUnion W₂.base₀ W.base₀) (E₁ : W₁.base₁.DisjointUnion W₂.base₁ W.base₁)
    (h₀ : E₀.toDisjointUnion = E.base₀) (h₁ : E₁.toDisjointUnion = E.base₁)
    (hw : W.weight = W₁.weight + W₂.weight) :
    (hΦ.unionEquiv E₁).toLinearMap ∘ₗ hΦ.transfer W =
      TensorProduct.map (hΦ.transfer W₁) (hΦ.transfer W₂) ∘ₗ
        (hΦ.unionEquiv E₀).toLinearMap := by
  refine (LinearMap.cancel_right
    (show Function.Surjective (hΦ.unionEquiv E₀).symm.toLinearMap from
      (hΦ.unionEquiv E₀).symm.surjective)).1 ?_
  refine TensorProduct.ext ?_
  refine intertwiners_hom_ext (Φ := Φ) (A := intertwiners Φ W₂.base₀ →ₗ[k]
    intertwiners Φ W₁.base₁ ⊗[k] intertwiners Φ W₂.base₁) fun P₁ f₁ => ?_
  refine intertwiners_hom_ext (Φ := Φ) (A := intertwiners Φ W₁.base₁ ⊗[k]
    intertwiners Φ W₂.base₁) fun P₂ f₂ => ?_
  obtain ⟨Q₁, e₁, hg₁⟩ := exists_isGlued P₁ W₁ f₁
  obtain ⟨Q₂, e₂, hg₂⟩ := exists_isGlued P₂ W₂ f₂
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, hΦ.transfer_apply hg₁, hΦ.transfer_apply hg₂]
  obtain ⟨P, D₀P, D₁P, FP, FP', hPi, hPj, hPc, hPw⟩ := exists_extendedFilling_sum P₁ P₂
  obtain ⟨Q, D₀Q, D₁Q, FQ, FQ', hQi, hQj, hQc, hQw⟩ := exists_extendedFilling_sum Q₁ Q₂
  obtain ⟨f, hfi, hfj⟩ := exists_iso_of_unions D₁P E₀ f₁ f₂
  obtain ⟨e, hei, hej⟩ := exists_iso_of_unions E₁ D₁Q e₁ e₂
  have hg : IsGlued P W f Q e := isGlued_union D₀P D₁P FP FP' hPi hPj hPc hPw D₀Q D₁Q FQ FQ' hQi
    hQj hQc hQw E E₀ E₁ h₀ h₁ hw hg₁ hg₂ f hfi hfj e hei hej
  -- the joined generators are the intertwiners of the unions
  have joined : ∀ {A B U : ExtendedXSurface X x} (E' : A.DisjointUnion B U)
      (R R' R₂ : ExtendedFilling S φ) (D₀ : XCobordism.DisjointUnion R.toFilling.bare
        R'.toFilling.bare R₂.toFilling.bare) (D₁ : R.surface.DisjointUnion R'.surface R₂.surface)
      (F : R.toFilling.GraphImage R₂.toFilling D₀.i)
      (F' : R'.toFilling.GraphImage R₂.toFilling D₀.j) (a : R.surface.Iso A) (b : R'.surface.Iso B)
      (c : R₂.surface.Iso U),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      R₂.weight = R.weight + R'.weight →
      (∀ m, c.toXHomeomorph.toDiffeomorph (D₁.toDisjointUnion.i m) =
        E'.toDisjointUnion.i (a.toXHomeomorph.toDiffeomorph m)) →
      (∀ m, c.toXHomeomorph.toDiffeomorph (D₁.toDisjointUnion.j m) =
        E'.toDisjointUnion.j (b.toXHomeomorph.toDiffeomorph m)) →
      (hΦ.unionEquiv E').symm (⟨_, conjIso_mem R a⟩ ⊗ₜ ⟨_, conjIso_mem R' b⟩) =
        ⟨_, conjIso_mem R₂ c⟩ := by
    intro A B U E' R R' R₂ D₀ D₁ F F' a b c hi hj hc hwt hci hcj
    refine Subtype.ext ((hΦ.coe_unionEquiv_symm E' _).trans ?_)
    exact unionHom_eq_conjIso E' a b c hci hcj (hΦ.union R R' R₂ D₀ D₁ F F' hi hj hc hwt)
  rw [joined E₀ P₁ P₂ P D₀P D₁P FP FP' f₁ f₂ f hPi hPj hPc hPw hfi hfj, hΦ.transfer_apply hg]
  refine (hΦ.unionEquiv E₁).symm.injective ?_
  rw [LinearEquiv.symm_apply_apply]
  refine (joined E₁ Q₁ Q₂ Q D₀Q D₁Q FQ FQ' (isoSymm e₁) (isoSymm e₂) (isoSymm e) hQi hQj hQc hQw
    (fun m => ?_) fun m => ?_).symm
  · exact e.toXHomeomorph.toDiffeomorph.injective
      ((e.toXHomeomorph.toDiffeomorph.apply_symm_apply _).trans
        ((congrArg D₁Q.toDisjointUnion.i
          (e₁.toXHomeomorph.toDiffeomorph.apply_symm_apply m).symm).trans (hei _).symm))
  · exact e.toXHomeomorph.toDiffeomorph.injective
      ((e.toXHomeomorph.toDiffeomorph.apply_symm_apply _).trans
        ((congrArg D₁Q.toDisjointUnion.j
          (e₂.toXHomeomorph.toDiffeomorph.apply_symm_apply m).symm).trans (hej _).symm))

/-- The operator of a composite is the composite of the operators. -/
theorem IsIntertwiningFamily.transfer_gluing {W₀ W₁ W : WeightedXCobordism X x}
    (f : W₀.base₁.Iso W₁.base₀)
    (g : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁)
    (h₀ : e₀.toXHomeomorph = g.base₀) (h₁ : e₁.toXHomeomorph = g.base₁)
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g) :
    hΦ.transfer W ∘ₗ (actIntertwiners Φ e₀).toLinearMap = (actIntertwiners Φ e₁).toLinearMap ∘ₗ
      hΦ.transfer W₁ ∘ₗ (actIntertwiners Φ f).toLinearMap ∘ₗ hΦ.transfer W₀ := by
  refine intertwiners_hom_ext fun P h => ?_
  obtain ⟨Q₀, a₀, b₁, Q₁, a₁, b, Q, a, hb₁, hb, hg₀, hg₁, hQ, heq⟩ :=
    hΦ.glue_glue W₀ W₁ W f g e₀ e₁ h₀ h₁ hg P h
  have eb : (⟨_, conjIso_mem P (isoTrans h e₀)⟩ : intertwiners Φ W.base₀) = ⟨_, conjIso_mem P b⟩ :=
    Subtype.ext (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
      (conjIso_congr fun m => (hb m).symm)) (Φ P))
  have eb₁ : (⟨_, conjIso_mem Q₀ (isoTrans (isoSymm a₀) f)⟩ : intertwiners Φ W₁.base₀) =
      ⟨_, conjIso_mem Q₀ b₁⟩ :=
    Subtype.ext (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
      (conjIso_congr fun m => (hb₁ m).symm)) (Φ Q₀))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, actIntertwiners_mk, eb,
    hΦ.transfer_apply hQ, hΦ.transfer_apply hg₀, eb₁, hΦ.transfer_apply hg₁]
  exact Subtype.ext (heq.trans (conjIso_isoTrans _ _ _).symm)

/-- The operator of a cylinder of weight zero is the action. -/
theorem IsIntertwiningFamily.transfer_cylinder {W : WeightedXCobordism X x}
    (Cy : M.toXManifold.Cylinder W.toXCobordism) (e₀ : M.Iso W.base₀) (e₁ : M.Iso W.base₁)
    (h₀ : e₀.toXHomeomorph = Cy.base₀) (h₁ : e₁.toXHomeomorph = Cy.base₁) (hw : W.weight = 0) :
    hΦ.transfer W ∘ₗ (actIntertwiners Φ e₀).toLinearMap =
      (actIntertwiners Φ e₁).toLinearMap := by
  refine LinearMap.ext fun T => Subtype.ext (LinearMap.ext fun y => ?_)
  have hV := fun z => LinearMap.congr_fun (V.τ_cylinder Cy e₀ e₁ h₀ h₁ hw) z
  have hH := fun z => LinearMap.congr_fun (H.τ_cylinder Cy e₀ e₁ h₀ h₁ hw) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hV hH
  obtain ⟨z, rfl⟩ := (V.act e₁).surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_actIntertwiners, conjIso_act]
  rw [← hV, hΦ.transfer_intertwines, coe_actIntertwiners, conjIso_act, hH]

/-- Homotopic maps give one operator. -/
theorem IsIntertwiningFamily.transfer_homotopy (W : WeightedXCobordism X x)
    (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x)
    (hg : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W))
    (e₀ : W.base₀.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
    (e₁ : W.base₁.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁)
    (he₀ : ∀ m, e₀.toXHomeomorph.toDiffeomorph m = m)
    (he₁ : ∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) :
    hΦ.transfer (WeightedXCobordism.mk (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
          W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight) ∘ₗ
        (actIntertwiners Φ e₀).toLinearMap =
      (actIntertwiners Φ e₁).toLinearMap ∘ₗ hΦ.transfer W := by
  refine intertwiners_hom_ext fun P f => ?_
  obtain ⟨Q, a, f', Q', a', hf', hQ, hQ', heq⟩ :=
    hΦ.glue_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ P f
  have ef := (Subtype.ext (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
    (conjIso_congr fun m => (hf' m).symm)) (Φ P)) :
      (⟨_, conjIso_mem P (isoTrans f e₀)⟩ : intertwiners Φ _) = ⟨_, conjIso_mem P f'⟩)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, actIntertwiners_mk, ef,
    hΦ.transfer_apply hQ, hΦ.transfer_apply hQ']
  exact Subtype.ext (heq.trans (conjIso_isoTrans _ _ _).symm)

/-- **The theory of a family of intertwiners.** -/
def IsIntertwiningFamily.theory : ExtendedHQFT X x k where
  space M := ModuleCat.of k (intertwiners Φ M)
  act f := actIntertwiners Φ f
  τ W := hΦ.transfer W
  finite M := finite_intertwiners Φ M
  act_comp f g h e := LinearEquiv.ext fun T => Subtype.ext
    ((LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
      (conjIso_congr (f := h) (g := isoTrans f g) e)) T.1).trans (conjIso_isoTrans f g T.1))
  act_isotopic f g e := LinearEquiv.ext fun T => Subtype.ext <|
    congrFun (congrArg DFunLike.coe (show conjIso V H f = conjIso V H g by
      simp [conjIso, V.act_isotopic f g e, H.act_isotopic f g e])) T.1
  tensorIso E := hΦ.unionEquiv E
  tensorIso_natural E E' f g h hi hj :=
    LinearMap.ext fun T => hΦ.unionEquiv_natural E E' f g h hi hj T
  tensorIso_swap E E' hi hj := LinearMap.ext fun T => hΦ.unionEquiv_swap E E' hi hj T
  tensorIso_assoc D₁ D₂ E₁ E₂ a b c :=
    LinearMap.ext fun T => hΦ.unionEquiv_assoc D₁ D₂ E₁ E₂ a b c T
  unitIso M h := hΦ.emptyEquiv h
  tensorIso_unit_right E hN e he :=
    LinearMap.ext fun T => hΦ.unionEquiv_unit_right E hN e he T
  tensorIso_unit_left E hM e he :=
    LinearMap.ext fun T => hΦ.unionEquiv_unit_left E hM e he T
  τ_natural F := hΦ.transfer_natural F
  τ_disjointUnion E E₀ E₁ h₀ h₁ hw := hΦ.transfer_union E E₀ E₁ h₀ h₁ hw
  τ_gluing f g e₀ e₁ h₀ h₁ hg := hΦ.transfer_gluing f g e₀ e₁ h₀ h₁ hg
  τ_cylinder Cy e₀ e₁ h₀ h₁ hw := hΦ.transfer_cylinder Cy e₀ e₁ h₀ h₁ hw
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ :=
    hΦ.transfer_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁

omit hΦ [RightRigidCategory C] [PivotalCategoryB C] in
/-- The intertwiner of a filling as a vector. -/
theorem intertwiner_mem (P : ExtendedFilling S φ) : Φ P ∈ intertwiners Φ P.surface := by
  have := conjIso_mem (Φ := Φ) P (isoRefl P.surface)
  rwa [conjIso_refl _ fun _ => rfl] at this

/-- **The theory of a family is the surgery theory with gluing anomaly.** -/
theorem IsIntertwiningFamily.isSurgeryExtendedHQFT_theory (hX : IsEilenbergMacLaneOneB G X)
    (hS : S.IsGModular) (hD : IsNeutralRank S D) :
    IsSurgeryExtendedHQFT S D φ hΦ.theory := by
  refine ⟨hX, hS, hD, fun P => (⟨Φ P, intertwiner_mem P⟩ : intertwiners Φ P.surface),
    fun M => ?_, ?_, ?_, ?_⟩
  · refine eq_top_iff.2 fun (T : intertwiners Φ M) _ => ?_
    suffices h : (intertwiners Φ M) ≤ (Submodule.span k {y : intertwiners Φ M |
        ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M),
          y = actIntertwiners Φ e ⟨Φ P, intertwiner_mem P⟩}).map (intertwiners Φ M).subtype by
      obtain ⟨T', hT', he⟩ := h T.2
      exact Subtype.ext he ▸ hT'
    refine intertwiners_le fun P e => ⟨⟨_, conjIso_mem P e⟩, Submodule.subset_span
      ⟨P, e, Subtype.ext rfl⟩, rfl⟩
  · intro P W Q f g e F he hF hmap hg
    have h : IsGlued P W f Q e := ⟨g, F, he, hF, hmap, hg⟩
    show _ = actIntertwiners Φ e (hΦ.transfer W (actIntertwiners Φ f ⟨Φ P, intertwiner_mem P⟩))
    rw [show actIntertwiners Φ f ⟨Φ P, intertwiner_mem P⟩ = ⟨_, conjIso_mem P f⟩ from
      Subtype.ext rfl, hΦ.transfer_apply h]
    refine Subtype.ext ?_
    rw [coe_actIntertwiners, ← conjIso_isoTrans]
    exact (conjIso_refl _ (fun m => e.toXHomeomorph.toDiffeomorph.apply_symm_apply m) _).symm
  · intro P P' Q D₀ D₁ F F' hi hj hc hw
    show hΦ.unionEquiv D₁ _ = _
    refine hΦ.unionEquiv_eq_of_unionHom D₁ ?_
    refine LinearMap.ext fun y => (H.tensorIso D₁).injective ?_
    exact (tensorIso_unionHom Φ D₁ _ _ y).trans (hΦ.union P P' Q D₀ D₁ F F' hi hj hc hw y).symm
  · intro P h hcon Q N R hR
    show H.unitIso P.surface h (Φ P ((V.unitIso P.surface h).symm 1)) = _
    rw [hΦ.closed P h hcon Q N R hR, LinearEquiv.apply_symm_apply, mul_one]

/-- **A family of intertwiners gives a surgery theory with gluing anomaly.** -/
theorem IsIntertwiningFamily.exists_isSurgeryExtendedHQFT (hX : IsEilenbergMacLaneOneB G X)
    (hS : S.IsGModular) (hD : IsNeutralRank S D) :
    ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D φ E :=
  ⟨hΦ.theory, hΦ.isSurgeryExtendedHQFT_theory hX hS hD⟩

end ShortProofs.SurgeryHQFT

end
