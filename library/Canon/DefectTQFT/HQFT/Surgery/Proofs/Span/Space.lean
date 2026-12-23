/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The spaces of intertwiners and their operators

The intertwiners of the fillings of an extended surface, carried along isomorphisms, span a
subspace of the linear maps between the spaces of two theories.  Isomorphisms of surfaces carry
these subspaces onto one another and, if relations survive gluing, weighted cobordisms give
operators between them.

## Main definitions

* `ShortProofs.SurgeryHQFT.intertwiners`: the subspace.
* `ShortProofs.SurgeryHQFT.actIntertwiners`: the action of an isomorphism.
* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.transfer`: the operator of a weighted cobordism.

## Main results

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.transfer_apply`: its values on the spanning
  intertwiners, whatever the gluing.
* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.transfer_intertwines`: it intertwines.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w}

section Theory

variable [CommRing k] (E : ExtendedHQFT X x k) {M N L : ExtendedXSurface X x}

/-- Isomorphisms with the same values act equally. -/
theorem act_congr {f g : M.Iso N}
    (h : ∀ m, f.toXHomeomorph.toDiffeomorph m = g.toXHomeomorph.toDiffeomorph m) :
    E.act f = E.act g := by
  refine (E.act_comp g (isoRefl N) f h).trans (LinearEquiv.ext fun a => ?_)
  exact act_eq_refl E (isoRefl N) (fun _ => rfl) (E.act g a)

/-- The action of a composite. -/
theorem act_isoTrans (f : M.Iso N) (g : N.Iso L) :
    E.act (isoTrans f g) = (E.act f).trans (E.act g) :=
  E.act_comp f g (isoTrans f g) fun _ => rfl

/-- The action of an inverse, as an equivalence. -/
theorem act_isoSymm (f : M.Iso N) : E.act (isoSymm f) = (E.act f).symm :=
  LinearEquiv.ext (act_symm_apply E f)

end Theory

variable [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {V H : ExtendedHQFT X x k} {M N L : ExtendedXSurface X x}

/-- Isomorphisms with the same values carry intertwiners equally. -/
theorem conjIso_congr {f g : M.Iso N}
    (h : ∀ m, f.toXHomeomorph.toDiffeomorph m = g.toXHomeomorph.toDiffeomorph m) :
    conjIso V H f = conjIso V H g := by
  simp [conjIso, act_congr V h, act_congr H h]

/-- Carrying along a composite. -/
theorem conjIso_isoTrans (f : M.Iso N) (g : N.Iso L) (T : V.space M →ₗ[k] H.space M) :
    conjIso V H (isoTrans f g) T = conjIso V H g (conjIso V H f T) := by
  ext y
  simp [conjIso, act_isoTrans, LinearEquiv.arrowCongr_apply]

variable (Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface)

/-- The intertwiner of a filling carried to the surface `M`. -/
def carried (M : ExtendedXSurface X x)
    (i : Σ P : ExtendedFilling S φ, P.surface.Iso M) : V.space M →ₗ[k] H.space M :=
  conjIso V H i.2 (Φ i.1)

/-- The subspace spanned by the intertwiners of the fillings of `M`. -/
def intertwiners (M : ExtendedXSurface X x) : Submodule k (V.space M →ₗ[k] H.space M) :=
  LinearMap.range (Finsupp.linearCombination k (carried Φ M))

variable {Φ}

/-- The carried intertwiners are among the spanned ones. -/
theorem conjIso_mem (P : ExtendedFilling S φ) (e : P.surface.Iso M) :
    conjIso V H e (Φ P) ∈ intertwiners Φ M :=
  ⟨Finsupp.single ⟨P, e⟩ 1, by simp [carried]⟩

variable (Φ) in
/-- The spanned subspace as a span. -/
theorem intertwiners_eq_span (M : ExtendedXSurface X x) :
    intertwiners Φ M = Submodule.span k (Set.range (carried Φ M)) :=
  Finsupp.range_linearCombination (R := k) (v := carried Φ M)

/-- To test a linear condition on the spanned subspace it is enough to test the carried
intertwiners. -/
theorem intertwiners_le {R : Submodule k (V.space M →ₗ[k] H.space M)}
    (h : ∀ (P : ExtendedFilling S φ) (e : P.surface.Iso M), conjIso V H e (Φ P) ∈ R) :
    intertwiners Φ M ≤ R := by
  rw [intertwiners_eq_span, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i.1 i.2

/-- Linear maps on the spanned subspace agree if they agree on carried intertwiners. -/
theorem intertwiners_hom_ext {A : Type*} [AddCommMonoid A] [Module k A]
    {f g : intertwiners Φ M →ₗ[k] A}
    (h : ∀ (P : ExtendedFilling S φ) (e : P.surface.Iso M),
      f ⟨_, conjIso_mem P e⟩ = g ⟨_, conjIso_mem P e⟩) : f = g := by
  refine LinearMap.ext fun T => ?_
  obtain ⟨T, c, rfl⟩ := T
  have hc : (⟨_, c, rfl⟩ : intertwiners Φ M) =
      c.sum fun i a => a • ⟨_, conjIso_mem i.1 i.2⟩ := by
    refine Subtype.ext ?_
    simp [Finsupp.sum, Finsupp.linearCombination_apply, carried]
  rw [hc]
  simp only [Finsupp.sum, map_sum, map_smul, h]

variable (Φ) in
/-- Carrying along an isomorphism maps the spanned subspaces onto one another. -/
theorem map_intertwiners (f : M.Iso N) :
    (intertwiners Φ M).map (conjIso V H f).toLinearMap = intertwiners Φ N := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (intertwiners_le fun P e => ?_))
    (intertwiners_le fun P e => ?_)
  · show conjIso V H f (conjIso V H e (Φ P)) ∈ intertwiners Φ N
    rw [← conjIso_isoTrans]
    exact conjIso_mem P _
  · refine ⟨conjIso V H (isoTrans e (isoSymm f)) (Φ P), conjIso_mem P _, ?_⟩
    show conjIso V H f (conjIso V H (isoTrans e (isoSymm f)) (Φ P)) = _
    rw [← conjIso_isoTrans]
    exact LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap (conjIso_congr fun m =>
      f.toXHomeomorph.toDiffeomorph.apply_symm_apply _)) _

variable (Φ) in
/-- The action of an isomorphism on the spanned subspaces. -/
def actIntertwiners (f : M.Iso N) : intertwiners Φ M ≃ₗ[k] intertwiners Φ N :=
  ((conjIso V H f).submoduleMap _).trans (LinearEquiv.ofEq _ _ (map_intertwiners Φ f))

/-- The action of an isomorphism carries. -/
@[simp]
theorem coe_actIntertwiners (f : M.Iso N) (T : intertwiners Φ M) :
    (actIntertwiners Φ f T : V.space N →ₗ[k] H.space N) =
      conjIso V H f (T : V.space M →ₗ[k] H.space M) :=
  rfl

variable (Φ) in
/-- The spanned subspaces are finitely generated. -/
theorem finite_intertwiners (M : ExtendedXSurface X x) :
    Module.Finite k (intertwiners Φ M) :=
  haveI := V.finite M
  haveI := H.finite M
  inferInstance

/-- Every filling glues to every weighted cobordism on its surface. -/
theorem exists_isGlued (P : ExtendedFilling S φ) (W : WeightedXCobordism X x)
    (f : P.surface.Iso W.base₀) :
    ∃ (Q : ExtendedFilling S φ) (e : W.base₁.Iso Q.surface), IsGlued P W f Q e := by
  obtain ⟨Q, g, e, F, h⟩ := exists_extendedFilling_glued P W f
  exact ⟨Q, e, g, F, h⟩

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}
  (hΦ : IsIntertwiningFamily V H D Φ)
include hΦ

/-- Any two gluings of one filling and one cobordism give one intertwiner. -/
theorem IsIntertwiningFamily.conjIso_eq {P : ExtendedFilling S φ} {W : WeightedXCobordism X x}
    {f : P.surface.Iso W.base₀} {Q Q' : ExtendedFilling S φ} {e : W.base₁.Iso Q.surface}
    {e' : W.base₁.Iso Q'.surface} (h : IsGlued P W f Q e) (h' : IsGlued P W f Q' e') :
    conjIso V H (isoSymm e) (Φ Q) = conjIso V H (isoSymm e') (Φ Q') := by
  let p : Fin 2 → Σ Q : ExtendedFilling S φ, W.base₁.Iso Q.surface := ![⟨Q, e⟩, ⟨Q', e'⟩]
  have := hΦ.glue_relation W 2 (fun _ => P) (fun _ => f) (fun i => (p i).1) (fun i => (p i).2)
    ![1, -1] (Fin.forall_fin_two.2 ⟨h, h'⟩) (by simp [Fin.sum_univ_two])
  rw [← sub_eq_zero]
  rw [Fin.sum_univ_two] at this
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul] at this
  exact (sub_eq_add_neg _ _).trans this

/-- The operator of a weighted cobordism on spanned intertwiners exists. -/
theorem IsIntertwiningFamily.exists_transfer (W : WeightedXCobordism X x) :
    ∃ τ : intertwiners Φ W.base₀ →ₗ[k] intertwiners Φ W.base₁,
      ∀ (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀) (Q : ExtendedFilling S φ)
        (e : W.base₁.Iso Q.surface), IsGlued P W f Q e →
        τ ⟨_, conjIso_mem P f⟩ = ⟨_, conjIso_mem Q (isoSymm e)⟩ := by
  classical
  choose Q e h using fun i : Σ P : ExtendedFilling S φ, P.surface.Iso W.base₀ =>
    exists_isGlued i.1 W i.2
  let A := Finsupp.linearCombination k (carried Φ W.base₀)
  let B := Finsupp.linearCombination k fun i =>
    (⟨_, conjIso_mem (Q i) (isoSymm (e i))⟩ : intertwiners Φ W.base₁)
  have hAB : LinearMap.ker A ≤ LinearMap.ker B := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    let n := c.support.card
    let en : Fin n ≃ c.support := c.support.equivFin.symm
    have sum_en : ∀ {B' : Type w} [AddCommGroup B']
        (g : (Σ P : ExtendedFilling S φ, P.surface.Iso W.base₀) → B'),
        ∑ j, g (en j : _) = ∑ i ∈ c.support, g i := fun g =>
      (Equiv.sum_comp en fun i => g i).trans (c.support.sum_coe_sort g)
    have := hΦ.glue_relation W n (fun j => (en j).1.1) (fun j => (en j).1.2)
      (fun j => Q (en j)) (fun j => e (en j)) (fun j => c (en j)) (fun j => h _)
      ((sum_en fun i => c i • carried Φ W.base₀ i).trans
        (by simpa [A, Finsupp.linearCombination_apply, Finsupp.sum] using hc))
    refine Subtype.ext ?_
    refine Eq.trans ?_ ((sum_en fun i => c i • conjIso V H (isoSymm (e i)) (Φ (Q i))).symm.trans
      this)
    simp [B, Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨(LinearMap.ker A).liftQ B hAB ∘ₗ A.quotKerEquivRange.symm.toLinearMap,
    fun P f Q' e' h' => ?_⟩
  have hA : (⟨_, conjIso_mem P f⟩ : intertwiners Φ W.base₀) =
      A.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single ⟨P, f⟩ 1)) :=
    Subtype.ext (by simp [A, carried])
  refine (congrArg _ hA).trans ?_
  refine (congrArg ((LinearMap.ker A).liftQ B hAB)
    (A.quotKerEquivRange.symm_apply_apply _)).trans ?_
  refine (Finsupp.linearCombination_single k _ _).trans ((one_smul k _).trans ?_)
  exact Subtype.ext (hΦ.conjIso_eq (h ⟨P, f⟩) h')

/-- The operator of a weighted cobordism on the spanned intertwiners. -/
def IsIntertwiningFamily.transfer (W : WeightedXCobordism X x) :
    intertwiners Φ W.base₀ →ₗ[k] intertwiners Φ W.base₁ :=
  (hΦ.exists_transfer W).choose

/-- **The operator sends the intertwiner of a filling to that of any glued filling.** -/
theorem IsIntertwiningFamily.transfer_apply {P : ExtendedFilling S φ}
    {W : WeightedXCobordism X x} {f : P.surface.Iso W.base₀} {Q : ExtendedFilling S φ}
    {e : W.base₁.Iso Q.surface} (h : IsGlued P W f Q e) :
    hΦ.transfer W ⟨_, conjIso_mem P f⟩ = ⟨_, conjIso_mem Q (isoSymm e)⟩ :=
  (hΦ.exists_transfer W).choose_spec P f Q e h

/-- **An intertwiner and its image commute with the operators of the cobordism.** -/
theorem IsIntertwiningFamily.transfer_intertwines (W : WeightedXCobordism X x)
    (T : intertwiners Φ W.base₀) (y : V.space W.base₀) :
    (hΦ.transfer W T : V.space W.base₁ →ₗ[k] H.space W.base₁) (V.τ W y) =
      H.τ W ((T : V.space W.base₀ →ₗ[k] H.space W.base₀) y) := by
  refine LinearMap.congr_fun (f := (LinearMap.applyₗ (V.τ W y)) ∘ₗ
    (intertwiners Φ W.base₁).subtype ∘ₗ hΦ.transfer W) (g := H.τ W ∘ₗ
    (LinearMap.applyₗ y) ∘ₗ (intertwiners Φ W.base₀).subtype) ?_ T
  refine intertwiners_hom_ext fun P f => ?_
  obtain ⟨Q, e, h⟩ := exists_isGlued P W f
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.applyₗ_apply_apply]
  rw [hΦ.transfer_apply h]
  simp only [conjIso, LinearEquiv.arrowCongr_apply, act_isoSymm, LinearEquiv.symm_symm]
  refine (H.act e).symm_apply_eq.2 ?_
  simpa using (hΦ.glue P W f Q e h ((V.act f).symm y)).symm

end ShortProofs.SurgeryHQFT

end
