import Canon.CobordismSingularities.Proofs.Generic.Deform
import Canon.CobordismSingularities.Proofs.Generic.FeatureMove
import Canon.CobordismSingularities.Proofs.Generic.MemberPieces

/-!
# Deforming families to general position by moves of the times by features

A family is deformed, constantly over the boundary, by moves of the times which depend only on a
feature of the positions, the times and the parameters, until an open property holds which thin
members have.  How the fields follow the moves is given, as a natural map.  Thin now means that the
fibres over the times have countably many features, so their components may be collars and links
on which the feature is constant, and that the critical values on lines have empty interior.  Since
only such moves are used, whatever they keep is kept: symmetries and collars respected by the
feature.

## Main definitions

* `CobordismSingularities.Generic.IsFeatureMove Φ θ F`: the moves.
* `CobordismSingularities.Generic.IsFeatureThinOver Φ θ s lo hi`: thinness of a member.

## Main results

* `CobordismSingularities.Generic.exists_featureThinning`: the deformation.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionOne (pullFamily pullField pullPoint)
open CobordismLow.Generic
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismSingularities.Generic

variable {n m N : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A move of the times which near the heights of a family depends only on the feature, the time
and the parameter, and vanishes outside a compact part of the box. -/
structure IsFeatureMove (Φ : (Fin N → ℝ) → E) (θ : BordismFamily n m k a.len)
    (F : Move n N (TopologicalSimplex a.len)) : Prop where
  change_fst : ∀ q, (F.change q).1 = 0
  factor : ∃ (R : ℝ) (G : (Fin n → ℝ) × TopologicalSimplex a.len → E → Fin n → ℝ),
    (∀ x s, inclPoint N (x, s) ∈ θ.total → ‖x.1‖ ≤ R) ∧
      ∀ x s, ‖x.1‖ ≤ R + 1 → F.change (x, s) = (0, G (x.2, s) (Φ x.1))
  support : ∃ Kt, IsCompact Kt ∧ Kt ⊆ θ.intervals.box ∧ F.SupportedIn Kt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Pulled back along maps of parameters, feature moves are feature moves. -/
theorem IsFeatureMove.pull {Φ : (Fin N → ℝ) → E} {θ : BordismFamily n m k b.len}
    {F : Move n N (TopologicalSimplex b.len)} (h : IsFeatureMove Φ θ F)
    (v : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    IsFeatureMove Φ (pullFamily v θ) (F.pull v) where
  change_fst q := h.change_fst (q.1, v q.2)
  factor := by
    obtain ⟨R, G, hR, hG⟩ := h.factor
    exact ⟨R, fun q ↦ G (q.1, v q.2), fun x s hx ↦ hR x _ (pullPoint v θ ⟨_, hx⟩).2,
      fun x s hx ↦ hG x (v s) hx⟩
  support := by
    obtain ⟨Kt, hKt, hKbox, hsupp⟩ := h.support
    exact ⟨((Prod.fst '' Kt) ×ˢ univ) ∩ Prod.map id v ⁻¹' Kt,
      ((hKt.image continuous_fst).prod isCompact_univ).inter_right
        (hKt.isClosed.preimage (continuous_id.prodMap v.continuous)),
      fun q hq i ↦ hKbox hq.2 i, fun q hq ↦ hsupp (q.1, v q.2) fun hK ↦
        hq ⟨⟨⟨_, hK, rfl⟩, trivial⟩, hK⟩⟩

/-- The member at a parameter is thin over a closed box for a feature: its fibres over the times
have countably many features, and the critical values on lines have empty interior. -/
structure IsFeatureThinOver (Φ : (Fin N → ℝ) → E) (θ : BordismFamily n m k a.len)
    (s : TopologicalSimplex a.len) (lo hi : Fin n → ℝ) : Prop where
  countable_feature : ∀ y, ((fun e ↦ Φ (projLinear n N e).1) ''
    {e | e ∈ memberOver θ s lo hi ∧ e.2 = y}).Countable
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun e : Canon.Bordism.Ambient n ↦ e.2 i) ''
      {e | e ∈ memberOver θ s lo hi ∧ (∀ j, i < j → e.2 j = y j) ∧
        ¬ SurjectsOntoTimesFrom (verticalTangent θ.total (e, s)) i}) = ∅

/-- A member moved near the window by a perturbation of the feature in general position is
thin. -/
theorem isFeatureThinOver_moveFamily {Φ : (Fin N → ℝ) → E} (hΦ : ContDiff ℝ ∞ Φ)
    {θ : BordismFamily n m k a.len} {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits θ)
    (s : TopologicalSimplex a.len) {lo hi : Fin n → ℝ} {f : E × (Fin n → ℝ) → Fin n → ℝ}
    (hf : Differentiable ℝ f)
    {X : Set ((Fin N → ℝ) × (Fin n → ℝ))} (hX : X ⊆ {x | inclPoint N (x, s) ∈ θ.total})
    (hwin : ∀ x, inclPoint N (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi →
      x ∈ X ∧ ∀ᶠ y in 𝓝 x, F.change (y, s) = (0, f (Φ y.1, y.2)))
    (hthin : IsFeatureThin Φ X f) :
    IsFeatureThinOver Φ h.moveFamily s lo hi := by
  let T : ((Fin N → ℝ) × (Fin n → ℝ)) → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun x ↦ x + (0, f (Φ x.1, x.2))
  have hmem : ∀ e ∈ memberOver h.moveFamily s lo hi, ∃ x, x ∈ X ∧
      inclLinear n N (T x) = e ∧
        fibreDeriv F.change (x, s) = fderiv ℝ (fun y ↦ ((0 : Fin N → ℝ), f (Φ y.1, y.2))) x ∧
        F.apply (inclPoint N (x, s)) = (e, s) := by
    rintro e ⟨he, hwe⟩
    rw [h.total_moveFamily] at he
    obtain ⟨p, hp, hpe⟩ := he
    obtain ⟨⟨x, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
    have hpe' := hpe
    rw [F.apply_inclPoint, inclPoint_eq] at hpe'
    have h1 : inclLinear n N (F.chartMap (x, s')) = e := congrArg Prod.fst hpe'
    have h2 : s' = s := congrArg Prod.snd hpe'
    subst h2
    obtain ⟨hxX, hev⟩ := hwin x hp (by rw [← h1] at hwe; exact hwe)
    refine ⟨x, hxX, ?_, EventuallyEq.fderiv_eq hev, hpe⟩
    rw [← h1]
    exact congrArg (fun v ↦ inclLinear n N (x + v)) hev.self_of_nhds.symm
  refine ⟨fun y ↦ (hthin.countable_feature y).mono ?_, fun i y ↦ subset_empty_iff.1 ?_⟩
  · rintro _ ⟨e, ⟨he, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl, -, -⟩ := hmem e he
    refine ⟨x, ⟨hx, rfl⟩, ?_⟩
    simp [T, projLinear_inclLinear]
  · refine (interior_mono ?_).trans (hthin.interior_critical i y).le
    rintro _ ⟨e, ⟨he, hey, hcrit⟩, rfl⟩
    obtain ⟨x, hx, rfl, hder, happ⟩ := hmem e he
    refine ⟨x, ⟨hx, hey, ?_⟩, rfl⟩
    by_contra hall
    push Not at hall
    refine hcrit fun w ↦ ?_
    obtain ⟨v, hv, hvw⟩ := hall w
    have hd : fderiv ℝ (fun y ↦ ((0 : Fin N → ℝ), f (Φ y.1, y.2))) x v =
        (0, fderiv ℝ f (Φ x.1, x.2) (fderiv ℝ Φ x.1 v.1, v.2)) := by
      have h₁ : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin n → ℝ) ↦ f (Φ y.1, y.2))
          ((fderiv ℝ f (Φ x.1, x.2)).comp (((fderiv ℝ Φ x.1).comp
            (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).prod
              (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)))) x :=
        (hf (Φ x.1, x.2)).hasFDerivAt.comp x
          (((hΦ.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk
            hasFDerivAt_snd)
      rw [((hasFDerivAt_const (0 : Fin N → ℝ) x).prodMk h₁).fderiv]
      rfl
    refine ⟨inclLinear n N (v + (0, fderiv ℝ f (Φ x.1, x.2) (fderiv ℝ Φ x.1 v.1, v.2))), ?_,
      fun j hj ↦ hvw j hj ▸ ?_⟩
    · rw [h.total_moveFamily, ← happ, ← F.map_verticalTangent h.chart.zero h.chart.total (hX hx),
        verticalTangent_inclPoint h.chart.zero, ← hd, ← hder, ← F.tangentMap_inclLinear (x, s) v]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem
        (Submodule.span_mono (tangentConeAt_mono hX) hv))
    · simp [inclLinear]

/-- **Deformation to general position by features.** Let the members of a family have immersed
models for a feature over the mid window at all parameters, and let moved fields be given naturally
on the moved pullbacks.  If an open property holds over the boundary and for all moved members that
are thin over the window, having brought into it only points of the mid window, then the family is
deformed by moves by the feature, constantly over the boundary, to one with the property at every
parameter. -/
theorem exists_featureThinning [FiniteDimensional ℝ E]
    (x : StructuredFamily (fieldStructure D) m k b) (hN : IsChartBound x.1 N)
    (Φ : (Fin N → ℝ) → E) (hΦ : ContDiff ℝ ∞ Φ)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hmodel : ∀ s, HasImmersedModels Φ
      {v | inclPoint N (v, s) ∈ x.1.total ∧ v.2 ∈ midWindow x.1 lo hi s})
    (mv : ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (F : Move n N (TopologicalSimplex a.len)), F.Fits (pullField u x).1 →
        IsFeatureMove Φ (pullField u x).1 F → StructuredFamily (fieldStructure D) m k a)
    (hnat : ∀ {a c : SimplexCategory}
      (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (F : Move n N (TopologicalSimplex a.len)) (h : F.Fits (pullField u x).1)
      (hF : IsFeatureMove Φ (pullField u x).1 F)
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
        pullField v (mv u F h hF) = mv (u.comp v) (F.pull v) (h.pull v) (hF.pull v))
    (hzero : ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (F : Move n N (TopologicalSimplex a.len)) (h : F.Fits (pullField u x).1)
      (hF : IsFeatureMove Φ (pullField u x).1 F),
        (∀ q, F.change q = 0) → mv u F h hF = pullField u x)
    (hlo : ∀ s i, (x.1.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (x.1.intervals i).hi (Fin.last _) s)
    (Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | Q (atParam y t)})
    (hthin : ∀ (s : TopologicalSimplex b.len)
      (F : Move n N (TopologicalSimplex (⦋0⦌ : SimplexCategory).len))
      (h : F.Fits (atParam x s).1) (hF : IsFeatureMove Φ (atParam x s).1 F),
        (∀ v t, inclPoint N (v, t) ∈ (atParam x s).1.total →
          (v + F.change (v, t)).2 ∈ Icc (lo s) (hi s) → v.2 ∈ midWindow x.1 lo hi s) →
        (∀ t, IsFeatureThinOver Φ h.moveFamily t (lo s) (hi s)) →
          Q (mv (ContinuousMap.const _ s) F h hF))
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → Q (atParam x s)) :
    ∃ G : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
        C(TopologicalSimplex a.len, unitInterval) → StructuredFamily (fieldStructure D) m k a,
      (∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval))
        (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 0 ∨ ∃ i, u t i = 0) → G a u r = pullField u x) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          ∃ (F : Move n N (TopologicalSimplex a.len)) (h : F.Fits (pullField u x).1)
            (hF : IsFeatureMove Φ (pullField u x).1 F), G a u r = mv u F h hF) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 1) → ∀ t, Q (atParam (G a u r) t) := by
  obtain ⟨K, ev, hev, hgen⟩ := exists_dense_isFeatureThin E N n b.len
  obtain ⟨ε, hε, F, R, G, hF0, hfit, hwin, hfst, hR, hfactor, Kt, hKt, hKbox, hsupp⟩ :=
    exists_featureMove x.1 hN Φ hΦ ev hev lo hi hlo hhi
  let base : C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  have hmove : ∀ (a : SimplexCategory)
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ))),
      IsFeatureMove Φ (pullFamily (base.comp w) x.1) (F.pull w) := fun a w ↦
    { change_fst := fun q ↦ hfst (q.1, w q.2)
      factor := ⟨R, fun q ↦ G (q.1, w q.2),
        fun z t hz ↦ hR z _ (pullPoint (base.comp w) x.1 ⟨_, hz⟩).2,
        fun z t hz ↦ hfactor z (w t) hz⟩
      support := ⟨((Prod.fst '' Kt) ×ˢ univ) ∩ Prod.map id (base.comp w) ⁻¹' Kt,
        ((hKt.image continuous_fst).prod isCompact_univ).inter_right
          (hKt.isClosed.preimage (continuous_id.prodMap (base.comp w).continuous)),
        fun q hq i ↦ hKbox hq.2 i, fun q hq ↦ hsupp q.1 (w q.2).1 (w q.2).2 fun hK ↦
          hq ⟨⟨⟨_, hK, rfl⟩, trivial⟩, hK⟩⟩ }
  obtain ⟨G', hGnat, hconst, hform, hend⟩ := exists_deformation_of_moves x
    (fun a w ↦ mv (base.comp w) (F.pull w) (hfit a w) (hmove a w))
    (fun w v ↦ hnat _ _ _ _ v)
    (fun a w hw ↦ hzero _ _ _ _ fun q ↦ by
      show F.change (q.1, w q.2) = 0
      rw [show w q.2 = ((w q.2).1, 0) from Prod.ext rfl (hw _)]
      exact hF0 _ _)
    hε Q hopen (fun s J _ hJ g hg ↦ (hgen Φ hΦ _ (hmodel s) J hJ g hg).mono
      fun p hp w r hr hc ↦ by
        let pt : C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len,
            TopologicalSimplex b.len × (Fin K → ℝ)) :=
          ContinuousMap.const _ (s, r • p + (1 - r) • g w)
        have hset : ∀ t, {v | inclPoint N (v, t) ∈ (atParam x s).1.total} =
            {v | inclPoint N (v, s) ∈ x.1.total} := fun t ↦ by
          ext v
          exact Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ x.1 t) (inclPoint N (v, t)).1
        refine hthin s (F.pull pt) (hfit _ pt) (hmove _ pt)
          (fun v t hv hw ↦ (hwin s _ v hc.le ((hset t).subset hv) hw).1) fun t ↦ ?_
        exact isFeatureThinOver_moveFamily hΦ (hfit _ pt) t
          (f := ev (r • p + (1 - r) • g w))
          (X := {v | inclPoint N (v, s) ∈ x.1.total ∧ v.2 ∈ midWindow x.1 lo hi s})
          (fun e ↦ ((hev.differentiable (by simp)) _).comp e
            ((differentiableAt_const _).prodMk differentiableAt_id))
          (fun v hv ↦ (hset t).symm.subset hv.1)
          (fun v hv hw ↦ ⟨⟨(hset t).subset hv, (hwin s _ v hc.le ((hset t).subset hv) hw).1⟩,
            (hwin s _ v hc.le ((hset t).subset hv) hw).2⟩)
          (hp w r hr)) hbd
  refine ⟨G', hGnat, hconst, fun {a} u r ↦ ?_, hend⟩
  obtain ⟨w, -, rfl, hw⟩ := hform u r
  exact ⟨F.pull w, hfit a w, hmove a w, hw⟩

end CobordismSingularities.Generic
