/-
The curve graph of a punctured surface is the graph of simple axes of a uniformising group.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Lemmas.Surface.CurveGraph.AxisCurve
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Cusp
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Essential
import Canon.Lemmas.Surface.TypeCompact

/-!
# Curves and axes

Let `p` present the punctured surface `S` as `Γ \ ℍ`.  An essential simple closed curve lifts
with a hyperbolic deck matrix, whose axis is simple and depends on the isotopy class alone; the
axes with one class come from isotopic curves, and every simple axis projects to an essential
curve.  Disjoint curves correspond to axes whose translates do not cross.

* `Surface.IsCurveLift.exists_of_isotopicB`: an isotopy carries a lift and keeps its deck matrix.
* `Surface.IsPuncturedSurface.nonempty_axisGraph_iso_curveGraph`: the isomorphism of graphs.
-/

open scoped MatrixGroups UpperHalfPlane
open Set Function Topology

noncomputable section

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- An isotopy of curves carries a lift along, with the same deck matrix. -/
theorem IsCurveLift.exists_of_isotopicB {C D : Set S} {G : ℝ → ℍ} {k : SL(2, ℤ)}
    (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p) (hCD : IsotopicB C D) :
    ∃ G', IsCurveLift Γ p D G' k := by
  obtain ⟨F, hF, hemb, hF0, hF1⟩ := hCD
  set x : ℝ → C := fun t => ⟨p (G t), h.range_eq.subset (mem_range_self t)⟩
  have hxc : Continuous x :=
    (hp.isCoveringMap.continuous.comp h.continuous).subtype_mk _
  have hxs : Surjective x := fun y => by
    obtain ⟨t, ht⟩ := h.range_eq.symm.subset y.2
    exact ⟨t, Subtype.ext ht⟩
  have hxp : ∀ t, x (t + 1) = x t := fun t => Subtype.ext (h.periodic hp t)
  set H : ℝ × ℝ → S := fun y => F (projIcc 0 1 zero_le_one y.1, x y.2) with hH
  have hHc : Continuous H :=
    hF.comp ((continuous_projIcc.comp continuous_fst).prodMk (hxc.comp continuous_snd))
  obtain ⟨L, hLc, hLp, -, hLk⟩ := hp.exists_homotopy_lift hHc
    (fun u t => by simp only [hH, hxp]) h.continuous h.mem h.map_add_one fun t => by
      simp only [hH, projIcc_left]
      exact (hF0 (x t)).symm
  have hL1 : ∀ t, p (L (1, t)) = F (1, x t) := fun t => by
    rw [hLp]
    simp only [hH, projIcc_right]
    rfl
  refine ⟨fun t => L (1, t), h.mem, hLc.comp (continuous_const.prodMk continuous_id),
    fun t => hLk 1 t, ?_, fun t t' e => ?_⟩
  · rw [← hF1, ← hxs.range_comp fun y => F (1, y)]
    exact congrArg range (funext hL1)
  · rw [hL1, hL1] at e
    exact h.eq_imp t t' (congrArg Subtype.val ((hemb 1).injective e))

/-- The hyperbolic deck matrix of a lift of an essential curve. -/
theorem IsCurveLift.hyperbolic_of_isEssentialCurve [T2Space S] {C : Set S} {G : ℝ → ℍ}
    {k : SL(2, ℤ)} (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hC : IsEssentialCurve C) : 2 < |k 0 0 + k 1 1| := by
  refine lt_of_le_of_ne (hp.isSurfaceGroup.two_le_abs_trace k h.mem) fun e => ?_
  have hne : k ≠ 1 ∧ k ≠ -1 :=
    ⟨fun e' => hC.2.1 (h.boundsDisk hp (Or.inl e')), fun e' => hC.2.1 (h.boundsDisk hp (Or.inr e'))⟩
  exact hC.2.2 (h.isPeripheralLoop hp e.symm hne)

/-- The class `c` of axes and the class `a` of curves match. -/
def AxisMatches (p : ℍ → S) (c : AxisClass Γ) (a : EssentialCurveClass S) : Prop :=
  ∃ (C : Set S) (G : ℝ → ℍ) (k : SL(2, ℤ)), C ∈ a ∧ IsCurveLift Γ p C G k ∧ IsAxisOf k c

/-- Two members of a class of essential curves are isotopic. -/
theorem EssentialCurveClass.isotopicB_of_mem {a : EssentialCurveClass S} {C C' : Set S}
    (h : C ∈ a) (h' : C' ∈ a) : IsotopicB C C' := by
  obtain ⟨hC, rfl⟩ := h
  obtain ⟨hC', e⟩ := h'
  exact ((MulticurveClass.mk_eq_mk_iff _ _).1 (congrArg Subtype.val e)).symm

/-- At most one class of axes matches a class of curves. -/
theorem AxisMatches.unique_left [T2Space S] (hp : IsModularUniformization Γ p)
    {c c' : AxisClass Γ} {a : EssentialCurveClass S} (h : AxisMatches p c a)
    (h' : AxisMatches p c' a) : c = c' := by
  obtain ⟨C, G, k, hC, hG, hk⟩ := h
  obtain ⟨C', G', k', hC', hG', hk'⟩ := h'
  obtain ⟨G'', hG''⟩ := hG.exists_of_isotopicB hp (EssentialCurveClass.isotopicB_of_mem hC hC')
  obtain ⟨j, hj, d, hd⟩ := hG''.exists_conj_eq_zpow hG' hp
  have hcomm : Commute (j * k * j⁻¹) k' := by
    rcases hd with e | e <;> rw [e, ← conj_zpow]
    · exact (Commute.refl _).zpow_right d
    · exact ((Commute.refl _).zpow_right d).neg_right
  obtain ⟨hs, e⟩ := hk'
  obtain ⟨hs', e'⟩ := (isAxisOf_iff hk).2 ⟨hs, j, hj, hcomm⟩
  exact e'.symm.trans e

/-- In a match, the deck matrix of any lift of any member is an axis of the class. -/
theorem AxisMatches.of_mem [T2Space S] (hp : IsModularUniformization Γ p) {c : AxisClass Γ}
    {a : EssentialCurveClass S} (h : AxisMatches p c a) {C : Set S} {G : ℝ → ℍ} {k : SL(2, ℤ)}
    (hC : C ∈ a) (hG : IsCurveLift Γ p C G k) : IsAxisOf k c := by
  have hk : 2 < |k 0 0 + k 1 1| := hG.hyperbolic_of_isEssentialCurve hp hC.choose
  have hs := hG.isSimpleHyperbolic hp hk
  exact h.unique_left hp ⟨C, G, k, hC, hG, hs, rfl⟩ ▸ ⟨hs, rfl⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- A class of axes matches at most one class of curves. -/
theorem AxisMatches.unique_right [T2Space S] (hS : IsPuncturedSurface ι g n)
    (hp : IsModularUniformization Γ p) {c : AxisClass Γ} {a a' : EssentialCurveClass S}
    (h : AxisMatches p c a) (h' : AxisMatches p c a') : a = a' := by
  obtain ⟨C, G, k, hC, hG, hk⟩ := h
  obtain ⟨C', G', k', hC', hG', hk'⟩ := h'
  obtain ⟨-, j, hj, hcomm⟩ := (isAxisOf_iff hk).1 hk'
  have hG₁ := hG.translate hp hj
  set k₁ := j * k * j⁻¹
  have hk₁ : 2 < |k₁ 0 0 + k₁ 1 1| := (hk.conj hj).hyperbolic
  obtain ⟨_, k₀, -, hk₀, -, hk₀', -, -, -, -, hgen⟩ := hp.exists_axisLoop (hk.conj hj).1
  obtain ⟨d, hd⟩ := hgen k₁ hG₁.mem (Commute.refl k₁)
  obtain ⟨d', hd'⟩ := hgen k' hG'.mem hcomm.symm
  have hd1 := hG₁.natAbs_eq_one_of_eq_zpow hp hk₁ hk₀ hk₀' hd
  have hd1' := hG'.natAbs_eq_one_of_eq_zpow hp hk'.hyperbolic hk₀ hk₀' hd'
  have key : ∀ {H : ℝ → ℍ} {m : SL(2, ℤ)}, IsCurveLift Γ p C' H m → (m = k₁ ∨ m = -k₁) →
      IsotopicB C C' := fun {H m} hH hm => by
    have hHk : ∀ t, H (t + 1) = k₁ • H t := fun t => by
      rcases hm with e | e <;> rw [hH.map_add_one, e]
      rw [neg_modular_smul]
    have hiso := hS.isotopicB_of_loopHomotopic (γ := p ∘ fun t => j • G t) (γ' := p ∘ H)
      (hp.isCoveringMap.continuous.comp hG₁.continuous) (hG₁.periodic hp) hG₁.eq_imp
      (hp.isCoveringMap.continuous.comp hH.continuous) (hH.periodic hp) hH.eq_imp
      (hp.not_loopHomotopic_const hG₁.mem (ne_one_of_hyperbolic hk₁).1
        (ne_one_of_hyperbolic hk₁).2 hG₁.continuous hG₁.map_add_one)
      (hp.loopHomotopic_of_equivariant hG₁.mem hk₁ hG₁.continuous hH.continuous
        hG₁.map_add_one hHk)
    rwa [hG₁.range_eq, hH.range_eq] at hiso
  have hiso : IsotopicB C C' := by
    rcases (by omega : d' = d ∨ d' = -d) with e | e <;> rw [e] at hd'
    · refine key hG' ?_
      rcases hd with u | u <;> rcases hd' with v | v <;> simp [u, v]
    · refine key hG'.reverse ?_
      rw [zpow_neg] at hd'
      have hneg : ∀ m : SL(2, ℤ), (-m)⁻¹ = -m⁻¹ := fun m =>
        inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
      rcases hd with u | u <;> rcases hd' with v | v <;> simp [u, v, hneg]
  obtain ⟨hCe, rfl⟩ := hC
  obtain ⟨hCe', rfl⟩ := hC'
  exact Subtype.ext ((MulticurveClass.mk_eq_mk_iff _ _).2 hiso)

/-- The projection of a simple axis is an essential curve of the matching class. -/
theorem exists_axisMatches_image_axisSet [T2Space S] (hp : IsModularUniformization Γ p)
    {γ : SL(2, ℤ)} {c : AxisClass Γ} (hγ : IsAxisOf γ c) :
    ∃ a : EssentialCurveClass S, p '' axisSet γ ∈ a ∧ AxisMatches p c a := by
  obtain ⟨L, k, hL, hk, hkγ, hk2, hLk, -, hr, hinj, -⟩ := hp.exists_axisLoop hγ.1
  have hlift : IsCurveLift Γ p (p '' axisSet γ) L k := ⟨hk, hL, hLk, hr, hinj⟩
  have hC : IsEssentialCurve (p '' axisSet γ) := hlift.isEssentialCurve hp hk2 (hr ▸
    isSimpleClosedCurve_range_of_periodic (hp.isCoveringMap.continuous.comp hL)
      (hlift.periodic hp) hinj)
  exact ⟨EssentialCurveClass.mk _ hC, ⟨hC, rfl⟩, _, L, k, ⟨hC, rfl⟩, hlift,
    (isAxisOf_iff hγ).2 ⟨hlift.isSimpleHyperbolic hp hk2, 1, one_mem Γ,
      by simpa using hkγ.symm⟩⟩

/-- **The curve graph is the graph of simple axes.** -/
theorem IsPuncturedSurface.nonempty_axisGraph_iso_curveGraph (hS : IsPuncturedSurface ι g n)
    (hp : IsModularUniformization Γ p) : Nonempty (axisGraph Γ ≃g curveGraph S) := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have hcurve : ∀ c : AxisClass Γ, ∃ a : EssentialCurveClass S, AxisMatches p c a := fun c => by
    obtain ⟨γ, hγ⟩ := exists_isAxisOf c
    obtain ⟨a, -, ha⟩ := exists_axisMatches_image_axisSet hp hγ
    exact ⟨a, ha⟩
  have haxis : ∀ a : EssentialCurveClass S, ∃ c : AxisClass Γ, AxisMatches p c a := fun a => by
    obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨G, k, hG⟩ := hp.exists_isCurveLift hC.1
    have hk := hG.hyperbolic_of_isEssentialCurve hp hC
    exact ⟨_, C, G, k, ⟨hC, rfl⟩, hG, hG.isSimpleHyperbolic hp hk, rfl⟩
  choose f hf using hcurve
  choose f' hf' using haxis
  refine ⟨⟨⟨f, f', fun c => (hf' (f c)).unique_left hp (hf c),
    fun a => (hf (f' a)).unique_right hS hp (hf' a)⟩,
    fun {c d} => ⟨fun hadj => ?_, fun hadj => ?_⟩⟩⟩
  · obtain ⟨hne, C, D, hC, hD, hCD⟩ := hadj
    obtain ⟨G, k, hG⟩ := hp.exists_isCurveLift hC.choose.1
    obtain ⟨G', k', hG'⟩ := hp.exists_isCurveLift hD.choose.1
    have hk := (hf c).of_mem hp hC hG
    have hk' := (hf d).of_mem hp hD hG'
    refine (axisGraph_adj_iff hk hk').2 ⟨fun e => hne (congrArg f e), fun j hj hx => ?_⟩
    obtain ⟨t, t', e⟩ := exists_eq_of_axesCross hk.hyperbolic (hk'.conj hj).hyperbolic hx
      hG.continuous (hG'.translate hp hj).continuous hG.map_add_one
      (hG'.translate hp hj).map_add_one
    exact hCD.le_bot ⟨hG.range_eq.subset ⟨t, rfl⟩, hG'.range_eq.subset
      ⟨t', ((congrArg p e).trans (hp.map_smul hj _)).symm⟩⟩
  · obtain ⟨γ, hγ⟩ := exists_isAxisOf c
    obtain ⟨δ, hδ⟩ := exists_isAxisOf d
    obtain ⟨a, hCa, hca⟩ := exists_axisMatches_image_axisSet hp hγ
    obtain ⟨b, hDb, hdb⟩ := exists_axisMatches_image_axisSet hp hδ
    have ha : a = f c := hca.unique_right hS hp (hf c)
    have hb : b = f d := hdb.unique_right hS hp (hf d)
    subst ha hb
    refine ⟨fun e => hadj.ne ((hf c).unique_left hp ((show f c = f d from e).symm ▸ hf d)),
      _, _, hCa, hDb, hp.disjoint_image_axisSet hγ.hyperbolic
        fun j hj => ⟨fun hx => ?_, fun hc => ?_⟩⟩
    · exact ((axisGraph_adj_iff hδ hγ).1 hadj.symm).2 j hj hx.symm
    · obtain ⟨h₁, e₁⟩ := (isAxisOf_iff hγ).2 ⟨hδ.1, j, hj, hc⟩
      obtain ⟨h₂, e₂⟩ := hδ
      exact hadj.ne (e₁.symm.trans e₂)

end Surface
