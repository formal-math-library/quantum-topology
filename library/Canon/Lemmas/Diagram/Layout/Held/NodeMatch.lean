/-
Making two layouts with held arcs agree near the nodes.
-/
import Canon.Lemmas.Diagram.Layout.Held.Layout
import Canon.Lemmas.Diagram.Layout.TreeMatch
import Canon.Lemmas.Manifold.MovePoints

/-!
# Matching the nodes of layouts with held arcs

Two layouts with the same held arcs differ near the nodes by the end of an isotopy of the plane that
moves nothing in the region of the held arcs, if the complement of the region is connected.

## Main results

* `CompactFamily.exists_isIsotopy_carry_of_isPreconnected`: carrying a point inside a connected open
  set.
* `Diagram.Layout.IsLayoutOff.exists_nodeMatch`: the germs at the nodes.
-/

open Set Filter Metric Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace CompactFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Carrying a point inside an open set.**  In a connected open set of a space of dimension at
least two an isotopy supported in the set that fixes finitely many points carries any other point to
any other one. -/
theorem exists_isIsotopy_carry_of_isPreconnected (hE : 1 < Module.rank ℝ E) {W D : Set E}
    (hW : IsOpen W) (hWc : IsPreconnected W) (hD : D.Finite) {a b : E} (ha : a ∈ W \ D)
    (hb : b ∈ W \ D) :
    ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ W \ D ∧ φ 1 a = b := by
  have hWD : IsOpen (W \ D) := hW.sdiff hD.isClosed
  refine (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, E)) hE hW hWc
    (fun x _ => BoundarylessManifold.isInteriorPoint) hD).induction₂
    (fun x y => ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ W \ D ∧ φ 1 x = y)
    (fun x hx => ?_) ?_ ?_ ha hb
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWD x hx
    let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
    obtain ⟨B, hB⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (hχ.continuous_fderiv (by simp))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds x (show 0 < 1 / (2 * (1 + B)) by positivity))] with y hy
    rw [mem_closedBall_iff_norm, le_div_iff₀ (by positivity)] at hy
    obtain ⟨φ, hφ, hφ1⟩ := RibbonGraphB.exists_isIsotopy_id_add (hχ.smul contDiff_const)
      (C := closedBall x (r / 2)) (isCompact_closedBall _ _)
      (g := fun z => χ z • (y - x)) (fun z hz => by
        rw [mem_closedBall, not_le] at hz
        simp [χ.zero_of_le_dist hz.le]) fun z => by
        rw [((hχ.differentiable (by simp) z).hasFDerivAt.smul_const (y - x)).fderiv,
          ContinuousLinearMap.norm_smulRight_apply]
        nlinarith [mul_le_mul_of_nonneg_right (hB z) (norm_nonneg (y - x)), norm_nonneg (y - x)]
    refine ⟨_, φ, hφ, (closedBall_subset_ball (by linarith)).trans hball, ?_⟩
    rw [hφ1, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), one_smul, add_sub_cancel]
  · rintro x y z - - - ⟨C, φ, hφ, hC, rfl⟩ ⟨C', ψ, hψ, hC', rfl⟩
    exact ⟨_, _, hψ.comp hφ, union_subset hC' hC, rfl⟩
  · rintro x y - - ⟨C, φ, hφ, hC, rfl⟩
    exact ⟨C, _, hφ.inverse, hC, leftInverse_invFun (hφ.bijective 1).1 x⟩

end CompactFamily

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))} {η : ℝ}
  {rank rank' : F.Arc → ℕ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z w : Fin k → ℝ → ℝ}

namespace IsLayoutOff

/-- A held point is no branch of a crossing. -/
theorem not_isPair (h : IsLayoutOff F H O η rank p z) {x y : CirclePoint k} (hx : x ∈ F.held H) :
    ¬ F.IsPair x y := by
  intro hxy
  have hy : y ∈ F.held H := by
    rw [← h.mem_iff, ← h.sameNode_apply_eq (Or.inr hxy), h.mem_iff]
    exact hx
  have hzx : z x.1 x.2 = 0 := (h.flat x hx).self_of_nhds
  have hzy : z y.1 y.2 = 0 := (h.flat y hy).self_of_nhds
  obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hxy <;>
    rw [h1.apply_eq h.periodic_height] at hzx <;> rw [h2.apply_eq h.periodic_height] at hzy <;>
    linarith [h.over_higher c]

/-- **Matching the nodes.**  The germs at all nodes of two layouts that agree near the held arcs are
matched by an isotopy of the plane that moves nothing in the region. -/
theorem exists_nodeMatch (hO : IsClosed O) (hOc : IsPreconnected Oᶜ)
    (hp : IsLayoutOff F H O η rank p z) (hq : IsLayoutOff F H O η rank' q w)
    (hpq : ∀ x ∈ F.held H, Agree p q x) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ Oᶜ ∧
        ∀ x, F.IsNode x → Agree (fun i t => φ 1 (p i t)) q x := by
  classical
  suffices h : ∀ s : Finset F.Arc, ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ Oᶜ ∧ ∀ x, ∀ e ∈ s, F.SameNode x (F.endPoint e false) →
        Agree (fun i t => φ 1 (p i t)) q x by
    obtain ⟨C, φ, hφ, hC, h⟩ := h Finset.univ
    exact ⟨C, φ, hφ, hC, fun x ⟨e, he⟩ => h x e (Finset.mem_univ e) (Or.inl he)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, _, CompactFamily.isIsotopy_id, empty_subset _, fun x e he => by simp at he⟩
  | insert e s _ ih =>
    obtain ⟨C, φ, hφ, hCO, hA⟩ := ih
    by_cases hold : ∃ e' ∈ s, F.SameNode (F.endPoint e false) (F.endPoint e' false)
    · obtain ⟨e', he', hee⟩ := hold
      refine ⟨C, φ, hφ, hCO, fun x f hf hx => ?_⟩
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hA x e' he' (hx.trans hee)
      · exact hA x f hf hx
    push Not at hold
    set p₀ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ 1 (p i t)
    have hp₀ : IsLayoutOff F H O η rank p₀ z := hp.comp_isotopy hφ hCO 1
    set X := F.endPoint e false with hX
    have hXn : F.IsNode X := Frame.isNode_endPoint_false e
    have hXη := hXn.prohibited hp.margin.1.le
    by_cases hXH : X ∈ F.held H
    · refine ⟨C, φ, hφ, hCO, fun x f hf hx => ?_⟩
      rcases Finset.mem_insert.1 hf with rfl | hf
      · have hxs : SamePoint x X := hx.resolve_right fun h => hp.not_isPair hXH h.symm
        have hxH := Frame.held_congr hxs hXH
        exact (hpq x hxH).comp_fixed (hp.continuous _)
          (hφ.eventually_eq_self 1 fun hm => hCO hm ((hp.mem_iff x).2 hxH))
      · exact hA x f hf hx
    set D : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun e' => q (F.endPoint e' false).1 (F.endPoint e' false).2) '' (s : Set F.Arc) with hD
    have hDf : D.Finite := s.finite_toSet.image _
    have hDp : ∀ x, ∀ e' ∈ s, F.SameNode x (F.endPoint e' false) → p₀ x.1 x.2 ∈ D :=
      fun x e' he' hx =>
        ⟨e', he', (hq.sameNode_apply_eq hx).symm.trans (hA x e' he' hx).self_of_nhds.symm⟩
    have hout : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {u : Fin k → ℝ → ℝ}
        {r : F.Arc → ℕ}, IsLayoutOff F H O η r f u →
        (∀ e' ∈ s, f (F.endPoint e' false).1 (F.endPoint e' false).2 =
          q (F.endPoint e' false).1 (F.endPoint e' false).2) → f X.1 X.2 ∈ Oᶜ \ D := by
      refine fun {f} _ _ hf hfe => ⟨fun h => hXH ((hf.mem_iff X).1 h), ?_⟩
      rintro ⟨e', he', h⟩
      exact hold e' he' (hf.unique X _ hXη (h.symm.trans (hfe e' he').symm))
    obtain ⟨C₁, φ₁, hφ₁, hC₁, hmove⟩ := CompactFamily.exists_isIsotopy_carry_of_isPreconnected
      (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hO.isOpen_compl hOc
      hDf (hout hp₀ fun e' he' => (hA _ e' he' (Frame.SameNode.refl _)).self_of_nhds)
      (hout hq fun _ _ => rfl)
    have hC₁O : C₁ ⊆ Oᶜ := fun v hv => (hC₁ hv).1
    set p₁ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ₁ 1 (p₀ i t)
    have hp₁ : IsLayoutOff F H O η rank p₁ z := hp₀.comp_isotopy hφ₁ hC₁O 1
    have hOD : Oᶜ \ D ∈ 𝓝 (p₁ X.1 X.2) := by
      show Oᶜ \ D ∈ 𝓝 (φ₁ 1 (p₀ X.1 X.2))
      rw [hmove]
      exact (hO.isOpen_compl.sdiff hDf.isClosed).mem_nhds (hout hq fun _ _ => rfl)
    obtain ⟨C₂, φ₂, hφ₂, hC₂, hXA, hYA⟩ : ∃ (C₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (φ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C₂ φ₂ ∧ C₂ ⊆ Oᶜ \ D ∧ Agree (fun i t => φ₂ 1 (p₁ i t)) q X ∧
          ∀ y, F.IsPair X y → Agree (fun i t => φ₂ 1 (p₁ i t)) q y := by
      by_cases hpair : ∃ y, F.IsPair X y
      · obtain ⟨y, hy⟩ := hpair
        obtain ⟨C₂, φ₂, hφ₂, hC₂, ha, hb⟩ := exists_crossMatch (hp₁.contDiff X.1)
          (hp₁.contDiff y.1) (hq.contDiff X.1) (hq.contDiff y.1)
          (hp₁.sameNode_apply_eq (Or.inr hy)) (hq.sameNode_apply_eq (Or.inr hy)) hmove
          (hp₁.toIsProjection.pair_sign hq.toIsProjection hy) hOD
        exact ⟨C₂, φ₂, hφ₂, hC₂, ha, fun y' hy' =>
          Agree.congr (hp₁.toIsProjection.comp_isotopy hφ₂ 1) hq.toIsProjection (hy'.unique hy) hb⟩
      · obtain ⟨C₂, φ₂, hφ₂, hC₂, ha⟩ := exists_curveMatch (hp₁.contDiff X.1) (hq.contDiff X.1)
          hmove (hp₁.immersed X hXη) (hq.immersed X hXη) hOD
        exact ⟨C₂, φ₂, hφ₂, hC₂, ha, fun y' hy' => absurd ⟨y', hy'⟩ hpair⟩
    refine ⟨_, _, hφ₂.comp (hφ₁.comp hφ),
      union_subset (fun v hv => (hC₂ hv).1) (union_subset hC₁O hCO), fun x f hf hx => ?_⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rcases hx with hx | hx
      · exact Agree.congr (hp₁.toIsProjection.comp_isotopy hφ₂ 1) hq.toIsProjection hx hXA
      · exact hYA x hx.symm
    · have hxD := hDp x f hf hx
      have h1 : ∀ᶠ v in 𝓝 (p₀ x.1 x.2), φ₁ 1 v = v :=
        hφ₁.eventually_eq_self 1 fun h => (hC₁ h).2 hxD
      refine ((hA x f hf hx).comp_fixed (hp₀.continuous _) h1).comp_fixed (hp₁.continuous _) ?_
      show ∀ᶠ v in 𝓝 (φ₁ 1 (p₀ x.1 x.2)), φ₂ 1 v = v
      rw [h1.self_of_nhds]
      exact hφ₂.eventually_eq_self 1 fun h => (hC₂ h).2 hxD

end IsLayoutOff

end Diagram.Layout
