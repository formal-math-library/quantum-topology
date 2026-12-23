/-
Pushing a surface off its boundary, with marked points fixed.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Disc
import Canon.Lemmas.Export.Skein.BoundaryPush.Ends
import Canon.Lemmas.Export.Skein.BoundaryPush.Local

/-!
# Pushing a surface off its boundary

A compact surface with finitely many marked points on its boundary is pushed into its interior by
an isotopy that fixes the marked points and opens the directions there.  It is made of pushes in
single charts.  The maps are not smooth at the marked points, but they carry smooth families of
curves to smooth families of curves.

## Main definitions

* `Export.BoundaryPush.IsPush M T P`: the isotopy `P` pushes the points of `T` off the boundary.

## Main results

* `Export.BoundaryPush.exists_isPush`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

open Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M T : Set S} {P : ℝ → S → S}

/-- The maps `P s`, `0 ≤ s ≤ 1`, fix the points of `M` and push the other points of `T` off the
boundary. -/
structure IsPush (M T : Set S) (P : ℝ → S → S) : Prop where
  zero : ∀ x, P 0 x = x
  continuous : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (P s)
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (P s)
  eq_self : ∀ s, ∀ x ∈ M, P s x = x
  eq_or_isInteriorPoint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, P s x = x ∨ (𝓡∂ 2).IsInteriorPoint (P s x)
  isInteriorPoint : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ T, x ∉ M → (𝓡∂ 2).IsInteriorPoint (P s x)
  range_subset : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : closedBall (0 : ℂ) 1 → S, Continuous e →
    Function.Injective e → e '' {z | ‖(z : ℂ)‖ = 1} ⊆ range (P s) → range e ⊆ range (P s)
  family : ∀ {l p q} {G : ℝ → ℝ → S}, IsCurveFamily M l p q G → ∀ {τ : ℝ → ℝ}, ContDiff ℝ ∞ τ →
    (∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1) →
      IsCurveFamily M l p q fun s t => P (τ s) (G s t)
  outward : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ M,
    ∃ N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ u v, ¬SameRay ℝ u v → ¬SameRay ℝ (N u) (N v)) ∧ (∀ u, u 0 ≤ N u 0) ∧
      (0 < s → p ∈ T → ∀ u, u ≠ 0 → 0 ≤ u 0 → 0 < N u 0) ∧
      ∀ c c' : MarkedCurve (𝓡∂ 2) S M, c.loop = false → c'.loop = false →
        (∀ t, c'.toFun t = P s (c.toFun t)) → ∀ t, t = 0 ∨ t = 1 → c.toFun t = p →
          (c'.outward t : EuclideanSpace ℝ (Fin 2)) = N (c.outward t)

/-- The map at rest. -/
theorem isPush_id : IsPush M ∅ fun _ => id where
  zero _ := rfl
  continuous _ _ := continuous_id
  injective _ _ := Function.injective_id
  eq_self _ _ _ := rfl
  eq_or_isInteriorPoint _ _ _ := Or.inl rfl
  isInteriorPoint _ _ _ hx := hx.elim
  range_subset _ _ _ _ _ _ := by simp
  family hG _ _ _ := hG
  outward _ _ _ _ := ⟨id, fun _ _ h => h, fun _ => le_rfl, fun _ h => h.elim,
    fun c c' hc hc' h t _ _ => by
      have : c' = c := Subtype.ext (Prod.ext (hc'.trans hc.symm) (funext h))
      rw [this]
      rfl⟩

theorem IsPush.mono (h : IsPush M T P) {T' : Set S} (hT : T' ⊆ T) : IsPush M T' P :=
  { h with
    isInteriorPoint := fun s hs x hx => h.isInteriorPoint s hs x (hT hx)
    outward := fun s hs p hp => by
      obtain ⟨N, h1, h2, h3, h4⟩ := h.outward s hs p hp
      exact ⟨N, h1, h2, fun h0 hpT => h3 h0 (hT hpT), h4⟩ }

/-- A curve as a family at rest. -/
theorem isCurveFamily_const (c : MarkedCurve (𝓡∂ 2) S M) :
    IsCurveFamily M c.loop (c.toFun 0) (c.toFun 1) fun _ => c.toFun where
  contMDiffOn := c.2.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2
  periodic _ _ := c.2.1
  immersed _ _ := c.2.2.2.2.1
  notMem _ _ := c.2.2.2.2.2.2
  ends hl := ⟨(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The pushed curve. -/
theorem IsPush.exists_curve (h : IsPush M T P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (c : MarkedCurve (𝓡∂ 2) S M) : ∃ c' : MarkedCurve (𝓡∂ 2) S M, c'.loop = c.loop ∧
      ∀ t, c'.toFun t = P s (c.toFun t) := by
  have hG := h.family (isCurveFamily_const c) (τ := fun _ => s) contDiff_const fun _ _ => hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨⟨(c.loop, fun t => P s (c.toFun t)), hG.periodic 0 h0, fun hl t => ?_, ?_,
    hG.immersed 0 h0, fun hl => ?_, hG.notMem 0 h0⟩, rfl, fun _ => rfl⟩
  · exact congrArg (P s) (c.2.2.1 hl t)
  · exact hG.contMDiffOn.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨h0, ht⟩
  · obtain ⟨hp, hq, he⟩ := hG.ends hl
    show P s (c.toFun 0) ∈ M ∧ P s (c.toFun 1) ∈ M
    rw [(he 0 h0).1, (he 0 h0).2]
    exact ⟨hp, hq⟩

/-- Two pushes one after the other. -/
theorem IsPush.comp [T2Space S] [CompactSpace S] (h : IsPush M T P) {T' : Set S}
    {P' : ℝ → S → S} (h' : IsPush M T' P') : IsPush M (T ∪ T') fun s x => P' s (P s x) where
  zero x := by rw [h.zero, h'.zero]
  continuous s hs := (h'.continuous s hs).comp (h.continuous s hs)
  injective s hs := (h'.injective s hs).comp (h.injective s hs)
  eq_self s x hx := by rw [h.eq_self s x hx, h'.eq_self s x hx]
  eq_or_isInteriorPoint s hs x := by
    rcases h'.eq_or_isInteriorPoint s hs (P s x) with e | e
    · rw [e]
      exact h.eq_or_isInteriorPoint s hs x
    · exact Or.inr e
  isInteriorPoint s hs x hx hxM := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    rcases h'.eq_or_isInteriorPoint s hs' (P s x) with e | e
    · rcases h.eq_or_isInteriorPoint s hs' x with e' | e'
      · rw [e'] at e ⊢
        rcases hx with hx | hx
        · rw [e, ← e']
          exact h.isInteriorPoint s hs x hx hxM
        · exact h'.isInteriorPoint s hs x hx hxM
      · rwa [e]
    · exact e
  range_subset s hs e he hi hc := by
    have hc1 : e '' {z | ‖(z : ℂ)‖ = 1} ⊆ range (P' s) :=
      hc.trans (range_subset_iff.2 fun x => ⟨P s x, rfl⟩)
    have hr := h'.range_subset s hs e he hi hc1
    have hemb : Topology.IsClosedEmbedding (P' s) :=
      (h'.continuous s hs).isClosedEmbedding (h'.injective s hs)
    choose f hf using fun z => hr ⟨z, rfl⟩
    have hfc : Continuous f := hemb.isInducing.continuous_iff.2 (by
      rwa [show P' s ∘ f = e from funext hf])
    have hfi : Function.Injective f := fun z w hzw => hi (by rw [← hf, ← hf, hzw])
    have h1 : range f ⊆ range (P s) := h.range_subset s hs f hfc hfi (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx⟩ := hc ⟨z, hz, rfl⟩
      exact ⟨x, h'.injective s hs (hx.trans (hf z).symm)⟩)
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := h1 ⟨z, rfl⟩
    exact ⟨x, (congrArg (P' s) hx).trans (hf z)⟩
  family hG _ hτ hτI := h'.family (h.family hG hτ hτI) hτ hτI
  outward s hs p hp := by
    obtain ⟨N, h1, h2, h3, h4⟩ := h.outward s hs p hp
    obtain ⟨N', h1', h2', h3', h4'⟩ := h'.outward s hs p hp
    refine ⟨N' ∘ N, fun u v huv => h1' _ _ (h1 _ _ huv), fun u => (h2 u).trans (h2' _),
      fun h0 hpT u hu hu0 => ?_, fun c c' hc hc' he t ht hct => ?_⟩
    · rcases hpT with hpT | hpT
      · exact (h3 h0 hpT u hu hu0).trans_le (h2' _)
      · refine h3' h0 hpT _ (fun hN => ?_) (hu0.trans (h2 u))
        exact h1 u (-u) (fun hr => hu (eq_zero_of_sameRay_self_neg hr))
          (by rw [hN]; exact SameRay.zero_left _)
    · obtain ⟨c₁, hl₁, he₁⟩ := h.exists_curve hs c
      rw [h4' c₁ c' (hl₁.trans hc) hc' (fun t => by rw [he, he₁]) t ht
        (by rw [he₁, hct, h.eq_self s p hp]), h4 c c₁ hc (hl₁.trans hc) he₁ t ht hct]
      rfl

/-- **The push in a chart.** -/
theorem IsProfile.isPush [T2Space S] {b : S} {K : Set (EuclideanSpace ℝ (Fin 2))}
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsProfile M b K χ)
    (hκ : b ∈ M → ∃ κ, 0 < κ ∧ ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ 2) b b),
      χ y = κ * ‖y - extChartAt (𝓡∂ 2) b b‖)
    (hT : ∀ x ∈ T, x ∉ M → x ∈ (extChartAt (𝓡∂ 2) b).source ∧ 0 < χ (extChartAt (𝓡∂ 2) b x))
    (hTM : ∀ x ∈ T, x ∈ M → x = b) : IsPush M T (push b χ) where
  zero _ := push_zero
  continuous _ hs := h.continuous_push hs
  injective _ hs := h.injective_push hs
  eq_self _ _ hx := h.push_eq_self hx
  eq_or_isInteriorPoint _ hs x := h.push_eq_or_isInteriorPoint hs x
  isInteriorPoint _ hs x hx hxM := h.isInteriorPoint_push_of_pos hs (hT x hx hxM).1 (hT x hx hxM).2
  range_subset _ hs _ he hi hc := h.range_subset hs he hi hc
  family hG _ hτ hτI := hG.push h hτ hτI
  outward s hs p hp := by
    have hlift : ∀ κ : ℝ, 0 ≤ κ → ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ≤ lift κ u 0 := by
      intro κ hκ u
      rw [lift_apply_zero]
      exact le_add_of_nonneg_right (mul_nonneg hκ (norm_nonneg u))
    by_cases hpT : p ∈ T
    · obtain rfl := hTM p hpT hp
      obtain ⟨κ, hκ0, hκ⟩ := hκ hp
      have h0 : 0 ≤ s * κ := mul_nonneg hs.1 hκ0.le
      have h1 : s * κ ≤ 1 / 2 := (mul_le_of_le_one_left hκ0.le hs.2).trans (h.slope_le hκ)
      exact ⟨lift (s * κ), fun u v => not_sameRay_lift h0 h1, hlift _ h0,
        fun hs0 _ u hu hu0 => lift_apply_zero_pos (mul_pos hs0 hκ0) hu hu0,
        fun c c' hc hc' he t ht hct => h.outward_push_of_eq hs hκ hc hc' he ht hct⟩
    · obtain ⟨κ, h0, h1, hκ⟩ := h.exists_outward_push hs hp
      exact ⟨lift κ, fun u v => not_sameRay_lift h0 h1, hlift _ h0, fun _ h' => absurd h' hpT, hκ⟩

/-- **A compact surface is pushed off its boundary.** -/
theorem exists_isPush [T2Space S] [CompactSpace S] (hM : M.Finite) :
    ∃ P, IsPush M ((𝓡∂ 2).boundary S) P := by
  have hK : IsCompact ((𝓡∂ 2).boundary S) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  refine hK.induction_on (p := fun T => ∃ P, IsPush M T P) ⟨_, isPush_id⟩
    (fun T T' hT ⟨P, hP⟩ => ⟨P, hP.mono hT⟩) (fun T T' ⟨P, hP⟩ ⟨P', hP'⟩ => ⟨_, hP.comp hP'⟩)
    fun b hb => ?_
  obtain ⟨K, χ, h, hκ, T, hT, hpos⟩ := exists_isProfile hM hb
  refine ⟨T ∩ (M \ {b})ᶜ, mem_nhdsWithin_of_mem_nhds (inter_mem hT
    ((hM.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx => hx.2 rfl)), _,
    h.isPush hκ (fun x hx => hpos x hx.1) fun x hx hxM => by_contra fun hxb => hx.2 ⟨hxM, hxb⟩⟩

end Export.BoundaryPush
