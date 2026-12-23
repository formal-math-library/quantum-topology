/-
Clean rims and what crosses them.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.TwinExtensions

/-!
# Clean rims

Two links with the same points near a point run in one direction there.  So a circle that one link
crosses cleanly is crossed cleanly by every link with the same points off a compact set inside.
A diagram drawn on a link that crosses the rim of a disc cleanly has in the disc only points of
its segments in the disc.

## Main results

* `FloerLinks.EventValues.deriv_eq_smul_of_eventually_mem`: one direction.
* `FloerLinks.EventValues.hasCleanRim_congr`: **clean rims are kept outside**.
* `FloerLinks.EventValues.inter_subset_discSupport`: the points of the diagram in the disc.
-/

noncomputable section

open FoamCat Set Filter GlFoam
open scoped Manifold Topology Real

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A curve of a link that stays near a point among the points of another link runs there in the
direction of that one. -/
theorem deriv_eq_smul_of_eventually_mem {i : Fin n} {j : Fin m} {s u : ℝ}
    (hsu : L j u = K i s) (hmem : ∀ᶠ t in 𝓝 u, L j t ∈ K.carrier) :
    ∃ a : ℝ, a ≠ 0 ∧ deriv (L j) u = a • deriv (K i) s := by
  classical
  have hK := K.deriv_ne_zero i s
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, φ (deriv (K i) s) = 1 :=
    SeparatingDual.exists_eq_one hK
  -- the parameter is a function of the point
  have hKd : HasStrictDerivAt (fun σ => φ (K i σ)) 1 s := by
    have := ((K.contDiff i).contDiffAt.hasStrictDerivAt (x := s) (by decide))
    simpa [hφ, Function.comp_def] using φ.hasStrictFDerivAt.comp_hasStrictDerivAt s this
  obtain ⟨W, hW, hleft⟩ : ∃ W ∈ 𝓝 s, ∀ σ ∈ W,
      (hKd.hasStrictFDerivAt_equiv one_ne_zero).localInverse _ _ _ (φ (K i σ)) = σ :=
    ⟨_, (hKd.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse, fun σ h => h⟩
  set τ := (hKd.hasStrictFDerivAt_equiv one_ne_zero).localInverse
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hW
  set ε := min ε₀ π with hεdef
  have hε : 0 < ε := lt_min hε₀ Real.pi_pos
  -- the other points keep away
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ l ∈ {l | l ≠ i}, K l '' Icc 0 (2 * π)) ∪ K i '' Icc (s + ε) (s + 2 * π - ε)
  have hC : IsClosed C := IsClosed.union
    ((toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_Icc.image (K.contDiff l).continuous).isClosed)
    (isCompact_Icc.image (K.contDiff i).continuous).isClosed
  have hper : ∀ l σ a, ∃ σ' ∈ Ico a (a + 2 * π), K l σ' = K l σ := fun l σ a =>
    ⟨toIcoMod Real.two_pi_pos a σ, toIcoMod_mem_Ico Real.two_pi_pos a σ,
      (K.periodic l).sub_zsmul_eq (x := σ) (toIcoDiv Real.two_pi_pos a σ)⟩
  have hout : K i s ∉ C := by
    rintro (h | ⟨σ, hσ, he⟩)
    · obtain ⟨l, hl, σ, -, he⟩ := mem_iUnion₂.1 h
      exact hl (K.injective he).1
    · obtain ⟨-, z, hz⟩ := K.injective he
      have h0 : (0 : ℝ) < z := by nlinarith [hσ.1, Real.pi_pos]
      have h1 : (z : ℝ) < 1 := by nlinarith [hσ.2, Real.pi_pos]
      norm_cast at h0 h1
      omega
  have hnear : ∀ x ∈ K.carrier, x ∉ C → ∃ σ ∈ W, K i σ = x := by
    intro x hx hxC
    obtain ⟨l, σ, rfl⟩ := mem_iUnion.1 hx
    by_cases hl : l = i
    · subst hl
      obtain ⟨σ', hσ', he⟩ := hper l σ s
      rcases lt_or_ge σ' (s + ε) with h | h
      · exact ⟨σ', hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hσ'.1, min_le_left ε₀ π]), he⟩
      · rcases le_or_gt σ' (s + 2 * π - ε) with h' | h'
        · exact (hxC (Or.inr ⟨σ', ⟨h, h'⟩, he⟩)).elim
        · refine ⟨σ' - 2 * π, hball ?_, by rw [(K.periodic l).sub_eq, he]⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hσ'.2, min_le_left ε₀ π]
    · obtain ⟨σ', hσ', he⟩ := hper l σ 0
      exact (hxC (Or.inl (mem_iUnion₂.2 ⟨l, hl, σ', ⟨hσ'.1, by linarith [hσ'.2]⟩, he⟩))).elim
  -- so the curve is the other after a change of parameter
  have hCu : ∀ᶠ t in 𝓝 u, L j t ∉ C := (L.contDiff j).continuous.continuousAt.preimage_mem_nhds
    (hC.isOpen_compl.mem_nhds (show L j u ∈ Cᶜ from hsu ▸ hout))
  have heq : L j =ᶠ[𝓝 u] fun t => K i (τ (φ (L j t))) := by
    filter_upwards [hmem, hCu] with t ht htC
    obtain ⟨σ, hσ, he⟩ := hnear _ ht htC
    rw [← he, hleft σ hσ]
  have hs : τ (φ (K i s)) = s := hleft s (hball (Metric.mem_ball_self hε₀))
  obtain ⟨b, hb⟩ : ∃ b, HasDerivAt (fun t => τ (φ (L j t))) b u := by
    have h1 : HasStrictDerivAt (τ) (1 : ℝ)⁻¹ (φ (K i s)) :=
      hKd.to_localInverse one_ne_zero
    rw [← hsu] at h1
    exact ⟨_, h1.hasDerivAt.comp u (φ.hasFDerivAt.comp_hasDerivAt u
      ((L.contDiff j).differentiable (by decide)).differentiableAt.hasDerivAt)⟩
  have hd : HasDerivAt (fun t => K i (τ (φ (L j t)))) (b • deriv (K i) s) u := by
    have h2 : HasDerivAt (K i) (deriv (K i) s) (τ (φ (L j u))) := by
      rw [hsu, hs]
      exact ((K.contDiff i).differentiable (by decide)).differentiableAt.hasDerivAt
    exact h2.scomp u hb
  have e : deriv (L j) u = b • deriv (K i) s := (hd.congr_of_eventuallyEq heq).deriv
  refine ⟨b, fun h => L.deriv_ne_zero j u ?_, e⟩
  rw [e, h, zero_smul]

/-- **A circle crossed cleanly by a link is crossed cleanly by every link with the same points off
a compact set inside it.** -/
theorem hasCleanRim_congr {V : Set (ℝ × ℝ)} (hV : IsClosed V) {c : ℝ × ℝ} {r : ℝ}
    (hVc : V ⊆ Canon.openRoundDisc c r)
    (hout : ∀ x, planeProj x ∉ V → (x ∈ L.carrier ↔ x ∈ K.carrier))
    (h : K.toPeriodOne.HasCleanRim c r) : L.toPeriodOne.HasCleanRim c r := by
  have hproj : Continuous planeProj := by unfold planeProj; fun_prop
  have hnot : ∀ {i s}, L.toPeriodOne.sqDist c i s = r ^ 2 →
      planeProj (L i (2 * π * s)) ∉ V := fun {i s} hs hV' => (hVc hV').ne hs
  have hmem : ∀ {i : Fin m} {s : ℝ}, planeProj (L i s) ∉ V →
      ∃ j s', K j (2 * π * s') = L i s := fun {i s} hs => by
    obtain ⟨j, σ, he⟩ := mem_iUnion.1 ((hout _ hs).1 (mem_iUnion.2 ⟨i, s, rfl⟩))
    exact ⟨j, σ / (2 * π), by rw [mul_div_cancel₀ _ (by positivity)]; exact he⟩
  intro i s hs
  obtain ⟨j, s', he⟩ := hmem (hnot hs)
  have hshadow : K.toPeriodOne.shadow j s' = L.toPeriodOne.shadow i s :=
    Prod.ext (congrArg (fun x => x 0) he) (congrArg (fun x => x 1) he)
  obtain ⟨hrad, hcross⟩ := h j s' (by rw [← hs]; unfold Canon.Link.sqDist; rw [hshadow])
  refine ⟨fun h0 => hrad ?_, fun j₁ t₁ ht => ?_⟩
  · obtain ⟨a, ha, hd⟩ := deriv_eq_smul_of_eventually_mem (L := L) (K := K)
      (j := i) (u := 2 * π * s) he.symm
      (Filter.mem_of_superset ((hproj.comp (L.contDiff i).continuous).continuousAt.preimage_mem_nhds
        (hV.isOpen_compl.mem_nhds (hnot hs))) fun t ht =>
          (hout _ ht).1 (mem_iUnion.2 ⟨i, t, rfl⟩))
    have key : ∀ {l : ℕ} (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
        (a : Fin l) (t : ℝ), deriv (M.toPeriodOne.shadow a) t =
          (2 * π * deriv (M a) (2 * π * t) 0, 2 * π * deriv (M a) (2 * π * t) 1) := by
      intro l M a t
      have hM := ((M.contDiff a).differentiable (by decide)).differentiableAt.hasDerivAt
        (x := 2 * π * t)
      have hc := hM.scomp t (by simpa using (hasDerivAt_id t).const_mul (2 * π))
      have hk := fun k : Fin 3 =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hc
      show deriv (fun t => (M a (2 * π * t) 0, M a (2 * π * t) 1)) t = _
      simpa [Function.comp_def] using ((hk 0).prodMk (hk 1)).deriv
    have hi := key L i s
    have hj := key K j s'
    rw [hd] at hi
    unfold Canon.Link.radialSpeed at h0 ⊢
    rw [hi, ← hshadow] at h0
    rw [hj]
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    refine mul_left_cancel₀ ha (Eq.trans ?_ (mul_zero a).symm)
    exact Eq.trans (by ring) h0
  · have hnot₁ : planeProj (L j₁ (2 * π * t₁)) ∉ V := fun hV' =>
      hnot hs (show L.toPeriodOne.shadow i s ∈ V from ht ▸ hV')
    obtain ⟨j₂, t₂, he₂⟩ := hmem hnot₁
    have := hcross j₂ t₂ (hshadow.trans (ht.trans
      (Prod.ext (congrArg (fun x => x 0) he₂.symm) (congrArg (fun x => x 1) he₂.symm))))
    exact he.symm.trans (this.trans he₂)

/-- **The points in the disc of a diagram drawn on a link that crosses the rim cleanly are on its
segments in the disc.** -/
theorem inter_subset_discSupport {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D K h)
    {o : ℝ × ℝ} {ρ : ℝ} {l : ℕ} (hfit : FitsDisc D (Canon.roundDisc o ρ) l) {c : ℝ × ℝ} {r : ℝ}
    (hr : r ≠ 0) (himg : h '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : K.toPeriodOne.HasCleanRim c r) :
    diagramSupport D ∩ Canon.roundDisc o ρ ⊆ discSupport D (Canon.roundDisc o ρ) := by
  set U := Canon.roundDisc o ρ
  have hin : diagramSupport D ∩ interior U ⊆ discSupport D U := by
    rintro q ⟨hq, hqi⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hq
    rcases hfit.2.1 e with h' | h'
    · exact mem_iUnion₂.2 ⟨(D.tail e, D.head e), ⟨e, h', rfl⟩, he⟩
    · exact absurd (show q ∈ segment ℝ (D.tail e) (D.head e) ∩ interior U from ⟨he, hqi⟩)
        (h' ▸ notMem_empty q)
  rintro q ⟨hq, hqU⟩
  by_cases hqi : q ∈ interior U
  · exact hin ⟨hq, hqi⟩
  have hclosed : IsClosed (discSupport D U) := by
    refine (((Set.finite_range fun e => (D.tail e, D.head e)).subset ?_).isClosed_biUnion
      fun x _ => ?_)
    · rintro _ ⟨e, -, rfl⟩
      exact ⟨e, rfl⟩
    · rw [← convexHull_pair]
      exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  refine hclosed.closure_subset (closure_mono hin ?_)
  have hint : h '' interior U = Canon.openRoundDisc c r := by
    rw [h.image_interior, himg]
    exact LocalMaps.interior_roundDisc_eq hr
  obtain ⟨p, hp, hpq⟩ : h q ∈ planeProj '' K.carrier :=
    Placement.image_support hd ▸ mem_image_of_mem _ hq
  obtain ⟨i, σ, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨s, rfl⟩ : ∃ s, 2 * π * s = σ := ⟨σ / (2 * π), mul_div_cancel₀ _ (by positivity)⟩
  -- the link passes into the open disc
  have hsq : K.toPeriodOne.sqDist c i s = r ^ 2 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => hqi ?_)
    · exact (show planeProj (K i (2 * π * s)) ∈ Canon.roundDisc c r from
        himg ▸ hpq ▸ mem_image_of_mem _ hqU)
    · exact (h.injective.mem_set_image).1 (hint ▸ hpq ▸ hlt)
  have hder := (K.toPeriodOne.hasDerivAt_sqDist_self c i s).deriv
  have hfreq : ∃ᶠ t in 𝓝 s, K.toPeriodOne.sqDist c i t < r ^ 2 := by
    intro hnot
    have hmin : IsLocalMin (K.toPeriodOne.sqDist c i) s :=
      hnot.mono fun t ht => hsq.trans_le (not_lt.1 ht)
    exact (hclean i s hsq).1 (by simpa [hder] using hmin.deriv_eq_zero)
  have hcl : h q ∈ closure (h '' (diagramSupport D ∩ interior U)) := by
    rw [← hpq]
    have hcont : Continuous fun t => planeProj (K i (2 * π * t)) :=
      (by unfold planeProj; fun_prop : Continuous planeProj).comp
        ((K.contDiff i).continuous.comp (continuous_const_mul _))
    refine mem_closure_iff_frequently.2 ((hcont.tendsto s).frequently (hfreq.mono fun t ht => ?_))
    rw [image_inter h.injective, hint, Placement.image_support hd]
    exact ⟨⟨_, mem_iUnion.2 ⟨i, _, rfl⟩, rfl⟩, ht⟩
  rw [← h.image_closure] at hcl
  exact h.injective.mem_set_image.1 hcl

end FloerLinks.EventValues

end
