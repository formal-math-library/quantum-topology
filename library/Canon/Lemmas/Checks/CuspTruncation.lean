/-
A cusped hyperbolic manifold is the interior of its truncation.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.PinchedFilling.TruncationManifold

/-!
# Truncated manifolds and their interiors

Cutting off the ends of a cusped hyperbolic 3-manifold along horospherical tori leaves a compact
manifold with boundary whose interior is homeomorphic to the whole manifold (Thurston, 5.8.2).
The horoballs of the tori can be enlarged a little, which gives a collar of each torus, and the
end beyond the torus is squeezed into the collar.

## Main results

* `Checks.exists_lt_one_isHoroballSystem`: the horoballs of a horoball system can be enlarged.
* `Checks.nonempty_homeomorph_interior_truncation`: the manifold is homeomorphic to the interior
  of its truncation.
-/

open Hyperbolic Hyperbolic.CompleteStructure Metric Set Topology

namespace Checks

/-- A point of height at least `c ≤ 1` is raised to height at least one by a way of length at most
`- log c`. -/
theorem exists_raised {c : ℝ} (hc1 : c ≤ 1) {p : UpperHalfSpace} (hp : c ≤ p.t) :
    ∃ q : UpperHalfSpace, q.z = p.z ∧ q.t = max 1 p.t ∧ c * Real.exp (dist p q) ≤ 1 := by
  rcases le_total 1 p.t with h | h
  · exact ⟨p, rfl, (max_eq_right h).symm, by simpa using hc1⟩
  · refine ⟨UpperHalfSpace.mk p.z 1 one_pos, rfl, (max_eq_left h).symm, ?_⟩
    have e : dist p (UpperHalfSpace.mk p.z 1 one_pos) = |Real.log (1 / p.t)| :=
      dist_mk_mk_of_z_eq p.z p.t_pos one_pos
    rw [e, one_div, Real.log_inv, abs_neg, abs_of_nonpos (Real.log_nonpos p.t_pos.le h),
      Real.exp_neg, Real.exp_log p.t_pos, ← div_eq_mul_inv]
    exact (div_le_one p.t_pos).2 hp

/-- **Squeezing ends.** A space with ends `D × [1, ∞)` is homeomorphic to what is left of it when
the ends are cut off above the height `T > 1`. -/
theorem nonempty_homeomorph_compl_image {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    {E : D × Ici (1 : ℝ) → X} (hE : IsClosedEmbedding E)
    (ho : IsOpen (E '' {p | 1 < (p.2 : ℝ)})) {T : ℝ} (hT : 1 < T) :
    Nonempty (X ≃ₜ ↥(E '' {p | T ≤ (p.2 : ℝ)})ᶜ) := by
  have ht0 : ∀ t : Ici (1 : ℝ), 0 < (t : ℝ) := fun t => one_pos.trans_le t.2
  have hT1 : 0 < T - 1 := sub_pos.2 hT
  -- the ray is squeezed below the height `T`
  let φ : Ici (1 : ℝ) → Ici (1 : ℝ) := fun t => ⟨T - (T - 1) / t, by
    have : (T - 1) / t ≤ T - 1 := div_le_self hT1.le t.2
    exact mem_Ici.2 (by linarith)⟩
  let ψ : Ici (1 : ℝ) → Ici (1 : ℝ) := fun s =>
    ⟨max 1 ((T - 1) / (T - s)), mem_Ici.2 (le_max_left _ _)⟩
  have hφT : ∀ t, (φ t : ℝ) < T := fun t => sub_lt_self _ (div_pos hT1 (ht0 t))
  have hψ : ∀ s : Ici (1 : ℝ), (s : ℝ) < T → (ψ s : ℝ) = (T - 1) / (T - s) := fun s hs =>
    max_eq_right ((one_le_div (sub_pos.2 hs)).2 (sub_le_sub_left s.2 T))
  have hψφ : ∀ t, ψ (φ t) = t := fun t => Subtype.ext <| by
    rw [hψ _ (hφT t)]
    show (T - 1) / (T - (T - (T - 1) / t)) = t
    rw [sub_sub_cancel, div_div_cancel₀ hT1.ne']
  have hφψ : ∀ s : Ici (1 : ℝ), (s : ℝ) < T → φ (ψ s) = s := fun s hs => Subtype.ext <| by
    show T - (T - 1) / (ψ s : ℝ) = s
    rw [hψ s hs, div_div_cancel₀ hT1.ne', sub_sub_cancel]
  have hφc : Continuous φ := Continuous.subtype_mk
    (continuous_const.sub (continuous_const.div continuous_subtype_val fun t => (ht0 t).ne')) _
  have hψc : ContinuousOn ψ {s | (s : ℝ) < T} :=
    IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_const.sup (continuousOn_const.div
      (continuous_const.sub continuous_subtype_val).continuousOn fun s hs => (sub_pos.2 hs).ne'))
  have hφ1 : ∀ t : Ici (1 : ℝ), (t : ℝ) = 1 → φ t = t := fun t ht => Subtype.ext <| by
    show T - (T - 1) / (t : ℝ) = t
    rw [ht]
    ring
  have hψ1 : ∀ t : Ici (1 : ℝ), (t : ℝ) = 1 → ψ t = t := fun t ht => by
    conv_lhs => rw [← hφ1 t ht]
    exact hψφ t
  -- the two maps
  let F : X → X := Function.extend E (fun p => E (p.1, φ p.2)) id
  let G : X → X := Function.extend E (fun p => E (p.1, ψ p.2)) id
  have hF : ∀ p, F (E p) = E (p.1, φ p.2) := fun p => hE.injective.extend_apply _ _ p
  have hG : ∀ p, G (E p) = E (p.1, ψ p.2) := fun p => hE.injective.extend_apply _ _ p
  have hF' : ∀ x, (¬ ∃ p, E p = x) → F x = x := fun x hx => Function.extend_apply' _ _ _ hx
  have hG' : ∀ x, (¬ ∃ p, E p = x) → G x = x := fun x hx => Function.extend_apply' _ _ _ hx
  set A := (E '' {p | 1 < (p.2 : ℝ)})ᶜ
  have hA : IsClosed A := ho.isClosed_compl
  have hA1 : ∀ p, E p ∈ A → (p.2 : ℝ) = 1 := fun p hp =>
    (not_lt.1 fun h => hp ⟨p, h, rfl⟩).antisymm p.2.2
  have hFA : EqOn F id A := fun x hx => by
    by_cases h : ∃ p, E p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hF, hφ1 p.2 (hA1 p hx)]
      rfl
    · exact hF' x h
  have hGA : EqOn G id A := fun x hx => by
    by_cases h : ∃ p, E p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hG, hψ1 p.2 (hA1 p hx)]
      rfl
    · exact hG' x h
  have hcover : ∀ x, x ∈ A ∨ x ∈ range E := fun x => by
    by_cases h : x ∈ A
    · exact .inl h
    · obtain ⟨p, -, hp⟩ := not_notMem.1 h
      exact .inr ⟨p, hp⟩
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := A ∪ range E) hcover]
    refine (continuousOn_id.congr hFA).union_of_isClosed ?_ hA hE.isClosed_range
    rintro _ ⟨p, rfl⟩
    rw [ContinuousWithinAt, ← hE.isInducing.map_nhds_eq, Filter.tendsto_map'_iff]
    refine (((hE.continuous.comp (continuous_fst.prodMk (hφc.comp continuous_snd))).tendsto p).congr
      fun q => (hF q).symm).trans ?_
    rw [hF]
    exact le_rfl
  have hU : ∀ {p}, E p ∈ (E '' {p | T ≤ (p.2 : ℝ)})ᶜ ↔ (p.2 : ℝ) < T := fun {p} =>
    ⟨fun h => not_le.1 fun h' => h ⟨p, h', rfl⟩, fun h ⟨q, hq, hqp⟩ =>
      not_le.2 h (hE.injective hqp ▸ hq)⟩
  have hGc : ContinuousOn G (E '' {p | T ≤ (p.2 : ℝ)})ᶜ := by
    intro x hx
    have hsplit : (E '' {p | T ≤ (p.2 : ℝ)})ᶜ ⊆ A ∪ E '' {p | (p.2 : ℝ) < T} := fun y hy =>
      (hcover y).imp id fun ⟨p, hp⟩ => ⟨p, hU.1 (hp ▸ hy), hp⟩
    refine ContinuousWithinAt.mono ?_ hsplit
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : x ∈ A
      · exact continuousWithinAt_id.congr (fun y hy => hGA hy) (hGA h)
      · exact continuousWithinAt_of_notMem_closure (hA.closure_eq.symm ▸ h)
    · by_cases h : x ∈ range E
      · obtain ⟨p, rfl⟩ := h
        rw [ContinuousWithinAt, ← hE.isEmbedding.map_nhdsWithin_eq, Filter.tendsto_map'_iff, hG]
        refine Filter.Tendsto.congr (fun q => (hG q).symm) ?_
        exact (hE.continuous.tendsto _).comp (((continuous_fst.tendsto p).mono_left
          nhdsWithin_le_nhds).prodMk_nhds ((hψc p.2 (hU.1 hx)).comp
            continuous_snd.continuousWithinAt fun q hq => hq))
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          h (closure_minimal (image_subset_range _ _) hE.isClosed_range h')
  have hFU : ∀ x, F x ∈ (E '' {p | T ≤ (p.2 : ℝ)})ᶜ := fun x => by
    by_cases h : ∃ p, E p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hF]
      exact hU.2 (hφT _)
    · rw [hF' x h]
      exact fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
  have hGF : ∀ x, G (F x) = x := fun x => by
    by_cases h : ∃ p, E p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hF, hG, hψφ]
    · rw [hF' x h, hG' x h]
  have hFG : ∀ x ∈ (E '' {p | T ≤ (p.2 : ℝ)})ᶜ, F (G x) = x := fun x hx => by
    by_cases h : ∃ p, E p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hG, hF, hφψ _ (hU.1 hx)]
    · rw [hG' x h, hF' x h]
  exact ⟨⟨⟨fun x => ⟨F x, hFU x⟩, fun u => G u, hGF, fun u => Subtype.ext (hFG u u.2)⟩,
    hFc.subtype_mk _, hGc.domRestrict⟩⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- **Room around the cusps.** The horoballs of a horoball system can be enlarged a little. -/
theorem exists_lt_one_isHoroballSystem (hg : B.IsHoroballSystem g) :
    ∃ (c : ℝ) (hc : 0 < c), c < 1 ∧ B.IsHoroballSystem fun i => g i * dilationMatrix c hc := by
  have hsep := hg.2.1
  obtain ⟨K, hK, hcov⟩ := hg.2.2
  have h1 := hg.1
  choose a b hab hm hl using h1
  let P : Fin k → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun i => Subgroup.closure
    {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  let E : Fin k → ℝ → Set UpperHalfSpace := fun i s =>
    {p | ‖p.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ p.t ∈ Icc s 2}
  have hE : ∀ i {s}, 0 < s → IsCompact (E i s) := fun i s hs =>
    isCompact_setOf_norm_z_le_and_t_mem_Icc _ hs 2
  -- an element that does not belong to a cusp keeps the horoballs apart
  have hbound : ∀ i j, ∀ γ ∈ S.Γ, ¬ (i = j ∧ γ ∈ P i) →
      ∃ M < (1 : ℝ), ∀ p ∈ E i 1, ((g j)⁻¹ • γ (g i • p)).t ≤ M := by
    intro i j γ hγ hbad
    have hcont : Continuous fun p : UpperHalfSpace => ((g j)⁻¹ • γ (g i • p)).t :=
      (continuous_snd.comp UpperHalfSpace.continuous_coords).comp
        ((moebius (g j)⁻¹).continuous.comp (γ.continuous.comp (moebius (g i)).continuous))
    obtain ⟨p₀, hp₀, hmax⟩ := (hE i one_pos).exists_isMaxOn
      ⟨UpperHalfSpace.mk 0 1 one_pos, by simp [E]; positivity⟩ hcont.continuousOn
    exact ⟨_, not_le.1 fun h => hbad (hsep i j γ hγ ⟨γ (g i • p₀), ⟨_, ⟨p₀, hp₀.2.1, rfl⟩, rfl⟩,
      ⟨(g j)⁻¹ • γ (g i • p₀), h, smul_inv_smul _ _⟩⟩), fun p hp => hmax hp⟩
  -- finitely many elements matter
  obtain ⟨r, hr⟩ := (isCompact_iUnion fun i => (hE i one_half_pos).image
    (moebius (g i)).continuous).isBounded.subset_closedBall (UpperHalfSpace.mk 0 1 one_pos)
  have hfin := S.properlyDiscontinuous (UpperHalfSpace.mk 0 1 one_pos) r
  have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ γ ∈ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧
      (γ '' closedBall (UpperHalfSpace.mk 0 1 one_pos) r ∩
        closedBall (UpperHalfSpace.mk 0 1 one_pos) r).Nonempty}, ∀ i j, ¬ (i = j ∧ γ ∈ P i) →
      ∀ p ∈ E i 1, ((g j)⁻¹ • γ (g i • p)).t < c * c := by
    rw [Filter.eventually_all_finite hfin]
    intro γ hγ
    simp only [Filter.eventually_all]
    intro i j hbad
    obtain ⟨M, hM, h⟩ := hbound i j γ hγ.1 hbad
    have ht : Filter.Tendsto (fun c : ℝ => c * c) (𝓝[<] 1) (𝓝 1) :=
      ((continuous_id.mul continuous_id).tendsto' 1 1 (one_mul 1)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (lt_mem_nhds hM)] with c hc p hp
    exact (h p hp).trans_lt hc
  obtain ⟨c, ⟨hc, hc2⟩, hc1⟩ := ((hev.and (nhdsWithin_le_nhds (lt_mem_nhds one_half_lt_one))).and
    self_mem_nhdsWithin).exists
  have hc0 : 0 < c := one_half_pos.trans hc2
  have hc1' : c < 1 := hc1
  refine ⟨c, hc0, hc1', fun i => ⟨a i / (c : ℝ), b i / (c : ℝ), linearIndependent_pair_div (hab i)
    hc0.ne', apply_mul_dilationMatrix_smul (hm i) _ _, apply_mul_dilationMatrix_smul (hl i) _ _⟩,
    fun i j γ hγ hne => ?_,
    S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab hm hl hK hcov (fun _ => c) _⟩
  rw [closedHoroball_mul_dilationMatrix, closedHoroball_mul_dilationMatrix] at hne
  obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨q, hq, hpq⟩⟩ := hne
  have hpq' : g j • q = γ (g i • p) := hpq
  by_contra hbad
  have hexp : ∀ {x y d : ℝ}, c * Real.exp d ≤ 1 → x ≤ y * Real.exp d → 0 < y → c * x ≤ y := by
    intro x y d hd hx hy
    calc c * x ≤ c * (y * Real.exp d) := by gcongr
      _ = y * (c * Real.exp d) := by ring
      _ ≤ y := mul_le_of_le_one_right hy.le hd
  -- both points are low
  have hp2 : p.t ≤ 2 := by
    by_contra h2
    obtain ⟨q', -, hq't, hd⟩ := exists_raised hc1'.le hq
    set p' := (g i)⁻¹ • γ.symm (g j • q')
    have hp' : γ (g i • p') = g j • q' := by rw [smul_inv_smul, γ.apply_symm_apply]
    have hdist : dist p p' = dist q q' := by
      rw [← dist_smul (g i) p p', ← γ.dist_eq, hp', ← hpq', dist_smul]
    have h3 := hexp hd (hdist ▸ UpperHalfSpace.t_le_mul_exp_dist p p') p'.t_pos
    exact hbad (hsep i j γ hγ ⟨g j • q', ⟨g i • p', ⟨p', show 1 ≤ p'.t by nlinarith, rfl⟩, hp'⟩,
      ⟨q', show 1 ≤ q'.t from hq't ▸ le_max_left _ _, rfl⟩⟩)
  have hq2 : q.t ≤ 2 := by
    by_contra h2
    obtain ⟨p', -, hp't, hd⟩ := exists_raised hc1'.le hp
    set q' := (g j)⁻¹ • γ (g i • p')
    have hq' : g j • q' = γ (g i • p') := smul_inv_smul _ _
    have hdist : dist q q' = dist p p' := by
      rw [← dist_smul (g j) q q', hq', hpq', γ.dist_eq, dist_smul]
    have h3 := hexp hd (hdist ▸ UpperHalfSpace.t_le_mul_exp_dist q q') q'.t_pos
    exact hbad (hsep i j γ hγ ⟨g j • q', ⟨g i • p', ⟨p', show 1 ≤ p'.t from hp't ▸ le_max_left _ _,
      rfl⟩, hq'.symm⟩, ⟨q', show 1 ≤ q'.t by nlinarith, rfl⟩⟩)
  -- both points are moved into a compact set by elements of the cusps
  have hmove : ∀ (i : Fin k) (p : UpperHalfSpace), ∃ μ ∈ S.Γ, μ ∈ P i ∧ ∃ p₀ : UpperHalfSpace,
      μ (g i • p) = g i • p₀ ∧ ‖p₀.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ p₀.t = p.t := by
    intro i p
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hab i) p.z
    refine ⟨_, S.Γ.mul_mem (S.Γ.zpow_mem (B.meridian i).2 (-x))
      (S.Γ.zpow_mem (B.longitude i).2 (-y)),
      mul_mem (zpow_mem (Subgroup.subset_closure (.inl rfl)) _)
        (zpow_mem (Subgroup.subset_closure (.inr rfl)) _),
      _, zpow_mul_zpow_apply_smul (hm i) (hl i) (-x) (-y) p, ?_, rfl⟩
    have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) p).z =
        p.z - (x * a i + y * b i) := by
      change p.z + _ = _
      push_cast
      ring
    rw [e]
    exact hxy
  obtain ⟨μ, hμ, hμP, p₀, hμp, hp₀z, hp₀t⟩ := hmove i p
  obtain ⟨ν, hν, hνP, q₀, hνq, hq₀z, hq₀t⟩ := hmove j q
  have hγ₀ : (ν * γ * μ⁻¹) (g i • p₀) = g j • q₀ := by
    rw [← hμp, ← hνq, hpq']
    show ν (γ (μ.symm (μ _))) = _
    rw [μ.symm_apply_apply]
  have hmem : ∀ {i} {p : UpperHalfSpace}, ‖p.z‖ ≤ ‖a i‖ + ‖b i‖ → c ≤ p.t → p.t ≤ 2 →
      g i • p ∈ closedBall (UpperHalfSpace.mk 0 1 one_pos) r := fun {i p} hz h h' =>
    hr (mem_iUnion.2 ⟨i, p, ⟨hz, hc2.le.trans h, h'⟩, rfl⟩)
  obtain ⟨p₁, hp₁z, hp₁t, hd⟩ := exists_raised hc1'.le (hp₀t.symm ▸ hp : c ≤ p₀.t)
  have hlow := hc (ν * γ * μ⁻¹) ⟨mul_mem (mul_mem hν hγ) (inv_mem hμ), g j • q₀,
    ⟨g i • p₀, hmem hp₀z (hp₀t.symm ▸ hp) (hp₀t.symm ▸ hp2), hγ₀⟩,
    hmem hq₀z (hq₀t.symm ▸ hq) (hq₀t.symm ▸ hq2)⟩ i j (by
      rintro ⟨rfl, h⟩
      refine hbad ⟨rfl, ?_⟩
      have e : γ = ν⁻¹ * (ν * γ * μ⁻¹) * μ := by group
      rw [e]
      exact mul_mem (mul_mem (inv_mem hνP) h) hμP) p₁
    ⟨hp₁z.symm ▸ hp₀z, hp₁t ▸ le_max_left _ _, hp₁t ▸ max_le one_le_two (hp₀t.symm ▸ hp2)⟩
  set q₁ := (g j)⁻¹ • (ν * γ * μ⁻¹) (g i • p₁)
  have hdist : dist q₀ q₁ = dist p₀ p₁ := by
    rw [← dist_smul (g j) q₀ q₁, smul_inv_smul, ← hγ₀, IsometryEquiv.dist_eq, dist_smul]
  have h3 := hexp hd (hdist ▸ UpperHalfSpace.t_le_mul_exp_dist q₀ q₁) q₁.t_pos
  have hq' : c ≤ q₀.t := hq₀t.symm ▸ hq
  nlinarith

/-- **A cusped manifold is the interior of its truncation.** -/
theorem nonempty_homeomorph_interior_truncation (hg : B.IsHoroballSystem g) :
    Nonempty (X ≃ₜ ↥(interior (S.truncation hg))) := by
  obtain ⟨c, hc, hc1, hg'⟩ := exists_lt_one_isHoroballSystem hg
  obtain ⟨chart, hdisj, hlevel⟩ := hg'.exists_charts_forall
  have hT : 1 < c⁻¹ := (one_lt_inv₀ hc).2 hc1
  let E : (Fin k × Circle × Circle) × Ici (1 : ℝ) → X := fun q =>
    (chart q.1.1).E (q.1.2.1, q.1.2.2, q.2)
  have himage : ∀ s : Set ((Fin k × Circle × Circle) × Ici (1 : ℝ)), E '' s =
      ⋃ i, (chart i).E '' {q | ((i, q.1, q.2.1), q.2.2) ∈ s} := fun s => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_iUnion.2 ⟨q.1.1, (q.1.2.1, q.1.2.2, q.2), hq, rfl⟩
    · intro hx
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact ⟨((i, q.1, q.2.1), q.2.2), hq, rfl⟩
  have hE : IsClosedEmbedding E := by
    refine .of_continuous_injective_isClosedMap ?_ (fun q q' h => ?_) ?_
    · have h : Continuous fun q : Fin k × Circle × Circle × Ici (1 : ℝ) => (chart q.1).E q.2 :=
        continuous_prod_of_discrete_left.2 fun i => (chart i).isClosedEmbedding.continuous
      exact h.comp (f := fun q : (Fin k × Circle × Circle) × Ici (1 : ℝ) =>
        (q.1.1, q.1.2.1, q.1.2.2, q.2)) (by fun_prop)
    · obtain ⟨h1, h2⟩ := (FillingData.mk chart hdisj).eq_of_apply_eq h
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext (Prod.ext h1 (Prod.ext h2.1 h2.2.1)) h2.2.2
    · intro s hs
      rw [himage]
      exact isClosed_iUnion_of_finite fun i => (chart i).isClosedEmbedding.isClosedMap _
        (hs.preimage (by fun_prop))
  have ho : IsOpen (E '' {p | 1 < (p.2 : ℝ)}) := by
    rw [himage]
    refine isOpen_iUnion fun i => ?_
    have h := S.proj_image_horoball hlevel i
    exact h ▸ S.proj_isOpenMap _ (isOpen_horoball _)
  have hint : interior (S.truncation hg) = (E '' {p | c⁻¹ ≤ (p.2 : ℝ)})ᶜ := by
    have hcut : ⋃ i, S.horoballNeighbourhood hg i = E '' {p | c⁻¹ < (p.2 : ℝ)} := by
      rw [himage]
      refine iUnion_congr fun i => ?_
      refine Eq.trans ?_ (hlevel i (Ioi c⁻¹)).symm
      refine congrArg (S.proj '' ·) ?_
      have e : {P : UpperHalfSpace | 1 ≤ P.t ∧ P.t ∈ Ioi c⁻¹} = {P | c⁻¹ < P.t} :=
        Set.ext fun P => ⟨fun h => h.2, fun h => ⟨hT.le.trans (le_of_lt h), h⟩⟩
      have h := image_dilationMatrix_smul_setOf_lt c hc c⁻¹
      rw [mul_inv_cancel₀ hc.ne'] at h
      rw [e, horoball, ← h, image_image]
      exact image_congr fun P _ => (mul_smul _ _ P).symm
    have hcl : closure {p : (Fin k × Circle × Circle) × Ici (1 : ℝ) | c⁻¹ < (p.2 : ℝ)} =
        {p | c⁻¹ ≤ (p.2 : ℝ)} := by
      have h := (isOpenMap_snd (X := Fin k × Circle × Circle)
        (Y := Ici (1 : ℝ))).preimage_closure_eq_closure_preimage continuous_snd
        (Ioi (⟨c⁻¹, hT.le⟩ : Ici (1 : ℝ)))
      rw [closure_Ioi'] at h
      · exact h.symm
      · exact ⟨⟨c⁻¹ + 1, by simp; positivity⟩, by simp [← Subtype.coe_lt_coe]⟩
    rw [truncation, hcut, interior_compl, hE.closure_image_eq, hcl]
  rw [hint]
  exact nonempty_homeomorph_compl_image hE ho hT

end Checks
