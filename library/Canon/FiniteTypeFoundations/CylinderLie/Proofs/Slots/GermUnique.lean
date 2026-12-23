/-
Untwisted germs of a congruent tangle are unique up to a homeomorphism of space.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingStep
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermTurns
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermRatio
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineTurn

/-!
# Untwisted germs

The pushed lines die off the lines, so nothing turns along them after an untwisted germ.  For a
tangle congruent to the straight one this singles out the untwisted germs: two of them differ,
near the lines and far away, by a homeomorphism of space supported in the domain, so a filling by
one is a filling by the other.

## Main results

* `FiniteTypeFoundations.Slots.IsUntwisted.of_turns`: a criterion for untwisted germs.
* `FiniteTypeFoundations.Slots.IsFilling.of_isIsotopic`: fillings by germs of isotopic tangles.
-/

open Set Filter Topology Metric TopManifold AlgebraicTopology SingularHomology
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ} {i : Fin m} {γ γ' : SlabTangle m 0} {h h' ψ : Space → Space}
  {U U' W : Set Space}

/-- A line pushed slightly to the side and closed up far away lies in a given domain off the
lines, and its class dies off the lines. -/
theorem exists_dying (i : Fin m) {V : Set Space} (hl : lineTubes m 0 ⊆ V) (hc : IsCompact Vᶜ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ (D : Set Space) (ℓ : C(Circle, D)),
      D ⊆ V \ lineTubes m 0 ∧ (∀ z, (ℓ z : Space) = pushedSquare R δ i z) ∧
        DiesUnder D (lineTubes m 0)ᶜ id (circuit ℓ) := by
  obtain ⟨R₀, hR₀, ρ, ⟨hρ, hρR⟩, hmem⟩ := exists_pushedSquare_mem i hl hc
  filter_upwards [eventually_ge_atTop R₀] with R hR
  filter_upwards [Ioc_mem_nhdsGT hρ] with δ hδ
  let p : Circle → Space := fun z => pushedSquare R δ i z
  have hp : Continuous p :=
    (continuous_pushedSquare R i).comp (by fun_prop : Continuous fun z : Circle => (δ, z))
  let ℓ : C(Circle, range p) := ⟨fun z => ⟨p z, z, rfl⟩, hp.subtype_mk _⟩
  refine ⟨range p, ℓ, range_subset_iff.2 fun z => hmem R hR δ hδ z, fun z => rfl, ?_⟩
  have hincl : ∀ x : range p, (x : Space) ∈ (lineTubes m 0)ᶜ := by
    rintro ⟨_, z, rfl⟩
    exact (hmem R hR δ hδ z).2
  let incl : C(range p, ↥(lineTubes m 0)ᶜ) :=
    ⟨fun x => ⟨x, hincl x⟩, continuous_subtype_val.subtype_mk hincl⟩
  refine ⟨incl, fun x => rfl, ?_⟩
  rw [map_circuit]
  have hq : ∀ x : unitInterval × Circle,
      (1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • !₂[(i : ℝ) + 1, R, 0] ∈ (lineTubes m 0)ᶜ := by
    rintro ⟨⟨u, hu0, hu1⟩, z⟩ ⟨j, hj⟩
    have e := congrArg Complex.im (norm_le_zero_iff.1 hj)
    simp [lineCoord, p, pushedSquare] at e
    have hy : δ ≤ max δ (min R (δ + 4 * R * (z : ℂ).re)) := le_max_left _ _
    rcases hu0.eq_or_lt with h | h
    · subst h
      simp at e
      linarith [hδ.1]
    · nlinarith [mul_pos h (hR₀.trans_le hR), mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hu1),
        mul_nonneg (sub_nonneg.2 hu1) hδ.1.le]
  have hpt : (!₂[(i : ℝ) + 1, R, 0] : Space) ∈ (lineTubes m 0)ᶜ := by simpa using hq (1, 1)
  refine circuit_eq_zero ⟨_, hpt⟩ ⟨⟨⟨fun x => ⟨_, hq x⟩, Continuous.subtype_mk ?_ _⟩,
    fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hp.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  · simp [incl, ℓ]
  · simp

/-- After an untwisted germ nothing turns along the pushed lines. -/
theorem IsUntwisted.turns_zero (hu : IsUntwisted m h U) {G : Space → Circle}
    (hG : ContinuousOn G (h '' lineTubes m 0)ᶜ) : Turns (G ∘ h) i 0 := by
  obtain ⟨V, -, -, hl, hc, hd⟩ := hu
  refine turns_zero_of_diesUnder hG ?_
  filter_upwards [exists_dying i hl hc] with R hR
  filter_upwards [hR] with δ ⟨D, ℓ, hD, hℓ, h0⟩
  exact ⟨D, ℓ, hℓ, hd D hD _ h0⟩

/-- A germ for the straight tangle turns no direction from a line, when some map which winds round
the line turns neither along it nor after the germ. -/
theorem turns_lineDir_eq_zero (hψ : IsLineGerm (straight m 0) ψ W) {G : Space → Circle}
    {O : Set Space} (hl : lineTubes m 0 ⊆ O) (hc : IsCompact Oᶜ)
    (hG : ContinuousOn G (O \ lineTubes m 0)) {μ : ℤ} (hμ : Winds G i μ) (hμ0 : μ ≠ 0)
    (h0 : Turns G i 0) (h1 : Turns (G ∘ ψ) i 0) : Turns (lineDir i ∘ ψ) i 0 := by
  have himg : ψ '' lineTubes m 0 = lineTubes m 0 := by
    rw [hψ.image_lineTubes, lineTubes_zero_eq_iUnion]
  have hd : ContinuousOn (lineDir i ∘ ψ) (W \ lineTubes m 0) :=
    (continuousOn_lineDir i).comp (hψ.contDiffOn.continuousOn.mono sdiff_subset) fun x hx e =>
      hψ.apply_notMem hx (himg.symm ▸ ⟨i, (norm_le_zero_iff.2 e)⟩)
  obtain ⟨k, hk⟩ := exists_turns i hψ.lines_subset hψ.isCompact_compl hd
  have e := (hk.comp hψ hl hc hG hμ h0).unique h1
  rw [zero_add, mul_eq_zero] at e
  rwa [e.resolve_right hμ0] at hk

/-- When the germ which changes one germ into another turns no direction from a line, a
homeomorphism of space with compact support changes the first into the second. -/
theorem exists_homeomorph_of_ratio (hh : IsLineGerm γ h U)
    (hψ : IsLineGerm (straight m 0) ψ W) (heq : EqOn (h ∘ ψ) h' W)
    (ht : ∀ i : Fin m, Turns (lineDir i ∘ ψ) i 0) :
    ∃ (Ψ : Space ≃ₜ Space) (C V : Set Space), IsCompact C ∧ (∀ y ∉ C, Ψ y = y) ∧
      (∀ y, Carries spaceClass spaceClass Ψ.symm y) ∧ V ⊆ W ∩ U ∧ IsOpen V ∧
      lineTubes m 0 ⊆ V ∧ IsCompact Vᶜ ∧ EqOn (Ψ ∘ h) h' V := by
  obtain ⟨H, hH, ⟨C, hC, hCF, hid⟩, W', hW'W, hW', hlW', hcW', hHψ⟩ :=
    hψ.exists_homeomorph_of_turns ht hh.isOpen.isClosed_compl
      (disjoint_left.2 fun x hx hxl => hx (hh.lines_subset hxl))
  have hCU : C ⊆ U := fun x hx => not_not.1 fun hn => disjoint_left.1 hCF hx hn
  obtain ⟨Ψ, hΨ, hΨh, hΨid⟩ := hh.exists_conj H hH hC hCU hid
  refine ⟨Ψ, h '' C, W' ∩ U, hC.image_of_continuousOn (hh.contDiffOn.continuousOn.mono hCU),
    hΨid, hΨ, inter_subset_inter_left _ hW'W, hW'.inter hh.isOpen,
    subset_inter hlW' hh.lines_subset, ?_, fun x hx => ?_⟩
  · rw [compl_inter]
    exact hcW'.union hh.isCompact_compl
  · rw [Function.comp_apply, hΨh x hx.2, hHψ hx.1, ← heq (hW'W hx.1)]
    rfl

/-- **A criterion for untwisted germs.**  A germ of a tangle congruent to the straight one is
untwisted when along each line some map off the strands which winds round it does not turn after
the germ. -/
theorem IsUntwisted.of_turns (hc : γ.IsCongruent 4 (straight m 0)) (hh : IsLineGerm γ h U)
    (ht : ∀ i : Fin m, ∃ (G : Space → Circle) (μ : ℤ), μ ≠ 0 ∧
      ContinuousOn G (h '' lineTubes m 0)ᶜ ∧ Winds G i μ ∧ Turns (G ∘ h) i 0) :
    IsUntwisted m h U := by
  obtain ⟨h₀, U₀, -, hh₀, hp, -⟩ := (reaches_of_isCongruent (l := 1) le_rfl hc).2 id univ
    (.id_straight isOpen_univ (subset_univ _) (by simp))
  have hu₀ : IsUntwisted m h₀ U₀ :=
    .of_preserves Subset.rfl hh₀.isOpen hh₀.lines_subset hh₀.isCompact_compl hp
  have himg : h₀ '' lineTubes m 0 = h '' lineTubes m 0 := by
    rw [hh₀.image_lineTubes, hh.image_lineTubes]
  obtain ⟨ψ, W, hψ, hWU, -, heq⟩ := hh₀.exists_ratio hh
  obtain ⟨Ψ, C, V, hC, hid, -, hVW, hV, hlV, hcV, hΨ⟩ :=
    exists_homeomorph_of_ratio hh₀ hψ heq fun i => by
      obtain ⟨G, μ, hμ, hG, hwind, h1⟩ := ht i
      obtain ⟨C₀, hC₀, -, hid₀⟩ := hh₀.eventually_id
      refine turns_lineDir_eq_zero hψ hh₀.lines_subset hh₀.isCompact_compl ?_
        (hwind.congr_far hC₀ fun v hv => by rw [Function.comp_apply, hid₀ v hv]) hμ
        (hu₀.turns_zero (himg ▸ hG)) (h1.congr hψ.lines_subset hψ.isCompact_compl fun x hx => ?_)
      · exact hG.comp (hh₀.contDiffOn.continuousOn.mono sdiff_subset) fun x hx =>
          himg ▸ hh₀.apply_notMem hx
      · exact congrArg G (heq hx.1)
  obtain ⟨V₀, hV₀U, hV₀, hlV₀, hcV₀, hd⟩ := hu₀
  refine ⟨V ∩ V₀, fun x hx => hWU (hVW hx.1).1, hV.inter hV₀, subset_inter hlV hlV₀, ?_,
    fun D hD u hu => ?_⟩
  · rw [compl_inter]
    exact hcV.union hcV₀
  obtain ⟨Φ, hΦ, h0⟩ := hd D (fun x hx => ⟨(hD hx).1.2, (hD hx).2⟩) u hu
  have hmem : ∀ y ∉ h₀ '' lineTubes m 0, Ψ y ∉ h '' lineTubes m 0 := fun y hy hm => by
    obtain ⟨x, hx, e⟩ := hm
    rw [← hΨ (hlV hx), Function.comp_apply] at e
    exact hy ⟨x, hx, Ψ.injective e⟩
  let F : C(↥(h₀ '' lineTubes m 0)ᶜ, ↥(h '' lineTubes m 0)ᶜ) :=
    ⟨fun y => ⟨Ψ y, hmem y y.2⟩, (Ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨F.comp Φ, fun x => ?_, ?_⟩
  · show Ψ (Φ x) = h x
    rw [hΦ]
    exact hΨ (hD x.2).1.1
  · rw [integralH1.map_comp_apply, h0, map_zero]

variable {M N : Cobordism g f} {E : Space → M.carrier}

/-- A filling depends on the germ through its values on the domain alone. -/
theorem IsFillingVia.congr {i : M.carrier → N.carrier} {E' : Space → N.carrier}
    (hN : IsFillingVia M E m h U N i E') (he : EqOn h h' U) (hl : lineTubes m 0 ⊆ U) :
    IsFillingVia M E m h' U N i E' := by
  have e : h' '' lineTubes m 0 = h '' lineTubes m 0 := ((he.mono hl).image_eq).symm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN
  refine ⟨h1, h2, e ▸ h3, e ▸ h4, e ▸ h5, e ▸ h6, h7, e ▸ h8, fun x hx y hy => ?_⟩
  rw [h9 x hx y (e ▸ hy)]
  exact exists_congr fun v => and_congr_right fun hv => and_congr_right fun _ => by rw [he hv.1]

/-- A filling on a smaller domain is one on the whole domain of the germ. -/
theorem IsFillingVia.extend (hE : IsLineEmbedding M E m) (hh : IsLineGerm γ h U')
    {i : M.carrier → N.carrier} {E' : Space → N.carrier} (hUU : U ⊆ U') (hl : lineTubes m 0 ⊆ U)
    (hc : IsCompact Uᶜ) (hN : IsFillingVia M E m h U N i E') :
    ∃ i', IsFillingVia M E m h U' N i' E' := by
  classical
  have := M.isTopologicalManifold.t2Space
  set L := lineTubes m 0 with hLdef
  set K := E '' Uᶜ with hKdef
  have hKc : IsClosed K := (hc.image_of_continuousOn
    (hE.continuousOn.mono (compl_subset_compl.2 hl))).isClosed
  obtain ⟨hemb, -⟩ := isOpenEmbedding_domRestrict M (hh.isOpen.sdiff (isClosed_lineTubes 0))
    (hE.continuousOn.mono fun x hx => hx.2) (hE.injOn.mono fun x hx => hx.2)
  let back : M.carrier → N.carrier := fun x =>
    if hx : ∃ v ∈ U' \ L, E v = x then E' (h hx.choose) else i x
  have hback : ∀ v ∈ U' \ L, back (E v) = E' (h v) := fun v hv => by
    have hx : ∃ w ∈ U' \ L, E w = E v := ⟨v, hv, rfl⟩
    simp only [back, dif_pos hx]
    rw [hE.injOn hx.choose_spec.1.2 hv.2 hx.choose_spec.2]
  let i' : M.carrier → N.carrier := fun x => if x ∈ K then back x else i x
  have hout : ∀ x ∉ K, i' x = i x := fun x hx => if_neg hx
  have hin : ∀ v ∈ U' \ L, i' (E v) = E' (h v) := fun v hv => by
    by_cases hv' : E v ∈ K
    · rw [show i' (E v) = back (E v) from if_pos hv', hback v hv]
    · have hvU : v ∈ U := not_not.1 fun hn => hv' ⟨v, hn, rfl⟩
      rw [hout _ hv', (hN.glue _ hv' _ (hh.apply_notMem hv)).2 ⟨v, ⟨hvU, hv.2⟩, rfl, rfl⟩]
  have hsplit : ∀ x ∉ E '' U'ᶜ, x ∉ K ∨ ∃ v ∈ U' \ L, x = E v := fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨v, hv, rfl⟩ := hxK
      exact .inr ⟨v, ⟨not_not.1 fun hn => hx ⟨v, hn, rfl⟩, fun hm => hv (hl hm)⟩, rfl⟩
    · exact .inl hxK
  refine ⟨i', fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx y hy e => ?_,
    hN.continuousOn_inside, hN.injOn_inside, hN.mem_interior, hN.carries, fun w => ?_,
    eq_univ_of_forall fun z => ?_, fun x hx y hy => ?_⟩
  · rcases hsplit x hx with hxK | ⟨v, hv, rfl⟩
    · exact (hN.continuousOn_outside.continuousAt (hKc.isOpen_compl.mem_nhds hxK)).congr
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds hxK) fun z hz => (hout z hz).symm)
    · refine (hemb.continuousAt_iff (g := i') (x := ⟨v, hv⟩)).1 ?_
      refine (((hN.continuousOn_inside.comp (hh.contDiffOn.continuousOn.mono sdiff_subset)
        fun y hy => hh.apply_notMem hy).domRestrict).congr fun y => ?_).continuousAt
      exact (hin y y.2).symm
  · rcases hsplit x hx with hxK | ⟨v, hv, rfl⟩ <;> rcases hsplit y hy with hyK | ⟨w, hw, rfl⟩
    · exact hN.injOn_outside hxK hyK (by rwa [hout x hxK, hout y hyK] at e)
    · rw [hout x hxK, hin w hw] at e
      obtain ⟨u, hu, rfl, hu'⟩ := (hN.glue _ hxK _ (hh.apply_notMem hw)).1 e
      rw [hh.injOn (hUU hu.1) hw.1 hu'.symm]
    · rw [hin v hv, hout y hyK] at e
      obtain ⟨u, hu, rfl, hu'⟩ := (hN.glue _ hyK _ (hh.apply_notMem hv)).1 e.symm
      rw [hh.injOn (hUU hu.1) hv.1 hu'.symm]
    · rw [hin v hv, hin w hw] at e
      rw [hh.injOn hv.1 hw.1 (hN.injOn_inside (hh.apply_notMem hv) (hh.apply_notMem hw) e)]
  · rw [hout _ fun ⟨v, hv, e⟩ => hE.mem_interior v (fun hm => hv (hl hm))
      (e ▸ M.param_mem_boundary w), hN.param]
  · rcases hN.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | hz
    · exact .inl ⟨x, fun hm => hx (image_mono (compl_subset_compl.2 hUU) hm), hout x hx⟩
    · exact .inr hz
  · rcases hsplit x hx with hxK | ⟨v, hv, rfl⟩
    · rw [hout x hxK, hN.glue x hxK y hy]
      refine ⟨fun ⟨u, hu, he⟩ => ⟨u, ⟨hUU hu.1, hu.2⟩, he⟩, fun ⟨u, hu, e, e'⟩ => ⟨u, ⟨?_, hu.2⟩,
        e, e'⟩⟩
      exact not_not.1 fun hn => hxK ⟨u, hn, e.symm⟩
    · rw [hin v hv]
      refine ⟨fun e => ⟨v, hv, rfl, (hN.injOn_inside (hh.apply_notMem hv) hy e).symm⟩, ?_⟩
      rintro ⟨u, hu, e, rfl⟩
      rw [hE.injOn hv.2 hu.2 e]

/-- **Fillings by untwisted germs of isotopic tangles are the same.** -/
theorem IsFilling.of_isIsotopic (hE : IsLineEmbedding M E m) (hi : γ.IsIsotopic γ')
    (hc : γ.IsCongruent 4 (straight m 0)) (hh : IsLineGerm γ h U) (hu : IsUntwisted m h U)
    (hh' : IsLineGerm γ' h' U') (hu' : IsUntwisted m h' U') (hN : IsFilling M E m h U N) :
    IsFilling M E m h' U' N := by
  obtain ⟨h₁, hh₁, hp, hfill⟩ := hh.exists_of_isIsotopic hi
  have hu₁ : IsUntwisted m h₁ U := hu.of_preserves_right hh₁ hp
  have hR : Reaches 1 γ' (straight m 0) :=
    (Reaches.of_isIsotopic (.symm _ _ hi)).trans (reaches_of_isCongruent le_rfl hc).1
  obtain ⟨h₂, U₂, hU₂, hh₂, hp₂, -⟩ := hR h₁ U hh₁
  have hu₂ : IsUntwisted m h₂ U₂ := hu₁.of_preserves_right hh₂ hp₂
  have himg₂ : h₂ '' lineTubes m 0 = lineTubes m 0 := by
    rw [hh₂.image_lineTubes, lineTubes_zero_eq_iUnion]
  obtain ⟨ψ, W, hψ, hWU, hψU, heq⟩ := hh₁.exists_ratio hh'
  obtain ⟨C₂, hC₂, -, hid₂⟩ := hh₂.eventually_id
  have hturn : ∀ i : Fin m, Turns (lineDir i ∘ ψ) i 0 := fun i => by
    have hoff : ∀ x ∉ h₂ '' lineTubes m 0, lineCoord i x ≠ 0 := fun x hx e =>
      hx (himg₂.symm ▸ ⟨i, norm_le_zero_iff.2 e⟩)
    have hcont : ContinuousOn (lineDir i) (h₂ '' lineTubes m 0)ᶜ :=
      (continuousOn_lineDir i).mono hoff
    refine turns_lineDir_eq_zero hψ hh₂.lines_subset hh₂.isCompact_compl
      (hcont.comp (hh₂.contDiffOn.continuousOn.mono sdiff_subset) fun x hx => hh₂.apply_notMem hx)
      ((winds_lineDir i).congr_far hC₂ fun v hv => by rw [Function.comp_apply, hid₂ v hv]) one_ne_zero
      (hu₂.turns_zero hcont) ?_
    obtain ⟨Cψ, hCψ, hCψW, hidψ⟩ := hψ.eventually_id
    obtain ⟨V', hV'U, hV', hlV', hcV', hd'⟩ := hu'
    set Q := W ∩ ψ ⁻¹' U₂ ∩ V' with hQ
    have hlQ : lineTubes m 0 ⊆ Q := fun x hx => ⟨⟨hψ.lines_subset hx, hh₂.lines_subset (by
      have h := mem_image_of_mem ψ hx
      rwa [hψ.image_lineTubes, ← lineTubes_zero_eq_iUnion] at h)⟩, hlV' hx⟩
    have hcQ : IsCompact Qᶜ := by
      refine ((hψ.isCompact_compl.union hcV').union (hCψ.union hh₂.isCompact_compl))
        |>.of_isClosed_subset ?_ fun x hx => ?_
      · exact ((hψ.contDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hh₂.isOpen).inter
          hV').isClosed_compl
      · by_contra hn
        simp only [mem_union, not_or, mem_compl_iff, not_not] at hn
        exact hx ⟨⟨hn.1.1, by rw [mem_preimage, hidψ x hn.2.1]; exact hn.2.2⟩, hn.1.2⟩
    refine turns_zero_of_diesUnder (S := (h₂ '' lineTubes m 0)ᶜ) (g := lineDir i) hcont ?_
    filter_upwards [exists_dying i hlQ hcQ] with R hR'
    filter_upwards [hR'] with δ ⟨D, ℓ, hD, hℓ, h0⟩
    obtain ⟨Φ, hΦ, hΦ0⟩ := hd' D (fun x hx => ⟨(hD hx).1.2, (hD hx).2⟩) _ h0
    have hψL : ∀ x ∈ D, ψ x ∈ U₂ \ lineTubes m 0 := fun x hx => ⟨(hD hx).1.1.2, fun hm =>
      hψ.apply_notMem ⟨(hD hx).1.1.1, (hD hx).2⟩ (by
        rwa [hψ.image_lineTubes, ← lineTubes_zero_eq_iUnion])⟩
    let Pψ : C(D, ψ '' D) := ⟨fun x => ⟨ψ x, x, x.2, rfl⟩, ((hψ.contDiffOn.continuousOn.mono
      fun x hx => (hD hx).1.1.1).domRestrict).subtype_mk _⟩
    have hP₁ : ∀ y : ↥(ψ '' D), h₁ y ∈ (h₁ '' lineTubes m 0)ᶜ := by
      rintro ⟨_, x, hx, rfl⟩
      exact hh₁.apply_notMem ⟨hψU (hD hx).1.1.1, (hψL x hx).2⟩
    let P₁ : C(↥(ψ '' D), ↥(h₁ '' lineTubes m 0)ᶜ) := ⟨fun y => ⟨h₁ y, hP₁ y⟩,
      ((hh₁.contDiffOn.continuousOn.mono (image_subset_iff.2 fun x hx =>
        hψU (hD hx).1.1.1)).domRestrict).subtype_mk hP₁⟩
    have himg : h' '' lineTubes m 0 = h₁ '' lineTubes m 0 := by
      rw [hh'.image_lineTubes, hh₁.image_lineTubes]
    let T : C(↥(h' '' lineTubes m 0)ᶜ, ↥(h₁ '' lineTubes m 0)ᶜ) :=
      ⟨fun y => ⟨y, himg ▸ y.2⟩, continuous_subtype_val.subtype_mk _⟩
    have key : T.comp Φ = P₁.comp Pψ := ContinuousMap.ext fun x => Subtype.ext <| by
      show (Φ x : Space) = h₁ (ψ x)
      rw [hΦ]
      exact (heq (hD x.2).1.1.1).symm
    have hdies : DiesUnder (ψ '' D) (h₁ '' lineTubes m 0)ᶜ h₁ (circuit (Pψ.comp ℓ)) := by
      refine ⟨P₁, fun y => rfl, ?_⟩
      rw [map_circuit, ← ContinuousMap.comp_assoc, ← key, ← map_circuit, integralH1.map_comp_apply,
        hΦ0, map_zero]
    have hpres := hp₂ id ∅ IsOpenEmbedding.id (empty_disjoint _)
      (by simpa using isClosed_lineTubes (m := m) 0) (ψ '' D) (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hψL x hx) (circuit (Pψ.comp ℓ))
    simp only [empty_union, image_id, Function.extend_id] at hpres
    obtain ⟨Φ₂, hΦ₂, h₂0⟩ := hpres hdies
    refine ⟨D, ℓ, hℓ, Φ₂.comp Pψ, fun x => hΦ₂ _, ?_⟩
    rw [map_circuit, ContinuousMap.comp_assoc, ← map_circuit]
    exact h₂0
  obtain ⟨Ψ, C, V, -, -, hcar, hVW, hV, hlV, hcV, hΨ⟩ :=
    exists_homeomorph_of_ratio hh₁ hψ heq hturn
  obtain ⟨i₁, E₁, hvia₁⟩ := hfill g f M E N hN
  obtain ⟨i, E', hvia⟩ := IsFilling.homeomorph (U := V) Ψ hcar
    ⟨i₁, E₁, hvia₁.mono hh₁ (hVW.trans inter_subset_right) hlV⟩
  obtain ⟨i', hi'⟩ := (hvia.congr hΨ hlV).extend hE hh' (fun x hx => hWU (hVW hx).1) hlV hcV
  exact ⟨i', E', hi'⟩

end FiniteTypeFoundations.Slots

end
