/-
Lemmas only: the domain of a curve with a band.
-/
import Canon.Lemmas.BareCurves.Node.Gluing
import Canon.Lemmas.BareCurves.PatchImage

/-!
# The domain of a curve with a band

A surface whose values agree as on a surface that is glued along two half discs gives a clean curve.

## Main results

* `BareCurves.exists_bandCurve`: the curve.
-/

open Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Discs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ρ r : ℝ}
  {α β : ℂ → S}

private theorem norm_mul_norm (hr : 0 < r) {a b : ℂ} (h : a * b = -r) : ‖a‖ * ‖b‖ = r := by
  have h1 := congrArg norm h
  rwa [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1

/-- The points glued to an open set form an open set. -/
private theorem isOpen_glued (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β) (hr : 0 < r) {V : Set S}
    (hV : IsOpen V) :
    IsOpen {x | ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ x = α a ∧ β b ∈ V} := by
  obtain ⟨O, hO, h1⟩ := continuousOn_iff'.1 hβ.contMDiffOn.continuousOn V hV
  have h0 {a : ℂ} (h : r < ρ * ‖a‖) : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at h
    exact h.not_gt hr
  have h2 : IsOpen ({a : ℂ | r < ρ * ‖a‖} ∩ (fun a => -(r : ℂ) / a) ⁻¹' O) :=
    (continuousOn_const.div continuousOn_id fun a ha => h0 ha).isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_const.mul continuous_norm)) hO
  convert! hα.isOpen_image h2 using 1
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl, h⟩
    have h3 : r < ρ * ‖a‖ := by
      have h4 := norm_mul_norm hr hab
      have h5 : 0 < ‖a‖ := pos_of_mul_pos_left (h4 ▸ hr) (norm_nonneg b)
      nlinarith [hb.2]
    refine ⟨a, ⟨ha, h3, ?_⟩, rfl⟩
    rw [mem_preimage, ← hab, mul_div_cancel_left₀ b (h0 h3)]
    exact (h1.le ⟨h, hb⟩).1
  · rintro ⟨a, ⟨ha, h3, h4⟩, rfl⟩
    obtain ⟨b, hb, hab, -⟩ := exists_mul_eq hr ha h3
    rw [mem_preimage, ← hab, mul_div_cancel_left₀ b (h0 h3)] at h4
    exact ⟨a, ha, b, hb, hab, rfl, (h1.ge ⟨h4, hb⟩).1⟩

variable {X : Type} {w : S → X} (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r < ρ ^ 2)
  (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β) (hαβ : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ))
  (hww : ∀ x ∈ offDiscs ρ r α β, ∀ y ∈ offDiscs ρ r α β, w x = w y ↔
    x = y ∨ ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ s(x, y) = s(α a, β b))
include hr hρ hrρ hα hβ hαβ hww

/-- Up to gluing, the surface is compact. -/
private theorem exists_isCompact_image_eq [CompactSpace S] :
    ∃ K ⊆ offDiscs ρ r α β, IsCompact K ∧ w '' K = w '' offDiscs ρ r α β := by
  have hrr : √r * √r = r := Real.mul_self_sqrt hr.le
  let K : Set S := (α '' (halfDisc ρ ∩ ball 0 √r) ∪ β '' (halfDisc ρ ∩ ball 0 √r))ᶜ
  have hK : IsCompact K :=
    ((hα.isOpen_image isOpen_ball).union (hβ.isOpen_image isOpen_ball)).isClosed_compl.isCompact
  have hKD : K ⊆ offDiscs ρ r α β := fun x hx a ha h => by
    have h1 : a ∈ ball 0 √r := by
      rw [mem_ball_zero_iff]
      nlinarith [Real.sqrt_pos.2 hr, (Real.sqrt_lt' hρ).2 hrρ]
    exact ⟨fun h2 => hx (.inl ⟨a, ⟨ha, h1⟩, h2.symm⟩), fun h2 => hx (.inr ⟨a, ⟨ha, h1⟩, h2.symm⟩)⟩
  have hlt {a b : ℂ} (ha : a ∈ ball 0 √r) (hb : b ∈ ball 0 √r) : ‖a‖ * ‖b‖ ≠ r := fun h => by
    rw [mem_ball_zero_iff] at ha hb
    nlinarith [norm_nonneg a, norm_nonneg b]
  refine ⟨K, hKD, hK, (image_mono hKD).antisymm (image_subset_iff.2 fun x hx => ?_)⟩
  by_cases h : x ∈ K
  · exact ⟨x, h, rfl⟩
  obtain ⟨a, ⟨ha, h1⟩, rfl⟩ | ⟨b, ⟨hb, h1⟩, rfl⟩ := not_not.1 h
  · obtain ⟨b, hb, hab, h2⟩ := exists_mul_eq hr ha ((left_mem_offDiscs_iff hα hαβ ha).1 hx)
    have h3 : β b ∈ K := by
      rintro (⟨a', ⟨ha', -⟩, h'⟩ | ⟨b', ⟨hb', h3⟩, h'⟩)
      · exact disjoint_left.1 hαβ ⟨a', ha', rfl⟩ ⟨b, hb, h'.symm⟩
      · exact hlt h1 (hβ.injOn hb' hb h' ▸ h3) h2
    exact ⟨_, h3, ((hww _ hx _ (hKD h3)).2 (.inr ⟨a, ha, b, hb, hab, rfl⟩)).symm⟩
  · obtain ⟨a, ha, hab, h2⟩ := exists_mul_eq hr hb
      ((left_mem_offDiscs_iff hβ hαβ.symm hb).1 (offDiscs_swap ▸ hx))
    have h3 : α a ∈ K := by
      rintro (⟨a', ⟨ha', h3⟩, h'⟩ | ⟨b', ⟨hb', -⟩, h'⟩)
      · exact hlt h1 (hα.injOn ha' ha h' ▸ h3) h2
      · exact disjoint_left.1 hαβ ⟨a, ha, rfl⟩ ⟨b', hb', h'⟩
    exact ⟨_, h3, (hww _ (hKD h3) _ hx).2 (.inr ⟨a, ha, b, hb, (mul_comm a b).trans hab, rfl⟩)⟩

/-- Up to gluing, the surface is open. -/
private theorem isOpen_preimage_image [CompactSpace S] [TopologicalSpace X] [T2Space X]
    (hw : ContinuousOn w (offDiscs ρ r α β))
    {V : Set S} (hV : V ⊆ offDiscs ρ r α β) (hVo : IsOpen V) :
    IsOpen (Subtype.val ⁻¹' (w '' V) : Set (w '' offDiscs ρ r α β)) := by
  obtain ⟨K, hKD, hK, hKw⟩ := exists_isCompact_image_eq hr hρ hrρ hα hβ hαβ hww
  let W : Set S := V ∪
    ({x | ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ x = α a ∧ β b ∈ V} ∪
      {x | ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ x = β a ∧ α b ∈ V})
  have hW : IsOpen W := hVo.union ((isOpen_glued hα hβ hr hVo).union (isOpen_glued hβ hα hr hVo))
  have hWV {x : S} (hx : x ∈ offDiscs ρ r α β) : w x ∈ w '' V ↔ x ∈ W := by
    constructor
    · rintro ⟨y, hy, h⟩
      obtain rfl | ⟨a, ha, b, hb, hab, h⟩ := (hww x hx y (hV hy)).1 h.symm
      · exact .inl hy
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
        · exact .inr (.inl ⟨a, ha, b, hb, hab, rfl, hy⟩)
        · exact .inr (.inr ⟨b, hb, a, ha, (mul_comm b a).trans hab, rfl, hy⟩)
    · rintro (h | ⟨a, ha, b, hb, hab, rfl, h⟩ | ⟨a, ha, b, hb, hab, rfl, h⟩)
      · exact ⟨x, h, rfl⟩
      · exact ⟨_, h, ((hww _ hx _ (hV h)).2 (.inr ⟨a, ha, b, hb, hab, rfl⟩)).symm⟩
      · exact ⟨_, h, (hww _ (hV h) _ hx).2 (.inr ⟨b, hb, a, ha, (mul_comm b a).trans hab, rfl⟩)⟩
  have h1 : IsClosed (Subtype.val ⁻¹' (w '' (K \ W)) : Set (w '' offDiscs ρ r α β)) :=
    ((hK.diff hW).image_of_continuousOn
      (hw.mono (sdiff_subset.trans hKD))).isClosed.preimage continuous_subtype_val
  convert! h1.isOpen_compl using 1
  ext ⟨z, hz⟩
  obtain ⟨x, hx, rfl⟩ := hKw.symm ▸ hz
  constructor
  · rintro h ⟨y, hy, h2⟩
    exact hy.2 ((hWV (hKD hy.1)).1 (h2 ▸ h))
  · intro h
    by_contra h2
    exact h ⟨x, ⟨hx, fun h3 => h2 ((hWV (hKD hx)).2 h3)⟩, rfl⟩

/-- Near a point nothing is glued. -/
private theorem exists_injOn [T2Space S] {x : S} (hx : x ∈ offDiscs ρ r α β) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ N ⊆ offDiscs ρ r α β ∧ InjOn w N := by
  have hrr : √r * √r = r := Real.mul_self_sqrt hr.le
  have hsρ : √r < ρ := (Real.sqrt_lt' hρ).2 hrρ
  obtain ⟨N, hN, hxN, h⟩ : ∃ N, IsOpen N ∧ x ∈ N ∧
      ∀ a ∈ halfDisc ρ, ∀ b ∈ halfDisc ρ, a * b = -r → α a ∈ N → β b ∉ N := by
    by_cases h : x ∈ offDiscs ρ (ρ * √r) α β
    · refine ⟨_, isOpen_offDiscs hρ hα hβ (by nlinarith), h, fun a ha b hb hab h1 h2 => ?_⟩
      have h3 := lt_of_mul_lt_mul_left ((left_mem_offDiscs_iff hα hαβ ha).1 h1) hρ.le
      have h4 := lt_of_mul_lt_mul_left
        ((left_mem_offDiscs_iff hβ hαβ.symm hb).1 (offDiscs_swap ▸ h2)) hρ.le
      have h5 := norm_mul_norm hr hab
      nlinarith [Real.sqrt_nonneg r]
    · have h0 {γ : ℂ → S} (hγ : IsEdgeDisc ρ γ) : IsOpen (γ '' halfDisc ρ) := by
        simpa using hγ.isOpen_image isOpen_univ
      obtain ⟨a, ha, -, h1⟩ : ∃ a ∈ halfDisc ρ, ρ * ‖a‖ ≤ ρ * √r ∧ (x = α a ∨ x = β a) := by
        by_contra! h1
        exact h h1
      obtain rfl | rfl := h1
      · exact ⟨_, h0 hα, ⟨a, ha, rfl⟩, fun _ _ b hb _ _ h => disjoint_left.1 hαβ h ⟨b, hb, rfl⟩⟩
      · exact ⟨_, h0 hβ, ⟨a, ha, rfl⟩,
          fun b hb _ _ _ h => (disjoint_left.1 hαβ ⟨b, hb, rfl⟩ h).elim⟩
  refine ⟨N ∩ offDiscs ρ r α β, hN.inter (isOpen_offDiscs hρ hα hβ hrρ), ⟨hxN, hx⟩,
    inter_subset_right, fun y hy z hz hyz => ?_⟩
  obtain h1 | ⟨a, ha, b, hb, hab, h1⟩ := (hww y hy.2 z hz.2).1 hyz
  · exact h1
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h1
    · exact (h a ha b hb hab hy.1 hz.1).elim
    · exact (h a ha b hb hab hz.1 hy.1).elim

end Discs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The domain of a curve with a band.** -/
theorem exists_bandCurve {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {L : Set X}
    {u : BareMap L} {ρ r : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r < ρ ^ 2)
    {α β : ℂ → u.carrier} (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β)
    (hαβ : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ)) {w : u.carrier → X}
    (hw : IsCurveOn J L w (offDiscs ρ r α β))
    (hwi : ∀ x ∈ offDiscs ρ r α β, w x ∈ L → x ∈ (𝓡∂ 2).boundary u.carrier)
    (hww : ∀ x ∈ offDiscs ρ r α β, ∀ y ∈ offDiscs ρ r α β, w x = w y ↔
      x = y ∨ ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ s(x, y) = s(α a, β b)) :
    ∃ (v : BareMap L) (f : u.carrier → v.carrier), v.IsHolomorphic (fun _ => J) ∧
      IsClean E v ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f (offDiscs ρ r α β) ∧
      SurjOn f (offDiscs ρ r α β) univ ∧ ∀ x ∈ offDiscs ρ r α β, v.toFun (f x) = w x ∧
        (BorderedRiemannSurface.orientation u.carrier).PreservesAt
          (BorderedRiemannSurface.orientation v.carrier) f x := by
  classical
  have hD := isOpen_offDiscs hρ hα hβ hrρ
  have hwD := hw.contMDiffOn.continuousOn
  have hx₀ : α √r ∈ offDiscs ρ r α β := by
    have h1 : √r < ρ := (Real.sqrt_lt' hρ).2 hrρ
    have h2 : ‖(√r : ℂ)‖ = √r := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    refine (left_mem_offDiscs_iff hα hαβ ⟨by simp, by rwa [h2]⟩).2 ?_
    rw [h2]
    nlinarith [Real.mul_self_sqrt hr.le, Real.sqrt_pos.2 hr]
  set D : Set u.carrier := offDiscs ρ r α β
  let g (x : u.carrier) : w '' D :=
    if h : w x ∈ w '' D then ⟨w x, h⟩ else ⟨w (α √r), mem_image_of_mem w hx₀⟩
  have hg : ∀ x ∈ D, (g x : X) = w x := fun x hx =>
    congrArg Subtype.val (dif_pos (mem_image_of_mem w hx) : g x = _)
  have hgN : ∀ x ∈ D, ∃ N, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧ IsOpenEmbedding fun x : N => g x := by
    intro x hx
    obtain ⟨N, hN, hxN, hND, hi⟩ := exists_injOn hr hρ hrρ hα hβ hαβ hww hx
    refine ⟨N, hN, hxN, hND, .of_continuous_injective_isOpenMap (continuous_induced_rng.2
      (continuousOn_iff_continuous_domRestrict.1 ((hwD.congr hg).mono hND))) (fun y z hyz => ?_)
      fun V hV => ?_⟩
    · refine Subtype.ext (hi y.2 z.2 ?_)
      rw [← hg y (hND y.2), ← hg z (hND z.2)]
      exact congrArg Subtype.val hyz
    · convert! isOpen_preimage_image hr hρ hrρ hα hβ hαβ hww hwD
        ((Subtype.coe_image_subset N V).trans hND) (hN.isOpenMap_subtype_val V hV) using 1
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, ⟨y, hy, rfl⟩, (hg y (hND y.2)).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        exact ⟨y, hy, Subtype.ext ((hg y (hND y.2)).trans h)⟩
  have : CompactSpace (w '' D) := by
    obtain ⟨K, hKD, hK, hKw⟩ := exists_isCompact_image_eq hr hρ hrρ hα hβ hαβ hww
    exact isCompact_iff_compactSpace.1 (hKw ▸ hK.image_of_continuousOn (hwD.mono hKD))
  obtain ⟨v, e, h1, h2, h3, h4⟩ := exists_isClean_of_isPatch hJ (L := L) (Z := w '' D)
    Subtype.val_injective (by
      rintro ⟨_, x, hx, rfl⟩
      obtain ⟨N, hN, hxN, hND, hgN⟩ := hgN x hx
      obtain ⟨a, ε, κ, -, rfl, -, -, h1, h2⟩ := hw.exists_isPatch_comp hJ hD hN hND hgN
        (fun y hy => hg y (hND hy)) (fun y hy => hwi y (hND hy)) hxN
      exact ⟨a, ε, _, h1, Subtype.ext (hg _ hx), h2⟩)
  have h5 {x : u.carrier} (hx : x ∈ D) :=
    let ⟨N, hN, hxN, hND, hgN⟩ := hgN x hx
    hw.contMDiffAt_and_preservesAt hJ hD hN hND hgN (fun y hy => hg y (hND hy))
      (fun y hy => hwi y (hND hy)) h1 h3 h4 hxN
  refine ⟨v, fun x => e (g x), h1, h2, fun x hx => (h5 hx).1.contMDiffWithinAt, fun p _ => ?_,
    fun x hx => ⟨(h3 _).trans (hg x hx), (h5 hx).2⟩⟩
  obtain ⟨⟨_, x, hx, rfl⟩, rfl⟩ := e.surjective p
  exact ⟨x, hx, congrArg e (Subtype.ext (hg x hx))⟩

end BareCurves
