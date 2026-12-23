/-
The face of the straightened part off the circles and the cores is connected.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CoreBands
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.StraightPart

/-!
# The cut face

Off the ascending circles and the columns over the cores the face of the straightened part is a
connected bottom and a connected top, joined by the wall over the marked circle off the cores.

## Main definitions

* `BorderedFloer.coreColumns`, `BorderedFloer.ascendingSet`.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_bandWidth`: bands which miss the feet.
* `BorderedFloer.IsMiddleFlow.isConnected_straightFace_diff`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The columns up to the middle level over the core of a handle. -/
def coreColumns (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (i : Fin (2 * k)) :
    Set W.carrier :=
  {q | ∃ x ∈ Surface.handleCore Z i, ∃ h ∈ Icc 0 c, column W f δ c Θ h (ψ x) = q}

/-- The points of the middle level that come from saddles below. -/
def ascendingSet (W : BordismB M N) (f : W.carrier → ℝ) (low c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) : Set W.carrier :=
  {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
    Tendsto (fun t => Θ t q) atBot (𝓝 p)}

theorem IsLanded.handleCore_notMem {v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
    (h : IsLanded W f v δ low high c Θ ψ) {i : Fin (2 * k)} {x : Z.Surface}
    (hx : x ∈ Surface.handleCore Z i) : ψ x ∉ columnFeet W f δ low Θ := by
  obtain ⟨p, hp⟩ := Z.exists_matching_eq i
  rw [Z.handleCore_eq hp] at hx
  obtain ⟨⟨w, hw⟩, ⟨him, hre⟩, rfl⟩ := hx
  have he : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  show ψ (Z.sideMap p w) ∉ _
  rw [he]
  exact h.core_notMem p w.re hre

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hψ : IsLanded W f v δ low high c Θ ψ)

include F hψ

omit [IsEmpty N.carrier] in
/-- Narrow bands about the cores miss the feet. -/
theorem exists_bandWidth (rep : Fin (2 * k) → Fin (4 * k)) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∀ i, ∀ b ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ψ (Z.bandPoint (rep i) (bandWidth k a) b) ∉ columnFeet W f δ low Θ := by
  have hfin := F.finite_columnFeet
  have hl := Real.log_pos one_lt_two
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ s ∈ Icc (-Real.log 2) (Real.log 2),
      ψ (Z.sideMap (rep i) ((s : ℂ) + (t : ℂ) * Complex.I)) ∉ columnFeet W f δ low Θ := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s hs => ?_
    have hbox : IsOpen (sideBox k) :=
      (isOpen_lt Complex.continuous_re.abs continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const)
    have hm : ((s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ∈ sideBox k := by
      simpa using ofReal_mem_sideBox (rep i) (abs_le.2 hs)
    have hcs : ContinuousOn (Z.sideMap (rep i)) (sideBox k) :=
      continuousOn_iff_continuous_domRestrict.2 (Z.continuous_sideEmb (rep i))
    have hco : ContinuousAt (fun z : ℝ × ℝ =>
        ψ (Z.sideMap (rep i) ((z.2 : ℂ) + (z.1 : ℂ) * Complex.I))) ((0 : ℝ), s) :=
      ψ.continuous.continuousAt.comp (ContinuousAt.comp
        (f := fun z : ℝ × ℝ => (z.2 : ℂ) + (z.1 : ℂ) * Complex.I)
        (hcs.continuousAt (hbox.mem_nhds hm)) (by fun_prop))
    refine hco.preimage_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds ?_)
    simpa using hψ.core_notMem (rep i) s (abs_le.2 hs)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set b := min (1 / 4) (η / (4 * Real.pi))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  refine ⟨1 / 2 - b, ⟨by linarith [min_le_left (1 / 4 : ℝ) (η / (4 * Real.pi))],
    by linarith⟩, fun i x hx => ?_⟩
  have hk : (1 : ℝ) ≤ 4 * k := by
    have := (rep i).2
    exact_mod_cast show 1 ≤ 4 * k by omega
  have hw : bandWidth k (1 / 2 - b) ∈ Ico 0 η := by
    rw [bandWidth, show 1 / 2 - (1 / 2 - b) = b by ring]
    refine ⟨by positivity, (div_le_self (by positivity) hk).trans_lt ?_⟩
    calc 2 * Real.pi * b ≤ 2 * Real.pi * (η / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = η / 2 := by field_simp; ring
      _ < η := by linarith
  have ht : dist (bandWidth k (1 / 2 - b) * x.2) 0 < η := by
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right hw.1 (abs_le.2 hx.2)).trans_lt hw.2
  have := hball ht i (Real.log 2 * x.1)
    ⟨by nlinarith [hx.1.1], by nlinarith [hx.1.2]⟩
  rwa [bandPoint]

/-- **The cut face is connected.** -/
theorem isConnected_straightFace_diff :
    IsConnected (straightFace W f δ c Θ ψ \
      (ascendingSet W f low c Θ ∪ ⋃ i, coreColumns W f δ c Θ ψ i)) := by
  have hc := F.middle_pos
  have hch := F.mem.2
  set g := polygonColumn W f δ c Θ ψ
  set R := straightFace W f δ c Θ ψ \
    (ascendingSet W f low c Θ ∪ ⋃ i, coreColumns W f δ c Θ ψ i)
  have hd0 : ∀ x, ((0 : ℝ), x) ∈ columnDomain W f δ low high Θ := fun x =>
    .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩
  have hdisc : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ :=
    fun hz => hψ.disc_notMem _ (hz.trans (by norm_num))
  -- a point over a core lies on the columns of the cores only over that core
  have hcol : ∀ {a : ℝ} {x : Z.Surface}, (a, ψ x) ∈ columnDomain W f δ low high Θ →
      (∀ i, x ∉ Surface.handleCore Z i) →
      column W f δ c Θ a (ψ x) ∉ ⋃ i, coreColumns W f δ c Θ ψ i := by
    intro a x hd hx hmem
    obtain ⟨i, y, hy, b, hb, e⟩ := mem_iUnion.1 hmem
    obtain rfl := ψ.injective (congrArg Prod.snd (F.injOn_column (F.middle_mem_domain
      (hψ.handleCore_notMem hy) hb) hd e) :)
    exact hx i hy
  set G₁ : Set Z.Surface := (Z.radii (1 / 2))ᶜ
  set G₀ : Set Z.Surface := (Z.radii (1 / 2) ∪ ψ ⁻¹' columnFeet W f δ low Θ)ᶜ
  have hG : ∀ {x}, x ∈ G₁ → x ∉ Z.planePoint '' closedBall 0 (1 / 2) ∧
      ∀ i, x ∉ Surface.handleCore Z i := fun {x} hx => by
    simp only [G₁, Z.radii_half, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hx
    exact hx
  set S₀ := (fun x => column W f δ c Θ 0 (ψ x)) '' G₁
  set S₁ := (fun x => column W f δ c Θ c (ψ x)) '' G₀
  have h0 : IsPreconnected S₀ := (Z.isPreconnected_compl_radii ⟨by norm_num, by norm_num⟩).image _
    (F.continuousOn_column.comp (g := fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
      (f := fun x => ((0 : ℝ), ψ x)) (continuous_const.prodMk ψ.continuous).continuousOn
      fun x _ => hd0 _)
  have h1 : IsPreconnected S₁ := (Z.isPreconnected_compl_radii_union ⟨by norm_num, by norm_num⟩
    (F.finite_columnFeet.preimage ψ.injective.injOn)).image _
    (F.continuousOn_column.comp (g := fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
      (f := fun x => ((c : ℝ), ψ x)) (continuous_const.prodMk ψ.continuous).continuousOn
      fun x hx => F.middle_mem_domain (fun hf => hx (.inr hf)) ⟨hc.le, le_rfl⟩)
  set seg : ℂ → Set ℂ := fun z => (fun r : ℝ => r • z) '' Icc 1 (3 / 2)
  set Y : ℂ → Set W.carrier := fun z =>
    g '' (({0} : Set ℝ) ×ˢ seg z) ∪ g '' (Icc 0 c ×ˢ {z}) ∪ g '' (({c} : Set ℝ) ×ˢ seg z)
  set NC : Set ℂ := {z | ‖z‖ = 1 / 2 ∧ ∀ i, Z.planePoint z ∉ Surface.handleCore Z i}
  have hseg : ∀ {z w : ℂ}, z ∈ NC → w ∈ seg z → ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧
      ∀ i, Z.planePoint w ∉ Surface.handleCore Z i := by
    rintro z _ hz ⟨r, hr, rfl⟩
    have hn : ‖r • z‖ = r * (1 / 2) := by
      rw [norm_smul, hz.1, Real.norm_of_nonneg (by linarith [hr.1])]
    refine ⟨by rw [hn]; constructor <;> linarith [hr.1, hr.2], fun i hi => hz.2 i ?_⟩
    rw [Z.planePoint_mem_handleCore_iff (by rw [hn]; constructor <;> linarith [hr.1, hr.2])] at hi
    rw [Z.planePoint_mem_handleCore_iff (by rw [hz.1]; norm_num)]
    obtain ⟨q, hq, he⟩ := hi
    refine ⟨q, hq, smul_right_injective ℂ (by linarith [hr.1] : r ≠ 0) (he.trans ?_)⟩
    show (‖r • z‖ : ℂ) * sidePoint q (1 / 2) = r • ((‖z‖ : ℂ) * sidePoint q (1 / 2))
    rw [hn, hz.1, Complex.real_smul]
    push_cast
    ring
  have hone : ∀ {z : ℂ}, z ∈ seg z := fun {z} => ⟨1, ⟨le_rfl, by norm_num⟩, one_smul ℝ z⟩
  have hY : ∀ {z}, z ∈ NC → IsPreconnected (Y z) ∧ Y z ⊆ R := by
    intro z hz
    have hsegc : IsPreconnected (seg z) := isPreconnected_Icc.image _ (by fun_prop)
    have hA : ∀ a ∈ (({0} : Set ℝ) ×ˢ seg z) ∪ Icc 0 c ×ˢ {z} ∪ (({c} : Set ℝ) ×ˢ seg z),
        a.1 ∈ Icc 0 c ∧ ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧
          (a.1 = c ∨ a.1 = 0 ∨ ‖a.2‖ = 1 / 2) ∧
          ∀ i, Z.planePoint a.2 ∉ Surface.handleCore Z i := by
      rintro ⟨a, w⟩ ((⟨ha, hw⟩ | ⟨ha, hw⟩) | ⟨ha, hw⟩)
      · obtain rfl : a = 0 := ha
        exact ⟨⟨le_rfl, hc.le⟩, (hseg hz hw).1, .inr (.inl rfl), (hseg hz hw).2⟩
      · obtain rfl : w = z := hw
        exact ⟨ha, (hseg hz hone).1, .inr (.inr hz.1), hz.2⟩
      · obtain rfl : a = c := ha
        exact ⟨⟨hc.le, le_rfl⟩, (hseg hz hw).1, .inl rfl, (hseg hz hw).2⟩
    have hcont : ∀ A : Set (ℝ × ℂ), A ⊆ (({0} : Set ℝ) ×ˢ seg z) ∪ Icc 0 c ×ˢ {z} ∪
        (({c} : Set ℝ) ×ˢ seg z) → ContinuousOn g A := fun A hAs => by
      refine F.continuousOn_column.comp (continuousOn_fst.prodMk (ψ.continuous.comp_continuousOn
        (Z.continuousOn_planePoint.comp continuousOn_snd fun a ha => ?_))) fun a ha => ?_
      · exact mem_closedBall_zero_iff.2 ((hA a (hAs ha)).2.1.2.trans (by norm_num))
      · obtain ⟨h1, h2, -, -⟩ := hA a (hAs ha)
        exact polygonColumn_mem_domain hψ ⟨h1.1, h1.2.trans_lt hch⟩ h2.2
    refine ⟨?_, ?_⟩
    · refine ((((isPreconnected_singleton.prod hsegc).image g
        (hcont _ (subset_union_left.trans subset_union_left))).union (g (0, z)) ?_ ?_
        ((isPreconnected_Icc.prod isPreconnected_singleton).image g
          (hcont _ (subset_union_right.trans subset_union_left))))).union (g (c, z)) ?_ ?_
        ((isPreconnected_singleton.prod hsegc).image g (hcont _ subset_union_right))
      · exact ⟨_, ⟨mem_singleton _, hone⟩, rfl⟩
      · exact ⟨_, ⟨⟨le_rfl, hc.le⟩, mem_singleton _⟩, rfl⟩
      · exact .inr ⟨_, ⟨⟨hc.le, le_rfl⟩, mem_singleton _⟩, rfl⟩
      · exact ⟨_, ⟨mem_singleton _, hone⟩, rfl⟩
    · intro q hq
      obtain ⟨a, ha, rfl⟩ : q ∈ g '' ((({0} : Set ℝ) ×ˢ seg z) ∪ Icc 0 c ×ˢ {z} ∪
          (({c} : Set ℝ) ×ˢ seg z)) := by
        rw [image_union, image_union]
        exact hq
      obtain ⟨h1, h2, h3, h4⟩ := hA a ha
      refine ⟨(F.polygonColumn_mem_straightFace_iff hψ h1 h2).2 h3, ?_⟩
      rintro (⟨hfc, p, -, hp, hlim⟩ | hmem)
      · rw [F.f_polygonColumn hψ ⟨h1.1, h1.2.trans_lt hch⟩ h2.2] at hfc
        exact F.not_tendsto_column (hψ.disc_notMem _ h2.2) ⟨hfc ▸ hc, h1.2⟩ hp hlim
      · exact hcol (polygonColumn_mem_domain hψ ⟨h1.1, h1.2.trans_lt hch⟩ h2.2) h4 hmem
  have hS₀ : S₀ ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hball, hcore⟩ := hG hx
    refine ⟨.inl (.inr ⟨ψ x, fun ⟨w, hw, he⟩ => hball
      ⟨w, ball_subset_closedBall hw, ψ.injective he⟩, rfl⟩), ?_⟩
    rintro (⟨hfc, -⟩ | hmem)
    · exact hc.ne ((F.f_column (hd0 _)).symm.trans hfc)
    · exact hcol (hd0 _) hcore hmem
  have hS₁ : S₁ ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [G₀, mem_compl_iff, mem_union, mem_preimage, not_or] at hx
    obtain ⟨hball, hcore⟩ := hG hx.1
    have hd := F.middle_mem_domain hx.2 (a := c) ⟨hc.le, le_rfl⟩
    refine ⟨.inl (.inl ⟨F.f_column hd, ?_⟩), ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      exact hball ⟨w, ball_subset_closedBall hw, ψ.injective (congrArg Prod.snd (F.injOn_column
        (F.middle_mem_domain (hdisc (mem_ball_zero_iff.1 hw).le) ⟨hc.le, le_rfl⟩) hd he) :)⟩
    · rintro (⟨-, p, -, hp, hlim⟩ | hmem)
      · exact F.not_tendsto_column hx.2 ⟨hc, le_rfl⟩ hp hlim
      · exact hcol hd hcore hmem
  have hcover : ∀ q ∈ R, q ∈ S₀ ∨ q ∈ S₁ ∨ ∃ z ∈ NC, q ∈ Y z := by
    rintro q ⟨hq, hn⟩
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    have hnc : ∀ {a : ℝ} {x : Z.Surface}, a ∈ Icc 0 c → column W f δ c Θ a (ψ x) = q →
        ∀ i, x ∉ Surface.handleCore Z i := fun ha he i hi => hn.2 i ⟨_, hi, _, ha, he⟩
    rcases hq with (⟨hfq, hland⟩ | ⟨y, hy, rfl⟩) | ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := F.exists_column_eq hfq fun p hcr hp hlim =>
        hn.1 ⟨hfq, p, hcr, hp, hlim⟩
      obtain ⟨x, rfl⟩ := ψ.surjective y
      have hcx := hnc ⟨hc.le, le_rfl⟩ rfl
      by_cases hb : x ∈ Z.planePoint '' closedBall 0 (1 / 2)
      · obtain ⟨z, hz, rfl⟩ := hb
        have hz' : ‖z‖ = 1 / 2 := (mem_closedBall_zero_iff.1 hz).antisymm
          (not_lt.1 fun h => hland ⟨_, ⟨z, mem_ball_zero_iff.2 h, rfl⟩, rfl⟩)
        exact .inr (.inr ⟨z, ⟨hz', hcx⟩, .inr ⟨(c, z), ⟨mem_singleton _, hone⟩, rfl⟩⟩)
      · refine .inr (.inl ⟨x, ?_, rfl⟩)
        simp only [G₀, Z.radii_half, mem_compl_iff, mem_union, mem_iUnion, mem_preimage, not_or,
          not_exists]
        exact ⟨⟨hb, hcx⟩, hy⟩
    · obtain ⟨x, rfl⟩ := ψ.surjective y
      have hcx := hnc ⟨le_rfl, hc.le⟩ rfl
      by_cases hb : x ∈ Z.planePoint '' closedBall 0 (1 / 2)
      · obtain ⟨z, hz, rfl⟩ := hb
        have hz' : ‖z‖ = 1 / 2 := (mem_closedBall_zero_iff.1 hz).antisymm
          (not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
        exact .inr (.inr ⟨z, ⟨hz', hcx⟩, .inl (.inl ⟨(0, z), ⟨mem_singleton _, hone⟩, rfl⟩)⟩)
      · refine .inl ⟨x, ?_, rfl⟩
        simp only [G₁, Z.radii_half, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
        exact ⟨hb, hcx⟩
    · exact .inr (.inr ⟨z, ⟨mem_sphere_zero_iff_norm.1 hz, hnc ha rfl⟩,
        .inl (.inr ⟨(a, z), ⟨ha, mem_singleton _⟩, rfl⟩)⟩)
  -- the segments at the basepoint join the bottom and the top
  have hr : ∀ {r : ℝ}, 0 ≤ r → ‖(r : ℂ)‖ = r := fun hr => Complex.norm_of_nonneg hr
  set z₁ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₁ : z₁ ∈ NC := ⟨hr (by norm_num),
    fun i => Z.planePoint_ofReal_notMem_handleCore i ⟨le_rfl, by norm_num⟩⟩
  have hout : ∀ {z : ℂ}, z ∈ NC → Z.planePoint ((3 / 2 : ℝ) • z) ∈ G₁ := fun {z} hz => by
    obtain ⟨hn, hcx⟩ := hseg hz (w := (3 / 2 : ℝ) • z) ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
    simp only [G₁, Z.radii_half, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    refine ⟨?_, hcx⟩
    rintro ⟨w, hw, he⟩
    rw [mem_closedBall_zero_iff] at hw
    have := congrArg norm (Z.eq_of_planePoint_eq (hw.trans_lt (by norm_num))
      (hn.2.trans (by norm_num)) he)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hz.1] at this
    linarith
  have hbot : ∀ {z}, z ∈ NC → (S₀ ∩ Y z).Nonempty := fun {z} hz =>
    ⟨g (0, (3 / 2 : ℝ) • z), ⟨_, hout hz, rfl⟩,
      .inl (.inl ⟨_, ⟨mem_singleton _, 3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩)⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := hbot hz₁
  refine ⟨⟨x₀, hS₀ hx₀⟩, isPreconnected_of_forall x₀ fun q hq => ?_⟩
  rcases hcover q hq with hq | hq | ⟨z, hz, hq⟩
  · exact ⟨S₀, hS₀, hx₀, hq, h0⟩
  · refine ⟨S₀ ∪ Y z₁ ∪ S₁, union_subset (union_subset hS₀ (hY hz₁).2) hS₁, .inl (.inl hx₀),
      .inr hq, ?_⟩
    refine (h0.union x₀ hx₀ hx₀' (hY hz₁).1).union (g (c, (3 / 2 : ℝ) • z₁))
      (.inr (.inr ⟨_, ⟨mem_singleton _, 3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩)) ?_ h1
    refine ⟨_, ?_, rfl⟩
    rintro (hrad | hfeet)
    · exact hout hz₁ hrad
    · exact hψ.disc_notMem _ (hseg hz₁ ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩).1.2 hfeet
  · obtain ⟨y, hy, hy'⟩ := hbot hz
    exact ⟨S₀ ∪ Y z, union_subset hS₀ (hY hz).2, .inl hx₀, .inr hq, h0.union y hy hy' (hY hz).1⟩

end IsMiddleFlow

end BorderedFloer
