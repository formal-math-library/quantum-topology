/-
A strip with a line moved into normal position.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Squares
import Canon.DefectTQFT.Proofs.FRS.Half.PlaneNormal
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripLeg

/-!
# Normal strips

An isotopy of the open square which keeps a vertical and its sides, pushed into the world sheet by
a column chart, takes a strip with a line on that vertical to one with the same stages, colours
and linking.  With the isotopy of the plane which straightens the coupons and makes the leg of the
field rise this puts every strip with a line into normal position.

## Main results

* `DefectTQFT.FRS.IsChartMove.isHalfStrip`: strips with a line go to strips with a line.
* `DefectTQFT.FRS.exists_normalStrip`: the normal position.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Function
open RibbonGraphB (unitSquare openSquare level)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- An isotopy of the open square which keeps a vertical moves the heights on it increasingly. -/
theorem exists_lineHeight {φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (hφ : φ.support ⊆ openSquare) {ℓ : ℝ} (hside : ∀ p, SameSide ℓ (φ.toFun 1 p) p) :
    ∃ ζ : ℝ → ℝ, StrictMono ζ ∧ (∀ t, φ.invFun 1 (ℓ, t) = (ℓ, ζ t)) ∧
      ∀ t, 0 < (fderiv ℝ (φ.toFun 1) (ℓ, t) (0, 1)).2 := by
  have hfst : ∀ t, (φ.invFun 1 (ℓ, t)).1 = ℓ := fun t =>
    (hside _).2.1 (by rw [φ.right_inv])
  have hfst' : ∀ t, (φ.toFun 1 (ℓ, t)).1 = ℓ := fun t => (hside _).2.2 rfl
  have hfix : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → φ.toFun 1 (ℓ, t) = (ℓ, t) ∧
      φ.invFun 1 (ℓ, t) = (ℓ, t) := fun t ht =>
    ⟨φ.fixed 1 _ fun h => ht (hφ h).2, φ.inv_fixed 1 fun h => ht (hφ h).2⟩
  have hφd := (φ.contMDiff 1).contDiff
  set ζ := fun t => (φ.invFun 1 (ℓ, t)).2 with hζ
  have hinv : ∀ t, φ.invFun 1 (ℓ, t) = (ℓ, ζ t) := fun t => Prod.ext (hfst t) rfl
  set χ := fun t => (φ.toFun 1 (ℓ, t)).2 with hχ
  have htof : ∀ t, φ.toFun 1 (ℓ, t) = (ℓ, χ t) := fun t => Prod.ext (hfst' t) rfl
  have hχζ : LeftInverse χ ζ := fun t => by
    show (φ.toFun 1 (ℓ, ζ t)).2 = t
    rw [← hinv, φ.right_inv]
  have hζχ : LeftInverse ζ χ := fun t => by
    show (φ.invFun 1 (ℓ, χ t)).2 = t
    rw [← htof, φ.left_inv]
  have hχm : StrictMono χ := by
    rcases ((hφd.continuous.comp (continuous_const.prodMk continuous_id)).snd).strictMono_of_inj
      hζχ.injective with h | h
    · exact h
    · have := h (show (0 : ℝ) < 2 by norm_num)
      simp only [comp_apply, id_eq] at this
      rw [(hfix 0 (by simp)).1, (hfix 2 (by simp)).1] at this
      norm_num at this
  refine ⟨ζ, fun s t hst => hχm.lt_iff_lt.1 (by rwa [hχζ s, hχζ t]), hinv, fun t => ?_⟩
  have hd : HasDerivAt (fun t => φ.toFun 1 (ℓ, t)) (fderiv ℝ (φ.toFun 1) (ℓ, t) (0, 1)) t :=
    (hφd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t ℓ).prodMk (hasDerivAt_id t))
  have h1 : (fderiv ℝ (φ.toFun 1) (ℓ, t) (0, 1)).1 = 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t ℓ).congr_of_eventuallyEq (Eventually.of_forall hfst'))
  have h2 : HasDerivAt χ (fderiv ℝ (φ.toFun 1) (ℓ, t) (0, 1)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  refine lt_of_le_of_ne (h2.deriv ▸ hχm.monotone.deriv_nonneg) fun e => ?_
  have := injective_of_planeArea_pos (planeArea_isotopy_pos φ 1 (ℓ, t))
    ((Prod.ext h1 e.symm : fderiv ℝ (φ.toFun 1) (ℓ, t) (0, 1) = 0).trans (map_zero _).symm)
  simp at this

namespace IsChartMove

variable {Γ : ColumnChart X} {φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {N : Network X}
  {M : N.Motion} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}

/-- The velocities of the moved ribbons are the images of the first. -/
theorem velocity (hM : IsChartMove Γ φ M) (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hR : (N.strand r s).1 ∈ Γ '' columnRect) {d : ℝ × ℝ}
    (hd : curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1) d, 0)) :
    curveVelocity (M.moved.strand r) s = (Γ.diff (Γ.inv (M.moved.strand r s).1)
      (fderiv ℝ (φ.toFun 1) (Γ.inv (N.strand r s).1) d), 0) := by
  obtain ⟨q, hq, hqe⟩ := hR
  have hqi : Γ.inv (N.strand r s).1 = q := by rw [← hqe, Γ.inv_apply (Γ.rect_subset hq)]
  have heq := (hM.strand_eq r s hs ⟨q, hq, hqe⟩).2.1
  rw [hqi] at hd heq ⊢
  by_cases hsupp : q ∈ φ.support
  · set I := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2
    have hOI : openSquare ⊆ I :=
      prod_mono subset_rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
    have hI := rectInterior_subset.trans Γ.rect_subset
    have hqM : (M.moved.strand r s).1 ∈ Γ '' I := by
      rw [congrArg Prod.fst (hM.strand_eq r s hs ⟨q, hq, hqe⟩).1, hqi]
      exact mem_image_of_mem _ (hOI (hM.support (φ.mapsTo_support 1 hsupp)))
    obtain ⟨d₁, -, hd₁, hv₁⟩ := (hM.isStripPart h).exists_deriv_coord hs hqM
    obtain ⟨d₀, -, hd₀, hv₀⟩ := h.exists_deriv_coord hs ⟨q, hOI (hM.support hsupp), hqe⟩
    rw [hqi, hd] at hv₀
    obtain rfl : d = d₀ :=
      (Γ.bijective_diff (Γ.rect_subset hq)).1 (congrArg Prod.fst hv₀)
    have hnear : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] s, Γ.inv (M.moved.strand r u).1 =
        φ.toFun 1 (Γ.inv (N.strand r u).1) := by
      filter_upwards [((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) s
        hs).preimage_mem_nhdsWithin ((Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) hI).mem_nhds
          (show (N.strand r s).1 ∈ Γ '' I from ⟨q, hOI (hM.support hsupp), hqe⟩)),
        self_mem_nhdsWithin] with u hu hu'
      exact (hM.strand_eq r u hu' (image_mono rectInterior_subset hu)).2.1
    have hd' : HasDerivWithinAt (fun u => Γ.inv (M.moved.strand r u).1)
        (fderiv ℝ (φ.toFun 1) q d) (Icc 0 1) s := by
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hnear (hnear.self_of_nhdsWithin hs)
      rw [← hqi]
      exact ((φ.contMDiff 1).contDiff.differentiable (by simp) _
        ).hasFDerivAt.comp_hasDerivWithinAt s hd₀
    rw [hv₁, (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hd' hd₁]
  · rw [fderiv_of_notMem_support φ 1 hsupp, heq, φ.fixed 1 _ hsupp]
    have hev := hM.eventually_eq r s hs ⟨q, hq, hqe⟩ (by rwa [hqi])
    rw [← hd]
    unfold curveVelocity
    have hmf := Filter.EventuallyEq.mfderivWithin_eq (I := 𝓘(ℝ, ℝ))
      (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hev (hev.self_of_nhdsWithin hs)
    rw [hmf]
    rfl

/-- A moved ribbon rises where the image of its velocity points upwards. -/
theorem risesAt (hM : IsChartMove Γ φ M) (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hR : (N.strand r s).1 ∈ Γ '' columnRect) {d : ℝ × ℝ}
    (hd : curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1) d, 0))
    (hpos : 0 < (fderiv ℝ (φ.toFun 1) (Γ.inv (N.strand r s).1) d).2) :
    RisesAt Γ M.moved r s :=
  ⟨_, hpos, hM.velocity h hs hR hd⟩

variable {ℓ : ℝ} {src tgt : Mod C A}

/-- Covering of the vertical by coupons is carried along. -/
theorem coversLineAt_iff (hM : IsChartMove Γ φ M) {ζ : ℝ → ℝ}
    (hζ : ∀ t, φ.invFun 1 (ℓ, t) = (ℓ, ζ t)) (c : Fin N.graph.coupons) (t : ℝ) :
    CoversLineAt Γ M.moved ℓ c t ↔ CoversLineAt Γ N ℓ c (ζ t) := by
  constructor
  · rintro ⟨hc, x, ⟨q, hq, rfl⟩, e⟩
    refine ⟨(hM.plaque_square c).1 hc, _, mem_image_of_mem _ hq, ?_⟩
    rw [(hM.plaque_eq c ((hM.plaque_square c).1 hc) q hq).2.1] at e
    rw [← hζ t, ← e, φ.left_inv]
  · rintro ⟨hc, x, ⟨q, hq, rfl⟩, e⟩
    refine ⟨(hM.plaque_square c).2 hc, _, mem_image_of_mem _ hq, ?_⟩
    rw [(hM.plaque_eq c hc q hq).2.1, e, ← hζ t, φ.right_inv]

/-- **Strips with a line go to strips with a line**, if the sides of the vertical are kept and
the coupons become upright. -/
theorem isHalfStrip (hM : IsChartMove Γ φ M) (h : IsHalfStrip Γ N a b ℓ src tgt)
    (hside : ∀ p, SameSide ℓ (φ.toFun 1 p) p)
    (hup : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare → ∃ l r b t : ℝ, l < r ∧ b < t ∧
      ∀ q ∈ unitSquare, φ.toFun 1 (Γ.inv (N.plaque c q)) =
        (l + (r - l) * q.1, b + (t - b) * q.2)) :
    IsHalfStrip Γ M.moved a b ℓ src tgt := by
  obtain ⟨ζ, hζm, hζ, hζd⟩ := exists_lineHeight hM.support hside
  obtain ⟨ε, hε, hstr⟩ := h.strip.straight
  have hbelow : ∀ t, FieldBelow Γ M.moved ℓ t ↔ FieldBelow Γ N ℓ (ζ t) := fun t => by
    constructor
    · rintro ⟨c, β, t', hk, hcov, hlt⟩
      exact ⟨c, β, ζ t', hk, (hM.coversLineAt_iff hζ c t').1 hcov, hζm hlt⟩
    · rintro ⟨c, β, t', hk, hcov, hlt⟩
      obtain ⟨t'', e⟩ : ∃ t'', φ.toFun 1 (ℓ, t') = (ℓ, t'') :=
        ⟨_, Prod.ext ((hside (ℓ, t')).2.2 rfl) rfl⟩
      have e' : ζ t'' = t' := by
        have := φ.left_inv 1 (ℓ, t')
        rw [e, hζ] at this
        exact congrArg Prod.snd this
      exact ⟨c, β, t'', hk, (hM.coversLineAt_iff hζ c t'').2 (e'.symm ▸ hcov),
        hζm.lt_iff_lt.1 (e'.symm ▸ hlt)⟩
  have hkeep : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
      SameSide ℓ (Γ.inv (M.moved.strand r s).1) (Γ.inv (N.strand r s).1) := fun r s hs hR => by
    rw [(hM.strand_eq r s hs hR).2.1]
    exact hside _
  have hlt : ∀ {p p' : ℝ × ℝ}, SameSide ℓ p' p → (ℓ < p'.1 ↔ ℓ < p.1) := fun {p p'} hp => by
    have e1 := hp.1
    have e2 := hp.2
    constructor <;> intro h' <;> by_contra hc <;> rcases (not_lt.1 hc).lt_or_eq with hc' | hc'
    exacts [(e1.2 hc').not_gt h', (e2.2 hc').not_gt h', (e1.1 hc').not_gt h', (e2.1 hc').not_gt h']
  refine
    { strip := hM.isStripPart h.strip
      mem_line := h.mem_line
      top_line := h.top_line
      bottom_line := h.bottom_line
      covered := fun t ht => ?_
      coupon := fun c hc => ?_
      left := fun r s hs hR hl => ?_
      line := fun r s hs hR => ?_
      right := fun r s hs hR => ?_
      leg_start := fun β r hr hR => h.leg_start β r hr
        ((hM.mem_rect r 0 (left_mem_Icc.2 zero_le_one)).1 hR)
      field := fun c β hk hc => ?_
      no_field := fun hno => h.no_field fun c β hk hc => hno c β hk ((hM.plaque_square c).2 hc)
      stage := fun c y t hk hcov => ?_
      line_colour := fun r s hs t ht he => ?_
      linked := hM.linked (fun i => ⟨(((hstr _ ⟨Ioo_subset_Icc_self (h.strip.mem_Ioo i),
        by norm_num⟩).1 (by simpa using hε.le))).2 ⟨i, rfl⟩,
        Ioo_subset_Icc_self (h.strip.mem_Ioo i), by norm_num⟩) h.linked }
  · have hq : ((ℓ, t) : ℝ × ℝ) ∈ columnRect := ⟨Ioo_subset_Icc_self h.mem_line, ht⟩
    rw [hM.mem_trace _ hq, hζ]
    refine h.covered _ ?_
    by_cases hs' : (ℓ, t) ∈ φ.support
    · have := (hM.support (φ.mapsTo_support_inv 1 hs')).2
      rw [hζ] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := φ.inv_fixed 1 hs'
      rw [hζ] at this
      rwa [show ζ t = t from congrArg Prod.snd this]
  · have hc' := (hM.plaque_square c).1 hc
    have heq := fun q hq => (hM.plaque_eq c hc' q hq).2.1
    rcases h.coupon c hc' with ⟨hfan, hleft⟩ | ⟨hkind, x₀, hx₀, hcr, -⟩
    · exact Or.inl ⟨hfan, fun q hq => by rw [heq q hq, (hside _).1]; exact hleft q hq⟩
    · refine Or.inr ⟨hkind, x₀, hx₀, fun q hq => ?_, ?_⟩
      · rw [heq q hq, (hside _).1, (hside _).2]
        exact hcr q hq
      · obtain ⟨l, r, b₀, t, -, hbt, haff⟩ := hup c hc'
        have hq : ∀ u ∈ Icc (0 : ℝ) 1, ((x₀, u) : ℝ × ℝ) ∈ unitSquare := fun u hu =>
          ⟨Ioo_subset_Icc_self hx₀, hu⟩
        intro u hu w hw huw
        show (Γ.inv (M.moved.plaque c (x₀, u))).2 < (Γ.inv (M.moved.plaque c (x₀, w))).2
        rw [heq _ (hq u hu), heq _ (hq w hw), haff _ (hq u hu), haff _ (hq w hw)]
        exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left huw (sub_pos.2 hbt))
  · have hR' := (hM.mem_rect r s hs).1 hR
    exact h.left r s hs hR' ((hkeep r s hs hR').1.1 hl)
  · have hR' := (hM.mem_rect r s hs).1 hR
    have hiff := (h.line r s hs hR').1.trans (hkeep r s hs hR').2.symm
    refine ⟨hiff, fun hm => ?_⟩
    obtain ⟨d, hd, hv⟩ := (h.line r s hs hR').2 hm
    refine hM.risesAt h.strip hs hR' hv ?_
    have hx : (Γ.inv (N.strand r s).1).1 = ℓ := ((h.line r s hs hR').1).1 hm
    set p := Γ.inv (N.strand r s).1 with hp
    have hpe : p = (ℓ, p.2) := Prod.ext hx rfl
    by_cases hsupp : p ∈ φ.support
    · obtain ⟨q, hq, hqe⟩ := hR'
      have hpq : p = q := by rw [hp, ← hqe, Γ.inv_apply (Γ.rect_subset hq)]
      have hqI : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 :=
        prod_mono subset_rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
          (hM.support (hpq ▸ hsupp))
      obtain ⟨d₀, -, hd₀, hv₀⟩ := h.strip.exists_deriv_coord hs ⟨q, hqI, hqe⟩
      rw [hv] at hv₀
      obtain rfl : d = d₀ :=
        (Γ.bijective_diff (Γ.rect_subset (hpq.symm ▸ hq))).1 (congrArg Prod.fst hv₀)
      have hd1 : d.1 = 0 := by
        refine (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd₀)
          ((hasDerivWithinAt_const s _ ℓ).congr_of_eventuallyEq ?_ hx)
        filter_upwards [((continuous_fst.comp_continuousOn
            (N.strand_contMDiffOn r).continuousOn) s hs).preimage_mem_nhdsWithin
          ((Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
            (rectInterior_subset.trans Γ.rect_subset)).mem_nhds
            (show (N.strand r s).1 ∈ Γ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) from ⟨q, hqI, hqe⟩)),
          self_mem_nhdsWithin] with v hv hvI
        exact ((h.line r v hvI (image_mono rectInterior_subset hv)).1).1 hm
      rw [hpe, show d = d.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simpa using hd1) (by simp),
        map_smul]
      exact mul_pos hd (hζd _)
    · rw [fderiv_of_notMem_support φ 1 hsupp]
      exact hd
  · have hR' := (hM.mem_rect r s hs).1 hR
    exact (h.right r s hs hR').trans (hlt (hkeep r s hs hR')).symm
  · obtain ⟨h1, h2, h3, h4⟩ := h.field c β hk ((hM.plaque_square c).1 hc)
    exact ⟨h1, h2, h3, fun c' β' hk' hc' => h4 c' β' hk' ((hM.plaque_square c').1 hc')⟩
  · rw [hbelow]
    exact h.stage c y (ζ t) hk ((hM.coversLineAt_iff hζ c t).1 hcov)
  · have hq : ((ℓ, t) : ℝ × ℝ) ∈ columnRect :=
      unitSquare_subset_columnRect ⟨Ioo_subset_Icc_self h.mem_line, ht⟩
    have hR : (M.moved.strand r s).1 ∈ Γ '' columnRect := he ▸ mem_image_of_mem _ hq
    have hR' := (hM.mem_rect r s hs).1 hR
    have e := (hM.strand_eq r s hs hR').2.1
    rw [he, Γ.inv_apply (Γ.rect_subset hq)] at e
    have e' : Γ.inv (N.strand r s).1 = (ℓ, ζ t) := by rw [← hζ t, e, φ.left_inv]
    have hζt : ζ t ∈ Icc (0 : ℝ) 1 := by
      by_cases hs' : (ℓ, t) ∈ φ.support
      · have := (hM.support (φ.mapsTo_support_inv 1 hs')).2
        rw [hζ] at this
        exact Ioo_subset_Icc_self this
      · have := φ.inv_fixed 1 hs'
        rw [hζ] at this
        rwa [show ζ t = t from congrArg Prod.snd this]
    rw [hbelow]
    refine h.line_colour r s hs (ζ t) hζt ?_
    rw [← e', Γ.apply_inv (image_mono Γ.rect_subset hR')]

end IsChartMove

variable {D : Double X}

/-- **Strips with a line are brought into normal position.** -/
theorem exists_normalStrip {Γ : ColumnChart X} {N : Network X} {n m : ℕ} {a : Fin n → ℝ}
    {b : Fin m → ℝ} {ℓ : ℝ} {src tgt : Mod C A} (h : IsHalfStrip Γ N a b ℓ src tgt) :
    ∃ N₁ : Network X, IsNormalStrip Γ N₁ a b ℓ src tgt ∧
      Network.AgreeOn D.height N N₁ (Γ '' openSquare)ᶜ ∧
      HaveEqualVectors Z.map Z.unit D N N₁ ∧
      (∀ β, HasFieldIn Γ N₁ β ↔ HasFieldIn Γ N β) ∧
      ∀ i j, ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N₁.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1)) := by
  classical
  set ι := {c : Fin N.graph.coupons // N.plaque c '' unitSquare ⊆ Γ '' openSquare}
  have hVd : openSquare ⊆ Γ.dom := openSquare_subset_columnRect.trans Γ.rect_subset
  obtain ⟨e, he, hlow, hhigh⟩ := h.strip.exists_low
  set g : ι → ℝ × ℝ → ℝ × ℝ := fun c => Γ.inv ∘ N.plaque c.1
  have hg : ∀ c, ContDiffOn ℝ ∞ (g c) unitSquare := fun c =>
    (planeArea_inv_plaque_pos Γ c.2 (q := (0, 0))
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩).1
  have hdet := fun (c : ι) q hq => (planeArea_inv_plaque_pos Γ c.2 (q := q) hq).2
  have hgΓ : ∀ c : ι, ∀ q ∈ unitSquare,
      Γ (g c q) = N.plaque c.1 q ∧ g c q ∈ openSquare := fun c q hq => by
    obtain ⟨p, hp, hpe⟩ := c.2 (mem_image_of_mem _ hq)
    have : g c q = p := by
      show Γ.inv (N.plaque c.1 q) = p
      rw [← hpe, Γ.inv_apply (hVd hp)]
    exact ⟨this.symm ▸ hpe, this.symm ▸ hp⟩
  have hginj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, g c q = g c' q' → c = c' ∧ q = q' :=
    fun c c' q hq q' hq' e' => by
    have := congrArg Γ e'
    rw [(hgΓ c q hq).1, (hgΓ c' q' hq').1] at this
    obtain ⟨h1, h2⟩ := N.plaque_injective c.1 c'.1 q hq q' hq' this
    exact ⟨Subtype.ext h1, h2⟩
  have hside : ∀ c : ι, (∀ q ∈ unitSquare, (g c q).1 < ℓ) ∨
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesLine (g c) ℓ x₀ := fun c =>
    (h.coupon c.1 c.2).imp And.right fun ⟨_, x₀, hx₀, hcr, _⟩ => ⟨x₀, hx₀, hcr⟩
  suffices ∃ φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), φ.support ⊆ openSquare ∧
      (∀ p, SameSide ℓ (φ.toFun 1 p) p) ∧
      (∀ c, ∃ l r b t : ℝ, l < r ∧ b < t ∧
        ∀ q ∈ unitSquare, φ.toFun 1 (g c q) = (l + (r - l) * q.1, b + (t - b) * q.2)) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
        ℓ < (Γ.inv (N.strand r s).1).1 → ∃ d, curveVelocity (N.strand r) s =
          (Γ.diff (Γ.inv (N.strand r s).1) d, 0) ∧
          0 < (fderiv ℝ (φ.toFun 1) (Γ.inv (N.strand r s).1) d).2 by
    obtain ⟨φ, hφ, hφℓ, hφup, hφrise⟩ := this
    obtain ⟨M, hM, hagree, hvec⟩ := exists_chartMotion Z (D := D) φ hφ h.strip.coupon h.strip.slice
    obtain ⟨ε, hε, hstr⟩ := h.strip.straight
    refine ⟨M.moved, ⟨hM.isHalfStrip h hφℓ fun c hc => hφup ⟨c, hc⟩, fun c hc => ?_,
      fun r s hs hR hl => ?_⟩, hagree, hvec, fun β => ?_, fun i j => hM.component_top_iff
        ⟨((hstr _ ⟨Ioo_subset_Icc_self (h.strip.mem_Ioo i), by norm_num⟩).1
          (by simpa using hε.le)).2 ⟨i, rfl⟩,
          Ioo_subset_Icc_self (h.strip.mem_Ioo i), by norm_num⟩⟩
    · have hc' := (hM.plaque_square c).1 hc
      obtain ⟨l, r, b', t, hlr, hbt, haff⟩ := hφup ⟨c, hc'⟩
      refine ⟨l, r, b', t, hlr, hbt, fun q hq => ?_⟩
      obtain ⟨e1, e2, e3⟩ := hM.plaque_eq c hc' q hq
      rw [e2] at e3
      rw [← haff q hq]
      exact ⟨e3, e1⟩
    · have hR' := (hM.mem_rect r s hs).1 hR
      rw [(hM.strand_eq r s hs hR').2.1] at hl
      obtain ⟨d, hd, hpos⟩ := hφrise r s hs hR' (lt_of_le_of_ne
        (not_lt.1 fun h' => hl.not_gt ((hφℓ _).1.2 h'))
        fun h' => hl.ne' ((hφℓ _).2.2 h'.symm))
      exact hM.risesAt h.strip hs hR' hd hpos
    · exact exists_congr fun c => and_congr_right fun _ => hM.plaque_square c
  by_cases hex : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect ∧
      ℓ < (Γ.inv (N.strand r s).1).1
  · obtain ⟨r', s', hs', hR', hl'⟩ := hex
    obtain ⟨r, c, s₀, s₁, hleg⟩ := h.exists_leg he hlow hhigh hs' hR' hl'
    obtain ⟨x₀, hx₀, x, hx, hcr, hend, hatt⟩ := hleg.ends
    have hsub : Icc s₁ 1 ⊆ Icc s₀ 1 := Icc_subset_Icc_left hleg.start_lt.le
    have hI : Icc s₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hleg.nonneg
    have hd : Γ '' columnRect ⊆ Γ '' Γ.dom := image_mono Γ.rect_subset
    have hderiv := fun s (hs : s ∈ Icc s₀ 1) => h.strip.deriv_coord hleg.nonneg
      (hleg.start_lt.trans hleg.start_lt_one) hleg.mem_rect hs
    have hγ : ContDiffOn ℝ ∞ (fun u => Γ.inv (N.strand r u).1) (Icc s₀ 1) := fun s hs =>
      (contDiffWithinAt_coord N (hI hs) (hd (hleg.mem_rect s hs))).mono hI
    have hpt : ∀ u ∈ Icc s₀ 1, N.strand r u = (Γ (Γ.inv (N.strand r u).1), 0) := fun u hu =>
      Prod.ext (Γ.apply_inv (hd (hleg.mem_rect u hu))).symm
        (h.strip.slice r u (hI hu) (hleg.mem_rect u hu)).1
    have hinjγ : InjOn (fun u => Γ.inv (N.strand r u).1) (Icc s₁ 1) := fun u hu v hv e' =>
      (N.strand_injective r r u (hI (hsub hu)) v (hI (hsub hv))
        (((hpt u (hsub hu)).trans (congrArg (fun p => (Γ p, (0 : ℝ))) e')).trans
          (hpt v (hsub hv)).symm)).2
    have hfree : ∀ s ∈ Ico s₁ 1, ∀ i : ι, Γ.inv (N.strand r s).1 ∉ g i '' unitSquare := by
      rintro s hs i ⟨q, hq, hqe⟩
      have hsI : s ∈ Icc s₀ 1 := ⟨hleg.start_lt.le.trans hs.1, hs.2.le⟩
      have h1 : N.strand r s = (N.plaque i.1 q, 0) := by
        rw [← (hgΓ i q hq).1, hqe]
        exact hpt s hsI
      obtain ⟨e₁, top, -, hse, -⟩ := N.strand_plaque r i.1 s (hI hsI) q hq h1
      cases e₁
      · rw [show s = 0 from hse] at hs
        linarith [hs.1, hleg.nonneg, hleg.start_lt]
      · exact hs.2.ne hse
    obtain ⟨φ, hφ, hφℓ, hφup, hφrise⟩ := exists_isotopy_normal hg hginj hdet h.mem_line.1 hside
      he.1.le (fun i => by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨(hgΓ i q hq).2, hhigh i.1 i.2 q hq⟩)
      (i₀ := ⟨c, hleg.coupon_inside⟩) hcr hx hx₀.1 hleg.start_lt hleg.start_lt_one hγ hinjγ
      (fun s hs => (hderiv s (hsub hs)).1) (fun s hs => hleg.right s (hsub hs)) hleg.low
      hleg.start_height hleg.high hfree hend hatt
    refine ⟨φ, hφ, hφℓ, hφup, fun r₁ s hs hR hl => ?_⟩
    obtain ⟨rfl, hs₀⟩ := hleg.only r₁ s hs hR hl
    have hsI : s ∈ Icc s₀ 1 := ⟨hs₀, hs.2⟩
    refine ⟨_, (hderiv s hsI).2, ?_⟩
    rw [← derivWithin_isotopy_comp φ
      (uniqueDiffOn_Icc (hleg.start_lt.trans hleg.start_lt_one) s hsI)
      ((hγ s hsI).differentiableWithinAt (by simp))]
    exact hφrise s hsI
  · obtain ⟨φ, hφ, -, hφℓ, hφup⟩ := exists_isotopy_upright_sides hg hginj hdet hside
      isClosed_empty (fun _ => disjoint_empty _) (isOpen_Ioo.prod isOpen_Ioo) (fun i => by
        rintro _ ⟨q, hq, rfl⟩
        exact (hgΓ i q hq).2) one_pos
    refine ⟨φ, hφ, hφℓ 1, fun i => ?_, fun r s hs hR hl => absurd ⟨r, s, hs, hR, hl⟩ hex⟩
    obtain ⟨l, r, b', t, h1, h2, -, h3⟩ := hφup i
    exact ⟨l, r, b', t, h1, h2, h3⟩

end DefectTQFT.FRS

end
