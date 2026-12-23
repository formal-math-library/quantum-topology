import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.DeepCoord
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Family

/-!
# The pushed identification of a deeper wall is a smooth family along the link

The push of the coordinate of the link is replaced by a smooth function which, in the band, still
gives points of the link; there the new coordinate is that of the link, beyond it the inverse push
of the old one.

## Main results

* `CobordismSingularities.Extend.exists_deepFamily`: the smooth family.
-/

open Bundle Function HigherBord Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

/-- From zero to one between the levels `k` and `k + 1` of `4 * v / δ`. -/
def bandSwitch (k δ v : ℝ) : ℝ :=
  Real.smoothTransition (4 * v / δ - k)

/-- The switch is smooth. -/
theorem contDiff_bandSwitch (k δ : ℝ) : ContDiff ℝ ∞ (bandSwitch k δ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)

/-- The switch is off up to its first level, also to first order. -/
theorem bandSwitch_of_le {k δ v : ℝ} (hδ : 0 < δ) (h : 4 * v ≤ k * δ) :
    bandSwitch k δ v = 0 ∧ deriv (bandSwitch k δ) v = 0 := by
  have h0 : bandSwitch k δ v = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_iff₀ hδ).2 h))
  exact ⟨h0, IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun w =>
    h0.trans_le (Real.smoothTransition.nonneg _))⟩

/-- The switch is on from its second level, also to first order. -/
theorem bandSwitch_of_ge {k δ v : ℝ} (hδ : 0 < δ) (h : (k + 1) * δ ≤ 4 * v) :
    bandSwitch k δ v = 1 ∧ deriv (bandSwitch k δ) v = 0 := by
  have h1 : bandSwitch k δ v = 1 := Real.smoothTransition.one_of_one_le (by
    have := (le_div_iff₀ hδ).2 h
    linarith)
  exact ⟨h1, IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun w =>
    (Real.smoothTransition.le_one _).trans_eq h1.symm)⟩

/-- The derivative of the inverse push. -/
theorem hasDerivAt_pushInv {W a : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (u : ℝ) :
    HasDerivAt (pushInv W a) (pushRate W a (pushInv W a u))⁻¹ u := by
  have hc : ContDiff ℝ ∞ fun u => pushInv W (Real.sqrt a ^ 2) u :=
    (contDiff_pushInv_sq hW).comp (contDiff_const.prodMk contDiff_id)
  rw [Real.sq_sqrt ha] at hc
  have hd := (hc.differentiable (by simp) u).hasDerivAt
  have h1 := (hasDerivAt_pushLine W a (pushInv W a u)).comp u hd
  rw [show (pushLine W a) ∘ (fun u => pushInv W a u) = id from
    funext fun v => pushLine_pushInv hW ha v] at h1
  exact hd.congr_deriv (eq_inv_of_mul_eq_one_right (h1.unique (hasDerivAt_id u)))

/-- Replacing a coordinate is smooth. -/
theorem contDiff_update_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {f : E → Fin r → ℝ} {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : Fin r) :
    ContDiff ℝ ∞ fun x => update (f x) c (g x) :=
  contDiff_pi.2 fun b => by
    rcases eq_or_ne b c with rfl | hb
    · simpa using hg
    · have h := (contDiff_apply ℝ ℝ b).comp hf
      simpa [hb, Function.comp_def] using h

/-- Replacing a coordinate along a curve. -/
theorem hasDerivAt_update_apply {r : ℕ} {f : ℝ → Fin r → ℝ} {f' : Fin r → ℝ} {g : ℝ → ℝ}
    {g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (c : Fin r) :
    HasDerivAt (fun s => update (f s) c (g s)) (update f' c g') t :=
  hasDerivAt_pi.2 fun b => by
    rcases eq_or_ne b c with rfl | hb
    · simpa using hg
    · simpa [hb] using hasDerivAt_pi.1 hf b

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}
  {p : X.toStructured.Tuple m K l} {β : Fin m} {i₀ i : Fin k} {W : ℝ} {d : ExtSimplex l → ℝ}

/-- **The pushed identification is a smooth family along the link.** -/
theorem exists_deepFamily (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    (j : Fin ((i₀ : ℕ) + 1)) (hd : IsPushDepth W d)
    (hwide : ∀ z ∈ p.strata i.succ β, IsWideLink X i z.2.proj.ofTopology (4 * W))
    {q₀ : FamilyVector n l × PointVector} (hq₀ : q₀ ∈ wallSource p i (upIndex hi j) β) :
    ∃ U : Set (TotalInf n l), IsOpen U ∧ q₀.1.1 ∈ U ∧
      ∃ (r r' : ℕ) (Φ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Φ ∧
        ∀ q ∈ wallSource p i (upIndex hi j) β, q.1.1 ∈ U → q.1.2 = 0 → ∃ e u : Fin r → ℝ,
          q.2 = (extendZero r e, extendZero r u) ∧ deepIdent W d p β hi j q =
            (extendZero r' (Φ q.1.1 e), extendZero r' (fderiv ℝ (Φ q.1.1) e u)) := by
  have hW := hd.pos
  obtain ⟨δ, hδc, hδ, htr⟩ := exists_cornerTranslate hk hX hi hW (p := p) (β := β)
    (fun z hz => (hwide z hz).mono X (by linarith)) j
  have hu₀ := coord_nonneg_of_mem hX hi j hwide hW hq₀
  obtain ⟨U, hU, hqU, r₁, r₁', Ψ, hΨ, hr₁⟩ :=
    (p.2.2.2.1 i (upIndex hi j) β).choose_spec.2.2.2.2.2.2 _
      ((pushSource_mem_iff hX hi j hd hwide hu₀).2 hq₀)
  obtain ⟨r, hr, hcr⟩ : ∃ r, r₁ ≤ r ∧ radialCoord i i₀ < r :=
    ⟨max r₁ (radialCoord i i₀ + 1), le_max_left .., Nat.lt_of_succ_le (le_max_right ..)⟩
  obtain ⟨r', hr', hcr'⟩ : ∃ r', r₁' ≤ r' ∧ radialCoord k i₀ < r' :=
    ⟨max r₁' (radialCoord k i₀ + 1), le_max_left .., Nat.lt_of_succ_le (le_max_right ..)⟩
  obtain ⟨Ψ', hΨ', hpad⟩ := exists_family_ge hΨ hr hr'
  have hb₀ : q₀.1.1.2 ∈ boxFamily p.intervals := by
    obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq₀
    rw [← e]
    exact p.subset_box i.succ β hS
  obtain ⟨e₀, he₀, he₀'⟩ : ∃ e₀, 0 < e₀ ∧ e₀ < δ q₀.1.1.2 :=
    ⟨δ q₀.1.1.2 / 2, by linarith [(hδ _ hb₀).1], by linarith [(hδ _ hb₀).1]⟩
  let c : Fin r' := ⟨radialCoord k i₀, hcr'⟩
  let c' : Fin r := ⟨radialCoord i i₀, hcr⟩
  let dep : TotalInf n l → ℝ := fun s => Real.sqrt (d s.2.2)
  let G : (Fin r → ℝ) × ℝ → (Fin r → ℝ) := fun x => update x.1 c'
    (bandSwitch 1 e₀ (x.1 c' - x.2 ^ 2) * pushLine W (x.2 ^ 2) (x.1 c'))
  let F : ((Fin r → ℝ) × (Fin r' → ℝ)) × ℝ → (Fin r' → ℝ) := fun x => update x.1.2 c
    (x.1.1 c' + bandSwitch 3 e₀ (x.1.1 c' - x.2 ^ 2) *
      (pushInv W (x.2 ^ 2) (x.1.2 c) - x.1.1 c'))
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_update_apply contDiff_fst ?_ c'
    have hc : ContDiff ℝ ∞ fun x : (Fin r → ℝ) × ℝ => x.1 c' :=
      (contDiff_apply ℝ ℝ c').comp contDiff_fst
    exact ((contDiff_bandSwitch 1 e₀).comp (hc.sub (contDiff_snd.pow 2))).mul
      ((contDiff_pushLine W).comp ((contDiff_snd.pow 2).prodMk hc))
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_update_apply (contDiff_snd.comp contDiff_fst) ?_ c
    have hc : ContDiff ℝ ∞ fun x : ((Fin r → ℝ) × (Fin r' → ℝ)) × ℝ => x.1.1 c' :=
      (contDiff_apply ℝ ℝ c').comp (contDiff_fst.comp contDiff_fst)
    exact hc.add (((contDiff_bandSwitch 3 e₀).comp (hc.sub (contDiff_snd.pow 2))).mul
      (((contDiff_pushInv_sq hW).comp (contDiff_snd.prodMk
        ((contDiff_apply ℝ ℝ c).comp (contDiff_snd.comp contDiff_fst)))).sub hc))
  have hdep : Continuous dep :=
    Real.continuous_sqrt.comp (hd.continuous.comp (continuous_snd.comp continuous_snd))
  let U' : Set (TotalInf n l) :=
    U ∩ Prod.snd ⁻¹' (boxFamily p.intervals ∩ δ ⁻¹' Ioi e₀)
  refine ⟨U', hU.inter ((hδc.isOpen_inter_preimage (isOpen_boxes _) isOpen_Ioi).preimage
    continuous_snd), ⟨hqU, hb₀, he₀'⟩, r, r',
    fun s e => F ((e, Ψ' s (G (e, dep s))), dep s),
    isSmoothFamily_pre_post (hΨ'.mono inter_subset_left) hdep.continuousOn hG hF,
    fun q hq hqU' hzero => ?_⟩
  obtain ⟨hqU, hbox, hsδ⟩ := hqU'
  have hsδ : e₀ < δ q.1.1.2 := hsδ
  set D := d q.1.1.2.2 with hD
  have hD0 : 0 ≤ D := (hd.mem _).1
  have hD2 : D ≤ 2 * W := (hd.mem _).2
  have hdep2 : dep q.1.1 ^ 2 = D := Real.sq_sqrt hD0
  have hu := coord_nonneg_of_mem hX hi j hwide hW hq
  have hps := (pushSource_mem_iff hX hi j hd hwide hu).2 hq
  -- the old family at a source over `q.1`
  have hold : ∀ Q : PointVector, (q.1, Q) ∈ wallSource p i (upIndex hi j) β →
      ∃ e u : Fin r → ℝ, Q = (extendZero r e, extendZero r u) ∧
        wallFun p i (upIndex hi j) β (q.1, Q) =
          (extendZero r' (Ψ' q.1.1 e), extendZero r' (fderiv ℝ (Ψ' q.1.1) e u)) := by
    intro Q hQ
    obtain ⟨e, u, h1, h2⟩ := hr₁ (q.1, Q) hQ hqU hzero
    obtain ⟨e₁, u₁, g1, g2⟩ := hpad _ hqU e u
    exact ⟨e₁, u₁, h1.trans g1, h2.trans g2⟩
  obtain ⟨e₁, u₁, hq₁, hval⟩ := hold _ hps
  set v := q.2.1 (radialCoord i i₀) with hv
  set w := q.2.2 (radialCoord i i₀) with hw
  let e : Fin r → ℝ := update e₁ c' v
  let u : Fin r → ℝ := update u₁ c' w
  have he : q.2 = (extendZero r e, extendZero r u) := by
    have h1 := congrArg Prod.fst hq₁
    have h2 := congrArg Prod.snd hq₁
    simp only [pushPair] at h1 h2
    refine Prod.ext ?_ ?_ <;> simp only [e, u, extendZero_update_fin, c']
    · rw [← h1, update_idem, hv, update_eq_self]
    · rw [← h2, update_idem, hw, update_eq_self]
  refine ⟨e, u, he, ?_⟩
  -- the derivative along the line
  let gd : ℝ := deriv (bandSwitch 1 e₀) (v - D) * w * pushLine W D v +
    bandSwitch 1 e₀ (v - D) * (pushRate W D v * w)
  have hec : e c' = v := update_self ..
  have huc : u c' = w := update_self ..
  have hlv : HasDerivAt (fun t : ℝ => (e + t • u) c') w 0 := by
    simpa [hec, huc] using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add v
  have hline : HasDerivAt (fun t : ℝ => e + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add e
  have hsw : ∀ κ : ℝ, HasDerivAt (fun t : ℝ => bandSwitch κ e₀ ((e + t • u) c' - D))
      (deriv (bandSwitch κ e₀) (v - D) * w) 0 := by
    intro κ
    have h := ((contDiff_bandSwitch κ e₀).differentiable (by simp) (v - D)).hasDerivAt
    exact HasDerivAt.comp_of_eq (h₂ := bandSwitch κ e₀) 0 h (hlv.sub_const D) (by simp [hec])
  have hGl : HasDerivAt (fun t : ℝ => G (e + t • u, dep q.1.1)) (update u c' gd) 0 := by
    simp only [G, hdep2]
    refine hasDerivAt_update_apply hline ?_ c'
    have hP : HasDerivAt (fun t : ℝ => pushLine W D ((e + t • u) c')) (pushRate W D v * w) 0 :=
      HasDerivAt.comp_of_eq (h₂ := pushLine W D) 0 (hasDerivAt_pushLine W D v) hlv (by simp [hec])
    exact ((hsw 1).mul hP).congr_deriv (by simp [gd, hec])
  have hG0 : G (e, dep q.1.1) = update e c' (bandSwitch 1 e₀ (v - D) * pushLine W D v) := by
    simp only [G, hdep2, hec]
  have hYl := ((hΨ'.1 _ hqU).differentiable (by simp) (G (e + (0 : ℝ) • u, dep q.1.1))
    ).hasFDerivAt.comp_hasDerivAt 0 hGl
  simp only [zero_smul, add_zero] at hYl
  set g := bandSwitch 1 e₀ (v - D) * pushLine W D v with hg
  set dy := fderiv ℝ (Ψ' q.1.1) (G (e, dep q.1.1)) (update u c' gd) with hdy
  set y := Ψ' q.1.1 (G (e, dep q.1.1)) with hy
  have hPI : HasDerivAt (fun t : ℝ => pushInv W D (Ψ' q.1.1 (G (e + t • u, dep q.1.1)) c))
      ((pushRate W D (pushInv W D (y c)))⁻¹ * dy c) 0 :=
    HasDerivAt.comp_of_eq (h₂ := pushInv W D) 0 (hasDerivAt_pushInv hW hD0 (y c))
      (hasDerivAt_pi.1 hYl c) (by simp [y])
  let hn : ℝ := w + (deriv (bandSwitch 3 e₀) (v - D) * w * (pushInv W D (y c) - v) +
    bandSwitch 3 e₀ (v - D) * ((pushRate W D (pushInv W D (y c)))⁻¹ * dy c - w))
  have hFl : HasDerivAt (fun t : ℝ =>
      F ((e + t • u, Ψ' q.1.1 (G (e + t • u, dep q.1.1))), dep q.1.1)) (update dy c hn) 0 := by
    simp only [F, hdep2]
    refine hasDerivAt_update_apply hYl ?_ c
    exact (hlv.add ((hsw 3).mul (hPI.sub hlv))).congr_deriv (by simp [hn, hec, y])
  have hΦd : fderiv ℝ (fun x => F ((x, Ψ' q.1.1 (G (x, dep q.1.1))), dep q.1.1)) e u =
      update dy c hn :=
    fderiv_apply_eq_of_hasDerivAt_line ((hF.comp ((contDiff_id.prodMk ((hΨ'.1 _ hqU).comp
      (hG.comp (contDiff_id.prodMk contDiff_const)))).prodMk contDiff_const)).differentiable
        (by simp) e) hFl
  have hΦ0 : F ((e, y), dep q.1.1) =
      update y c (v + bandSwitch 3 e₀ (v - D) * (pushInv W D (y c) - v)) := by
    simp only [F, hdep2, hec]
  show deepIdent W d p β hi j q = (extendZero r' (F ((e, y), dep q.1.1)),
    extendZero r' (fderiv ℝ (fun x => F ((x, Ψ' q.1.1 (G (x, dep q.1.1))), dep q.1.1)) e u))
  rw [hΦd, hΦ0, extendZero_update_fin, extendZero_update_fin]
  rcases lt_or_ge (4 * (v - D)) (3 * e₀) with hv3 | hv3
  · -- in the band: the smoothed push gives a point of the link
    obtain ⟨hs3, hs3'⟩ := bandSwitch_of_le he₀ hv3.le
    have hvδ : v - D < δ q.1.1.2 := by linarith
    obtain ⟨-, hid⟩ := deepFun_of_lt hX hi j hd hwide hδ htr hq (by rw [← hD]; linarith)
    have hg0 : 0 ≤ g ∧ g < δ q.1.1.2 := by
      rcases le_or_gt (v - D) 0 with h0 | h0
      · rw [hg, (bandSwitch_of_le he₀ (k := 1) (v := v - D) (by linarith)).1, zero_mul]
        exact ⟨le_rfl, (hδ _ hbox).1⟩
      · have hv3W : v ≤ 3 * W := by linarith [(hδ _ hbox).2]
        rw [hg, pushLine_of_le hW hv3W]
        refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) h0.le, lt_of_le_of_lt ?_ hvδ⟩
        exact mul_le_of_le_one_left h0.le (Real.smoothTransition.le_one _)
    have hlt : (pushSource (radialCoord i i₀) W d q).2.1 (radialCoord i i₀) < δ q.1.1.2 := by
      rw [pushSource, pushPair_fst_apply, ← hv, ← hD, push,
        pushLine_of_le hW (by linarith [(hδ _ hbox).2])]
      exact max_lt (hδ _ hbox).1 hvδ
    obtain ⟨-, -, -, htr'⟩ := htr _ hps hlt
    obtain ⟨hm, hmv⟩ := htr' g gd hg0.1 hg0.2
    obtain ⟨e₂, u₂, h2, h2v⟩ := hold _ hm
    have he₂ : e₂ = G (e, dep q.1.1) := extendZero_injective r (by
      rw [hG0, extendZero_update_fin, ← show q.2.1 = extendZero r e from congrArg Prod.fst he,
        ← show update _ _ g = extendZero r e₂ from congrArg Prod.fst h2]
      simp [pushSource, pushPair, c'])
    have hu₂ : u₂ = update u c' gd := extendZero_injective r (by
      rw [extendZero_update_fin, ← show q.2.2 = extendZero r u from congrArg Prod.snd he,
        ← show update _ _ gd = extendZero r u₂ from congrArg Prod.snd h2]
      simp [pushSource, pushPair, c'])
    subst he₂ hu₂
    have hy' := hmv.symm.trans h2v
    rw [hid, ← hv, ← hw]
    simp only [hn, hs3, hs3', zero_mul, add_zero, c]
    refine Prod.ext ?_ ?_
    · show update _ _ v = update (extendZero r' y) _ v
      rw [show extendZero r' y = _ from (congrArg Prod.fst hy').symm, update_idem]
    · show update _ _ w = update (extendZero r' dy) _ w
      rw [show extendZero r' dy = _ from (congrArg Prod.snd hy').symm, update_idem]
  · -- beyond: the smoothed push is the push
    obtain ⟨hs1, hs1'⟩ := bandSwitch_of_ge he₀ (k := 1) (v := v - D) (by linarith)
    have hDv : D < v := by linarith
    have hge : g = push W D v := by rw [hg, hs1, one_mul, push_of_le hD0 hDv.le]
    have hgde : gd = pushRate W D v * w := by simp [gd, hs1, hs1']
    have hG1 : G (e, dep q.1.1) = e₁ := by
      refine extendZero_injective r ?_
      rw [hG0, extendZero_update_fin, ← show q.2.1 = extendZero r e from congrArg Prod.fst he,
        hge, ← show (pushSource (radialCoord i i₀) W d q).2.1 = extendZero r e₁ from
          congrArg Prod.fst hq₁]
      simp [pushSource, pushPair, c', hv, hD]
    have hu1 : update u c' gd = u₁ := by
      refine extendZero_injective r ?_
      rw [extendZero_update_fin, ← show q.2.2 = extendZero r u from congrArg Prod.snd he,
        hgde, ← show (pushSource (radialCoord i i₀) W d q).2.2 = extendZero r u₁ from
          congrArg Prod.snd hq₁]
      simp [pushSource, pushPair, c', hv, hw, hD]
    have hye : wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q) =
        (extendZero r' y, extendZero r' dy) := by
      refine hval.trans ?_
      rw [hy, hdy, hG1, hu1]
    have hyc : (extendZero r' y) (radialCoord k i₀) = y c ∧
        (extendZero r' dy) (radialCoord k i₀) = dy c := by
      simp [extendZero, c, hcr']
    have hid : deepIdent W d p β hi j q =
        (update (extendZero r' y) (radialCoord k i₀) (pushInv W D (y c)),
          update (extendZero r' dy) (radialCoord k i₀)
            ((pushRate W D (pushInv W D (y c)))⁻¹ * dy c)) := by
      rw [deepIdent, deepFun, deepCoord, ← hv, ← hD, if_neg (not_le.2 hDv), hye]
      simp only [hyc.1, hyc.2]
    have hfix : (bandSwitch 3 e₀ (v - D) = 1 ∧ deriv (bandSwitch 3 e₀) (v - D) = 0) ∨
        (pushInv W D (y c) = v ∧ (pushRate W D (pushInv W D (y c)))⁻¹ * dy c = w) := by
      rcases le_or_gt e₀ (v - D) with h4 | h4
      · exact Or.inl (bandSwitch_of_ge he₀ (by linarith))
      · obtain ⟨-, hb⟩ := deepFun_of_lt hX hi j hd hwide hδ htr hq (by rw [← hv, ← hD]; linarith)
        rw [hid, hye] at hb
        have h1 := congrArg (fun z : PointVector => z.1 (radialCoord k i₀)) hb
        have h2 := congrArg (fun z : PointVector => z.2 (radialCoord k i₀)) hb
        simp only [update_self] at h1 h2
        exact Or.inr ⟨h1, h2⟩
    rw [hid]
    refine Prod.ext (congrArg (update (extendZero r' y) (radialCoord k i₀)) ?_)
      (congrArg (update (extendZero r' dy) (radialCoord k i₀)) ?_) <;>
      rcases hfix with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; ring
    · rw [h1]; ring
    · simp only [hn, h1, h2]; ring
    · simp only [hn, h2]; rw [h1]; ring

end CobordismSingularities.Extend
