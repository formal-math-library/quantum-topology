/-
The choices of a separated upright position with the facts of the picture of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.InnerLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FreshLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.TurnedLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RayOrder
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Facts

/-!
# The choices of a separated position

The constants of a picture of two layers are chosen one after the other: the width about the
places, the radius of the turnings, the exponent, the weights, the ends of the legs and the
separation.  The heights of the coupons and of the legs up to their faces then fill a closed
interval above one half, and the levels of times are chosen about their times for a level of the
band that is steep enough at the end.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_legFacts`: the facts of the picture can be met.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- Finitely many curves in an open interval over a compact set stay in a closed one. -/
theorem exists_Icc_of_mapsTo_Ioo {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hs : IsCompact s) {a b : ℝ} (hab : a < b) (hf : ∀ i, ContinuousOn (f i) s)
    (h : ∀ i, MapsTo (f i) s (Ioo a b)) :
    ∃ lo hi, a < lo ∧ hi < b ∧ ∀ i, MapsTo (f i) s (Icc lo hi) := by
  set K := insert ((a + b) / 2) (⋃ i, f i '' s)
  have hK : IsCompact K := (isCompact_iUnion fun i => hs.image_of_continuousOn (hf i)).insert _
  have hsub : K ⊆ Ioo a b := insert_subset ⟨by linarith, by linarith⟩
    (iUnion_subset fun i => (h i).image_subset)
  refine ⟨sInf K, sSup K, (hsub (hK.sInf_mem (insert_nonempty _ _))).1,
    (hsub (hK.sSup_mem (insert_nonempty _ _))).2, fun i t ht => ?_⟩
  have hm : f i t ∈ K := mem_insert_of_mem _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  exact ⟨csInf_le hK.bddBelow hm, le_csSup hK.bddAbove hm⟩

/-- A place between two places on one side of a gap is on that side of it. -/
theorem gap_of_mem_uIcc {y₀ y₁ y p w : ℝ} {Q : Prop} (hy : y ∈ uIcc y₀ y₁)
    (h₀ : 2 * w < |y₀ - p| ∧ (y₀ < p ↔ Q)) (h₁ : 2 * w < |y₁ - p| ∧ (y₁ < p ↔ Q)) :
    2 * w < |y - p| ∧ (y < p ↔ Q) := by
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨h₁, e₁⟩ := h₁
  obtain ⟨hl, hu⟩ := hy
  by_cases hQ : Q
  · have a₀ := e₀.2 hQ
    have a₁ := e₁.2 hQ
    rw [abs_of_neg (sub_neg.2 a₀)] at h₀
    rw [abs_of_neg (sub_neg.2 a₁)] at h₁
    have hy : y < p := hu.trans_lt (max_lt a₀ a₁)
    refine ⟨?_, iff_of_true hy hQ⟩
    rw [abs_of_neg (sub_neg.2 hy)]
    rcases le_max_iff.1 hu with h | h <;> linarith
  · have a₀ : p ≤ y₀ := not_lt.1 fun h => hQ (e₀.1 h)
    have a₁ : p ≤ y₁ := not_lt.1 fun h => hQ (e₁.1 h)
    rw [abs_of_nonneg (sub_nonneg.2 a₀)] at h₀
    rw [abs_of_nonneg (sub_nonneg.2 a₁)] at h₁
    have hy : p ≤ y := (le_min a₀ a₁).trans hl
    refine ⟨?_, iff_of_false hy.not_gt hQ⟩
    rw [abs_of_nonneg (sub_nonneg.2 hy)]
    rcases min_le_iff.1 hl with h | h <;> linarith

/-- A sign times a coordinate with the derivative of that sign does not fall. -/
theorem le_of_signed_deriv {o : ℝ} {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t ∧ 0 < o * f' t) : o * f a ≤ o * f b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => o * f u) (o * f' t) t :=
    fun t ht => (hf t ht).1.const_mul o
  refine (strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_).monotoneOn
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [(hd t (interior_subset ht)).deriv]
  exact (hf t (interior_subset ht)).2

/-- Finitely many times that tend to one half from below at the end cross a common level late,
past given places and before a common one. -/
theorem exists_crossLevel {ι : Type*} [Finite ι] {v : ι → ℝ → ℝ} {t₁ : ι → ℝ} {a q : ℝ}
    (ha : a < 1) (ht₁ : ∀ i, t₁ i < 1) (hq : q < 1 / 2) (hv : ∀ i, ContinuousOn (v i) (Ico a 1))
    (hlt : ∀ i, ∀ t ∈ Ico a 1, v i t < 1 / 2)
    (hlim : ∀ i, Tendsto (v i) (𝓝[<] 1) (𝓝 (1 / 2))) :
    ∃ fin t₀ s₀ : ℝ, q < fin ∧ fin < 1 / 2 ∧ a ≤ t₀ ∧ s₀ < 1 ∧ (∀ i, t₁ i ≤ t₀) ∧
      ∀ i, ∃ t₂, t₀ < t₂ ∧ t₂ < s₀ ∧ v i t₂ = fin := by
  obtain ⟨t₀, ht₀, ht₀i⟩ : ∃ t₀ ∈ Ico a 1, ∀ i, t₁ i ≤ t₀ :=
    (Eventually.and (Ico_mem_nhdsLT ha : Ico a 1 ∈ 𝓝[<] (1 : ℝ))
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Ici_mem_nhds (ht₁ i)))).exists
  obtain ⟨fin, ⟨hqfin, hfin⟩, hvfin⟩ : ∃ fin ∈ Ioo q (1 / 2), ∀ i, v i t₀ < fin :=
    (Eventually.and (Ioo_mem_nhdsLT hq : Ioo q (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ))
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Ioi_mem_nhds (hlt i t₀ ht₀)))).exists
  have hcross : ∀ i, ∃ t₂ ∈ Ioo t₀ 1, v i t₂ = fin := fun i => by
    obtain ⟨t', ht', hbig⟩ := (Eventually.and (Ioo_mem_nhdsLT ht₀.2 : Ioo t₀ 1 ∈ 𝓝[<] (1 : ℝ))
      ((hlim i).eventually (Ioi_mem_nhds hfin))).exists
    obtain ⟨t₂, ht₂, e⟩ := intermediate_value_Ioo ht'.1.le
      ((hv i).mono fun t ht => ⟨ht₀.1.trans ht.1, ht.2.trans_lt ht'.2⟩) ⟨hvfin i, hbig⟩
    exact ⟨t₂, ⟨ht₂.1, ht₂.2.trans ht'.2⟩, e⟩
  choose t₂ ht₂ he using hcross
  obtain ⟨s₀, ⟨-, hs₀⟩, hs₀i⟩ : ∃ s₀ ∈ Ioo a 1, ∀ i, t₂ i < s₀ :=
    (Eventually.and (Ioo_mem_nhdsLT ha : Ioo a 1 ∈ 𝓝[<] (1 : ℝ))
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Ioi_mem_nhds (ht₂ i).2))).exists
  exact ⟨fin, t₀, s₀, hqfin, hfin, ht₀.1, hs₀, ht₀i, fun i => ⟨_, (ht₂ i).1, hs₀i i, he i⟩⟩

/-- A place between two others in the sense of a sign keeps their bound on that side. -/
theorem shared_place {o w y₀ y₁ y p : ℝ} (ho : o = 1 ∨ o = -1) (h₀ : o * y₀ ≤ o * y)
    (h₁ : o * y ≤ o * y₁) (ha : 2 * w < o * (y₀ - p)) :
    2 * w < o * (y - p) ∧ y ∈ uIcc y₀ y₁ := by
  refine ⟨by rw [mul_sub] at ha ⊢; linarith, ?_⟩
  rcases ho with rfl | rfl
  · exact mem_uIcc_of_le (by linarith) (by linarith)
  · exact mem_uIcc_of_ge (by linarith) (by linarith)

/-- A place beyond all strands is beyond their gaps, and on one side of each. -/
theorem rim_place {g : ℕ} {o y w : ℝ} (ho : o = 1 ∨ o = -1) (hw : w < rayGap g)
    (hm : ∀ s : RegionStrand g,
      |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 < o * (y - 1 / 2)) :
    (∀ s : RegionStrand g,
      |rayPlace s - 1 / 2| + rayGap g + straightScale (g + 2) / 15 < o * (y - 1 / 2) ∧
        2 * w < o * (y - rayPlace s) ∧ 2 * w < |y - rayPlace s|) ∧
    ∀ s s' : RegionStrand g, s ≠ s' → 0 ≤ o * (rayPlace s - rayPlace s') →
      (y < rayPlace s' ↔ rayPlace s < rayPlace s') := by
  have hsc := straightScale_pos (g + 2)
  have hgap : rayGap g = straightScale (g + 2) / 22500 := rfl
  have hfar : ∀ s, 2 * w < o * (y - rayPlace s) := fun s => by
    have h := hm s
    rcases ho with rfl | rfl
    · linarith [le_abs_self (rayPlace s - 1 / 2)]
    · linarith [neg_abs_le (rayPlace s - 1 / 2)]
  refine ⟨fun s => ⟨by linarith [hm s], hfar s, ?_⟩, fun s s' hne hord => ?_⟩
  · refine (hfar s).trans_le ((le_abs_self _).trans_eq ?_)
    rcases ho with rfl | rfl <;> simp [abs_sub_comm]
  · have hs := rayGap_sep hne
    have hpos := rayGap_pos g
    have := hfar s'
    rcases ho with rfl | rfl
    · have := hm s'
      exact iff_of_false (by linarith [le_abs_self (rayPlace s' - 1 / 2)]) (by linarith)
    · have := hm s'
      rw [abs_of_nonpos (a := rayPlace s - rayPlace s') (by linarith)] at hs
      exact iff_of_true (by linarith [neg_abs_le (rayPlace s' - 1 / 2)]) (by linarith)

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}

/-- The height of a leg is continuous up to its face. -/
theorem LayerSeparation.continuousOn_legHeight (S : LayerSeparation P d w₁ w₂ σ)
    {a b : Fin (doubleCollar hδ hK).card × Fin 4} (h : (doubleCollar hδ hK).mate a = some b) :
    ContinuousOn (S.legHeight a) (Icc (0 : ℝ) 2) := fun _ ht =>
  ((continuous_subtype_val.comp
    (BordismB.cylinderDiffeomorph (atomSurface g).surface).continuous.fst).continuousAt.comp
    (S.move.continuous.continuousAt.comp
      (P.contMDiffAt_legPlace h ht).continuousAt)).continuousWithinAt

/-- A side leg at `19 / 20` is at a ray coordinate between two fifths and one half. -/
theorem sideLeg_ratio (P : LayerPosition A N Ks ε η r₀) (x : RegionIndex g) (right : Bool) :
    let q := layerScreen (regionAbove x) (P.twist x (DualModel.leg (sideLeg x right) (19 / 20)))
    q.2.1 / (1 + outward (regionAbove x) * q.1) = outward right * (383 / 817) := by
  intro q
  simp only [q, eq_leg_of_le (P.isTwist x) _ le_rfl,
    layerScreen_sideLeg x right (show (4 / 5 : ℝ) ≤ 19 / 20 by norm_num), sideEnd,
    Prod.smul_mk, smul_eq_mul]
  cases regionAbove x <;> cases right <;> norm_num [outward]

/-- **The facts of the picture of two layers can be met**: for every small width about the places,
every small radius of the turnings and every large exponent there are a position, a separation, a
level of the band and levels of times with them. -/
theorem eventually_exists_legFacts (g : ℕ) {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : IsPlanePath fanDomain R)
    (hR₁ : ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
      ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z))) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)},
      (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
        (A : RegionCollar hδ hK),
      ∃ (ε η d w₁ w₂ σ : ℝ) (P : LayerPosition A N 1 ε η r) (S : LayerSeparation P d w₁ w₂ σ)
        (μ : ℝ) (cl : ℝ → ℝ) (hc : IsBandLevel g μ cl) (lev p q η' fin : ℝ) (φ : ℝ → ℝ),
        0 < μ ∧ S.LegFacts R hc w lev p q η' fin φ := by
  filter_upwards [eventually_rayOrder g, self_mem_nhdsWithin]
    with w ⟨hwgap, hside, hrim, hnear⟩ (hw : 0 < w)
  obtain ⟨ρ, hρ, hρw⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hnear)
  filter_upwards [eventually_all.2 fun a : Bool × Bool =>
      eventually_turnedLeg_place a.1 a.2 (K := (1 : ℝ)) hρ,
    eventually_exists_layerPosition (le_refl (1 : ℝ)),
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))]
    with r hplace hpos hr
  filter_upwards [eventually_innerLeg g, eventually_rimLeg g, eventually_rimLeg_height g,
    eventually_stemLeg g, eventually_freshLeg g, eventually_turnedLeg g]
    with N hI hII hIIh hIII hIV hV
  intro δ hN hδ hK A
  -- the weights, the ends of the legs and the separation
  obtain ⟨w₁, ⟨hII, hIIh⟩, hw₁, hw₁'⟩ := ((hII.and hIIh).and
    (Ioo_mem_nhdsLT (show (33 / 50 : ℝ) < 2 / 3 by norm_num))).exists
  have hw₂ : (w₁ + 2 / 3) / 2 ∈ Ioo w₁ (2 / 3) := ⟨by linarith, by linarith⟩
  set w₂ := (w₁ + 2 / 3) / 2
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioc (0 : ℝ) (1 / 25) :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨ε, hI, hII, hIIh, hε⟩ := ((hI w₁ w₂ hw₁.le hw₂.1 hw₂.2).and
    ((hII w₂ hw₂).and ((hIIh w₂ hw₂).and hsmall))).exists
  obtain ⟨η, hI, hII, hIIh, hη⟩ := (hI.and (hII.and (hIIh.and hsmall))).exists
  obtain ⟨P⟩ := hpos hN A hε.1 hη.1
  obtain ⟨σ, hIII, hσ⟩ := ((hIII hN P hw w₁ w₂ (by linarith) hw₂.1 hw₂.2.le).and
    self_mem_nhdsWithin).exists
  obtain ⟨d, hIII, ⟨S⟩, hd⟩ := (hIII.and ((P.eventually_exists_separation hN
    (show 1 / 2 ≤ w₁ by linarith) hw₂.1 hw₂.2.le hσ).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)))).exists
  have hθ : ∃ p, S.threshold p = 5 / 6 - d :=
    ⟨_, S.layer_height (.inr (0, false)) true (0, 0) (by simp [unitSquare])⟩
  set T := doubleCollar hδ hK
  set f := S.height (5 / 6 - d)
  obtain ⟨cl₀, hc₀⟩ := exists_isBandLevel (g := g) one_pos
  -- the screens of the legs
  have hscr := fun x c j t ht => (hV w₁ w₂ hw₁.le hN P hη.2 hr S hd.1 hR₁ hc₀ x c).2.2.2.1 j t ht
  have holdscr := fun x c => (hV w₁ w₂ hw₁.le hN P hη.2 hr S hd.1 hR₁ hc₀ x c).2.2.2.2.1
  obtain ⟨W₁, W₂, hW₁, -, hWmaps⟩ := exists_Icc_of_mapsTo_Ioo isCompact_Icc
    (show -(1 / 4) < (1 / 12 : ℝ) by norm_num) (s := Icc (0 : ℝ) (19 / 20))
    (f := fun (i : RegionIndex g × Fin 4) t =>
      (layerScreen (regionAbove i.1) (P.twist i.1 (DualModel.leg i.2 t))).2.2)
    (fun i => ((layerScreen (regionAbove i.1)).continuous.comp ((P.twist i.1).continuous.comp
      (DualModel.contDiff_leg i.2).continuous)).snd.snd.continuousOn)
    (fun i t ht => (hscr i.1 false i.2 t ⟨ht.1, by linarith [ht.2]⟩).2.2.2.2.1 ht.2)
  set W₀ := min W₁ (-(1 / 8))
  have hW₀ : -(1 / 4) < W₀ := lt_min hW₁ (by norm_num)
  have hW₀' : W₀ ≤ -(1 / 8) := min_le_right _ _
  have hWleg : ∀ x j, ∀ t ∈ Icc (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
      (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 ∈ Icc W₀ (1 / 12) := by
    intro x j t ht hjt
    refine ⟨?_, (hscr x false j t ht).1.2⟩
    rcases le_or_gt t (19 / 20) with h | h
    · exact (min_le_left _ _).trans (hWmaps (x, j) ⟨ht.1, h⟩).1
    · obtain rfl := hjt.resolve_right h.not_ge
      rw [holdscr x false t ⟨h.le, ht.2⟩]
      simp only [Prod.smul_snd, smul_eq_mul]
      linarith
  -- the legs at their faces
  have hmate : ∀ x c right, ∃ b, T.mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b := by
    intro x c right
    cases hx : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with
    | none => exact ⟨_, (mate_sideLeg x c right).2 hx⟩
    | some y => exact ⟨_, (mate_sideLeg x c right).1 y.1 y.2 hx⟩
  have hsidemem : ∀ x c right, ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Ioo (1 / 2 : ℝ) 1 := by
    intro x c right t ht
    cases hx : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with
    | none => exact hIIh hN P S hd.1 hd.2 x c right hx t ht
    | some y =>
      obtain ⟨b, hb⟩ := hmate x c right
      have h := (hI hN P S hd.1 hd.2 hR hR₁ hc₀ x c right b (by rw [hx]; rfl) hb).2 t ht
      exact ⟨h.1, h.2.1⟩
  obtain ⟨lo, hi, hlo, hhi, hmaps⟩ := exists_Icc_of_mapsTo_Ioo isCompact_Icc
    (show (1 / 2 : ℝ) < 1 by norm_num) (s := Icc (19 / 20 : ℝ) 1)
    (f := fun i : RegionIndex g × Bool × Bool =>
      S.legHeight (layerTetrahedron hδ hK i.1 i.2.1, sideLeg i.1 i.2.2))
    (fun i => (S.continuousOn_legHeight (hmate i.1 i.2.1 i.2.2).choose_spec).mono
      (Icc_subset_Icc (by norm_num) (by norm_num)))
    (fun i => hsidemem i.1 i.2.1 i.2.2)
  -- the range of heights
  obtain ⟨p₀, hp₀⟩ := hθ
  obtain ⟨-, hfpos, -, -, -⟩ := S.height_smooth p₀
  rw [hp₀] at hfpos
  have hfmono : Monotone f := (strictMono_of_deriv_pos hfpos).monotone
  obtain ⟨hf₁, hf₁', hf₁''⟩ := S.half_lt_height hd.1 hp₀ (show (5 / 6 : ℝ) ∈ Icc (5 / 6 : ℝ) 1 by
    norm_num)
  obtain ⟨hf₂, -, hf₂'⟩ := S.half_lt_height hd.1 hp₀
    (show 7 / 8 - W₀ / 2 ∈ Icc (5 / 6 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  set hlo' := min lo (f (5 / 6))
  set hhi' := max hi (f (7 / 8 - W₀ / 2))
  have hlo'' : 1 / 2 < hlo' := lt_min hlo hf₁
  have hhi'' : hhi' < 1 := max_lt hhi (hf₂' (by linarith))
  have hfW : ∀ W ∈ Icc W₀ (1 / 12), f (7 / 8 - W / 2) ∈ Icc hlo' hhi' := fun W hW =>
    ⟨(min_le_right _ _).trans (hfmono (by linarith [hW.2])),
      (hfmono (by linarith [hW.1])).trans (le_max_right _ _)⟩
  have hsideh : ∀ x c right, ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Icc hlo' hhi' :=
    fun x c right t ht => ⟨(min_le_left _ _).trans (hmaps (x, c, right) ht).1,
      (hmaps (x, c, right) ht).2.trans (le_max_left _ _)⟩
  have hlohi : hlo' ≤ hhi' := (hfW (1 / 12) ⟨by linarith, le_rfl⟩).1.trans
    (hfW (1 / 12) ⟨by linarith, le_rfl⟩).2
  have hlo1 : hlo' < 1 := hlohi.trans_lt hhi''
  -- the levels of times
  set bh := heightTime cl₀ hlo'
  set bm := heightTime cl₀ (1 / 2)
  have hbb : bm < bh :=
    strictMonoOn_heightTime hc₀ ⟨by norm_num, by norm_num⟩ ⟨by linarith, hlo1.le⟩ hlo''
  have hbh : bh < 1 / 2 := heightTime_lt_half hc₀ ⟨by linarith, hlo1⟩
  have hbm : 0 ≤ bm := heightTime_nonneg _ _
  set p := bm + 2 * (bh - bm) / 3 with hpdef
  have hp : 0 ≤ p ∧ p < bh := ⟨by linarith, by linarith⟩
  set η' := min (cl₀ (1 / 2)) (edge * (1 - 4 * p ^ 2))
  have hη' : 0 < η' := by
    refine lt_min (hc₀.one ▸ hc₀.strictAntiOn ⟨by norm_num, by norm_num⟩
      (right_mem_Icc.2 zero_le_one) (by norm_num)) (mul_pos edge_pos ?_)
    nlinarith
  -- the level of the band
  obtain ⟨e, hII, hlift, he⟩ := ((hII hN P S hd.1 hd.2 hR hR₁ hlo' ⟨hlo'', hlo1⟩
    (fun x c right _ t ht => (hsideh x c right t ht).1) hc₀).and
    ((eventually_lifted_lt hc₀ hlo'' (half_pos hη')).and
      (Ioc_mem_nhdsGT (one_pos (α := ℝ))))).exists
  obtain ⟨cl, hc, hclo, hchi⟩ := hc₀.exists_lifted hlo'' hlo1 he.1 he.2
  have hbm' : heightTime cl (1 / 2) = bm := by simp only [heightTime, bm, hclo _ le_rfl]
  have hp_lt : ∀ h ∈ Icc hlo' 1, p < heightTime cl h := fun h hh => hp.2.trans_le
    (((strictMonoOn_heightTime hc₀).monotoneOn ⟨by linarith, hlo1.le⟩ ⟨by linarith [hh.1], hh.2⟩
      hh.1).trans (heightTime_le_lifted hc₀ he.1.le he.2 ⟨hlo''.trans_le hh.1, hh.2⟩ (hchi h hh)))
  have hq₀ : max p (heightTime cl hhi') < 1 / 2 :=
    max_lt (hp.2.trans hbh) (heightTime_lt_half hc ⟨by linarith, hhi''⟩)
  set q := (max p (heightTime cl hhi') + 1 / 2) / 2 with hqdef
  have hpq : p < q := by linarith [le_max_left p (heightTime cl hhi')]
  have hband : ∀ h ∈ Icc hlo' hhi', heightTime cl h ∈ Ioo p q := fun h hh =>
    ⟨hp_lt h ⟨hh.1, hh.2.trans hhi''.le⟩,
      ((strictMonoOn_heightTime hc).monotoneOn ⟨by linarith [hh.1], hh.2.trans hhi''.le⟩
        ⟨by linarith, hhi''.le⟩ hh.2).trans_lt
        (by linarith [le_max_right p (heightTime cl hhi')])⟩
  have hτW : ∀ c, ∀ W ∈ Icc W₀ (1 / 12), sheetTime c (layerTime f cl c W) ∈ Ioo p q :=
    fun c W hW => (sheetTime_heightTime c rfl).1 ▸ hband _ (hfW W hW)
  -- the legs on the screen
  have hturn := fun x c => hV w₁ w₂ hw₁.le hN P hη.2 hr S hd.1 hR₁ hc x c
  have hview : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
      S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) t = screenPoint x (layerTime f cl c)
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))) := by
    intro x c j t ht hjt
    rcases ht.2.lt_or_eq with h | rfl
    · exact ((hturn x c).2.1 j t ⟨ht.1, h⟩ hjt).2.eq_of_nhds
    · obtain rfl := hjt.resolve_right (by norm_num)
      exact (hturn x c).2.2.1
  have hscreen : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
      sheetTime c (S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) t).2.2 ∈ Ioo p q :=
    fun x c j t ht hjt => by
      rw [hview x c j t ht hjt]
      exact hτW c _ (hWleg x j t ht hjt)
  -- the legs towards the ends
  have hfresh := fun x c => hIV w₁ w₂ hw₁.le hw₂.1 hw₂.2 hN P hη.2 hε.2 S hd.1 hd.2 hR hR₁ hc x c
  have hrise : ∀ x c, ∀ t ∈ Ico (19 / 20 : ℝ) 1, p < sheetTime c
      (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) t).2.2 := by
    intro x c t ht
    have hle := le_of_signed_deriv (o := outward c) ht.1 fun u hu => by
      obtain ⟨-, -, hsm, -, -, hd', -⟩ := (hfresh x c).1 u ⟨hu.1, hu.2.trans_lt ht.2⟩
      exact ⟨GaussLinking.hasDerivAt_c3 (hsm.differentiableAt (by simp)).hasDerivAt, hd'⟩
    have h₀ := (hscreen x c (freshLeg x) (19 / 20) ⟨by norm_num, by norm_num⟩ (.inr le_rfl)).1
    simp only [sheetTime, mul_sub] at h₀ hle ⊢
    linarith
  choose t₁ ht₁ hend using fun i : RegionIndex g × Bool => (hfresh i.1 i.2).2.2
  set v := fun (i : RegionIndex g × Bool) t => sheetTime i.2
    (S.legView (R 1) hc (layerTetrahedron hδ hK i.1 i.2, freshLeg i.1) t).2.2
  obtain ⟨fin, t₀, s₀, hqfin, hfin, ht₀a, hs₀, ht₀i, hcross⟩ :=
    exists_crossLevel (v := v) (t₁ := t₁) (a := (24 / 25 : ℝ)) (by norm_num) (fun i => (ht₁ i).2)
      (show q < 1 / 2 by linarith)
      (fun i t ht => (continuousAt_const.mul ((((hfresh i.1 i.2).1 t
        ⟨by linarith [ht.1], ht.2⟩).2.2.1.continuousAt.snd.snd).sub
          continuousAt_const)).continuousWithinAt)
      (fun i t ht => by
        obtain ⟨h₁, h₂, -, -, htime, -⟩ := (hfresh i.1 i.2).1 t ⟨by linarith [ht.1], ht.2⟩
        show sheetTime _ _ < _
        rw [(sheetTime_heightTime i.2 htime).1]
        exact heightTime_lt_half hc ⟨by linarith, h₂⟩)
      (fun ⟨x, c⟩ => by
        have h := (((hfresh x c).2.1).sub_const (1 / 2)).const_mul (outward c)
        have e : outward c * (outward c * (1 / 2)) = 1 / 2 := by
          cases c <;> norm_num [outward]
        rwa [add_sub_cancel_left, e] at h)
  choose t₂ ht₂ hs₀i hfin₂ using hcross
  obtain ⟨φ, hφ, hφid, hφle, hφd, hφ1⟩ :=
    exists_slowed (show (24 / 25 : ℝ) < 1 by norm_num) hs₀
  have hband₂ := fun c => layerTime_band S hd.1 ⟨p₀, hp₀⟩ hc c
  refine ⟨ε, η, d, w₁, w₂, σ, P, S, _, cl, hc, bm + (bh - bm) / 3, p, q, η', fin, φ,
    mul_pos one_pos he.1,
    { planePath := hR
      lev_gt := by rw [hbm']; linarith
      lev_lt := by rw [hpdef]; linarith
      p_lt := hpq
      q_lt := hqfin
      fin_lt := hfin
      excess := ⟨hη', (min_le_left _ _).trans_eq (hclo _ le_rfl).symm, min_le_right _ _⟩
      room := ⟨hw, hwgap⟩
      slow := ⟨hφ, hφid, hφle, hφd, hφ1.2⟩
      time := fun c => ⟨fun W hW => ⟨((hband₂ c).1 W hW).1, ((hband₂ c).1 W hW).2.1⟩,
        (hτW c _ ⟨by linarith, by norm_num⟩).1, (hτW c _ ⟨by linarith, by norm_num⟩).2⟩
      coupon := ?_
      turned := fun x c j t ht hjt => (hturn x c).2.1 j t ht hjt
      screen := ?_
      old_falls := ?_
      side := ?_
      stem := ?_
      old_place := ?_
      fresh := ?_
      fresh_end := ?_ }⟩
  · intro x c a ha
    refine ⟨(hturn x c).1 a ha, hτW c _ ?_⟩
    obtain ⟨P', W, -, -, -, hW, e⟩ := P.twist_square x a ha
    rw [e]
    exact ⟨by linarith [(abs_le.1 hW).1], by linarith [(abs_le.1 hW).2]⟩
  · intro x c j t ht hjt
    obtain ⟨-, -, -, hdepth, -, hhalf⟩ := (hturn x c).2.2.2.1 j t ht
    refine ⟨hhalf hjt.symm, hscreen x c j t ht hjt, ?_, fun hj => ?_⟩
    · rw [hview x c j t ht hjt]
      exact hdepth
    · rw [hview x c j t ht hjt]
      refine hρw ?_ x
      rw [Real.dist_eq, sub_zero]
      exact hplace (regionAbove x, x.isLeft) (P.isTwist x) j hj t ht
  · intro x c t ht
    obtain ⟨b, hb, -⟩ := (mate_oldLeg_freshLeg (hδ := hδ) (hK := hK) x c).1
    set γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x)
    have hlt : S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) t < 1 := by
      rcases ht.2.lt_or_eq with h | rfl
      · exact S.legHeight_lt_one _ ⟨by linarith [ht.1], h⟩
      · obtain ⟨-, -, u, hu, -, h⟩ := hIII S hR hR₁ hc x c b hb
        exact (h 1 ⟨le_rfl, hu.1.le⟩).1
    have hγ : HasDerivAt (fun u => (γ u).2.2) (deriv γ t).2.2 t :=
      GaussLinking.hasDerivAt_c3 ((S.contDiffAt_legView hR hc
        (.inr ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, b, hb⟩) hlt).differentiableAt
          (by simp)).hasDerivAt
    obtain ⟨hτd, hτneg, -⟩ := (hband₂ c).1 ((1 / 20 + 17 / 60 * t) * (1 / 4))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have haff : HasDerivAt (fun u : ℝ => layerTime f cl c ((1 / 20 + 17 / 60 * u) * (1 / 4)))
        (deriv (layerTime f cl c) ((1 / 20 + 17 / 60 * t) * (1 / 4)) * (17 / 60 * 1 * (1 / 4))) t :=
      HasDerivAt.comp (h := fun u : ℝ => (1 / 20 + 17 / 60 * u) * (1 / 4)) t
        ((hτd.differentiableAt (by simp)).hasDerivAt)
        ((((hasDerivAt_id t).const_mul (17 / 60)).const_add (1 / 20)).mul_const (1 / 4))
    rw [(uniqueDiffOn_Icc (show (19 / 20 : ℝ) < 1 by norm_num) t ht).eq_deriv _
      hγ.hasDerivWithinAt (haff.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht), ← mul_assoc]
    · exact mul_neg_of_neg_of_pos hτneg (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show (S.legView (R 1) hc _ u).2.2 = _
      rw [hview x c _ u ⟨by linarith [hu.1], hu.2⟩ (.inl rfl)]
      show layerTime f cl c _ = _
      rw [holdscr x c u hu]
      simp only [Prod.smul_snd, smul_eq_mul]
  · intro x c right t ht a γ o
    obtain ⟨b, hb⟩ := hmate x c right
    have hmem := hsidemem x c right t ht
    have hdiff : ∀ u ∈ Icc (19 / 20 : ℝ) 1, HasDerivAt γ (deriv γ u) u := fun u hu =>
      ((S.contDiffAt_legView hR hc (.inr ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, b, hb⟩)
        (hsidemem x c right u hu).2).differentiableAt (by simp)).hasDerivAt
    have hstart : (γ (19 / 20)).2.1 =
        fanHeight (g + 2) (layerTilted x (outward right * (383 / 817))) := by
      refine (congrArg (fun y => y.2.1)
        (hview x c _ (19 / 20) ⟨by norm_num, by norm_num⟩ (.inr le_rfl))).trans ?_
      simp only [screenPoint, sideLeg_ratio P x right]
    have ho : o = 1 ∨ o = -1 := by
      show outward _ = 1 ∨ outward _ = -1
      cases right == x.isLeft <;> simp [outward]
    refine ⟨hmem, ?_⟩
    cases hx : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with
    | some y =>
      have hsome : (regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome := by
        rw [hx]; rfl
      have hin := hI hN P S hd.1 hd.2 hR hR₁ hc x c right b hsome hb
      obtain ⟨-, -, htime, hdpos, hdepth, hview'⟩ := hin.2 t ht
      have hacross : ∀ u ∈ Icc (19 / 20 : ℝ) 1, HasDerivAt (fun s => (γ s).2.1) (deriv γ u).2.1 u ∧
          0 < o * (deriv γ u).2.1 := fun u hu =>
        ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u (hdiff u hu)),
          (hin.2 u hu).2.2.2.1⟩
      have h₀ := le_of_signed_deriv ht.1 fun u hu => hacross u ⟨hu.1, hu.2.trans ht.2⟩
      have h₁ := le_of_signed_deriv ht.2 fun u hu => hacross u ⟨ht.1.trans hu.1, hu.2⟩
      have hsa := hside x right (383 / 817) ⟨by norm_num, by norm_num⟩
      have hsb := hside x right (1 / 2) ⟨by norm_num, le_rfl⟩
      rw [mul_one_div, ← hin.1] at hsb
      rw [← hstart] at hsa
      obtain ⟨hfarx, huIcc⟩ := shared_place ho h₀ h₁ hsa.1
      refine ⟨hdepth, fun b' hb' => ?_, ?_, fun x' hl hne => ?_,
        fun _ => ⟨hdpos, ?_⟩, fun h => ?_⟩
      · obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
        exact hview'
      · exact hfarx
      · exact gap_of_mem_uIcc huIcc (hsa.2 hsome x' hl hne) (hsb.2 hsome x' hl hne)
      · rw [(sheetTime_heightTime c htime).1]
        exact hband _ (hsideh x c right t ht)
      · simp at h
    | none =>
      obtain ⟨hone, hrimleg⟩ := hII hc hchi x c right b hx hb
      obtain ⟨hfall, hdepth, hmargin, hexc, hview'⟩ := hrimleg t ht
      obtain ⟨hfar, hside'⟩ := rim_place ho hwgap hmargin
      have hone' : (γ 1).2.2 = 1 / 2 := hone
      refine ⟨hdepth, fun b' hb' => ?_, (hfar (.inl x)).2.1,
        fun x' hl hne => ⟨(hfar (.inl x')).2.2, hside' _ _ (by simpa using hne.symm)
          (hrim x right hx x' hl)⟩,
        fun h => by simp at h, fun _ => ⟨hfall, fun s => (hfar s).1, ⟨?_, ?_⟩, hone, ?_⟩⟩
      · obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
        exact hview'
      · have h := le_of_signed_deriv (o := -outward c) ht.2 fun u hu =>
          ⟨GaussLinking.hasDerivAt_c3 (hdiff u ⟨ht.1.trans hu.1, hu.2⟩), by
            linarith [(hrimleg u ⟨ht.1.trans hu.1, hu.2⟩).1]⟩
        simp only [sheetTime, hone', mul_sub, neg_mul] at h ⊢
        linarith
      · have h := le_of_signed_deriv (o := -outward c) ht.1 fun u hu =>
          ⟨GaussLinking.hasDerivAt_c3 (hdiff u ⟨hu.1, hu.2.trans ht.2⟩), by
            linarith [(hrimleg u ⟨hu.1, hu.2.trans ht.2⟩).1]⟩
        have h₀ := (hscreen x c (sideLeg x right) (19 / 20) ⟨by norm_num, by norm_num⟩
          (.inr le_rfl)).2
        simp only [sheetTime, mul_sub, neg_mul] at h h₀ ⊢
        linarith
      · refine hexc.mono fun v' hv' => hv'.trans_lt ?_
        have h₁ : S.legHeight a t ∈ Icc hlo' 1 := ⟨(hsideh x c right t ht).1, hmem.2.le⟩
        rw [hchi _ h₁]
        exact hlift _ h₁
  · intro x c b hb
    obtain ⟨hσ10, -, u₁, hu₁, hbelow, h⟩ := hIII S hR hR₁ hc x c b hb
    exact ⟨u₁, ⟨hu₁.1, by linarith [hu₁.2]⟩, hbelow, h⟩
  · intro x c
    rw [hview x c _ 1 ⟨zero_le_one, le_rfl⟩ (.inl rfl), rayPlace_eq_tilted]
    simp only [screenPoint, holdscr x c 1 ⟨by norm_num, le_rfl⟩, Prod.smul_mk, smul_eq_mul,
      mul_zero, zero_div]
  · intro x c t ht
    obtain ⟨h₁, h₂, -, hplace', -, hpos', hdepth, hview'⟩ := (hfresh x c).1 t ht
    exact ⟨h₁, h₂, hrise x c t ht, hplace', hpos', hdepth, hview'⟩
  · intro x c
    exact ⟨(hfresh x c).2.1, t₀, t₂ (x, c), ht₀a, ht₂ (x, c), (hs₀i (x, c)).trans hφ1.1,
      hfin₂ (x, c), fun t ht => hend (x, c) t ⟨(ht₀i (x, c)).trans_lt ht.1, ht.2⟩⟩

end FurtherProofs.Orbifold

end
