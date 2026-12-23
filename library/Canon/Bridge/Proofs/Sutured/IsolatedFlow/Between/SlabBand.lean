/-
The band of a slab with its gates.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.BandEdge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.FibreChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Band

/-!
# The band of a slab

The points of the side over the slopes in `[-4, 4]` form a band with gates at the arcs carried to
its two edges.  The sets out of the zeros of index one at `-1` and into those of index two at `1`
stay off the edges, the other two sets meet an edge only in the gates, as an orbit crosses each
edge upwards, and the sets into the zeros of index one and out of those of index two are single
slopes.  So two zeros of the same index are joined only if they lie over the same saddle at the
same slope.

## Main results

* `Canon.Sutured.SheetFlow.saddle_unique`
* `Canon.Sutured.BetweenData.IsProduct.exists_gatedBand`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- A point of the sheet on the set out of a saddle and on that into another shows that the two
are the same. -/
theorem SheetFlow.saddle_unique {h s : N → ℝ} {φ : N → ℂ} (G : SheetFlow o h s φ)
    {z z' : Fin G.size} {q : N} (hu : q ∈ unstableIn h G.field (G.saddle z))
    (hst : q ∈ stableIn h G.field (G.saddle z')) (hq : φ q = 1) : z = z' := by
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨-, hl⟩ := (mem_stableIn_iff G.contMDiff_field hΘ).1 hst
  rw [G.no_connection z z' q ⟨hu, hst⟩ hq] at hl
  exact G.injective (tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
    (hΘ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z).2.2 t).symm) hl)

namespace BetweenData.IsProduct

variable {P : Piece N} {s : N → ℝ} {φ φ₀ : N → ℂ} {T : SheetTube P.height φ}
  {B : BetweenData P.height s φ}

/-- **The band of a slab is gated.**  About the four zeros over each saddle the points of the side
with slope in `[-4, 4]` form a gated band, the gates at the slopes `4` and `-4` over the arcs out
of the saddles and into them, from rim to rim. -/
theorem exists_gatedBand (G : SheetFlow o P.height s φ₀) (hφ₀ : P.IsSheet φ₀)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hside : ∀ x, 0 ≤ P.height x → φ x = φ₀ x)
    (him : ∀ x, 0 ≤ P.height x → φ₀ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ₀ y).im) x)
    (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr4 : 4 * r ≤ 1)
    (hw : slabAngle r 4 ≤ T.width) (hzone : B.zone ≤ Real.cos (slabAngle r 4)) :
    ∃ up dn : Fin G.size → ℝ → N,
      (∀ z, ∀ u ∈ Icc (0 : ℝ) 1,
        (φ (up z u)).arg = slabAngle r 4 ∧ (φ (dn z u)).arg = slabAngle r (-4)) ∧
      IsGatedBand P.height s {x | 0 ≤ P.height x ∧ Real.cos (slabAngle r 4) ≤ (φ x).re}
        (B.field r)
        (Sum.elim (fun z => T.flow (slabAngle r (-1)) (G.saddle z))
          fun z => T.flow (slabAngle r 3) (G.saddle z))
        (Sum.elim (fun z => T.flow (slabAngle r 1) (G.saddle z))
          fun z => T.flow (slabAngle r (-3)) (G.saddle z))
        up dn Sum.inr Sum.inr (Icc 0 1) := by
  obtain ⟨up, dn, harcs, hends, hgate, hedges⟩ :=
    hB.exists_bandEdge_arcs G hφ₀ hs hside hr hr4 hw hzone
  set a : ℝ → ℝ := slabAngle r with had
  have hmono : StrictMono a := strictMono_slabAngle hr
  have hneg : a (-4) = -a 4 := slabAngle_neg r 4
  have hw0 : 0 < a 4 := (slabAngle_zero r).symm.trans_lt (hmono (by norm_num))
  have hwI : a 4 ∈ Icc 0 Real.pi :=
    ⟨hw0.le, by linarith [T.width_lt_one, Real.two_le_pi]⟩
  have inb : ∀ {τ : ℝ}, |τ| < 4 → -a 4 < a τ ∧ a τ < a 4 := fun hτ =>
    ⟨hneg ▸ hmono (abs_lt.1 hτ).1, hmono (abs_lt.1 hτ).2⟩
  have hband : ∀ x, 0 ≤ P.height x → (|(φ x).arg| ≤ a 4 ↔ Real.cos (a 4) ≤ (φ x).re) :=
    fun x hx => abs_arg_le_iff (T.norm_eq_one x hx) hwI
  have hre : ∀ x, 0 ≤ P.height x → (φ x).re = Real.cos |(φ x).arg| := fun x hx => by
    rw [Real.cos_abs]
    conv_lhs => rw [T.map_eq_exp hx, Complex.exp_ofReal_mul_I_re]
  have hsd : ∀ z, 0 < P.height (G.saddle z) ∧ φ (G.saddle z) = 1 := fun z =>
    ⟨(G.saddle_mem z).1, (hside _ (G.saddle_mem z).1.le).trans (G.saddle_mem z).2.1⟩
  have hgarg : ∀ z, ∀ u ∈ Icc (0 : ℝ) 1,
      (φ (up z u)).arg = a 4 ∧ (φ (dn z u)).arg = a (-4) := fun z u hu => by
    obtain ⟨-, h1, -, -, h2, -⟩ := hgate z u hu
    exact ⟨SheetTube.arg_of_map_eq ⟨(slabAngle_mem_Ioo r 4).1, (slabAngle_mem_Ioo r 4).2.le⟩ h1,
      SheetTube.arg_of_map_eq ⟨(slabAngle_mem_Ioo r (-4)).1, (slabAngle_mem_Ioo r (-4)).2.le⟩ h2⟩
  -- the interior and the edge of the band
  set K := {x | 0 ≤ P.height x ∧ Real.cos (a 4) ≤ (φ x).re} with hKdef
  have hclosed : IsClosed K := (isClosed_le continuous_const T.contMDiff_height.continuous).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp T.contMDiff_map.continuous))
  have hint : {x | 0 < P.height x ∧ Real.cos (a 4) < (φ x).re} ⊆ interior K :=
    interior_maximal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isOpen_lt continuous_const T.contMDiff_height.continuous).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp T.contMDiff_map.continuous)))
  have hfront : ∀ x ∈ frontier K, 0 < P.height x → (φ x).arg = a 4 ∨ (φ x).arg = a (-4) := by
    intro x hx hx0
    obtain ⟨-, hle⟩ := hclosed.frontier_subset hx
    have he : (φ x).re = Real.cos (a 4) :=
      le_antisymm (not_lt.1 fun hlt => hx.2 (hint ⟨hx0, hlt⟩)) hle
    rw [hre x hx0.le] at he
    have := Real.injOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hwI he
    rwa [abs_eq hw0.le, ← hneg] at this
  have hzero : ∀ z {τ : ℝ}, |τ| < 4 → T.flow (a τ) (G.saddle z) ∈ interior K := by
    intro z τ hτ
    have hlt : |a τ| < a 4 := abs_lt.2 (inb hτ)
    refine hint ⟨T.pos_flow (hsd z).1 (hsd z).2 (hlt.le.trans hw), ?_⟩
    rw [T.map_flow (hsd z).1.le (hsd z).2 (hlt.le.trans hw), Complex.exp_ofReal_mul_I_re,
      ← Real.cos_abs (a τ)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hwI.2 hlt
  have hgK : ∀ z, ∀ u ∈ Icc (0 : ℝ) 1, up z u ∈ K ∧ dn z u ∈ K := fun z u hu => by
    obtain ⟨h1, h2, -, h3, h4, -⟩ := hgate z u hu
    refine ⟨⟨h1, ?_⟩, ⟨h3, ?_⟩⟩
    · rw [h2, Complex.exp_ofReal_mul_I_re]
    · rw [h4, Complex.exp_ofReal_mul_I_re, hneg, Real.cos_neg]
  have hnhds : ∀ z, ∀ u ∈ Icc (0 : ℝ) 1, 0 < P.height (up z u) ∨ 0 < P.height (dn z u) →
      Icc (0 : ℝ) 1 ∈ 𝓝 u := fun z u hu hpos => by
    refine Icc_mem_nhds (hu.1.lt_of_ne fun e => ?_) (hu.2.lt_of_ne fun e => ?_)
    · obtain ⟨e1, e2⟩ := hends z u (Or.inl e.symm)
      exact hpos.elim (fun h => h.ne' e1) fun h => h.ne' e2
    · obtain ⟨e1, e2⟩ := hends z u (Or.inr e)
      exact hpos.elim (fun h => h.ne' e1) fun h => h.ne' e2
  refine ⟨up, dn, hgarg, hclosed, fun x hx => hx.1, fun k => ?_, isCompact_Icc,
    fun z => (harcs z).1, fun z => (harcs z).2, hgK,
    fun z u hu => ⟨fun h => hnhds z u hu (Or.inl h), fun h => hnhds z u hu (Or.inr h)⟩,
    fun z u hu => ⟨fun h0 => ((hgate z u hu).2.2.1 h0).le,
      fun h0 => ((hgate z u hu).2.2.2.2.2 h0).le⟩, fun Z ψ hZs hψ hZ => ?_⟩
  · rcases k with z | z <;> exact ⟨hzero z (by norm_num), hzero z (by norm_num)⟩
  -- a field that is the slab's in the band
  have hP : T.IsProductField Z G.field (slabRate r) (a 4) :=
    hB.isProductField G.contMDiff_field hZs hr.ne' hw
      fun y hy ha => hZ y ⟨hy, (hband y hy).1 ha⟩
  have hN := hP.neg
  obtain ⟨hup, hdn⟩ := hedges Z hZs fun y h1 h2 => hZ y ⟨h1, h2⟩
  have hsets := fun z => hP.slab_sets hr hr4 (hsd z).1 (hsd z).2
  have hz : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (a τ) = 0 := fun τ hτ =>
    slabRate_slabAngle hr.ne' (abs_mul_root_le hr (by linarith) hτ) hτ
  have hinK : ∀ {τ : ℝ} {y : N}, |τ| < 4 → 0 < P.height y → (φ y).arg = a τ → y ∈ K :=
    fun hτ hy he => ⟨hy.le, (hband _ hy.le).1 (he ▸ (abs_lt.2 (inb hτ)).le)⟩
  -- both edges are crossed upwards
  have hpos : ∀ τ : ℝ, |τ| = 4 → 0 < slabRate r (a τ) := fun τ => slabRate_pos_edge hr hr4
  have hderiv : ∀ {x : N}, x ∈ K →
      HasDerivAt (fun t => (φ (ψ t x)).arg) (slabRate r (φ x).arg) 0 := fun {x} hx => by
    have := hP.hasDerivAt_arg hψ (y := x) (t := 0) (by rw [hψ.map_zero]; exact hx.1)
      (by rw [hψ.map_zero]; exact (hband x hx.1).2 hx.2)
    rwa [hψ.map_zero] at this
  have hnotpast : ∀ {x : N}, (∀ t ≤ 0, ψ t x ∈ K) → (φ x).arg ≠ a (-4) := fun {x} hpast he => by
    have hd := hderiv (x := x) (by simpa [hψ.map_zero] using hpast 0 le_rfl)
    have hsl : Tendsto (slope (fun t => (φ (ψ t x)).arg) 0) (𝓝[<] 0) (𝓝 _) :=
      (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne)
    refine (le_of_tendsto hsl (eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_)).not_gt
      (he ▸ hpos (-4) (by norm_num))
    rw [slope_def_field, hψ.map_zero, he, hneg, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (by linarith [(abs_le.1 ((hband _ (hpast t ht.le).1).2 (hpast t ht.le).2)).1]) ht.le
  have hnotfut : ∀ {x : N}, (∀ t, 0 ≤ t → ψ t x ∈ K) → (φ x).arg ≠ a 4 := fun {x} hfut he => by
    have hd := hderiv (x := x) (by simpa [hψ.map_zero] using hfut 0 le_rfl)
    have hsl : Tendsto (slope (fun t => (φ (ψ t x)).arg) 0) (𝓝[>] 0) (𝓝 _) :=
      (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
    refine (le_of_tendsto hsl (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)).not_gt
      (he ▸ hpos 4 (by norm_num))
    rw [slope_def_field, hψ.map_zero, he, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [(abs_le.1 ((hband _ (hfut t ht.le).1).2 (hfut t ht.le).2)).2]) ht.le
  have hrate4 : ∀ {τ : ℝ}, τ ∈ Ioo (-4) (-3) ∨ τ ∈ Ioo 3 4 → 0 ≤ slabRate r (a τ) :=
    fun hτ => (slabRate_pos_outer hr hr4
      (hτ.imp (fun h => ⟨hmono h.1, hmono h.2⟩) fun h => ⟨hmono h.1, hmono h.2⟩)).le
  have hrate2 : slabRate r (a (-2)) ≤ 0 ∧ slabRate r (a 2) ≤ 0 :=
    ⟨(slabRate_neg hr (by linarith) (Or.inl ⟨hmono (by norm_num), hmono (by norm_num)⟩)).le,
      (slabRate_neg hr (by linarith) (Or.inr ⟨hmono (by norm_num), hmono (by norm_num)⟩)).le⟩
  refine ⟨?_, ?_, fun z u hu h0 => ?_, fun z u hu h0 => ?_, ?_, ?_, ?_, ?_,
    fun i j p hp hK => (hB : B.IsProduct T (G.ofMap hside him).field).exists_bandCrossing
      (G := G.ofMap hside him) hr hr4 hw hZs hψ hZ rfl rfl i j hp hK⟩
  · -- the upper gates
    intro k x hx hpast hxf
    have hx0 : 0 < P.height x := by
      simpa [hψ.map_zero] using ((mem_unstableIn_iff hZs hψ).1 hx).1 0 le_rfl
    have he := (hfront x hxf hx0).resolve_right (hnotpast hpast)
    rcases k with z | z
    · obtain ⟨-, hI, -⟩ := (hsets z).1 ▸ hx
      exact absurd he (hI.2.trans (hmono (by norm_num))).ne
    · obtain ⟨u, hu, rfl⟩ := (hup z x hx0 he).1 hx
      exact ⟨z, u, hu, rfl⟩
  · -- the lower gates
    intro k x hx hfut hxf
    have hx0 : 0 < P.height x := by
      simpa [hψ.map_zero] using ((mem_stableIn_iff hZs hψ).1 hx).1 0 le_rfl
    have he := (hfront x hxf hx0).resolve_left (hnotfut hfut)
    rcases k with z | z
    · obtain ⟨-, hI, -⟩ := (hsets z).2.1 ▸ hx
      exact absurd he ((hmono (show (-4 : ℝ) < -1 by norm_num)).trans hI.1).ne'
    · obtain ⟨u, hu, rfl⟩ := (hdn z x hx0 he).1 hx
      exact ⟨z, u, hu, rfl⟩
  · exact (hup z _ h0 (hgarg z u hu).1).2 ⟨u, hu, rfl⟩
  · exact (hdn z _ h0 (hgarg z u hu).2).2 ⟨u, hu, rfl⟩
  · rintro (z | z) y hy
    · obtain ⟨h1, h2, -⟩ := (hsets z).2.2.1 ▸ hy
      exact hinK (by norm_num) h1 h2
    · obtain ⟨h1, h2, -⟩ := (hsets z).2.2.2.2.1 ▸ hy
      exact hinK (by norm_num) h1 h2
  · rintro (z | z) y hy
    · obtain ⟨h1, h2, -⟩ := (hsets z).2.2.2.1 ▸ hy
      exact hinK (by norm_num) h1 h2
    · obtain ⟨h1, h2, -⟩ := (hsets z).2.2.2.2.2 ▸ hy
      exact hinK (by norm_num) h1 h2
  · -- no orbit between zeros of index one
    have key : ∀ (za zb : Fin G.size) (τ υ : ℝ) (y : N), τ ∈ ({-1, 3} : Set ℝ) →
        υ ∈ ({-1, 3} : Set ℝ) → y ∈ unstableIn P.height Z (T.flow (a τ) (G.saddle za)) →
        y ∈ T.over {a υ} (stableIn P.height G.field (G.saddle zb)) → τ = υ ∧ za = zb := by
      intro za zb τ υ y hτ hυ hu ⟨hy0, hya, hys⟩
      have hI : (φ y).arg ∈ Icc (a (-2)) (a (7 / 2)) := by
        rw [show (φ y).arg = a υ from hya]
        rcases hυ with rfl | rfl <;>
          exact ⟨hmono.monotone (by norm_num), hmono.monotone (by norm_num)⟩
      obtain ⟨hf, hm⟩ := hP.of_mem_unstableIn_repelling (hsd za).1 (hsd za).2
        (inb (by norm_num)).1 (inb (by norm_num)).2 hrate2.1
        (hrate4 (Or.inr ⟨by norm_num, by norm_num⟩))
        ((abs_lt.2 (inb (by rcases hτ with rfl | rfl <;> norm_num))).le) hu hI
      have hmem : |(φ y).arg| ≤ T.width :=
        (hP.abs_le_of_mem (inb (by norm_num)).1.le (inb (by norm_num)).2.le hI).2
      refine ⟨hmono.injective ((hm ?_).symm.trans hya), (G.ofMap hside him).saddle_unique hf hys
        (T.foot_spec hy0.le hmem).2.1⟩
      rw [show (φ y).arg = a υ from hya]
      exact hz υ (by rcases hυ with rfl | rfl <;> norm_num)
    rintro (za | za) (zb | zb) hab <;> refine Set.disjoint_left.2 fun y hu hst => ?_
    · exact hab (by rw [(key za zb (-1) (-1) y (by simp) (by simp) hu
        ((hsets zb).2.2.1 ▸ hst)).2])
    · have := (key za zb (-1) 3 y (by simp) (by simp) hu ((hsets zb).2.2.2.2.1 ▸ hst)).1
      norm_num at this
    · have := (key za zb 3 (-1) y (by simp) (by simp) hu ((hsets zb).2.2.1 ▸ hst)).1
      norm_num at this
    · exact hab (by rw [(key za zb 3 3 y (by simp) (by simp) hu
        ((hsets zb).2.2.2.2.1 ▸ hst)).2])
  · -- no orbit between zeros of index two
    have key : ∀ (za zb : Fin G.size) (τ υ : ℝ) (y : N), τ ∈ ({1, -3} : Set ℝ) →
        υ ∈ ({1, -3} : Set ℝ) → y ∈ T.over {a τ} (unstableIn P.height G.field (G.saddle za)) →
        y ∈ stableIn P.height Z (T.flow (a υ) (G.saddle zb)) → τ = υ ∧ za = zb := by
      intro za zb τ υ y hτ hυ ⟨hy0, hya, hyu⟩ hst
      rw [← unstableIn_neg] at hst
      have hI : (φ y).arg ∈ Icc (a (-(7 / 2))) (a 2) := by
        rw [show (φ y).arg = a τ from hya]
        rcases hτ with rfl | rfl <;>
          exact ⟨hmono.monotone (by norm_num), hmono.monotone (by norm_num)⟩
      obtain ⟨hf, hm⟩ := hN.of_mem_unstableIn_repelling (hsd zb).1 (hsd zb).2
        (inb (by norm_num)).1 (inb (by norm_num)).2
        (neg_nonpos.2 (hrate4 (Or.inl ⟨by norm_num, by norm_num⟩))) (neg_nonneg.2 hrate2.2)
        ((abs_lt.2 (inb (by rcases hυ with rfl | rfl <;> norm_num))).le) hst hI
      rw [unstableIn_neg] at hf
      have hmem : |(φ y).arg| ≤ T.width :=
        (hP.abs_le_of_mem (inb (by norm_num)).1.le (inb (by norm_num)).2.le hI).2
      refine ⟨hmono.injective (hya.symm.trans (hm ?_)), (G.ofMap hside him).saddle_unique hyu hf
        (T.foot_spec hy0.le hmem).2.1⟩
      rw [show (φ y).arg = a τ from hya, hz τ (by rcases hτ with rfl | rfl <;> norm_num), neg_zero]
    rintro (za | za) (zb | zb) hab <;> refine Set.disjoint_left.2 fun y hu hst => ?_
    · exact hab (by rw [(key za zb 1 1 y (by simp) (by simp) ((hsets za).2.2.2.1 ▸ hu) hst).2])
    · have := (key za zb 1 (-3) y (by simp) (by simp) ((hsets za).2.2.2.1 ▸ hu) hst).1
      norm_num at this
    · have := (key za zb (-3) 1 y (by simp) (by simp) ((hsets za).2.2.2.2.2 ▸ hu) hst).1
      norm_num at this
    · exact hab (by rw [(key za zb (-3) (-3) y (by simp) (by simp)
        ((hsets za).2.2.2.2.2 ▸ hu) hst).2])

end BetweenData.IsProduct

end Canon.Sutured

end
