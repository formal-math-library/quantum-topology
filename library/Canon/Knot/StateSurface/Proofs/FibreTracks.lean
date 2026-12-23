/-
Tracks from a surface into one of its sides.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen

/-!
# Tracks off a surface

A track starts on the surface, stays off it afterwards and starts into a given side.  A path of
tracks is a strip, and if the ends of the tracks carry every loop of the complement, every loop is
the last row of a strip which lies in the side.

## Main definitions

* `SkeinStructure.StateSurface.Track`, `SkeinStructure.StateSurface.Track.top`.

## Main results

* `SkeinStructure.StateSurface.Track.exists_uniform`: compactly many tracks share a length in the
  side.
* `SkeinStructure.StateSurface.exists_pushedLoops_of_surjective`.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M]

/-- A path from a point of `F` off `K` which is afterwards off `F` and starts into `U`. -/
abbrev Track (F K U : Set M) : Type _ :=
  {β : C(I, M) // β 0 ∈ F \ K ∧ (∀ t, t ≠ 0 → β t ∉ F) ∧ ∀ᶠ t in 𝓝[≠] (0 : I), β t ∈ U}

/-- The end of a track. -/
def Track.top (F K U : Set M) : C(Track F K U, ↥Fᶜ) :=
  ⟨fun β => ⟨β.1 1, β.2.2.1 1 one_ne_zero⟩,
    ((ContinuousEvalConst.continuous_eval_const 1).comp continuous_subtype_val).subtype_mk _⟩

/-- Tracks depending continuously on a parameter in a compact space are in their side up to a
common height. -/
theorem Track.exists_uniform {S : Type*} [TopologicalSpace S] [CompactSpace S] {F K U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hN : ∀ x ∈ F \ K, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ V) (γ : C(S, Track F K U)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ s, ∀ t : I, t ≠ 0 → (t : ℝ) ≤ τ → (γ s).1 t ∈ U := by
  have hev : Continuous fun w : I × S => (γ w.2).1 w.1 :=
    (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).eval continuous_fst
  have key : ∀ᶠ t in 𝓝 (0 : I), ∀ s ∈ (univ : Set S), t ≠ 0 → (γ s).1 t ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    obtain ⟨N, hN', hsub⟩ := hN _ (γ s).2.1
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
      ((hev.tendsto ((0 : I), s)) hN')
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
    refine mem_of_superset (prod_mem_nhds (Metric.ball_mem_nhds _ hr) hB) ?_
    rintro ⟨t, s'⟩ ⟨ht, hs'⟩ ht0
    have hsub' : (fun u => (γ s').1 u) '' Ioc 0 t ⊆ U ∪ V := by
      rintro _ ⟨u, hu, rfl⟩
      refine hsub ⟨hAB (show (u, s') ∈ A ×ˢ B from ⟨hrA ?_, hs'⟩), (γ s').2.2.1 u hu.1.ne'⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg u.2.1]
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg t.2.1] at ht
      exact lt_of_le_of_lt (show (u : ℝ) ≤ t from hu.2) ht
    have htpos : (0 : I) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, htpos⟩
    obtain ⟨u, huU, hu⟩ := (((γ s').2.2.2.filter_mono
      (nhdsWithin_mono _ fun u hu => (mem_Ioi.1 hu).ne')).and
        (Ioc_mem_nhdsGT htpos)).exists
    rcases (isPreconnected_Ioc.image _ (γ s').1.continuous.continuousOn).subset_or_subset
      hU hV hUV hsub' with h | h
    · exact h ⟨t, ⟨htpos, le_rfl⟩, rfl⟩
    · exact absurd (h ⟨u, hu, rfl⟩) (disjoint_left.1 hUV huU)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 key
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, min_le_right _ _,
    fun s t ht0 ht => hrsub ?_ s (mem_univ s) ht0⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
    abs_of_nonneg t.2.1]
  exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

open Path.Homotopic.Quotient renaming mk → pathClass

/-- If the ends of tracks into a side carry every loop off the surface, then some track in the
side has, for every loop at its end, a strip with that track for both sides, first row on the
surface, all other rows in the side and last row homotopic to the loop off the surface. -/
theorem exists_pushedLoops_of_surjective {F K U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hN : ∀ x ∈ F \ K, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ V) (z₀ : Track F K U)
    (h : Function.Surjective (FundamentalGroup.map (Track.top F K U) z₀)) :
    ∃ β : C(I, M), β 0 ∈ F \ K ∧ (∀ t, t ≠ 0 → β t ∈ U \ F) ∧
      ∀ (hx : β 1 ∈ Fᶜ) (ℓ : Path (⟨β 1, hx⟩ : ↥Fᶜ) ⟨β 1, hx⟩),
        ∃ m : Path (⟨β 1, hx⟩ : ↥Fᶜ) ⟨β 1, hx⟩, ℓ.Homotopic m ∧ ∃ Γ : C(I × I, M),
          (∀ s, Γ (0, s) ∈ F \ K) ∧ (∀ t s, t ≠ 0 → Γ (t, s) ∈ U \ F) ∧
          (∀ t, Γ (t, 0) = β t ∧ Γ (t, 1) = β t) ∧ ∀ s, (m s).1 = Γ (1, s) := by
  obtain ⟨τ₀, hτ₀, hτ₀1, hz⟩ :=
    Track.exists_uniform hU hV hUV hN (ContinuousMap.const Unit z₀)
  let scale : C(I × ↥(Ioc (0 : ℝ) 1), I) := ⟨fun w => ⟨(w.1 : ℝ) * w.2.1,
    mul_nonneg w.1.2.1 w.2.2.1.le, mul_le_one₀ w.1.2.2 w.2.2.1.le w.2.2.2⟩, by fun_prop⟩
  have scale_ne : ∀ w : I × ↥(Ioc (0 : ℝ) 1), w.1 ≠ 0 → scale w ≠ 0 := fun w hw h' =>
    mul_ne_zero (fun h'' => hw (Subtype.ext h'')) w.2.2.1.ne' (congrArg Subtype.val h')
  have scale_zero : ∀ e, scale (0, e) = 0 := fun e => Subtype.ext (zero_mul _)
  have scale_one : ∀ e, scale (1, e) = ⟨e.1, e.2.1.le, e.2.2⟩ := fun e => Subtype.ext (one_mul _)
  let e₀ : ↥(Ioc (0 : ℝ) 1) := ⟨τ₀, hτ₀, hτ₀1⟩
  let β : C(I, M) := ⟨fun t => z₀.1 (scale (t, e₀)), by fun_prop⟩
  refine ⟨β, ?_, fun t ht => ⟨?_, z₀.2.2.1 _ (scale_ne _ ht)⟩, fun hx ℓ => ?_⟩
  · change z₀.1 (scale (0, e₀)) ∈ F \ K
    rw [scale_zero]
    exact z₀.2.1
  · exact hz () _ (scale_ne _ ht) (mul_le_of_le_one_left hτ₀.le t.2.2)
  have : ContractibleSpace ↥(Ioc (0 : ℝ) 1) := (convex_Ioc 0 1).contractibleSpace ⟨e₀, e₀.2⟩
  have : ContractibleSpace I := (convex_Icc 0 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have hsc : SimplyConnectedSpace (↥(Ioc (0 : ℝ) 1) × I) := SimplyConnectedSpace.prod
  let top : ↥(Ioc (0 : ℝ) 1) := ⟨1, one_pos, le_rfl⟩
  -- the loop moved to the end of the track comes from a loop of tracks
  let low : C(↥(Ioc (0 : ℝ) 1), ↥Fᶜ) :=
    ⟨fun e => ⟨z₀.1 ⟨e.1, e.2.1.le, e.2.2⟩,
      z₀.2.2.1 _ fun h' => e.2.1.ne' (congrArg Subtype.val h')⟩, by fun_prop⟩
  have hlow₀ : (⟨β 1, hx⟩ : ↥Fᶜ) = low e₀ :=
    Subtype.ext (congrArg z₀.1 (scale_one e₀))
  have hlow₁ : Track.top F K U z₀ = low top := rfl
  let R : Path e₀ top := PathConnectedSpace.somePath e₀ top
  let P : Path (⟨β 1, hx⟩ : ↥Fᶜ) (Track.top F K U z₀) :=
    (R.map low.continuous).cast hlow₀ hlow₁
  obtain ⟨g, hg⟩ := h (FundamentalGroup.fromPath (pathClass ((P.symm.trans ℓ).trans P)))
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hℓ : pathClass ℓ = pathClass
      ((P.trans (γ.map (Track.top F K U).continuous)).trans P.symm) := by
    have hg' : pathClass (γ.map (Track.top F K U).continuous) =
        pathClass ((P.symm.trans ℓ).trans P) := hg
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hg',
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc (pathClass P) (pathClass P).symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  -- the strip: down the track, along the loop of tracks, and up again
  obtain ⟨τ, hτ, hτ1, hγ⟩ :=
    Track.exists_uniform hU hV hUV hN (γ : C(I, Track F K U))
  let a : ℝ := min τ τ₀
  have ha : 0 < a := lt_min hτ hτ₀
  let w : C(I, ↥(Ioc (0 : ℝ) 1)) := ⟨fun s =>
    ⟨a + (τ₀ - a) * max 0 (max (1 - 3 * (s : ℝ)) (3 * s - 2)),
      lt_of_lt_of_le ha (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.2 (min_le_right _ _)) (le_max_left _ _))), by
      nlinarith [s.2.1, s.2.2, mul_le_mul_of_nonneg_left
        (max_le zero_le_one (max_le (by linarith [s.2.1] : 1 - 3 * (s : ℝ) ≤ 1)
          (by linarith [s.2.2] : 3 * (s : ℝ) - 2 ≤ 1)))
        (sub_nonneg.2 (min_le_right τ τ₀))]⟩, by fun_prop⟩
  let ρ : C(I, I) := ⟨fun s => projIcc (0 : ℝ) 1 zero_le_one (3 * (s : ℝ) - 1), by fun_prop⟩
  have hρ0 : ρ 0 = 0 := projIcc_of_le_left zero_le_one (by norm_num)
  have hρ1 : ρ 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)
  have hw0 : w 0 = e₀ := Subtype.ext (by norm_num [w, e₀])
  have hw1 : w 1 = e₀ := Subtype.ext (by norm_num [w, e₀])
  have hγU : ∀ t s, t ≠ 0 → (γ (ρ s)).1 (scale (t, w s)) ∈ U := by
    intro t s ht
    have hts : (scale (t, w s) : ℝ) ≤ w s := mul_le_of_le_one_left (w s).2.1.le t.2.2
    rcases le_or_gt (max (1 - 3 * (s : ℝ)) (3 * s - 2)) 0 with hmid | hend
    · refine hγ _ _ (scale_ne _ ht) (hts.trans ?_)
      simp [w, max_eq_left hmid, a]
    · have hend' : γ (ρ s) = z₀ := by
        rcases lt_max_iff.1 hend with h' | h'
        · rw [show ρ s = 0 from projIcc_of_le_left zero_le_one (by linarith), γ.source]
        · rw [show ρ s = 1 from projIcc_of_right_le zero_le_one (by linarith), γ.target]
      rw [hend']
      refine hz () _ (scale_ne _ ht) (hts.trans ?_)
      have h1 : max 0 (max (1 - 3 * (s : ℝ)) (3 * s - 2)) ≤ 1 :=
        max_le zero_le_one (max_le (by linarith [s.2.1]) (by linarith [s.2.2]))
      change a + (τ₀ - a) * _ ≤ τ₀
      nlinarith [min_le_right τ τ₀]
  have hev : Continuous fun v : I × I => (γ v.2).1 v.1 :=
    (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).eval continuous_fst
  let Γ : C(I × I, M) := ⟨fun v => (γ (ρ v.2)).1 (scale (v.1, w v.2)), hev.comp
    (Continuous.prodMk (scale.continuous.comp (by fun_prop)) (ρ.continuous.comp continuous_snd))⟩
  have hside : ∀ t, Γ (t, 0) = β t ∧ Γ (t, 1) = β t := fun t => by
    simp only [Γ, β, ContinuousMap.coe_mk, hρ0, hρ1, hw0, hw1, γ.source, γ.target, and_self]
  have hΓoff : ∀ t s, t ≠ 0 → Γ (t, s) ∈ U \ F := fun t s ht =>
    ⟨hγU t s ht, (γ _).2.2.1 _ (scale_ne _ ht)⟩
  let m : Path (⟨β 1, hx⟩ : ↥Fᶜ) ⟨β 1, hx⟩ :=
    { toFun := fun s => ⟨Γ (1, s), (hΓoff 1 s one_ne_zero).2⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (hside 1).1
      target' := Subtype.ext (hside 1).2 }
  refine ⟨m, ?_, Γ, fun s => ?_, hΓoff, hside, fun s => rfl⟩
  · -- both paths are images of paths in a contractible strip
    let Φ : C(↥(Ioc (0 : ℝ) 1) × I, ↥Fᶜ) :=
      ⟨fun v => ⟨(γ v.2).1 ⟨v.1.1, v.1.2.1.le, v.1.2.2⟩,
        (γ v.2).2.2.1 _ fun h' => v.1.2.1.ne' (congrArg Subtype.val h')⟩,
        (hev.comp (by fun_prop : Continuous fun v : ↥(Ioc (0 : ℝ) 1) × I =>
          ((⟨v.1.1, v.1.2.1.le, v.1.2.2⟩ : I), v.2))).subtype_mk _⟩
    have hΦ0 : ∀ e, Φ (e, 0) = low e := fun e => by
      simp only [Φ, low, ContinuousMap.coe_mk, γ.source]
    have hΦ1 : ∀ e, Φ (e, 1) = low e := fun e => by
      simp only [Φ, low, ContinuousMap.coe_mk, γ.target]
    let line : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
    let q : Path (e₀, (0 : I)) (e₀, 1) :=
      { toFun := fun s => (w s, ρ s)
        source' := Prod.ext hw0 hρ0
        target' := Prod.ext hw1 hρ1 }
    have hq : q.Homotopic (((R.prod (Path.refl 0)).trans ((Path.refl top).prod line)).trans
        (R.prod (Path.refl 1)).symm) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hs : (⟨β 1, hx⟩ : ↥Fᶜ) = Φ (e₀, 0) := hlow₀.trans (hΦ0 _).symm
    have ht : (⟨β 1, hx⟩ : ↥Fᶜ) = Φ (e₀, 1) := hlow₀.trans (hΦ1 _).symm
    have e1 : (q.map Φ.continuous).cast hs ht = m :=
      Path.ext (funext fun s => Subtype.ext (congrArg (γ (ρ s)).1 (scale_one (w s)).symm))
    have e2 : ((((R.prod (Path.refl 0)).trans ((Path.refl top).prod line)).trans
        (R.prod (Path.refl 1)).symm).map Φ.continuous).cast hs ht =
        (P.trans (γ.map (Track.top F K U).continuous)).trans P.symm := by
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      refine Path.ext (funext fun u => ?_)
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs
      · exact hΦ0 _
      · rfl
      · exact hΦ1 _
    refine Path.Homotopic.trans (Path.Homotopic.Quotient.eq.1 hℓ) ?_
    rw [← e1, ← e2]
    exact (hq.symm.map Φ).pathCast hs ht
  · change (γ (ρ s)).1 (scale (0, w s)) ∈ F \ K
    rw [scale_zero]
    exact (γ _).2.1

end SkeinStructure.StateSurface
