/-
Charts of decorated spheres in which the walls at the punctures are rays.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallComponents
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Chart
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.LocalChart
import Canon.Lemmas.Jordan.LineGerms

/-!
# Radial charts

A decorated sphere has a chart in which the equator is the real line and the walls at the punctures
are radii of small discs.

## Main definition and results

* `DefectTQFT.RTDefect.IsRadialChart`
* `DefectTQFT.RTDefect.exists_isRadialChart`
-/

open CategoryTheory Set Metric FurtherTheory.RTDefect FurtherNotions.RTDefect
open DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open scoped OnePoint Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- The equator is the real line in the chart `c`, and the walls at a puncture `q` are the radii at
the angles `t q` of a disc of radius `ε`, which meets no other walls. -/
structure IsRadialChart (h : IsEquator d left right back) (c : d.sphere.Space ≃ₜ OnePoint ℂ)
    (t : Puncture d.marks → ℤ → ℝ) (ε : ℝ) : Prop where
  isEquatorChart : IsEquatorChart h c
  pos : 0 < ε
  le : ε ≤ 1 / 8
  angles : ∀ q : Puncture d.marks, 0 < (d.around q.1 q.2).length → IsWallAngles back q (t q)
  radius : ∀ (q : Puncture d.marks) (m : ℤ) u x,
    (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
      d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], u} → x.1 u ≤ ε →
        c x = ((place q + x.1 u * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ)
  near : ∀ (q : Puncture d.marks) x (z : ℂ), c x = z → ‖z - place q‖ ≤ ε →
    (∀ l, d.sphere.labelAt x ≠ some ⟨3, l⟩) → d.sphere.support x.1 = {(d.marks q.1)[q.2]} ∨
      ∃ u ∈ d.around q.1 q.2, d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], u} ∧ x.1 u ≤ ε
  region : ∀ (q : Puncture d.marks) x (z : ℂ) l, c x = z → ‖z - place q‖ ≤ ε →
    d.sphere.labelAt x = some ⟨3, l⟩ → ∃ (m : ℤ) (φ : ℝ),
      z - place q = ‖z - place q‖ * Complex.exp (sideAngle q.1 φ * Complex.I) ∧
        (0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m) ∧
          l = strandRegion (d.strand q.1 q.2) (m % (d.around q.1 q.2).length).toNat

/-- The points with almost all their weight at a vertex are near it. -/
theorem exists_forall_mem_of_mem_nhds {L : Fin 4 → Type*} {S : StratifiedComplex L 1}
    [CompactSpace S.Space] {v : ℕ} {x₀ : S.Space} (h₀ : S.support x₀.1 = {v}) {U : Set S.Space}
    (hU : U ∈ 𝓝 x₀) : ∃ δ > 0, ∀ x : S.Space, 1 - δ ≤ x.1 v → x ∈ U := by
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  rcases Vᶜ.eq_empty_or_nonempty with h | h
  · rw [compl_empty_iff] at h
    exact ⟨1, one_pos, fun x _ => hVU (h ▸ mem_univ x)⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn h
    ((continuous_apply v).comp continuous_subtype_val).continuousOn
  have hv : v ∈ S.vertexFinset :=
    subset_vertexFinset x₀.2.2.2.1 (h₀ ▸ Finset.mem_singleton_self v)
  have h1 : x₁.1 v < 1 := by
    by_contra hn
    refine hx₁ (eq_of_support_eq_singleton (Finset.eq_singleton_iff_unique_mem.2
      ⟨(ne_zero_iff_mem_support x₁ v).1 fun e => hn (e ▸ one_pos), fun u hu => ?_⟩) h₀ ▸ hxV)
    by_contra huv
    have h2 := Finset.add_sum_erase _ x₁.1 hv
    rw [x₁.2.2.2.2] at h2
    have h3 := Finset.single_le_sum (f := x₁.1) (fun w _ => x₁.2.1 w)
      (Finset.mem_erase.2 ⟨huv, subset_vertexFinset x₁.2.2.2.1 hu⟩)
    have h4 := (x₁.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support x₁ u).2 hu)
    linarith
  refine ⟨(1 - x₁.1 v) / 2, by linarith, fun x hx => hVU ?_⟩
  by_contra hxV
  have h2 : x.1 v ≤ x₁.1 v := hmax hxV
  linarith

/-- The edges of the equator at a puncture. -/
theorem IsEquatorEdge.eq_of_mem (h : IsEquator d left right back) {q : Puncture d.marks} {e s : ℕ}
    (he : [e, (d.marks q.1)[q.2], s] <:+: left :: d.marks q.1 ++ [right]) {u w : ℕ}
    (huw : IsEquatorEdge left right d u w) (hv : (d.marks q.1)[q.2] = u ∨ (d.marks q.1)[q.2] = w) :
    if q.1 then u = e ∧ w = (d.marks q.1)[q.2] ∨ u = (d.marks q.1)[q.2] ∧ w = s
      else u = s ∧ w = (d.marks q.1)[q.2] ∨ u = (d.marks q.1)[q.2] ∧ w = e := by
  have key {b : Bool} {u w : ℕ} (huw : [u, w] <:+: left :: d.marks b ++ [right])
      (hv : (d.marks q.1)[q.2] = u ∨ (d.marks q.1)[q.2] = w) : q.1 = b ∧
        (u = e ∧ w = (d.marks q.1)[q.2] ∨ u = (d.marks q.1)[q.2] ∧ w = s) := by
    have h1 : q.1 = b := eq_of_mem_row h.toEquatorialSphere (i := q.2)
      (huw.subset (by rcases hv with hv | hv <;> simp [hv]))
    subst h1
    have hn := nodup_row h.toEquatorialSphere q.1
    refine ⟨rfl, ?_⟩
    rcases hv with rfl | rfl
    · exact .inr ⟨rfl, eq_of_infix_right hn huw ((List.IsSuffix.isInfix ⟨[e], rfl⟩).trans he)⟩
    · exact .inl ⟨eq_of_infix_left hn huw ((List.IsPrefix.isInfix ⟨[s], rfl⟩).trans he), rfl⟩
  rcases isEquatorEdge_iff.1 huw with huw | huw
  · obtain ⟨h1, h2⟩ := key huw hv
    rwa [if_pos h1]
  · obtain ⟨h1, h2⟩ := key huw hv.symm
    rw [if_neg (by simp [h1])]
    tauto

/-- Every place on the equator is that of one puncture. -/
theorem bijective_place {marks : Bool → List ℕ} :
    Function.Bijective (place (marks := marks)) := by
  refine ⟨?_, fun j => Fin.addCases (fun i => ⟨⟨false, i.rev⟩, by simp [place]⟩)
    (fun i => ⟨⟨true, i⟩, rfl⟩) j⟩
  rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij <;> have h := congrArg Fin.val hij <;>
    simp only [place, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
  · obtain rfl : i = j := Fin.ext (by omega)
    rfl
  · omega
  · omega
  · obtain rfl : i = j := Fin.ext (by omega)
    rfl

/-- The equator at a puncture in a local chart. -/
theorem IsLocalChart.exists_neighbours (h : IsEquator d left right back) {q : Puncture d.marks}
    {t : ℤ → ℝ} {e : ℕ} {A : d.sphere.Space → ℂ} (hA : IsLocalChart back q t e A)
    (he : [e, (d.marks q.1)[q.2], d.tangent q.1 q.2] <:+: left :: d.marks q.1 ++ [right]) :
    ∃ l r, (∀ u w, IsEquatorEdge left right d u w →
        ((d.marks q.1)[q.2] = u ∨ (d.marks q.1)[q.2] = w) →
          u = l ∧ w = (d.marks q.1)[q.2] ∨ u = (d.marks q.1)[q.2] ∧ w = r) ∧
      IsEquatorEdge left right d l (d.marks q.1)[q.2] ∧
      IsEquatorEdge left right d (d.marks q.1)[q.2] r ∧
      (∀ x, d.sphere.support x.1 ⊆ {l, (d.marks q.1)[q.2]} → x.1 l ≤ 1 / 2 → A x = -x.1 l) ∧
      (∀ x, d.sphere.support x.1 ⊆ {(d.marks q.1)[q.2], r} → x.1 r ≤ 1 / 2 → A x = x.1 r) ∧
      ∃ u w s, IsEquatorEdge left right d u w ∧ IsTri d.sphere 1 u w s ∧
        (d.marks q.1)[q.2] ∈ ({u, w, s} : Finset ℕ) ∧
        ∀ x, d.sphere.support x.1 = {u, w, s} → ‖A x‖ ≤ 1 / 2 → 0 < (A x).im := by
  have h1 : [e, (d.marks q.1)[q.2]] <:+: left :: d.marks q.1 ++ [right] :=
    (List.IsPrefix.isInfix ⟨[_], rfl⟩).trans he
  have h2 : [(d.marks q.1)[q.2], d.tangent q.1 q.2] <:+: left :: d.marks q.1 ++ [right] :=
    (List.IsSuffix.isInfix ⟨[_], rfl⟩).trans he
  have h3 u w (huw : IsEquatorEdge left right d u w) := huw.eq_of_mem h he
  have h4 := hA.tangent
  have h5 := hA.equator
  obtain ⟨s, h6, h7⟩ := hA.above
  obtain ⟨_ | _, i⟩ := q
  · refine ⟨_, e, h3, isEquatorEdge_iff.2 (.inr h2), isEquatorEdge_iff.2 (.inr h1),
      fun x hx hx' => ?_, fun x hx hx' => ?_, _, _, s, isEquatorEdge_iff.2 (.inr h2),
      (neg_neg (1 : ℤˣ)) ▸ h6.swap.rotate, by simp, fun x hx => h7 x (hx.trans ?_)⟩
    · rw [h4 x (hx.trans (Finset.pair_comm _ _).subset) hx']
      simp [sideAngle]
    · rw [h5 x hx hx']
      simp [sideAngle]
    · rw [Finset.insert_comm]
  · refine ⟨e, _, h3, isEquatorEdge_iff.2 (.inl h1), isEquatorEdge_iff.2 (.inl h2),
      fun x hx hx' => ?_, fun x hx hx' => ?_, _, _, s, isEquatorEdge_iff.2 (.inl h2), h6, by simp,
      h7⟩
    · rw [h5 x (hx.trans (Finset.pair_comm _ _).subset) hx']
      simp [sideAngle]
    · rw [h4 x hx hx']
      simp [sideAngle]

/-- The weights of a point on an edge. -/
theorem add_eq_one_of_support_subset {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {x : S.Space}
    {v u : ℕ} (hvu : v ≠ u) (hx : S.support x.1 ⊆ {v, u}) : x.1 v + x.1 u = 1 := by
  have h0 (w : ℕ) (hw : w ∉ S.support x.1) : x.1 w = 0 :=
    eq_zero_of_support_subset x subset_rfl hw
  rw [← x.2.2.2.2, ← Finset.sum_pair hvu, ← Finset.sum_subset hx fun w _ => h0 w]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun w _ => h0 w

/-- A local chart at a puncture compared with a chart in which the equator is the real line. -/
theorem IsEquatorChart.eventually_germ {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re)
    {q : Puncture d.marks} {t : ℤ → ℝ} {e : ℕ} {A : d.sphere.Space → ℂ}
    (hA : IsLocalChart back q t e A)
    (he : [e, (d.marks q.1)[q.2], d.tangent q.1 q.2] <:+: left :: d.marks q.1 ++ [right])
    {G : ℂ → ℂ} (hG : ∀ z, G z = A (c.symm ((place q + z : ℂ) : OnePoint ℂ))) :
    G 0 = 0 ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), InjOn G (ball 0 ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, (G z).im = 0 ↔ z.im = 0) ∧
      (∃ z ∈ ball (0 : ℂ) ρ, 0 < z.im ∧ 0 < (G z).im) ∧
      ∀ x : ℝ, |x| < ρ → (0 < x → 0 < (G x).re) ∧ (x < 0 → (G x).re < 0) := by
  obtain ⟨l, r, hlr, hl, hr, hAl, hAr, u₁, w₁, s₁, huw, htri, hmem, habove⟩ :=
    hA.exists_neighbours h he
  obtain ⟨p, hp⟩ := exists_support_eq_mark d q
  set v := (d.marks q.1)[q.2] with hv
  have hcp : c p = ((place q : ℂ) : OnePoint ℂ) := hc.2.2.1 _ q hp
  have hface {u w : ℕ} (huw : IsEquatorEdge left right d u w) :
      u ≠ w ∧ {u, w} ∈ d.sphere.faces := by
    rcases isEquatorEdge_iff.1 huw with huw | huw
    · obtain ⟨a, ha⟩ := exists_region_of_infix h.toEquatorialSphere _ huw
      exact ⟨by simpa using (nodup_row h.toEquatorialSphere true).sublist huw.sublist,
        mem_faces.2 (by rw [ha]; rfl)⟩
    · obtain ⟨a, ha⟩ := exists_region_of_infix h.toEquatorialSphere _ huw
      exact ⟨Ne.symm (by simpa using (nodup_row h.toEquatorialSphere false).sublist huw.sublist),
        mem_faces.2 (by rw [Finset.pair_comm, ha]; rfl)⟩
  have hlv := (hface hl).1
  have hvr := (hface hr).1
  have hp0 {u : ℕ} (hu : v ≠ u) : p.1 u = 0 :=
    eq_zero_of_support_subset _ hp.subset (by simpa using hu.symm)
  have hp1 : p.1 v = 1 := by
    have := add_eq_one_of_support_subset hvr (hp.subset.trans (by simp))
    rwa [hp0 hvr, add_zero] at this
  have hAp : A p = 0 := by
    rw [hAr p (hp.subset.trans (by simp)) (by rw [hp0 hvr]; norm_num), hp0 hvr, Complex.ofReal_zero]
  have hcont : Continuous fun z : ℂ => c.symm ((place q + z : ℂ) : OnePoint ℂ) :=
    c.symm.continuous.comp (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))
  have h0 : c.symm ((place q + 0 : ℂ) : OnePoint ℂ) = p := by
    rw [add_zero, ← hcp, c.symm_apply_apply]
  refine ⟨by rw [hG, h0, hAp], ?_⟩
  have hW : ∀ᶠ x in 𝓝 p, 1 / 2 < x.1 v ∧ ‖A x‖ < 1 / 2 :=
    (((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds (by simp [hp1]; norm_num))).and
      (hA.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simp [hAp])))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.tendsto' 0 p h0).eventually hW)
  -- points of the real line
  have key {x : d.sphere.Space} {z : ℂ} (hz : c x = z) (hx : 1 / 2 < x.1 v) (him : z.im = 0) :
      (A x).im = 0 ∧ ((place q : ℝ) < z.re → 0 < (A x).re) ∧
        (z.re < (place q : ℝ) → (A x).re < 0) := by
    obtain ⟨u, w, huw, hs⟩ : ∃ u w, IsEquatorEdge left right d u w ∧
        d.sphere.support x.1 ⊆ {u, w} := by
      by_contra! hn
      obtain ⟨z', hz', h0⟩ := hc.exists_im_ne hn
      exact h0 (OnePoint.coe_injective (hz'.symm.trans hz) ▸ him)
    have hvx : v ∈ d.sphere.support x.1 := (ne_zero_iff_mem_support x v).1 (by linarith)
    have hxp (ha : A x = 0) : z = place q := by
      obtain rfl := hA.injOn (show 0 < x.1 v by linarith) (show 0 < p.1 v by rw [hp1]; norm_num)
        (ha.trans hAp.symm)
      exact OnePoint.coe_injective (hz.symm.trans hcp)
    rcases hlr u w huw (by simpa using hs hvx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := add_eq_one_of_support_subset hlv hs
      have h2 := hAl x hs (by linarith)
      rcases (x.2.1 u).eq_or_lt with h3 | h3
      · simp [h2, ← h3, hxp (by rw [h2, ← h3]; simp)]
      · have h4 := hmono u v x p z _ huw hs (hp.subset.trans (by simp)) (by linarith) hz hcp
        rw [Complex.natCast_re] at h4
        rw [h2]
        simp [h3, h4.le]
    · have h1 := add_eq_one_of_support_subset hvr hs
      have h2 := hAr x hs (by linarith)
      rcases (x.2.1 w).eq_or_lt with h3 | h3
      · simp [h2, ← h3, hxp (by rw [h2, ← h3]; simp)]
      · have h4 := hmono v w p x _ z huw (hp.subset.trans (by simp)) hs (by rwa [hp0 hvr]) hcp hz
        rw [Complex.natCast_re] at h4
        rw [h2]
        simp [h3, h4.le]
  refine Filter.eventually_of_mem (Ioc_mem_nhdsGT hρ₀) fun ρ hρ => ⟨fun z hz w hw hzw => ?_,
    fun z hz => ?_, ?_, fun x hx => ?_⟩
  · have h1 := hball z (ball_subset_ball hρ.2 hz)
    have h2 := hball w (ball_subset_ball hρ.2 hw)
    rw [hG, hG] at hzw
    exact add_left_cancel (OnePoint.coe_injective (c.symm.injective (hA.injOn
      (one_half_pos.trans h1.1) (one_half_pos.trans h2.1) hzw)))
  · obtain ⟨h1, h2⟩ := hball z (ball_subset_ball hρ.2 hz)
    have h3 := key (c.apply_symm_apply ((place q + z : ℂ) : OnePoint ℂ)) h1
    rw [hG]
    obtain ⟨x, hx⟩ : ∃ x, c.symm ((place q + z : ℂ) : OnePoint ℂ) = x := ⟨_, rfl⟩
    have hz : c x = ((place q + z : ℂ) : OnePoint ℂ) := by rw [← hx, c.apply_symm_apply]
    rw [hx] at h1 h2 h3 ⊢
    refine ⟨fun him => ?_, fun him => (h3 (by simpa using him)).1⟩
    have hback {u w : ℕ} {y : d.sphere.Space} (huw : IsEquatorEdge left right d u w)
        (hy : d.sphere.support y.1 ⊆ {u, w}) (hyv : 0 < y.1 v) (hAy : A y = A x) : z.im = 0 := by
      obtain rfl := hA.injOn hyv (one_half_pos.trans h1) hAy
      by_contra h0
      exact (hc.1 y).1 ⟨_, hz, by simpa using h0⟩ u w huw hy
    have hre := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2))
    have hAx : A x = ((A x).re : ℝ) := Complex.ext rfl him
    rcases lt_trichotomy (A x).re 0 with h4 | h4 | h4
    · have hf := (hface hl).2
      rw [Finset.pair_comm] at hf
      have h5 : -(A x).re ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h6 := (support_edgePoint hf hlv.symm h5).subset
      have h7 := edgePoint_right (h := hf) hlv.symm (Ioo_subset_Icc_self h5)
      have h8 := add_eq_one_of_support_subset hlv.symm h6
      refine hback hl (h6.trans (Finset.pair_comm _ _).subset) (by linarith) ?_
      rw [hAl _ (h6.trans (Finset.pair_comm _ _).subset) (by linarith), h7, hAx]
      simp
    · exact hback hr (hp.subset.trans (by simp)) (by rw [hp1]; exact one_pos)
        (by rw [hAp, hAx, h4, Complex.ofReal_zero])
    · have hf := (hface hr).2
      have h5 : (A x).re ∈ Ioo (0 : ℝ) 1 := ⟨h4, by linarith⟩
      have h6 := (support_edgePoint hf hvr h5).subset
      have h7 := edgePoint_right (h := hf) hvr (Ioo_subset_Icc_self h5)
      have h8 := add_eq_one_of_support_subset hvr h6
      refine hback hr h6 (by linarith) ?_
      rw [hAr _ h6 (by linarith), h7, ← hAx]
  · obtain ⟨y, hy⟩ := exists_support_eq htri.2.1
    obtain ⟨γ, hγ, hγ0, -, hγs⟩ := exists_segment_of_support_subset (z := p) (w := y)
      (hp.subset.trans (by simpa [hy] using hmem))
    have hU : ((↑) : ℂ → OnePoint ℂ) '' ball (place q : ℂ) ρ ∈ 𝓝 (c (γ 0)) := by
      rw [hγ0, hcp]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
        ⟨_, mem_ball_self hρ.1, rfl⟩
    obtain ⟨τ, ⟨z, hz, hz'⟩, hτ⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((c.continuous.comp hγ).continuousAt.eventually hU)).and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : unitInterval))).exists
    have h1 : c.symm ((place q + (z - place q) : ℂ) : OnePoint ℂ) = γ τ := by
      rw [add_sub_cancel, hz', Function.comp_apply, c.symm_apply_apply]
    have h2 : z - place q ∈ ball (0 : ℂ) ρ := by simpa [dist_eq_norm] using hz
    have h3 := hball _ (ball_subset_ball hρ.2 h2)
    rw [h1] at h3
    obtain ⟨z', h4, h5⟩ := hc.mem_halfPlane_of_isTri huw htri ((hγs τ hτ).trans hy)
    obtain rfl := OnePoint.coe_injective (hz'.trans h4)
    refine ⟨_, h2, by simpa using h5, ?_⟩
    rw [hG, h1]
    exact habove _ ((hγs τ hτ).trans hy) h3.2.le
  · have hx' : (x : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hx
    have h3 := (key (c.apply_symm_apply ((place q + x : ℂ) : OnePoint ℂ))
      (hball x (ball_subset_ball hρ.2 hx')).1 (by simp)).2
    rw [hG]
    simpa using h3

/-- **Radial charts.**  A chart in which the equator is the real line, in its direction, can be
changed near the punctures to a radial one. -/
theorem IsEquatorChart.exists_isRadialChart {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re) :
    ∃ c t ε, IsRadialChart h c t ε := by
  have : CompactSpace d.sphere.Space := c.symm.compactSpace
  choose t e A hA he using exists_isLocalChart h
  choose p hp using exists_support_eq_mark d
  choose pl hpl using (bijective_place (marks := d.marks)).2
  have hcp q : c (p q) = ((place q : ℂ) : OnePoint ℂ) := hc.2.2.1 _ q (hp q)
  have hG q := hc.eventually_germ hmono (hA q) (he q) fun _ => rfl
  obtain ⟨ρ, h1, h2⟩ :=
    ((Filter.eventually_all.2 fun q => (hG q).2).and self_mem_nhdsWithin).exists
  obtain ⟨Φ, r, hr, hΦ, hside⟩ := Jordan.exists_homeomorph_lineGerms (ρ := ρ)
    (G := fun j z => A (pl j) (c.symm ((place (pl j) + z : ℂ) : OnePoint ℂ))) h2
    (fun j => ((hA (pl j)).continuous.comp (c.symm.continuous.comp (OnePoint.continuous_coe.comp
      (continuous_const.add continuous_id)))).continuousOn) (fun j => (h1 _).1)
    (fun j => (hG _).1) (fun j => (h1 _).2.1) (fun j => (h1 _).2.2.1) fun j => (h1 _).2.2.2
  have hΦ' (q : Puncture d.marks) (z : ℂ) (hz : ‖z - place q‖ ≤ r) :
      Φ z = place q + A q (c.symm z) := by
    have := hΦ (place q) (z - place q) hz
    rwa [add_sub_cancel, show pl (place q) = q from bijective_place.1 (hpl _), add_sub_cancel]
      at this
  set c' := c.trans Φ.onePointCongr with hc'
  have hcoe {x : d.sphere.Space} {z : ℂ} (hz : c x = z) : c' x = ((Φ z : ℂ) : OnePoint ℂ) := by
    rw [hc', Homeomorph.trans_apply, hz]
    rfl
  have hinfty {x : d.sphere.Space} (hx : c x = ∞) : c' x = ∞ := by
    rw [hc', Homeomorph.trans_apply, hx]
    rfl
  have hchart : IsEquatorChart h c' := by
    refine ⟨fun x => (Iff.trans ?_ (hc.1 x)), fun x hx => hinfty (hc.2.1 x hx), fun x q hx => ?_,
      fun x u w s huw hx hs => ?_⟩
    · constructor
      · rintro ⟨z, hz, h0⟩
        induction hx : c x with
        | infty => exact absurd (hz.symm.trans (hinfty hx)) (OnePoint.coe_ne_infty z)
        | coe w =>
          obtain rfl := OnePoint.coe_injective (hz.symm.trans (hcoe hx))
          exact ⟨w, rfl, fun h => h0 ((hside w).2.2 h)⟩
      · rintro ⟨w, hw, h0⟩
        exact ⟨_, hcoe hw, h0.lt_or_gt.elim (fun h => ((hside w).2.1 h).ne)
          fun h => ((hside w).1 h).ne'⟩
    · have h4 := (hG q).1
      simp only [add_zero] at h4
      rw [hcoe (hc.2.2.1 x q hx), hΦ' q _ (by simpa using hr.le), h4, add_zero]
    · obtain ⟨z, hz, h0⟩ := hc.2.2.2 x u w s huw hx hs
      exact ⟨_, hcoe hz, (hside z).1 h0⟩
  -- near the punctures the new chart is the local one
  have hgood q : ∀ᶠ x in 𝓝 (p q), 1 / 2 < x.1 (d.marks q.1)[q.2] ∧
      c' x = ((place q + A q x : ℂ) : OnePoint ℂ) := by
    refine (((continuous_apply _).comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds ?_)).and ?_
    · have h3 := sum_eq_one _ (p q) (subset_vertexFinset (p q).2.2.2.1) subset_rfl
      rw [hp q, Finset.sum_singleton] at h3
      rw [Function.comp_apply, h3]
      norm_num
    · have hU : ((↑) : ℂ → OnePoint ℂ) '' ball (place q : ℂ) r ∈ 𝓝 (c (p q)) := by
        rw [hcp]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          ⟨_, mem_ball_self hr, rfl⟩
      refine (c.continuous.continuousAt.eventually hU).mono ?_
      rintro x ⟨z, hz, hz'⟩
      rw [hcoe hz'.symm, hΦ' q z (by simpa [dist_eq_norm] using (mem_ball.1 hz).le), hz',
        c.symm_apply_apply]
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q x, 1 - ε ≤ x.1 (d.marks q.1)[q.2] →
      1 / 2 < x.1 (d.marks q.1)[q.2] ∧ c' x = ((place q + A q x : ℂ) : OnePoint ℂ) := by
    refine Filter.eventually_all.2 fun q => ?_
    obtain ⟨δ, hδ, h⟩ := exists_forall_mem_of_mem_nhds (hp q) (hgood q)
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x hx
    exact h x (by linarith [hε.2])
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q x (z : ℂ), c' x = z → ‖z - place q‖ ≤ ε →
      1 / 2 < x.1 (d.marks q.1)[q.2] ∧ z - place q = A q x := by
    refine Filter.eventually_all.2 fun q => ?_
    have h5 : c'.symm ((place q : ℂ) : OnePoint ℂ) = p q := by
      rw [← hchart.2.2.1 _ q (hp q), c'.symm_apply_apply]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
      (((c'.symm.continuous.comp OnePoint.continuous_coe).tendsto' _ _ h5).eventually (hgood q))
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε x z hz hzε
    have h6 := h z (by simpa [dist_eq_norm] using hzε.trans_lt hε.2)
    rw [Function.comp_apply, ← hz, c'.symm_apply_apply] at h6
    exact ⟨h6.1, sub_eq_iff_eq_add'.2 (OnePoint.coe_injective (hz.symm.trans h6.2))⟩
  obtain ⟨ε, ⟨h3, h4⟩, hε⟩ :=
    ((h3.and h4).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  have hne {q : Puncture d.marks} {u : ℕ} (hu : u ∈ d.around q.1 q.2) : (d.marks q.1)[q.2] ≠ u :=
    ((mem_ends_iff (d.isPuncture q.1 q.2) u).1 hu).1
  refine ⟨c', t, ε, hchart, hε.1, hε.2, fun q => (hA q).angles, fun q m u x hu hs hx => ?_,
    fun q x z hz hzε hx => ?_, fun q x z l hz hzε hx => ?_⟩
  · have h5 := add_eq_one_of_support_subset (hne (List.mem_of_getElem? hu)) hs
    rw [(h3 q x (by linarith)).2, (hA q).wall m u x hu hs (by linarith [hε.2])]
  · obtain ⟨h5, h6⟩ := h4 q x z hz hzε
    by_cases h7 : d.sphere.support x.1 = {(d.marks q.1)[q.2]}
    · exact .inl h7
    obtain ⟨u, hu, hs⟩ := exists_isWallEdge ((ne_zero_iff_mem_support x _).1
      (one_half_pos.trans h5).ne') hx h7
    have hu' := (mem_ends_iff (d.isPuncture q.1 q.2) u).2 hu
    refine .inr ⟨u, hu', hs.subset, ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hu'
    have h8 := add_eq_one_of_support_subset hu.1 hs.subset
    have h9 := (hA q).wall m _ x (by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, List.getElem?_eq_getElem hm])
      hs.subset (by linarith)
    rw [h6, h9, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (x.2.1 _)] at hzε
    exact hzε
  · obtain ⟨h5, h6⟩ := h4 q x z hz hzε
    rw [h6] at hzε ⊢
    refine (hA q).region x l (one_half_pos.trans h5) (fun h0 => ?_)
      (hzε.trans (by linarith [hε.2])) hx
    have h7 : c' x = c' (p q) := by
      rw [hchart.2.2.1 _ q (hp q), hz, sub_eq_zero.1 (h6.trans h0)]
    rw [c'.injective h7, labelAt, hp q] at hx
    rcases label_mark d q with ⟨y, -, h, -⟩ | ⟨w, -, h⟩ <;>
    · have := congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
        (Option.some.inj (hx.symm.trans h))
      norm_num at this

/-- Every decorated sphere with punctures has a radial chart. -/
theorem exists_isRadialChart (h : IsEquator d left right back) (hN : 0 < size d.marks) :
    ∃ c t ε, IsRadialChart h c t ε :=
  let ⟨_, hc, hm⟩ := exists_isEquatorChart h hN
  hc.exists_isRadialChart fun u w x y a b huw hx hy hxy => hm u w huw x y hx hy hxy a b

end DefectTQFT.RTDefect

end
