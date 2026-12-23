/-
The regions of the pushed cores of an elementary step, off thin bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.CoreCrossing
import Canon.Lemmas.FloerApplications.Signs.Finger.Sides
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves

/-!
# Regions of the pushed cores

Boxes at the transverse crossings and a window at the tangency leave nothing else of the curves in
thin bands about the cores.  So, pushed by a small negative multiple of the waves, the cores have
off the bands the regions they had, but for the two beside the tangency.

## Main results

* `FarFloer.Signs.isCircleSystem_curve`: the periodic curves of a smooth curve family.
* `FarFloer.Signs.IsTangencyAt.eventually_regions`: the comparison in all thin bands.
-/

noncomputable section

open Set Function Filter Topology Metric FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- The periodic curves of a smooth curve family form a system of circles. -/
theorem isCircleSystem_curve (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ)) :
    IsCircleSystem (∅ : Set S) fun k => a k ∘ Circle.exp where
  contMDiff := hsm
  periodic k θ := by simp [Circle.exp_add]
  velocity_ne_zero k θ h :=
    ha.velocity_ne_zero k (Circle.exp θ) (RegionIndex.curveVelocity_comp_exp (ha.contMDiff k) θ ▸ h)
  injective k s t h := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (ha.injective k h)
    exact ⟨n, by linarith⟩
  disjoint i j hij :=
    (ha.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  notMem _ _ := notMem_empty _

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The two forms of the union of a family of circles. -/
theorem iUnion_range_comp_exp (a : Fin d → Circle → S) :
    (⋃ k, range (a k ∘ Circle.exp)) = circleSet a := by
  refine iUnion_congr fun k => ?_
  exact Circle.exp_surjective.range_comp _

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The cores of bands as a union of ranges. -/
theorem iUnion_range_core {G : Fin d → ℝ × ℝ → S}
    (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) :
    (⋃ i, range fun u => G i (u, 0)) = circleSet b := by
  rw [← iUnion_range_comp_exp b]
  exact iUnion_congr fun i => congrArg range (funext fun u => (hGb i u).symm)

variable {K : Set S} {G : Fin d → ℝ × ℝ → S} {h : Fin d → ℝ → ℝ} {i₀ : Fin d} {u₀ ρ r : ℝ}
  {q : ℝ → ℝ}

/-- **The regions after the push.**  In every thin band about the cores: for every small positive
`k`, points off the band in one region of `a` and the graphs of `-k` are in one of `a` and the
cores, or in the two beside the tangency. -/
theorem IsTangencyAt.eventually_regions
    (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ) (hG : IsBandFamily K G)
    (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) (hr : r ∈ Ioo 0 ρ)
    (hwin : ∀ u, |u - u₀| ≤ r → |q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀ ∧
      (u ≠ u₀ → 0 < q u * h i₀ u₀)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ x ∈ univ \ (circleSet a ∪ ⋃ i, range (bandGraph G h (-k) i)),
      ∀ y ∈ connectedComponentIn (univ \ (circleSet a ∪ ⋃ i, range (bandGraph G h (-k) i))) x,
      (∀ i u t, |t| < τ → G i (u, t) ≠ x) → (∀ i u t, |t| < τ → G i (u, t) ≠ y) →
      y ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∨
        ∀ z ∈ ({x, y} : Set S), z ∈
          connectedComponentIn (univ \ (circleSet a ∪ circleSet b))
              (G i₀ (u₀ - r, τ * Real.sign (h i₀ u₀))) ∪
            connectedComponentIn (univ \ (circleSet a ∪ circleSet b))
              (G i₀ (u₀ + r, τ * Real.sign (h i₀ u₀))) := by
  classical
  set A := circleSet a with hA
  set p₀ := G i₀ (u₀, 0)
  have hρ := W.radius_pos
  have hρ1 := W.radius_lt
  have hGi := hG.isBand i₀
  choose za zb hz using W.twoCrossing
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed
  have hmemA : ∀ {x : S}, x ∈ A ↔ ∃ j t, a j (Circle.exp t) = x := fun {x} => by
    rw [hA, ← iUnion_range_comp_exp]
    simp
  have hfin : (A ∩ circleSet b).Finite := by
    have := (W.exists_crossings hG (isCircleSystem_curve ha hsm) (U := fun _ => univ)
      fun _ => univ_mem).1
    rwa [iUnion_range_comp_exp, iUnion_range_core hGb] at this
  set X := (A ∩ circleSet b) \ {p₀} with hX
  have hXfin : X.Finite := hfin.subset sdiff_subset
  have hwsq : ∀ u y, |u - u₀| ≤ r → |y| ≤ ρ → (G i₀ (u, y) ∈ A ↔ y = q u) := fun u y hu hy => by
    rw [hmemA, ← W.square u y (hu.trans hr.2.le) hy]
    rfl
  -- the closed window square misses the other crossings
  set Wsq : Set S := G i₀ '' (Icc (u₀ - r) (u₀ + r) ×ˢ Icc (-r) r)
  have hWc : IsClosed Wsq :=
    ((isCompact_Icc.prod isCompact_Icc).image hGi.contMDiff.continuous).isClosed
  have hWX : ∀ p ∈ X, p ∉ Wsq := by
    rintro p ⟨⟨hpA, hpb⟩, hp⟩ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 hpb
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    rw [hGb] at hw
    have hy1 : |y| < 1 := (abs_le.2 hy).trans_lt (hr.2.trans hρ1)
    obtain rfl := hG.eq_of_apply_eq i i₀ (v, 0) (u, y) (by simp) hy1 hw
    obtain rfl : (0 : ℝ) = y := ((hG.isBand i).injective (v, 0) (u, y) (by simp) hy1 hw).1
    have hu' : |u - u₀| ≤ r := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine hp (congrArg (fun x => G i (x, 0)) ?_)
    by_contra hne
    have := (hwin u hu').2.2 hne
    rw [← (hwsq u 0 hu' (by simp [hρ.le])).1 hpA, zero_mul] at this
    exact lt_irrefl _ this
  -- the boxes
  obtain ⟨N, hN, hNd⟩ := hXfin.t2_separation
  have hbox : ∀ p ∈ X, ∃ (i : Fin d) (v η τ : ℝ) (g : ℝ → ℝ), G i (v, 0) = p ∧
      IsBandBox A (G i) v η τ g ∧ (∀ u, |u - v| ≤ η → 0 < h i u * h i v) ∧
      ∀ u y, |u - v| ≤ η → |y| ≤ τ → G i (u, y) ∈ N p \ Wsq := by
    intro p hp
    obtain ⟨⟨hpA, hpb⟩, hne⟩ := hp
    obtain ⟨j, θ, hθ⟩ := hmemA.1 hpA
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 hpb
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    rw [hGb] at hw
    have htr := W.transverse i j θ v (hθ.trans hw.symm) fun e => hne (hw.symm.trans e)
    obtain ⟨r', σ, Ψ, -, -, hσ, hΨ, -, -, hcore, hax⟩ := exists_straightening_core ha hsm hb
      hG.isBand hGb (hθ.trans hw.symm) htr (U := univ) univ_mem
    have hhv : h i v ≠ 0 := fun h0 => W.ne_of_eq_zero i j θ v h0 (hθ.trans hw.symm)
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1
      (continuousAt_const.eventually_lt
        ((hz i).contDiff.continuous.continuousAt.mul continuousAt_const)
        (mul_self_pos.2 hhv) : ∀ᶠ u in 𝓝 v, 0 < h i u * h i v)
    set O : Set S := G i '' (Ioo (v - min ε 1) (v + min ε 1) ×ˢ Ioo (-1) 1)
    have hOo : IsOpen O := hG.isBandSystem.isOpen_image i _ (isOpen_Ioo.prod isOpen_Ioo)
      fun x hx => ⟨mem_univ _, hx.2⟩
    have hpO : p ∈ O := ⟨(v, 0), ⟨⟨by linarith [lt_min hε one_pos],
      by linarith [lt_min hε one_pos]⟩, by norm_num⟩, hw⟩
    obtain ⟨η, τ, g, hg, hgU⟩ := exists_bandBox (hG.isBand i) hΨ hσ hcore
      (fun x hx => (hax x hx).1) (U := (N p \ Wsq) ∩ O) (by
        rw [hw]
        exact (((hN p).2.sdiff hWc).inter hOo).mem_nhds
          ⟨⟨(hN p).1, hWX p ⟨⟨hpA, hpb⟩, hne⟩⟩, hpO⟩)
    refine ⟨i, v, η, τ, g, hw, hg, fun u hu => ?_, fun u y hu hy => (hgU u y hu hy).1⟩
    obtain ⟨x, hx, hxe⟩ := (hgU u 0 hu (by simpa using hg.height.1.le)).2
    have hxv : |x.1 - v| < min ε 1 := abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (hxv.trans_le (min_le_right _ _))
    obtain ⟨e₁, e₂⟩ := abs_le.1 hu
    have := (hG.isBand i).eq_of_abs_lt (abs_lt.2 hx.2) (by simp) hxe (show |x.1 - u| < 2 * π by
      rw [abs_lt]
      constructor <;> linarith [hg.width.2, Real.two_le_pi])
    rw [← show x.1 = u from congrArg Prod.fst this]
    exact hε' (by rw [Real.dist_eq]; exact hxv.trans_le (min_le_left _ _))
  have : Nonempty (Fin d) := ⟨i₀⟩
  choose! I v η τ₀ g hIp hbx hside hboxin using hbox
  -- nothing else in thin bands
  set C : Set S := A \ ((⋃ p ∈ X,
    G (I p) '' (Ioo (v p - η p) (v p + η p) ×ˢ Ioo (-τ₀ p) (τ₀ p))) ∪
      G i₀ '' (Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-r) r))
  have hCc : IsClosed C := hAc.sdiff ((isOpen_biUnion fun p hp =>
      hG.isBandSystem.isOpen_image (I p) _ (isOpen_Ioo.prod isOpen_Ioo) fun x hx =>
        ⟨mem_univ _, by linarith [hx.2.1, (hbx p hp).height.2],
          by linarith [hx.2.2, (hbx p hp).height.2]⟩).union
      (hG.isBandSystem.isOpen_image i₀ _ (isOpen_Ioo.prod isOpen_Ioo) fun x hx =>
        ⟨mem_univ _, by linarith [hx.2.1, hr.2], by linarith [hx.2.2, hr.2]⟩))
  have hcoreC : ∀ i s, G i (s, 0) ∉ C := fun i s hm => by
    rw [← hGb] at hm
    by_cases hp : b i (Circle.exp s) = p₀
    · exact hm.2 (Or.inr ⟨(u₀, 0), ⟨⟨by linarith [hr.1], by linarith [hr.1]⟩,
        by linarith [hr.1], hr.1⟩, hp.symm⟩)
    · have hpX : b i (Circle.exp s) ∈ X := ⟨⟨hm.1, mem_iUnion.2 ⟨i, _, rfl⟩⟩, hp⟩
      exact hm.2 (Or.inl (mem_iUnion₂.2 ⟨_, hpX, (v _, 0), ⟨⟨by linarith [(hbx _ hpX).width.1],
        by linarith [(hbx _ hpX).width.1]⟩, by linarith [(hbx _ hpX).height.1],
          (hbx _ hpX).height.1⟩, hIp _ hpX⟩))
  choose τC hτC hτC' using fun i => HS.exists_pos_forall_notMem (hG.isBand i) hCc (hcoreC i)
  have hcov : ∀ i u y, |y| < τC i → |y| < 1 → G i (u, y) ∈ A →
      (∃ p ∈ X, i = I p ∧ ∃ l : ℤ, |u + l * (2 * π) - v p| < η p) ∨
        (i = i₀ ∧ ∃ l : ℤ, |u + l * (2 * π) - u₀| < r) := by
    intro i u y hy hy1 hm
    have key : ∀ {j : Fin d} {x : ℝ × ℝ} {c e : ℝ}, |x.2| < 1 → x.1 ∈ Ioo (c - e) (c + e) →
        G j x = G i (u, y) → i = j ∧ ∃ l : ℤ, |u + l * (2 * π) - c| < e := by
      intro j x c e hx2 hx1 he
      obtain rfl := hG.eq_of_apply_eq j i x (u, y) hx2 hy1 he
      obtain ⟨-, l, hl⟩ := (hG.isBand j).injective x (u, y) hx2 hy1 he
      simp only at hl
      exact ⟨rfl, l, abs_lt.2 ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩
    by_contra hnot
    refine hτC' i u y hy ⟨hm, ?_⟩
    rintro (hm' | ⟨x, hx, hxe⟩)
    · obtain ⟨p, hp, x, hx, hxe⟩ := mem_iUnion₂.1 hm'
      exact hnot (Or.inl ⟨p, hp, key ((abs_lt.2 hx.2).trans (hbx p hp).height.2) hx.1 hxe⟩)
    · exact hnot (Or.inr (key ((abs_lt.2 hx.2).trans (hr.2.trans hρ1)) hx.1 hxe))
  -- all thin bands
  have hsmall : ∀ {e : ℝ}, 0 < e → ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < e := fun he =>
    nhdsWithin_le_nhds (eventually_lt_nhds he)
  filter_upwards [self_mem_nhdsWithin, hsmall hr.1, (hXfin.eventually_all).2 fun p hp =>
      hsmall (hbx p hp).height.1, eventually_all.2 fun i => hsmall (hτC i)]
    with τ (hτ : (0 : ℝ) < τ) hτr hτb hτc
  have hr1 : r < 1 := hr.2.trans hρ1
  have hev := eventually_connectedComponentIn_cases hG (fun i => (hz i).contDiff.continuous)
    (fun i => (hz i).periodic) hAc hXfin (fun p hp => (hbx p hp).mono hτ (hτb p hp).le) hside
    (i₀ := i₀) (u₀ := u₀) (r := r) (q := q) (τ := τ)
    ⟨hr.1, hr1.trans (by linarith [Real.two_le_pi])⟩ ⟨hτ, hτr.trans hr1⟩
    (W.contDiffOn.continuousOn.mono (Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2])))
    W.apply_eq_zero (fun u y hu hy => hwsq u y hu (hy.trans (hτr.trans hr.2).le))
    (fun u hu => (hwin u hu).2.2) (fun u hu => (hwin u hu).2.1)
    (fun p hp p' hp' x x' h1 h2 h3 h4 e => hNd.eq hp hp' (Set.not_disjoint_iff.2
      ⟨G (I p) x, (hboxin p hp _ _ h1 (h2.trans (hτb p hp).le)).1,
        e ▸ (hboxin p' hp' _ _ h3 (h4.trans (hτb p' hp').le)).1⟩))
    (fun p hp x x' h1 h2 h3 h4 e => (hboxin p hp _ _ h1 (h2.trans (hτb p hp).le)).2
      ⟨x', ⟨⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
        abs_le.1 (h4.trans hτr.le)⟩, e.symm⟩)
    (fun i u y hy hm => hcov i u y (hy.trans_lt (hτc i)) (hy.trans_lt (hτr.trans hr1)) hm)
  simp only [iUnion_range_core hGb] at hev
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with k hk hk0
  exact hk hk0

end FarFloer.Signs

end
