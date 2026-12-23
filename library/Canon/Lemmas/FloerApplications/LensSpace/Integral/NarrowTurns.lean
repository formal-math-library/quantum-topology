/-
Lemmas only: turns in a short interval from an angle on a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.TietzeExtension

/-!
# Narrow turns from an angle

Let an angle `g` on the surface of a winding frame be `1` on one lower circle and nowhere `1` on
the others, nowhere `-1` on the bands of the cores other than the meridian, the angle itself on
the meridian and constant on the longitude.  Dividing `g` by an extension of its arguments along
the lower circles gives a map of the frame in which every generator of the knot's diagram and of
the longitude's has turns in `[1 - d, 0]`, for `d` circles, and the meridian and the longitude
turn alike where they cross.

## Main results

* `FarFloer.LensSpace.exists_narrow_turns`: the map with its lifts and bounds.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery

/-- Off `-1` the principal argument is continuous. -/
theorem continuousAt_arg_of_ne_neg_one {z : Circle} (hz : z ≠ -1) :
    ContinuousAt (fun w : Circle => Complex.arg w) z := by
  refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 ?_)).comp
    continuous_subtype_val.continuousAt
  by_contra! h
  have h2 := Circle.normSq_coe z
  rw [Complex.normSq_apply, h.2, mul_zero, add_zero] at h2
  exact hz (Circle.ext (Complex.ext (by simp; nlinarith [h.1]) (by simp [h.2])))

/-- Half a turn. -/
theorem exp_pi_eq_neg_one : Circle.exp π = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- An argument in `(0, 2 π)` off `1`. -/
theorem arg_neg_add_pi {z : Circle} (hz : z ≠ 1) :
    Circle.exp (Complex.arg (↑(-z) : ℂ) + π) = z ∧
      Complex.arg (↑(-z) : ℂ) + π ∈ Ioo 0 (2 * π) := by
  refine ⟨?_, by linarith [Complex.neg_pi_lt_arg (↑(-z) : ℂ)], ?_⟩
  · rw [Circle.exp_add, Circle.exp_arg, exp_pi_eq_neg_one, mul_neg_one, neg_neg]
  · have hlt : Complex.arg (↑(-z) : ℂ) < π := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hz ?_
      have := Circle.exp_arg (-z)
      rw [h, exp_pi_eq_neg_one, neg_inj] at this
      exact this.symm
    linarith

/-- A number of turns strictly between two others. -/
theorem turns_mem_Icc {H : ℝ → ℝ} {θ x y : ℝ} {a b : ℤ} (he : Circle.exp (H θ) = 1)
    (hx : x < H θ) (hy : H θ < y) (ha : ((a - 1 : ℤ) : ℝ) * (2 * π) ≤ x)
    (hb : y ≤ ((b + 1 : ℤ) : ℝ) * (2 * π)) : turns H θ ∈ Icc a b := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 he
  rw [Surgery.turns_eq hk]
  have h1 : ((a - 1 : ℤ) : ℝ) < k :=
    lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 : (k : ℝ) < ((b + 1 : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
  constructor
  · exact Int.le_of_sub_one_lt (Int.cast_lt.1 h1)
  · exact Int.lt_add_one_iff.1 (Int.cast_lt.1 h2)

/-- A sum of `0` once and of `-1` or `0` otherwise. -/
theorem sum_mem_Icc_of_turns {d : ℕ} (e : Equiv.Perm (Fin d)) (i₀ : Fin d) (x : Fin d → ℤ)
    (hx : ∀ j, x j ∈ Icc (-1) 0) (h₀ : ∀ j, e j = i₀ → x j = 0) :
    ∑ j, x j ∈ Icc (1 - (d : ℤ)) 0 := by
  refine ⟨?_, Finset.sum_nonpos fun j _ => (hx j).2⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e.symm i₀)), h₀ _ (e.apply_symm_apply _),
    zero_add]
  have h := Finset.card_nsmul_le_sum (Finset.univ.erase (e.symm i₀)) x (-1) fun j _ => (hx j).1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_neg_one] at h
  have hd : 0 < d := (e.symm i₀).pos
  push_cast [Nat.cast_sub hd] at h
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **Narrow turns.**  An angle that is `1` on the lower circle `i₀` and not `1` on the others,
not `-1` on the bands off the meridian, the angle on the meridian and constant on the longitude
gives the frame a map whose turns lie in `[1 - d, 0]`, with no turn between the meridian and the
longitude where they cross. -/
theorem exists_narrow_turns (F : WindingFrame S d) (g : C(S, Circle)) (i₀ : Fin d)
    (hfib : ∀ u, g (F.lower i₀ u) = 1) (hlow : ∀ i, i ≠ i₀ → ∀ u, g (F.lower i u) ≠ 1)
    (hside : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → g (F.band j p) ≠ -1)
    (hmer : ∀ s, g (F.band F.μ (s, 0)) = Circle.exp s) (hs₀ : F.s₀ ∈ Ioo 0 (2 * π))
    (hlong : ∀ u, g (F.long u) = Circle.exp F.s₀) :
    ∃ F' : WindingFrame S d, (F'.lower = F.lower ∧ F'.band = F.band ∧ F'.μ = F.μ ∧
        F'.long = F.long ∧ F'.level = F.level ∧ F'.s₀ = F.s₀) ∧
      ∃ Hb H, IsWindingData (F'.band F'.μ) F'.lower F'.core F'.longFamily (F'.level F'.μ) F'.μ
          F'.s₀ (fun _ => id) F'.map Hb H ∧
        H F'.μ 0 = Hb F'.μ F'.s₀ ∧
        (∀ σ, IsCrossingTuple (range ∘ F'.lower) F'.core σ →
          baseTurns F'.s₀ F'.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0) ∧
        ∀ τ, IsCrossingTuple (range ∘ F'.lower) F'.longFamily τ →
          longTurns H τ ∈ Icc (1 - (d : ℤ)) 0 := by
  classical
  have : T2Space S := F.isOfType.t2Space
  have : CompactSpace S := F.isOfType.compactSpace
  have hπ := Real.two_pi_pos
  have hsm := fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have hexp₀ : Circle.exp F.s₀ ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have h1 : (0 : ℝ) < k := by nlinarith [hs₀.1]
    have h2 : (k : ℝ) < 1 := by nlinarith [hs₀.2]
    norm_cast at h1 h2
    omega
  -- the arguments along the lower circles, extended to the surface
  have hcl : ∀ i, IsClosed (range (F.lower i)) := fun i =>
    (isCompact_range (F.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
  set ψ₀ : S → ℝ := fun x => if g x = 1 then 0 else Complex.arg (↑(-g x) : ℂ) + π with hψ₀
  have hψc : ContinuousOn ψ₀ (⋃ i, range (F.lower i)) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion hcl fun i => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · refine (continuousOn_const (c := (0 : ℝ))).congr ?_
      rintro _ ⟨u, rfl⟩
      exact if_pos (hfib u)
    · refine ContinuousOn.congr ?_ (f := fun x => Complex.arg (↑(-g x) : ℂ) + π) ?_
      · rintro _ ⟨u, rfl⟩
        refine ((ContinuousAt.comp (g := fun w : Circle => Complex.arg w) (f := fun x => -g x)
          (continuousAt_arg_of_ne_neg_one fun h => hlow i hi u (neg_inj.1 h))
          g.continuous.neg.continuousAt).add continuousAt_const).continuousWithinAt
      · rintro _ ⟨u, rfl⟩
        exact if_neg (hlow i hi u)
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_restrict_eq (isClosed_iUnion_of_finite hcl)
    ⟨_, hψc.domRestrict⟩
  have hψA : ∀ i u, ψ (F.lower i u) = ψ₀ (F.lower i u) := fun i u =>
    congrArg (fun h : C(↥(⋃ i, range (F.lower i)), ℝ) =>
      h ⟨F.lower i u, mem_iUnion.2 ⟨i, u, rfl⟩⟩) hψ
  have hψ0 : ∀ u, ψ (F.lower i₀ u) = 0 := fun u => (hψA i₀ u).trans (if_pos (hfib u))
  have hψi : ∀ i, i ≠ i₀ → ∀ u, Circle.exp (ψ (F.lower i u)) = g (F.lower i u) ∧
      ψ (F.lower i u) ∈ Ioo 0 (2 * π) := fun i hi u => by
    rw [hψA, hψ₀]
    simp only [if_neg (hlow i hi u)]
    exact arg_neg_add_pi (hlow i hi u)
  set f : C(S, Circle) := ⟨fun x => g x * Circle.exp (-ψ x), by fun_prop⟩ with hf
  have hf1 : ∀ i u, f (F.lower i u) = 1 := fun i u => by
    show g _ * Circle.exp _ = 1
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hψ0, hfib, neg_zero, Circle.exp_zero, mul_one]
    · rw [Circle.exp_neg, ← (hψi i hi u).1, mul_inv_cancel]
  -- the lifts
  set Φ : S → ℝ := fun x => Complex.arg (g x : ℂ) - ψ x
  have hΦf : ∀ x, Circle.exp (Φ x) = f x := fun x => by
    show _ = g x * _
    rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_neg, div_eq_mul_inv]
  have hΦc : ∀ x, g x ≠ -1 → ContinuousAt Φ x := fun x hx =>
    (ContinuousAt.comp (g := fun w : Circle => Complex.arg w) (continuousAt_arg_of_ne_neg_one hx)
      g.continuous.continuousAt).sub ψ.continuous.continuousAt
  have hband : ∀ j, j ≠ F.μ → ∀ h : ℝ → ℝ, Continuous h → (∀ s, |h s| < 1) →
      Continuous fun s => Φ (F.band j (s, h s)) := fun j hj h hh hh1 =>
    continuous_iff_continuousAt.2 fun s =>
      (hΦc _ (hside j hj _ (hh1 s))).comp (f := fun s => F.band j (s, h s))
        ((F.isBand j).contMDiff.continuous.comp (continuous_id.prodMk hh)).continuousAt
  set Hb : Fin d → ℝ → ℝ := fun j s =>
    if j = F.μ then s - ψ (F.band F.μ (s, 0)) else Φ (F.band j (s, 0)) with hHb
  set H : Fin d → ℝ → ℝ := fun j θ =>
    if j = F.μ then F.s₀ - ψ (F.long (Circle.exp θ)) else Φ (F.band j (θ, translateHeight θ))
    with hH
  have hband0 : Continuous fun s => F.band F.μ (s, (0 : ℝ)) :=
    (F.isBand _).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hHbl : ∀ j, IsCircleLift f (F.core j) (Hb j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · refine ⟨by simp only [hHb, if_pos]; exact continuous_id.sub (ψ.continuous.comp hband0),
        fun s => ?_⟩
      simp only [hHb, if_pos, Circle.exp_sub, div_eq_mul_inv, ← Circle.exp_neg, F.core_exp]
      show _ = g _ * _
      rw [hmer]
    · refine ⟨?_, fun s => ?_⟩
      · simp only [hHb, if_neg hj]
        exact hband j hj _ continuous_const fun _ => by simp
      · simp only [hHb, if_neg hj, hΦf, F.core_exp]
  have hlongc : Continuous fun θ => ψ (F.long (Circle.exp θ)) :=
    ψ.continuous.comp (F.isRadius.isSmoothEmbedding.contMDiff.continuous.comp
      Circle.exp.continuous)
  have hlfam : ∀ j, j ≠ F.μ → ∀ s, F.longFamily j (Circle.exp s) =
      F.band j (s, translateHeight s) := fun j hj s => by
    rw [WindingFrame.longFamily, update_of_ne hj]
    exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
  have hlμ : F.longFamily F.μ = F.long := update_self ..
  have hHl : ∀ j, IsCircleLift f (F.longFamily j) (H j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · refine ⟨by simp only [hH, if_pos]; exact continuous_const.sub hlongc, fun s => ?_⟩
      simp only [hH, if_pos, Circle.exp_sub, div_eq_mul_inv, ← Circle.exp_neg, hlμ]
      show _ = g _ * _
      rw [hlong]
    · refine ⟨?_, fun s => ?_⟩
      · simp only [hH, if_neg hj]
        exact hband j hj _ translateHeight_spec.1.continuous hsm
      · simp only [hH, if_neg hj, hΦf, hlfam j hj]
  have hdegb : ∀ j s, Hb j (s + 2 * π) = Hb j s + if j = F.μ then 2 * π else 0 := fun j s => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simp only [hHb, if_pos, (F.isBand _).periodic]
      ring
    · simp only [hHb, if_neg hj, (F.isBand _).periodic, add_zero]
  have hdeg : ∀ j θ, H j (θ + 2 * π) = H j θ := fun j θ => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simp only [hH, if_pos, Circle.exp_add_two_pi]
    · simp only [hH, if_neg hj, translateHeight_spec.2.1 θ, (F.isBand _).periodic]
  let F' : WindingFrame S d :=
    { F with
      map := f
      map_lower := hf1
      degree_core := fun j L hL s => by
        have := hL.sub_eq_sub (hHbl j) s (s + 2 * π)
        have := hdegb j s
        linarith
      degree_long := fun L hL s => by
        have := hL.sub_eq_sub (hlμ ▸ hHl F.μ) s (s + 2 * π)
        have := hdeg F.μ s
        linarith }
  obtain ⟨_, _, hW₀⟩ := F.isWindingData
  -- a crossing of a core, read on a whole radius
  have hradius : ∀ j i v, F.core j v ∈ range (F.lower i) → ∀ t : ℝ, |t| < 1 →
      F.band j (Complex.arg (v : ℂ), t) ∈ range (F.lower i) := fun j i v hv t ht => by
    rw [← Circle.exp_arg v, F.core_exp] at hv
    exact ((F.isRadial j).mem_iff i (_, t) ht).2 (((F.isRadial j).mem_iff i (_, 0) (by simp)).1 hv)
  have hΦeq : ∀ j, j ≠ F.μ → ∀ i v, F.core j v ∈ range (F.lower i) → ∀ t : ℝ, |t| < 1 →
      Φ (F.band j (Complex.arg (v : ℂ), t)) = Φ (F.band j (Complex.arg (v : ℂ), 0)) := by
    intro j hj i v hv t ht
    have hc : ContinuousOn (fun r : ℝ => Φ (F.band j (Complex.arg (v : ℂ), r))) (Ioo (-1) 1) :=
      fun r hr => ((hΦc _ (hside j hj (_, r) (abs_lt.2 hr))).comp
        (f := fun r : ℝ => F.band j (Complex.arg (v : ℂ), r))
        ((F.isBand j).contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
    have := sub_eq_sub_of_exp_eq isPreconnected_Ioo hc (continuousOn_const (c := (0 : ℝ)))
      (fun r hr => by
        obtain ⟨u, hu⟩ := hradius j i v hv r (abs_lt.2 hr)
        rw [hΦf, ← hu, hf1, Circle.exp_zero])
      (a := 0) (b := t) (by norm_num) (abs_lt.1 ht)
    linarith
  have hturn : ∀ j, j ≠ F.μ → ∀ i v, F.core j v ∈ range (F.lower i) →
      turns (H j) (Complex.arg (v : ℂ)) = turns (Hb j) (Complex.arg (v : ℂ)) :=
    fun j hj i v hv => by
    simp only [turns, hH, hHb, if_neg hj, hΦeq j hj i v hv _ (hsm _)]
  -- the turns of one coordinate
  have hsideT : ∀ j, j ≠ F.μ → ∀ i v, F.core j v ∈ range (F.lower i) →
      turns (Hb j) (Complex.arg (v : ℂ)) ∈ Icc (-1) 0 ∧
        (i = i₀ → turns (Hb j) (Complex.arg (v : ℂ)) = 0) := fun j hj i v hv => by
    obtain ⟨u, hu⟩ := hradius j i v hv 0 (by simp)
    have hb : Hb j (Complex.arg (v : ℂ)) = Complex.arg (g (F.lower i u) : ℂ) - ψ (F.lower i u) := by
      simp only [hHb, if_neg hj, ← hu]
      rfl
    rcases eq_or_ne i i₀ with rfl | hi
    · have h0 : turns (Hb j) (Complex.arg (v : ℂ)) = 0 :=
        Surgery.turns_eq (by rw [hb, hfib, hψ0]; simp)
      exact ⟨by rw [h0]; norm_num, fun _ => h0⟩
    · refine ⟨turns_mem_Icc (x := -(3 * π)) (y := π) ?_ ?_ ?_ (by push_cast; linarith)
        (by push_cast; linarith), fun e => absurd e hi⟩
      · rw [(hHbl j).2, Circle.exp_arg]
        obtain ⟨w, hw⟩ := hv
        rw [← hw, hf1]
      · linarith [(hψi i hi u).2.2, Complex.neg_pi_lt_arg (g (F.lower i u) : ℂ)]
      · linarith [(hψi i hi u).2.1, Complex.arg_le_pi (g (F.lower i u) : ℂ)]
  refine ⟨F', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Hb, H,
    ⟨hW₀.isBand, hW₀.isRadial, hW₀.disjoint, hW₀.isRadius, hW₀.notMem_level, hW₀.meridian, hf1,
      hHbl _, fun s => by rw [hdegb, if_pos rfl], hHl, hdeg, hW₀.bijOn,
      fun j hj i u hu => hturn j hj i u hu⟩, ?_, fun σ ⟨e, he⟩ => ?_, fun τ ⟨e, he⟩ => ?_⟩
  · show H F.μ 0 = Hb F.μ F.s₀
    simp only [hH, hHb, if_pos, F.isRadius.apply_exp 0 (by simp)]
  · show baseTurns F.s₀ F.μ Hb σ ∈ _
    replace he : ∀ j, F.core j (σ j) ∈ range (F.lower (e j)) := he
    set x : Fin d → ℤ := update (fun j => turns (Hb j) (Complex.arg (σ j : ℂ))) F.μ
      (turns (Hb F.μ) (coreLevel F.s₀ (σ F.μ))) with hx
    have hbase : baseTurns F.s₀ F.μ Hb σ = ∑ j, x j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), baseTurns, hx, update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj =>
        by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
    have key : ∀ j, x j ∈ Icc (-1) 0 ∧ (e j = i₀ → x j = 0) := fun j => by
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [hx, update_self]
        obtain ⟨u, hu⟩ := he F.μ
        rw [← exp_coreLevel F.s₀ (σ F.μ), F.core_exp] at hu
        obtain ⟨hq1, hq2⟩ := coreLevel_mem F.s₀ (σ F.μ)
        set q := coreLevel F.s₀ (σ F.μ)
        have hb : Hb F.μ q = q - ψ (F.lower (e F.μ) u) := by simp only [hHb, if_pos, hu]
        have hone : Circle.exp (Hb F.μ q) = 1 := by
          rw [(hHbl F.μ).2, F.core_exp, ← hu, hf1]
        rcases eq_or_ne (e F.μ) i₀ with hi | hi
        · rw [hi] at hu
          rw [hi, hψ0, sub_zero] at hb
          have hne : q ≠ F.s₀ - 2 * π := fun h => hexp₀ (by
            rw [← Circle.exp_sub_two_pi F.s₀, ← h, ← hb, hone])
          have h0 : turns (Hb F.μ) q = 0 := by
            have := turns_mem_Icc (a := 0) (b := 0) hone (x := F.s₀ - 2 * π) (y := F.s₀)
              (by rw [hb]; exact lt_of_le_of_ne hq1 hne.symm) (by rw [hb]; exact hq2)
              (by push_cast; linarith [hs₀.1]) (by push_cast; linarith [hs₀.2])
            exact le_antisymm this.2 this.1
          exact ⟨by rw [h0]; norm_num, fun _ => h0⟩
        · refine ⟨turns_mem_Icc hone (x := F.s₀ - 4 * π) (y := F.s₀) ?_ ?_
            (by push_cast; linarith [hs₀.1]) (by push_cast; linarith [hs₀.2]),
            fun h => absurd h hi⟩
          · rw [hb]; linarith [(hψi _ hi u).2.2]
          · rw [hb]; linarith [(hψi _ hi u).2.1]
      · rw [hx, update_of_ne hj]
        exact hsideT j hj (e j) (σ j) (he j)
    rw [hbase]
    exact sum_mem_Icc_of_turns e i₀ x (fun j => (key j).1) fun j => (key j).2
  · replace he : ∀ j, F.longFamily j (τ j) ∈ range (F.lower (e j)) := he
    refine sum_mem_Icc_of_turns e i₀ _ (fun j => ?_) fun j hej => ?_
    · rcases eq_or_ne j F.μ with rfl | hj
      · obtain ⟨u, hu⟩ := he F.μ
        rw [hlμ, ← Circle.exp_arg (τ F.μ)] at hu
        have hb : H F.μ (Complex.arg (τ F.μ : ℂ)) = F.s₀ - ψ (F.lower (e F.μ) u) := by
          simp only [hH, if_pos, hu]
        have hone : Circle.exp (H F.μ (Complex.arg (τ F.μ : ℂ))) = 1 := by
          rw [(hHl F.μ).2, hlμ, ← hu, hf1]
        rcases eq_or_ne (e F.μ) i₀ with hi | hi
        · exact absurd (by rw [← hlong, ← hu, hi, hfib]) hexp₀
        · refine turns_mem_Icc hone (x := F.s₀ - 2 * π) (y := F.s₀) ?_ ?_
            (by push_cast; linarith [hs₀.1]) (by push_cast; linarith [hs₀.2])
          · rw [hb]; linarith [(hψi _ hi u).2.2]
          · rw [hb]; linarith [(hψi _ hi u).2.1]
      · obtain ⟨v, hv, hvτ⟩ := (hW₀.bijOn j hj (e j)).surjOn (he j)
        obtain rfl : v = τ j := hvτ
        rw [hturn j hj _ _ hv]
        exact (hsideT j hj _ _ hv).1
    · rcases eq_or_ne j F.μ with rfl | hj
      · obtain ⟨u, hu⟩ := he F.μ
        rw [hlμ] at hu
        rw [hej] at hu
        exact absurd (by rw [← hlong, ← hu, hfib]) hexp₀
      · obtain ⟨v, hv, hvτ⟩ := (hW₀.bijOn j hj (e j)).surjOn (he j)
        obtain rfl : v = τ j := hvτ
        rw [hturn j hj _ _ hv]
        exact (hsideT j hj _ _ hv).2 hej

end FarFloer.LensSpace

end
