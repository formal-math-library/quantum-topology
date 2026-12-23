/-
Finitely many disjoint essential circles on the torus, made equally spaced parallel circles.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Jordan.NestedIsotopy
import Mathlib.Data.Finset.Sort

/-!
# Disjoint essential circles on the torus

A family of finitely many disjoint simple closed curves on the torus, none null-homotopic, is
carried by one homeomorphism from the circles of second coordinate an `n`-th root of unity.  After
the first curve is a coordinate circle the others are Jordan curves round the puncture of the
punctured plane; these are nested, so they are made round one after the other from the inside.

## Main results

* `CyclicSurgery.exists_isotopy_spheres`: nested Jordan curves made round at once.
* `CyclicSurgery.exists_homeomorph_exp_eq`: finitely many points of the circle equally spaced.
* `CyclicSurgery.exists_homeomorph_parallelCircles`: the statement for the torus.
-/

open Set Metric Topology Real Jordan
open scoped unitInterval

namespace CyclicSurgery

/-- A Jordan curve is preconnected. -/
theorem isPreconnected_of_isJordanCurve {J : Set ℂ} (hJ : IsJordanCurve J) : IsPreconnected J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact (isConnected_range hγ).isPreconnected

/-- Of disjoint Jordan curves round the origin one is outside all others. -/
theorem exists_outermost {𝒥 : Finset (Set ℂ)} (hne : 𝒥.Nonempty)
    (hJ : ∀ J ∈ 𝒥, IsJordanCurve J ∧ (0 : ℂ) ∈ inside J)
    (hd : (𝒥 : Set (Set ℂ)).Pairwise Disjoint) :
    ∃ J ∈ 𝒥, ∀ K ∈ 𝒥, K ≠ J → K ⊆ inside J := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton J => exact ⟨J, Finset.mem_singleton_self J, fun K hK h => absurd
      (Finset.mem_singleton.1 hK) h⟩
  | cons J 𝒥 hJ𝒥 hne ih =>
    simp only [Finset.cons_eq_insert, Finset.coe_insert] at hJ hd ⊢
    obtain ⟨J₁, hJ₁, hmax⟩ := ih (fun K hK => hJ K (Finset.mem_insert_of_mem hK))
      (hd.mono (subset_insert _ _))
    have hne' : J ≠ J₁ := fun h => hJ𝒥 (h ▸ hJ₁)
    have hdisj : Disjoint J₁ J := hd (mem_insert_of_mem _ hJ₁) (mem_insert _ _) hne'.symm
    obtain ⟨hjJ, hoJ⟩ := hJ J (Finset.mem_insert_self _ _)
    obtain ⟨hjJ₁, hoJ₁⟩ := hJ J₁ (Finset.mem_insert_of_mem hJ₁)
    rcases subset_inside_or_subset_outside (isPreconnected_of_isJordanCurve hjJ)
      hdisj.symm (K := J₁) with h | h
    · refine ⟨J₁, Finset.mem_insert_of_mem hJ₁, fun K hK hKJ => ?_⟩
      rcases Finset.mem_insert.1 hK with rfl | hK
      · exact h
      · exact hmax K hK hKJ
    · have hcell : IsPreconnected (cell J₁) := by
        rw [hjJ₁.cell_eq_closure]
        exact hjJ₁.isConnected_inside.isPreconnected.closure
      have hin : cell J₁ ⊆ inside J := subset_inside_of_isPreconnected hcell
        ((disjoint_cell_outside J₁).mono_right h) (inside_subset_cell J₁ hoJ₁) hoJ
      refine ⟨J, Finset.mem_insert_self _ _, fun K hK hKJ => ?_⟩
      rcases Finset.mem_insert.1 hK with rfl | hK
      · exact absurd rfl hKJ
      · by_cases hKJ₁ : K = J₁
        · exact hKJ₁ ▸ (subset_cell J₁).trans hin
        · exact ((hmax K hK hKJ₁).trans (inside_subset_cell J₁)).trans hin

/-- An isotopy of the punctured plane with compact support makes disjoint Jordan curves round
the origin into round circles at once. -/
theorem exists_isotopy_spheres (𝒥 : Finset (Set ℂ))
    (hJ : ∀ J ∈ 𝒥, IsJordanCurve J ∧ (0 : ℂ) ∈ inside J)
    (hd : (𝒥 : Set (Set ℂ)).Pairwise Disjoint) :
    ∃ K : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => K p.1 p.2) ∧ K 0 = Homeomorph.refl ℂ ∧
      (∃ A : Set ℂ, IsCompact A ∧ A ⊆ {0}ᶜ ∧ ∀ t z, z ∉ A → K t z = z) ∧
      ∀ J ∈ 𝒥, ∃ r, 0 < r ∧ K 1 '' J = sphere 0 r := by
  classical
  induction 𝒥 using Finset.strongInduction with
  | H 𝒥 ih =>
  rcases 𝒥.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Homeomorph.refl ℂ, continuous_snd, rfl,
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩,
      fun J hJ' => absurd hJ' (Finset.notMem_empty J)⟩
  obtain ⟨J, hJmem, hmax⟩ := exists_outermost hne hJ hd
  obtain ⟨K₀, hK₀c, hK₀0, ⟨A₀, hA₀, hA₀0, hfix₀⟩, hround⟩ := ih (𝒥.erase J)
    (Finset.erase_ssubset hJmem) (fun L hL => hJ L (Finset.mem_of_mem_erase hL))
    (hd.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
  obtain ⟨hjJ, hoJ⟩ := hJ J hJmem
  have hjJ' : IsJordanCurve (K₀ 1 '' J) := hjJ.image _
  have hfix0 : K₀ 1 0 = 0 := hfix₀ 1 0 fun h => hA₀0 h rfl
  let S : Set ℂ := insert 0 (⋃ L ∈ 𝒥.erase J, K₀ 1 '' L)
  have hS : IsCompact S := ((𝒥.erase J).isCompact_biUnion fun L hL =>
    (hJ L (Finset.mem_of_mem_erase hL)).1.isCompact.image (K₀ 1).continuous).insert 0
  obtain ⟨z₀, hz₀, hz₀max⟩ :=
    hS.exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  have hball : closedBall (0 : ℂ) ‖z₀‖ ⊆ inside (K₀ 1 '' J) := by
    have h0 : (0 : ℂ) ∈ inside (K₀ 1 '' J) := by
      rw [inside_image]; exact ⟨0, hoJ, hfix0⟩
    rcases mem_insert_iff.1 hz₀ with h | h
    · simpa [h] using h0
    · simp only [mem_iUnion, exists_prop] at h
      obtain ⟨L, hL, hzL⟩ := h
      obtain ⟨r, hr, hLr⟩ := hround L hL
      obtain ⟨hLne, hL'⟩ := Finset.mem_erase.1 hL
      have hsub : sphere (0 : ℂ) r ⊆ inside (K₀ 1 '' J) := by
        rw [← hLr, inside_image]; exact image_mono (hmax L hL' hLne)
      rw [hLr, mem_sphere_zero_iff_norm] at hzL
      rw [hzL, ← ball_union_sphere]
      have h2 := hjJ'.cell_subset_of_subset_inside (isJordanCurve_sphere hr) hsub
      rw [cell, inside_sphere hr] at h2
      exact union_subset (hjJ'.subset_inside_of_isOpen isOpen_ball
        (subset_union_left.trans h2)) hsub
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) ‖z₀‖).exists_cthickening_subset_open
    hjJ'.isOpen_inside hball
  rw [cthickening_closedBall hδ.le (norm_nonneg _)] at hthick
  have hr₀ : 0 < δ + ‖z₀‖ := by positivity
  obtain ⟨K, hKc, hK0, hK1, A, hA, hAE, hfix⟩ :=
    isotopicIn_of_subset_inside (E := (closedBall (0 : ℂ) ‖z₀‖)ᶜ) (isJordanCurve_sphere hr₀) hjJ'
      (sphere_subset_closedBall.trans hthick) isClosed_closedBall.isOpen_compl
      fun z hz hzb => hz.2 (by
        rw [inside_sphere hr₀, mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.1 hzb])
  refine ⟨fun t => (K₀ t).trans (K t), hKc.comp (continuous_fst.prodMk hK₀c), ?_,
    ⟨A₀ ∪ A, hA₀.union hA, union_subset hA₀0 fun z hz h => hAE hz ?_, fun t z hz => ?_⟩,
    fun L hL => ?_⟩
  · show (K₀ 0).trans (K 0) = Homeomorph.refl ℂ
    rw [hK₀0, hK0]; rfl
  · rw [mem_singleton_iff.1 h, mem_closedBall_zero_iff, norm_zero]
    exact norm_nonneg _
  · show K t (K₀ t z) = z
    rw [hfix₀ t z fun h => hz (.inl h), hfix t z fun h => hz (.inr h)]
  have e : ((K₀ 1).trans (K 1)) '' L = K 1 '' (K₀ 1 '' L) := by
    rw [image_image]; rfl
  by_cases hLJ : L = J
  · exact ⟨_, hr₀, by rw [e, hLJ, hK1]⟩
  · have hLe : L ∈ 𝒥.erase J := Finset.mem_erase.2 ⟨hLJ, hL⟩
    obtain ⟨r, hr, hLr⟩ := hround L hLe
    refine ⟨r, hr, ?_⟩
    rw [e]
    refine (image_congr fun z hz => hfix 1 z fun hzA => hAE hzA ?_).trans
      ((image_id _).trans hLr)
    exact mem_closedBall_zero_iff.2 (hz₀max (.inr (mem_biUnion hLe hz)))

/-- Finitely many points of the circle are the images of equally spaced ones. -/
theorem exists_homeomorph_exp_eq {Z : Finset Circle} (hZ : Z.Nonempty) :
    ∃ φ : Circle ≃ₜ Circle,
      φ '' ((fun k : ℕ => Circle.exp (2 * π * k / Z.card)) '' Iio Z.card) = Z := by
  classical
  obtain ⟨z₀, hz₀⟩ := hZ
  let ang : Circle → ℝ := fun z =>
    2 * π * Int.fract (Complex.arg (((z / z₀ : Circle) : ℂ)) / (2 * π))
  have hang : ∀ z, z₀ * Circle.exp (ang z) = z := fun z => by
    have : Circle.exp (ang z) = z / z₀ := by
      refine (Circle.exp_eq_exp.2 ⟨-⌊Complex.arg ((z / z₀ : Circle) : ℂ) / (2 * π)⌋, ?_⟩).trans
        (Circle.exp_arg _)
      simp only [ang, Int.fract]
      push_cast
      field_simp
      ring
    rw [this, mul_div_cancel]
  have hang_mem : ∀ z, ang z ∈ Ico 0 (2 * π) := fun z =>
    ⟨mul_nonneg two_pi_pos.le (Int.fract_nonneg _),
      mul_lt_of_lt_one_right two_pi_pos (Int.fract_lt_one _)⟩
  have hinj : Function.Injective ang := fun z w h => by rw [← hang z, h, hang]
  set n := Z.card with hn
  have hn0 : 0 < n := Finset.card_pos.2 ⟨z₀, hz₀⟩
  let T : Finset ℝ := Z.image ang
  have hT : T.card = n := Finset.card_image_of_injective Z hinj
  let a : ℕ → ℝ := fun k => if h : k < n then T.orderEmbOfFin hT ⟨k, h⟩ else 2 * π
  have ha_mem : ∀ k < n, ∃ z ∈ Z, ang z = a k := fun k hk => by
    simp only [a, dif_pos hk]
    exact Finset.mem_image.1 (T.orderEmbOfFin_mem hT _)
  have han : a n = 2 * π := by simp [a]
  have hlt : ∀ k < n, a k < a (k + 1) := fun k hk => by
    by_cases hk1 : k + 1 < n
    · simp only [a, dif_pos hk, dif_pos hk1]
      exact (T.orderEmbOfFin hT).strictMono (Fin.mk_lt_mk.2 k.lt_succ_self)
    · obtain ⟨z, -, hz⟩ := ha_mem k hk
      simp only [a, dif_neg hk1]
      exact (hz.symm.trans_lt (hang_mem z).2)
  have ha0 : a 0 = 0 := by
    have hz₀0 : ang z₀ = 0 := by simp [ang]
    obtain ⟨z, -, hz⟩ := ha_mem 0 hn0
    refine le_antisymm ?_ (hz ▸ (hang_mem z).1)
    simp only [a, dif_pos hn0]
    rw [Finset.orderEmbOfFin_zero hT hn0]
    exact (Finset.min'_le T _ (Finset.mem_image_of_mem ang hz₀)).trans hz₀0.le
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  let G : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n, (a (k + 1) - a k) * cl (x - k)
  have hGnat : ∀ j ≤ n, G j = a j := fun j hj => by
    have e : ∀ k ∈ Finset.range n, (a (k + 1) - a k) * cl ((j : ℝ) - k) =
        if k < j then a (k + 1) - a k else 0 := fun k _ => by
      split_ifs with h
      · have : (1 : ℝ) ≤ (j : ℝ) - k := by
          have : ((k : ℝ) + 1) ≤ j := by exact_mod_cast h
          linarith
        simp [cl, min_eq_left this]
      · have : ((j : ℝ) - k) ≤ 0 := sub_nonpos.2 (by exact_mod_cast not_lt.1 h)
        simp [cl, (min_le_right (1 : ℝ) _).trans this]
    simp only [G]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter,
      show (Finset.range n).filter (· < j) = Finset.range j by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_range_sub, ha0, sub_zero]
  have hGc : Continuous G := continuous_finsetSum _ fun k _ => by fun_prop
  have hGmono : StrictMonoOn G (Icc (0 : ℝ) n) := by
    intro x hx y hy hxy
    refine Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
      (sub_nonneg.2 (hlt k (Finset.mem_range.1 hk)).le)) ?_
    have hk : ⌊x⌋₊ < n := (Nat.floor_lt hx.1).2 (hxy.trans_le hy.2)
    refine ⟨⌊x⌋₊, Finset.mem_range.2 hk, mul_lt_mul_of_pos_left ?_ (sub_pos.2 (hlt _ hk))⟩
    have h1 := Nat.floor_le hx.1
    have h2 := Nat.lt_floor_add_one x
    simp only [cl]
    rw [min_eq_right (by linarith : x - (⌊x⌋₊ : ℝ) ≤ 1), max_eq_right (by linarith)]
    refine lt_max_of_lt_right (lt_min (by linarith) (by linarith))
  have hG0 : G 0 = 0 := by simpa [ha0] using hGnat 0 n.zero_le
  have hGn : G n = 2 * π := by simpa [han] using hGnat n le_rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  -- both angles run once round over the interval
  let A : Set ℝ := Icc 0 n
  let p : ℝ → Circle := fun x => Circle.exp (2 * π * x / n)
  let F : ℝ → Circle := fun x => z₀ * Circle.exp (G x)
  have hGA : ∀ x ∈ A, G x ∈ Icc 0 (2 * π) := fun x hx => by
    rw [← hG0, ← hGn]
    exact ⟨hGmono.monotoneOn ⟨le_rfl, hn'.le⟩ hx hx.1, hGmono.monotoneOn hx ⟨hn'.le, le_rfl⟩ hx.2⟩
  have hwrap : ∀ u ∈ Icc 0 (2 * π), ∀ v ∈ Icc 0 (2 * π), Circle.exp u = Circle.exp v ↔
      u = v ∨ (u = 0 ∧ v = 2 * π) ∨ (u = 2 * π ∧ v = 0) := by
    intro u hu v hv
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have : u - v ≤ -(2 * π) := by nlinarith [pi_pos]
        exact .inr (.inl ⟨by linarith [hu.1, hv.2], by linarith [hu.1, hv.2]⟩)
      · exact .inl (by simpa using hk)
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        have : 2 * π ≤ u - v := by nlinarith [pi_pos]
        exact .inr (.inr ⟨by linarith [hu.2, hv.1], by linarith [hu.2, hv.1]⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hscale : ∀ x ∈ A, 2 * π * x / n ∈ Icc 0 (2 * π) := fun x hx => by
    refine ⟨div_nonneg (mul_nonneg two_pi_pos.le hx.1) hn'.le, ?_⟩
    rw [div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left hx.2 two_pi_pos.le
  have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, hn'.le⟩
  have hAn : (n : ℝ) ∈ A := ⟨hn'.le, le_rfl⟩
  have hsurjp : p '' A = univ := eq_univ_of_forall fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    refine ⟨n * Int.fract (t / (2 * π)), ⟨by positivity, ?_⟩, ?_⟩
    · exact mul_le_of_le_one_right hn'.le (Int.fract_lt_one _).le
    · refine Circle.exp_eq_exp.2 ⟨-⌊t / (2 * π)⌋, ?_⟩
      simp only [Int.fract]
      push_cast
      field_simp
      ring
  have hsurjF : F '' A = univ := eq_univ_of_forall fun w => by
    obtain ⟨x, hx, hxw⟩ := hsurjp.ge (mem_univ (w / z₀))
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hn'.le hGc.continuousOn
      (show 2 * π * x / n ∈ Icc (G 0) (G n) by rw [hG0, hGn]; exact hscale x hx)
    refine ⟨y, hy, ?_⟩
    show z₀ * Circle.exp (G y) = w
    rw [hyx, show Circle.exp (2 * π * x / n) = w / z₀ from hxw, mul_div_cancel]
  have hfib : ∀ x ∈ A, ∀ y ∈ A, p x = p y ↔ F x = F y := fun x hx y hy => by
    have hs : ∀ u v, 2 * π * u / n = 2 * π * v / n ↔ u = v := fun u v => by
      rw [div_left_inj' hn'.ne', mul_right_inj' two_pi_pos.ne']
    have hi := hGmono.injOn
    have e0 : 2 * π * (0 : ℝ) / n = 0 := by simp
    have en : 2 * π * (n : ℝ) / n = 2 * π := by field_simp
    show Circle.exp _ = Circle.exp _ ↔ z₀ * _ = z₀ * _
    rw [mul_right_inj, hwrap _ (hscale x hx) _ (hscale y hy), hwrap _ (hGA x hx) _ (hGA y hy)]
    have z0 : ∀ u ∈ A, 2 * π * u / n = 0 ↔ G u = 0 := fun u hu => by
      rw [show G u = 0 ↔ G u = G 0 by rw [hG0], hi.eq_iff hu hA0, ← hs u 0, e0]
    have zn : ∀ u ∈ A, 2 * π * u / n = 2 * π ↔ G u = 2 * π := fun u hu => by
      rw [show G u = 2 * π ↔ G u = G n by rw [hGn], hi.eq_iff hu hAn, ← hs u n, en]
    rw [hi.eq_iff hx hy, hs, z0 x hx, z0 y hy, zn x hx, zn y hy]
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_fibers isCompact_Icc (p := p) (F := F)
    (by fun_prop) (by fun_prop) hsurjp hsurjF hfib
  have hval : ∀ k < n, φ (Circle.exp (2 * π * k / n)) = z₀ * Circle.exp (a k) := fun k hk => by
    rw [← hGnat k hk.le]
    exact hφ k ⟨Nat.cast_nonneg k, Nat.cast_le.2 hk.le⟩
  refine ⟨φ, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwk⟩ := ha_mem k hk
    rw [hval k hk, ← hwk, hang]
    exact hw
  · intro hz
    have hmem : ang z ∈ T := Finset.mem_image_of_mem ang hz
    obtain ⟨⟨k, hk⟩, hk'⟩ : ang z ∈ range (T.orderEmbOfFin hT) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    rw [hval k hk]
    simp only [a, dif_pos hk, hk', hang]

/-- A homeomorphism carries essential curves to essential curves. -/
theorem not_nullhomotopic_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {Z : Type*} [TopologicalSpace Z] {f : C(Z, X)} (hf : ¬ f.Nullhomotopic) :
    ¬ ((h : C(X, Y)).comp f).Nullhomotopic := fun hn => hf (by
  have e : (h.symm : C(Y, X)).comp ((h : C(X, Y)).comp f) = f :=
    ContinuousMap.ext fun z => h.symm_apply_apply _
  exact e ▸ hn.comp_right _)

/-- **Disjoint essential circles on the torus are parallel.** One homeomorphism of the torus
carries the circles of equally spaced second coordinates onto finitely many disjoint simple
closed curves that are not null-homotopic. -/
theorem exists_homeomorph_parallelCircles {ι : Type*} [Finite ι] [Nonempty ι]
    (γ : ι → C(Circle, Circle × Circle)) (hinj : ∀ i, Function.Injective (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hess : ∀ i, ¬ (γ i).Nullhomotopic) :
    ∃ (n : ℕ) (h : Circle × Circle ≃ₜ Circle × Circle), 0 < n ∧
      h '' (univ ×ˢ ((fun k : ℕ => Circle.exp (2 * π * k / n)) '' Iio n)) = ⋃ i, range (γ i) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨h₀, hh₀⟩ :=
    exists_homeomorph_torus_image_meridian (γ i₀).continuous (hinj i₀) (hess i₀)
  let δ : ι → C(Circle, Circle × Circle) := fun i =>
    (h₀.symm : C(Circle × Circle, Circle × Circle)).comp (γ i)
  have hδ0 : range (δ i₀) = univ ×ˢ {(1 : Circle)} := by
    show range (h₀.symm ∘ γ i₀) = _
    rw [range_comp, ← hh₀, ← image_comp, h₀.symm_comp_self, image_id]
  have hδd : ∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j)) := fun i j hij => by
    show Disjoint (range (h₀.symm ∘ γ i)) (range (h₀.symm ∘ γ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff h₀.symm.injective).2 (hd hij)
  have hmiss : ∀ i, i ≠ i₀ → ∀ u, (δ i u).2 ≠ 1 := fun i hi u hu =>
    (hδd i i₀ hi).le_bot ⟨mem_range_self u, hδ0.symm ▸ ⟨mem_univ _, hu⟩⟩
  let J : ι → Set ℂ := fun i => range fun u => torusChartInv 1 (δ i u)
  have hJimg : ∀ i, i ≠ i₀ → range (δ i) = torusChart 1 '' J i := fun i hi => by
    show _ = torusChart 1 '' range _
    rw [← range_comp]
    exact congrArg range (funext fun u => (torusChart_torusChartInv 1 (hmiss i hi u)).symm)
  have hJ0 : ∀ i, i ≠ i₀ → J i ⊆ {0}ᶜ := by
    rintro i hi _ ⟨u, rfl⟩
    exact mapsTo_torusChartInv 1 (hmiss i hi u)
  have hJ : ∀ i, i ≠ i₀ → IsJordanCurve (J i) ∧ (0 : ℂ) ∈ inside (J i) := fun i hi => by
    have hc : Continuous fun u => torusChartInv 1 (δ i u) :=
      (continuousOn_torusChartInv 1).comp_continuous (δ i).continuous (hmiss i hi)
    refine ⟨⟨_, hc, fun u v huv => hinj i (h₀.symm.injective ?_), rfl⟩, ?_⟩
    · have := congrArg (torusChart 1) huv
      simp only [torusChart_torusChartInv 1 (hmiss i hi _)] at this
      exact this
    · refine (mem_inside_or_mem_outside fun h => hJ0 i hi h rfl).resolve_right fun h => ?_
      exact not_nullhomotopic_homeomorph_comp h₀.symm (hess i) (nullhomotopic_of_hasLogOn
        (δ i).continuous 1 (hmiss i hi)
        (hasLogOn_id_of_zero_mem_outside (isCompact_range hc) h))
  let others : Finset ι := Finset.univ.erase i₀
  have hothers : ∀ i ∈ others, i ≠ i₀ := fun i hi => Finset.ne_of_mem_erase hi
  obtain ⟨K, hKc, hK0, ⟨A, hA, hA0, hfix⟩, hround⟩ := exists_isotopy_spheres (others.image J)
    (by
      simp only [Finset.forall_mem_image]
      exact fun i hi => hJ i (hothers i hi))
    (by
      rintro _ hx _ hy hxy
      simp only [Finset.coe_image] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      refine disjoint_left.2 fun z hzi hzj => ?_
      exact (hδd i j fun h => hxy (h ▸ rfl)).le_bot
        ⟨hJimg i (hothers i hi) ▸ mem_image_of_mem _ hzi,
          hJimg j (hothers j hj) ▸ mem_image_of_mem _ hzj⟩)
  obtain ⟨H, -, -, hH⟩ := exists_isotopy_conjugate
    (M := Circle × Circle) (E := {0}ᶜ) (U := {x : Circle × Circle | x.2 ≠ 1})
    (isOpen_ne_fun continuous_snd continuous_const) (continuousOn_torusChart 1)
    (continuousOn_torusChartInv 1) (mapsTo_torusChart 1) (mapsTo_torusChartInv 1)
    (fun z hz => torusChartInv_torusChart 1 hz) (fun x hx => torusChart_torusChartInv 1 hx)
    hKc hK0 hA hA0 hfix
  have hlevel : ∀ i, ∃ z : Circle, H 1 '' range (δ i) = univ ×ˢ {z} := fun i => by
    by_cases hi : i = i₀
    · subst hi
      refine ⟨1, ?_⟩
      rw [hδ0]
      -- the isotopy preserves the meridian, as it preserves its complement
      have hE := hH 1 {0}ᶜ subset_rfl
      have hKE : K 1 '' {0}ᶜ = {0}ᶜ := by
        rw [image_compl_eq (K 1).bijective, image_singleton, hfix 1 0 fun h => hA0 h rfl]
      have hU : torusChart 1 '' {0}ᶜ = {x : Circle × Circle | x.2 ≠ 1} :=
        (mapsTo_torusChart 1).image_subset.antisymm fun x hx =>
          ⟨_, mapsTo_torusChartInv 1 hx, torusChart_torusChartInv 1 hx⟩
      rw [hKE, hU] at hE
      have e : (univ : Set Circle) ×ˢ {(1 : Circle)} = {x : Circle × Circle | x.2 ≠ 1}ᶜ := by
        ext x; simp
      rw [e, image_compl_eq (H 1).bijective, hE]
    · obtain ⟨r, hr, hJr⟩ := hround (J i)
        (Finset.mem_image_of_mem J (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
      refine ⟨1 * Circle.exp (4 * Real.arctan r), ?_⟩
      rw [hJimg i hi, hH 1 _ (hJ0 i hi), hJr, image_torusChart_sphere 1 hr]
      ext x; simp
  choose z hz using hlevel
  let Z : Finset Circle := Finset.univ.image z
  have hZ : Z.Nonempty := Finset.univ_nonempty.image z
  obtain ⟨φ, hφ⟩ := exists_homeomorph_exp_eq hZ
  refine ⟨Z.card, ((Homeomorph.refl Circle).prodCongr φ).trans ((H 1).symm.trans h₀),
    hZ.card_pos, ?_⟩
  have e1 : ((Homeomorph.refl Circle).prodCongr φ) ''
      (univ ×ˢ ((fun k : ℕ => Circle.exp (2 * π * k / Z.card)) '' Iio Z.card)) =
      univ ×ˢ (Z : Set Circle) := by
    rw [Homeomorph.coe_prodCongr, prodMap_image_prod, hφ]
    simp
  have e2 : (univ : Set Circle) ×ˢ (Z : Set Circle) = H 1 '' ⋃ i, range (δ i) := by
    rw [image_iUnion]
    simp only [hz, Z, Finset.coe_image, Finset.coe_univ, image_univ]
    ext x
    simp [eq_comm]
  show (fun x => h₀ ((H 1).symm (((Homeomorph.refl Circle).prodCongr φ) x))) '' _ = _
  rw [← image_image (fun x => h₀ ((H 1).symm x)), e1, e2, ← image_image h₀ (H 1).symm,
    ← image_comp (H 1).symm, (H 1).symm_comp_self, image_id, image_iUnion]
  exact iUnion_congr fun i => by
    show h₀ '' range (h₀.symm ∘ γ i) = _
    rw [← range_comp, ← Function.comp_assoc, h₀.self_comp_symm, Function.id_comp]

end CyclicSurgery
