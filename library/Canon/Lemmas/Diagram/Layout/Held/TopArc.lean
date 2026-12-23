/-
Turning the top arc of a spatial projection about a vertical line, away from a held part.
-/
import Canon.Lemmas.Diagram.Layout.Held.Basic
import Canon.Lemmas.Diagram.Layout.TopArc

/-!
# Moving the top arc away from a held part

An arc lies above the rest of a system of curves of which a part is held.  It may be turned about a
vertical line over which it descends, as in a link; it stays high, so it never meets the held part.

## Main result

* `Diagram.Layout.joinedOff_topArc`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {K : Set (CirclePoint k)} {O : Set (EuclideanSpace ℝ (Fin 2))}
  {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin k → ℝ → ℝ}

/-- **The top arc may take any projection that avoids the vertical point**, and this moves nothing
near the held part. -/
theorem joinedOff_topArc (hp : IsSpatialOff K O p z) (i : Fin k) {a a' m₁ m d b : ℝ}
    (haa' : a < a') (ha'm₁ : a' < m₁) (hm₁m : m₁ < m) (hmd : m < d) (hdb : d < b)
    (hba : b < a + 2 * Real.pi) (B : EuclideanSpace ℝ (Fin 2))
    (hq : ∀ j, ContDiff ℝ ∞ (q j)) (hqper : ∀ j, Function.Periodic (q j) (2 * Real.pi))
    (hqp : ∀ j t, (∀ n : ℤ, j = i → t + n * (2 * Real.pi) ∉ Ioo a' d) → q j t = p j t)
    (hK : ∀ x ∈ K, ∀ n : ℤ, x.1 = i → x.2 + n * (2 * Real.pi) ∉ Icc a b)
    (hstop : ∀ t ∈ Icc d b, p i t = B)
    (hpB : ∀ t ∈ Ico a d, p i t ≠ B) (hqB : ∀ t ∈ Ico a d, q i t ≠ B)
    (hflip : ∀ t ∈ Ico m₁ d, q i t - B = -(p i t - B))
    (hin : ∀ t ∈ Ico m₁ d, inner ℝ (p i t - B) (deriv (p i) t) < 0)
    (hup : ∀ t ∈ Ico a m, 0 < deriv (z i) t) (hdown : ∀ t ∈ Ioc m b, deriv (z i) t < 0)
    (hhigh : z i m₁ < z i d) (hpos : 0 < z i a)
    (hoff : ∀ y ∉ K,
      (∀ n : ℤ, y.1 = i → y.2 + n * (2 * Real.pi) ∉ Icc a b) → z y.1 y.2 < z i a) :
    JoinedOff K O p z q z := by
  classical
  have ham : a < m := by linarith
  set f : ℝ → ℂ := fun t => planeEquiv (p i t - B) with hfdef
  have hfs : ContDiff ℝ ∞ f :=
    planeEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((hp.contDiff_proj i).sub contDiff_const)
  set u : ℝ → ℂ := fun t => planeEquiv (q i t - B) * (f t)⁻¹ with hudef
  have hf0 : ∀ t ∈ Ico a d, f t ≠ 0 := fun t ht h =>
    hpB t ht (by simpa [hfdef, sub_eq_zero] using h)
  have hsame : ∀ t ∈ Icc a a', q i t = p i t := by
    intro t ht
    refine hqp i t fun n _ hn => ?_
    have hπ := Real.pi_pos
    rcases lt_trichotomy n 0 with h | rfl | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [hn.1, ht.2]
    · simp only [Int.cast_zero, zero_mul, add_zero] at hn
      linarith [hn.1, ht.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [hn.2, ht.1]
  obtain ⟨l, hls, hlow, hhi, hexp⟩ := exists_log_ratio (u := u) haa' ha'm₁ (hm₁m.trans hmd)
    (fun t ht => ((planeEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((hq i).sub contDiff_const)).contDiffAt).mul (hfs.contDiffAt.inv (hf0 t ⟨ht.1.le, ht.2⟩)))
    (fun t ht => mul_ne_zero (fun h => hqB t ⟨ht.1.le, ht.2⟩ (by simpa [sub_eq_zero] using h))
      (inv_ne_zero (hf0 t ⟨ht.1.le, ht.2⟩)))
    (fun t ht => by
      rw [hudef]
      simp only
      rw [hsame t ⟨ht.1.le, ht.2⟩]
      exact mul_inv_cancel₀ (hf0 t ⟨ht.1.le, lt_of_le_of_lt ht.2 (by linarith)⟩))
    (c := -1) (fun t ht => by
      rw [hudef]
      simp only
      rw [hflip t ht, map_neg, neg_mul]
      exact congrArg Neg.neg (mul_inv_cancel₀ (hf0 t ⟨by linarith [ht.1], ht.2⟩)))
  set cut : ℝ → ℝ := fun t => Real.smoothTransition ((b - t) / (b - d)) with hcut
  have hcut1 : ∀ t, t ≤ d → cut t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hcut0 : ∀ t, b ≤ t → cut t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  set E : ℝ → ℝ → ℂ := fun s t => Complex.exp ((s * cut t : ℝ) * l t) with hE
  have hEs : ContDiff ℝ ∞ fun x : ℝ × ℝ => E x.1 x.2 := by
    refine Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_snd).div_const _)))).mul
      (hls.comp contDiff_snd))
  set g : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s t => planeEquiv.symm ((E s t - 1) * f t) with hg
  have hgs : ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.1 x.2 :=
    planeEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((hEs.sub contDiff_const).mul (hfs.comp contDiff_snd))
  have hg0 : ∀ s t, t ∉ Icc a' b → g s t = 0 := by
    intro s t ht
    have : E s t = 1 := by
      rcases le_or_gt t a' with h | h
      · simp [hE, hlow t h]
      · simp [hE, hcut0 t (not_le.1 fun hle => ht ⟨h.le, hle⟩).le]
    simp [hg, this]
  set P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s j t => p j t + if j = i then repeatCircle a (g s) t else 0 with hP
  have hPs : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 j x.2 := by
    intro j
    refine ((hp.contDiff_proj j).comp contDiff_snd).add ?_
    by_cases hj : j = i
    · simp only [hj, if_true]
      exact contDiff_repeatCircle hgs haa' (by linarith) hba hg0
    · simp only [hj, if_false]
      exact contDiff_const
  have hPper : ∀ s j, Function.Periodic (P s j) (2 * Real.pi) := fun s j t => by
    simp only [hP, hp.periodic_proj j t, periodic_repeatCircle a (g s) t]
  have hPwin : ∀ s, ∀ t ∈ Ico a d, P s i t = B + planeEquiv.symm (E s t * f t) := by
    intro s t ht
    have hmem : t ∈ Ico a (a + 2 * Real.pi) := ⟨ht.1, by linarith [ht.2]⟩
    simp only [hP, if_true, repeatCircle_of_mem hmem, hg, sub_mul, one_mul, map_sub]
    rw [show planeEquiv.symm (f t) = p i t - B by simp [hfdef]]
    abel
  have hPfix : ∀ s (y : CirclePoint k),
      (∀ n : ℤ, y.1 = i → y.2 + n * (2 * Real.pi) ∉ Ioo a d) → P s y.1 y.2 = p y.1 y.2 := by
    intro s y hy
    simp only [hP]
    split_ifs with hj
    · rw [add_eq_left]
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y.2 a
      rw [zsmul_eq_mul] at hn
      rw [repeatCircle_add_int n hn]
      by_cases hmem : y.2 + n * (2 * Real.pi) ∈ Icc d b
      · simp [hg, hfdef, hstop _ hmem]
      · refine hg0 _ _ fun h => ?_
        rcases lt_or_ge (y.2 + n * (2 * Real.pi)) d with h' | h'
        · exact hy n hj ⟨by linarith [h.1], h'⟩
        · exact hmem ⟨h', h.2⟩
    · rw [add_zero]
  -- heights on the moving part
  have hzlow : ∀ t ∈ Ioc a m, z i a < z i t := fun t ht =>
    strictMonoOn_of_deriv_pos (convex_Icc a m) (hp.contDiff_height i).continuous.continuousOn
      (fun s hs => by rw [interior_Icc] at hs; exact hup s ⟨hs.1.le, hs.2⟩)
      ⟨le_rfl, ham.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hanti : StrictAntiOn (z i) (Icc m b) :=
    strictAntiOn_of_deriv_neg (convex_Icc m b) (hp.contDiff_height i).continuous.continuousOn
      fun s hs => by rw [interior_Icc] at hs; exact hdown s ⟨hs.1, hs.2.le⟩
  have hmono : StrictMonoOn (z i) (Icc a m) :=
    strictMonoOn_of_deriv_pos (convex_Icc a m) (hp.contDiff_height i).continuous.continuousOn
      fun s hs => by rw [interior_Icc] at hs; exact hup s ⟨hs.1.le, hs.2⟩
  have hzge : ∀ t ∈ Ico a d, z i a ≤ z i t := by
    intro t ht
    rcases le_or_gt t m with h | h
    · exact hmono.monotoneOn ⟨le_rfl, ham.le⟩ ⟨ht.1, h⟩ ht.1
    · have h1 : z i a < z i m₁ := hzlow m₁ ⟨by linarith, hm₁m.le⟩
      have h2 : z i d ≤ z i t :=
        hanti.antitoneOn ⟨h.le, by linarith [ht.2]⟩ ⟨hmd.le, hdb.le⟩ ht.2.le
      linarith
  have hEne : ∀ s t, E s t ≠ 0 := fun s t => Complex.exp_ne_zero _
  have hEconst : ∀ s, ∀ t ∈ Icc m₁ d, E s t = E s m₁ := fun s t ht => by
    simp only [hE, hhi t ht.1, hcut1 t ht.2, hcut1 m₁ (by linarith)]
  have hradial : StrictAntiOn (fun t => ‖f t‖ ^ 2) (Ico m₁ d) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico m₁ d)
      ((hfs.continuous.norm.pow 2).continuousOn) fun t ht => ?_
    rw [interior_Ico] at ht
    have hd : HasDerivAt (fun s => ‖p i s - B‖ ^ 2)
        (2 * inner ℝ (p i t - B) (deriv (p i) t)) t := by
      simpa using
        ((((hp.contDiff_proj i).differentiable (by simp) t).hasDerivAt).sub_const B).norm_sq
    have e : (fun s => ‖f s‖ ^ 2) = fun s => ‖p i s - B‖ ^ 2 := by
      funext s
      rw [hfdef]
      simp only [LinearIsometryEquiv.norm_map]
    rw [e, hd.deriv]
    linarith [hin t ⟨ht.1.le, ht.2⟩]
  -- outside the window nothing moves
  have hrest : ∀ y : CirclePoint k, (∀ n : ℤ, y.1 = i → y.2 + n * (2 * Real.pi) ∉ Icc a b) →
      ∀ᶠ r in 𝓝 y.2, ∀ s, P s y.1 r = p y.1 r := by
    rintro ⟨j, t⟩ hw
    by_cases hj : j = i
    · subst hj
      have hno : ∀ n : ℤ, t + n * (2 * Real.pi) ∉ Icc a b := fun n => hw n rfl
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t b
      rw [zsmul_eq_mul] at hn
      have hlo : b < t + n * (2 * Real.pi) := hn.1.lt_of_ne fun he => hno n
        ⟨by linarith, he.ge⟩
      have hhigh' : t + n * (2 * Real.pi) < a + 2 * Real.pi := by
        by_contra hc
        exact hno (n - 1) ⟨by push_cast; linarith [not_lt.1 hc], by push_cast; linarith [hn.2]⟩
      have hopen : ∀ᶠ r in 𝓝 t, r + n * (2 * Real.pi) ∈ Ioo b (a + 2 * Real.pi) :=
        (continuous_id.add continuous_const).continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds ⟨hlo, hhigh'⟩)
      filter_upwards [hopen] with r hr s
      refine hPfix s (j, r) fun n' _ hn' => ?_
      have hπ := Real.pi_pos
      rcases lt_trichotomy n' n with h | rfl | h
      · have : (n' : ℝ) ≤ n - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [hn'.1, hr.2]
      · linarith [hn'.2, hr.1]
      · have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
        nlinarith [hn'.2, hr.1]
    · exact Filter.Eventually.of_forall fun r s => hPfix s (j, r) fun n hji => absurd hji hj
  have hspatial : ∀ s, IsSpatialOff K O (P s) z := by
    intro s
    refine ⟨fun j => (hPs j).comp (contDiff_const.prodMk contDiff_id), hp.contDiff_height,
      hPper s, hp.periodic_height, ?_, fun x hxK y hyK hxy hz => ?_, fun x hxK hxO => ?_⟩
    · rintro ⟨j, t⟩ hjt hdt
      by_cases hw : ∃ n : ℤ, j = i ∧ t + n * (2 * Real.pi) ∈ Icc a b
      · obtain ⟨n, rfl, hn⟩ := hw
        have hper : ∀ {F : ℝ → EuclideanSpace ℝ (Fin 2)}, Function.Periodic F (2 * Real.pi) →
            deriv F (t + n * (2 * Real.pi)) = deriv F t := fun hF =>
          (periodic_deriv hF).int_mul n t
        have hzper : deriv (z j) (t + n * (2 * Real.pi)) = deriv (z j) t :=
          (periodic_deriv (hp.periodic_height j)).int_mul n t
        set τ := t + n * (2 * Real.pi) with hτ
        rw [← hzper]
        rcases lt_trichotomy τ m with h | h | h
        · exact (hup τ ⟨hn.1, h⟩).ne'
        · exfalso
          have hev : P s j =ᶠ[𝓝 τ] fun r => B + planeEquiv.symm (E s m₁ * f r) := by
            filter_upwards [isOpen_Ioo.mem_nhds (show τ ∈ Ioo m₁ d by rw [h]; exact ⟨hm₁m, hmd⟩)]
              with r hr
            rw [hPwin s r ⟨by linarith [hr.1], hr.2⟩, hEconst s r ⟨hr.1.le, hr.2.le⟩]
          have hder : HasDerivAt (fun r => B + planeEquiv.symm (E s m₁ * f r))
              (planeEquiv.symm (E s m₁ * deriv f τ)) τ :=
            (planeEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
              |>.comp_hasDerivAt τ
                (((hfs.differentiable (by simp) τ).hasDerivAt).const_mul _)).const_add B
          have hzero : planeEquiv.symm (E s m₁ * deriv f τ) = 0 := by
            rw [← hder.deriv, ← hev.deriv_eq, hper (hPper s j)]
            exact hdt
          have hfd : deriv f τ = planeEquiv (deriv (p j) τ) :=
            ((planeEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
              τ ((((hp.contDiff_proj j).differentiable (by simp) τ).hasDerivAt).sub_const B)).deriv
          have : deriv (p j) τ = 0 := by
            have := (mul_eq_zero.1 (planeEquiv.symm.map_eq_zero_iff.1 hzero)).resolve_left
              (hEne s m₁)
            rw [hfd] at this
            exact planeEquiv.map_eq_zero_iff.1 this
          have := hin τ (by rw [h]; exact ⟨hm₁m.le, hmd⟩)
          simp_all
        · exact (hdown τ ⟨h, hn.2⟩).ne
      · push Not at hw
        have hev : P s j =ᶠ[𝓝 t] p j := (hrest (j, t) hw).mono fun r hr => hr s
        rw [hev.deriv_eq] at hdt
        exact hp.immersed (j, t) hjt hdt
    · -- injectivity
      have key : ∀ x : CirclePoint k, ∀ y ∉ K, P s x.1 x.2 = P s y.1 y.2 →
          z x.1 x.2 = z y.1 y.2 → x.1 = i → x.2 ∈ Ico a d → SamePoint x y := by
        rintro x ⟨j, r⟩ hyK hxy hz hxi hx
        by_cases hy : ∃ n : ℤ, j = i ∧ r + n * (2 * Real.pi) ∈ Icc a b
        · obtain ⟨n, rfl, hn⟩ := hy
          have hs : SamePoint (k := k) (j, r) (j, r + n * (2 * Real.pi)) :=
            ⟨rfl, -n, by push_cast; ring⟩
          set τ := r + n * (2 * Real.pi) with hτ
          rw [hs.apply_eq (hPper s)] at hxy
          rw [hs.apply_eq hp.periodic_height] at hz
          refine SamePoint.trans ?_ hs.symm
          rw [hxi] at hxy hz
          suffices x.2 = τ by exact ⟨hxi, 0, by simp [this]⟩
          simp only at hxy hz ⊢
          have hτd : τ < d := by
            by_contra hc
            have : P s j τ = B := by
              rw [hPfix s (j, τ) fun n' _ hn' => ?_, hstop τ ⟨not_lt.1 hc, hn.2⟩]
              have hπ := Real.pi_pos
              rcases lt_trichotomy n' 0 with h | rfl | h
              · have : (n' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
                nlinarith [hn'.1, hn.2]
              · simp only [Int.cast_zero, zero_mul, add_zero] at hn'
                linarith [hn'.2, not_lt.1 hc]
              · have : (1 : ℝ) ≤ n' := by exact_mod_cast h
                nlinarith [hn'.2, hn.1]
            rw [this, hPwin s _ hx, add_eq_left, planeEquiv.symm.map_eq_zero_iff] at hxy
            exact mul_ne_zero (hEne _ _) (hf0 _ hx) hxy
          have late : ∀ u ∈ Ico a d, ∀ v ∈ Ico a d, u ≤ m → m < v → z j u = z j v →
              P s j u = P s j v → u = v := by
            intro u hu v hv hum hmv hzuv hPuv
            have hu1 : m₁ < u := by
              by_contra hc
              have h1 : z j u ≤ z j m₁ :=
                hmono.monotoneOn ⟨hu.1, hum⟩ ⟨by linarith, hm₁m.le⟩ (not_lt.1 hc)
              have h2 : z j d ≤ z j v :=
                hanti.antitoneOn ⟨hmv.le, by linarith [hv.2]⟩ ⟨hmd.le, hdb.le⟩ hv.2.le
              linarith
            rw [hPwin s u hu, hPwin s v hv, hEconst s u ⟨hu1.le, hu.2.le⟩,
              hEconst s v ⟨by linarith, hv.2.le⟩, add_right_inj, planeEquiv.symm.injective.eq_iff,
              mul_right_inj' (hEne _ _)] at hPuv
            exact hradial.injOn ⟨hu1.le, hu.2⟩ ⟨by linarith, hv.2⟩ (by simp [hPuv])
          rcases le_or_gt x.2 m with hxm | hxm <;> rcases le_or_gt τ m with hτm | hτm
          · exact hmono.injOn ⟨hx.1, hxm⟩ ⟨hn.1, hτm⟩ hz
          · exact late _ hx _ ⟨hn.1, hτd⟩ hxm hτm hz hxy
          · exact (late _ ⟨hn.1, hτd⟩ _ hx hτm hxm hz.symm hxy.symm).symm
          · exact hanti.injOn ⟨hxm.le, by linarith [hx.2]⟩ ⟨hτm.le, hn.2⟩ hz
        · push Not at hy
          have h1 := hoff (j, r) hyK hy
          have h2 := hzge x.2 hx
          rw [hxi] at hz
          simp only at hz h1
          linarith
      by_cases hx : ∃ n : ℤ, x.1 = i ∧ x.2 + n * (2 * Real.pi) ∈ Ioo a d
      · obtain ⟨n, hxi, hn⟩ := hx
        have hs : SamePoint x (x.1, x.2 + n * (2 * Real.pi)) := ⟨rfl, -n, by push_cast; ring⟩
        rw [hs.apply_eq (hPper s)] at hxy
        rw [hs.apply_eq hp.periodic_height] at hz
        exact hs.trans (key _ y hyK hxy hz hxi ⟨hn.1.le, hn.2⟩)
      · by_cases hy : ∃ n : ℤ, y.1 = i ∧ y.2 + n * (2 * Real.pi) ∈ Ioo a d
        · obtain ⟨n, hyi, hn⟩ := hy
          have hs : SamePoint y (y.1, y.2 + n * (2 * Real.pi)) := ⟨rfl, -n, by push_cast; ring⟩
          rw [hs.apply_eq (hPper s)] at hxy
          rw [hs.apply_eq hp.periodic_height] at hz
          exact (hs.trans (key _ x hxK hxy.symm hz.symm hyi ⟨hn.1.le, hn.2⟩)).symm
        · push Not at hx hy
          rw [hPfix s x hx, hPfix s y hy] at hxy
          exact hp.injective x hxK y hyK hxy hz
    · by_cases hx : ∃ n : ℤ, x.1 = i ∧ x.2 + n * (2 * Real.pi) ∈ Ioo a d
      · obtain ⟨n, hxi, hn⟩ := hx
        have h := hzge _ ⟨hn.1.le, hn.2⟩
        rw [(hp.periodic_height i).int_mul n x.2, ← hxi] at h
        rw [hxi] at h ⊢
        linarith
      · push Not at hx
        rw [hPfix s x hx] at hxO
        exact hp.above x hxK hxO
  refine joinedOff_of_family (P := P) (Z := fun _ => z) hPs
    (fun j => (hp.contDiff_height j).comp contDiff_snd) hspatial
    (fun x hx => (hrest x (hK x hx)).mono fun t ht s => ⟨ht s, rfl⟩) ⟨?_, rfl⟩ ⟨?_, rfl⟩
  · funext j t
    simp only [hP]
    split_ifs
    · rw [add_eq_left, repeatCircle]
      simp [hg, hE]
    · rw [add_zero]
  · funext j t
    by_cases hw : ∃ n : ℤ, j = i ∧ t + n * (2 * Real.pi) ∈ Ioo a d
    · obtain ⟨n, rfl, hn⟩ := hw
      rw [← (hPper 1 j).int_mul n t, ← (hqper j).int_mul n t, hPwin 1 _ ⟨hn.1.le, hn.2⟩]
      have := hexp _ hn
      simp only [hE, hcut1 _ hn.2.le, one_mul, Complex.ofReal_one, this, hudef]
      rw [mul_assoc, inv_mul_cancel₀ (hf0 _ ⟨hn.1.le, hn.2⟩), mul_one]
      simp
    · push Not at hw
      rw [hPfix 1 (j, t) hw]
      exact (hqp j t fun n hji hn => hw n hji ⟨by linarith [hn.1], hn.2⟩).symm

end Diagram.Layout
