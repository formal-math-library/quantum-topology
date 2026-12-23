import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningMaps

/-!
# The maps of heights of a turning slice

The change of height of a slice is continued on the two arms into a band at the turning value,
inside which corresponding points of the arms are translated horizontally. This gives maps of the
heights of all strands.

## Main results

* `RibbonSkein.OtherBridge.exists_turn_maps`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open SliceIndex

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The maps of the strands from those of the sides and of the two arms. -/
abbrev strandMaps {x : SlicedTangle.Slice κ Coupon} (g : ℝ → ℝ) (G₀ : Fin 2 → ℝ → ℝ) :
    SliceIndex x 2 → ℝ → ℝ :=
  Sum.elim (fun _ => g) (Sum.elim G₀ fun _ => g)

/-- A strictly increasing map keeps the order of multiples by a sign. -/
theorem sign_mul_lt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {g : ℝ → ℝ} (hg : StrictMono g) {u v : ℝ}
    (h : σ * u < σ * v) : σ * g u < σ * g v := by
  rcases hσ with rfl | rfl
  · simpa using hg (by simpa using h)
  · simpa using hg (by simpa using h)

/-- **The maps of a turn.** A change of height outside a narrow band at the turning value and the
translation inside it on both arms give maps of the heights of all strands. -/
theorem exists_turn_maps (x : SlicedTangle.Slice κ Coupon)
    {γ δ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))}
    {a b σ f m m' x₀ xs ε ε' η₁ r r' : ℝ} {H Z Hs Zs g : ℝ → ℝ}
    (hσ : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a) (hη₁ : 0 < η₁) (hm : m ∈ Ioo (a + η₁) (b - η₁))
    (hP : IsTurn γ σ m x₀ ε H Z) (hQ : IsTurn δ σ m' xs ε' Hs Zs)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) (hgl : EqOn g id (Iic (a + η₁)))
    (hgr : EqOn g id (Ici (b - η₁))) (hgm : g m = m') (hr : 0 < r) (hr' : 0 < r') :
    ∃ (ηb ε₁ : ℝ) (g₀ G₀ : Fin 2 → ℝ → ℝ),
      0 < ε₁ ∧ ε₁ ≤ ε ∧ ε₁ ≤ ε' ∧
      (0 < ηb ∧ ηb ≤ r ∧ a + η₁ < m - ηb ∧ m + ηb < b - η₁) ∧
      (∀ w ∈ Ioo (g (m - ηb)) (g (m + ηb)), |w - m'| ≤ r') ∧
      IsStrandMap a b f m m' ηb g (strandMaps (x := x) g G₀) ∧
      (∀ j, ∀ u ∈ uIcc m f, |u - m| < ηb → ∃ t ∈ Icc 0 ε, H (x₀ + armSign j * t) = u) ∧
      (∀ j, ∀ w ∈ uIcc m' f, w ∈ Ioo (g (m - ηb)) (g (m + ηb)) →
        ∃ t ∈ Icc 0 ε', Hs (xs + armSign j * t) = w) ∧
      (∀ j, ContDiff ℝ ∞ (g₀ j) ∧ (∀ t, 0 < deriv (g₀ j) t) ∧
        (∀ u, ηb ≤ σ * (u - m) → g₀ j u = g u) ∧
        ∀ u, σ * H (x₀ + armSign j * (ε₁ / 8)) ≤ σ * u → G₀ j u = g₀ j u) ∧
      ∀ j, ∀ t ∈ Icc 0 ε₁, H (x₀ + armSign j * t) ∈ uIcc m f ∧
        |H (x₀ + armSign j * t) - m| < ηb ∧
        G₀ j (H (x₀ + armSign j * t)) = Hs (xs + armSign j * t) := by
  have hσ' : σ = 1 ∨ σ = -1 := hσ.imp And.left And.left
  have hσ0 : σ ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hgf : g f = f := by
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hgr (show f - η₁ ≤ f by linarith), hgl (show f ≤ f + η₁ by linarith)]
  have hga : g a = a := hgl (show a ≤ a + η₁ by linarith)
  have hgb : g b = b := hgr (show b - η₁ ≤ b by linarith)
  have hm' : m' ∈ Ioo a b :=
    ⟨by rw [← hgm, ← hga]; exact hmono (by linarith [hm.1]),
      by rw [← hgm, ← hgb]; exact hmono (by linarith [hm.2])⟩
  have hσf : σ * m < σ * f := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hm.1, hm.2]
  have hσf' : σ * m' < σ * f := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hm'.1, hm'.2]
  have hend : ∀ j, 0 < σ * (H (x₀ + armSign j * ε) - m) := fun j => by
    have := hP.strictMonoOn j (left_mem_Icc.2 hP.pos.le) (right_mem_Icc.2 hP.pos.le) hP.pos
    simp only [mul_zero, add_zero, hP.height_top] at this
    linarith
  have hend' : ∀ j, 0 < σ * (Hs (xs + armSign j * ε') - m') := fun j => by
    have := hQ.strictMonoOn j (left_mem_Icc.2 hQ.pos.le) (right_mem_Icc.2 hQ.pos.le) hQ.pos
    simp only [mul_zero, add_zero, hQ.height_top] at this
    linarith
  have hgc := hg.continuous
  obtain ⟨ηb, hηb, hηr, hηa, hηb', hgu, hgd, hηP, hηQ⟩ : ∃ t : ℝ, 0 < t ∧ t < r ∧
      a + η₁ < m - t ∧ m + t < b - η₁ ∧ g (m + t) - m' < r' ∧ m' - g (m - t) < r' ∧
      (∀ j, t < σ * (H (x₀ + armSign j * ε) - m)) ∧
      ∀ j, σ * (g (m + σ * t) - m') < σ * (Hs (xs + armSign j * ε') - m') :=
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_at_zero (f := fun t => t) (g := fun _ => r) (by fun_prop) (by fun_prop)
        hr).and
      ((eventually_lt_at_zero (f := fun _ => a + η₁) (g := fun t => m - t) (by fun_prop)
        (by fun_prop) (by simpa using hm.1)).and
      ((eventually_lt_at_zero (f := fun t => m + t) (g := fun _ => b - η₁) (by fun_prop)
        (by fun_prop) (by simpa using hm.2)).and
      ((eventually_lt_at_zero (f := fun t => g (m + t) - m') (g := fun _ => r') (by fun_prop)
        (by fun_prop) (by simpa [hgm] using hr')).and
      ((eventually_lt_at_zero (f := fun t => m' - g (m - t)) (g := fun _ => r') (by fun_prop)
        (by fun_prop) (by simpa [hgm] using hr')).and
      ((eventually_all.2 fun j => eventually_lt_at_zero (f := fun t => t)
          (g := fun _ => σ * (H (x₀ + armSign j * ε) - m)) (by fun_prop) (by fun_prop)
          (hend j)).and
        (eventually_all.2 fun j => eventually_lt_at_zero
          (f := fun t => σ * (g (m + σ * t) - m'))
          (g := fun _ => σ * (Hs (xs + armSign j * ε') - m')) (by fun_prop) (by fun_prop)
          (by simpa [hgm] using hend' j))))))))).exists
  obtain ⟨ε₁, ⟨hε₁, hε₁le⟩, harm⟩ := hP.exists_arm_changes hQ hσ' hg hg' hgm hηb
  choose hηarm g₀ hg₀ hg₀' hagree hfar₀ using harm
  have hεP : ε₁ ≤ ε := hε₁le.trans (min_le_left _ _)
  have hεQ : ε₁ ≤ ε' := hε₁le.trans (min_le_right _ _)
  have hI : Icc 0 ε₁ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hεP
  have hI' : Icc 0 ε₁ ⊆ Icc 0 ε' := Icc_subset_Icc le_rfl hεQ
  have hbandf : σ * m + ηb < σ * f := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hzone : ∀ j, ∀ t ∈ Icc 0 ε₁, σ * m ≤ σ * H (x₀ + armSign j * t) ∧
      σ * H (x₀ + armSign j * t) < σ * m + ηb := fun j t ht => by
    have h1 := (hP.strictMonoOn j).monotoneOn (left_mem_Icc.2 hP.pos.le) (hI ht) ht.1
    have h2 := (hP.strictMonoOn j).monotoneOn (hI ht) (hI ⟨hε₁.le, le_rfl⟩) ht.2
    simp only [mul_zero, add_zero, hP.height_top] at h1 h2
    exact ⟨h1, lt_of_le_of_lt h2 (by linarith [hηarm j])⟩
  have hH := hP.smooth_height.continuous
  have hHs := hQ.smooth_height.continuous
  have hG := fun j => exists_arm_map (h := fun t => H (x₀ + armSign j * t))
    (k := fun t => Hs (xs + armSign j * t)) (m := m) (m' := m') (f := f) (g₀ := g₀ j)
    (ε₀ := ε₁ / 8) (ε := ε₁) hσ0 (by linarith) (by linarith) (by fun_prop) (by fun_prop)
    ((hP.strictMonoOn j).mono hI) ((hQ.strictMonoOn j).mono hI')
    (by simp [hP.height_top]) (by simp [hQ.height_top]) (hg₀ j).continuous
    (fun u v => sign_mul_lt hσ' (strictMono_of_deriv_pos (hg₀' j))) (hagree j)
    (by linarith [(hzone j (ε₁ / 8) ⟨by linarith, by linarith⟩).2])
  choose G₀ hGzone hGfar hGmono hGsurj using hG
  have hGm : ∀ j, G₀ j m = m' := fun j => by
    simpa [hP.height_top, hQ.height_top] using hGzone j 0 (left_mem_Icc.2 hε₁.le)
  have hGf : ∀ j u, σ * m + ηb ≤ σ * u → G₀ j u = g u := fun j u hu => by
    rw [hGfar j u (by linarith [(hzone j (ε₁ / 8) ⟨by linarith, by linarith⟩).2])]
    exact hfar₀ j u (by linarith)
  have hGf' : ∀ j, G₀ j f = f := fun j => (hGf j f hbandf.le).trans hgf
  have hmid : ∀ u, u ∈ uIcc m f ↔ σ * m ≤ σ * u ∧ σ * u ≤ σ * f := fun u =>
    mem_uIcc_iff_of_sign hσ' hσf
  have hmid' : ∀ u, u ∈ uIcc m' f ↔ σ * m' ≤ σ * u ∧ σ * u ≤ σ * f := fun u =>
    mem_uIcc_iff_of_sign hσ' hσf'
  have habs : ∀ u, σ * m ≤ σ * u → |u - m| = σ * u - σ * m := fun u hu => by
    rcases hσ' with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have hGlt : ∀ j u, u ∈ uIcc m f → σ * u < σ * m + ηb →
      σ * m' ≤ σ * G₀ j u ∧ σ * G₀ j u < σ * g (m + σ * ηb) := fun j u hu hu' => by
    obtain ⟨hu0, -⟩ := (hmid u).1 hu
    have htop : σ * (m + σ * ηb) = σ * m + ηb := by rcases hσ' with rfl | rfl <;> ring
    refine ⟨?_, ?_⟩
    · rcases hu0.eq_or_lt with e | e
      · rw [← mul_left_cancel₀ hσ0 e, hGm]
      · exact hGm j ▸ (hGmono j m u le_rfl e).le
    · rw [← hGf j (m + σ * ηb) htop.ge]
      exact hGmono j u _ hu0 (by rwa [htop])
  have hmap : ∀ j, MapsTo (G₀ j) (uIcc m f) (uIcc m' f) := fun j u hu => by
    obtain ⟨h0, h1⟩ := (hmid u).1 hu
    refine (hmid' _).2 ⟨?_, ?_⟩
    · rcases h0.eq_or_lt with e | e
      · rw [← mul_left_cancel₀ hσ0 e, hGm]
      · exact hGm j ▸ (hGmono j m u le_rfl e).le
    · rcases h1.eq_or_lt with e | e
      · rw [mul_left_cancel₀ hσ0 e, hGf']
      · exact hGf' j ▸ (hGmono j u f h0 e).le
  have hside : ∀ (i : Fin x.left.length ⊕ Fin x.right.length),
      MapsTo g (Icc a b) (Icc a b) ∧ SurjOn g (Icc a b) (Icc a b) := fun _ => by
    refine ⟨fun u hu => ⟨hga ▸ hmono.monotone hu.1, hgb ▸ hmono.monotone hu.2⟩, ?_⟩
    have := intermediate_value_Icc (show a ≤ b by linarith [hm.1, hm.2]) hgc.continuousOn
    rwa [hga, hgb] at this
  refine ⟨ηb, ε₁, g₀, G₀, hε₁, hεP, hεQ, ⟨hηb, hηr.le, hηa, hηb'⟩, fun w hw => ?_,
    ⟨hmono, fun i u hu hfar => ?_, fun i u hu hnear => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
      hGm⟩, fun j u hu hnear => ?_, fun j w hw hnear => ?_,
    fun j => ⟨hg₀ j, hg₀' j, hfar₀ j, hGfar j⟩,
    fun j t ht => ⟨?_, ?_, hGzone j t ht⟩⟩
  · rw [abs_le]
    constructor <;> linarith [hw.1, hw.2]
  · rcases i with i | j | i
    · rfl
    · obtain ⟨h0, -⟩ := (hmid u).1 hu
      exact hGf j u (by linarith [habs u h0])
    · rfl
  · obtain ⟨h1, h2⟩ := abs_lt.1 hnear
    rcases i with i | j | i
    · exact ⟨hmono (by linarith), hmono (by linarith)⟩
    · obtain ⟨h0, -⟩ := (hmid u).1 hu
      obtain ⟨k1, k2⟩ := hGlt j u hu (by linarith [habs u h0])
      have hlo : g (m - ηb) < m' := hgm ▸ hmono (by linarith)
      have hhi : m' < g (m + ηb) := hgm ▸ hmono (by linarith)
      rcases hσ' with rfl | rfl
      · simp only [one_mul] at k1 k2
        exact ⟨hlo.trans_le k1, k2⟩
      · simp only [neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff, ← sub_eq_add_neg] at k1 k2
        exact ⟨k2, k1.trans_lt hhi⟩
    · exact ⟨hmono (by linarith), hmono (by linarith)⟩
  · rcases i with i | j | i
    · exact hmono.strictMonoOn _
    · intro u hu v hv huv
      obtain ⟨hu0, -⟩ := (hmid u).1 hu
      obtain ⟨hv0, -⟩ := (hmid v).1 hv
      rcases hσ' with rfl | rfl
      · simpa using hGmono j u v hu0 (by linarith)
      · simpa using hGmono j v u hv0 (by linarith)
    · exact hmono.strictMonoOn _
  · rcases i with i | j | i
    exacts [(hside (.inl i)).1, hmap j, (hside (.inr i)).1]
  · rcases i with i | j | i
    · exact (hside (.inl i)).2
    · intro w hw
      obtain ⟨h0, h1⟩ := (hmid' w).1 hw
      obtain ⟨u, hu0, hu1, hue⟩ := hGsurj j w h0 (by
        rwa [hfar₀ j f (by linarith), hgf])
      exact ⟨u, (hmid u).2 ⟨hu0, hu1⟩, hue⟩
    · exact (hside (.inr i)).2
  · obtain ⟨h0, -⟩ := (hmid u).1 hu
    exact hP.exists_param hσ0 j h0 (by linarith [habs u h0, hηP j])
  · obtain ⟨h0, -⟩ := (hmid' w).1 hw
    refine hQ.exists_param hσ0 j h0 (le_of_lt ?_)
    have : σ * w < σ * g (m + σ * ηb) := by
      rcases hσ' with rfl | rfl
      · simpa using hnear.2
      · simpa [← sub_eq_add_neg] using hnear.1
    linarith [hηQ j]
  · obtain ⟨h1, h2⟩ := hzone j t ht
    exact (hmid _).2 ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := hzone j t ht
    rw [habs _ h1]
    linarith

end RibbonSkein.OtherBridge
