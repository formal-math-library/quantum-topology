/-
Associativity of the gluings of slabs along standard seams.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GlueChange
import Canon.Bridge.Proofs.Bord2.Geometry.GraphClass

/-!
# Standard seams of three bordisms

The slabs of three composable bordisms are glued in two ways to the slab of their composite.  For
any choice of standard seams the isomorphism between the two gluings has the class of the equality
of the two composites.

## Main results

* `Bridge.Bord2.exists_standardSeams_assoc`: seams for which the isomorphism is a time change.
* `Bridge.Bord2.IsStandardSeam.exists_assoc`, `Bridge.Bord2.IsStandardSeam.exists_orientedAssoc`.
-/

open Set Filter Topology Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {ε : Type} [InvolutiveNeg ε] {X Y Z W : BordismPoints ε}

/-- A time change of the source of a map of slabs goes over to one of the target, which fixes the
times outside the image. -/
theorem IsTimeChange.exists_push {M : MooreBordism X Y} {K : MooreBordism Z W} {φ γ : ℝ → ℝ}
    (hφ : IsSlabEmbedding M K φ) (h : IsTimeChange M γ) :
    ∃ δ, IsTimeChange K δ ∧ (∀ t, δ (φ t) = φ (γ t)) ∧
      ∀ x, x ≤ φ 0 ∨ φ 1 ≤ x → δ x = x := by
  have hn := hφ.normaliser
  obtain ⟨m, hm, hfix⟩ := h.exists_fix
  have hφs : ∀ x, φ (hn.homeo.symm x) = x := hn.homeo.apply_symm_apply
  have hsymm : ∀ t, hn.homeo.symm (φ t) = t := hn.homeo.symm_apply_apply
  have hout : ∀ x, x < φ m ∨ φ (1 - m) < x → φ (γ (hn.homeo.symm x)) = x := fun x hx => by
    rw [hfix, hφs]
    rwa [← hn.strictMono.lt_iff_lt, ← hn.strictMono.lt_iff_lt (a := 1 - m), hφs]
  refine ⟨fun x => φ (γ (hn.homeo.symm x)),
    ⟨hn.comp (h.normaliser.comp hn.symm),
      ⟨min (φ m) (1 - φ (1 - m)), lt_min ((hφ.nonneg).trans_lt (hn.strictMono hm))
        (sub_pos.2 ((hn.strictMono (by linarith)).trans_le hφ.le_one)), fun x hx => hout x ?_⟩,
      fun x => ?_⟩,
    fun t => by simp only [hsymm], fun x hx => hout x ?_⟩
  · rcases hx with hx | hx
    · exact Or.inl (hx.trans_le (min_le_left _ _))
    · exact Or.inr (by linarith [min_le_right (φ m) (1 - φ (1 - m))])
  · rcases lt_or_ge x (φ m) with hx₁ | hx₁
    · exact Or.inl (eventually_of_mem (Iio_mem_nhds hx₁) fun z hz => hout z (Or.inl hz))
    rcases lt_or_ge (φ (1 - m)) x with hx₂ | hx₂
    · exact Or.inl (eventually_of_mem (Ioi_mem_nhds hx₂) fun z hz => hout z (Or.inr hz))
    set y := hn.homeo.symm x with hy
    have hy₁ : m ≤ y := by rw [← hn.strictMono.le_iff_le, hφs]; exact hx₁
    have hy₂ : y ≤ 1 - m := by rw [← hn.strictMono.le_iff_le, hφs]; exact hx₂
    rcases h.exists_interval y with hid | ⟨p, q, P, hyI, hp, hq, hag⟩
    · refine Or.inl ((hn.homeo.symm.continuous.continuousAt.eventually hid).mono fun z hz => ?_)
      show φ (γ (hn.homeo.symm z)) = z
      rw [hz]
      exact hφs z
    -- shrink the interval into the unit interval
    have hp' : γ (max p (m / 2)) = max p (m / 2) := by
      rcases max_choice p (m / 2) with e | e <;> rw [e]
      · exact hp
      · exact hfix _ (Or.inl (by linarith))
    have hq' : γ (min q (1 - m / 2)) = min q (1 - m / 2) := by
      rcases min_choice q (1 - m / 2) with e | e <;> rw [e]
      · exact hq
      · exact hfix _ (Or.inr (by linarith))
    refine Or.inr ⟨φ (max p (m / 2)), φ (min q (1 - m / 2)), P, ⟨?_, ?_⟩, by simp only [hsymm, hp'],
      by simp only [hsymm, hq'], ?_⟩
    · rw [← hφs x, ← hy]
      exact hn.strictMono (max_lt hyI.1 (by linarith))
    · rw [← hφs x, ← hy]
      exact hn.strictMono (lt_min hyI.2 (by linarith))
    obtain ⟨U, -, hU, hagU⟩ := hφ.exists_agree
    have h₁ := hag.transport (hn.lineMap BordismAmbient) hn.contDiff_lineMap
      hn.contDiff_lineMap_symm
    rw [hn.transport_cylinder] at h₁
    refine ((hagU.mono inter_subset_left).trans (h₁.mono inter_subset_right)).mono fun z hz =>
      ⟨⟨hU ⟨?_, ?_⟩, trivial⟩, ⟨⟨?_, ?_⟩, trivial⟩⟩
    · exact (hn.strictMono.monotone (le_max_of_le_right (by linarith))).trans hz.1.1.le
    · exact hz.1.2.le.trans (hn.strictMono.monotone (min_le_of_right_le (by linarith)))
    · show p < hn.homeo.symm z.1
      rw [← hn.strictMono.lt_iff_lt, hφs]
      exact (hn.strictMono.monotone (le_max_left _ _)).trans_lt hz.1.1
    · show hn.homeo.symm z.1 < q
      rw [← hn.strictMono.lt_iff_lt, hφs]
      exact hz.1.2.trans_le (hn.strictMono.monotone (min_le_left _ _))
  · rcases hx with hx | hx
    · exact Or.inl (hx.trans_lt (hn.strictMono hm))
    · exact Or.inr ((hn.strictMono (by linarith)).trans_le hx)

variable (M : MooreBordism X Y) (N : MooreBordism Y Z) (P : MooreBordism Z W)

/-- Standard seams for the four gluings of three bordisms whose two presentations of the composite
differ by a time change. -/
theorem exists_standardSeams_assoc : ∃ (a b a' b' c d c' d' γ : ℝ → ℝ),
    IsStandardSeam M N a b ∧ IsStandardSeam N P a' b' ∧ IsStandardSeam (M.comp N) P c d ∧
    IsStandardSeam M (N.comp P) c' d' ∧ IsTimeChange ((M.comp N).comp P) γ ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      γ (c (a t)) = c' t ∧ γ (c (b t)) = d' (a' t) ∧ γ (d t) = d' (b' t) := by
  have hL₁ : 0 ≤ M.length := M.length_nonneg
  have hL' : 0 ≤ N.length := N.length_nonneg
  have hP : 0 ≤ P.length := P.length_nonneg
  obtain ⟨η₁, hη₁, hη₁', hM₁, hN₁, hK₁⟩ := exists_seamWidth M N
  obtain ⟨η₂, hη₂, hη₂', hM₂, hN₂, hK₂⟩ := exists_seamWidth N P
  obtain ⟨η₃, hη₃, hη₃', hM₃, hN₃, hK₃⟩ := exists_seamWidth (M.comp N) P
  obtain ⟨η₄, hη₄, hη₄', hM₄, hN₄, hK₄⟩ := exists_seamWidth M (N.comp P)
  obtain ⟨η₅, hη₅, hη₅'⟩ : ∃ e > 0, 0 < N.length → e ≤ N.length := by
    rcases hL'.lt_or_eq with h | h
    · exact ⟨_, h, fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun h' => absurd h' (by rw [← h]; exact lt_irrefl 0)⟩
  set η := min (min η₁ η₂) (min (min η₃ η₄) η₅)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₃ hη₄) hη₅)
  have hle : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ η₄ ∧ η ≤ η₅ := by simp [η]
  have hη' : η ≤ 1 / 2 := hle.1.trans hη₁'
  set L₁ := M.length with hL₁def
  set L₂ := L₁ + N.length with hL₂def
  obtain ⟨r, E, α, β, C, hE, hr, -, -, w₀, hw₀, hspec⟩ :=
    exists_isSeamPair 0 L₂ (R := N.length + P.length + 1) (half_pos hη) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ L₂), abs_zero,
    abs_of_nonneg (by linarith : 0 ≤ N.length + P.length + 1)] at hr
  obtain ⟨hp, -, hfix, hshift⟩ := hspec L₁ (by rw [abs_of_nonneg hL₁]; linarith)
  obtain ⟨hp', -, hfix', hshift'⟩ := hspec N.length (by rw [abs_of_nonneg hL']; linarith)
  obtain ⟨hq, -, hqfix, hqshift⟩ := hspec L₂ (by rw [abs_of_nonneg (by linarith)])
  simp only [sub_zero, zero_add] at hshift hshift' hqshift
  set A := fun x => α (L₁, x)
  set B := fun x => β (L₁, x)
  set A' := fun x => α (N.length, x)
  set B' := fun x => β (N.length, x)
  set C' := fun x => α (L₂, x)
  set D := fun x => β (L₂, x)
  have narrow : ∀ {e} {T₁ T₂ : BordismPoints ε} {S : MooreBordism T₁ T₂} {p : ℝ}, η ≤ e →
      ∀ {T : BordismPoints ε}, SignedSubmanifold.AgreeOn (Ioo (p - e) (p + e) ×ˢ univ)
        S.toSubmanifold T.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn (Ioo (p - η) (p + η) ×ˢ univ)
        S.toSubmanifold T.toSubmanifold.cylinder := fun he _ h =>
    h.mono fun q hq => ⟨Ioo_subset_Ioo (by linarith) (by linarith) hq.1, trivial⟩
  have hs₁ : IsStandardSeam M N A B := isStandardSeam_of_seamPair hp (by linarith) hη hη'
    (hM₁.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
    (hN₁.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.1, trivial⟩) (narrow hle.1 hK₁) hfix
    fun s hs => hshift s ⟨hs.1, by linarith [hs.2]⟩
  have hs₂ : IsStandardSeam N P A' B' := isStandardSeam_of_seamPair hp' (by linarith) hη hη'
    (hM₂.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
    (hN₂.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.1, trivial⟩) (narrow hle.2.1 hK₂) hfix'
    fun s hs => hshift' s ⟨hs.1, by linarith [hs.2]⟩
  have hs₃ : IsStandardSeam (M.comp N) P C' D :=
    isStandardSeam_of_seamPair (M := M.comp N) (N := P) hq
      (show L₂ + P.length + 2 ≤ r by linarith) hη hη'
      (hM₃.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
      (hN₃.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.2.1, trivial⟩)
      (narrow hle.2.2.1 hK₃) hqfix fun s hs => hqshift s ⟨hs.1, by linarith [hs.2]⟩
  have hs₄ : IsStandardSeam M (N.comp P) A B :=
    isStandardSeam_of_seamPair (M := M) (N := N.comp P) hp
      (show L₁ + (N.length + P.length) + 2 ≤ r by linarith) hη hη'
      (hM₄.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
      (hN₄.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.2.2.1, trivial⟩)
      (narrow hle.2.2.2.1 hK₄) hfix fun s hs => hshift s ⟨hs.1, hs.2⟩
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hp.apply_ends
  obtain ⟨ha0', ha1', hb0', hb1'⟩ := hp'.apply_ends
  obtain ⟨-, hc1, hd0, hd1⟩ := hq.apply_ends
  have hsig : ∀ {s}, s ∈ Icc 0 L₂ → E s = Real.sigmoid s := fun hs =>
    hE.eq_sigmoid _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hsig ⟨hL₁, by linarith⟩] at ha1 hb0
  rw [hsig ⟨by linarith, le_rfl⟩] at hc1 hd0
  have hBi : ∀ x, B (hp.right.homeo.symm x) = x := hp.right.homeo.apply_symm_apply
  have hBs : ∀ x, hp.right.homeo.symm (B x) = x := hp.right.homeo.symm_apply_apply
  have hCi : ∀ x, C' (hq.left.homeo.symm x) = x := hq.left.homeo.apply_symm_apply
  have hCs : ∀ x, hq.left.homeo.symm (C' x) = x := hq.left.homeo.symm_apply_apply
  have hDi : ∀ x, D (hq.right.homeo.symm x) = x := hq.right.homeo.apply_symm_apply
  have hDs : ∀ x, hq.right.homeo.symm (D x) = x := hq.right.homeo.symm_apply_apply
  set w := min w₀ ((1 - Real.sigmoid L₂) / 2)
  have hσ₁ : Real.sigmoid L₁ ≤ Real.sigmoid L₂ := Real.sigmoid_le (by linarith)
  have hw : 0 < w := lt_min hw₀ (by linarith [Real.sigmoid_lt_one L₂])
  have hwle : w ≤ w₀ ∧ w ≤ (1 - Real.sigmoid L₂) / 2 := by simp [w]
  have hw₂ : Real.sigmoid L₂ < 1 - w := by linarith [Real.sigmoid_lt_one L₂]
  set cs : ℝ → ℝ := fun y => if y ≤ Real.sigmoid L₁ then y else B (A' (hp.right.homeo.symm y))
    with hcs
  set γ : ℝ → ℝ := fun x => if x ≤ Real.sigmoid L₂ then cs (hq.left.homeo.symm x)
    else if x < 1 then B (B' (hq.right.homeo.symm x)) else x with hγ
  have hcsfix : ∀ y ≤ Real.sigmoid (L₂ - η / 2), cs y = y := fun y hy => by
    rw [hcs]
    by_cases hy₁ : y ≤ Real.sigmoid L₁
    · simp only [if_pos hy₁]
    simp only [if_neg hy₁]
    have hpos : 0 < N.length := by
      by_contra hc
      refine hy₁ (hy.trans (Real.sigmoid_le ?_))
      linarith
    have hη₅le := hle.2.2.2.2.trans (hη₅' hpos)
    have hy' : hp.right.homeo.symm y ≤ Real.sigmoid (N.length - η / 2) := by
      rw [← hp.right.strictMono.le_iff_le]
      show B _ ≤ B _
      rw [hBi, show B (Real.sigmoid (N.length - η / 2)) = _ from
        hshift _ ⟨by linarith, by linarith⟩,
        show N.length - η / 2 + L₁ = L₂ - η / 2 by rw [hL₂def]; ring]
      exact hy
    rw [show A' _ = _ from hfix' _ hy', hBi]
  have hlow : ∀ x ≤ Real.sigmoid (L₂ - η / 2), γ x = x := fun x hx => by
    rw [hγ]
    simp only [if_pos (hx.trans (Real.sigmoid_le (by linarith : L₂ - η / 2 ≤ L₂)))]
    rw [hq.left.homeo.symm_apply_eq.2 (hqfix x hx).symm]
    exact hcsfix x hx
  have hmid : ∀ s ∈ Icc (η / 2) (P.length + 1),
      γ (Real.sigmoid (s + L₂)) = Real.sigmoid (s + L₂) := fun s hs => by
    rw [hγ]
    simp only [if_neg (not_le.2 (Real.sigmoid_strictMono (show L₂ < s + L₂ by linarith [hs.1]))),
      if_pos (Real.sigmoid_lt_one (s + L₂))]
    rw [hq.right.homeo.symm_apply_eq.2 (hqshift s ⟨hs.1, by linarith [hs.2]⟩).symm,
      show B' _ = _ from hshift' s ⟨hs.1, by linarith [hs.2]⟩,
      show B _ = _ from hshift _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hL₂def]
    congr 1
    ring
  have hfixR : ∀ {L : ℝ} {u v : ℝ → ℝ}, IsSeamPair hE L w₀ u v → ∀ x ∈ Icc (1 - w) 1,
      v x = x := fun hb x hx => by
    simpa using hb.right_fix (1 - x) ⟨by linarith [hx.2], by linarith [hx.1, hwle.1]⟩
  have hhigh : ∀ x, 1 - w ≤ x → γ x = x := fun x hx => by
    rw [hγ]
    simp only [if_neg (hw₂.trans_le hx).not_ge]
    split_ifs with hx1
    · have hI : x ∈ Icc (1 - w) 1 := ⟨hx, hx1.le⟩
      rw [hq.right.homeo.symm_apply_eq.2 (hfixR hq x hI).symm,
        show B' x = x from hfixR hp' x hI]
      exact hfixR hp x hI
    · rfl
  -- near the image of the seam
  set T : ℝ → ℝ := fun x => B (E (hE.homeo.symm x + -L₁))
  have hT : IsNormaliser (-1) T :=
    hp.right.comp (hE.comp ((isNormaliser_add (-L₁)).comp hE.symm))
  have hnear : ∀ {c : ℝ → ℝ} {v : ℝ} (hc : IsNormaliser (-1) c), c v = Real.sigmoid L₂ →
      ∀ᶠ x in 𝓝 (Real.sigmoid L₂), hc.homeo.symm x ∈ Ioo (v - w) (v + w) := by
    intro c v hc hv
    refine hc.homeo.symm.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;>
      rw [hc.homeo.symm_apply_eq.2 hv.symm] <;> linarith
  have hseam : γ =ᶠ[𝓝 (Real.sigmoid L₂)] T := by
    filter_upwards [hnear hq.left hc1, hnear hq.right hd0,
      eventually_lt_nhds (Real.sigmoid_lt_one L₂)] with x hxa hxb hx1
    rw [hγ]
    simp only [if_pos hx1, T]
    split_ifs with hx
    · set y := hq.left.homeo.symm x with hy
      have hy1 : y ≤ 1 := by
        rw [← hq.left.strictMono.le_iff_le]
        show C' y ≤ _
        rw [hCi, hc1]
        exact hx
      have hyI : y ∈ Icc (1 - w) 1 := ⟨hxa.1.le, hy1⟩
      have hy₁ : ¬y ≤ Real.sigmoid L₁ := by linarith [hxa.1]
      have ht : 1 - y ∈ Icc 0 w₀ := ⟨by linarith, by linarith [hxa.1, hwle.1]⟩
      have e := hq.left_end _ ht
      have e' := hp'.left_end _ ht
      rw [sub_sub_cancel] at e e'
      rw [hcs]
      simp only [if_neg hy₁]
      rw [hp.right.homeo.symm_apply_eq.2 (hfixR hp y hyI).symm,
        show A' y = _ from e', ← hCi x, ← hy, show C' y = _ from e, ← hE.homeo_apply (L₂ - _),
        Homeomorph.symm_apply_apply, hL₂def]
      congr 2
      ring
    · set y := hq.right.homeo.symm x with hy
      have hy0 : 0 ≤ y := by
        rw [← hq.right.strictMono.le_iff_le]
        show _ ≤ D y
        rw [hDi, hd0]
        exact (not_le.1 hx).le
      have ht : y ∈ Icc 0 w₀ := ⟨hy0, by linarith [hxb.2, hwle.1]⟩
      rw [show B' y = _ from hp'.right_start _ ht, ← hDi x, ← hy,
        show D y = _ from hq.right_start _ ht, ← hE.homeo_apply (L₂ + _),
        Homeomorph.symm_apply_apply, hL₂def]
      congr 2
      ring
  have hcsloc : ∀ y, ∃ c, IsNormaliser (-1) c ∧ cs =ᶠ[𝓝 y] c := fun y => by
    have hid : IsNormaliser (-1) fun t : ℝ => t + 0 := isNormaliser_add 0
    rcases lt_trichotomy y (Real.sigmoid L₁) with hlt | heq | hgt
    · exact ⟨_, hid, eventually_of_mem (Iio_mem_nhds hlt) fun z hz => by
        simp [cs, le_of_lt (mem_Iio.1 hz)]⟩
    · refine ⟨_, hid, ?_⟩
      have hev : ∀ᶠ z in 𝓝 y, hp.right.homeo.symm z < w₀ := by
        refine hp.right.homeo.symm.continuous.continuousAt.eventually_lt continuousAt_const ?_
        rw [heq, hp.right.homeo.symm_apply_eq.2 hb0.symm]
        exact hw₀
      filter_upwards [hev] with z hz
      rw [hcs, add_zero]
      dsimp only
      split_ifs with hz'
      · rfl
      · have h0 : 0 ≤ hp.right.homeo.symm z := by
          rw [← hp.right.strictMono.le_iff_le]
          show _ ≤ B _
          rw [hBi, hb0]
          exact (not_le.1 hz').le
        rw [show A' _ = _ from hp'.left_fix _ ⟨h0, hz.le⟩, hBi]
    · exact ⟨_, hp.right.comp (hp'.left.comp hp.right.symm),
        eventually_of_mem (Ioi_mem_nhds hgt) fun z hz => if_neg (mem_Ioi.1 hz).not_ge⟩
  have hloc : ∀ x, ∃ c, IsNormaliser (-1) c ∧ γ =ᶠ[𝓝 x] c := fun x => by
    rcases lt_trichotomy x (Real.sigmoid L₂) with hlt | heq | hgt
    · obtain ⟨c, hc, he⟩ := hcsloc (hq.left.homeo.symm x)
      refine ⟨_, hc.comp hq.left.symm, ?_⟩
      filter_upwards [Iio_mem_nhds hlt, hq.left.homeo.symm.continuous.continuousAt.eventually he]
        with z hz hz'
      rw [hγ]
      simp only [if_pos (le_of_lt (mem_Iio.1 hz))]
      exact hz'
    · exact ⟨T, hT, heq ▸ hseam⟩
    rcases lt_or_ge x 1 with hx1 | hx1
    · exact ⟨_, hp.right.comp (hp'.right.comp hq.right.symm),
        eventually_of_mem (Ioo_mem_nhds hgt hx1) fun z hz =>
          (if_neg hz.1.not_ge).trans (if_pos hz.2)⟩
    · exact ⟨_, isNormaliser_add 0, eventually_of_mem
        (Ioi_mem_nhds (show 1 - w < x by linarith)) fun z hz => by
          simpa using hhigh z (le_of_lt hz)⟩
  refine ⟨A, B, A', B', C', D, A, B, γ, hs₁, hs₂, hs₃, hs₄,
    ⟨isNormaliser_of_locally hloc hlow hhigh, ⟨min w (Real.sigmoid (L₂ - η / 2)),
      lt_min hw (Real.sigmoid_pos _), fun x hx => ?_⟩, fun x => ?_⟩,
    fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rcases hx with hx | hx
    · exact hlow x (le_trans hx.le (min_le_right _ _))
    · exact hhigh x (by linarith [min_le_left w (Real.sigmoid (L₂ - η / 2))])
  · rcases lt_or_ge x (Real.sigmoid (L₂ - η / 2)) with h₁ | h₁
    · exact Or.inl (eventually_of_mem (Iio_mem_nhds h₁) fun z hz => hlow z (le_of_lt hz))
    have hlen : ((M.comp N).comp P).length + 1 ≤ r := show L₂ + P.length + 1 ≤ r by linarith
    have hMN : (M.comp N).length = L₂ := rfl
    rcases lt_or_ge x (Real.sigmoid (L₂ + η)) with h₂ | h₂
    · refine Or.inr ⟨Real.sigmoid (L₂ - η), Real.sigmoid (L₂ + η), Z,
        ⟨(Real.sigmoid_strictMono (by linarith)).trans_le h₁, h₂⟩,
        hlow _ (Real.sigmoid_le (by linarith)), ?_, ?_⟩
      · rw [add_comm L₂ η]
        exact hmid η ⟨by linarith, by linarith⟩
      · rw [normalise_eq _ hE hlen]
        exact (hE.agreeOn_cylinder (narrow hle.2.2.1 hK₃)).mono fun q hq' =>
          ⟨⟨(hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hq'.1.1,
            (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hq'.1.2⟩, trivial⟩
    rcases lt_or_ge x (Real.sigmoid (L₂ + P.length + 3 / 4)) with h₃ | h₃
    · refine Or.inl (eventually_of_mem (Ioo_mem_nhds
        (show Real.sigmoid (L₂ + η / 2) < x from
          (Real.sigmoid_strictMono (by linarith)).trans_le h₂)
        (show x < Real.sigmoid (L₂ + P.length + 1) from
          h₃.trans (Real.sigmoid_strictMono (by linarith)))) fun z hz => ?_)
      have e₁ := (hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hz.1
      have e₂ := (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hz.2
      have hz' : z = Real.sigmoid (hE.homeo.symm z - L₂ + L₂) := by
        rw [sub_add_cancel, ← hE.eq_sigmoid _ ⟨by linarith, by linarith⟩, ← hE.homeo_apply,
          Homeomorph.apply_symm_apply]
      show γ z = z
      rw [hz']
      exact hmid _ ⟨by linarith, by linarith⟩
    · obtain ⟨δ, hδ, -, hcol⟩ := ((M.comp N).comp P).exists_collar
      refine Or.inr ⟨Real.sigmoid (L₂ + P.length + 1 / 2), max x 1 + 1, W,
        ⟨(Real.sigmoid_strictMono (by linarith)).trans_le h₃, by linarith [le_max_left x 1]⟩,
        ?_, hhigh _ (by linarith [le_max_right x 1]), ?_⟩
      · rw [show L₂ + P.length + 1 / 2 = P.length + 1 / 2 + L₂ by ring]
        exact hmid _ ⟨by linarith, by linarith⟩
      · rw [normalise_eq _ hE hlen]
        refine (hE.agreeOn_cylinder hcol).mono fun q hq' => ⟨?_, trivial⟩
        show L₂ + P.length - δ < hE.homeo.symm q.1
        exact lt_trans (show L₂ + P.length - δ < L₂ + P.length + 1 / 2 by linarith)
          ((hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hq'.1.1)
  · have hA : A t ≤ Real.sigmoid L₁ := ha1 ▸ hp.left.strictMono.monotone ht.2
    rw [hγ]
    simp only [if_pos (show C' (A t) ≤ Real.sigmoid L₂ from hc1 ▸
      hq.left.strictMono.monotone (hA.trans (Real.sigmoid_lt_one _).le)), hCs, hcs, if_pos hA]
  · rw [hγ]
    simp only [if_pos (show C' (B t) ≤ Real.sigmoid L₂ from hc1 ▸
      hq.left.strictMono.monotone (hb1 ▸ hp.right.strictMono.monotone ht.2)), hCs, hcs]
    rcases ht.1.lt_or_eq with h0 | h0
    · simp only [if_neg (show ¬B t ≤ Real.sigmoid L₁ from
        not_le.2 (hb0 ▸ hp.right.strictMono h0)), hBs]
    · subst h0
      simp only [show B 0 = Real.sigmoid L₁ from hb0, le_refl, if_true,
        show A' 0 = 0 from ha0']
  · rw [hγ]
    rcases ht.1.lt_or_eq with h0 | h0
    · rcases ht.2.lt_or_eq with h1 | h1
      · simp only [if_neg (show ¬D t ≤ Real.sigmoid L₂ from
          not_le.2 (hd0 ▸ hq.right.strictMono h0)),
          if_pos (show D t < 1 from hd1 ▸ hq.right.strictMono h1), hDs]
      · subst h1
        simp only [show D 1 = 1 from hd1, if_neg (Real.sigmoid_lt_one L₂).not_ge,
          if_neg (lt_irrefl (1 : ℝ)), show B' 1 = 1 from hb1', show B 1 = 1 from hb1]
    · subst h0
      simp only [show D 0 = Real.sigmoid L₂ from hd0, le_refl, if_true]
      rw [hq.left.homeo.symm_apply_eq.2 hc1.symm, hcs]
      simp only [if_neg (Real.sigmoid_lt_one L₁).not_ge]
      rw [hp.right.homeo.symm_apply_eq.2 hb1.symm, show A' 1 = _ from ha1',
        show B' 0 = _ from hb0']

/-- A time change between equal bordisms gives an isomorphism with the class of the equality. -/
theorem IsTimeChange.exists_collarDiffeo_of_eq {K K' : X ⟶ Y} {γ : ℝ → ℝ}
    (h : IsTimeChange K γ) (e : K = K') :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab K) (slab K'),
      (∀ k : Slab K, slabVal (M := K') (ψ k) = (γ (slabVal k).1, (slabVal k).2)) ∧
        Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ = squareClass (eqToHom e) := by
  subst e
  obtain ⟨ψ, hψ, hclass⟩ := h.exists_collarDiffeo
  exact ⟨ψ, hψ, hclass.trans (squareClass_id K).symm⟩

/-- For signs in `ℤˣ` a time change between equal bordisms gives an isomorphism with the class of
the equality. -/
theorem IsTimeChange.exists_orientedCollarDiffeo_of_eq {X Y : BordismPoints ℤˣ} {K K' : X ⟶ Y}
    {γ : ℝ → ℝ} (h : IsTimeChange K γ) (e : K = K') :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab K) (orientedSlab K'),
      (∀ k : Slab K, slabVal (M := K') (ψ k) = (γ (slabVal k).1, (slabVal k).2)) ∧
        BordismB.TwoBordism.Class.ofDiffeo ψ = orientedSquareClass (eqToHom e) := by
  subst e
  obtain ⟨ψ, hψ, hclass⟩ := h.exists_orientedCollarDiffeo
  exact ⟨ψ, hψ, hclass.trans (orientedSquareClass_id K).symm⟩

variable {M N P} {a b a' b' c d c' d' : ℝ → ℝ}

/-- For arbitrary standard seams the two presentations differ by five time changes. -/
theorem IsStandardSeam.exists_timeChanges (hab : IsStandardSeam M N a b)
    (hab' : IsStandardSeam N P a' b') (hcd : IsStandardSeam (M.comp N) P c d)
    (hcd' : IsStandardSeam M (N.comp P) c' d') :
    ∃ γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ → ℝ, IsTimeChange ((M.comp N).comp P) γ₁ ∧
      IsTimeChange ((M.comp N).comp P) γ₂ ∧ IsTimeChange ((M.comp N).comp P) γ₃ ∧
      IsTimeChange (M.comp (N.comp P)) γ₄ ∧ IsTimeChange (M.comp (N.comp P)) γ₅ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ₅ (γ₄ (γ₃ (γ₂ (γ₁ (c (a t)))))) = c' t ∧
        γ₅ (γ₄ (γ₃ (γ₂ (γ₁ (c (b t)))))) = d' (a' t) ∧
        γ₅ (γ₄ (γ₃ (γ₂ (γ₁ (d t))))) = d' (b' t) := by
  obtain ⟨a₀, b₀, a₁, b₁, c₀, d₀, c₁, d₁, γ, h₀, h₁, hc₀, hc₁, hγ, hγeq⟩ :=
    exists_standardSeams_assoc M N P
  obtain ⟨δ₁, hδ₁, e₁⟩ := hab.exists_timeChange h₀
  obtain ⟨γ₁, hγ₁, hpush₁, hout₁⟩ := hδ₁.exists_push hcd.left
  obtain ⟨γ₂, hγ₂, e₂⟩ := hcd.exists_timeChange hc₀
  obtain ⟨δ₄, hδ₄, e₄⟩ := h₁.exists_timeChange hab'
  obtain ⟨γ₄, hγ₄, hpush₄, hout₄⟩ := hδ₄.exists_push hc₁.right
  obtain ⟨γ₅, hγ₅, e₅⟩ := hc₁.exists_timeChange hcd'
  refine ⟨γ₁, γ₂, γ, γ₄, γ₅, hγ₁, hγ₂, hγ, hγ₄, hγ₅, fun t ht => ⟨?_, ?_, ?_⟩⟩
  all_goals
    obtain ⟨r, η, w, E, hE, hp, -⟩ := hcd.exists_data
    obtain ⟨r', η', w', E', hE', hp', -⟩ := hc₁.exists_data
    obtain ⟨r₀, η₀, w₀, E₀, hE₀, hp₀, -⟩ := h₀.exists_data
    obtain ⟨r₁, η₁, w₁, E₁, hE₁, hp₁, -⟩ := h₁.exists_data
  · have hA : a₀ t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hp₀.left_mem ht).1, (hp₀.left_mem ht).2.trans hp₀.image_mem.2⟩
    rw [hpush₁, (e₁ t ht).1, (e₂ _ hA).1, (hγeq t ht).1,
      hout₄ _ (Or.inl ((hp'.left_mem ht).2.trans hp'.apply_ends.2.2.1.ge)), (e₅ t ht).1]
  · have hB : b₀ t ∈ Icc (0 : ℝ) 1 :=
      ⟨hp₀.image_mem.1.trans (hp₀.right_mem ht).1, (hp₀.right_mem ht).2⟩
    have hA' : a' t ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨r₂, η₂, w₂, E₂, hE₂, hp₂, -⟩ := hab'.exists_data
      exact ⟨(hp₂.left_mem ht).1, (hp₂.left_mem ht).2.trans hp₂.image_mem.2⟩
    rw [hpush₁, (e₁ t ht).2, (e₂ _ hB).1, (hγeq t ht).2.1, hpush₄, (e₄ t ht).1, (e₅ _ hA').2]
  · have hB' : b' t ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨r₂, η₂, w₂, E₂, hE₂, hp₂, -⟩ := hab'.exists_data
      exact ⟨hp₂.image_mem.1.trans (hp₂.right_mem ht).1, (hp₂.right_mem ht).2⟩
    rw [hout₁ _ (Or.inr (hp.apply_ends.2.1.le.trans (hp.right_mem ht).1)), (e₂ t ht).2,
      (hγeq t ht).2.2, hpush₄, (e₄ t ht).2, (e₅ _ hB').2]

/-- For any standard seams the isomorphism between the two gluings of three slabs has the class of
the equality of the two composites. -/
theorem IsStandardSeam.exists_assoc (hab : IsStandardSeam M N a b)
    (hab' : IsStandardSeam N P a' b') (hcd : IsStandardSeam (M.comp N) P c d)
    (hcd' : IsStandardSeam M (N.comp P) c' d') :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab ((M.comp N).comp P))
        (slab (M.comp (N.comp P))),
      (∀ z, ψ (hcd.left.map (hab.left.map z)) = hcd'.left.map z) ∧
      (∀ z, ψ (hcd.left.map (hab.right.map z)) = hcd'.right.map (hab'.left.map z)) ∧
      (∀ z, ψ (hcd.right.map z) = hcd'.right.map (hab'.right.map z)) ∧
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ =
        squareClass (eqToHom (MooreBordism.comp_assoc M N P)) := by
  obtain ⟨γ₁, γ₂, γ₃, γ₄, γ₅, h₁, h₂, h₃, h₄, h₅, he⟩ :=
    hab.exists_timeChanges hab' hcd hcd'
  obtain ⟨p₁, hp₁, c₁⟩ := h₁.exists_collarDiffeo
  obtain ⟨p₂, hp₂, c₂⟩ := h₂.exists_collarDiffeo
  obtain ⟨p₃, hp₃, c₃⟩ := h₃.exists_collarDiffeo_of_eq (MooreBordism.comp_assoc M N P)
  obtain ⟨p₄, hp₄, c₄⟩ := h₄.exists_collarDiffeo
  obtain ⟨p₅, hp₅, c₅⟩ := h₅.exists_collarDiffeo
  have hval : ∀ k, slabVal (M := M.comp (N.comp P))
      ((p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅)))) k) =
      (γ₅ (γ₄ (γ₃ (γ₂ (γ₁ (slabVal k).1)))), (slabVal k).2) := fun k =>
    (hp₅ _).trans (congrArg (Prod.map γ₅ _root_.id) ((hp₄ _).trans (congrArg (Prod.map γ₄ _root_.id)
      ((hp₃ _).trans (congrArg (Prod.map γ₃ _root_.id)
        ((hp₂ _).trans (congrArg (Prod.map γ₂ _root_.id) (hp₁ k))))))))
  refine ⟨p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅))),
    fun z => isSmoothDomain_slabVal.injective ?_, fun z => isSmoothDomain_slabVal.injective ?_,
    fun z => isSmoothDomain_slabVal.injective ?_, ?_⟩
  · refine (hval _).trans ?_
    rw [hcd.left.slabVal_map, hab.left.slabVal_map]
    refine Eq.trans ?_ (hcd'.left.slabVal_map z).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).1 rfl
  · refine (hval _).trans ?_
    rw [hcd.left.slabVal_map, hab.right.slabVal_map]
    refine Eq.trans ?_ ((hcd'.right.slabVal_map _).trans
      (congrArg (Prod.map d' _root_.id) (hab'.left.slabVal_map z))).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).2.1 rfl
  · refine (hval _).trans ?_
    rw [hcd.right.slabVal_map]
    refine Eq.trans ?_ ((hcd'.right.slabVal_map _).trans
      (congrArg (Prod.map d' _root_.id) (hab'.right.slabVal_map z))).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).2.2 rfl
  · simp only [← Unoriented.BordismB.TwoBordism.Class.vcomp_ofDiffeo, c₁, c₂, c₃, c₄, c₅,
      Unoriented.BordismB.TwoBordism.Class.id_vcomp,
      Unoriented.BordismB.TwoBordism.Class.vcomp_id]

/-- For signs in `ℤˣ` the isomorphism between the two gluings of three oriented slabs has the
class of the equality of the two composites. -/
theorem IsStandardSeam.exists_orientedAssoc {X Y Z W : BordismPoints ℤˣ} {M : MooreBordism X Y}
    {N : MooreBordism Y Z} {P : MooreBordism Z W} {a b a' b' c d c' d' : ℝ → ℝ}
    (hab : IsStandardSeam M N a b) (hab' : IsStandardSeam N P a' b')
    (hcd : IsStandardSeam (M.comp N) P c d) (hcd' : IsStandardSeam M (N.comp P) c' d') :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab ((M.comp N).comp P))
        (orientedSlab (M.comp (N.comp P))),
      (∀ z, ψ (hcd.left.map (hab.left.map z)) = hcd'.left.map z) ∧
      (∀ z, ψ (hcd.left.map (hab.right.map z)) = hcd'.right.map (hab'.left.map z)) ∧
      (∀ z, ψ (hcd.right.map z) = hcd'.right.map (hab'.right.map z)) ∧
      BordismB.TwoBordism.Class.ofDiffeo ψ =
        orientedSquareClass (eqToHom (MooreBordism.comp_assoc M N P)) := by
  obtain ⟨γ₁, γ₂, γ₃, γ₄, γ₅, h₁, h₂, h₃, h₄, h₅, he⟩ :=
    hab.exists_timeChanges hab' hcd hcd'
  obtain ⟨p₁, hp₁, c₁⟩ := h₁.exists_orientedCollarDiffeo
  obtain ⟨p₂, hp₂, c₂⟩ := h₂.exists_orientedCollarDiffeo
  obtain ⟨p₃, hp₃, c₃⟩ := h₃.exists_orientedCollarDiffeo_of_eq (MooreBordism.comp_assoc M N P)
  obtain ⟨p₄, hp₄, c₄⟩ := h₄.exists_orientedCollarDiffeo
  obtain ⟨p₅, hp₅, c₅⟩ := h₅.exists_orientedCollarDiffeo
  have hval : ∀ k, slabVal (M := M.comp (N.comp P))
      ((p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅)))) k) =
      (γ₅ (γ₄ (γ₃ (γ₂ (γ₁ (slabVal k).1)))), (slabVal k).2) := fun k =>
    (hp₅ _).trans (congrArg (Prod.map γ₅ _root_.id) ((hp₄ _).trans (congrArg (Prod.map γ₄ _root_.id)
      ((hp₃ _).trans (congrArg (Prod.map γ₃ _root_.id)
        ((hp₂ _).trans (congrArg (Prod.map γ₂ _root_.id) (hp₁ k))))))))
  refine ⟨p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅))),
    fun z => isSmoothDomain_slabVal.injective ?_, fun z => isSmoothDomain_slabVal.injective ?_,
    fun z => isSmoothDomain_slabVal.injective ?_, ?_⟩
  · refine (hval _).trans ?_
    rw [hcd.left.slabVal_map, hab.left.slabVal_map]
    refine Eq.trans ?_ (hcd'.left.slabVal_map z).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).1 rfl
  · refine (hval _).trans ?_
    rw [hcd.left.slabVal_map, hab.right.slabVal_map]
    refine Eq.trans ?_ ((hcd'.right.slabVal_map _).trans
      (congrArg (Prod.map d' _root_.id) (hab'.left.slabVal_map z))).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).2.1 rfl
  · refine (hval _).trans ?_
    rw [hcd.right.slabVal_map]
    refine Eq.trans ?_ ((hcd'.right.slabVal_map _).trans
      (congrArg (Prod.map d' _root_.id) (hab'.right.slabVal_map z))).symm
    exact Prod.ext (he _ (slabVal_mem z).2.1).2.2 rfl
  · simp only [← BordismB.TwoBordism.Class.vcomp_ofDiffeo, c₁, c₂, c₃, c₄, c₅,
      BordismB.TwoBordism.Class.id_vcomp, BordismB.TwoBordism.Class.vcomp_id]

end Bridge.Bord2
