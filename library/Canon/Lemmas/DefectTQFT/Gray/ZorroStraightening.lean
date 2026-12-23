import Canon.Lemmas.DefectTQFT.Gray.Blend
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Dagger
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Canon.Lemmas.DefectTQFT.Gray.ZigzagPlane
import Canon.Lemmas.DefectTQFT.Gray.ZorroDrawing

/-!
# Zorro's Z is pulled straight in the square

The markers of the drawing of a Z go to those of a zigzag, the plane straightening of the zigzag
carries them to slanted straight lines, and a second marker map makes these vertical. A blend
along the middle coordinate then fixes the boundary of the square. The result is a piecewise
affine homeomorphism of the plane, the identity outside the square, that carries the drawing of
the Z to that of the parallel surfaces, reversing the middle coordinate on the middle leg.

## Main definitions and results

* `DefectTQFT.unitSquare`, `DefectTQFT.IsLegwiseIncreasing`.
* `DefectTQFT.exists_square_straightening`: the homeomorphism.
* `DefectTQFT.FoldedSequence.exists_zorro_straightening`: the drawing of the Z goes to the
  straight one.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Along the level of each of `n` straight surfaces the map `θ` keeps the middle coordinate in
order on the outer legs of `leg` and reverses it on the middle one. -/
def IsLegwiseIncreasing (n : ℕ) (θ : ℝ × ℝ → ℝ × ℝ) (leg : ℝ × ℝ → ℝ) : Prop :=
  ∀ i < n, ∀ p ∈ unitSquare, ∀ p' ∈ unitSquare,
    (θ p).1 = spot n i → (θ p').1 = spot n i → p.2 < p'.2 →
      (leg p ≤ 1 ∧ leg p' ≤ 1 ∨ 2 ≤ leg p ∧ 2 ≤ leg p' → (θ p).2 < (θ p').2) ∧
        (leg p ∈ Icc 1 2 → leg p' ∈ Icc 1 2 → (θ p').2 < (θ p).2)

/-- The slot of a letter and its level in the zigzag are those of the same marker. -/
theorem spot_eq_natCast_div {n i : ℕ} (hi : i < n) :
    spot n i = ((n - i : ℕ) : ℝ) / (n + 1) ∧
      zorroLevel n i = (2 * ((n - i : ℕ) : ℝ) - 1) / (2 * n) := by
  have h : ((n - 1 - i : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) - 1 := by
    rw [show n - 1 - i = n - i - 1 by omega, Nat.cast_sub (by omega)]
    norm_num
  refine ⟨?_, by rw [zorroLevel, h]; ring⟩
  rw [spot, Nat.cast_sub hi.le]
  field_simp
  ring

/-- The values of the marker paths at the two ends of a Z. -/
theorem zorroPath_ends {n k : ℕ} (hk : k ∈ Icc 1 n) :
    zorroPath n (2 * n + k) 0 = k / (n + 1) ∧
      zorroPath n k (8 * n) = k / (n + 1) ∧
      zigzagPath n (2 * n + k) 0 = 2 + (2 * (k : ℝ) - 1) / (2 * n) ∧
      zigzagPath n k (8 * n) = (2 * (k : ℝ) - 1) / (2 * n) := by
  obtain ⟨hk₁, hk₂⟩ := hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₀ : ∀ f, knotPath (8 * n) f 0 = f 0 := fun f => by
    simpa using knotPath_natCast (8 * n) f (Nat.zero_le _)
  have h₁ : ∀ f, knotPath (8 * n) f (8 * n) = f (8 * n) := fun f => by
    simpa using knotPath_natCast (8 * n) f le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [zorroPath, zigzagPath, h₀, h₁]
  · rw [show halfStep 0 = 0 by simp [halfStep], zorroSpot_eq_spot (N := n) (k := n - k) (by omega)
      (by simp only [zorroNum, zorroHalf]; split_ifs <;> first | contradiction | omega), spot,
      Nat.cast_sub hk₂]
    field_simp
    ring
  · rw [show halfStep (8 * n) = 4 * n by simp [halfStep]; omega,
      zorroSpot_eq_spot (N := n) (k := n - k) (by omega)
      (by simp only [zorroNum, zorroHalf]; split_ifs <;> first | contradiction | omega), spot,
      Nat.cast_sub hk₂]
    field_simp
    ring
  · rw [show zigzagQuarter n (2 * n + k) 0 = 8 * n + 2 * (2 * k - 1 : ℤ) by
      rw [zigzagQuarter, show (0 + 1) / 2 = 0 / 2 by rfl, zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega]
    push_cast
    field_simp
    ring
  · rw [show zigzagQuarter n k (8 * n) = 2 * (2 * k - 1 : ℤ) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega]
    push_cast
    field_simp
    ring

/-- The comparisons with a number inside the band see only the clamped value. -/
theorem lt_iff_of_clamp_eq {δ h h' r : ℝ} (hr : r ∈ Ioo δ (1 - δ))
    (e : max δ (min (1 - δ) h) = max δ (min (1 - δ) h')) :
    (r < h ↔ r < h') ∧ (h < r ↔ h' < r) := by
  obtain ⟨hr₁, hr₂⟩ := hr
  constructor <;> constructor <;> intro hlt <;> by_contra hn <;> grind

/-- A homeomorphism of the plane, the identity outside the unit square, under which the heights of
a zigzag compare with the levels of `n` letters as the height in the square compares with their
slots, and which on every slot keeps the middle coordinate in order exactly on the outer legs. -/
theorem exists_square_straightening {n : ℕ} (hn : 0 < n) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℝ × ℝ),
      IsPiecewiseAffine θ ∧ IsPiecewiseAffine θ.symm ∧ IsPiecewiseAffine Ψ ∧
      (∀ e, StrictMono fun x => (Ψ (x, e)).1) ∧
      (∀ k ≤ 3 * n + 1, ∀ e, (Ψ (zorroPath n k e, e)).1 = zigzagPath n k e) ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p) ∧
      (∀ p ∈ unitSquare, ∀ i < n,
        let h := zigzagHeight 0 (Ψ (p.1, 8 * n * (1 - p.2))).1 (2 * (1 - p.2))
        (zorroLevel n i < h ↔ spot n i < (θ p).1) ∧ (h < zorroLevel n i ↔ (θ p).1 < spot n i)) ∧
      IsLegwiseIncreasing n θ fun p => (Ψ (p.1, 8 * n * (1 - p.2))).1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Ψ, hΨ, -, -, hmono, hmark, hle, hge⟩ := exists_zorro_markerHomeomorph hn
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * n) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδ₁ : δ < 1 / 2 := by rw [hδ, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨P, hP, hP', hout, hin, hclamp, -, hlegs⟩ := exists_zigzag_plane hδ₀ hδ₁ le_rfl
  simp only [add_zero, div_self (two_ne_zero' ℝ), one_mul] at hout hin hclamp hlegs
  -- the slanted lines and the vertical ones
  let p₀ : ℕ → ℕ → ℝ := fun k v =>
    if k = 0 then 0 else if k ≤ n then (2 * (k : ℝ) - 1) / (2 * n) + 2 - 2 * v else 3
  let q₀ : ℕ → ℕ → ℝ := fun k _ => (k : ℝ) / (n + 1)
  have hp₀ : ∀ k < n + 1, ∀ v ≤ 1, p₀ k v < p₀ (k + 1) v := by
    intro k hk v hv
    have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hv
    have h0 : (0 : ℝ) ≤ v := v.cast_nonneg
    simp only [p₀, Nat.succ_ne_zero, if_false]
    push_cast
    split_ifs with h₁ h₂ h₂ h₂ <;> try omega
    · subst h₁
      have : (0 : ℝ) < (2 * ((0 : ℕ) + 1) - 1) / (2 * n) := by norm_num; positivity
      push_cast at this ⊢
      linarith
    · gcongr
      linarith
    · have : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
      have : (2 * (k : ℝ) - 1) / (2 * n) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
  obtain ⟨ε, M, hpair⟩ := exists_markerPair_knotPath zero_lt_one (n + 1) p₀ q₀
    (fun k hk v hv => (hp₀ k hk v hv).le) (fun k _ v _ => by simp only [q₀]; gcongr; simp)
    fun k hk v hv => iff_of_false (hp₀ k hk v hv).ne (by
      simp only [q₀]
      rw [div_left_inj' (by positivity), Nat.cast_inj]
      omega)
  obtain ⟨Λ, hΛ, -, -, hΛm, hΛk, hΛle, hΛge⟩ := exists_markerHomeomorph hpair
    (fun k _ => isPiecewiseAffine_knotPath _ _) fun k _ => isPiecewiseAffine_knotPath _ _
  have knot : ∀ (f : ℕ → ℝ) {e : ℝ}, e ∈ Icc (0 : ℝ) 1 → knotPath 1 f e = f 0 + (f 1 - f 0) * e :=
    fun f e he => by simp [knotPath, he.1, he.2]
  have knot' : ∀ (c e : ℝ), knotPath 1 (fun _ => c) e = c := fun c e => by simp [knotPath]
  -- clamped parameters
  let cl : ℝ → ℝ := fun y => max 0 (min 1 y)
  have hcl : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → cl y = y := fun hy => by simp [cl, hy.1, hy.2]
  have clmem : ∀ y, cl y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have pcl : IsPiecewiseAffine fun z : ℝ × ℝ => cl z.2 :=
    (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.snd)
  have pflip : IsPiecewiseAffine fun z : ℝ × ℝ => 1 - cl z.2 :=
    (IsPiecewiseAffine.const 1).sub pcl
  let fA : ℝ × ℝ → ℝ := fun z => (Ψ (z.1, 8 * n * (1 - cl z.2))).1
  let fC : ℝ × ℝ → ℝ := fun z => (Λ (z.1, 1 - cl z.2)).1
  have pA : IsPiecewiseAffine fA :=
    IsPiecewiseAffine.fst.comp (hΨ.comp (IsPiecewiseAffine.fst.prodMk (pflip.const_mul _)))
  have pC : IsPiecewiseAffine fC :=
    IsPiecewiseAffine.fst.comp (hΛ.comp (IsPiecewiseAffine.fst.prodMk pflip))
  have mA : ∀ e, StrictMono fun s => fA (s, e) := fun e _ _ h => hmono _ h
  have mC : ∀ e, StrictMono fun s => fC (s, e) := fun e _ _ h => hΛm _ h
  have outA : ∀ x e, (x ≤ 0 → fA (x, e) = x) ∧ (1 ≤ x → fA (x, e) = x + 2) := fun x e =>
    ⟨fun hx => by simp only [fA, hle x hx], fun hx => by simp only [fA, hge x hx]⟩
  have outC : ∀ x e, (x ≤ 0 → fC (x, e) = x) ∧ (3 ≤ x → fC (x, e) = x - 2) := fun x e => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := hΛle x (1 - cl e)
      simp [p₀, q₀, knot'] at this
      exact this hx
    · have := hΛge x (1 - cl e)
      simp [p₀, q₀, knot'] at this
      simp only [fC, this hx]
      rw [div_self (by positivity)]
      ring
  have onto : ∀ f : ℝ × ℝ → ℝ, IsPiecewiseAffine f →
      ∀ c : ℝ, (∀ x e, (x ≤ 0 → f (x, e) = x) ∧ ((3 : ℝ) ≤ x → f (x, e) = x + c)) →
      ∀ e, Function.Surjective fun s => f (s, e) := fun f hf c hc e =>
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).surjective
      (Filter.tendsto_atTop_mono' _ (Filter.eventually_atTop.2 ⟨3, fun x hx => ((hc x e).2 hx).ge⟩)
        (Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id))
      (Filter.tendsto_atBot_mono' _ (Filter.eventually_atBot.2 ⟨0, fun x hx => ((hc x e).1 hx).le⟩)
        Filter.tendsto_id)
  obtain ⟨TA, tA, tA', eA, eA'⟩ := exists_fibreHomeomorph pA mA (onto fA pA 2 fun x e =>
    ⟨(outA x e).1, fun hx => (outA x e).2 (by linarith)⟩)
  -- the two boundary lines
  let g : ℝ × ℝ → ℝ := fun z => fC (fA z, z.2)
  have pg : IsPiecewiseAffine g := pC.comp (pA.prodMk IsPiecewiseAffine.snd)
  have mg : ∀ e, StrictMono fun s => g (s, e) := fun e => (mC e).comp (mA e)
  have outg : ∀ x e, x ≤ 0 ∨ 1 ≤ x → g (x, e) = x := fun x e hx => by
    rcases hx with hx | hx
    · simp only [g, (outA x e).1 hx, (outC x e).1 hx]
    · simp only [g, (outA x e).2 hx, (outC (x + 2) e).2 (by linarith), add_sub_cancel_right]
  obtain ⟨Tg, -, tg', eg, eg'⟩ := exists_fibreHomeomorph pg mg (onto g pg 0 fun x e =>
    ⟨fun hx => outg x e (.inl hx), fun hx => by rw [outg x e (.inr (by linarith)), add_zero]⟩)
  let hb : ℝ → ℝ → ℝ := fun y x => (Tg.symm (x, y)).1
  have hg : ∀ x y, g (hb y x, y) = x := fun x y => by
    have e := eg (Tg.symm (x, y))
    rw [Tg.apply_symm_apply] at e
    conv_rhs => rw [show x = g (Tg.symm (x, y)) from congrArg Prod.fst e]
    exact congrArg g (Prod.ext rfl (eg' (x, y)).symm)
  have gh : ∀ x y, hb y (g (x, y)) = x := fun x y => (mg y).injective (hg _ _)
  have mh : ∀ y, StrictMono (hb y) := fun y a b hab => (mg y).lt_iff_lt.1 (by rwa [hg, hg])
  have outh : ∀ x y, x ≤ 0 ∨ 1 ≤ x → hb y x = x := fun x y hx => by
    conv_lhs => rw [← outg x y hx]
    exact gh x y
  have bound : ∀ x, |hb 0 x - hb 1 x| ≤ 1 := fun x => by
    rcases le_or_gt x 0 with h | h
    · simp [outh x _ (.inl h)]
    rcases le_or_gt 1 x with h' | h'
    · simp [outh x _ (.inr h')]
    have b : ∀ y, hb y x ∈ Icc (0 : ℝ) 1 := fun y =>
      ⟨(outh 0 y (.inl le_rfl)).ge.trans ((mh y).monotone h.le),
        ((mh y).monotone h'.le).trans (outh 1 y (.inr le_rfl)).le⟩
    rw [abs_le]
    constructor <;> linarith [(b 0).1, (b 0).2, (b 1).1, (b 1).2]
  -- vertical lines with the two boundary lines undone
  let fE : ℝ × ℝ → ℝ := fun z => blend 1 z.2 (hb 0 (fC z)) (hb 1 (fC z))
  have phb : ∀ y : ℝ, IsPiecewiseAffine (hb y) := fun y =>
    IsPiecewiseAffine.fst.comp (tg'.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const y)))
  have pE : IsPiecewiseAffine fE :=
    IsPiecewiseAffine.blend 1 IsPiecewiseAffine.snd ((phb 0).comp pC) ((phb 1).comp pC)
  have mE : ∀ e, StrictMono fun s => fE (s, e) := fun e =>
    (blend_strictMono 1 e (mh 0) (mh 1)).comp (mC e)
  have outE : ∀ x e, (x ≤ 0 → fE (x, e) = x) ∧ (3 ≤ x → fE (x, e) = x - 2) := fun x e =>
    ⟨fun hx => by simp only [fE, (outC x e).1 hx, outh x _ (.inl hx), blend_self],
     fun hx => by
      simp only [fE, (outC x e).2 hx, outh (x - 2) _ (.inr (by linarith)), blend_self]⟩
  obtain ⟨TE, tE, tE', eE, -⟩ := exists_fibreHomeomorph pE mE (onto fE pE (-2) fun x e =>
    ⟨(outE x e).1, fun hx => by rw [(outE x e).2 hx, sub_eq_add_neg]⟩)
  -- the middle
  let σ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (z.1, 2 * (1 - z.2))
      invFun := fun z => (z.1, 1 - z.2 / 2)
      left_inv := fun z => Prod.ext rfl (by simp)
      right_inv := fun z => Prod.ext rfl (by simp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have pσ : IsPiecewiseAffine σ := IsPiecewiseAffine.fst.prodMk
    (((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd).const_mul 2)
  have pσ' : IsPiecewiseAffine σ.symm := IsPiecewiseAffine.fst.prodMk
    ((IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.snd.mul_const 2⁻¹))
  let θ := TA.trans (σ.trans (P.symm.trans (σ.symm.trans TE)))
  have eθ : ∀ p, θ p = TE (σ.symm (P.symm (fA p, 2 * (1 - p.2)))) := fun p => by
    show TE (σ.symm (P.symm (σ (TA p)))) = _
    rw [eA]
    rfl
  have fixP : ∀ q : ℝ × ℝ, q.1 ∉ Ioo 0 3 ∨ q.2 ∉ Ioo 0 2 → P.symm q = q := fun q hq => by
    rw [Homeomorph.symm_apply_eq, hout q hq]
  have fixed : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p := by
    rintro ⟨x, y⟩ hp
    rw [eθ, fixP]
    · show TE (fA (x, y), 1 - 2 * (1 - y) / 2) = _
      rw [show 1 - 2 * (1 - y) / 2 = y by ring, eE]
      refine Prod.ext ?_ rfl
      show fE (fA (x, y), y) = x
      rcases hp with hx | hy
      · rcases not_and_or.1 hx with h | h
        · rw [(outA x y).1 (not_lt.1 h), (outE x y).1 (not_lt.1 h)]
        · rw [(outA x y).2 (not_lt.1 h), (outE (x + 2) y).2 (by linarith [not_lt.1 h]),
            add_sub_cancel_right]
      · rcases not_and_or.1 hy with h | h
        · have hy₀ : y ≤ 0 := not_lt.1 h
          have e₀ : cl y = cl 0 := by simp [cl, hy₀]
          have : fC (fA (x, y), y) = g (x, 0) := by simp only [g, fC, fA, e₀]
          simp only [fE, this, gh]
          exact blend_eq_left (by
            have := bound (g (x, 0))
            rw [gh] at this
            nlinarith)
        · have hy₁ : 1 ≤ y := not_lt.1 h
          have e₁ : cl y = cl 1 := by simp [cl, hy₁]
          have : fC (fA (x, y), y) = g (x, 1) := by simp only [g, fC, fA, e₁]
          simp only [fE, this, gh]
          rw [blend, max_eq_right (by nlinarith : (1 : ℝ) * (1 - y) ≤ 0)]
          simp
    · rcases hp with hx | hy
      · left
        rcases not_and_or.1 hx with h | h
        · exact fun h' => h (by simpa [(outA x y).1 (not_lt.1 h)] using h'.1)
        · exact fun h' => by linarith [h'.2, (outA x y).2 (not_lt.1 h), not_lt.1 h]
      · right
        exact fun h' => hy ⟨by linarith [h'.2], by linarith [h'.1]⟩
  -- the markers
  have fslot : ∀ k ∈ Icc 1 n, ∀ y ∈ Icc (0 : ℝ) 1,
      fC ((2 * (k : ℝ) - 1) / (2 * n) + 2 - 2 * (1 - y), y) = k / (n + 1) := by
    intro k hk y hy
    have := hΛk k (by linarith [hk.2]) (1 - cl y)
    simp only [hcl hy, knot _ (show 1 - y ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hy.2],
      by linarith [hy.1]⟩), p₀, q₀, if_neg (show k ≠ 0 by linarith [hk.1]), if_pos hk.2] at this
    simp only [fC, hcl hy]
    rw [← show _ = k / ((n : ℝ) + 1) from (congrArg Prod.fst this).trans (by ring)]
    congr 3
    push_cast
    ring
  have hslot : ∀ k ∈ Icc 1 n,
      hb 0 (k / (n + 1)) = k / (n + 1) ∧ hb 1 (k / (n + 1)) = k / (n + 1) := by
    intro k hk
    obtain ⟨z₀, z₁, w₀, w₁⟩ := zorroPath_ends hk
    have := hmark (2 * n + k) (by linarith [hk.2]) 0
    have a₁ : fA ((k : ℝ) / (n + 1), 1) = 2 + (2 * (k : ℝ) - 1) / (2 * n) := by
      rw [← z₀, ← w₀]
      simp only [fA, hcl (right_mem_Icc.2 zero_le_one), sub_self, mul_zero, this]
    have := hmark k (by linarith [hk.2]) (8 * n)
    have a₀ : fA ((k : ℝ) / (n + 1), 0) = (2 * (k : ℝ) - 1) / (2 * n) := by
      rw [← z₁, ← w₁]
      simp only [fA, hcl (left_mem_Icc.2 zero_le_one), sub_zero, mul_one, this]
    constructor
    · have e : g ((k : ℝ) / (n + 1), 0) = k / (n + 1) := by
        simp only [g, a₀]
        convert fslot k hk 0 (left_mem_Icc.2 zero_le_one) using 3
        ring
      conv_lhs => rw [← e]
      exact gh _ _
    · have e : g ((k : ℝ) / (n + 1), 1) = k / (n + 1) := by
        simp only [g, a₁]
        convert fslot k hk 1 (right_mem_Icc.2 zero_le_one) using 3
        ring
      conv_lhs => rw [← e]
      exact gh _ _
  have band : ∀ i < n, zorroLevel n i ∈ Ioo δ (1 - δ) := fun i hi => by
    have h : ((n - 1 - i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (show n - 1 - i + 1 ≤ n by omega)
    have h' : (0 : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hδ, zorroLevel]
    constructor
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [lt_sub_iff_add_lt, div_add_div _ _ (by positivity) (by positivity),
        div_lt_one (by positivity)]
      nlinarith
  have square : ∀ p ∈ unitSquare, (fA p, 2 * (1 - p.2)) ∈ Icc 0 3 ×ˢ Icc (0 : ℝ) 2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact ((outA 0 y).1 le_rfl).ge.trans ((mA y).monotone hx.1)
    · exact ((mA y).monotone hx.2).trans (((outA 1 y).2 le_rfl).le.trans (by norm_num))
    · linarith [hy.2]
    · linarith [hy.1]
  have core : ∀ p ∈ unitSquare,
      ∃ q ∈ Icc 0 3 ×ˢ Icc (0 : ℝ) 2, P q = (fA p, 2 * (1 - p.2)) ∧
        (θ p).2 = 1 - q.2 / 2 ∧ ∀ i < n,
          (zorroLevel n i < q.1 - 2 + q.2 ↔ spot n i < (θ p).1) ∧
          (q.1 - 2 + q.2 < zorroLevel n i ↔ (θ p).1 < spot n i) := by
    intro p hp
    set q := P.symm (fA p, 2 * (1 - p.2)) with hqdef
    have hq : q ∈ Icc 0 3 ×ˢ Icc (0 : ℝ) 2 := hin (square p hp)
    have e : θ p = (fE (q.1, 1 - q.2 / 2), 1 - q.2 / 2) := by
      rw [eθ, eE]
      rfl
    refine ⟨q, hq, P.apply_symm_apply _, by rw [e], fun i hi => ?_⟩
    have hy : 1 - q.2 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    have hk : n - i ∈ Icc 1 n := ⟨by omega, by omega⟩
    obtain ⟨s₁, s₂⟩ := spot_eq_natCast_div hi
    have m : fE (zorroLevel n i + 2 - q.2, 1 - q.2 / 2) = spot n i := by
      rw [s₁, s₂]
      simp only [fE]
      have := fslot _ hk _ hy
      rw [show 2 * (1 - (1 - q.2 / 2)) = q.2 by ring] at this
      rw [this, (hslot _ hk).1, (hslot _ hk).2, blend_self]
    rw [e, ← m]
    constructor <;> rw [(mE _).lt_iff_lt] <;> constructor <;> intro h <;> linarith
  have legs : ∀ p ∈ unitSquare, fA p = (Ψ (p.1, 8 * n * (1 - p.2))).1 := fun p hp => by
    simp only [fA, hcl hp.2]
  refine ⟨θ, Ψ, tE.comp (pσ'.comp (hP'.comp (pσ.comp tA))),
    tA'.comp (pσ'.comp (hP.comp (pσ.comp tE'))), hΨ, hmono,
    fun k hk e => congrArg Prod.fst (hmark k hk e), fixed, fun p hp i hi => ?_, ?_⟩
  · obtain ⟨q, hq, hPq, -, h⟩ := core p hp
    have := hclamp q hq.2
    rw [hPq, legs p hp] at this
    obtain ⟨c₁, c₂⟩ := lt_iff_of_clamp_eq (band i hi) this
    exact ⟨c₁.trans (h i hi).1, c₂.trans (h i hi).2⟩
  · intro i hi p hp p' hp' e e' hlt
    obtain ⟨q, hq, hPq, hy, h⟩ := core p hp
    obtain ⟨q', hq', hPq', hy', h'⟩ := core p' hp'
    have level : q.1 - 2 + q.2 = zorroLevel n i := by
      obtain ⟨a, b⟩ := h i hi
      rw [e] at a b
      exact le_antisymm (not_lt.1 (a.not.2 (lt_irrefl _))) (not_lt.1 (b.not.2 (lt_irrefl _)))
    have level' : q'.1 - 2 + q'.2 = zorroLevel n i := by
      obtain ⟨a, b⟩ := h' i hi
      rw [e'] at a b
      exact le_antisymm (not_lt.1 (a.not.2 (lt_irrefl _))) (not_lt.1 (b.not.2 (lt_irrefl _)))
    have := hlegs q' q hq'.2 hq.2 _ (band i hi) level' level
      (by rw [hPq, hPq']; simp only; linarith)
    rw [hPq, hPq'] at this
    simp only [← legs p hp, ← legs p' hp']
    refine ⟨fun ho => ?_, fun hm hm' => ?_⟩
    · have := this.1 (ho.imp And.symm And.symm)
      rw [hy, hy']
      linarith
    · have := this.2 hm' hm
      rw [hy, hy']
      linarith

/-- A sequence without steps is drawn as its first word. -/
theorem StepSequence.drawingAt_of_length_eq_zero {D : DefectData.{u} 3} {A : AdjacencyReading D}
    {a b : A.data.D3}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) {f g : SurfaceWord A.data a b} (X : StepSequence G f g)
    (h : X.gens.length = 0) (τ x : ℝ) : X.drawingAt glyph τ x = f.drawing x := by
  cases X with
  | nil => rfl
  | cons p s => simp [StepSequence.gens] at h

namespace FoldedSequence

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

/-- The Z of a word has two steps for every letter. -/
theorem length_gens_zorro (f : SurfaceWord A.data a b) :
    (zorro f).gens.length = 2 * f.letters.length := by
  have h : ((ev f).whiskerRight f).gens.length = f.letters.length := by
    refine (StepSequence.length_gens_whiskerRight (D := A.data) f (ev f)).trans ?_
    unfold ev
    rw [StepSequence.gens_copy, length_gens_dagger]
    exact (length_gens_coevList (A := A) f.reverse.letters f.reverse.isChain).trans
      (List.length_reverse.trans (List.length_map _))
  erw [zorro, StepSequence.length_gens_comp, StepSequence.gens_copy, h]
  erw [StepSequence.length_gens_whiskerLeft, length_gens_coevList]
  exact (Nat.two_mul _).symm

/-- The straight sequence of a word is drawn as the word. -/
theorem drawing_straight {glyph : Glyph A (FoldedLabel (D := A.data))}
    (f : SurfaceWord A.data a b) (x y : ℝ) : (straight f).drawing glyph x y = f.drawing x := by
  show StepSequence.drawingAt glyph (StepSequence.nil.copy rfl f.comp_id) _ x = _
  erw [StepSequence.drawingAt_copy]
  exact congrArg (fun w : SurfaceWord A.data a b => w.drawing x) f.comp_id

variable {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hfold : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldLabel src tgt),
    glyph (Sum.inr x) = .crease x.letter.1)
  (hdagger : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldedLabel src tgt),
    glyph x.dagger = (glyph x).reverseLine)

include hfold hdagger in
/-- A homeomorphism of the plane, the identity outside the square, carries the drawing of the Z to
the straight drawing, with the surfaces reversed, together with their direction, on the middle
leg. -/
theorem exists_zorro_straightening (f : SurfaceWord A.data a b) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (leg : ℝ × ℝ → ℝ),
      IsPiecewiseAffine θ ∧ IsPiecewiseAffine θ.symm ∧ IsPiecewiseAffine leg ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p) ∧
      (∀ p ∈ unitSquare, IsBentMark ((zorro f).drawing glyph p.1 p.2)
        ((straight f).drawing glyph (θ p).1 (θ p).2) (leg p)) ∧
      IsLegwiseIncreasing f.letters.length θ leg := by
  rcases Nat.eq_zero_or_pos f.letters.length with h0 | h0
  · refine ⟨Homeomorph.refl _, fun _ => 0, IsPiecewiseAffine.id, IsPiecewiseAffine.id,
      IsPiecewiseAffine.const 0, fun _ _ => rfl, fun p _ => Or.inl ?_,
      fun i hi => absurd hi (h0 ▸ Nat.not_lt_zero i)⟩
    rw [if_neg (by norm_num), drawing_straight]
    refine (StepSequence.drawingAt_of_length_eq_zero glyph _
      (by rw [length_gens_zorro, h0]) _ _).trans ?_
    exact congrArg (fun w : SurfaceWord A.data a b => w.drawing p.1) f.comp_id
  obtain ⟨θ, Ψ, hθ, hθ', hΨ, hmono, hmark, fixed, hcmp, hlegs⟩ := exists_square_straightening h0
  refine ⟨θ, _, hθ, hθ', ?_, fixed, fun p hp => ?_, hlegs⟩
  · exact IsPiecewiseAffine.fst.comp (hΨ.comp (IsPiecewiseAffine.fst.prodMk
      (((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd).const_mul _)))
  have hn : (0 : ℝ) < f.letters.length := by exact_mod_cast h0
  have hτ : (1 - p.2) * ((2 * f.letters.length : ℕ) : ℝ) ∈
      Icc (0 : ℝ) (2 * f.letters.length) := by
    push_cast
    exact ⟨by nlinarith [hp.2.2], by nlinarith [hp.2.1]⟩
  have h := isBentMark_drawingAt_zorro hmono hmark hfold hdagger f rfl h0 hτ p.1
  rw [show 4 * ((1 - p.2) * ((2 * f.letters.length : ℕ) : ℝ)) =
      8 * f.letters.length * (1 - p.2) by push_cast; ring,
    show (1 - p.2) * ((2 * f.letters.length : ℕ) : ℝ) / f.letters.length = 2 * (1 - p.2) by
      push_cast; field_simp] at h
  have e : stackMark A.source A.target a (placed f.letters (zorroLevel f.letters.length))
      (zigzagHeight 0 (Ψ (p.1, 8 * f.letters.length * (1 - p.2))).1 (2 * (1 - p.2))) =
      (straight f).drawing glyph (θ p).1 (θ p).2 := by
    rw [drawing_straight]
    show _ = stackMark A.source A.target a (evenlySpaced f.letters) _
    erw [evenlySpaced_eq]
    refine stackMark_placed_congr a (strictAntiOn_zorroLevel _)
      (fun i _ j _ hij => spot_lt_spot _ (Nat.cast_lt.2 hij)) fun i hi => ?_
    exact ⟨not_lt.symm.trans ((hcmp p hp i hi).1.not.trans not_lt),
      not_lt.symm.trans ((hcmp p hp i hi).2.not.trans not_lt)⟩
  rw [e] at h
  show IsBentMark (StepSequence.drawingAt glyph (zorro f) _ _) _ _
  erw [length_gens_zorro]
  exact h

end FoldedSequence

end DefectTQFT

end
