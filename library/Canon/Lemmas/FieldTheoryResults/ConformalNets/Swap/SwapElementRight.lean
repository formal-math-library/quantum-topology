/-
The element of the swap, read from the right.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapIso

/-!
# The element of the swap on the right

The element of the swap is supported in the middle, so it also comes from the right part. Read
through the mirrored collapse of the right conversion it is the product of the flip, the right
conversion backwards and the moved right conversion, in this order: both readings are products of
three implementations, moved by maps that the two conversions and the shift relate.

## Main results

* `FieldTheoryResults.ConformalNets.exists_of_commute_whiteEnd`: duality inside an interval, mirrored.
* `FieldTheoryResults.ConformalNets.Choices.exists_swapElementRight`: the element on the right.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Duality inside an interval, mirrored**: what commutes with the white end of the standard
interval comes from the right part. -/
theorem exists_of_commute_whiteEnd {A : FiniteNet} (z : (A.net.alg standard.oriented).Elements)
    (i : Interval.Emb standard.rightPart.oriented standard.oriented) (hi : ∀ t, (i t : ℝ) = t)
    (hz : ∀ {L : Interval} (e : Interval.Emb L standard.oriented), (∀ t, (e t : ℝ) ≤ -(1 / 3)) →
      ∀ y, Commute z (A.net.map e y)) :
    ∃ s, A.net.map i s = z := by
  let r : Interval.Emb standard.oriented standard.oriented := Interval.Emb.reflect 0
    (by show (-1 : ℝ) ≤ 0 - 1; norm_num) (by show 0 - (-1 : ℝ) ≤ 1; norm_num)
  have hr : ∀ t, (r t : ℝ) = 0 - t := fun _ => rfl
  have hrr : ∀ x, A.net.map r (A.net.map r x) = x := fun x =>
    (A.net.map_comp r r x).symm.trans ((A.net.map_congr (g := Interval.Emb.id _) (fun t => by
      show 0 - (0 - (t : ℝ)) = t
      ring) x).trans (A.net.map_id _ x))
  have hrev := A.net.map_mul_rev r (Interval.Emb.not_isPreserving_reflect _ _ _)
  let i' : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  obtain ⟨s, hs⟩ := exists_of_commute_blackEnd (A.net.map r z) i' (fun _ => rfl)
    fun {L} e he y => by
      show _ * _ = _ * _
      rw [← hrr (A.net.map e y), ← A.net.map_comp r e, ← hrev, ← hrev]
      exact congrArg (A.net.map r) (hz (r.comp e) (fun t => by
        show 0 - (e t : ℝ) ≤ _
        linarith [he t]) y).eq.symm
  let ρ : Interval.Emb standard.leftPart.oriented standard.rightPart.oriented :=
    Interval.Emb.reflect 0 (by show -(1 / 3 : ℝ) ≤ 0 - 1 / 3; norm_num)
      (by show 0 - (-1 : ℝ) ≤ 1; norm_num)
  refine ⟨A.net.map ρ s, ?_⟩
  rw [← hrr z, ← hs, ← A.net.map_comp, ← A.net.map_comp]
  exact A.net.map_congr (fun t => (hi (ρ t)).trans rfl) s

/-- An implementer fixes itself. -/
theorem IsImplementer.map_self {A : Net} {K : Interval} {g : Interval.Emb K K}
    {a : (A.alg K).Elements} (h : IsImplementer A g a) : A.map g a = a := by
  rw [h.2, mul_assoc, Unitary.mul_star_self_of_mem h.1, mul_one]

namespace Choices

variable (C : Choices) {B : FiniteNet}

/-- **The element of the swap comes from the right part**, and read through the mirrored collapse
of the right conversion it is the product of the flip, the right conversion backwards and the moved
right conversion, in this order. -/
theorem exists_swapElementRight {s : (B.net.alg standard.leftPart.oriented).Elements}
    (hs : C.IsSwapElement B s) :
    ∃ (s' : (B.net.alg standard.rightPart.oriented).Elements) (u : (B.net.alg C.gap.gap).Elements),
      IsCommutatorImplementer B.net C.gap.first C.gap.second u ∧
      (∀ (i : Interval.Emb standard.leftPart.oriented standard.oriented)
        (i' : Interval.Emb standard.rightPart.oriented standard.oriented),
        (∀ t, (i t : ℝ) = t) → (∀ t, (i' t : ℝ) = t) → B.net.map i' s' = B.net.map i s) ∧
      ∀ {J : Interval}, -1 ≤ J.lo → J.hi ≤ 1 →
        ∀ (eA₂ eA : Interval.Emb C.rightConversion.mirrorInterval J)
          (eU : Interval.Emb C.gap.gap J) (eS : Interval.Emb standard.rightPart.oriented J),
          (∀ t, (eA₂ t : ℝ) = -C.rightConversion.collapse (-(t : ℝ) - 2 / 3)) →
          (∀ t, (eA t : ℝ) = t) → (∀ t, (eU t : ℝ) = (t : ℝ) + 1 / 3) →
          (∀ t, (eS t : ℝ) = -C.rightConversion.collapse (-(t : ℝ) - 2 / 3)) →
          B.net.map eS s' = B.net.map eU u * star (B.net.map eA (C.rightImplementer B)) *
            B.net.map eA₂ (C.rightImplementer B) := by
  obtain ⟨u, hu, he⟩ := hs
  obtain ⟨gA, hgA, hgAw⟩ := C.isImplementer_leftImplementer B
  set a := C.leftImplementer B
  set b := C.rightImplementer B
  obtain ⟨gB, hgB, hgBw⟩ : ∃ g, IsImplementer B.net g b ∧
      ∀ x, (g x : ℝ) = -C.rightConversion.fn (-x) :=
    ⟨_, (C.isRightImplementer B).isImplementer C.rightEmbs.1 C.rightEmbs.2.1, C.rightEmbs.2.2⟩
  obtain ⟨hws, hwd, hwfix⟩ := C.leftConversion.fn_supported
  obtain ⟨hvs, hvd, hvfix⟩ := C.rightConversion.fn_supported
  set w := C.leftConversion.fn
  let φ : ℝ → ℝ := fun y => C.gap.left (y + 1 / 3)
  obtain ⟨k, hks, hkd, hkc, hck⟩ := C.gap.isGapCollapse_left.1.exists_inverse
  have hkc' : ∀ y, k (φ y) = y := hkc
  have hck' : ∀ y, φ (k y) = y := hck
  have hkm : StrictMono k := strictMono_of_deriv_pos hkd
  have hφ₁ : ∀ y, y ≤ -1 → φ y = y + 2 / 3 := fun y hy => C.gap.left_translation hy
  have hk₁ : ∀ t, t ≤ -(1 / 3) → k t = t - 2 / 3 := fun t ht => by
    rw [← hkc' (t - 2 / 3), hφ₁ _ (by linarith), sub_add_cancel]
  have hφ₂ : ∀ y, -(2 * C.gap.margin) ≤ y → φ y = y := fun y hy => by
    show C.gap.left (y + 1 / 3) = y
    rw [C.gap.left_hi _ (by linarith)]
    ring
  have hk₀ : k 0 = 0 := by
    nth_rewrite 1 [← hφ₂ 0 (by linarith [C.gap.margin_pos])]
    exact hkc' 0
  have hwφ : ∀ y, -(2 / 3) ≤ y → w (φ y) = y := C.leftConversion.collapse_id
  have hvψ : ∀ y, -(2 / 3) ≤ y → C.rightConversion.collapse y = y := C.rightConversion.collapse_id
  -- the shift between the two collapses
  let θ : ℝ → ℝ := fun x => C.gap.shift (x - 1 / 3) + 1 / 3
  have hθ : ∀ y, θ (C.gap.right (y + 1)) = φ y + 2 / 3 := fun y => by
    show C.gap.shift _ + 1 / 3 = C.gap.left (y + 1 / 3) + 2 / 3
    rw [C.gap.shift_collapse, show y + 1 - 2 / 3 = y + 1 / 3 by ring]
    ring
  obtain ⟨hl₁, hl₂⟩ : -1 < C.leftConversion.K.lo ∧ C.leftConversion.K.hi < 0 :=
    ⟨C.leftConversion.neg_one_lt, C.leftConversion.hi_lt_zero⟩
  have hr₁ : 0 < C.rightConversion.mirrorInterval.lo := neg_pos.2 C.rightConversion.hi_lt_zero
  have hr₂ : C.rightConversion.mirrorInterval.hi < 1 := neg_lt.1 C.rightConversion.neg_one_lt
  have hg₁ := C.gap.gap_lo
  have hg₂ := C.gap.gap_hi
  have hδ := C.gap.margin_pos
  have hδ' := C.gap.margin_lt
  -- the embeddings into the standard interval
  let I := standard.oriented
  let iA : Interval.Emb C.leftConversion.K I :=
    Interval.Emb.incl (J := I) hl₁.le (show _ ≤ (1 : ℝ) by linarith)
  let iB : Interval.Emb C.rightConversion.mirrorInterval I :=
    Interval.Emb.incl (J := I) (show (-1 : ℝ) ≤ _ by linarith) hr₂.le
  let iU : Interval.Emb C.gap.gap I := Interval.Emb.shift (J := I) (1 / 3)
    (show (-1 : ℝ) ≤ _ by linarith) (show _ ≤ (1 : ℝ) by linarith)
  let N : Interval := ⟨-1, 0, neg_one_lt_zero⟩
  have hkN : ∀ t ∈ N.carrier, -(5 / 3) ≤ k t ∧ k t ≤ 0 := fun t ht => by
    have h₁ := hkm.monotone ht.1
    have h₂ := hkm.monotone ht.2
    rw [hk₁ (-1) (by norm_num)] at h₁
    rw [hk₀] at h₂
    exact ⟨by linarith, h₂⟩
  let σ : Interval.Emb N I := Interval.Emb.ofFun (fun t => k t + 2 / 3)
    (hks.add contDiff_const) (fun t _ => by rw [deriv_add_const]; exact (hkd t).ne')
    fun t ht => ⟨show (-1 : ℝ) ≤ _ by linarith [(hkN t ht).1],
      show _ ≤ (1 : ℝ) by linarith [(hkN t ht).2]⟩
  have hσ : σ.IsPreserving := fun p q h => show k p + 2 / 3 < k q + 2 / 3 by
    linarith [hkm (show (p : ℝ) < q from h)]
  let nA : Interval.Emb C.leftConversion.K N := Interval.Emb.incl (J := N) hl₁.le hl₂.le
  let z₀ := star (B.net.map iA a) * B.net.map (σ.comp nA) a * B.net.map iU u
  -- it is the element of the swap
  obtain ⟨cA₂, cA, cU, cS, hA₂, hA, hU, hS⟩ := C.exists_swapEmbs
  obtain ⟨-, -, b₃, -⟩ := C.swapEnd_bounds
  let ι : Interval.Emb C.swapInterval I :=
    Interval.Emb.incl (J := I) (le_refl (-1 : ℝ)) (show C.swapEnd ≤ (1 : ℝ) by linarith)
  obtain ⟨⟨hcs, hcd, -⟩, ηc, hηc, hctr, -⟩ := C.leftConversion.isGapCollapse_collapse
  have hcm : StrictMono C.leftConversion.collapse := strictMono_of_deriv_pos hcd
  let Ψ : Interval.Emb I I := Interval.Emb.ofFun
    (fun t => C.leftConversion.collapse (t - 2 / 3)) (hcs.comp (contDiff_id.sub contDiff_const))
    (fun t _ => by rw [deriv_comp_sub_const]; exact (hcd _).ne') fun t ht => by
      have h₁ := hcm.monotone (show -(5 / 3) ≤ t - 2 / 3 by linarith [show (-1 : ℝ) ≤ t from ht.1])
      have h₂ := hcm.monotone (show t - 2 / 3 ≤ 1 / 3 by linarith [show t ≤ (1 : ℝ) from ht.2])
      rw [hctr _ (by linarith)] at h₁
      rw [show C.leftConversion.collapse (1 / 3) = 1 / 3 from
        C.leftConversion.collapse_id _ (by norm_num)] at h₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  have hΨ : Ψ.IsPreserving := fun p q h => hcm (sub_lt_sub_right (show (p : ℝ) < q from h) _)
  let i₀ : Interval.Emb standard.leftPart.oriented I :=
    Interval.Emb.incl (J := I) (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hz₀ : B.net.map i₀ s = z₀ := by
    refine B.net.map_injective Ψ ?_
    rw [← B.net.map_comp, B.net.map_congr (f := Ψ.comp i₀) (g := ι.comp cS) (fun t => (hS t).symm),
      B.net.map_comp, he cA₂ cA cU cS hA₂ hA hU hS]
    have hι : ι.IsPreserving := fun _ _ h => h
    simp only [z₀, B.net.map_mul Ψ hΨ, B.net.map_mul ι hι, B.net.map_star, ← B.net.map_comp]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star (B.net.map_congr
      (fun t => hA₂ t) a)) ?_) (B.net.map_congr (fun t => ?_) u)
    · conv_lhs => rw [← hgA.map_self, ← B.net.map_comp]
      refine B.net.map_congr (fun t => ?_) a
      show (cA (gA t) : ℝ) = C.leftConversion.collapse (k t + 2 / 3 - 2 / 3)
      rw [hA, hgAw, add_sub_cancel_right]
      exact congrArg w (hck' t).symm
    · show (cU t : ℝ) = C.leftConversion.collapse ((t : ℝ) + 1 / 3 - 2 / 3)
      have e : C.leftConversion.collapse ((t : ℝ) - 1 / 3) = (t : ℝ) - 1 / 3 :=
        C.leftConversion.collapse_id _ (by linarith [t.2.1])
      rw [hU, show (t : ℝ) + 1 / 3 - 2 / 3 = (t : ℝ) - 1 / 3 by ring, e]
  -- it commutes with the white end
  have hcomm : ∀ {L : Interval} (e : Interval.Emb L I), (∀ t, (e t : ℝ) ≤ -(1 / 3)) →
      ∀ y, Commute (B.net.map i₀ s) (B.net.map e y) := fun {L} e hle y => by
    have hwle : ∀ t : L.carrier, -1 ≤ w (e t) ∧ w (e t) ≤ -(1 / 3) := fun t => by
      have h₁ : w (e t) = C.leftConversion.collapse ((e t : ℝ) - 2 / 3) := by
        show w (e t) = w (φ ((e t : ℝ) - 2 / 3))
        rw [hφ₁ _ (by linarith [hle t]), sub_add_cancel]
      have h₂ := hcm.monotone (show (e t : ℝ) - 2 / 3 ≤ -(2 / 3) by linarith [hle t])
      rw [show C.leftConversion.collapse (-(2 / 3)) = -(2 / 3) from
        C.leftConversion.collapse_id _ le_rfl] at h₂
      have h₃ := (strictMono_of_deriv_pos hwd).monotone (show (-1 : ℝ) ≤ e t from (e t).2.1)
      rw [hwfix (-1) (Or.inl hl₁.le)] at h₃
      exact ⟨h₃, by linarith [h₁]⟩
    obtain ⟨F, hFs, hFv⟩ := e.exists_extension
    let eN : Interval.Emb L N := Interval.Emb.ofFun F hFs (fun t ht => (hFv ⟨t, ht⟩).2) fun t ht =>
      ⟨(hFv ⟨t, ht⟩).1 ▸ (e ⟨t, ht⟩).2.1, (hFv ⟨t, ht⟩).1 ▸ (hle ⟨t, ht⟩).trans (by norm_num)⟩
    have heN : ∀ t, (eN t : ℝ) = e t := fun t => (hFv t).1
    obtain ⟨hmN, -⟩ := Sector.mapsTo_and_range_ofFun (I := N) hws hwd
      (hwfix _ (Or.inl hl₁.le)) (hwfix _ (Or.inr hl₂.le))
    let wN : Interval.Emb N N := Interval.Emb.ofFun w hws (fun t _ => (hwd t).ne') hmN
    let iN : Interval.Emb N I := Interval.Emb.incl (J := I) (le_refl (-1 : ℝ)) (zero_le_one' ℝ)
    let f := wN.comp eN
    have hσN : ∀ {M : Interval} (m : Interval.Emb M N), (∀ t, (m t : ℝ) ≤ -(1 / 3)) → ∀ x,
        B.net.map (σ.comp m) x = B.net.map (iN.comp m) x := fun m hm x =>
      B.net.map_congr (fun t => by
        show k (m t) + 2 / 3 = m t
        rw [hk₁ _ (hm t), sub_add_cancel]) x
    have hex : ∀ x, B.net.map nA a * B.net.map eN x = B.net.map f x * B.net.map nA a := fun x =>
      hgA.extend B.isConformal (J := N) (r := 0) (hl₁.trans_eq (add_zero _).symm)
        ((add_zero _).trans_lt hl₂) (i := nA) (fun t => (add_zero _).symm) hws hwd
        (fun t => by simpa using hgAw t) (fun t ht => hwfix t (by simpa using ht)) eN f
        (fun t => rfl) x
    have hiN : iN.IsPreserving := fun _ _ h => h
    have hA' : ∀ x, B.net.map iA a * B.net.map (iN.comp eN) x =
        B.net.map (iN.comp f) x * B.net.map iA a := fun x => by
      rw [show iA = iN.comp nA from Interval.Emb.ext (funext fun _ => Subtype.ext rfl),
        B.net.map_comp, B.net.map_comp, B.net.map_comp, ← B.net.map_mul iN hiN, hex,
        B.net.map_mul iN hiN]
    have hS' : ∀ x, B.net.map (σ.comp nA) a * B.net.map (iN.comp eN) x =
        B.net.map (iN.comp f) x * B.net.map (σ.comp nA) a := fun x => by
      rw [← hσN eN (fun t => (heN t).trans_le (hle t)),
        ← hσN f (fun t => (congrArg w (heN t)).trans_le (hwle t).2), B.net.map_comp σ nA,
        B.net.map_comp, B.net.map_comp σ f, ← B.net.map_mul σ hσ, hex, B.net.map_mul σ hσ]
    have hU' : ∀ x, Commute (B.net.map iU u) (B.net.map (iN.comp eN) x) := fun x => by
      refine B.isConformal.locality iU _ (disjoint_left.2 fun t h h' => ?_) u x
      have h₁ : t ∈ interior (Ici (0 : ℝ)) := interior_mono (by
        rintro _ ⟨p, rfl⟩
        show (0 : ℝ) ≤ (p : ℝ) + 1 / 3
        linarith [p.2.1]) h
      have h₂ : t ∈ interior (Iic (0 : ℝ)) := interior_mono (by
        rintro _ ⟨p, rfl⟩
        exact ((heN p).trans_le (hle p)).trans (by norm_num)) h'
      rw [interior_Ici] at h₁
      rw [interior_Iic] at h₂
      exact lt_asymm (mem_Ioi.1 h₁) h₂
    have hAu : B.net.map iA a ∈ unitary (B.net.alg I).Elements :=
      map_mem_unitary _ iA (fun _ _ h => h) hgA.1
    have hA'' : ∀ x, star (B.net.map iA a) * B.net.map (iN.comp f) x =
        B.net.map (iN.comp eN) x * star (B.net.map iA a) := fun x => by
      calc star (B.net.map iA a) * B.net.map (iN.comp f) x
          = star (B.net.map iA a) * (B.net.map (iN.comp f) x * B.net.map iA a) *
              star (B.net.map iA a) := by
            simp only [mul_assoc, Unitary.mul_star_self_of_mem hAu, mul_one]
        _ = B.net.map (iN.comp eN) x * star (B.net.map iA a) := by
            rw [← hA', ← mul_assoc, Unitary.star_mul_self_of_mem hAu, one_mul]
    rw [hz₀, B.net.map_congr (f := e) (g := iN.comp eN) (fun t => (heN t).symm)]
    show z₀ * _ = _ * z₀
    simp only [z₀]
    rw [mul_assoc _ (B.net.map iU u), (hU' y).eq, ← mul_assoc, mul_assoc (star _), hS',
      ← mul_assoc, hA'']
    simp only [mul_assoc]
  let i₁ : Interval.Emb standard.rightPart.oriented I :=
    Interval.Emb.incl (J := I) (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))
  obtain ⟨s', hs'⟩ := exists_of_commute_whiteEnd (B.net.map i₀ s) i₁ (fun _ => rfl) hcomm
  refine ⟨s', u, hu, fun i i' hi hi' => ?_, fun {J} hJ hJ' eA₂ eA eU eS h₂ h₁ h₃ h₄ => ?_⟩
  · rw [B.net.map_congr (f := i') (g := i₁) (fun t => hi' t), hs',
      B.net.map_congr (f := i) (g := i₀) (fun t => hi t)]
  -- read through the mirrored collapse
  obtain ⟨⟨hds, hdd, -⟩, ηd, hηd, hdtr, -⟩ := C.rightConversion.isGapCollapse_collapse
  have hdm : StrictMono C.rightConversion.collapse := strictMono_of_deriv_pos hdd
  let Φ : Interval.Emb I I := Interval.Emb.ofFun
    (fun t => -C.rightConversion.collapse (-t - 2 / 3))
    (hds.comp (contDiff_id.neg.sub contDiff_const)).neg
    (fun t _ => by
      have h := ((hds.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).neg).sub_const (2 / 3))).neg
      rw [show deriv (fun t => -C.rightConversion.collapse (-t - 2 / 3)) t = _ from h.deriv]
      have := hdd (-t - 2 / 3)
      simp only [Pi.neg_apply, id_eq] at *
      nlinarith) fun t ht => by
      have h₁ := hdm.monotone (show -(5 / 3) ≤ -t - 2 / 3 by linarith [show t ≤ (1 : ℝ) from ht.2])
      have h₂ := hdm.monotone (show -t - 2 / 3 ≤ 1 / 3 by linarith [show (-1 : ℝ) ≤ t from ht.1])
      rw [hdtr _ (by linarith)] at h₁
      rw [hvψ (1 / 3) (by norm_num)] at h₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  have hΦ : Φ.IsPreserving := fun p q h => neg_lt_neg
    (hdm (show -(q : ℝ) - 2 / 3 < -(p : ℝ) - 2 / 3 by linarith [show (p : ℝ) < q from h]))
  let ι' : Interval.Emb J I := Interval.Emb.incl (J := I) hJ hJ'
  have hι' : ι'.IsPreserving := fun _ _ h => h
  refine B.net.map_injective ι' ?_
  simp only [B.net.map_mul ι' hι', B.net.map_star, ← B.net.map_comp]
  rw [B.net.map_congr (f := ι'.comp eS) (g := Φ.comp i₁) (fun t => h₄ t), B.net.map_comp Φ i₁,
    hs', hz₀, B.net.map_congr (f := ι'.comp eU) (g := iU) (fun t => h₃ t),
    B.net.map_congr (f := ι'.comp eA) (g := iB) (fun t => h₁ t),
    B.net.map_congr (f := ι'.comp eA₂) (g := Φ.comp iB) (fun t => h₂ t)]
  simp only [z₀, B.net.map_mul Φ hΦ, B.net.map_star, ← B.net.map_comp]
  -- the three implementations in the standard interval
  let iE : Interval.Emb C.leftConversion.K I := Interval.Emb.shift (J := I) (2 / 3)
    (show (-1 : ℝ) ≤ _ by linarith) (show _ ≤ (1 : ℝ) by linarith)
  set A := B.net.map iB b with hAdef
  set U := B.net.map iU u
  set E := B.net.map iE a with hEdef
  have hUu : U ∈ unitary (B.net.alg I).Elements :=
    map_mem_unitary _ iU (fun p q h => show (p : ℝ) + 1 / 3 < q + 1 / 3 by
      linarith [show (p : ℝ) < q from h]) hu.mem_unitary
  have hAu : A ∈ unitary (B.net.alg I).Elements :=
    map_mem_unitary _ iB (fun _ _ h => h) hgB.1
  have hEu : E ∈ unitary (B.net.alg I).Elements :=
    map_mem_unitary _ iE (fun p q h => show (p : ℝ) + 2 / 3 < q + 2 / 3 by
      linarith [show (p : ℝ) < q from h]) hgA.1
  have hv' : ∀ t, -C.rightConversion.fn (-C.gap.right (t + 1)) =
      -C.rightConversion.collapse (-t - 4 / 3) := fun t => by
    show _ = -C.rightConversion.fn (-C.gap.right (-(-t - 4 / 3 + 1 / 3)))
    ring_nf
  have moveA : ∀ {L : Interval} (f f' : Interval.Emb L I),
      (∀ t, (f' t : ℝ) = -C.rightConversion.fn (-(f t : ℝ))) →
        ∀ x, B.net.map f' x = A * B.net.map f x * star A := fun f f' hff x => by
    rw [hgB.extend B.isConformal (J := I) (r := 0)
      ((show (-1 : ℝ) < _ by linarith).trans_eq (add_zero _).symm)
      ((add_zero _).trans_lt hr₂) (i := iB) (fun t => (add_zero _).symm)
      (θ := fun x => -C.rightConversion.fn (-x)) (hvs.comp contDiff_neg).neg
      (fun t => by rw [deriv.fun_neg, deriv_comp_neg, neg_neg]; exact hvd _)
      (fun t => by simpa using hgBw t)
      (fun t ht => by
        rw [add_zero, add_zero] at ht
        show -C.rightConversion.fn (-t) = t
        rw [hvfix (-t) (ht.elim (fun h => Or.inr (le_neg.1 h)) fun h => Or.inl (neg_le.1 h)),
          neg_neg]) f f' hff x, mul_assoc, Unitary.mul_star_self_of_mem hAu, mul_one]
  have moveU : ∀ {L : Interval} (f f' : Interval.Emb L I),
      (∀ t, (f' t : ℝ) = θ (f t)) → ∀ x, B.net.map f x = star U * B.net.map f' x * U :=
    fun f f' hff x => by
      have hθs : ContDiff ℝ ∞ θ :=
        (C.gap.shift_contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
      rw [mul_assoc, ← (hu.isImplementer C.gap.first_comp C.gap.second_comp).extend B.isConformal
        (J := I) (r := 1 / 3) (show (-1 : ℝ) < _ by linarith) (show _ < (1 : ℝ) by linarith)
        (i := iU) (fun _ => rfl) hθs
        (fun t => by
          show 0 < deriv (fun x => C.gap.shift (x - 1 / 3) + 1 / 3) t
          rw [deriv_add_const, deriv_comp_sub_const]
          exact C.gap.shift_deriv _)
        (fun t => by
          show _ = C.gap.shift ((t : ℝ) + 1 / 3 - 1 / 3) + 1 / 3
          rw [add_sub_cancel_right, ← C.gap.commutator_eq])
        (fun t ht => by
          show C.gap.shift (t - 1 / 3) + 1 / 3 = t
          rw [C.gap.shift_fixed _ (ht.imp (fun h => by linarith) fun h => by linarith)]
          ring) f f' hff x, ← mul_assoc, Unitary.star_mul_self_of_mem hUu, one_mul]
  have moveE : ∀ {L : Interval} (f f' : Interval.Emb L I),
      (∀ t, (f' t : ℝ) = w ((f t : ℝ) - 2 / 3) + 2 / 3) →
        ∀ x, B.net.map f x = star E * B.net.map f' x * E := fun f f' hff x => by
    rw [mul_assoc, ← hgA.extend B.isConformal (J := I) (r := 2 / 3)
      (show (-1 : ℝ) < _ by linarith) (show _ < (1 : ℝ) by linarith) (i := iE) (fun _ => rfl)
      (θ := fun x => w (x - 2 / 3) + 2 / 3)
      ((hws.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
      (fun t => by rw [deriv_add_const, deriv_comp_sub_const]; exact hwd _)
      (fun t => by simp [hgAw])
      (fun t ht => by
        show w (t - 2 / 3) + 2 / 3 = t
        rw [hwfix _ (ht.imp (fun h => by linarith) fun h => by linarith), sub_add_cancel])
      f f' hff x, ← mul_assoc, Unitary.star_mul_self_of_mem hEu, one_mul]
  have hrm : StrictMono C.gap.right := fun p q h => by
    have := (strictMono_of_deriv_pos C.gap.isGapCollapse_right.1.deriv_pos)
      (show -(q + 1 / 3) < -(p + 1 / 3) by linarith)
    simpa using this
  have hrs : ContDiff ℝ ∞ C.gap.right := by
    have h : ContDiff ℝ ∞ fun s : ℝ => -(-C.gap.right (- -s)) :=
      (C.gap.isRightCollapse.1.comp contDiff_neg).neg
    simpa using h
  have hrd : ∀ t, deriv C.gap.right t ≠ 0 := fun t => by
    have h := C.gap.isRightCollapse.2.1 (-t)
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h
    exact h.ne'
  -- the first conversion moved to the right
  let f₁ : Interval.Emb C.leftConversion.K I := Interval.Emb.ofFun
    (fun t => C.gap.right (k t + 1)) (hrs.comp (hks.add contDiff_const))
    (fun t _ => by
      rw [show deriv (fun t => C.gap.right (k t + 1)) t = _ from
        ((hrs.differentiable (by simp) _).hasDerivAt.comp t
          ((hks.differentiable (by simp) t).hasDerivAt.add_const 1)).deriv]
      exact mul_ne_zero (hrd _) (hkd t).ne')
    fun t ht => by
      obtain ⟨h₁, h₂⟩ := hkN t ⟨hl₁.le.trans ht.1, ht.2.trans hl₂.le⟩
      have e₁ := hrm.monotone (show -(2 / 3) ≤ k t + 1 by linarith)
      have e₂ := hrm.monotone (show k t + 1 ≤ 1 by linarith)
      rw [C.gap.right_lo (-(2 / 3)) (by linarith)] at e₁
      rw [C.gap.right_hi 1 (by linarith)] at e₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  have hX : B.net.map (Φ.comp (σ.comp nA)) a = A * (star U * E * U) * star A := by
    rw [moveA f₁ (Φ.comp (σ.comp nA)) (fun t => ?_) a, moveU f₁ iE (fun t => ?_) a]
    · show (t : ℝ) + 2 / 3 = θ (C.gap.right (k t + 1))
      rw [hθ, hck']
    · show -C.rightConversion.collapse (-(k t + 2 / 3) - 2 / 3) =
        -C.rightConversion.fn (-C.gap.right (k t + 1))
      rw [hv']
      ring_nf
  -- the mirrored collapse on the black half
  let Q : Interval := ⟨0, 1, zero_lt_one⟩
  let iQ : Interval.Emb Q I := Interval.Emb.incl (J := I) (neg_one_lt_zero.le) (le_refl (1 : ℝ))
  let q₁ : Interval.Emb Q I := Interval.Emb.ofFun (fun t => C.gap.right (t + 1 / 3))
    (hrs.comp (contDiff_id.add contDiff_const))
    (fun t _ => by rw [deriv_comp_add_const]; exact hrd _) fun t ht => by
      have e₁ := hrm.monotone (show -(2 / 3) ≤ t + 1 / 3 by linarith [show (0 : ℝ) ≤ t from ht.1])
      have e₂ := hrm.monotone (show t + 1 / 3 ≤ 4 / 3 by linarith [show t ≤ (1 : ℝ) from ht.2])
      rw [C.gap.right_lo (-(2 / 3)) (by linarith)] at e₁
      rw [C.gap.right_hi (4 / 3) (by linarith)] at e₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  let q₂ : Interval.Emb Q I := Interval.Emb.ofFun (fun t => φ (t - 2 / 3) + 2 / 3)
    ((C.gap.isGapCollapse_left.1.contDiff.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const)
    (fun t _ => by
      show deriv (fun t => φ (t - 2 / 3) + 2 / 3) t ≠ 0
      rw [deriv_add_const, deriv_comp_sub_const]
      exact (C.gap.isGapCollapse_left.1.deriv_pos _).ne') fun t ht => by
      have hm : StrictMono φ := strictMono_of_deriv_pos C.gap.isGapCollapse_left.1.deriv_pos
      have e₁ := hm.monotone (show -1 ≤ t - 2 / 3 by linarith [show (0 : ℝ) ≤ t from ht.1])
      have e₂ := hm.monotone (show t - 2 / 3 ≤ 1 / 3 by linarith [show t ≤ (1 : ℝ) from ht.2])
      rw [hφ₁ _ le_rfl] at e₁
      rw [hφ₂ (1 / 3) (by linarith)] at e₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  have hQ : ∀ x, B.net.map (Φ.comp iQ) x =
      A * (star U * (star E * B.net.map iQ x * E) * U) * star A := fun x => by
    rw [moveA q₁ (Φ.comp iQ) (fun t => ?_) x, moveU q₁ q₂ (fun t => ?_) x,
      moveE q₂ iQ (fun t => ?_) x]
    · show (t : ℝ) = w (φ ((t : ℝ) - 2 / 3) + 2 / 3 - 2 / 3) + 2 / 3
      rw [add_sub_cancel_right, hwφ _ (by linarith [show (0 : ℝ) ≤ t from t.2.1]), sub_add_cancel]
    · show φ ((t : ℝ) - 2 / 3) + 2 / 3 = θ (C.gap.right ((t : ℝ) + 1 / 3))
      rw [← hθ, show (t : ℝ) - 2 / 3 + 1 = (t : ℝ) + 1 / 3 by ring]
    · show -C.rightConversion.collapse (-(t : ℝ) - 2 / 3) =
        -C.rightConversion.fn (-C.gap.right ((t : ℝ) + 1 / 3))
      rw [show (t : ℝ) + 1 / 3 = ((t : ℝ) - 2 / 3) + 1 by ring, hv']
      ring_nf
  have hA₀ : B.net.map (Φ.comp iB) b = A * (star U * (star E * A * E) * U) * star A := by
    let n : Interval.Emb C.rightConversion.mirrorInterval Q :=
      Interval.Emb.incl (J := Q) hr₁.le hr₂.le
    have h := hQ (B.net.map n b)
    rw [← B.net.map_comp, ← B.net.map_comp] at h
    exact h
  have hY : B.net.map (Φ.comp iU) u = A * (star U * (star E * U * E) * U) * star A := by
    let n : Interval.Emb C.gap.gap Q := Interval.Emb.shift (J := Q) (1 / 3)
      (show (0 : ℝ) ≤ _ by linarith) (show _ ≤ (1 : ℝ) by linarith)
    have h := hQ (B.net.map n u)
    rw [← B.net.map_comp, ← B.net.map_comp] at h
    exact h
  have hZ : B.net.map (Φ.comp iA) a = E := B.net.map_congr (fun t => by
    show -C.rightConversion.collapse (-(t : ℝ) - 2 / 3) = (t : ℝ) + 2 / 3
    rw [hvψ _ (by linarith [t.2.2])]
    ring) a
  rw [hX, hY, hA₀, hZ]
  have k₁ : ∀ c, U * (star U * c) = c := fun c => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hUu, one_mul]
  have k₂ : ∀ c, star A * (A * c) = c := fun c => by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hAu, one_mul]
  have k₃ : ∀ c, E * (star E * c) = c := fun c => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hEu, one_mul]
  have k₄ : ∀ c, star U * (U * c) = c := fun c => by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hUu, one_mul]
  simp only [mul_assoc, k₁, k₂, k₃, k₄]

end Choices

end FieldTheoryResults.ConformalNets

end
