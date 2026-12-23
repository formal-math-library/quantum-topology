/-
What the element of the swap moves.
-/
import Canon.Lemmas.ConformalNet.Dual.UnitCollapse
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapElement

/-!
# The element of the swap exchanges the two collapses

The element of the swap carries, inside the left part, what the right collapse of a gap shift
makes of the composite of two identity defects to what the left collapse makes of it, and it
commutes with the black end. So it intertwines the two collapse homomorphisms.

## Main results

* `FieldTheoryResults.ConformalNets.swapElement_mem_unitary`: it is unitary.
* `FieldTheoryResults.ConformalNets.move_swapElement`: what it moves inside the left part.
* `FieldTheoryResults.ConformalNets.swapElement_collapse`: it intertwines the two collapses.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- An orientation preserving map carries unitaries to unitaries. -/
theorem map_mem_unitary (A : Net) {I J : Interval} (f : Interval.Emb I J) (hf : f.IsPreserving)
    {x : (A.alg I).Elements} (hx : x ∈ unitary (A.alg I).Elements) :
    A.map f x ∈ unitary (A.alg J).Elements :=
  Unitary.map_mem (A.mapHom f hf) hx

variable {A : FiniteNet} {c w : ℝ → ℝ} {G : GapShift} {J K : Interval} {g : Interval.Emb K K}
  {a : (A.net.alg K).Elements} {u : (A.net.alg G.gap).Elements} {eA₂ eA : Interval.Emb K J}
  {eU : Interval.Emb G.gap J} {eS : Interval.Emb standard.leftPart.oriented J}
  {s : (A.net.alg standard.leftPart.oriented).Elements}

/-- **The element of the swap is unitary.** -/
theorem swapElement_mem_unitary (hc : StrictMono c) (ha : IsImplementer A.net g a)
    (hu : IsCommutatorImplementer A.net G.first G.second u)
    (hA₂ : ∀ t, (eA₂ t : ℝ) = c ((t : ℝ) - 2 / 3)) (hA : ∀ t, (eA t : ℝ) = t)
    (hU : ∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) (hS : ∀ t, (eS t : ℝ) = c ((t : ℝ) - 2 / 3))
    (hs : A.net.map eS s = star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u) :
    s ∈ unitary (A.net.alg standard.leftPart.oriented).Elements := by
  have hSp : eS.IsPreserving := fun x y h => show (eS x : ℝ) < eS y by
    rw [hS, hS]; exact hc (sub_lt_sub_right (Subtype.coe_lt_coe.2 h) _)
  have h₁ : A.net.map eS s ∈ unitary (A.net.alg J).Elements := by
    rw [hs]
    refine mul_mem (mul_mem (Unitary.star_mem (map_mem_unitary _ _ (fun x y h => ?_) ha.1))
      (map_mem_unitary _ _ (fun x y h => ?_) ha.1))
      (map_mem_unitary _ _ (fun x y h => ?_) hu.mem_unitary)
    · show (eA₂ x : ℝ) < eA₂ y
      rw [hA₂, hA₂]; exact hc (sub_lt_sub_right (Subtype.coe_lt_coe.2 h) _)
    · show (eA x : ℝ) < eA y
      rw [hA, hA]; exact h
    · show (eU x : ℝ) < eU y
      rw [hU, hU]; exact sub_lt_sub_right (Subtype.coe_lt_coe.2 h) _
  refine ⟨A.net.map_injective eS ?_, A.net.map_injective eS ?_⟩
  · rw [A.net.map_mul eS hSp, A.net.map_star, A.net.map_one]
    exact h₁.1
  · rw [A.net.map_mul eS hSp, A.net.map_star, A.net.map_one]
    exact h₁.2

/-- **What the element of the swap moves**: an embedding into the left part to one that the two
conversions and the flip make of it. -/
theorem move_swapElement (hc : StrictMono c) (hJlo : J.lo = -1) (hJK : K.hi < J.hi)
    (hJG : G.gap.hi + -(1 / 3) < J.hi) (hKlo : -1 < K.lo) (hKhi : K.hi < 0)
    (ha : IsImplementer A.net g a) (hws : ContDiff ℝ ∞ w) (hwd : ∀ x, 0 < deriv w x)
    (hgw : ∀ x, (g x : ℝ) = w x) (hwfix : ∀ x : ℝ, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hu : IsCommutatorImplementer A.net G.first G.second u)
    (hA₂ : ∀ t, (eA₂ t : ℝ) = c ((t : ℝ) - 2 / 3)) (hA : ∀ t, (eA t : ℝ) = t)
    (hU : ∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) (hS : ∀ t, (eS t : ℝ) = c ((t : ℝ) - 2 / 3))
    (hs : A.net.map eS s = star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u)
    {L : Interval} (e e' : Interval.Emb L standard.leftPart.oriented)
    (he : ∀ t, w (G.shift (c ((e t : ℝ) - 2 / 3) + 1 / 3) - 1 / 3) = c (w (e' t : ℝ) - 2 / 3))
    (y : (A.net.alg L).Elements) : s * A.net.map e y = A.net.map e' y * s := by
  let θ : ℝ → ℝ := fun x => G.shift (x + 1 / 3) - 1 / 3
  have hθs : ContDiff ℝ ∞ θ :=
    (G.shift_contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hθd : ∀ x, 0 < deriv θ x := fun x => by
    show 0 < deriv (fun x => G.shift (x + 1 / 3) - 1 / 3) x
    rw [deriv_sub_const, deriv_comp_add_const]
    exact G.shift_deriv _
  have hθfix : ∀ x : ℝ, x ≤ G.gap.lo + -(1 / 3) ∨ G.gap.hi + -(1 / 3) ≤ x → θ x = x := fun x hx => by
    show G.shift (x + 1 / 3) - 1 / 3 = x
    rw [G.shift_fixed, add_sub_cancel_right]
    rw [G.gap_lo, G.gap_hi] at hx
    exact hx.imp (fun h => by linarith [G.margin_pos]) fun h => by linarith [G.margin_pos]
  have hm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hmw : StrictMono w := strictMono_of_deriv_pos hwd
  have hΘmem : ∀ t ∈ J.carrier, θ t ∈ J.carrier := fun t ht => by
    have h₁ := hm.monotone ht.1
    have h₂ := hm.monotone ht.2
    rw [hθfix _ (Or.inl (gap_shift_bounds hJlo).le)] at h₁
    rw [hθfix _ (Or.inr hJG.le)] at h₂
    exact ⟨h₁, h₂⟩
  have hLlo : (-1 : ℝ) < K.lo + 0 := by linarith
  have hLhi : K.hi + 0 < 1 / 3 := by linarith
  have hPmem : ∀ t ∈ standard.leftPart.oriented.carrier,
      w t ∈ standard.leftPart.oriented.carrier := fun t ht => by
    have h₁ := hmw.monotone (show (-1 : ℝ) ≤ t from ht.1)
    have h₂ := hmw.monotone (show t ≤ (1 / 3 : ℝ) from ht.2)
    rw [hwfix (-1) (Or.inl (by linarith))] at h₁
    rw [hwfix (1 / 3) (Or.inr (by linarith))] at h₂
    exact ⟨h₁, h₂⟩
  let Θ : Interval.Emb J J := Interval.Emb.ofFun θ hθs (fun t _ => (hθd t).ne') hΘmem
  let W : Interval.Emb standard.leftPart.oriented standard.leftPart.oriented :=
    Interval.Emb.ofFun w hws (fun t _ => (hwd t).ne') hPmem
  let eK : Interval.Emb K standard.leftPart.oriented :=
    Interval.Emb.incl (show (-1 : ℝ) ≤ K.lo by linarith) (show K.hi ≤ (1 / 3 : ℝ) by linarith)
  have hSp : eS.IsPreserving := fun p q h => show (eS p : ℝ) < eS q by
    rw [hS, hS]; exact hc (sub_lt_sub_right (Subtype.coe_lt_coe.2 h) _)
  let k : Interval.Emb L J := eS.comp e
  let e'' : Interval.Emb L standard.leftPart.oriented := W.comp e'
  -- the flip
  have e₁ : A.net.map eU u * A.net.map k y = A.net.map (Θ.comp k) y * A.net.map eU u :=
    (hu.isImplementer G.first_comp G.second_comp).extend A.isConformal
      (gap_shift_bounds hJlo) hJG (i := eU) (fun t => (hU t).trans (sub_eq_add_neg _ _)) hθs hθd
      (fun x => by
        show _ = G.shift ((x : ℝ) + -(1 / 3) + 1 / 3) - 1 / 3
        rw [G.commutator_eq, neg_add_cancel_right, sub_eq_add_neg])
      hθfix k (Θ.comp k) (fun _ => rfl) y
  -- the conversion
  have e₂ : A.net.map eA a * A.net.map (Θ.comp k) y =
      A.net.map (eS.comp e'') y * A.net.map eA a := by
    refine ha.extend A.isConformal (r := 0) (by rw [hJlo, add_zero]; exact hKlo)
      (by rw [add_zero]; exact hJK) (i := eA) (fun t => by rw [hA, add_zero]) hws hwd
      (fun x => by rw [add_zero, add_zero, hgw]) (fun x hx => hwfix x (by simpa using hx)) _ _
      (fun t => ?_) y
    show (eS (e'' t) : ℝ) = w (G.shift ((eS (e t) : ℝ) + 1 / 3) - 1 / 3)
    rw [hS, hS]
    exact (he t).symm
  -- the moved conversion, inside the left part
  have hK : A.net.map eK a ∈ unitary _ := map_mem_unitary _ eK (fun _ _ h => h) ha.1
  have e₃ : star (A.net.map eK a) * A.net.map e'' y = A.net.map e' y * star (A.net.map eK a) := by
    have h : A.net.map eK a * A.net.map e' y = A.net.map e'' y * A.net.map eK a :=
      ha.extend A.isConformal (r := 0) hLlo hLhi (i := eK) (fun t => (add_zero _).symm) hws hwd
        (fun x => by rw [add_zero, add_zero, hgw]) (fun x hx => hwfix x (by simpa using hx)) e' e''
        (fun _ => rfl) y
    calc star (A.net.map eK a) * A.net.map e'' y
        = star (A.net.map eK a) * (A.net.map e'' y * A.net.map eK a) * star (A.net.map eK a) := by
          simp only [mul_assoc, Unitary.mul_star_self_of_mem hK, mul_one]
      _ = A.net.map e' y * star (A.net.map eK a) := by
          rw [← h, ← mul_assoc, Unitary.star_mul_self_of_mem hK, one_mul]
  have hA₂' : A.net.map eA₂ a = A.net.map eS (A.net.map eK a) :=
    (A.net.map_map_eq eS eK eA₂ (fun t => (hS _).trans (hA₂ t).symm) a).symm
  refine A.net.map_injective eS ?_
  rw [A.net.map_mul eS hSp, A.net.map_mul eS hSp, hs, hA₂', ← A.net.map_star]
  have h₃ := congrArg (A.net.map eS) e₃
  rw [A.net.map_mul eS hSp, A.net.map_mul eS hSp, ← A.net.map_comp, ← A.net.map_comp] at h₃
  rw [← A.net.map_comp eS e, ← A.net.map_comp eS e', mul_assoc, e₁, ← mul_assoc,
    mul_assoc (A.net.map eS _), e₂, ← mul_assoc, h₃]
  simp only [mul_assoc]

/-- **The element of the swap intertwines the two collapses** of the composite of two identity
defects. -/
theorem swapElement_collapse (hc : IsGapCollapse c) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hJlo : J.lo = -1) (hJK : K.hi < J.hi) (hJG : G.gap.hi + -(1 / 3) < J.hi) (hKlo : -1 < K.lo)
    (hKhi : K.hi < 0) (ha : IsImplementer A.net g a) (hws : ContDiff ℝ ∞ w)
    (hwd : ∀ x, 0 < deriv w x) (hgw : ∀ x, (g x : ℝ) = w x)
    (hwfix : ∀ x : ℝ, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hwc : ∀ y ∈ Icc (-(5 / 3) : ℝ) 1, w (G.left (y + 1 / 3)) = c y)
    (hu : IsCommutatorImplementer A.net G.first G.second u)
    (hA₂ : ∀ t, (eA₂ t : ℝ) = c ((t : ℝ) - 2 / 3)) (hA : ∀ t, (eA t : ℝ) = t)
    (hU : ∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) (hS : ∀ t, (eS t : ℝ) = c ((t : ℝ) - 2 / 3))
    (hs : A.net.map eS s = star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u)
    {F : BicolouredNet A.net A.net}
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) (BicolouredNet.identity A.net) F}
    {cL cR : ℝ → ℝ} {hcL : IsGapCollapse cL} {hcR : IsGapCollapse cR}
    (hL : ∀ y, cL y = G.left (y + 1 / 3)) (hR : ∀ y, -cR (-y) = G.right (y - 1 / 3))
    {αL αR : NormalStarAlgHom (F.alg standard).alg (A.net.alg standard.oriented).alg}
    (hαL : IsCollapseHom φ hcL αL) (hαR : IsMirroredCollapseHom φ hcR αR)
    (i : Interval.Emb standard.leftPart.oriented standard.oriented) (hi : ∀ t, (i t : ℝ) = t)
    (x : (F.alg standard).Elements) :
    A.net.map i s * αR x = αL x * A.net.map i s := by
  have hsg : standard.sign = 1 := if_pos rfl
  have hsl : standard.leftPart.sign = 1 := if_pos rfl
  have hsr : standard.rightPart.sign = 1 := if_pos rfl
  have hcm := hc.1.strictMono
  obtain ⟨η, hη, hctr, -⟩ := hc.2
  have hc₁ : c (-(5 / 3)) = -1 := by rw [hctr _ (by linarith)]; norm_num
  have hLm : StrictMono G.left := strictMono_of_deriv_pos G.isLeftCollapse.2.1
  have hRm : StrictMono G.right := fun p q h => by
    have h' := strictMono_of_deriv_pos G.isRightCollapse.2.1 (neg_lt_neg h)
    simp only [neg_neg] at h'
    linarith
  have hLs : ContDiff ℝ ∞ G.left := G.isLeftCollapse.1
  have hRs : ContDiff ℝ ∞ G.right := by
    have h := (G.isRightCollapse.1.comp contDiff_neg).neg
    simpa [Function.comp_def] using h
  have hip : i.IsPreserving := fun p q h => show (i p : ℝ) < i q by
    rw [hi, hi]; exact Subtype.coe_lt_coe.2 h
  -- inside the left part
  have inside : ∀ {L : Interval} (e e' : Interval.Emb L standard.leftPart.oriented),
      (∀ t, w (G.shift (c ((e t : ℝ) - 2 / 3) + 1 / 3) - 1 / 3) = c (w (e' t : ℝ) - 2 / 3)) →
      ∀ y, A.net.map i s * A.net.map i (A.net.map e y) =
        A.net.map i (A.net.map e' y) * A.net.map i s := fun {L} e e' he y => by
    rw [← A.net.map_mul i hip, ← A.net.map_mul i hip,
      move_swapElement hcm hJlo hJK hJG hKlo hKhi ha hws hwd hgw hwfix hu hA₂ hA hU hS hs e e' he]
  -- the flip, seen from a point of the right collapse
  have hflip : ∀ t, 0 ≤ G.right t →
      G.shift (c (G.right t - 2 / 3) + 1 / 3) - 1 / 3 = G.left (t - 1 + 1 / 3) := fun t ht => by
    rw [hid _ (by linarith), show G.right t - 2 / 3 + 1 / 3 = G.right t - 1 / 3 by ring,
      G.shift_collapse, show t - 1 + 1 / 3 = t - 2 / 3 by ring, add_sub_cancel_right]
  refine Subtype.ext (Sector.comp_eq_of_generated
    (f₁ := φ.left standard)
    (f₂ := φ.right standard)
    (π := αR.rep) (π' := αL.rep) αR.isNormalMap_rep αL.isNormalMap_rep
    (fun y => map_star (φ.left standard).toStarAlgHom y)
    (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard)
    (A.net.map i s).1 (fun y => ?_) (fun y => ?_) x)
  · -- the first identity defect
    refine congrArg Subtype.val (?_ : A.net.map i s * αR (φ.left standard y) =
      αL (φ.left standard y) * A.net.map i s)
    refine (congrArg (A.net.map i s * ·) (hαR.2.1 y)).trans
      (Eq.trans ?_ (congrArg (· * A.net.map i s) (hαL.2.1 y)).symm)
    have he : ∀ t ∈ standard.leftPart.oriented.carrier,
        G.right (t - 1 / 3) ∈ standard.leftPart.oriented.carrier := fun t ht => by
      have h₁ := hRm.monotone (show (-(4 / 3) : ℝ) ≤ t - 1 / 3 by linarith [show (-1 : ℝ) ≤ t from ht.1])
      have h₂ := hRm.monotone (show t - 1 / 3 ≤ (2 / 3 : ℝ) by linarith [show t ≤ (1 / 3 : ℝ) from ht.2])
      rw [G.right_lo (-(4 / 3)) (by linarith [G.margin_pos])] at h₁
      rw [G.right_hi (2 / 3) (by linarith [G.margin_pos])] at h₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 / 3 : ℝ) by linarith⟩
    have he' : ∀ t ∈ standard.leftPart.oriented.carrier,
        G.left (t - 1 / 3) ∈ standard.leftPart.oriented.carrier := fun t ht => by
      have h₁ := hLm.monotone (show (-(4 / 3) : ℝ) ≤ t - 1 / 3 by linarith [show (-1 : ℝ) ≤ t from ht.1])
      have h₂ := hLm.monotone (show t - 1 / 3 ≤ (2 / 3 : ℝ) by linarith [show t ≤ (1 / 3 : ℝ) from ht.2])
      rw [G.left_lo (-(4 / 3)) (by linarith [G.margin_pos])] at h₁
      rw [G.left_hi (2 / 3) (by linarith [G.margin_pos])] at h₂
      exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 / 3 : ℝ) by linarith⟩
    let e : Interval.Emb standard.leftPart.oriented standard.leftPart.oriented :=
      Interval.Emb.ofFun (fun t => G.right (t - 1 / 3)) (hRs.comp (contDiff_id.sub contDiff_const))
        (fun t _ => ne_of_gt (by
          rw [deriv_comp_sub_const]
          have h := G.isRightCollapse.2.1 (-(t - 1 / 3))
          rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h
          exact h)) he
    let e' : Interval.Emb standard.leftPart.oriented standard.leftPart.oriented :=
      Interval.Emb.ofFun (fun t => G.left (t - 1 / 3)) (hLs.comp (contDiff_id.sub contDiff_const))
        (fun t _ => ne_of_gt (by
          rw [deriv_comp_sub_const]
          exact G.isLeftCollapse.2.1 _)) he'
    refine Eq.trans ?_ ((inside e e' (fun t => ?_) y).trans ?_)
    · refine congrArg (A.net.map i s * ·) ((A.net.map_map_eq i e _ (fun t => ?_) y).symm)
      show (i (e t) : ℝ) = standard.sign *
        (-cR (-(standard.leftPart.sign * (t : ℝ))))
      rw [hi, hR, hsg, hsl, one_mul, one_mul]
      rfl
    · show w (G.shift (c (G.right ((t : ℝ) - 1 / 3) - 2 / 3) + 1 / 3) - 1 / 3) =
        c (w (G.left ((t : ℝ) - 1 / 3)) - 2 / 3)
      have ht₁ : (-1 : ℝ) ≤ t := t.2.1
      have ht₂ : (t : ℝ) ≤ 1 / 3 := t.2.2
      rw [show G.left ((t : ℝ) - 1 / 3) = G.left ((t : ℝ) - 2 / 3 + 1 / 3) by ring_nf,
        hwc _ ⟨by linarith, by linarith⟩]
      rcases le_total 0 (t : ℝ) with h | h
      · have h' := hRm.monotone (show -(1 / 3) ≤ (t : ℝ) - 1 / 3 by linarith)
        rw [G.right_lo (-(1 / 3)) (by linarith [G.margin_pos]), neg_add_cancel] at h'
        rw [hflip _ h', hwc _ ⟨by linarith, by linarith⟩, hid ((t : ℝ) - 2 / 3) (by linarith)]
        ring_nf
      · rw [G.right_lo _ (by linarith [G.margin_pos]), sub_add_cancel]
        have h₁ : -1 ≤ c ((t : ℝ) - 2 / 3) := hc₁ ▸ hcm.monotone (by linarith)
        have h₂ : c ((t : ℝ) - 2 / 3) ≤ -(2 / 3) :=
          (hcm.monotone (show (t : ℝ) - 2 / 3 ≤ -(2 / 3) by linarith)).trans_eq (hid _ le_rfl)
        rw [G.shift_fixed _ (Or.inl (by linarith [G.margin_pos])), add_sub_cancel_right]
        have e₀ : G.left (c ((t : ℝ) - 2 / 3) - 2 / 3 + 1 / 3) = c ((t : ℝ) - 2 / 3) := by
          rw [G.left_lo _ (by linarith [G.margin_pos])]
          ring
        conv_lhs => rw [← e₀]
        exact hwc _ ⟨by linarith, by linarith⟩
    · refine congrArg (· * A.net.map i s) (A.net.map_map_eq i e' _ (fun t => ?_) y)
      show (i (e' t) : ℝ) =
        standard.sign * cL (standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ))
      rw [hi, hL, hsg, hsl, one_mul, one_mul, coe_unitGap]
      show G.left ((t : ℝ) - 1 / 3) = _
      ring_nf
  · -- the second identity defect
    refine congrArg Subtype.val (?_ : A.net.map i s * αR (φ.right standard y) =
      αL (φ.right standard y) * A.net.map i s)
    have hy₁ : (-(1 / 3) : ℝ) < 1 / 3 := by norm_num
    have hy₂ : (1 / 3 : ℝ) < 1 := by norm_num
    let L₁ : Interval := ⟨-(1 / 3), 1 / 3, hy₁⟩
    let L₂ : Interval := ⟨1 / 3, 1, hy₂⟩
    let k₁ : Interval.Emb L₁ standard.rightPart.oriented :=
      Interval.Emb.incl (le_refl (-(1 / 3) : ℝ)) (show (1 / 3 : ℝ) ≤ 1 from hy₂.le)
    let k₂ : Interval.Emb L₂ standard.rightPart.oriented :=
      Interval.Emb.incl (show (-(1 / 3) : ℝ) ≤ 1 / 3 from hy₁.le) (le_refl (1 : ℝ))
    let fR : Interval.Emb standard.rightPart.oriented standard.oriented :=
      standard.toOriented.comp (hcR.1.mirror.standardEmb.compBlack standard.rightUnit).toEmb
    let fL : Interval.Emb standard.rightPart.oriented standard.oriented :=
      (hcL.1.standardEmb.comp standard.rightIncl).oriented
    have hfR : ∀ t, (fR t : ℝ) = G.right ((t : ℝ) + 1 / 3) := fun t => by
      show standard.sign * (-cR (-(standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ)))) = _
      rw [hsg, hsr, hR, one_mul, one_mul, coe_unitGap]
      ring_nf
    have hfL : ∀ t, (fL t : ℝ) = G.left ((t : ℝ) + 1 / 3) := fun t => by
      show standard.sign * cL (standard.rightPart.sign * (t : ℝ)) = _
      rw [hsg, hsr, hL, one_mul, one_mul]
    have hfRp : fR.IsPreserving := fun p q h => show (fR p : ℝ) < fR q by
      rw [hfR, hfR]; exact hRm (add_lt_add_left (Subtype.coe_lt_coe.2 h) _)
    have hfLp : fL.IsPreserving := fun p q h => show (fL p : ℝ) < fL q by
      rw [hfL, hfL]; exact hLm (add_lt_add_left (Subtype.coe_lt_coe.2 h) _)
    refine (congrArg (A.net.map i s * ·) (hαR.2.2 y)).trans
      (Eq.trans ?_ (congrArg (· * A.net.map i s) (hαL.2.2 y)).symm)
    show A.net.map i s * A.net.map fR y = A.net.map fL y * A.net.map i s
    refine Subtype.ext (Sector.comp_eq_of_generated (f₁ := A.net.map k₁) (f₂ := A.net.map k₂)
      (π := (A.net.normalMapHom fR hfRp).rep) (π' := (A.net.normalMapHom fL hfLp).rep)
      (A.net.normalMapHom fR hfRp).isNormalMap_rep (A.net.normalMapHom fL hfLp).isNormalMap_rep
      (A.net.map_star k₁) (A.net.map_star k₂) (A.isConformal.strongAdditivity k₁ k₂ ?_)
      (A.net.map i s).1 (fun z => ?_) (fun z => ?_) y)
    · rw [show k₁.range = L₁.carrier from Interval.Emb.range_incl _ _,
        show k₂.range = L₂.carrier from Interval.Emb.range_incl _ _]
      exact Icc_union_Icc_eq_Icc hy₁.le hy₂.le
    · refine congrArg Subtype.val (?_ : A.net.map i s * A.net.map fR (A.net.map k₁ z) =
        A.net.map fL (A.net.map k₁ z) * A.net.map i s)
      have he : ∀ t ∈ L₁.carrier, G.right (t + 1 / 3) ∈ standard.leftPart.oriented.carrier :=
        fun t ht => by
          have h₁ := hRm.monotone (show (-(4 / 3) : ℝ) ≤ t + 1 / 3 by
            linarith [show (-(1 / 3) : ℝ) ≤ t from ht.1])
          have h₂ := hRm.monotone (show t + 1 / 3 ≤ (2 / 3 : ℝ) by
            linarith [show t ≤ (1 / 3 : ℝ) from ht.2])
          rw [G.right_lo (-(4 / 3)) (by linarith [G.margin_pos])] at h₁
          rw [G.right_hi (2 / 3) (by linarith [G.margin_pos])] at h₂
          exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 / 3 : ℝ) by linarith⟩
      have he' : ∀ t ∈ L₁.carrier, G.left (t + 1 / 3) ∈ standard.leftPart.oriented.carrier :=
        fun t ht => by
          have h₁ := hLm.monotone (show (-(4 / 3) : ℝ) ≤ t + 1 / 3 by
            linarith [show (-(1 / 3) : ℝ) ≤ t from ht.1])
          have h₂ := hLm.monotone (show t + 1 / 3 ≤ (2 / 3 : ℝ) by
            linarith [show t ≤ (1 / 3 : ℝ) from ht.2])
          rw [G.left_lo (-(4 / 3)) (by linarith [G.margin_pos])] at h₁
          rw [G.left_hi (2 / 3) (by linarith [G.margin_pos])] at h₂
          exact ⟨show (-1 : ℝ) ≤ _ by linarith, show _ ≤ (1 / 3 : ℝ) by linarith⟩
      let e : Interval.Emb L₁ standard.leftPart.oriented :=
        Interval.Emb.ofFun (fun t => G.right (t + 1 / 3)) (hRs.comp (contDiff_id.add contDiff_const))
          (fun t _ => ne_of_gt (by
            rw [deriv_comp_add_const]
            have h := G.isRightCollapse.2.1 (-(t + 1 / 3))
            rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h
            exact h)) he
      let e' : Interval.Emb L₁ standard.leftPart.oriented :=
        Interval.Emb.ofFun (fun t => G.left (t + 1 / 3)) (hLs.comp (contDiff_id.add contDiff_const))
          (fun t _ => ne_of_gt (by
            rw [deriv_comp_add_const]
            exact G.isLeftCollapse.2.1 _)) he'
      refine Eq.trans ?_ ((inside e e' (fun t => ?_) z).trans ?_)
      · rw [← A.net.map_comp, ← A.net.map_comp]
        refine congrArg (A.net.map i s * ·) (A.net.map_congr (fun t => ?_) z)
        exact (hfR (k₁ t)).trans (hi (e t)).symm
      · show w (G.shift (c (G.right ((t : ℝ) + 1 / 3) - 2 / 3) + 1 / 3) - 1 / 3) =
          c (w (G.left ((t : ℝ) + 1 / 3)) - 2 / 3)
        have ht₁ : (-(1 / 3) : ℝ) ≤ t := t.2.1
        have ht₂ : (t : ℝ) ≤ 1 / 3 := t.2.2
        have h' := hRm.monotone (show -(1 / 3) ≤ (t : ℝ) + 1 / 3 by linarith)
        rw [G.right_lo (-(1 / 3)) (by linarith [G.margin_pos]), neg_add_cancel] at h'
        rw [hflip _ h', hwc _ ⟨by linarith, by linarith⟩, hwc _ ⟨by linarith, by linarith⟩,
          hid (t : ℝ) (by linarith)]
        ring_nf
      · rw [← A.net.map_comp, ← A.net.map_comp]
        refine congrArg (· * A.net.map i s) (A.net.map_congr (fun t => ?_) z)
        exact (hi (e' t)).trans (hfL (k₁ t)).symm
    · refine congrArg Subtype.val (?_ : A.net.map i s * A.net.map fR (A.net.map k₂ z) =
        A.net.map fL (A.net.map k₂ z) * A.net.map i s)
      have hk : ∀ t, (fR (k₂ t) : ℝ) = t ∧ (fL (k₂ t) : ℝ) = t := fun t => by
        have ht₁ : (1 / 3 : ℝ) ≤ t := t.2.1
        rw [hfR, hfL]
        show G.right ((t : ℝ) + 1 / 3) = t ∧ G.left ((t : ℝ) + 1 / 3) = t
        rw [G.right_hi _ (by linarith [G.margin_pos]), G.left_hi _ (by linarith [G.margin_pos])]
        exact ⟨by ring, by ring⟩
      rw [← A.net.map_comp, ← A.net.map_comp,
        A.net.map_congr (f := fL.comp k₂) (g := fR.comp k₂)
          (fun t => (hk t).2.trans (hk t).1.symm) z]
      refine A.isConformal.locality i (fR.comp k₂) (disjoint_left.2 fun t h h' => ?_) s z
      have h₁ : t ∈ interior (Iic (1 / 3 : ℝ)) := interior_mono (by
        rintro _ ⟨p, rfl⟩
        show (i p : ℝ) ≤ 1 / 3
        rw [hi]
        exact p.2.2) h
      have h₂ : t ∈ interior (Ici (1 / 3 : ℝ)) := interior_mono (by
        rintro _ ⟨p, rfl⟩
        show (1 / 3 : ℝ) ≤ fR (k₂ p)
        rw [(hk p).1]
        exact p.2.1) h'
      rw [interior_Iic, mem_Iio] at h₁
      rw [interior_Ici, mem_Ioi] at h₂
      exact lt_asymm h₁ h₂

end FieldTheoryResults.ConformalNets

end
