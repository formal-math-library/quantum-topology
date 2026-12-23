import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelTwists
import Canon.Lyubashenko.Proofs.MappingClass.HandleTwists
import Canon.Surface.Wajnryb.Proofs.Relations.BandTwists
import Canon.Surface.Wajnryb.Proofs.Relations.ModelWords

/-!
# The two curves across a hole

Two closed curves of the standard surface cross a given hole, one on either side of the axis.  The
twists about the first curve across a hole, the rims and the ovals over the gaps, taken there and
back along the chain, carry one to the other.  So the twist about the lower curve is a conjugate of
the twist about the upper one.

## Main results

* `StatementNotions.DGGPR.thereBack_apply`: the chain there and back on the loops.
* `StatementNotions.DGGPR.isLeftDehnTwist_arcCurve_false`: the twist about the lower curve.
-/

open Set Surface.Wajnryb
open Canon.CharacterVariety.HandlebodyDensity
open Lyubashenko.MappingClass (HandleData)
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.DGGPR

section Words

variable {G H : Type*} [Group G] [Group H]

/-- Homomorphisms carry the products there and back. -/
theorem map_thereBack (f : G →* H) {T : HandleData G} {T' : HandleData H} (hd : f (T.d 1) = T'.d 1)
    {m : ℕ} (hb : ∀ j, 1 ≤ j → j ≤ m → f (T.b j) = T'.b j)
    (ha : ∀ j, 1 ≤ j → j < m → f (T.a j) = T'.a j) : f (T.thereBack m) = T'.thereBack m := by
  induction m with
  | zero => exact map_one f
  | succ m ih =>
    have ih := ih (fun j h h' => hb j h (by omega)) fun j h h' => ha j h (by omega)
    cases m with
    | zero => simp only [HandleData.thereBack, map_mul, hd, hb 1 le_rfl le_rfl]
    | succ m =>
      simp only [HandleData.thereBack, map_mul, ih, hb (m + 2) (by omega) le_rfl,
        ha (m + 1) (by omega) (by omega)]

variable {π : Type*} [Group π] {g k l : ℕ} {P : Tuple π} {a : ℕ → MulAut π}

/-- An automorphism that fixes the factors fixes their product. -/
theorem apply_prefixProd_eq {f : MulAut π} {x : ℕ → π} (h : ∀ i < l, f (x i) = x i) :
    f (prefixProd x l) = prefixProd x l := by
  induction l with
  | zero => exact map_one f
  | succ l ih =>
    rw [prefixProd_succ, map_mul, ih fun i hi => h i (hi.trans l.lt_succ_self), h l l.lt_succ_self]

variable (h : IsChainAction g P a)
include h

/-- The twist over a gap fixes the products of loops that go round both its holes. -/
theorem even_prefixProd (hk : k + 1 < l) (hl : l ≤ g) :
    a (2 * k + 2) (prefixProd P.x l) = prefixProd P.x l := by
  induction l, hk using Nat.le_induction with
  | base =>
    rw [prefixProd_succ, prefixProd_succ, map_mul, map_mul, apply_prefixProd_eq fun i hi => by
      rw [h.even_x k (by omega) i (by omega), if_neg (by omega), if_neg (by omega)],
      h.even_x k (by omega) k (by omega), if_pos rfl, h.even_x k (by omega) (k + 1) (by omega),
      if_neg (by omega), if_pos rfl]
    group
  | succ l hk ih =>
    rw [prefixProd_succ, map_mul, ih (by omega), h.even_x k (by omega) l (by omega),
      if_neg (by omega), if_neg (by omega)]

/-- **The chain there and back.** The loop across a hole on one side goes to a conjugate of the loop
across it on the other side; the loops round later holes stay. -/
theorem thereBack_apply {T : HandleData (MulAut π)}
    (hdx : ∀ l < g, T.d 1 (P.x l) = if l = 0 then (P.s 0)⁻¹ * P.x l else P.x l)
    (hds : ∀ l < g, T.d 1 (P.s l) = P.s l) (hb : ∀ k < g, T.b (k + 1) = a (2 * k + 1))
    (ha : ∀ k, k + 1 < g → T.a (k + 1) = a (2 * k + 2)) (hk : k < g) :
    T.thereBack (k + 1) (P.s k) =
        (P.x k)⁻¹ * (P.s k)⁻¹ * (prefixProd P.y k)⁻¹ * prefixProd P.x (k + 1) ∧
      ∀ l, k < l → l < g → T.thereBack (k + 1) (P.x l) = P.x l := by
  induction k with
  | zero =>
    have hd0 := hdx 0 hk
    rw [if_pos rfl] at hd0
    have hs0 := h.odd_s 0 hk 0 hk
    rw [if_pos rfl] at hs0
    have hb0 : T.b 1 = a (2 * 0 + 1) := hb 0 hk
    refine ⟨?_, fun l hl hlg => ?_⟩
    · simp only [HandleData.thereBack, MulAut.mul_apply, hb0, hs0, map_mul, map_inv, hds 0 hk, hd0,
        h.odd_x 0 hk 0 hk, prefixProd_succ, prefixProd_zero]
      group
    · have hdl := hdx l hlg
      rw [if_neg (by omega)] at hdl
      simp only [HandleData.thereBack, MulAut.mul_apply, hb0, h.odd_x 0 hk l hlg, hdl]
  | succ k ih =>
    obtain ⟨ihs, ihx⟩ := ih (by omega)
    have hb1 : T.b (k + 2) = a (2 * (k + 1) + 1) := hb (k + 1) hk
    have ha1 := ha k hk
    have hs := h.odd_s (k + 1) hk (k + 1) hk
    rw [if_pos rfl] at hs
    have hx := h.even_x k (by omega) (k + 1) hk
    rw [if_neg (by omega), if_pos rfl] at hx
    have hx' := h.even_x k (by omega) k (by omega)
    rw [if_pos rfl] at hx'
    have hy : a (2 * k + 2) (prefixProd P.y k) = prefixProd P.y k :=
      apply_prefixProd_eq fun i hi => by
        rw [Tuple.y, map_mul, map_mul, map_inv, h.even_s k (by omega) i (by omega),
          h.even_x k (by omega) i (by omega), if_neg (by omega), if_neg (by omega)]
    have hy' : a (2 * (k + 1) + 1) (prefixProd P.y (k + 1)) = prefixProd P.y (k + 1) :=
      apply_prefixProd_eq fun i hi => by
        rw [Tuple.y, map_mul, map_mul, map_inv, h.odd_s (k + 1) hk i (by omega), if_neg (by omega),
          h.odd_x (k + 1) hk i (by omega)]
    have hp : a (2 * (k + 1) + 1) (prefixProd P.x (k + 2)) = prefixProd P.x (k + 2) :=
      apply_prefixProd_eq fun i hi => h.odd_x (k + 1) hk i (by omega)
    have hthere : (T.a (k + 1) * T.thereBack (k + 1) * T.a (k + 1)) (P.s (k + 1) * P.x (k + 1)) =
        (P.s (k + 1))⁻¹ * (prefixProd P.y (k + 1))⁻¹ * prefixProd P.x (k + 2) := by
      have e : a (2 * k + 2) (P.s (k + 1) * P.x (k + 1)) = P.s k * P.x (k + 1) := by
        rw [map_mul, h.even_s k (by omega) (k + 1) hk, hx]
        group
      have e' : T.thereBack (k + 1) (P.s k * P.x (k + 1)) =
          (P.x k)⁻¹ * (P.s k)⁻¹ * (prefixProd P.y k)⁻¹ * prefixProd P.x (k + 2) := by
        rw [map_mul, ihs, ihx (k + 1) k.lt_succ_self hk, prefixProd_succ _ (k + 1), mul_assoc]
      rw [MulAut.mul_apply, MulAut.mul_apply, ha1, e, e', map_mul, map_mul, map_mul, map_inv,
        map_inv, map_inv, hx', hy, h.even_s k (by omega) k (by omega),
        even_prefixProd h (k + 1).lt_succ_self hk, prefixProd_succ P.y, Tuple.y]
      group
    refine ⟨?_, fun l hl hlg => ?_⟩
    · rw [HandleData.thereBack, MulAut.mul_apply, MulAut.mul_apply, hb1, hs, hthere, map_mul,
        map_mul, map_inv, map_inv, hs, hy', hp]
      group
    · have hxl := h.even_x k (by omega) l hlg
      rw [if_neg (by omega), if_neg (by omega)] at hxl
      simp only [HandleData.thereBack, MulAut.mul_apply, hb1, ha1, h.odd_x (k + 1) hk l hlg, hxl,
        ihx l (by omega) hlg]

end Words

open Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction

variable {g k : ℕ}

/-- The twist about the curve across the first hole multiplies the first loop by the loop across
and fixes the others. -/
theorem exists_arcPair (hg : 0 < g) :
    ∃ q : pairGroup g,
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (arcCurve g true hg).range
        (pairClass g q) ∧
      (∀ l < g, pairAut g q ((loops g).x l) =
        if l = 0 then ((loops g).s 0)⁻¹ * (loops g).x l else (loops g).x l) ∧
      ∀ l < g, pairAut g q ((loops g).s l) = (loops g).s l := by
  obtain ⟨F, a, hT, hF, hx, hs⟩ := exists_arcTwist hg
  refine ⟨⟨(F, _), hF.conj_mul ((loops g).s 0)⁻¹⟩, hT, fun l hl => ?_, fun l hl => ?_⟩
  · change ((loops g).s 0)⁻¹ * a ((loops g).x l) * ((loops g).s 0)⁻¹⁻¹ = _
    rw [hx l hl]
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [if_neg (lt_irrefl 0), if_pos le_rfl, if_pos rfl]
      group
    · rw [if_pos h0, if_pos h0.le, if_neg h0.ne']
      group
  · change ((loops g).s 0)⁻¹ * a ((loops g).s l) * ((loops g).s 0)⁻¹⁻¹ = _
    rw [hs l hl]
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
      group
    · rw [if_pos h0, if_pos h0]
      group

/-- The loop across a hole is not trivial. -/
theorem loops_s_ne_one (hk : k < g) : (loops g).s k ≠ 1 := fun h => by
  obtain ⟨f, hf⟩ := exists_commHom (g := g) (fun _ => 1) fun _ => Multiplicative.ofAdd (1 : ℤ)
  have h1 := (hf k hk).2
  rw [h, map_one] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

/-- The loop across a hole from the lower to the upper sheet, on either side of the axis. -/
theorem crossing_eq (hk : k ≤ g) :
    crossing g (true, false) (true, true) k = (loops g).s k ∧
      crossing g (false, false) (false, true) k = prefixProd (loops g).y k * (loops g).s k *
        (prefixProd (loops g).x k)⁻¹ := by
  have hinv : ∀ q q', crossing g q q' k = (crossing g q' q k)⁻¹ := fun q q' => by
    rw [eq_inv_iff_mul_eq_one, crossing_mul]
    exact switch_self _
  refine ⟨hinv _ _, ?_⟩
  rw [show prefixProd (loops g).x k = (crossing g (true, true) (false, true) k)⁻¹ from
      prefixProd_upperLoop k,
    show prefixProd (loops g).y k = (crossing g (true, false) (false, false) k)⁻¹ from
      prefixProd_lowerLoop hk,
    show (loops g).s k = (crossing g (true, true) (true, false) k)⁻¹ from rfl, inv_inv, ← hinv,
    ← hinv, crossing_mul, crossing_mul]

/-- **The twist about the lower curve across a hole** is the conjugate of the twist about the upper
one by the product of the twists there and back along the chain. -/
theorem isLeftDehnTwist_arcCurve_false (hg : 2 ≤ g)
    {T : HandleData (_root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)))}
    (hd : ∀ j (hj : j < g), _root_.Surface.IsLeftDehnTwist (leftOrientation g)
      (arcCurve g true hj).range (T.d (j + 1)))
    (hb : ∀ j < g, _root_.Surface.IsLeftDehnTwist (leftOrientation g) (rimCircle g j)
      (T.b (j + 1)))
    (ha : ∀ j, j + 1 < g → _root_.Surface.IsLeftDehnTwist (leftOrientation g) (gapOval g (j + 1))
      (T.a (j + 1))) (hk : k < g) :
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) (arcCurve g false hk).range
      (T.thereBack (k + 1) * T.d (k + 1) * (T.thereBack (k + 1))⁻¹) := by
  obtain ⟨D⟩ := exists_twistPairs hg
  obtain ⟨q, hq, hqx, hqs⟩ := exists_arcPair (g := g) (by omega)
  let Q : HandleData (pairGroup g) :=
    ⟨fun _ => q, fun j => D.pair (2 * (j - 1) + 1), 1, fun j => D.pair (2 * j), 1, 1, 1, 1⟩
  let A : HandleData (MulAut (LoopGroup g)) :=
    ⟨fun _ => pairAut g q, fun j => pairAut g (D.pair (2 * (j - 1) + 1)), 1,
      fun j => pairAut g (D.pair (2 * j)), 1, 1, 1, 1⟩
  have hA : pairAut g (Q.thereBack (k + 1)) = A.thereBack (k + 1) :=
    map_thereBack _ rfl (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hT : pairClass g (Q.thereBack (k + 1)) = T.thereBack (k + 1) := by
    refine map_thereBack _ (hq.eq (Sg := closedOriented g) (hd 0 (by omega)))
      (fun j h1 h2 => ?_) fun j h1 h2 => ?_
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h := D.isLeftDehnTwist (2 * j + 1) (by omega)
      rw [stdCurve_odd] at h
      exact h.eq (Sg := closedOriented g) (hb j (by omega))
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h := D.isLeftDehnTwist (2 * (j + 1)) (by omega)
      rw [stdCurve_even g (by omega)] at h
      exact h.eq (Sg := closedOriented g) (ha j (by omega))
  have hact := (thereBack_apply D.isChainAction (T := A) hqx hqs (fun _ _ => rfl)
    (fun _ _ => rfl) hk).1
  rw [← hT]
  refine ((hd k hk).conj (Q.thereBack (k + 1)).1.1).of_isotopic
    (_root_.Surface.isotopic_image_of_induces (leftOrientation g) (Q.thereBack (k + 1)).2
      (arcCurve g true hk) (arcCurve g false hk) (loopRepresents_arcCurve hk true)
      (loopRepresents_arcCurve hk false) (.inr ?_) ?_)
  · show IsConj (pairAut g (Q.thereBack (k + 1)) _) _
    rw [(crossing_eq hk.le).1, (crossing_eq hk.le).2, hA, hact]
    refine isConj_iff.2 ⟨prefixProd (loops g).x (k + 1), ?_⟩
    rw [prefixProd_succ]
    group
  · rw [(crossing_eq hk.le).1]
    exact loops_s_ne_one hk

end StatementNotions.DGGPR

end
