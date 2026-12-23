/-
Concatenated lollipop combs are products, and so are their norms.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombLevel
import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopBasis
import Canon.Bridge.Proofs.GilmerMasbaum.ProbePolynomial

/-!
# The comb of a concatenation

The forks of a comb end on no strand, so those of a concatenation are the product of those of the
two combs, and the vector of a concatenation is that of the tensor product of the two morphisms.
The norm of a comb, the merges on the forks, is multiplicative and a unit of every subring with
`A` at a prime.

## Main definitions

* `Canon.BHMVPlanar.combNorm`, `Canon.BHMVPlanar.combWeight`.

## Main results

* `Canon.BHMVPlanar.mkQ_petalVector_tensorHom_eq`: the tensor of two comb morphisms is the
  concatenation;
* `Canon.BHMVPlanar.combWeight_append`, `Canon.BHMVPlanar.exists_unit_eq_combWeight`.
-/

noncomputable section

open Polynomial CategoryTheory
open Canon.TL (truncatedCG)
open Canon.PlanarMatching (petalSize)
open scoped Manifold

namespace Canon

namespace StrandShift

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A) {a s p a' s' p' : ℕ → ℕ}

/-- The forks past a step with no strand are a further factor. -/
theorem lollipopForkPath_add {n t : ℕ} (h : ∀ i < t, a (n + i) = a' i ∧ s (n + i) = s' i)
    (hp : ∀ i ≤ t, p (n + i) = p' i) :
    S.lollipopForkPath q a s p (n + t) =
      S.lollipopForkPath q a s p n * S.lollipopForkPath q a' s' p' t := by
  induction t with
  | zero => simp [lollipopForkPath]
  | succ t ih =>
    rw [← add_assoc, lollipopForkPath, lollipopForkPath,
      ih (fun i hi => h i (by omega)) fun i hi => hp i (by omega), (h t (by omega)).1,
      (h t (by omega)).2, hp t (by omega), add_assoc, hp (t + 1) le_rfl]
    simp only [mul_assoc]

/-- The merges past a step with no strand are a further factor. -/
theorem lollipopMergePath_add {n t : ℕ} (h : ∀ i < t, a (n + i) = a' i ∧ s (n + i) = s' i)
    (hp : ∀ i ≤ t, p (n + i) = p' i) :
    S.lollipopMergePath q a s p (n + t) =
      S.lollipopMergePath q a' s' p' t * S.lollipopMergePath q a s p n := by
  induction t with
  | zero => simp [lollipopMergePath]
  | succ t ih =>
    rw [← add_assoc, lollipopMergePath, lollipopMergePath,
      ih (fun i hi => h i (by omega)) fun i hi => hp i (by omega), (h t (by omega)).1,
      (h t (by omega)).2, hp t (by omega), add_assoc, hp (t + 1) le_rfl]
    simp only [mul_assoc]

end StrandShift

/-- A tensor product of morphisms from no points is their product as stable tangles. -/
theorem TL.stableOf_tensorHom_of_zero {K : Type*} [Field K] {δ : K} {n n' : ℕ}
    (f : TLCat.of δ 0 ⟶ TLCat.of δ n) (f' : TLCat.of δ 0 ⟶ TLCat.of δ n') :
    TL.stableOf (TL.tensorHom δ f f') = TL.stableOf f * TL.stableOf f' := by
  rw [show TL.tensorHom δ f f' = TL.tensorHom δ (𝟙 (TLCat.of δ 0)) f' ≫
      TL.tensorHom δ f (𝟙 (TLCat.of δ n')) by
    rw [TL.tensorHom_comp, Category.id_comp, Category.comp_id], ← TL.stableOf_mul]
  congr 1
  · rw [← TL.stableOf_padRight (k := n') rfl rfl f, TL.padRight_apply, TL.castHom_rfl]
  · exact TL.stableOf_id_zero_tensorHom f'

namespace BHMVPlanar

variable {g g' m : ℕ} {A : ℂˣ} {δ : ℂ}

/-- Vectors of petals with equal colours and equal stable tangles are equal. -/
theorem mkQ_petalVector_congr (hδ : δ ≠ 0) {a a' : Fin g → ℕ} (ha : a = a')
    {f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)} {f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a')}
    (hf : TL.stableOf f = TL.stableOf f') :
    (Submodule.mkQ _ (petalVector A δ a f) : bhmvStateSpace ℂ A [g]) =
      Submodule.mkQ _ (petalVector A δ a' f') := by
  subst ha
  rw [TL.stableOf_injective hδ hf]

/-- The merges of a comb on its forks. -/
def combNorm (A : ℂˣ) (hδ : δ ≠ 0) (x : LollipopPath (2 * m - 1) m g) : ℂ :=
  TL.closureTrace (TL.stableClose hδ 0
    ((TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g *
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g))

/-- The value on a comb of the pairing of the probe polynomial. -/
def combWeight (A : ℂˣ) (hδ : δ ≠ 0) (x : LollipopPath (2 * m - 1) m g) : ℂ :=
  (probePoly A m).eval δ ^ g *
    ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (x.1.1 j : ℕ)).asHom)⁻¹) * combNorm A hδ x)

variable (x : LollipopPath (2 * m - 1) m g) (y : LollipopPath (2 * m - 1) m g')

/-- The forks of a concatenation. -/
theorem lollipopForkPath_append :
    (TL.stableStrands δ).lollipopForkPath (A ^ 2) (x.append y).loops (x.append y).sticks
        (x.append y).colours (g + g') =
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g *
        (TL.stableStrands δ).lollipopForkPath (A ^ 2) y.loops y.sticks y.colours g' := by
  rw [StrandShift.lollipopForkPath_add (A ^ 2) _
    (fun i hi => ⟨x.loops_append_add y hi, x.sticks_append_add y hi⟩)
    fun i hi => x.colours_append_add y hi]
  congr 1
  have h := StrandShift.lollipopForkPath_add (A ^ 2) (TL.stableStrands δ) (n := 0) (t := g)
    (a := (x.append y).loops) (a' := x.loops) (s := (x.append y).sticks) (s' := x.sticks)
    (p := (x.append y).colours) (p' := x.colours)
    (fun i hi => by rw [zero_add]; exact ⟨x.loops_append_of_lt y hi, x.sticks_append_of_lt y hi⟩)
    fun i hi => by rw [zero_add]; exact x.colours_append_of_le y hi
  simpa [StrandShift.lollipopForkPath] using h

/-- The merges of a concatenation. -/
theorem lollipopMergePath_append :
    (TL.stableStrands δ).lollipopMergePath (A ^ 2) (x.append y).loops (x.append y).sticks
        (x.append y).colours (g + g') =
      (TL.stableStrands δ).lollipopMergePath (A ^ 2) y.loops y.sticks y.colours g' *
        (TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g := by
  rw [StrandShift.lollipopMergePath_add (A ^ 2) _
    (fun i hi => ⟨x.loops_append_add y hi, x.sticks_append_add y hi⟩)
    fun i hi => x.colours_append_add y hi]
  congr 1
  have h := StrandShift.lollipopMergePath_add (A ^ 2) (TL.stableStrands δ) (n := 0) (t := g)
    (a := (x.append y).loops) (a' := x.loops) (s := (x.append y).sticks) (s' := x.sticks)
    (p := (x.append y).colours) (p' := x.colours)
    (fun i hi => by rw [zero_add]; exact ⟨x.loops_append_of_lt y hi, x.sticks_append_of_lt y hi⟩)
    fun i hi => by rw [zero_add]; exact x.colours_append_of_le y hi
  simpa [StrandShift.lollipopMergePath] using h

variable (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
include hm hord hδ

/-- The morphism of a comb has the forks as its stable tangle. -/
theorem stableOf_stableClose_lollipopForkPath :
    TL.stableOf (TL.stableClose hδ0 (petalSize fun j => (x.1.1 j : ℕ))
        ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g)) =
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g := by
  obtain ⟨hδq, -, -, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have h := TL.lollipopForkPath_mem_stableHoms (a := x.loops) hδq x.colours_zero
    (fun t ht => x.truncatedCG_sticks (t := t) ht) (N := g)
    fun t ht => x.truncatedCG_colours (t := t) ht
  rw [x.colours_self, TL.sum_range_add_self_eq_petalSize _ x.loops_eq] at h
  obtain ⟨f, hf⟩ := h
  rw [← hf, TL.stableClose_stableOf]

/-- **The tensor product of two combs is their concatenation.** -/
theorem mkQ_petalVector_tensorHom_eq {a : Fin (g + g') → ℕ}
    (ha : a = Fin.append (fun j => (x.1.1 j : ℕ)) fun j => (y.1.1 j : ℕ))
    (h0 : 0 + 0 = 0)
    (hn : petalSize (fun j => (x.1.1 j : ℕ)) + petalSize (fun j => (y.1.1 j : ℕ)) = petalSize a) :
    (Submodule.mkQ _ (petalVector A δ a (TL.castHom h0 hn (TL.tensorHom δ
        (TL.stableClose hδ0 (petalSize fun j => (x.1.1 j : ℕ))
          ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g))
        (TL.stableClose hδ0 (petalSize fun j => (y.1.1 j : ℕ))
          ((TL.stableStrands δ).lollipopForkPath (A ^ 2) y.loops y.sticks y.colours g'))))) :
        bhmvStateSpace ℂ A [g + g']) =
      lollipopVector A hδ0 (x.append y) := by
  refine mkQ_petalVector_congr hδ0 (ha.trans (funext fun j => ?_)) ?_
  · induction j using Fin.addCases with
    | left j => simp [LollipopPath.append]
    | right j => simp [LollipopPath.append]
  rw [TL.stableOf_castHom, TL.stableOf_tensorHom_of_zero,
    stableOf_stableClose_lollipopForkPath x hm hord hδ,
    stableOf_stableClose_lollipopForkPath y hm hord hδ,
    stableOf_stableClose_lollipopForkPath (x.append y) hm hord hδ, lollipopForkPath_append]

variable {O : Subring ℂ}
  (hO : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ O ∧ (qInt (A ^ 2) d)⁻¹ ∈ O)
include hO

/-- The merges on the forks are the norm times the empty diagram, a unit. -/
theorem combNorm_spec :
    (TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g *
        (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g =
      combNorm A hδ0 x • 1 ∧
      combNorm A hδ0 x ≠ 0 ∧ combNorm A hδ0 x ∈ O ∧ (combNorm A hδ0 x)⁻¹ ∈ O := by
  obtain ⟨hδq, hq, -, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨c, hc, -, hc1⟩ := TL.exists_lollipopMergePath_mul_forkPath (a := x.loops) hO hδq hq
    (le_of_eq (by omega)) x.colours_zero x.colours_zero
    (fun t ht => x.truncatedCG_sticks (t := t) ht) (fun t ht => x.truncatedCG_sticks (t := t) ht)
    (N := g) (fun t ht => x.truncatedCG_colours (t := t) ht)
    fun t ht => x.truncatedCG_colours (t := t) ht
  rw [x.colours_self, StrandShift.projection_zero] at hc
  have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
    rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
  have hcc : combNorm A hδ0 x = c := by
    rw [combNorm, hc, map_smul, map_smul, h1, smul_eq_mul, mul_one]
  rw [hcc]
  exact ⟨hc, hc1 ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The norm is multiplicative. -/
theorem combNorm_append :
    combNorm A hδ0 (x.append y) = combNorm A hδ0 x * combNorm A hδ0 y := by
  have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
    rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
  have hprod : (TL.stableStrands δ).lollipopMergePath (A ^ 2) (x.append y).loops
      (x.append y).sticks (x.append y).colours (g + g') *
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) (x.append y).loops
        (x.append y).sticks (x.append y).colours (g + g') =
      (combNorm A hδ0 x * combNorm A hδ0 y) • 1 := by
    rw [lollipopForkPath_append, lollipopMergePath_append, mul_assoc,
      ← mul_assoc ((TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g),
      (combNorm_spec x hm hord hδ hδ0 hO).1, smul_mul_assoc, one_mul, mul_smul_comm,
      (combNorm_spec y hm hord hδ hδ0 hO).1, smul_smul]
  conv_lhs => rw [combNorm, hprod, map_smul, map_smul, h1, smul_eq_mul, mul_one]

/-- The weight is multiplicative. -/
theorem combWeight_append :
    combWeight A hδ0 (x.append y) = combWeight A hδ0 x * combWeight A hδ0 y := by
  rw [combWeight, combWeight, combWeight, combNorm_append x y hm hord hδ hδ0 hO,
    Fin.prod_univ_add, pow_add]
  have hl : ∀ j, ((x.append y).1.1 (Fin.castAdd g' j) : ℕ) = x.1.1 j := fun j =>
    congrArg Fin.val (Fin.append_left _ _ j)
  have hr : ∀ j, ((x.append y).1.1 (Fin.natAdd g j) : ℕ) = y.1.1 j := fun j =>
    congrArg Fin.val (Fin.append_right _ _ j)
  rw [Finset.prod_congr rfl fun j _ => congrArg
      (fun n => (TL.closureTrace (TL.jonesWenzl δ n).asHom)⁻¹) (hl j),
    Finset.prod_congr rfl fun j _ => congrArg
      (fun n => (TL.closureTrace (TL.jonesWenzl δ n).asHom)⁻¹) (hr j)]
  ring

omit hO hδ in
/-- At a prime the quantum integers below it are units of a subring with `A`. -/
theorem qInt_mem_of_mem [Fact (2 * m + 1).Prime] (hAO : (A : ℂ) ∈ O) {d : ℕ}
    (hd : d < 2 * m + 1) : qInt (A ^ 2) (d : ℤ) ∈ O ∧ (qInt (A ^ 2) (d : ℤ))⁻¹ ∈ O := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [qInt, qNat]
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 ((hord.pow (by omega) rfl).ne_one
    (show 1 < 2 * m + 1 by omega)).symm
  have hinv : ∀ x : O, IsUnit x → ((x : ℂ))⁻¹ ∈ O := fun x hx => by
    obtain ⟨u, rfl⟩ := hx
    rw [inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg (Subtype.val : O → ℂ) u.mul_inv :
      ((u : O) : ℂ) * (((u⁻¹ : Oˣ) : O) : ℂ) = 1)]
    exact SetLike.coe_mem _
  obtain ⟨z, hz, hzu⟩ := exists_eq_one_sub_mul_sub_inv hord hAO (2 * d)
  obtain ⟨w, hw, hwu⟩ := exists_eq_one_sub_mul_sub_inv hord hAO 2
  have hwu := hwu fun h => by have := Nat.le_of_dvd two_pos h; omega
  have hzu := hzu fun h => Nat.not_dvd_of_pos_of_lt hd0 hd
    ((Nat.coprime_two_right.2 ⟨m, rfl⟩).dvd_of_dvd_mul_left h)
  have hmul : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * qInt (A ^ 2) (d : ℤ) =
      (A : ℂ) ^ (2 * d) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * d) := by
    have h := sub_inv_mul_qNat (A ^ 2 : ℂˣ) d
    rw [← qInt_natCast] at h
    simp only [Units.val_pow_eq_pow_val, zpow_natCast, zpow_neg, ← pow_mul] at h
    simpa [inv_pow] using h
  rw [hw, hz, mul_assoc] at hmul
  have hw0 : (w : ℂ) ≠ 0 := fun h => hwu.ne_zero (Subtype.ext h)
  rw [show qInt (A ^ 2) (d : ℤ) = (w : ℂ)⁻¹ * z by
    rw [← mul_left_cancel₀ hne hmul, inv_mul_cancel_left₀ hw0], mul_inv, inv_inv]
  exact ⟨mul_mem (hinv w hwu) z.2, mul_mem w.2 (hinv z hzu)⟩

/-- **The weight is a unit times `h ^ (g (m - 1))`.** -/
theorem exists_unit_eq_combWeight [Fact (2 * m + 1).Prime] (hAO : (A : ℂ) ∈ O) :
    ∃ u : Oˣ, combWeight A hδ0 x = (1 - (A : ℂ) ^ 2) ^ (g * (m - 1)) * ((u : O) : ℂ) := by
  obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨v, hv⟩ := exists_unit_eq_eval_probePoly hord hAO
  obtain ⟨-, hn0, hnO, hnO'⟩ := combNorm_spec x hm hord hδ hδ0 hO
  have htr : ∀ j : Fin g, ∃ t : Oˣ,
      (TL.closureTrace (TL.jonesWenzl δ (x.1.1 j : ℕ)).asHom)⁻¹ = ((t : O) : ℂ) := fun j => by
    have hj := (x.1.1 j).isLt
    have h0 := TL.closureTrace_jonesWenzl_ne_zero hu (show (x.1.1 j : ℕ) < 2 * m - 1 + 1 by omega)
    have hval : TL.closureTrace (TL.jonesWenzl δ (x.1.1 j : ℕ)).asHom ∈ O ∧
        (TL.closureTrace (TL.jonesWenzl δ (x.1.1 j : ℕ)).asHom)⁻¹ ∈ O := by
      rw [TL.closureTrace_jonesWenzl _ fun k h1 h2 => (hu k h1 (by omega)).isUnit, hδ,
        show ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) = ((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ) by simp,
        chebyshevS_eval_neg_eq_qInt, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
      exact ⟨mul_mem (pow_mem (neg_mem (one_mem O)) _) (hO _ (by omega)).1,
        mul_mem (pow_mem (neg_mem (one_mem O)) _) (hO _ (by omega)).2⟩
    exact ⟨⟨⟨_, hval.2⟩, ⟨_, hval.1⟩, Subtype.ext (inv_mul_cancel₀ h0),
      Subtype.ext (mul_inv_cancel₀ h0)⟩, rfl⟩
  choose t ht using htr
  refine ⟨v ^ g * ((∏ j, t j) * ⟨⟨_, hnO⟩, ⟨_, hnO'⟩, Subtype.ext (mul_inv_cancel₀ hn0),
    Subtype.ext (inv_mul_cancel₀ hn0)⟩), ?_⟩
  rw [combWeight, show (probePoly A m).eval δ = (1 - (A : ℂ) ^ 2) ^ (m - 1) * ((v : O) : ℂ) from
    (congrArg (fun d => (probePoly A m).eval d) hδ).trans hv, Finset.prod_congr rfl fun j _ => ht j, mul_pow, ← pow_mul,
    mul_comm (m - 1) g]
  push_cast [Units.coe_prod]
  ring

end BHMVPlanar

end Canon

end
