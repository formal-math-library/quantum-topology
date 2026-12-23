/-
Lollipops with legs: counting, pairing and a lollipop against a box lollipop.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopCount

/-!
# Lollipop combs with legs

A banded point of even colour `c` is a single bundle, a leg.  The colourings of `g` loops below `m`
with their sticks, followed by legs of given colours along a path from `0` to `0`, count the space
of a surface with such points: summed over a loop for every leg and the even colours at most twice
it, they are the coloured paths of `g + n` petals.  Over a subring with the quantum integers below
the order and their inverses they have dual pairs of morphisms fixed by the idempotents of the
petals and of the legs, and a lollipop against a box lollipop is zero unless they agree.

## Main definitions

* `Canon.BHMVPlanar.LegPath k m g c`

## Main results

* `Canon.BHMVPlanar.sum_card_legPath`
* `Canon.BHMVPlanar.exists_lollipopFork`, `Canon.BHMVPlanar.lollipop_comp_petalBand_comp_eq_zero`,
  `Canon.BHMVPlanar.exists_lollipop_comp_petalBand_comp_self`
* `Canon.BHMVPlanar.exists_legPairs`
-/

noncomputable section

open CategoryTheory Finset Polynomial
open Canon.TL (truncatedCG colourPaths)
open Canon.PlanarMatching (petalSize bundleSize sum_range_eq_bundleSize)

namespace Canon.BHMVPlanar

/-- The colourings below `m` of `g` loops, with sticks admissible at the loops and a path at level
`k` from `0` to `0` through the sticks and then through legs of colours `c`. -/
abbrev LegPath (k m g : ℕ) {n : ℕ} (c : Fin n → ℕ) : Type :=
  {x : (Fin g → Fin m) × (Fin g → Fin (k + 1)) × (Fin (g + n + 1) → Fin (k + 1)) //
    (∀ j, truncatedCG k (x.1 j) (x.1 j) (x.2.1 j) = 1) ∧
      x.2.2 ∈ colourPaths k (Fin.append (fun j => (x.2.1 j : ℕ)) c) 0}

namespace LegPath

variable {k m g n : ℕ} {c : Fin n → ℕ}

/-- The colours of the loops, continued by zeros. -/
def loops (x : LegPath k m g c) (t : ℕ) : ℕ :=
  if h : t < g then (x.1.1 ⟨t, h⟩ : ℕ) else 0

/-- The colours of the sticks, continued by zeros. -/
def sticks (x : LegPath k m g c) (t : ℕ) : ℕ :=
  if h : t < g then (x.1.2.1 ⟨t, h⟩ : ℕ) else 0

/-- The colours along the path, continued by zeros. -/
def colours (x : LegPath k m g c) (t : ℕ) : ℕ :=
  if h : t < g + n + 1 then (x.1.2.2 ⟨t, h⟩ : ℕ) else 0

/-- The colours of the legs, continued by zeros. -/
def legs (c : Fin n → ℕ) (t : ℕ) : ℕ :=
  if h : t < n then c ⟨t, h⟩ else 0

theorem legs_eq (c : Fin n → ℕ) (i : Fin n) : legs c i = c i := by
  rw [legs, dif_pos i.isLt]

theorem loops_eq (x : LegPath k m g c) (j : Fin g) : x.loops j = x.1.1 j := by
  rw [loops, dif_pos j.isLt]

theorem colours_zero (x : LegPath k m g c) : x.colours 0 = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2.2).2.1

theorem colours_last (x : LegPath k m g c) : x.colours (g + n) = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2.2).2.2.1

theorem truncatedCG_sticks (x : LegPath k m g c) {t : ℕ} (ht : t < g) :
    truncatedCG k (x.loops t) (x.loops t) (x.sticks t) = 1 := by
  rw [loops, dif_pos ht, sticks, dif_pos ht]
  exact x.2.1 ⟨t, ht⟩

theorem truncatedCG_colours (x : LegPath k m g c) {t : ℕ} (ht : t < g) :
    truncatedCG k (x.colours t) (x.sticks t) (x.colours (t + 1)) = 1 := by
  have h := (mem_filter.1 x.2.2).2.2.2 (Fin.castAdd n ⟨t, ht⟩)
  rw [Fin.append_left] at h
  rw [colours, dif_pos (by omega), sticks, dif_pos ht, colours, dif_pos (by omega)]
  exact h

theorem truncatedCG_legs (x : LegPath k m g c) {t : ℕ} (ht : t < n) :
    truncatedCG k (x.colours (g + t)) (legs c t) (x.colours (g + (t + 1))) = 1 := by
  have h := (mem_filter.1 x.2.2).2.2.2 (Fin.natAdd g ⟨t, ht⟩)
  rw [Fin.append_right] at h
  rw [colours, dif_pos (by omega), legs, dif_pos ht, colours, dif_pos (by omega)]
  exact h

/-- Combs with the same loops, sticks and path are equal. -/
theorem ext_of_eq {x y : LegPath k m g c} (ha : ∀ j, x.1.1 j = y.1.1 j)
    (hs : ∀ t < g, x.sticks t = y.sticks t) (hp : ∀ t ≤ g + n, x.colours t = y.colours t) :
    x = y := by
  refine Subtype.ext (Prod.ext (funext ha) (Prod.ext (funext fun j => Fin.ext ?_)
    (funext fun t => Fin.ext ?_)))
  · simpa [sticks, j.isLt] using hs j j.isLt
  · simpa [colours, t.isLt] using hp t (Nat.le_of_lt_succ t.isLt)

end LegPath

/-- A loop below half the level takes the even sticks at most twice its colour. -/
theorem truncatedCG_self_eq_one_iff {k m e c : ℕ} (hk : 2 * m ≤ k + 1) (he : e < m) :
    truncatedCG k e e c = 1 ↔ Even c ∧ c ≤ 2 * e := by
  rw [Nat.even_iff, truncatedCG]
  split_ifs with h
  · exact iff_of_true rfl ⟨by omega, by omega⟩
  · exact iff_of_false (by simp) fun h' => h ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Summed over a loop for every leg and the colours of the legs, the combs with legs are as many
as the coloured paths of all the loops. -/
theorem sum_card_legPath {k m g n : ℕ} (hk : 2 * m ≤ k + 1) :
    ∑ e : Fin n → Fin m, ∑ c ∈ univ.filter (fun c : Fin n → Fin (k + 1) =>
        ∀ i, Even (c i : ℕ) ∧ (c i : ℕ) ≤ 2 * (e i : ℕ)),
      Fintype.card (LegPath k m g fun i => (c i : ℕ)) =
        Fintype.card (ColouredPath k m (g + n)) := by
  classical
  rw [← card_lollipopPath (by omega : m ≤ k + 1)]
  let I : (Fin n → Fin m) → Type := fun e => {c : Fin n → Fin (k + 1) //
    ∀ i, Even (c i : ℕ) ∧ (c i : ℕ) ≤ 2 * (e i : ℕ)}
  trans Fintype.card (Σ e, Σ c : I e, LegPath k m g fun i => (c.1 i : ℕ))
  · rw [Fintype.card_sigma]
    refine Fintype.sum_congr _ _ fun e => ?_
    rw [Fintype.card_sigma]
    exact (sum_subtype _ (fun c => by simp) fun c : Fin n → Fin (k + 1) =>
      Fintype.card (LegPath k m g fun i => (c i : ℕ)))
  have happ : ∀ (s : Fin g → Fin (k + 1)) (c : Fin n → Fin (k + 1)),
      (fun j => ((Fin.append s c j : Fin (k + 1)) : ℕ)) =
        Fin.append (fun j => (s j : ℕ)) fun i => (c i : ℕ) := fun s c => by
    funext j
    induction j using Fin.addCases <;> simp
  let F : (Σ e, Σ c : I e, LegPath k m g fun i => (c.1 i : ℕ)) → LollipopPath k m (g + n) :=
    fun y => ⟨(Fin.append y.2.2.1.1 y.1, Fin.append y.2.2.1.2.1 y.2.1.1, y.2.2.1.2.2), fun j => by
      induction j using Fin.addCases with
      | left j => simpa using y.2.2.2.1 j
      | right i => simpa using (truncatedCG_self_eq_one_iff hk (y.1 i).isLt).2 (y.2.1.2 i),
      by simpa only [happ] using y.2.2.2.2⟩
  refine Fintype.card_of_bijective (f := F) ⟨?_, fun z => ?_⟩
  · rintro ⟨e, ⟨c, hc⟩, ⟨⟨a, s, p⟩, hp⟩⟩ ⟨e', ⟨c', hc'⟩, ⟨⟨a', s', p'⟩, hp'⟩⟩ h
    obtain ⟨ha, hs, rfl⟩ : Fin.append a e = Fin.append a' e' ∧
        Fin.append s c = Fin.append s' c' ∧ p = p' := by
      simpa [F, Subtype.ext_iff, Prod.ext_iff] using h
    obtain rfl : a = a' := funext fun j => by simpa using congrFun ha (Fin.castAdd n j)
    obtain rfl : e = e' := funext fun i => by simpa using congrFun ha (Fin.natAdd g i)
    obtain rfl : s = s' := funext fun j => by simpa using congrFun hs (Fin.castAdd n j)
    obtain rfl : c = c' := funext fun i => by simpa using congrFun hs (Fin.natAdd g i)
    rfl
  · obtain ⟨⟨a, s, p⟩, ha, hp⟩ := z
    refine ⟨⟨fun i => a (Fin.natAdd g i), ⟨fun i => s (Fin.natAdd g i), fun i =>
        (truncatedCG_self_eq_one_iff hk (Fin.isLt _)).1 (ha (Fin.natAdd g i))⟩,
      ⟨(fun j => a (Fin.castAdd n j), fun j => s (Fin.castAdd n j), p),
        fun j => ha (Fin.castAdd n j), ?_⟩⟩, ?_⟩
    · rw [← happ, Fin.append_castAdd_natAdd]
      exact hp
    · exact Subtype.ext (Prod.ext Fin.append_castAdd_natAdd
        (Prod.ext Fin.append_castAdd_natAdd rfl))

variable {g n m : ℕ} {A : ℂˣ} {R : Subring ℂ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- The quantum integers, the loop values and the Gram determinants up to the level are not zero. -/
theorem qInt_chebyshevS_gramMatrix_ne_zero :
    δ = -qInt (A ^ 2) 2 ∧
      (∀ d : ℕ, 0 < d → d < 2 * m - 1 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0) ∧
      (∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0) ∧
      ∀ i ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ i).det := by
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  refine ⟨hδ.trans (neg_qInt_sq_two A), fun d h1 h2 =>
    qInt_ne_zero_of_isPrimitiveRoot_sq (m := 2 * m + 1) (by push_cast; rwa [← pow_mul]) h1
      (by omega), fun j _ hj => ?_,
    fun i hi => hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)⟩
  rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by rw [hδ]; simp [inv_pow]; ring]
  exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq (by push_cast; rwa [neg_sq, ← pow_mul])
    (by omega : j + 1 < 2 * m + 1)

/-- A lollipop against a box lollipop is zero unless the loops and the sticks agree. -/
theorem lollipop_comp_petalBand_comp_eq_zero {e e' c c' : ℕ} (he : e < m)
    (he' : e' < m) (hc : Even c ∧ c ≤ 2 * e) (hc' : Even c' ∧ c' ≤ 2 * e')
    (F : TLCat.of δ c ⟶ TLCat.of δ (petalSize ![e]))
    (G : TLCat.of δ (petalSize ![e']) ⟶ TLCat.of δ c') (hne : e ≠ e' ∨ c ≠ c') :
    (TL.jonesWenzl δ c).asHom ≫ F ≫ TL.petalIdem δ ![e] ≫ TL.petalBand δ ![e] ![e'] ≫
      TL.petalIdem δ ![e'] ≫ G ≫ (TL.jonesWenzl δ c').asHom = 0 := by
  obtain ⟨-, -, hu, hG⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  by_cases h : e = e'
  · have := TL.jonesWenzl_comp_comp_eq_zero (N := 2 * m - 1 + 1) hu (by omega) (by omega)
      (hne.resolve_left (not_not.2 h))
      (F ≫ TL.petalIdem δ ![e] ≫ TL.petalBand δ ![e] ![e'] ≫ TL.petalIdem δ ![e'] ≫ G)
    simpa only [Category.assoc] using this
  · rw [reassoc_of% (TL.petalIdem_comp_petalBand_comp hu (a := ![e]) (b := ![e'])
      (fun _ => by simp; omega) (fun _ => by simp; omega) hG), dif_neg fun e₀ => h ?_]
    · simp
    · simpa using congrFun e₀ 0

variable (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
  (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R)
include hA hA' hR

/-- The subring holds the loop value, the quantum integers below the order with their inverses and
the inverse traces of the idempotents below `m`. -/
theorem mem_and_closureTrace_jonesWenzl_mem :
    δ ∈ R ∧ (∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R) ∧
      ∀ a : ℕ, a < m → TL.closureTrace (TL.jonesWenzl δ a).asHom ≠ 0 ∧
        TL.closureTrace (TL.jonesWenzl δ a).asHom ∈ R ∧
          (TL.closureTrace (TL.jonesWenzl δ a).asHom)⁻¹ ∈ R := by
  obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hQ : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R :=
    fun d hd => qInt_mem_of_sub_inv_mem hA hA' hord hm hR hd
  refine ⟨hδ ▸ neg_mem (add_mem (pow_mem hA _) (pow_mem hA' _)), hQ, fun a ha =>
    ⟨TL.closureTrace_jonesWenzl_ne_zero hu (by omega), ?_⟩⟩
  rw [TL.closureTrace_jonesWenzl a fun k h1 h2 => (hu k h1 (by omega)).isUnit, hδ,
    show ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) = ((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ) by simp,
    chebyshevS_eval_neg_eq_qInt, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  exact ⟨mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).1,
    mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).2⟩

/-- The fork and the merge of a stick on a loop, as integral morphisms; the idempotent of the
petal fixes the fork. -/
theorem exists_lollipopFork (hδ0 : δ ≠ 0) {e c : ℕ} (he : e < m) (hc : Even c ∧ c ≤ 2 * e) :
    ∃ F ∈ TL.integralHoms R δ c (petalSize ![e]), ∃ G ∈ TL.integralHoms R δ (petalSize ![e]) c,
      TL.stableOf F = (TL.stableStrands δ).forkOf (A ^ 2) e e c ∧
      TL.stableOf G = (TL.stableStrands δ).mergeOf (A ^ 2) e e c ∧
      F ≫ TL.petalIdem δ ![e] = F := by
  obtain ⟨hδq, hq, -, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨hδR, hQ, -⟩ := mem_and_closureTrace_jonesWenzl_mem hm hord hδ hA hA' hR
  obtain ⟨x, y, z, ha, hb, hd, hl⟩ := TL.exists_vertex
    ((truncatedCG_self_eq_one_iff (k := 2 * m - 1) (by omega) he).2 hc)
  have hpe : e + e = petalSize ![e] := by simp [petalSize]
  obtain ⟨F, hF, eF⟩ := TL.exists_integralHoms_stableOf_eq rfl hpe
    (TL.fork_mem_stableIntegralHoms hδR hQ ha hb hd (by omega) (by omega) (by omega))
  obtain ⟨G, hG, eG⟩ := TL.exists_integralHoms_stableOf_eq hpe rfl
    (TL.merge_mem_stableIntegralHoms hδR hQ ha hb hd (by omega) (by omega) (by omega))
  refine ⟨F, hF, G, hG, by rw [eF, StrandShift.forkOf_eq _ _ ha hb hd],
    by rw [eG, StrandShift.mergeOf_eq _ _ ha hb hd], TL.stableOf_injective hδ0 ?_⟩
  rw [← TL.stableOf_mul, eF]
  refine TL.stableOf_petalIdem_mul (b := fun _ => e) hδq ![e]
    (fun j => by fin_cases j; exact ⟨rfl, rfl⟩) _ fun t ht => ?_
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · rw [sum_range_zero, StrandShift.sh_zero]
    exact (TL.stableStrands δ).projection_mul_fork hδq hq ha (by omega)
  · rw [sum_range_one]
    exact (TL.stableStrands δ).sh_projection_mul_fork hδq hq ha hb (by omega)

/-- A lollipop against the box lollipop of the same colours is a unit of the subring times the
idempotent of the stick. -/
theorem exists_lollipop_comp_petalBand_comp_self (hδ0 : δ ≠ 0) {e c : ℕ} (he : e < m)
    (hc : Even c ∧ c ≤ 2 * e) {F : TLCat.of δ c ⟶ TLCat.of δ (petalSize ![e])}
    (hF : TL.stableOf F = (TL.stableStrands δ).forkOf (A ^ 2) e e c)
    {G : TLCat.of δ (petalSize ![e]) ⟶ TLCat.of δ c}
    (hG : TL.stableOf G = (TL.stableStrands δ).mergeOf (A ^ 2) e e c) :
    ∃ s : ℂ, s ≠ 0 ∧ s ∈ R ∧ s⁻¹ ∈ R ∧
      (TL.jonesWenzl δ c).asHom ≫ F ≫ TL.petalIdem δ ![e] ≫ TL.petalBand δ ![e] ![e] ≫
        TL.petalIdem δ ![e] ≫ G ≫ (TL.jonesWenzl δ c).asHom =
          s • (TL.jonesWenzl δ c).asHom := by
  obtain ⟨hδq, hq, hu, hdet⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨-, hQ, htr⟩ := mem_and_closureTrace_jonesWenzl_mem hm hord hδ hA hA' hR
  obtain ⟨F', -, -, -, eF, -, hfix⟩ := exists_lollipopFork hm hord hδ hA hA' hR hδ0 he hc
  rw [← hF] at eF
  rw [TL.stableOf_injective hδ0 eF] at hfix
  have h1 := (truncatedCG_self_eq_one_iff (k := 2 * m - 1) (by omega) he).2 hc
  obtain ⟨v, hv, -, hv1⟩ := TL.exists_mergeOf_mul_forkOf hQ hδq hq (by omega) h1 h1
  obtain ⟨v0, vR, vR'⟩ := hv1 rfl
  obtain ⟨t0, tR, tR'⟩ := htr e he
  refine ⟨(TL.closureTrace (TL.jonesWenzl δ e).asHom)⁻¹ * v, mul_ne_zero (inv_ne_zero t0) v0,
    mul_mem tR' vR, by rw [mul_inv, inv_inv]; exact mul_mem tR vR', TL.stableOf_injective hδ0 ?_⟩
  rw [reassoc_of% (TL.petalIdem_comp_petalBand_comp hu (a := ![e]) (b := ![e])
      (fun _ => by simp; omega) (fun _ => by simp; omega) hdet), dif_pos trivial]
  simp only [eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul,
    Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [reassoc_of% hfix, ← TL.stableOf_mul, ← TL.stableOf_mul, ← TL.stableOf_mul, hF, hG,
    ← TL.projection_stableStrands (A ^ 2) hδq, mul_assoc ((TL.stableStrands δ).projection _ c),
    hv, mul_smul_comm, (TL.stableStrands δ).projection_mul_self hδq hq (by omega),
    smul_mul_assoc, (TL.stableStrands δ).projection_mul_self hδq hq (by omega),
    smul_smul]
  rfl

/-- **Dual pairs of the combs with legs.** -/
theorem exists_legPairs (hδ0 : δ ≠ 0) (c : Fin n → ℕ) (hc : ∀ i, c i < 2 * m) :
    ∃ (cl : ∀ z : LegPath (2 * m - 1) m g c,
        TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (fun j => (z.1.1 j : ℕ)) + bundleSize c))
      (yy : ∀ z : LegPath (2 * m - 1) m g c,
        TLCat.of δ (petalSize (fun j => (z.1.1 j : ℕ)) + bundleSize c) ⟶ TLCat.of δ 0)
      (u : LegPath (2 * m - 1) m g c → ℂ),
      (∀ z, cl z ∈ TL.integralHoms R δ 0 _ ∧ yy z ∈ TL.integralHoms R δ _ 0) ∧
      (∀ z, cl z ≫ TL.tensorHom δ (TL.petalIdem δ _) (TL.bundleIdem δ c) = cl z) ∧
      (∀ z, TL.tensorHom δ (TL.petalIdem δ _) (TL.bundleIdem δ c) ≫ yy z = yy z) ∧
      (∀ z, u z ≠ 0 ∧ u z ∈ R ∧ (u z)⁻¹ ∈ R) ∧
      ∀ z w : LegPath (2 * m - 1) m g c, TL.closureTrace (cl z ≫ TL.tensorHom δ
        (TL.petalIdem δ _ ≫ TL.petalBand δ (fun j => (z.1.1 j : ℕ)) (fun j => (w.1.1 j : ℕ)) ≫
          TL.petalIdem δ _) (TL.bundleIdem δ c) ≫ yy w) = if z = w then u z else 0 := by
  classical
  obtain ⟨hδq, hq, hu, hdet⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨hδR, hQ, htr⟩ := mem_and_closureTrace_jonesWenzl_mem hm hord hδ hA hA' hR
  have hbsum : ∑ t ∈ range n, LegPath.legs c t = bundleSize c :=
    sum_range_eq_bundleSize c (LegPath.legs_eq c)
  let a : LegPath (2 * m - 1) m g c → Fin g → ℕ := fun z j => (z.1.1 j : ℕ)
  have hasum : ∀ z : LegPath (2 * m - 1) m g c,
      ∑ t ∈ range g, (z.loops t + z.loops t) = petalSize (a z) := fun z =>
    TL.sum_range_add_self_eq_petalSize _ z.loops_eq
  let P : LegPath (2 * m - 1) m g c → ℕ → ℕ := fun z t => z.colours (g + t)
  have hP : ∀ z : LegPath (2 * m - 1) m g c, ∀ t < n,
      truncatedCG (2 * m - 1) (P z t) (LegPath.legs c t) (P z (t + 1)) = 1 :=
    fun z t ht => z.truncatedCG_legs ht
  let L : LegPath (2 * m - 1) m g c → TL.StableTangle δ := fun z =>
    (TL.stableStrands δ).lollipopForkPath (A ^ 2) z.loops z.sticks z.colours g
  let L' : LegPath (2 * m - 1) m g c → TL.StableTangle δ := fun z =>
    (TL.stableStrands δ).lollipopMergePath (A ^ 2) z.loops z.sticks z.colours g
  let B : LegPath (2 * m - 1) m g c → TL.StableTangle δ := fun z =>
    (TL.stableStrands δ).forkPath (A ^ 2) (LegPath.legs c) (P z) n
  let B' : LegPath (2 * m - 1) m g c → TL.StableTangle δ := fun z =>
    (TL.stableStrands δ).mergePath (A ^ 2) (LegPath.legs c) (P z) n
  have hL : ∀ z, L z ∈ TL.stableIntegralHoms R δ (z.colours g) (petalSize (a z)) := fun z =>
    hasum z ▸ TL.lollipopForkPath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega)
      z.colours_zero (fun t ht => z.truncatedCG_sticks (t := t) ht)
      fun t ht => z.truncatedCG_colours (t := t) ht
  have hL' : ∀ z, L' z ∈ TL.stableIntegralHoms R δ (petalSize (a z)) (z.colours g) := fun z =>
    hasum z ▸ TL.lollipopMergePath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega)
      z.colours_zero (fun t ht => z.truncatedCG_sticks (t := t) ht)
      fun t ht => z.truncatedCG_colours (t := t) ht
  have hB : ∀ z, B z ∈ TL.stableIntegralHoms R δ 0 (z.colours g + bundleSize c) := fun z => by
    have := TL.forkPath_mem_stableIntegralHoms_from hδR hQ (by omega) (hP z)
    rwa [show P z n = 0 from z.colours_last, show P z 0 = z.colours g from rfl, hbsum] at this
  have hB' : ∀ z, B' z ∈ TL.stableIntegralHoms R δ (z.colours g + bundleSize c) 0 := fun z => by
    have := TL.mergePath_mem_stableIntegralHoms_from hδR hQ (by omega) (hP z)
    rwa [show P z n = 0 from z.colours_last, show P z 0 = z.colours g from rfl, hbsum] at this
  choose cl hclR hcl using fun z => TL.exists_integralHoms_stableOf_eq rfl rfl
    (TL.mul_mem_stableIntegralHoms hδR
      (TL.pad_mem_stableIntegralHoms (k := bundleSize c) rfl rfl (hL z)) (hB z))
  choose y hyR hy using fun z => TL.exists_integralHoms_stableOf_eq rfl rfl
    (TL.mul_mem_stableIntegralHoms hδR (hB' z)
      (TL.pad_mem_stableIntegralHoms (k := bundleSize c) rfl rfl (hL' z)))
  let e : ∀ b : Fin g → ℕ, TLCat.of δ (petalSize b + bundleSize c) ⟶
      TLCat.of δ (petalSize b + bundleSize c) :=
    fun b => TL.tensorHom δ (TL.petalIdem δ b) (TL.bundleIdem δ c)
  have hle : ∀ z j, a z j ≤ 2 * m - 1 := fun z j => by
    have := (z.1.1 j).isLt; simp only [a]; omega
  have hidem : ∀ z, e (a z) ≫ e (a z) = e (a z) := fun z =>
    (TL.tensorHom_comp _ _ _ _).trans (congrArg₂ (TL.tensorHom δ)
      (TL.petalIdem_comp_self hu (hle z))
      (TL.bundleIdem_comp_self hu c fun i => by have := hc i; omega))
  have heR : ∀ z, e (a z) ∈ TL.integralHoms R δ _ _ := fun z => by
    refine TL.mem_integralHoms_of_stableOf_mem hδ0 ?_
    rw [TL.stableOf_tensorHom]
    exact TL.mul_mem_stableIntegralHoms hδR
      (TL.sh_mem_stableIntegralHoms _ (TL.stableOf_bundleIdem_mem_stableIntegralHoms hδq hδR hQ c
        fun i => by have := hc i; omega))
      (TL.pad_mem_stableIntegralHoms (k := bundleSize c) rfl rfl
        (TL.stableOf_petalIdem_mem_stableIntegralHoms hδR hQ hδq _ fun j => by
          have := hle z j; omega))
  have hfix : ∀ z, cl z ≫ e (a z) = cl z := fun z => TL.stableOf_injective hδ0 <| by
    rw [← TL.stableOf_mul, hcl, TL.stableOf_tensorHom, mul_assoc, ← mul_assoc
      (TL.stableOf (TL.petalIdem δ (a z))), TL.stableOf_petalIdem_mul_lollipopForkPath hδq hq _
        z.loops_eq z.colours_zero (fun t ht => z.truncatedCG_sticks ht)
        (fun t ht => z.truncatedCG_colours ht), ← mul_assoc,
      TL.sh_mul_of_mem_stableHoms (TL.mem_stableHoms_of_mem_stableIntegralHoms (hL z)), mul_assoc]
    exact congrArg _ (TL.stableOf_bundleIdem_mul hδq c (LegPath.legs_eq c) _ _ fun t ht =>
      TL.sh_projection_mul_forkPath_from hδq hq (hP z) ht)
  -- the pairing of two combs on the same loops
  have hone : ∀ (z w : LegPath (2 * m - 1) m g c) (h : a z = a w),
      ∃ C : ℂ, TL.closureTrace (cl z ≫
          eqToHom (TL.of_congr (congrArg (petalSize · + bundleSize c) h)) ≫ y w) = C ∧
        (z ≠ w → C = 0) ∧ (z = w → C ≠ 0 ∧ C ∈ R ∧ C⁻¹ ∈ R) := by
    rintro ⟨⟨b, σ, p⟩, hp⟩ ⟨⟨b', σ', p'⟩, hp'⟩ h
    obtain rfl : b = b' := funext fun j => Fin.ext (congrFun h j)
    set z : LegPath (2 * m - 1) m g c := ⟨(b, σ, p), hp⟩
    set w : LegPath (2 * m - 1) m g c := ⟨(b, σ', p'), hp'⟩
    obtain ⟨u, hu', hu0, hu1⟩ := TL.exists_lollipopMergePath_mul_forkPath (a := z.loops) hQ hδq hq
      (le_of_eq (by omega)) z.colours_zero w.colours_zero
      (fun t ht => z.truncatedCG_sticks (t := t) ht) (fun t ht => w.truncatedCG_sticks (t := t) ht)
      (fun t ht => z.truncatedCG_colours (t := t) ht)
      fun t ht => w.truncatedCG_colours (t := t) ht
    have hst : TL.stableOf (cl z ≫ eqToHom (TL.of_congr (congrArg (petalSize · + bundleSize c) h))
        ≫ y w) = u • (B' w * (TL.stableStrands δ).projection (A ^ 2) (P z 0) * B z) := by
      rw [eqToHom_refl, Category.id_comp, ← TL.stableOf_mul]
      refine (congrArg₂ (· * ·) (hy w) (hcl z)).trans ?_
      calc B' w * L' w * (L z * B z) = B' w * (L' w * L z) * B z := by simp only [mul_assoc]
        _ = B' w * (u • (TL.stableStrands δ).projection (A ^ 2) (z.colours g)) * B z :=
            congrArg (B' w * · * B z) hu'
        _ = _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl
    have htr' : ∀ (C : ℂ) (X : TLCat.of δ 0 ⟶ TLCat.of δ 0),
        TL.stableOf X = C • (1 : TL.StableTangle δ) → TL.closureTrace X = C := fun C X hX => by
      rw [TL.stableOf_injective hδ0 (hX.trans (by rw [map_smul, TL.stableOf_id]) :
          TL.stableOf X = TL.stableOf (C • 𝟙 (TLCat.of δ 0))),
        map_smul, TL.closureTrace_id, pow_zero, smul_eq_mul, mul_one]
    by_cases hold : (∀ t < g, w.sticks t = z.sticks t) ∧ ∀ t ≤ g, w.colours t = z.colours t
    swap
    · refine ⟨0, htr' _ _ ?_, fun _ => rfl, fun e => (hold ?_).elim⟩
      · rw [hst, hu0 hold, zero_smul, zero_smul]
      · exact ⟨fun t _ => (congrArg (fun s => LegPath.sticks s t) e).symm,
          fun t _ => (congrArg (fun s => LegPath.colours s t) e).symm⟩
    obtain ⟨v, hv, hv0, hv1⟩ := TL.exists_mergePath_mul_projection_mul_forkPath hδq hq (hP z) hQ
      (le_of_eq (by omega)) (show P w 0 = P z 0 from hold.2 g le_rfl) (hP w)
    rw [show P z n = 0 from z.colours_last, StrandShift.projection_zero] at hv
    refine ⟨u * v, htr' _ _ ?_, fun hne => ?_, fun e => ?_⟩
    · rw [hst, hv, smul_smul]
    · rw [hv0 fun e => hne ?_, mul_zero]
      refine LegPath.ext_of_eq (fun _ => rfl) (fun t ht => (hold.1 t ht).symm) fun t ht => ?_
      rcases Nat.lt_or_ge t g with h' | h'
      · exact (hold.2 t h'.le).symm
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h'
        exact (e s (by omega)).symm
    · obtain ⟨u0, uR, uR'⟩ := hu1 hold
      obtain ⟨v0, vR, vR'⟩ := hv1 fun t _ => (congrArg (fun s => P s t) e).symm
      exact ⟨mul_ne_zero u0 v0, mul_mem uR vR, by rw [mul_inv]; exact mul_mem uR' vR'⟩
  choose C hC hC0 hC1 using hone
  let T : LegPath (2 * m - 1) m g c → ℂ := fun z =>
    ∏ j, (TL.closureTrace (TL.jonesWenzl δ (a z j)).asHom)⁻¹
  have aux : ∀ {b b' : Fin g → ℕ} (h : b = b') (f : TLCat.of δ 0 ⟶ TLCat.of δ _)
      (y : TLCat.of δ _ ⟶ TLCat.of δ 0), f ≫ e b = f →
      f ≫ TL.tensorHom δ (TL.petalIdem δ b ≫ eqToHom (TL.of_congr (congrArg petalSize h)))
        (TL.bundleIdem δ c) ≫ e b' ≫ y =
      f ≫ eqToHom (TL.of_congr (congrArg (petalSize · + bundleSize c) h)) ≫ y := by
    rintro b b' rfl f y hf
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    change f ≫ e b ≫ e b ≫ y = f ≫ y
    rw [reassoc_of% hf, reassoc_of% hf]
  refine ⟨cl, fun z => e (a z) ≫ y z, fun z => T z * C z z rfl,
    fun z => ⟨hclR z, TL.comp_mem_integralHoms hδR (heR z) (hyR z)⟩, hfix,
    fun z => by rw [← Category.assoc]; exact congrArg (· ≫ y z) (hidem z), fun z => ?_,
    fun z w => ?_⟩
  · have hlt := fun j => htr (a z j) (z.1.1 j).isLt
    obtain ⟨c0, cR, cR'⟩ := hC1 z z rfl rfl
    refine ⟨mul_ne_zero (prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hlt j).1) c0,
      mul_mem (Subring.prod_mem _ fun j _ => (hlt j).2.2) cR, ?_⟩
    rw [mul_inv, ← prod_inv_distrib]
    exact mul_mem (Subring.prod_mem _ fun j _ => by rw [inv_inv]; exact (hlt j).2.1) cR'
  · rw [TL.petalIdem_comp_petalBand_comp hu (hle z) (hle w) hdet]
    by_cases h : a z = a w
    · rw [dif_pos h, TL.smul_tensorHom, Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul,
        aux h _ _ (hfix z), hC z w h]
      split_ifs with h'
      · subst h'; rfl
      · rw [hC0 z w h h', mul_zero]
    · rw [dif_neg h, TL.zero_tensorHom, Limits.zero_comp, Limits.comp_zero, map_zero,
        if_neg fun e => h (congrArg a e)]

end Canon.BHMVPlanar

end
