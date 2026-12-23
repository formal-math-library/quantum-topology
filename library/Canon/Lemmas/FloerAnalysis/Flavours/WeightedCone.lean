/-
Mapping cones of maps given by coefficients: an isomorphism of hat homologies gives one for `+`.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Chain maps with multiplicities and the flavour `+`

Let coefficients that vanish for negative multiplicities give a differential on the levels of `+`.
A cycle whose top level is `N` has there a cycle of the hat complex; if that is a boundary, the
cycle differs by a boundary from one below `N`.  So when the hat complex is acyclic the complex of
`+` is.  Applied to the mapping cone, a chain map of the complexes of `+` that induces a bijection
on hat homology induces one on `HF⁺`, linear over the polynomials (Ozsváth and Szabó get this
from the five lemma).  The cone of any chain map gives an exact triangle.

## Main definitions

* `FloerAnalysis.FlavourLevels.coneCoeff c c' f`: the coefficients of the mapping cone.

## Main results

* `FloerAnalysis.FlavourLevels.mem_range_of_hat`: an acyclic hat complex gives an acyclic
  complex on levels bounded below.
* `FloerAnalysis.FlavourLevels.quasiIso_of_hat`: a map bijective on hat homology is bijective on
  the homology on levels bounded below.
* `FloerAnalysis.FlavourLevels.exists_linearEquiv_plus`: invariance of `+` from that of hat.
* `FloerAnalysis.FlavourLevels.exists_exact_cone`: the exact triangle of a cone over the field
  with two elements; `exists_exact_cone_apply` gives its map to the first complex on cycles.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · have h' : (p.2 : ℤ) + -1 ∈ L := by rwa [← sub_eq_add_neg]
    have e : (⟨(p.2 : ℤ) - 1, h⟩ : L) = ⟨(p.2 : ℤ) + -1, h'⟩ :=
      Subtype.ext (show (p.2 : ℤ) - 1 = (p.2 : ℤ) + -1 by omega)
    rw [dif_pos h, dif_pos h', e]
  · have h' : ¬ (p.2 : ℤ) + -1 ∈ L := by rwa [← sub_eq_add_neg]
    rw [dif_neg h, dif_neg h']

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] {c : G → G → ℤ → R} (f : Flavour)
    (hs : IsSummable c f.levels) (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel R G f.levels v)
  exact lowerLevel_levelMap f hs hc v

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- On the level zero and on those of `+` the sums are finite. -/
theorem isSummable_hat_plus {c : G → G' → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    IsSummable c Flavour.hat.levels ∧ IsSummable c Flavour.plus.levels :=
  ⟨isSummable_of_bddBelow hneg bddBelow_levels.1, isSummable_of_bddBelow hneg bddBelow_levels.2⟩

/-- The inclusion of hat in `+` commutes with maps given by coefficients. -/
theorem levelMap_inclusion [Finite G'] {c : G → G' → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (v : G × Flavour.hat.levels →₀ R) :
    levelMap c Flavour.plus.levels (levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v) =
      levelShift R G' 0 Flavour.hat.levels Flavour.plus.levels
        (levelMap c Flavour.hat.levels v) := by
  classical
  obtain ⟨hH, hP⟩ := isSummable_hat_plus hneg
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, ⟨i, rfl⟩⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply, levelMap_apply hP]
    simp only [levelShift, Finsupp.linearCombination_single]
    rw [dif_pos (show (0 : ℤ) + 0 ∈ Flavour.plus.levels from le_refl (0 : ℤ)), Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
    have hk : (0 : ℤ) ≤ k := k.2
    split_ifs with h
    · simp [levelMap_single_apply hH]
    · have h' : (k : ℤ) ≠ 0 := fun e => h (show (k : ℤ) - 0 = 0 by omega)
      simp only [zero_add, zero_sub]
      rw [hneg x y (-k) (by omega), mul_zero]

/-- The inclusion of hat in `+` is injective. -/
theorem injective_inclusion :
    Function.Injective (levelShift R G 0 Flavour.hat.levels Flavour.plus.levels) := fun v w h => by
  refine Finsupp.ext fun ⟨x, ⟨i, (hi : i = 0)⟩⟩ => ?_
  subst hi
  have := DFunLike.congr_fun h (x, ⟨0, le_refl (0 : ℤ)⟩)
  rw [levelShift_apply, levelShift_apply] at this
  simpa [Flavour.hat] using this

/-- An identity of composites on `+` holds on hat. -/
theorem levelMap_hat_comp_eq {H₁ H₂ K : Type*} [Finite H₁] [Finite H₂] [Finite K]
    {a : G → H₁ → ℤ → R} {b : H₁ → K → ℤ → R} {a' : G → H₂ → ℤ → R} {b' : H₂ → K → ℤ → R}
    (ha : ∀ x y n, n < 0 → a x y n = 0) (hb : ∀ x y n, n < 0 → b x y n = 0)
    (ha' : ∀ x y n, n < 0 → a' x y n = 0) (hb' : ∀ x y n, n < 0 → b' x y n = 0)
    (h : ∀ v, levelMap b Flavour.plus.levels (levelMap a Flavour.plus.levels v) =
      levelMap b' Flavour.plus.levels (levelMap a' Flavour.plus.levels v))
    (v : G × Flavour.hat.levels →₀ R) :
    levelMap b Flavour.hat.levels (levelMap a Flavour.hat.levels v) =
      levelMap b' Flavour.hat.levels (levelMap a' Flavour.hat.levels v) := by
  apply injective_inclusion
  rw [← levelMap_inclusion hb, ← levelMap_inclusion ha, h, levelMap_inclusion ha',
    levelMap_inclusion hb']

/-- A square that vanishes on `+` vanishes on hat. -/
theorem levelMap_hat_sq [Finite G] {c : G → G → ℤ → R} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (h : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (v : G × Flavour.hat.levels →₀ R) :
    levelMap c Flavour.hat.levels (levelMap c Flavour.hat.levels v) = 0 := by
  apply injective_inclusion
  rw [← levelMap_inclusion hc, ← levelMap_inclusion hc, h, map_zero]

/-- **An acyclic hat complex gives an acyclic complex on levels bounded below.** -/
theorem mem_range_of_hat [Finite G] (hL : BddBelow L) {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelMap c L (levelMap c L v) = 0)
    (hhat : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (v : G × L →₀ R) (hv : levelMap c L v = 0) : v ∈ LinearMap.range (levelMap c L) := by
  classical
  have hH := (isSummable_hat_plus hneg).1
  have hS := isSummable_of_bddBelow hneg hL
  obtain ⟨m, hm⟩ := hL
  suffices key : ∀ (N : ℕ) (v : G × L →₀ R),
      (∀ p : G × L, m + N ≤ (p.2 : ℤ) → v p = 0) →
      levelMap c L v = 0 → v ∈ LinearMap.range (levelMap c L) by
    refine key (v.support.sup fun p => ((p.2 : ℤ) - m).toNat + 1) v (fun p hp => ?_) hv
    by_contra h
    have := Finset.le_sup (f := fun p : G × L => ((p.2 : ℤ) - m).toNat + 1)
      (Finsupp.mem_support_iff.2 h)
    omega
  intro N
  induction N with
  | zero =>
    intro v hv0 _
    rw [show v = 0 from Finsupp.ext fun p => hv0 p (by simpa using hm p.2.2)]
    exact zero_mem _
  | succ N ih =>
    intro v hvN hv
    by_cases hK : m + N ∈ L
    swap
    · refine ih v (fun p hp => hvN p ?_) hv
      rcases hp.eq_or_lt with h | h
      · exact absurd (h ▸ p.2.2) hK
      · push_cast
        omega
    -- the part of the top level, as a chain of hat
    set w := levelShift R G (-(m + N)) L Flavour.hat.levels v
    have hw : ∀ x : G, w (x, ⟨0, rfl⟩) = v (x, ⟨m + N, hK⟩) := fun x => by
      rw [levelShift_apply, dif_pos (show (0 : ℤ) - -(m + N) ∈ L by simpa using hK)]
      congr 2
      exact Subtype.ext (show (0 : ℤ) - -(m + N) = m + N by omega)
    have hwz : levelMap c Flavour.hat.levels w = 0 := by
      refine Finsupp.ext fun ⟨y, ⟨k, (hk : k = 0)⟩⟩ => ?_
      subst hk
      have h0 := DFunLike.congr_fun hv (y, ⟨m + N, hK⟩)
      rw [levelMap_apply hS] at h0
      rw [levelMap_apply hH, Finsupp.coe_zero, Pi.zero_apply, ← Eq.trans h0 Finsupp.zero_apply]
      have := Fintype.ofFinite G
      rw [Finsupp.sum, Finsupp.sum]
      refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1, ⟨m + N, hK⟩))
        (fun p hp _ => ?_) (fun p _ _ q _ _ e => ?_) (fun q hq hne => ?_) fun p _ _ => ?_
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        rw [Finsupp.mem_support_iff, hw] at hp
        exact Finsupp.mem_support_iff.2 hp
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        obtain ⟨x', ⟨i', rfl⟩⟩ := q
        simp only [Prod.mk.injEq] at e
        rw [e.1]
      · obtain ⟨x, j⟩ := q
        have hjN : (j : ℤ) = m + N := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with h | h
          · exact hne (by simp [hneg x y ((j : ℤ) - (m + N)) (by omega)])
          · exact hne (by simp [hvN (x, j) (by simp only; push_cast; omega)])
        obtain rfl : j = ⟨m + N, hK⟩ := Subtype.ext hjN
        refine ⟨(x, ⟨0, rfl⟩), Finsupp.mem_support_iff.2 ?_, ?_, rfl⟩
        · rw [hw]
          exact Finsupp.mem_support_iff.1 hq
        · simpa [hw] using hne
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        simp [hw]
    obtain ⟨e, he⟩ := hhat w hwz
    set e' := levelShift R G (m + N) Flavour.hat.levels L e
    have hb : v - levelMap c L e' ∈ LinearMap.range (levelMap c L) := by
      refine ih _ (fun p hp => ?_) (by rw [map_sub, hv, hsq, sub_zero])
      obtain ⟨y, k⟩ := p
      replace hp : m + N ≤ (k : ℤ) := hp
      rw [Finsupp.sub_apply, levelMap_apply hS]
      have hsum : (e'.sum fun p r => r * c p.1 y ((p.2 : ℤ) - k)) =
          e.sum fun p r => r * c p.1 y (m + N - k) := by
        simp only [e', levelShift, Finsupp.linearCombination_apply]
        rw [Finsupp.sum_sum_index (by simp) fun _ _ _ => add_mul _ _ _]
        refine Finsupp.sum_congr fun p _ => ?_
        obtain ⟨x, ⟨i, rfl⟩⟩ := p
        rw [dif_pos (show (0 : ℤ) + (m + N) ∈ L by simpa using hK),
          Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
        simp
      rw [hsum]
      rcases hp.eq_or_lt with h | h
      · obtain rfl : k = ⟨m + N, hK⟩ := Subtype.ext h.symm
        rw [← hw, ← he, levelMap_apply hH, sub_eq_zero]
        refine Finsupp.sum_congr fun p _ => ?_
        obtain ⟨x, ⟨i, rfl⟩⟩ := p
        simp
      · rw [hvN _ (by simp only; push_cast; omega), zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun p _ => by simp [hneg p.1 y (m + N - k) (by omega)]
    simpa using add_mem hb (LinearMap.mem_range_self (levelMap c L) e')

/-- The coefficients of the mapping cone of `f`: the differentials, the first with its sign
changed, and `f` from the first summand to the second. -/
def coneCoeff (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) (f : G → G' → ℤ → R) :
    G ⊕ G' → G ⊕ G' → ℤ → R
  | .inl x, .inl y, n => -c x y n
  | .inl x, .inr y, n => f x y n
  | .inr _, .inl _, _ => 0
  | .inr x, .inr y, n => c' x y n

variable {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}

/-- The coefficients of the cone vanish for negative multiplicities. -/
theorem coneCoeff_neg (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) :
    ∀ x y n, n < 0 → coneCoeff c c' f x y n = 0 := by
  rintro (x | x) (y | y) n hn <;> simp [coneCoeff, hc, hc', hf, hn]

/-- The sums of the cone are finite when those of its parts are. -/
theorem isSummable_coneCoeff (hc : IsSummable c L) (hc' : IsSummable c' L) (hf : IsSummable f L) :
    IsSummable (coneCoeff c c' f) L := by
  rintro (x | x) (y | y) i hi
  · simpa [coneCoeff] using hc x y i hi
  · simpa [coneCoeff] using hf x y i hi
  · simp [coneCoeff]
  · simpa [coneCoeff] using hc' x y i hi

variable (R G G') in
/-- The inclusion of the first summand of a cone. -/
def coneInl (L : Set ℤ) : (G × L →₀ R) →ₗ[R] ((G ⊕ G') × L →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map Sum.inl id)

variable (R G G') in
/-- The inclusion of the second summand of a cone. -/
def coneInr (L : Set ℤ) : (G' × L →₀ R) →ₗ[R] ((G ⊕ G') × L →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map Sum.inr id)

variable (R G G') in
/-- The projection to the first summand of a cone. -/
def coneFst (L : Set ℤ) : ((G ⊕ G') × L →₀ R) →ₗ[R] (G × L →₀ R) :=
  Finsupp.lcomapDomain (Prod.map Sum.inl id) (Sum.inl_injective.prodMap Function.injective_id)

variable (R G G') in
/-- The projection to the second summand of a cone. -/
def coneSnd (L : Set ℤ) : ((G ⊕ G') × L →₀ R) →ₗ[R] (G' × L →₀ R) :=
  Finsupp.lcomapDomain (Prod.map Sum.inr id) (Sum.inr_injective.prodMap Function.injective_id)

@[simp]
theorem coneFst_apply (u : (G ⊕ G') × L →₀ R) (p : G × L) :
    coneFst R G G' L u p = u (.inl p.1, p.2) := rfl

@[simp]
theorem coneSnd_apply (u : (G ⊕ G') × L →₀ R) (p : G' × L) :
    coneSnd R G G' L u p = u (.inr p.1, p.2) := rfl

@[simp]
theorem coneInl_single (p : G × L) (r : R) :
    coneInl R G G' L (Finsupp.single p r) = Finsupp.single (.inl p.1, p.2) r := by
  simp [coneInl, Prod.map]

@[simp]
theorem coneInr_single (p : G' × L) (r : R) :
    coneInr R G G' L (Finsupp.single p r) = Finsupp.single (.inr p.1, p.2) r := by
  simp [coneInr, Prod.map]

/-- The projections of the inclusions. -/
@[simp]
theorem cone_proj_incl :
    (∀ v : G × L →₀ R, coneFst R G G' L (coneInl R G G' L v) = v) ∧
      (∀ v : G × L →₀ R, coneSnd R G G' L (coneInl R G G' L v) = 0) ∧
      (∀ v : G' × L →₀ R, coneFst R G G' L (coneInr R G G' L v) = 0) ∧
      ∀ v : G' × L →₀ R, coneSnd R G G' L (coneInr R G G' L v) = v := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩ <;>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single p r => classical ext q; simp [Finsupp.single_apply, Prod.ext_iff]

/-- A chain of a cone is determined by its two parts. -/
theorem cone_ext {u u' : (G ⊕ G') × L →₀ R} (h₁ : coneFst R G G' L u = coneFst R G G' L u')
    (h₂ : coneSnd R G G' L u = coneSnd R G G' L u') : u = u' := by
  ext ⟨x | x, i⟩
  · exact DFunLike.congr_fun h₁ (x, i)
  · exact DFunLike.congr_fun h₂ (x, i)

/-- The differential of a cone, on the parts of a chain. -/
theorem cone_differential [Finite G] [Finite G'] (hc : IsSummable c L) (hc' : IsSummable c' L)
    (hf : IsSummable f L) (u : (G ⊕ G') × L →₀ R) :
    coneFst R G G' L (levelMap (coneCoeff c c' f) L u) =
        -levelMap c L (coneFst R G G' L u) ∧
      coneSnd R G G' L (levelMap (coneCoeff c c' f) L u) =
        levelMap f L (coneFst R G G' L u) + levelMap c' L (coneSnd R G G' L u) := by
  classical
  have hK := isSummable_coneCoeff hc hc' hf
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2]; constructor <;> abel
  | single p r =>
    obtain ⟨x | x, i⟩ := p
    · rw [show Finsupp.single ((Sum.inl x : G ⊕ G'), i) r =
          coneInl R G G' L (Finsupp.single (x, i) r) by simp, cone_proj_incl.1, cone_proj_incl.2.1]
      constructor <;> ext ⟨y, k⟩ <;>
        simp [levelMap_single_apply hK, levelMap_single_apply hc, levelMap_single_apply hf,
          coneCoeff, mul_neg]
    · rw [show Finsupp.single ((Sum.inr x : G ⊕ G'), i) r =
          coneInr R G G' L (Finsupp.single (x, i) r) by simp, cone_proj_incl.2.2.1,
        cone_proj_incl.2.2.2]
      constructor <;> ext ⟨y, k⟩ <;>
        simp [levelMap_single_apply hK, levelMap_single_apply hc', coneCoeff]

/-- The cone of a chain map has square zero. -/
theorem cone_sq [Finite G] [Finite G'] (hc : IsSummable c L) (hc' : IsSummable c' L)
    (hf : IsSummable f L) (hsq : ∀ v, levelMap c L (levelMap c L v) = 0)
    (hsq' : ∀ v, levelMap c' L (levelMap c' L v) = 0)
    (hchain : ∀ v, levelMap c' L (levelMap f L v) = levelMap f L (levelMap c L v))
    (u : (G ⊕ G') × L →₀ R) :
    levelMap (coneCoeff c c' f) L (levelMap (coneCoeff c c' f) L u) = 0 := by
  refine cone_ext ?_ ?_
  · simp [(cone_differential hc hc' hf _).1, hsq]
  · rw [(cone_differential hc hc' hf _).2, (cone_differential hc hc' hf _).1,
      (cone_differential hc hc' hf _).2]
    simp [hchain, hsq']

/-- **A map bijective on hat homology is bijective on levels bounded below.**  A chain map given
by coefficients that is injective and surjective on hat homology is so on the homology on every set
of levels bounded below on which the differentials square to zero. -/
theorem quasiIso_of_hat [Finite G] [Finite G'] (hL : BddBelow L)
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) (hsq : ∀ v, levelMap c L (levelMap c L v) = 0)
    (hsq' : ∀ v, levelMap c' L (levelMap c' L v) = 0)
    (hchain : ∀ v, levelMap c' L (levelMap f L v) = levelMap f L (levelMap c L v))
    (hchain₀ : ∀ v, levelMap c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f Flavour.hat.levels (levelMap c Flavour.hat.levels v))
    (hinj : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      levelMap f Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (hsurj : ∀ w, levelMap c' Flavour.hat.levels w = 0 → ∃ v,
      levelMap c Flavour.hat.levels v = 0 ∧
        levelMap f Flavour.hat.levels v - w ∈ LinearMap.range (levelMap c' Flavour.hat.levels)) :
    (∀ v, levelMap c L v = 0 → levelMap f L v ∈ LinearMap.range (levelMap c' L) →
        v ∈ LinearMap.range (levelMap c L)) ∧
      ∀ w, levelMap c' L w = 0 → ∃ v, levelMap c L v = 0 ∧
        levelMap f L v - w ∈ LinearMap.range (levelMap c' L) := by
  have hcH := (isSummable_hat_plus hc).1
  have hcH' := (isSummable_hat_plus hc').1
  have hfH := (isSummable_hat_plus hf).1
  have hcL := isSummable_of_bddBelow hc hL
  have hcL' := isSummable_of_bddBelow hc' hL
  have hfL := isSummable_of_bddBelow hf hL
  have hacyc : ∀ u, levelMap (coneCoeff c c' f) Flavour.hat.levels u = 0 →
      u ∈ LinearMap.range (levelMap (coneCoeff c c' f) Flavour.hat.levels) := fun u hu => by
    obtain ⟨d₁, d₂⟩ := cone_differential hcH hcH' hfH u
    rw [hu, map_zero, eq_comm, neg_eq_zero] at d₁
    rw [hu, map_zero, eq_comm] at d₂
    set a := coneFst R G G' _ u
    set b := coneSnd R G G' _ u
    obtain ⟨e, he⟩ := hinj a d₁ ⟨-b, by rw [map_neg, ← eq_neg_of_add_eq_zero_left d₂]⟩
    have hb : levelMap c' Flavour.hat.levels (b + levelMap f Flavour.hat.levels e) = 0 := by
      rw [map_add, hchain₀, he]
      rw [add_comm]
      exact d₂
    obtain ⟨v, hv, t, ht⟩ := hsurj _ hb
    refine ⟨coneInl R G G' _ (v - e) + coneInr R G G' _ (-t), cone_ext ?_ ?_⟩
    · simp [(cone_differential hcH hcH' hfH _).1, hv, he, a]
    · simp only [(cone_differential hcH hcH' hfH _).2, map_add, cone_proj_incl.1,
        cone_proj_incl.2.1, cone_proj_incl.2.2.1, cone_proj_incl.2.2.2, map_sub,
        map_neg, map_zero, ht, b]
      abel
  have hac := mem_range_of_hat hL (coneCoeff_neg hc hc' hf)
    (cone_sq hcL hcL' hfL hsq hsq' hchain) hacyc
  refine ⟨fun v hv hr => ?_, fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hr
    obtain ⟨u, hu⟩ := hac (coneInl R G G' _ v - coneInr R G G' _ e) (cone_ext
      (by simp [(cone_differential hcL hcL' hfL _).1, hv])
      (by simp [(cone_differential hcL hcL' hfL _).2, he]))
    refine ⟨-coneFst R G G' _ u, ?_⟩
    have := (cone_differential hcL hcL' hfL u).1
    rw [hu] at this
    simp only [map_sub, cone_proj_incl.1, cone_proj_incl.2.2.1, sub_zero] at this
    rw [map_neg]
    exact this.symm
  · obtain ⟨u, hu⟩ := hac (coneInr R G G' _ w) (cone_ext
      (by simp [(cone_differential hcL hcL' hfL _).1])
      (by simp [(cone_differential hcL hcL' hfL _).2, hw]))
    obtain ⟨e₁, e₂⟩ := cone_differential hcL hcL' hfL u
    rw [hu, cone_proj_incl.2.2.1, eq_comm, neg_eq_zero] at e₁
    rw [hu, cone_proj_incl.2.2.2] at e₂
    exact ⟨coneFst R G G' _ u, e₁, -coneSnd R G G' _ u, by rw [map_neg, e₂]; abel⟩

/-- **Invariance of `+` from that of hat.**  A chain map on `+` given by coefficients, injective
and surjective on hat homology, gives an isomorphism of the homologies of `+` over the
polynomials. -/
theorem exists_linearEquiv_plus [Finite G] [Finite G'] (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : ∀ v, levelMap c' Flavour.plus.levels (levelMap f Flavour.plus.levels v) =
      levelMap f Flavour.plus.levels (levelMap c Flavour.plus.levels v))
    (hinj : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      levelMap f Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (hsurj : ∀ w, levelMap c' Flavour.hat.levels w = 0 → ∃ v,
      levelMap c Flavour.hat.levels v = 0 ∧
        levelMap f Flavour.hat.levels v - w ∈ LinearMap.range (levelMap c' Flavour.hat.levels)) :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
      levelHomology c' Flavour.plus.levels) := by
  obtain ⟨-, hcP⟩ := isSummable_hat_plus hc
  obtain ⟨-, hcP'⟩ := isSummable_hat_plus hc'
  obtain ⟨-, hfP⟩ := isSummable_hat_plus hf
  obtain ⟨hi, hs⟩ := quasiIso_of_hat bddBelow_levels.2 hc hc' hf hsq hsq' hchain
    (levelMap_hat_comp_eq hf hc' hc hf hchain) hinj hsurj
  have hU := commute_lowerLevel (R := R) Flavour.plus hcP hc
  have hU' := commute_lowerLevel (R := R) Flavour.plus hcP' hc'
  obtain ⟨Φ, hΦ⟩ := PolynomialHomology.exists_map hU hU' (levelMap f Flavour.plus.levels)
    (fun v hv => by
      change levelMap c' _ (levelMap f _ v) = 0
      rw [hchain, show levelMap c Flavour.plus.levels v = 0 from hv, map_zero])
    (fun v => ⟨levelMap f _ v, hchain v⟩)
    (fun v _ => by rw [lowerLevel_levelMap _ hfP hf, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU a
    rw [hΦ] at ha
    exact (cycleClass_eq_zero hU).2 (hi v hv ((cycleClass_eq_zero hU').1 ha))
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hU' b
    obtain ⟨v, hv, hvw⟩ := hs w hw
    exact ⟨cycleClass hU v hv, (hΦ _ _).trans (cycleClass_eq hU' hvw)⟩

/-- The exact triangle of a cone with its map to the first complex given on cycles: it takes the
part in the first complex. -/
theorem exists_exact_cone_apply [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2} (F : Flavour)
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) (hcL : IsSummable c F.levels)
    (hcL' : IsSummable c' F.levels) (hfL : IsSummable f F.levels)
    (hsq : ∀ v, levelMap c F.levels (levelMap c F.levels v) = 0)
    (hsq' : ∀ v, levelMap c' F.levels (levelMap c' F.levels v) = 0)
    (hchain : ∀ v, levelMap c' F.levels (levelMap f F.levels v) =
      levelMap f F.levels (levelMap c F.levels v)) :
    ∃ (i : levelHomology c' F.levels →ₗ[(ZMod 2)[X]]
          levelHomology (coneCoeff c c' f) F.levels)
      (p : levelHomology (coneCoeff c c' f) F.levels →ₗ[(ZMod 2)[X]] levelHomology c F.levels)
      (k : levelHomology c F.levels →ₗ[(ZMod 2)[X]] levelHomology c' F.levels),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
        ∀ v hv hv', p (cycleClass
            (commute_lowerLevel F (isSummable_coneCoeff hcL hcL' hfL) (coneCoeff_neg hc hc' hf))
            v hv) =
          cycleClass (commute_lowerLevel F hcL hc) (coneFst (ZMod 2) G G' F.levels v) hv' := by
  classical
  have hneg2 : ∀ (v : G × F.levels →₀ ZMod 2), -v = v := fun v => Finsupp.ext fun p =>
    ZMod.neg_eq_self_mod_two _
  refine Exists.elim (PolynomialHomology.exists_exact (commute_lowerLevel F hcL' hc')
    (commute_lowerLevel F (isSummable_coneCoeff hcL hcL' hfL) (coneCoeff_neg hc hc' hf))
    (commute_lowerLevel F hcL hc) (coneInr (ZMod 2) G G' F.levels) (coneFst (ZMod 2) G G' F.levels)
    (coneInl (ZMod 2) G G' F.levels) (coneSnd (ZMod 2) G G' F.levels)
    (cone_sq hcL hcL' hfL hsq hsq' hchain) ?_ ?_ ?_ ?_ cone_proj_incl.2.2.2
    cone_proj_incl.2.2.1 cone_proj_incl.1 ?_) fun i hi => ?main
  case main =>
    obtain ⟨p, k, h₁, h₂, h₃, -, h₄⟩ := hi
    exact ⟨i, p, k, h₁, h₂, h₃, fun v hv _ => h₄ v hv⟩
  · intro v
    change coneInr _ G G' F.levels (levelMap c' F.levels v) =
      levelMap (coneCoeff c c' f) F.levels (coneInr _ G G' F.levels v)
    refine cone_ext ?_ ?_
    · simp [(cone_differential hcL hcL' hfL _).1]
    · simp [(cone_differential hcL hcL' hfL _).2]
  · intro u
    exact ((cone_differential hcL hcL' hfL u).1).trans (hneg2 _)
  · intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single q r =>
      simp only [lowerLevel, coneInr_single, Finsupp.linearCombination_single]
      split_ifs <;> simp
  · intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single q r =>
      obtain ⟨x | x, i⟩ := q <;>
      · refine Finsupp.ext fun ⟨y, j⟩ => ?_
        simp only [lowerLevel_eq, coneFst_apply, levelShift_apply]
  · intro u
    exact cone_ext (by simp) (by simp)

/-- **The exact triangle of a cone** over the field with two elements, in every flavour in which
the sums are finite: a chain map gives a triangle from the second complex to the cone to the
first. -/
theorem exists_exact_cone [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2} (F : Flavour)
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) (hcL : IsSummable c F.levels)
    (hcL' : IsSummable c' F.levels) (hfL : IsSummable f F.levels)
    (hsq : ∀ v, levelMap c F.levels (levelMap c F.levels v) = 0)
    (hsq' : ∀ v, levelMap c' F.levels (levelMap c' F.levels v) = 0)
    (hchain : ∀ v, levelMap c' F.levels (levelMap f F.levels v) =
      levelMap f F.levels (levelMap c F.levels v)) :
    ∃ (i : levelHomology c' F.levels →ₗ[(ZMod 2)[X]]
          levelHomology (coneCoeff c c' f) F.levels)
      (p : levelHomology (coneCoeff c c' f) F.levels →ₗ[(ZMod 2)[X]] levelHomology c F.levels)
      (k : levelHomology c F.levels →ₗ[(ZMod 2)[X]] levelHomology c' F.levels),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i := by
  obtain ⟨i, p, k, h₁, h₂, h₃, -⟩ :=
    exists_exact_cone_apply F hc hc' hf hcL hcL' hfL hsq hsq' hchain
  exact ⟨i, p, k, h₁, h₂, h₃⟩

end FloerAnalysis.FlavourLevels
