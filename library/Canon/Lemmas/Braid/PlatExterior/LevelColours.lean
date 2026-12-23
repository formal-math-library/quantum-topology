/-
The colours on level loops of the exterior of a plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Colours
import Canon.Lemmas.Braid.PlatExterior.Faces
import Canon.Lemmas.Braid.HurwitzTuple

/-!
# The colours on level loops

On a level between `-1` and `1` the cocycle of colours is the lift of the colours to the free
group of the page; on the levels `±2`, where the pairs are closed, read through the widening of
the box, it is the lift of the colours of the free ends.  The map of a word changes the colours by
the Hurwitz action.

## Main results

* `Braid.PlatExterior.colourCocycle_level`, `Braid.PlatExterior.colourCocycle_end`: the values.
* `Braid.lift_getD_artinWordEquiv`: Artin's action of a word read on colours.
-/

noncomputable section

open Set MulOpposite

namespace Braid

variable {N : Type*} [Group N] {n : ℕ}

/-- Artin's action of a letter, read on a list of colours. -/
theorem lift_getD_artinLetterEquiv (a : Fin (n - 1) × Bool) (L : List N) (hL : L.length = n)
    (g : FreeGroup (Fin n)) :
    FreeGroup.lift (fun k : Fin n => L.getD k 1) (artinLetterEquiv a g) =
      FreeGroup.lift (fun k : Fin n => (hurwitzAt a.1 a.2 L).getD k 1) g := by
  obtain ⟨⟨i, hi⟩, s⟩ := a
  suffices h : (FreeGroup.lift fun k : Fin n => L.getD k 1).comp
      (artinLetterEquiv (⟨i, hi⟩, s)).toMonoidHom =
      FreeGroup.lift fun k : Fin n => (hurwitzAt i s L).getD k 1 from DFunLike.congr_fun h g
  refine FreeGroup.ext_hom _ _ fun k => ?_
  rw [FreeGroup.lift_apply_of, getD_hurwitzAt i s L (by omega)]
  cases s
  · change FreeGroup.lift _ (FreeGroup.artinInvHom _ _ (FreeGroup.of k)) = _
    rw [FreeGroup.artinInvHom, FreeGroup.lift_apply_of, FreeGroup.artinInvFun]
    simp only [Fin.ext_iff]
    split_ifs <;> simp
  · change FreeGroup.lift _ (FreeGroup.artinHom _ _ (FreeGroup.of k)) = _
    rw [FreeGroup.artinHom, FreeGroup.lift_apply_of, FreeGroup.artinFun]
    simp only [Fin.ext_iff]
    split_ifs <;> simp

/-- Artin's action of a word, read on a list of colours, is the action of the reversed word by
Hurwitz moves. -/
theorem lift_getD_artinWordEquiv (v : List (Fin (n - 1) × Bool)) (L : List N) (hL : L.length = n)
    (g : FreeGroup (Fin n)) :
    FreeGroup.lift (fun k : Fin n => L.getD k 1) (artinWordEquiv v g) =
      FreeGroup.lift (fun k : Fin n =>
        (hurwitzRun (v.reverse.map fun a => (a.1.val, a.2)) L).getD k 1) g := by
  induction v generalizing g with
  | nil => rfl
  | cons a v ih =>
    rw [artinWordEquiv_cons, ih, lift_getD_artinLetterEquiv a _ (by rw [length_hurwitzRun, hL])]
    simp [hurwitzRun, List.foldl_append]

namespace PlatExterior

open Straighten

variable {m r : ℕ} {c : ℕ → N} {Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ}
  {P : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}

/-- The map of the slice to a level of space. -/
def levelMap (z : ℝ) : C(ℂ, ℂ × ℝ) :=
  ⟨fun p => (p, z), by fun_prop⟩

/-- The values of the cocycle of colours on the paths of a level between `-1` and `1`. -/
theorem colourCocycle_level (hn : n = m + 2 * r)
    (hc : ∀ i : Fin r, c (m + 2 * i.val + 1) = (c (m + 2 * i.val))⁻¹)
    (hΨ : VanKampen.IsCocycleOn (straight m r) Ψ)
    (hΨs : ∀ s {a b : ℂ × ℝ} (p : Path a b), (∀ t, p t ∈ sheetSet m r s) →
      Ψ _ _ p = (sheetColour m r c s a)⁻¹ * sheetColour m r c s b)
    (hM : ∀ {a b d : ℂ} (p : Path a b) (q : Path b d), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → P _ _ (p.trans q) = P _ _ p * P _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → P _ _ p = P _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → P _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      P _ _ p = op (side k b * (side k a)⁻¹))
    {z : ℝ} (hz : |z| ≤ 1) {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ slice n) :
    Ψ _ _ (p.map (levelMap z).continuous) =
      op (FreeGroup.lift (fun k : Fin n => c k) (P _ _ p).unop) := by
  subst hn
  have hrad : ∀ (i : ℕ) (q : ℂ), loopRadius m i (levelMap z q) = |q.re - pairCentre m i| :=
    fun i q => loopRadius_of_abs_le hz
  refine colourCocycle_map hΨ hΨs hM hH hC hS _ (levelMap z)
    (fun q hq => (straight_iff_slice (q := (q, z)) hz).2 hq) (fun q hq => ?_) (fun k => ?_) p hp
  · refine ⟨fun k => hq.2.2 ⟨k, by omega⟩, fun i hi => ?_⟩
    rw [hrad] at hi
    have h1 := hq.2.2 ⟨m + 2 * i.val, by omega⟩
    have h2 := hq.2.2 ⟨m + 2 * i.val + 1, by omega⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2
    rcases eq_or_eq_neg_of_abs_eq hi.1 with e | e <;> simp only [pairCentre] at e
    · exact h2 ⟨by linarith, hi.2⟩
    · exact h1 ⟨by linarith, hi.2⟩
  · rcases lt_or_ge k.val m with hk | hk
    · refine ⟨some (.inl ⟨k, hk⟩), 1, fun q hq => hq.2, fun q _ => ?_⟩
      by_cases hlt : q.re < k.val <;> simp [sheetColour, side, levelMap, hlt]
    · obtain ⟨i, hi, hks⟩ : ∃ i, i < r ∧ (k.val = m + 2 * i ∨ k.val = m + 2 * i + 1) :=
        ⟨(k.val - m) / 2, by omega, by omega⟩
      have hin : ∀ q ∈ slice (m + 2 * r) ∩ sheet (m + 2 * r) k,
          |q.re - k.val| < 1 / 4 ∧ 0 < q.im := fun q hq => hq.2
      rcases hks with hks | hks
      · have hks' : (k.val : ℝ) = pairCentre m i - 1 / 2 := by
          simp [hks, pairCentre]
        have hr : ∀ q ∈ slice (m + 2 * r) ∩ sheet (m + 2 * r) k,
            loopRadius m i (levelMap z q) = pairCentre m i - q.re := fun q hq => by
          obtain ⟨h1, -⟩ := hin q hq
          rw [abs_lt, hks'] at h1
          rw [hrad, abs_of_nonpos (by linarith)]
          ring
        refine ⟨some (.inr ⟨i, hi⟩), 1, fun q hq => ⟨?_, hq.2.2⟩, fun q hq => ?_⟩
        · obtain ⟨h1, -⟩ := hin q hq
          simp only [hr q hq]
          rw [abs_lt, hks'] at h1
          rw [abs_lt]
          constructor <;> linarith
        · obtain ⟨h1, -⟩ := hin q hq
          rw [abs_lt, hks'] at h1
          have hq1 : (levelMap z q).1.re = q.re := rfl
          simp only [sheetColour, side, mul_one, hr q hq, hq1]
          by_cases hlt : q.re < k.val
          · rw [if_pos hlt, if_pos (Or.inl (by linarith)), FreeGroup.lift_apply_of, hks]
          · rw [if_neg hlt, map_one, if_neg ?_]
            rintro (e | ⟨-, e⟩) <;> linarith
      · have hks' : (k.val : ℝ) = pairCentre m i + 1 / 2 := by
          simp [hks, pairCentre]
          ring
        have hr : ∀ q ∈ slice (m + 2 * r) ∩ sheet (m + 2 * r) k,
            loopRadius m i (levelMap z q) = q.re - pairCentre m i := fun q hq => by
          obtain ⟨h1, -⟩ := hin q hq
          rw [abs_lt, hks'] at h1
          rw [hrad, abs_of_nonneg (by linarith)]
        refine ⟨some (.inr ⟨i, hi⟩), c (m + 2 * i), fun q hq => ⟨?_, hq.2.2⟩, fun q hq => ?_⟩
        · obtain ⟨h1, -⟩ := hin q hq
          simp only [hr q hq]
          rw [abs_lt, hks'] at h1
          rw [abs_lt]
          constructor <;> linarith
        · obtain ⟨h1, -⟩ := hin q hq
          rw [abs_lt, hks'] at h1
          have hq1 : (levelMap z q).1.re = q.re := rfl
          simp only [sheetColour, side, hr q hq, hq1]
          by_cases hlt : q.re < k.val
          · rw [if_pos hlt, FreeGroup.lift_apply_of, hks, hc ⟨i, hi⟩, inv_mul_cancel, if_neg ?_]
            rintro (e | ⟨e, -⟩) <;> linarith
          · rw [if_neg hlt, map_one, one_mul, if_pos ?_]
            rcases eq_or_lt_of_le (not_lt.1 hlt) with e | e
            · exact Or.inr ⟨by linarith, by linarith⟩
            · exact Or.inl (by linarith)

/-- The map of the slice to the level `z` through the widening of the box. -/
def endMap (m r : ℕ) (z : ℝ) : C(ℂ, ℂ × ℝ) :=
  ⟨fun p => (stretch (m := m) (M := m + 2 * r) (Nat.le_add_right m _) p, z), by fun_prop⟩

/-- A point whose image under the widening has small real part is fixed. -/
theorem stretch_eq_self_of_re_le (h : m ≤ n) {p : ℂ}
    (hp : (stretch h p).re ≤ (m : ℝ) - 1 / 2) : stretch h p = p := by
  refine stretch_eq_self h ?_
  by_contra hc
  rw [stretch_re, stretchRe] at hp
  have h1 : (0 : ℝ) ≤ max 0 (p.re - ((m : ℝ) - 1 / 2)) * (8 / 3 * ((n : ℝ) - m)) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    positivity
  linarith [not_le.1 hc]

/-- The slice, widened, lies in the exterior of the empty word at the levels `±2`. -/
theorem endMap_mem_straight (hm : 1 ≤ m) {z : ℝ} (hz : |z| = 2) {p : ℂ} (hp : p ∈ slice m) :
    endMap m r z p ∈ straight m r := by
  have h := Nat.le_add_right m (2 * r)
  refine ⟨(stretch_mem_box_iff h hm p).2 hp.1, abs_le.1 hz.le, fun k => ?_, fun i => ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hc.le)
    have h2 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    simp only [Complex.sub_re, Complex.natCast_re, endMap, ContinuousMap.coe_mk] at h1
    simp only [endMap, ContinuousMap.coe_mk] at hc
    rw [stretch_eq_self_of_re_le h (by linarith)] at hc
    exact absurd (hp.2 k) (not_le.2 hc)
  · by_contra hc
    obtain ⟨-, -, h3, -⟩ := bounds_of_loopFun_nonpos (not_le.1 hc).le
    simp only [endMap, ContinuousMap.coe_mk, hz] at h3
    norm_num at h3

/-- The values of the cocycle of colours on the paths of the levels `±2`. -/
theorem colourCocycle_end (hm : 1 ≤ m)
    (hΨ : VanKampen.IsCocycleOn (straight m r) Ψ)
    (hΨs : ∀ s {a b : ℂ × ℝ} (p : Path a b), (∀ t, p t ∈ sheetSet m r s) →
      Ψ _ _ p = (sheetColour m r c s a)⁻¹ * sheetColour m r c s b)
    {P : ∀ a b : ℂ, Path a b → (FreeGroup (Fin m))ᵐᵒᵖ}
    (hM : ∀ {a b d : ℂ} (p : Path a b) (q : Path b d), (∀ t, p t ∈ page m) →
      (∀ t, q t ∈ page m) → P _ _ (p.trans q) = P _ _ p * P _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page m) (hq : ∀ t, q t ∈ page m),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → P _ _ p = P _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut m) → P _ _ p = 1)
    (hS : ∀ (k : Fin m) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet m k) →
      P _ _ p = op (side k b * (side k a)⁻¹))
    {z : ℝ} (hz : |z| = 2) {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ slice m) :
    Ψ _ _ (p.map (endMap m r z).continuous) =
      op (FreeGroup.lift (fun k : Fin m => c k) (P _ _ p).unop) := by
  have h := Nat.le_add_right m (2 * r)
  refine colourCocycle_map hΨ hΨs hM hH hC hS _ (endMap m r z)
    (fun q hq => endMap_mem_straight hm hz hq) (fun q hq => ⟨fun k hk => ?_, fun i hi => ?_⟩)
    (fun k => ⟨some (.inl k), 1, fun q hq => ?_, fun q hq => ?_⟩) p hp
  · simp only [endMap, ContinuousMap.coe_mk] at hk
    have h2 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    rw [stretch_eq_self_of_re_le h (by linarith [hk.1])] at hk
    exact hq.2.2 k hk
  · have h1 : (1 : ℝ) ≤ loopRadius m i (endMap m r z q) := by
      refine Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le (sq_nonneg _) ?_)
      simp only [endMap, ContinuousMap.coe_mk, hz]
      norm_num
    linarith [hi.1]
  · have h1 := (abs_lt.1 hq.2.1).2
    have h2 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    simp only [endMap, ContinuousMap.coe_mk, sheetSet, mem_ofPred_eq]
    rw [stretch_eq_self h (by linarith)]
    exact hq.2
  · have h1 := (abs_lt.1 hq.2.1).2
    have h2 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have e : (endMap m r z q).1.re = q.re := by
      simp only [endMap, ContinuousMap.coe_mk]
      rw [stretch_eq_self h (by linarith)]
    by_cases hlt : q.re < k.val <;> simp [sheetColour, side, e, hlt]

end PlatExterior

end Braid
