/-
The extension of a long knot invariant to singular long knots by the Vassiliev skein relation.
-/
import Canon.Lemmas.GaussDiagram.Formula.ResolutionExists
import Canon.Lemmas.GaussDiagram.Formula.SingularOrder

/-!
# The Vassiliev skein relation

An invariant of long knots extends in exactly one way to singular long knots so that its value on
a knot with a double point is the value at the positive crossing less the value at the negative
one, whichever double point is resolved.  It is a Vassiliev invariant of order at most `d` exactly
when this extension vanishes on the singular long knots with more than `d` double points.

## Main results

* `Checks.VassilievExtension.existsUnique_isExtension`
* `Checks.VassilievExtension.isVassilievOfOrderLE_iff`
-/

open Knot Knot.SingularLongKnot
open scoped ContDiff

namespace Checks.VassilievExtension

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- The functions `w k` on the singular long knots with `k` double points extend the function `v`
on long knots by the Vassiliev skein relation: if `K₁` and `K₀` are the members at `u j = 1` and at
`u j = -1` of an unfolding of `K`, its other parameters being `0`, then the value on `K` is the
value on `K₁` less the value on `K₀`. -/
structure IsExtension (v : LongKnot → A) (w : ∀ k, SingularLongKnot k → A) : Prop where
  /-- On a singular long knot without double points the value is that of the long knot. -/
  eq_of_toFun_eq : ∀ (K : SingularLongKnot 0) (L : LongKnot), K.toFun = L → w 0 K = v L
  /-- The Vassiliev skein relation at the `j`-th double point. -/
  skein : ∀ (k : ℕ) (K : SingularLongKnot (k + 1)) (F : (Fin (k + 1) → ℝ) → ℝ → _)
    (j : Fin (k + 1)) (K₁ K₀ : SingularLongKnot k), K.IsUnfolding F →
      K₁.toFun = F (Pi.single j 1) → K₀.toFun = F (Pi.single j (-1)) →
        w (k + 1) K = w k K₁ - w k K₀

/-- Fixing one parameter of an unfolding at a value other than `0` leaves an unfolding of a
singular long knot with one double point fewer. -/
theorem exists_isUnfolding_insertNth {K : SingularLongKnot (k + 1)}
    {F : (Fin (k + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : K.IsUnfolding F)
    (j : Fin (k + 1)) {c : ℝ} (hc : c ≠ 0) :
    ∃ K' : SingularLongKnot k, K'.toFun = F (Pi.single j c) ∧
      K'.IsUnfolding fun u => F (j.insertNth c u) := by
  obtain ⟨hsm, -, hder, ⟨R, hR⟩, heq, hpos⟩ := hF
  have heq' (u : Fin k → ℝ) (s t) : F (j.insertNth c u) s = F (j.insertNth c u) t ↔
      s = t ∨ ∃ i a, u i = 0 ∧ s = K.branch (j.succAbove i) a ∧
        t = K.branch (j.succAbove i) !a := by
    rw [heq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨i, a, hi, hs, ht⟩
      cases i using Fin.succAboveCases j with
      | x => simp [hc] at hi
      | p i => exact ⟨i, a, by simpa using hi, hs, ht⟩
    · rintro ⟨i, a, hi, hs, ht⟩
      exact ⟨_, a, by simpa using hi, hs, ht⟩
  have hpos' (u : Fin k → ℝ) (i : Fin k) (hi : u i = 0) := by
    have h := hpos (j.insertNth c u) (j.succAbove i) (by simpa using hi)
    simpa only [← Fin.insertNth_update] using h
  have hsm' : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => F (j.insertNth c x.1) x.2 := by
    refine hsm.comp (f := fun x : (Fin k → ℝ) × ℝ => (j.insertNth c x.1, x.2))
      (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd)
    cases i using Fin.succAboveCases j with
    | x => simpa using contDiff_const
    | p i => simpa using contDiff_pi.1 contDiff_fst i
  refine ⟨⟨F (j.insertNth c 0), fun i => K.branch (j.succAbove i),
      hsm'.comp ((contDiff_const (c := (0 : Fin k → ℝ))).prodMk contDiff_id), hder _,
      fun s t => (heq' 0 s t).trans (by simp),
      fun i a i' a' hb => ⟨Fin.succAbove_right_injective (K.branch_injective' _ _ _ _ hb).1,
        (K.branch_injective' _ _ _ _ hb).2⟩,
      fun i => K.branch_lt' _,
      fun i i' h => K.branch_strictMono' (Fin.strictMono_succAbove j h),
      fun i => ?_, R, hR _⟩, by simp, hsm', fun _ => rfl, fun u => hder _,
    ⟨R, fun u => hR _⟩, heq', hpos'⟩
  have h := (Vassiliev.linearIndependent_of_tripleProduct_ne_zero (hpos' 0 i rfl).ne').comp
    ![(0 : Fin 3), 1] (by decide)
  convert h using 1
  ext a
  fin_cases a <;> rfl

/-- The alternating sum over the complete resolutions splits over any double point. -/
theorem sum_insertNth (j : Fin (k + 1)) (f : (Fin (k + 1) → Bool) → A) :
    ∑ ε : Fin (k + 1) → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card • f ε =
      (∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card •
        f (j.insertNth true ε)) -
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card •
        f (j.insertNth false ε) := by
  have hs {m : ℕ} (ε : Fin m → Bool) : (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card =
      ∏ i, if ε i = false then (-1 : ℤ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hs]
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) j), Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [Fin.prod_univ_succAbove _ j, Fin.insertNthEquiv]

/-- An invariant of long knots has the same alternating sum over all resolutions of a singular
long knot. -/
theorem sum_eq_of_isResolution {v : LongKnot → A}
    (hv : ∀ L L' : LongKnot, L.Isotopic L' → v L = v L')
    {K : SingularLongKnot k} {T T' : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T)
    (hT' : K.IsResolution T') :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card • v (T ε) =
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card • v (T' ε) :=
  Finset.sum_congr rfl fun ε _ => by rw [hv _ _ (K.isotopic_of_isResolution hT hT' ε)]

/-- The alternating sum over the complete resolutions extends an invariant of long knots by the
Vassiliev skein relation. -/
theorem isExtension_sum {v : LongKnot → A} (hv : ∀ L L' : LongKnot, L.Isotopic L' → v L = v L')
    (T : ∀ k, SingularLongKnot k → (Fin k → Bool) → LongKnot)
    (hT : ∀ k K, SingularLongKnot.IsResolution K (T k K)) :
    IsExtension v fun k K => ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card • v (T k K ε) := by
  constructor
  · intro K L h
    obtain ⟨F, hF, hTF⟩ := hT 0 K
    have e (ε) : T 0 K ε = L := LongKnot.ext fun t => by
      rw [hTF, ← h, ← hF.2.1]
      congr 1
      exact Subsingleton.elim _ _
    simp [e]
  · intro k K F j K₁ K₀ hF h₁ h₀
    have hc (ε : Fin (k + 1) → Bool) (i) : corner ε i ≠ 0 := by cases h : ε i <;> simp [corner, h]
    have hres : K.IsResolution fun ε => hF.knot (corner ε) (hc ε) := ⟨F, hF, fun _ _ => rfl⟩
    have key (b : Bool) (K' : SingularLongKnot k)
        (hK' : K'.toFun = F (Pi.single j (if b then 1 else -1))) :
        K'.IsResolution fun ε => hF.knot (corner (j.insertNth b ε)) (hc _) := by
      obtain ⟨K'', h, hF'⟩ := exists_isUnfolding_insertNth hF j
        (c := if b then 1 else -1) (by cases b <;> simp)
      obtain rfl : K'' = K' := ext_toFun (h.trans hK'.symm)
      refine ⟨_, hF', fun ε t => ?_⟩
      change F _ t = F _ t
      congr 1
      ext i
      cases i using Fin.succAboveCases j <;> simp [corner]
    rw [sum_eq_of_isResolution hv (hT _ K) hres, sum_insertNth j,
      sum_eq_of_isResolution hv (hT _ K₁) (key true K₁ h₁),
      sum_eq_of_isResolution hv (hT _ K₀) (key false K₀ h₀)]

/-- The values on long knots and the Vassiliev skein relation determine an extension. -/
theorem IsExtension.unique {v : LongKnot → A} {w w' : ∀ k, SingularLongKnot k → A}
    (h : IsExtension v w) (h' : IsExtension v w') : w = w' := by
  funext k
  induction k with
  | zero =>
    funext K
    let L : LongKnot := ⟨K.toFun, K.contDiff', K.deriv_ne_zero', fun s t hst =>
      ((K.eq_iff' s t).1 hst).resolve_right fun ⟨j, _⟩ => j.elim0, K.eq_line'⟩
    rw [h.eq_of_toFun_eq K L rfl, h'.eq_of_toFun_eq K L rfl]
  | succ k ih =>
    funext K
    obtain ⟨T, F, hF, -⟩ := K.exists_isResolution
    obtain ⟨K₁, h₁, -⟩ := exists_isUnfolding_insertNth hF 0 one_ne_zero
    obtain ⟨K₀, h₀, -⟩ := exists_isUnfolding_insertNth hF 0 (neg_ne_zero.2 one_ne_zero)
    rw [h.skein k K F 0 K₁ K₀ hF h₁ h₀, h'.skein k K F 0 K₁ K₀ hF h₁ h₀, ih]

/-- An invariant of long knots has exactly one extension to singular long knots by the Vassiliev
skein relation. -/
theorem existsUnique_isExtension {v : LongKnot → A}
    (hv : ∀ L L' : LongKnot, L.Isotopic L' → v L = v L') : ∃! w, IsExtension v w := by
  choose T hT using fun (k : ℕ) (K : SingularLongKnot k) => K.exists_isResolution
  exact ⟨_, isExtension_sum hv T hT, fun w h => h.unique (isExtension_sum hv T hT)⟩

/-- A Vassiliev invariant of order at most `d` is an invariant of long knots whose extension by the
Vassiliev skein relation vanishes on the singular long knots with more than `d` double points. -/
theorem isVassilievOfOrderLE_iff (d : ℕ) (v : LongKnot → A) :
    LongKnot.IsVassilievOfOrderLE d v ↔ (∀ L L' : LongKnot, L.Isotopic L' → v L = v L') ∧
      ∃ w, IsExtension v w ∧ ∀ k K, d < k → w k K = 0 := by
  choose T hT using fun (k : ℕ) (K : SingularLongKnot k) => K.exists_isResolution
  constructor
  · intro h
    exact ⟨h.1, _, isExtension_sum h.1 T hT, fun k K hk => h.2 k K _ hk (hT k K)⟩
  · rintro ⟨hv, w, hw, h0⟩
    refine ⟨hv, fun k K T' hk hT' => ?_⟩
    rw [sum_eq_of_isResolution hv hT' (hT k K), ← h0 k K hk, hw.unique (isExtension_sum hv T hT)]

end Checks.VassilievExtension
