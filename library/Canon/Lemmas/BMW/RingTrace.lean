import Canon.Lemmas.BMW.ClosureTrace
import Canon.Lemmas.LinkPoly.KauffmanClosure

/-!
# The Markov trace over rings with invertible loop value

`Canon.Lemmas.BMW.KauffmanTrace` obtains a Markov family on the tower of Birman–Murakami–Wenzl
algebras over a field from Kauffman's invariant of regular isotopy.  This file does the same over
every commutative ring in which the loop value is a unit `δ`.

## Main results

* `BMWAlgebraB.IsMarkovFamily.shifted_of_unit`, `BMWAlgebraB.isMarkovFamily_extendDown`: a Markov
  family is the same as a family indexed from one strand on with the properties of a Markov trace
  written with the inverse of the loop value.
* `BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda_of_unit`: the Markov family of a function
  on link diagrams with the properties of Kauffman's invariant.
* `BMWAlgebraB.IsMarkovFamily.apply_closureDiagram_of_isUnit`: every Markov family computes every
  such function on closed braids.
-/

namespace BMWAlgebraB

open Braid Diagram LinkPoly

section Shifted

variable {R : Type*} [CommRing R] {a z δ : Rˣ} (hδ : (δ : R) = delta a z)
include hδ

/-- If the loop value is a unit `δ`, a Markov family, read from one strand on, has the properties
of a Markov trace in the form with the inverse of the loop value. -/
theorem IsMarkovFamily.shifted_of_unit {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] R}
    (h : IsMarkovFamily a z τ) :
    τ 1 1 = 1 ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x) = τ (n + 1) x) ∧
      (∀ (n : ℕ) (x y : BMWAlgebraB R a z (n + 1)), τ (n + 1) (x * y) = τ (n + 1) (y * x)) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
          (a : R) * (δ⁻¹ : Rˣ) * τ (n + 1) x ∧
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
          (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * τ (n + 1) x) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1))) =
          (δ⁻¹ : Rˣ) * τ (n + 1) x) := by
  refine ⟨h.one, fun n x => h.tower (n + 1) x, fun n x y => h.comm (n + 1) x y,
    fun n x => ⟨?_, ?_⟩, fun n x => ?_⟩
  · have := h.mul_g n x
    rw [← hδ, smul_eq_mul, smul_eq_mul] at this
    rw [mul_assoc, mul_left_comm, ← this, Units.inv_mul_cancel_left]
  · have := h.mul_g_inv n x
    rw [← hδ, smul_eq_mul, smul_eq_mul] at this
    rw [mul_assoc, mul_left_comm, ← this, Units.inv_mul_cancel_left]
  · have := h.mul_e n x
    rw [← hδ, smul_eq_mul] at this
    rw [← this, Units.inv_mul_cancel_left]

omit hδ in
/-- A family of linear maps on the algebras on one strand or more, extended to the algebra on no
strand through the standard map of the tower. -/
def extendDown (tr : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R) :
    ∀ n : ℕ, BMWAlgebraB R a z n →ₗ[R] R
  | 0 => tr 0 ∘ₗ (incl a z (Nat.le_succ 0)).toLinearMap
  | n + 1 => tr n

/-- If the loop value is a unit `δ`, a family of linear maps on the algebras on one strand or more
that has the properties of a Markov trace, in the form with the inverse of the loop value, extends
to a Markov family. -/
theorem isMarkovFamily_extendDown {tr : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R}
    (h : tr 0 1 = 1 ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x) = tr n x) ∧
      (∀ (n : ℕ) (x y : BMWAlgebraB R a z (n + 1)), tr n (x * y) = tr n (y * x)) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
          (a : R) * (δ⁻¹ : Rˣ) * tr n x ∧
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
          (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * tr n x) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1))) =
          (δ⁻¹ : Rˣ) * tr n x)) :
    IsMarkovFamily a z (extendDown tr) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact h2 n x
  · cases n with
    | zero =>
      change tr 0 (incl a z (Nat.le_succ 0) (x * y)) = tr 0 (incl a z (Nat.le_succ 0) (y * x))
      rw [map_mul (incl a z (Nat.le_succ 0)), map_mul (incl a z (Nat.le_succ 0)), h3]
    | succ n => exact h3 n x y
  · change delta a z • tr (n + 1) _ = (a : R) • tr n x
    rw [(h4 n x).1, ← hδ, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc,
      Units.inv_mul_cancel_left]
  · change delta a z • tr (n + 1) _ = ((a⁻¹ : Rˣ) : R) • tr n x
    rw [(h4 n x).2, ← hδ, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc,
      Units.inv_mul_cancel_left]
  · change delta a z • tr (n + 1) _ = tr n x
    rw [h5 n x, ← hδ, smul_eq_mul, Units.mul_inv_cancel_left]

end Shifted

section Family

variable {R : Type*} [CommRing R] {a z δ : Rˣ}

/-- Functions `F n` on the braid words on `n` strands that satisfy, for every `n`, the hypotheses
of `exists_linearMap_of_wordFunction`, take the value `1` on the empty word on one strand, are
multiplied by the loop value when a strand is added, and by `a` or `a⁻¹` when a strand and a
last crossing are added, are the values on braids of a Markov family, up to the powers of the
loop value, if this value is a unit `δ`. -/
theorem exists_isMarkovFamily_of_wordFunctions_of_unit (hδ : (δ : R) = delta a z)
    (F : ∀ n : ℕ, List (Fin (n - 1) × Bool) → R)
    (H : ∀ n : ℕ, Fin (n - 1) → List (Fin (n - 1) × Bool) → R)
    (hrot : ∀ n u v, F n (u ++ v) = F n (v ++ u))
    (hcancel : ∀ n v i b, F n (v ++ [(i, b), (i, !b)]) = F n v)
    (hfar : ∀ n v (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      F n (v ++ [(i, true), (j, true)]) = F n (v ++ [(j, true), (i, true)]))
    (hbraid : ∀ n v (i j : Fin (n - 1)), j.val = i.val + 1 →
      F n (v ++ [(i, true), (j, true), (i, true)]) =
        F n (v ++ [(j, true), (i, true), (j, true)]))
    (hskein : ∀ n v i,
      F n (v ++ [(i, true)]) + F n (v ++ [(i, false)]) = (z : R) * (F n v + H n i v))
    (hkink : ∀ n v i, H n i (v ++ [(i, true)]) = ((a⁻¹ : Rˣ) : R) * H n i v)
    (hkink' : ∀ n v (i j : Fin (n - 1)) (c : Bool), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      H n i (v ++ [(i, true), (j, c)]) + H n i (v ++ [(i, false), (j, c)]) =
        (z : R) * (H n i (v ++ [(j, c)]) + (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * H n i v))
    (hone : F 1 [] = 1)
    (htower : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
      F (n + 1 + 1) (w.map fun x =>
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) x.1, x.2)) =
        delta a z * F (n + 1) w)
    (hstab : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (b : Bool),
      F (n + 1 + 1) (((w.map fun x =>
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) x.1, x.2)) :
          List (Fin (n + 1 + 1 - 1) × Bool)) ++
            ([(Fin.last n, b)] : List (Fin (n + 1 + 1 - 1) × Bool))) =
        (if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * F (n + 1) w) :
    ∃ τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] R, IsMarkovFamily a z τ ∧
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
          (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1)) =
            ((δ⁻¹ : Rˣ) : R) ^ n * F (n + 1) w := by
  choose T hT using fun n : ℕ => exists_linearMap_of_wordFunction a z (F (n + 1))
    (hrot (n + 1)) (hcancel (n + 1)) (H (n + 1)) (hfar (n + 1)) (hbraid (n + 1))
    (hskein (n + 1)) (hkink (n + 1)) (hkink' (n + 1))
  have htr : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
      (((δ⁻¹ : Rˣ) : R) ^ n • T n) ((ofBraid a z (n + 1)
        (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ) :
          BMWAlgebraB R a z (n + 1)) = ((δ⁻¹ : Rˣ) : R) ^ n * F (n + 1) w := by
    intro n w
    rw [LinearMap.smul_apply, hT, smul_eq_mul]
  have hg : ∀ (n : ℕ) (b : Bool) (x : BMWAlgebraB R a z (n + 1)),
      (((δ⁻¹ : Rˣ) : R) ^ (n + 1) • T (n + 1)) (incl a z (Nat.le_succ (n + 1)) x *
        ((ofBraid a z (n + 1 + 1) (BraidGroup.mk (n + 1 + 1)
          (FreeGroup.mk [((Fin.last n : Fin (n + 1 + 1 - 1)), b)])) :
          (BMWAlgebraB R a z (n + 1 + 1))ˣ) : BMWAlgebraB R a z (n + 1 + 1))) =
        (if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * (δ⁻¹ : Rˣ) *
          (((δ⁻¹ : Rˣ) : R) ^ n • T n) x := by
    intro n b x
    have key : (((δ⁻¹ : Rˣ) : R) ^ (n + 1) • T (n + 1)) ∘ₗ
        LinearMap.mulRight R ((ofBraid a z (n + 1 + 1) (BraidGroup.mk (n + 1 + 1)
          (FreeGroup.mk [((Fin.last n : Fin (n + 1 + 1 - 1)), b)])) :
            (BMWAlgebraB R a z (n + 1 + 1))ˣ) :
            BMWAlgebraB R a z (n + 1 + 1)) ∘ₗ (incl a z (Nat.le_succ (n + 1))).toLinearMap =
        ((if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * ((δ⁻¹ : Rˣ) : R)) •
          (((δ⁻¹ : Rˣ) : R) ^ n • T n) := by
      apply linearMap_ext_ofBraid
      intro w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
      rw [incl_ofBraid_mk, ← ofBraid_mk_append, htr, hstab, LinearMap.smul_apply, htr,
        smul_eq_mul, pow_succ]
      ring
    exact LinearMap.congr_fun key x
  have htow : ∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
      (((δ⁻¹ : Rˣ) : R) ^ (n + 1) • T (n + 1)) (incl a z (Nat.le_succ (n + 1)) x) =
        (((δ⁻¹ : Rˣ) : R) ^ n • T n) x := by
    intro n x
    have key : (((δ⁻¹ : Rˣ) : R) ^ (n + 1) • T (n + 1)) ∘ₗ
        (incl a z (Nat.le_succ (n + 1))).toLinearMap = ((δ⁻¹ : Rˣ) : R) ^ n • T n := by
      apply linearMap_ext_ofBraid
      intro w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [incl_ofBraid_mk, htr, htower, htr, pow_succ, ← hδ, mul_assoc,
        Units.inv_mul_cancel_left]
    exact LinearMap.congr_fun key x
  refine ⟨extendDown fun n => ((δ⁻¹ : Rˣ) : R) ^ n • T n,
    isMarkovFamily_extendDown hδ ⟨?_, htow, ?_, ?_, ?_⟩, fun n w => htr n w⟩
  · rw [← ofBraid_mk_nil a z, htr, hone, pow_zero, mul_one]
  · intro n x y
    have step : ∀ (v : List (Fin (n + 1 - 1) × Bool)) (x : BMWAlgebraB R a z (n + 1)),
        (((δ⁻¹ : Rˣ) : R) ^ n • T n) (x * ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1)
          (FreeGroup.mk v)) : (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1))) =
        (((δ⁻¹ : Rˣ) : R) ^ n • T n) (((ofBraid a z (n + 1) (BraidGroup.mk (n + 1)
          (FreeGroup.mk v)) : (BMWAlgebraB R a z (n + 1))ˣ) :
            BMWAlgebraB R a z (n + 1)) * x) := by
      intro v x
      have key : (((δ⁻¹ : Rˣ) : R) ^ n • T n) ∘ₗ LinearMap.mulRight R
          ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk v)) :
            (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1)) =
          (((δ⁻¹ : Rˣ) : R) ^ n • T n) ∘ₗ LinearMap.mulLeft R
            ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk v)) :
              (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1)) := by
        apply linearMap_ext_ofBraid
        intro u
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
        rw [← ofBraid_mk_append, ← ofBraid_mk_append, htr, htr, hrot]
      have := LinearMap.congr_fun key x
      simpa using this
    have key : (((δ⁻¹ : Rˣ) : R) ^ n • T n) ∘ₗ LinearMap.mulLeft R x =
        (((δ⁻¹ : Rˣ) : R) ^ n • T n) ∘ₗ LinearMap.mulRight R x := by
      apply linearMap_ext_ofBraid
      intro v
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      exact step v x
    have := LinearMap.congr_fun key y
    simpa using this
  · intro n x
    have h1 := hg n true x
    have h2 := hg n false x
    rw [ofBraid_mk_singleton_true] at h1
    rw [ofBraid_mk_singleton_false] at h2
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    exact ⟨h1, h2⟩
  · intro n x
    have h1 := hg n true x
    have h2 := hg n false x
    rw [ofBraid_mk_singleton_true] at h1
    rw [ofBraid_mk_singleton_false] at h2
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    have h3 := htow n x
    have hd : (δ : R) = ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((z⁻¹ : Rˣ) : R) - 1 := hδ
    rw [e_eq, mul_sub, mul_one, mul_smul_comm, mul_add, map_sub, map_smul, map_add, h1, h2, h3,
      smul_eq_mul]
    linear_combination (-((δ⁻¹ : Rˣ) : R) * (((δ⁻¹ : Rˣ) : R) ^ n • T n) x) * hd +
      (((δ⁻¹ : Rˣ) : R) ^ n • T n) x * δ.inv_mul

end Family

section Kauffman

variable {R : Type*} [CommRing R] {a z : Rˣ}

/-- The relation between the loop value and the parameters. -/
theorem val_mul_delta (a z : Rˣ) : (z : R) * delta a z = (a : R) + ((a⁻¹ : Rˣ) : R) - (z : R) := by
  unfold delta
  rw [mul_sub, mul_one, mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- **The Markov family of Kauffman's invariant.** If the loop value is a unit `δ`, a function `Λ`
with the properties of Kauffman's invariant of regular isotopy gives a Markov family whose value
at the image of a braid on `n + 1` strands is `δ⁻ⁿ` times the value of `Λ` on the closure diagram
of a word of the braid. -/
theorem exists_isMarkovFamily_of_isKauffmanLambda_of_unit {δ : Rˣ} (hδ : (δ : R) = delta a z)
    {Λ : PD → R} (hΛ : IsKauffmanLambda a (z : R) Λ) :
    ∃ τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] R, IsMarkovFamily a z τ ∧
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
          (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1)) =
            ((δ⁻¹ : Rˣ) : R) ^ n * Λ (closureDiagram w) := by
  have hs := hΛ.isKauffmanSkein
  have hκ : (-1 : R) * (-1) = 1 := by ring
  have hzδ : (a : R) - (-1) * ((a⁻¹ : Rˣ) : R) + (-1) * (z : R) = (z : R) * delta a z := by
    rw [val_mul_delta]
    ring
  have hreg : IsLeftRegular ((a : R) - (-1) * ((a⁻¹ : Rˣ) : R) + (-1) * (z : R)) := by
    rw [hzδ, ← hδ]
    exact (z.isUnit.mul δ.isUnit).isRegular.left
  refine exists_isMarkovFamily_of_wordFunctions_of_unit hδ (fun n w => Λ (closureDiagram w))
    (fun n i v => Λ (cupCapClosure v i))
    (fun n u v => apply_closureDiagram_append_comm hΛ.planarForm.1 u v)
    (fun n v i b => apply_closureDiagram_cancel hΛ.planarForm.1 v i b)
    (fun n v i j hij => apply_closureDiagram_swap hΛ.planarForm.1 v i j hij)
    (fun n v i j hij => apply_closureDiagram_braid hΛ.planarForm.1 v i j hij.symm)
    (fun n v i => ?_)
    (fun n v i => hs.cupCapClosure_append_self hκ v i)
    (fun n v i j c hij => ?_)
    (hΛ.2.1 _ rfl (by decide))
    (fun n w => ?_) (fun n w b => ?_)
  · have h := hs.closureDiagram_skein v i
    linear_combination h
  · have h := hs.cupCapClosure_skein hκ hreg v i j c hij
    linear_combination h
  · have h := hs.closureDiagram_succWord w (Fin.last n) rfl
    rw [hzδ, mul_assoc] at h
    exact z.isUnit.mul_left_cancel h
  · exact hs.closureDiagram_succWord_append w (Fin.last n) rfl b

/-- **Markov families compute Kauffman's invariant.** If the loop value `δ` is invertible, then for
every Markov family `τ` and every function `Λ` with the properties of Kauffman's invariant of
regular isotopy, the value of `Λ` on the closure diagram of a braid word on `n + 1` strands is
`δⁿ` times the value of `τ` at the image of the braid. -/
theorem IsMarkovFamily.apply_closureDiagram_of_isUnit (hδ : IsUnit (delta a z))
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] R} (hτ : IsMarkovFamily a z τ) {Λ : PD → R}
    (hΛ : IsKauffmanLambda a (z : R) Λ) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    Λ (closureDiagram w) = delta a z ^ n *
      τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
        (BMWAlgebraB R a z (n + 1))ˣ) : BMWAlgebraB R a z (n + 1)) := by
  obtain ⟨τ', hτ', h⟩ := exists_isMarkovFamily_of_isKauffmanLambda_of_unit hδ.unit_spec hΛ
  rw [hτ.ext_of_isUnit hδ hτ', h, ← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]

end Kauffman

end BMWAlgebraB
