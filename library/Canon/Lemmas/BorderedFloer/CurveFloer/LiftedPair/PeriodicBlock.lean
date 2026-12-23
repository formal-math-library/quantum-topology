/-
The block of a class of crossings with a common period.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicLunes

/-!
# The block of a periodic class

If a shift `a` generates the shifts that fix a label and the crossings with this label form a
periodic walk whose lunes are the bigons and that moves by `a` in one period, then the block of the
class is, up to conjugation by transports, the twisted complex of the walk, with one period back
weighted by the transport along `-a`.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.finrank_homology_classMatrix_of_walk`
-/

open Matrix Module Set
open BorderedFloer.CurvePairing
open scoped Kronecker

noncomputable section

namespace BorderedFloer.CurveFloer

variable {c c' : DecoratedCurve}

/-- A transport along `n` and one back along it cancel. -/
theorem finrank_ker_one_add_transport_neg (n : ℤ × ℤ) :
    finrank (ZMod 2) (LinearMap.ker (1 + transport c c' (-n)).vecMulLinear) =
      finrank (ZMod 2) (LinearMap.ker (1 + transport c c' n).vecMulLinear) := by
  let e : (Fin c'.rank × Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank × Fin c.rank → ZMod 2) :=
    LinearEquiv.ofLinearMap (transport c c' n).vecMulLinear (transport c c' (-n)).vecMulLinear
      (LinearMap.ext fun v => by
        simp [vecMul_vecMul, ← transport_add])
      (LinearMap.ext fun v => by
        simp [vecMul_vecMul, ← transport_add])
  have h : LinearMap.ker (1 + transport c c' n).vecMulLinear =
      (LinearMap.ker (1 + transport c c' (-n)).vecMulLinear).comap
        (e : (Fin c'.rank × Fin c.rank → ZMod 2) →ₗ[ZMod 2]
          (Fin c'.rank × Fin c.rank → ZMod 2)) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe, vecMulLinear_apply, e,
      LinearEquiv.coe_ofLinearMap]
    rw [vecMul_vecMul, Matrix.mul_add, Matrix.mul_one, ← transport_add, add_neg_cancel,
      transport_zero, add_comm]
  rw [h]
  exact (e.ofSubmodule' _).finrank_eq.symm

/-- The homology of a complex has the dimension of the cycles less that of the boundaries. -/
theorem finrank_homology_add_finrank_range {X : Type*} [Fintype X] {D : Matrix X X (ZMod 2)}
    (hD : D * D = 0) :
    finrank (ZMod 2) (homology D.vecMulLinear) + finrank (ZMod 2) (LinearMap.range D.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.ker D.vecMulLinear) := by
  have hle : LinearMap.range D.vecMulLinear ≤ LinearMap.ker D.vecMulLinear := by
    rintro _ ⟨v, rfl⟩
    simp [vecMul_vecMul, hD]
  rw [← (Submodule.submoduleOfEquivOfLe hle).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

namespace LiftedPair

variable {X : Type*} [Fintype X]

/-- Transports along shifts of the two ends conjugate a Kronecker product entry by entry. -/
theorem shiftTransport_kronecker_apply (f h : X → ℤ × ℤ) (A : Matrix X X (ZMod 2))
    (N : Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2))
    (x y : X) (i j : Fin c'.rank × Fin c.rank) :
    (shiftTransport (c := c) (c' := c') f * (A ⊗ₖ N) *
        shiftTransport (c := c) (c' := c') h) (x, i) (y, j) =
      A x y * (transport c c' (f x) * N * transport c c' (h y)) i j := by
  have hleft : ∀ k, (shiftTransport (c := c) (c' := c') f * (A ⊗ₖ N)) (x, i) (y, k) =
      A x y * (transport c c' (f x) * N) i k := fun k => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x
      (fun z _ hz => by simp [shiftTransport, hz.symm]) (by simp), Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [shiftTransport, mul_left_comm]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y
    (fun z _ hz => by simp [shiftTransport, hz]) (by simp),
    Matrix.mul_apply (M := transport c c' (f x) * N), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [shiftTransport, hleft, mul_assoc]

/-- Transports along opposite shifts are inverse. -/
theorem shiftTransport_mul_neg [DecidableEq X] (f : X → ℤ × ℤ) :
    shiftTransport f * shiftTransport (fun x => -f x) =
      (1 : Matrix (X × (Fin c'.rank × Fin c.rank)) (X × (Fin c'.rank × Fin c.rank)) (ZMod 2)) := by
  classical
  have h := shiftTransport_kronecker_apply (c := c) (c' := c') f (fun x => -f x)
    (1 : Matrix X X (ZMod 2)) 1
  rw [one_kronecker_one, Matrix.mul_one] at h
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [h, Matrix.mul_one, ← transport_add]
  rcases eq_or_ne x y with rfl | hxy
  · rw [add_neg_cancel, transport_zero, Matrix.one_apply_eq, one_mul]
    simp [Matrix.one_apply]
  · simp [hxy]

variable {L : LiftedPair c.curve c'.curve} [Fintype (intersectionParameters c.curve c'.curve)]

open Classical in
/-- **The block of a periodic class** has twice as much homology as the transport along the period
has fixed vectors. -/
theorem finrank_homology_classMatrix_of_walk {g : FreeGroup (Fin 2)} {a : ℤ × ℤ} (ha : a ≠ 0)
    (hg : L.fixer g = AddSubgroup.zmultiples a) {p : ℕ} {w : ℤ → ℝ} (hw : IsPeriodicWalk w p)
    (z : ℤ ≃ L.liftCrossings g)
    (hz : ∀ t, (z (t + 2 * p) : ℝ × ℝ) = z t + latticePoint a)
    (hbigon : ∀ t t', IsBigon c.curve c'.curve (z t).1.1 (z t').1.1 (z t).1.2 (z t').1.2 ↔
      LuneBetween w t t') :
    finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      2 * finrank (ZMod 2) (LinearMap.ker (1 + transport c c' a).vecMulLinear) := by
  obtain ⟨γ, e, hγ, he, hγe, heγ⟩ := hw.exists_cuts
  -- whole periods of the walk
  have hzk : ∀ t k : ℤ, (z (t + 2 * p * k) : ℝ × ℝ) = z t + latticePoint (k • a) := by
    intro t k
    induction k with
    | zero => simp [PuncturedTorus.latticePoint_zero]
    | succ k ih =>
      rw [show t + 2 * (p : ℤ) * ((k : ℤ) + 1) = t + 2 * p * k + 2 * p by ring, hz, ih, add_zsmul,
        one_zsmul, PuncturedTorus.latticePoint_add, add_assoc]
    | pred k ih =>
      have h := hz (t + 2 * p * (-(k : ℤ) - 1))
      rw [show t + 2 * (p : ℤ) * (-(k : ℤ) - 1) + 2 * p = t + 2 * p * (-(k : ℤ)) by ring, ih] at h
      rw [sub_zsmul, one_zsmul, PuncturedTorus.latticePoint_add,
        PuncturedTorus.latticePoint_neg, ← add_assoc, h]
      abel
  have hblock : ∀ x : Block w γ, ∃ X : L.cosetCrossings g, ∃ j : ℤ,
      (lift X : ℝ × ℝ) + latticePoint (j • a) = z x.time := fun x => by
    obtain ⟨X, k, hk, h⟩ := exists_lift_add (z x.time)
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ▸ hk)
    exact ⟨X, j, h⟩
  choose f j hf using hblock
  have hlift : ∀ x k, (lift (f x) : ℝ × ℝ) + latticePoint (k • a) =
      z (x.time + 2 * p * (k - j x)) := fun x k => by
    rw [hzk, ← hf, sub_zsmul, PuncturedTorus.latticePoint_add,
      PuncturedTorus.latticePoint_neg]
    abel
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => (hw.bijective_time hγ).1 ?_, fun X => ?_⟩
    · have e₁ := hlift x 0
      rw [h, hlift y 0] at e₁
      have e₂ := z.injective (Subtype.ext e₁)
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨j y - j x, by push_cast; linarith⟩
    · obtain ⟨t, ht⟩ := z.surjective (lift X)
      obtain ⟨x, hx⟩ := (hw.bijective_time hγ).2 ((t : ℤ) : ZMod (2 * p))
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hx
      push_cast at hq
      refine ⟨x, (eq_of_lift_add (j := j x • a) (k := -q • a) ?_).1⟩
      rw [hf, ← ht, ← hzk]
      congr 3
      linarith
  have : Fintype (Block w γ) := Fintype.ofInjective f hbij.1
  let E : Block w γ ≃ L.cosetCrossings g := Equiv.ofBijective f hbij
  let u : Block w γ → ℤ × ℤ := fun x => shift (f x) + j x • a
  set M := transport c c' (-a) with hM
  obtain ⟨hsq, hker⟩ := hw.twisted_mul_self_and_finrank_ker hγ he hγe heγ M
  set d := periodicLunes w p γ 0 ⊗ₖ
    (1 : Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2)) +
      periodicLunes w p γ (-1) ⊗ₖ M with hd
  have key : (L.classMatrix g).submatrix (E.prodCongr (Equiv.refl _)) (E.prodCongr (Equiv.refl _)) =
      shiftTransport (fun x => -u x) * d * shiftTransport u := by
    ext ⟨x, i⟩ ⟨y, l⟩
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, shiftTransport_kronecker_apply,
      shiftTransport_kronecker_apply]
    simp only [classMatrix, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id, E, Equiv.ofBijective_apply]
    rw [bigonMatrix_apply_of_fixer_eq_zmultiples ha hg,
      finsum_eq_sum_of_support_subset _ (s := {j y - j x, j y - j x - 1}) ?_,
      Finset.sum_pair (by omega)]
    · have hb : ∀ k, IsBigon c.curve c'.curve (lift (f x) : ℝ × ℝ).1
          ((lift (f y) : ℝ × ℝ) + latticePoint (k • a)).1 (lift (f x) : ℝ × ℝ).2
          ((lift (f y) : ℝ × ℝ) + latticePoint (k • a)).2 ↔
          periodicLunes w p γ (k - j y + j x) x y ≠ 0 := fun k => by
        have h0 := hlift x 0
        rw [zero_zsmul, PuncturedTorus.latticePoint_zero, add_zero] at h0
        rw [h0, hlift y k, hbigon, periodicLunes_ne_zero_iff,
          ← hw.luneBetween_add_iff (x.time + 2 * p * (0 - j x)) _ (j x)]
        exact Eq.to_iff (congrArg₂ (LuneBetween w) (by ring) (by ring))
      have hentry : ∀ q k : ℤ, k = q + j y - j x →
          (if IsBigon c.curve c'.curve (lift (f x) : ℝ × ℝ).1
              ((lift (f y) : ℝ × ℝ) + latticePoint (k • a)).1 (lift (f x) : ℝ × ℝ).2
              ((lift (f y) : ℝ × ℝ) + latticePoint (k • a)).2 then
            (transport c c' (-shift (f x)) * transport c c' (k • a) *
              transport c c' (shift (f y))) i l else 0) =
          periodicLunes w p γ q x y *
            (transport c c' (-u x) * transport c c' (q • a) * transport c c' (u y)) i l := by
        intro q k hk
        rw [← transport_add, ← transport_add, ← transport_add, ← transport_add,
          show -shift (f x) + k • a + shift (f y) = -u x + q • a + u y by
            simp only [u, hk, add_zsmul, sub_zsmul]; abel]
        by_cases h0 : periodicLunes w p γ q x y = 0
        · rw [if_neg (by rw [hb, show k - j y + j x = q by omega]; exact not_not.2 h0), h0,
            zero_mul]
        · rw [if_pos (by rw [hb, show k - j y + j x = q by omega]; exact h0),
            (Fin.eq_one_of_ne_zero _ h0 : periodicLunes w p γ q x y = 1)]
          exact (one_mul (M := ZMod 2) _).symm
      rw [hentry 0 _ (by ring), hentry (-1) _ (by ring), zero_zsmul, transport_zero, neg_one_zsmul]
    · intro k hk
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      obtain ⟨hk, -⟩ := hk
      have h0 := hlift x 0
      rw [zero_zsmul, PuncturedTorus.latticePoint_zero, add_zero] at h0
      rw [h0, hlift y k, hbigon, ← hw.luneBetween_add_iff _ _ (j x)] at hk
      have hne : periodicLunes w p γ (k - j y + j x) x y ≠ 0 := periodicLunes_ne_zero_iff.2
        ((Eq.to_iff (congrArg₂ (LuneBetween w) (by ring) (by ring))).1 hk)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hw.periodicLunes_cases hγ he hγe heγ hne with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [← finrank_homology_submatrix (E.prodCongr (Equiv.refl _)), key,
    finrank_homology_conj (shiftTransport_mul_neg u), ← finrank_ker_one_add_transport_neg, ← hM]
  have := finrank_homology_add_finrank_range hsq
  omega

end LiftedPair

end BorderedFloer.CurveFloer
