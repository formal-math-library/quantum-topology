/-
Best approximation of a tuple in SU(2) by the conjugates of another one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Chart
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# Nearest conjugates of tuples in `SU(2)`

For tuples `x`, `y` in `SU(2)` one looks for the conjugate `z` of `y` nearest to `x`, in other words
with the largest agreement `∑ Re tr (zₚ xₚ†)`.  A pair `(x, z)` is close when `z` is the only such
conjugate and the critical point is nondegenerate, with both tuples irreducible.  Closeness is
symmetric and invariant under simultaneous conjugation; every irreducible tuple is close to itself.
Near a close pair the nearest conjugate depends smoothly on the entries.  This is what lifts a small
isotopy of the classes to one of the tuples.

## Main results

* `Casson.HeegaardLift.IsClose.symm`, `Casson.HeegaardLift.IsClose.conj`
* `Casson.HeegaardLift.IsClose.eq_of_conjugate`
* `Casson.HeegaardLift.IsClose.exists_smooth_nearest`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard
open Canon.CharacterVariety (agreement sliceMap orbitSlice tupleCoe conjTuple ofCoords toCoords
  nearOne nearOneMatrix self_mul_star_suTwo star_mul_self_suTwo ofCoordsCLM starCLM)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The matrices of a conjugated tuple. -/
theorem tupleCoe_conjugate (k : SUTwoGroup) (x : SUTwoTuple ι) :
    tupleCoe (conjugate k x) = conjTuple k x := by
  funext p
  simp [tupleCoe, conjTuple, conjugate, CassonHeegaard.coe_inv]

omit [Fintype ι] in
/-- Conjugating twice is conjugating by the product. -/
theorem conjugate_conjugate (k l : SUTwoGroup) (x : SUTwoTuple ι) :
    conjugate k (conjugate l x) = conjugate (k * l) x :=
  funext fun i => by simp [conjugate, mul_assoc]

omit [Fintype ι] in
/-- Conjugation by the unit does nothing. -/
theorem conjugate_one (x : SUTwoTuple ι) : conjugate 1 x = x :=
  funext fun i => by simp [conjugate]

omit [Fintype ι] in
/-- Conjugation is undone by the inverse. -/
theorem conjugate_inv_conjugate (k : SUTwoGroup) (x : SUTwoTuple ι) :
    conjugate k⁻¹ (conjugate k x) = x := by
  rw [conjugate_conjugate, inv_mul_cancel, conjugate_one]

/-- The agreement of two tuples is symmetric. -/
theorem agreement_comm (x z : SUTwoTuple ι) :
    agreement x (tupleCoe z) = agreement z (tupleCoe x) := by
  rw [CharacterVariety.agreement_apply, CharacterVariety.agreement_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : star ((z p : Matrix (Fin 2) (Fin 2) ℂ) * star (x p : Matrix (Fin 2) (Fin 2) ℂ)) =
      (x p : Matrix (Fin 2) (Fin 2) ℂ) * star (z p : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  simp only [tupleCoe]
  rw [← e]
  generalize (z p : Matrix (Fin 2) (Fin 2) ℂ) * star (x p : Matrix (Fin 2) (Fin 2) ℂ) = A
  show (Matrix.trace A).re = (Matrix.trace Aᴴ).re
  rw [Matrix.trace_conjTranspose]
  simp

/-- The agreement is invariant under simultaneous conjugation. -/
theorem agreement_conjugate (k : SUTwoGroup) (x z : SUTwoTuple ι) :
    agreement (conjugate k x) (tupleCoe (conjugate k z)) = agreement x (tupleCoe z) := by
  rw [CharacterVariety.agreement_apply, CharacterVariety.agreement_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [tupleCoe, conjugate, coe_mul, CassonHeegaard.coe_inv, star_mul, star_star]
  rw [show ∀ a b : Matrix (Fin 2) (Fin 2) ℂ,
      ((k : Matrix (Fin 2) (Fin 2) ℂ) * a * star (k : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((k : Matrix (Fin 2) (Fin 2) ℂ) * (b * star (k : Matrix (Fin 2) (Fin 2) ℂ))) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * (a * b) * star (k : Matrix (Fin 2) (Fin 2) ℂ) from
    fun a b => by
      simp only [mul_assoc]
      rw [← mul_assoc (star (k : Matrix (Fin 2) (Fin 2) ℂ)), star_mul_self_suTwo, one_mul],
    Matrix.trace_mul_cycle, star_mul_self_suTwo, one_mul]

omit [Fintype ι] in
/-- An element fixing an irreducible tuple has no `su(2)` part. -/
theorem toCoords_eq_zero_of_conjugate_eq {z : SUTwoTuple ι}
    (hz : CharacterVariety.IsIrreducibleTuple z) {k : SUTwoGroup} (hk : conjugate k z = z) :
    toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have h0 := hz _ (CharacterVariety.isSUTwoMatrix_ofCoords
    (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ))) fun p => by
      have e : (k : Matrix (Fin 2) (Fin 2) ℂ) * (z p : Matrix (Fin 2) (Fin 2) ℂ) =
          (z p : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ) :=
        congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 (congrFun hk p) :
          k * z p = z p * k)
      rw [CharacterVariety.suTwo_eq_re_add k] at e
      simpa [add_mul, mul_add] using e
  rw [← CharacterVariety.toCoords_ofCoords (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ)), h0, map_zero]

omit [Fintype ι] in
/-- An element with no `su(2)` part fixes every tuple. -/
theorem conjugate_eq_of_toCoords_eq_zero {k : SUTwoGroup}
    (hk : toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) = 0) (z : SUTwoTuple ι) : conjugate k z = z := by
  funext p
  have e := CharacterVariety.suTwo_eq_re_add k
  rw [hk, CharacterVariety.ofCoords_zero, add_zero] at e
  refine (mul_inv_eq_iff_eq_mul (a := k * z p)).2 (Subtype.ext ?_)
  show (k : Matrix (Fin 2) (Fin 2) ℂ) * (z p : Matrix (Fin 2) (Fin 2) ℂ) =
    (z p : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)
  rw [e]
  simp

omit [Fintype ι] in
/-- Conjugation keeps a tuple free of common centralisers. -/
theorem isIrreducibleTuple_conjugate {z : SUTwoTuple ι} (hz : CharacterVariety.IsIrreducibleTuple z)
    (k : SUTwoGroup) : CharacterVariety.IsIrreducibleTuple (conjugate k z) := by
  intro X hX hcomm
  set K := (k : Matrix (Fin 2) (Fin 2) ℂ) with hK
  have hY : CharacterVariety.IsSUTwoMatrix (star K * X * K) :=
    ⟨by rw [star_mul, star_mul, star_star, hX.1]; simp [mul_assoc],
      by rw [Matrix.trace_mul_cycle, self_mul_star_suTwo, one_mul, hX.2]⟩
  have h0 := hz _ hY fun p => by
    have h := congrArg (fun A => star K * A * K) (hcomm p)
    simp only [conjugate, coe_mul, CassonHeegaard.coe_inv, ← hK] at h
    have e1 : star K * (X * (K * (z p : Matrix (Fin 2) (Fin 2) ℂ) * star K)) * K =
        star K * X * K * (z p : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [mul_assoc]
      rw [hK, star_mul_self_suTwo, mul_one]
    have e2 : star K * (K * (z p : Matrix (Fin 2) (Fin 2) ℂ) * star K * X) * K =
        (z p : Matrix (Fin 2) (Fin 2) ℂ) * (star K * X * K) := by
      simp only [mul_assoc]
      rw [← mul_assoc (star K) K, hK, star_mul_self_suTwo, one_mul]
    rwa [e1, e2] at h
  have h2 := congrArg (fun A => K * A * star K) h0
  simp only [← mul_assoc] at h2
  rw [hK, self_mul_star_suTwo, one_mul, mul_assoc, self_mul_star_suTwo, mul_one] at h2
  simpa using h2

/-- The linearised conjugation in the slice equations, in closed form. -/
theorem orbitSlice_one_apply (x z : SUTwoTuple ι) (r : Fin 3 → ℝ) (m : Fin 3) :
    orbitSlice x (tupleCoe z) 1 r m =
      ∑ p, (Matrix.trace ((ofCoords (Pi.single m 1) *
          (ofCoords r * (z p : Matrix (Fin 2) (Fin 2) ℂ) -
            (z p : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords r) -
        (ofCoords r * (z p : Matrix (Fin 2) (Fin 2) ℂ) -
            (z p : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords r) * ofCoords (Pi.single m 1)) *
          star (x p : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  rw [CharacterVariety.orbitSlice_apply, CharacterVariety.sliceMap_apply,
    CharacterVariety.sliceForm_apply]
  simp [tupleCoe]

/-- The linearised conjugation in the slice equations depends continuously on both tuples. -/
theorem continuous_orbitSlice_pair :
    Continuous fun q : SUTwoTuple ι × SUTwoTuple ι => orbitSlice q.1 (tupleCoe q.2) 1 := by
  refine continuous_clm_apply.2 fun r => continuous_pi fun m => ?_
  simp only [orbitSlice_one_apply]
  fun_prop

/-- The pair `(x, z)`: both irreducible, `z` the only nearest conjugate of itself to `x`, and the
critical point nondegenerate from both sides. -/
def IsClose (x z : SUTwoTuple ι) : Prop :=
  CharacterVariety.IsIrreducibleTuple x ∧ CharacterVariety.IsIrreducibleTuple z ∧
    (∀ k, conjugate k z ≠ z →
      agreement x (tupleCoe (conjugate k z)) < agreement x (tupleCoe z)) ∧
    Injective (orbitSlice x (tupleCoe z) 1) ∧ Injective (orbitSlice z (tupleCoe x) 1)

/-- An irreducible tuple is close to itself. -/
theorem isClose_self {x : SUTwoTuple ι} (hx : CharacterVariety.IsIrreducibleTuple x) :
    IsClose x x := by
  refine ⟨hx, hx, fun k hk => ?_, CharacterVariety.injective_orbitSlice_self hx (.inl rfl),
    CharacterVariety.injective_orbitSlice_self hx (.inl rfl)⟩
  rw [tupleCoe_conjugate]
  have h := CharacterVariety.agreement_conjTuple_lt (A := x) (k := k) fun e => hk
    (funext fun p => Subtype.ext (by
      have := congrFun ((tupleCoe_conjugate k x).trans e) p
      exact this))
  rwa [show conjTuple 1 x = tupleCoe x by rw [← tupleCoe_conjugate, conjugate_one]] at h

/-- Closeness is symmetric. -/
theorem IsClose.symm {x z : SUTwoTuple ι} (h : IsClose x z) : IsClose z x := by
  obtain ⟨hx, hz, hlt, h1, h2⟩ := h
  refine ⟨hz, hx, fun k hk => ?_, h2, h1⟩
  have hk' : conjugate k⁻¹ z ≠ z := fun e => hk (conjugate_eq_of_toCoords_eq_zero (by
    have e' : conjugate k z = z := by
      conv_lhs => rw [← e]
      rw [conjugate_conjugate, mul_inv_cancel, conjugate_one]
    exact toCoords_eq_zero_of_conjugate_eq hz e') x)
  calc agreement z (tupleCoe (conjugate k x))
      = agreement (conjugate k⁻¹ z) (tupleCoe x) := by
        conv_rhs => rw [← conjugate_inv_conjugate k x, agreement_conjugate]
    _ = agreement x (tupleCoe (conjugate k⁻¹ z)) := agreement_comm _ _
    _ < agreement x (tupleCoe z) := hlt _ hk'
    _ = agreement z (tupleCoe x) := agreement_comm _ _

/-- Of all conjugates of `y` at most one is close to `x`. -/
theorem IsClose.eq_of_conjugate {x z w : SUTwoTuple ι} (h : IsClose x z) (h' : IsClose x w)
    {k : SUTwoGroup} (hk : conjugate k z = w) : z = w := by
  by_contra hne
  have h1 := h.2.2.1 k (fun e => hne (e.symm.trans hk))
  have e : conjugate k⁻¹ w = z := by rw [← hk, conjugate_inv_conjugate]
  have h2 := h'.2.2.1 k⁻¹ (fun e' => hne (e.symm.trans e'))
  rw [hk] at h1
  rw [e] at h2
  exact lt_asymm h1 h2

/-- The orbit of an irreducible tuple has no kernel in any pair of slice equations moved by a
common conjugation. -/
theorem injective_orbitSlice_conjugate {x z : SUTwoTuple ι}
    (h : Injective (orbitSlice x (tupleCoe z) 1)) (k : SUTwoGroup) :
    Injective (orbitSlice (conjugate k x) (tupleCoe (conjugate k z)) 1) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  set K := (k : Matrix (Fin 2) (Fin 2) ℂ) with hK
  let T : (Fin 3 → ℝ) → Fin 3 → ℝ := fun s => toCoords (star K * ofCoords s * K)
  have hT : ∀ s, ofCoords (T s) = star K * ofCoords s * K := fun s =>
    CharacterVariety.IsSUTwoMatrix.ofCoords_toCoords
      ⟨by rw [star_mul, star_mul, star_star, (CharacterVariety.isSUTwoMatrix_ofCoords s).1]
          simp [mul_assoc],
        by rw [Matrix.trace_mul_cycle, self_mul_star_suTwo, one_mul,
          (CharacterVariety.isSUTwoMatrix_ofCoords s).2]⟩
  have key : ∀ s, CharacterVariety.sliceForm x
      (fun p => ofCoords (T r) * tupleCoe z p - tupleCoe z p * ofCoords (T r)) (T s) =
      CharacterVariety.sliceForm (conjugate k x)
        (fun p => ofCoords r * tupleCoe (conjugate k z) p -
          tupleCoe (conjugate k z) p * ofCoords r) s := fun s => by
    rw [CharacterVariety.sliceForm_apply, CharacterVariety.sliceForm_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    simp only [hT, tupleCoe, conjugate, coe_mul, CassonHeegaard.coe_inv, ← hK, star_mul,
      star_star]
    have cyc : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.trace (K * A * star K) = Matrix.trace A := fun A => by
      rw [Matrix.trace_mul_cycle, hK, star_mul_self_suTwo, one_mul]
    rw [← cyc]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc]
    have hKK : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, K * (star K * A) = A := fun A => by
      rw [← mul_assoc, hK, self_mul_star_suTwo, one_mul]
    have hKK' : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, star K * (K * A) = A := fun A => by
      rw [← mul_assoc, hK, star_mul_self_suTwo, one_mul]
    simp only [hKK, hKK']
  have hTr : T r = 0 := h <| by
    rw [map_zero]
    funext m
    obtain ⟨s, hs⟩ : ∃ s, T s = Pi.single m 1 := ⟨toCoords (K * ofCoords (Pi.single m 1) * star K),
      by
        show toCoords (star K * ofCoords (toCoords (K * ofCoords (Pi.single m 1) * star K)) * K) = _
        rw [CharacterVariety.IsSUTwoMatrix.ofCoords_toCoords
          ⟨by rw [star_mul, star_mul, star_star,
              (CharacterVariety.isSUTwoMatrix_ofCoords _).1]; simp [mul_assoc],
            by rw [Matrix.trace_mul_cycle, hK, star_mul_self_suTwo, one_mul,
              (CharacterVariety.isSUTwoMatrix_ofCoords _).2]⟩,
          show star K * (K * ofCoords (Pi.single m 1) * star K) * K =
            star K * K * ofCoords (Pi.single m 1) * (star K * K) by simp only [mul_assoc],
          hK, star_mul_self_suTwo, one_mul, mul_one, CharacterVariety.toCoords_ofCoords]⟩
    rw [CharacterVariety.orbitSlice_apply, Pi.zero_apply, CharacterVariety.sliceMap_apply, ← hs]
    simp only [mul_one]
    rw [key s, CharacterVariety.sliceForm_eq_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [CharacterVariety.orbitSlice_apply] at hr
    simp only [mul_one] at hr
    rw [hr]
    simp
  have e := congrArg (fun A => K * A * star K) ((hT r).symm.trans
    (by rw [hTr, CharacterVariety.ofCoords_zero]))
  simp only [← mul_assoc] at e
  rw [hK, self_mul_star_suTwo, one_mul, mul_assoc, self_mul_star_suTwo, mul_one] at e
  simp only [mul_zero, zero_mul] at e
  rw [← CharacterVariety.toCoords_ofCoords r, e, map_zero]

/-- Closeness is invariant under simultaneous conjugation. -/
theorem IsClose.conj {x z : SUTwoTuple ι} (h : IsClose x z) (k : SUTwoGroup) :
    IsClose (conjugate k x) (conjugate k z) := by
  refine ⟨isIrreducibleTuple_conjugate h.1 k, isIrreducibleTuple_conjugate h.2.1 k, fun l hl => ?_,
    injective_orbitSlice_conjugate h.2.2.2.1 k, injective_orbitSlice_conjugate h.2.2.2.2 k⟩
  have e : conjugate l (conjugate k z) = conjugate k (conjugate (k⁻¹ * l * k) z) := by
    simp only [conjugate_conjugate, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [e] at hl ⊢
  rw [agreement_conjugate, agreement_conjugate]
  exact h.2.2.1 _ fun e' => hl (by rw [e'])

/-! ### Smooth dependence -/

/-- The slice equations as a function of the entries of both tuples. -/
def sliceEntries (a b : ι → Fin 2 → Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun m => ∑ p, (Matrix.trace ((ofCoords (Pi.single m 1) * of (b p) -
    of (b p) * ofCoords (Pi.single m 1)) * star (of (a p)))).re

/-- The entries of a tuple moved by the matrix of three coordinates. -/
def moveEntries (r : Fin 3 → ℝ) (b : ι → Fin 2 → Fin 2 → ℂ) : ι → Fin 2 → Fin 2 → ℂ :=
  fun p i j => (nearOneMatrix r * of (b p) * star (nearOneMatrix r)) i j

/-- At tuples of `SU(2)` the slice equations are those of the slice map. -/
theorem sliceEntries_entries (x z : SUTwoTuple ι) :
    sliceEntries (entries x) (entries z) = sliceMap x (tupleCoe z) := by
  funext m
  rw [CharacterVariety.sliceMap_apply, CharacterVariety.sliceForm_apply]
  rfl

omit [Fintype ι] in
/-- Moving by small coordinates is conjugation. -/
theorem moveEntries_entries {r : Fin 3 → ℝ} (hr : ∑ l, r l ^ 2 ≤ 1) (z : SUTwoTuple ι) :
    moveEntries r (entries z) = entries (conjugate (nearOne r) z) := by
  funext p i j
  simp only [moveEntries, entries, conjugate, coe_mul, CassonHeegaard.coe_inv,
    CharacterVariety.coe_nearOne hr]
  rfl

/-- The slice equations are smooth in the entries. -/
theorem contDiff_sliceEntries :
    ContDiff ℝ ∞ fun q : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) =>
      sliceEntries q.1 q.2 := by
  refine contDiff_pi.2 fun m => ContDiff.sum fun p _ => ?_
  have ha : ∀ i j, ContDiff ℝ ∞ fun q : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) =>
      (starRingEnd ℂ) (q.1 p i j) := fun i j => Complex.conjCLE.contDiff.comp
    ((contDiff_apply_apply ℝ ℂ i j).comp ((contDiff_apply ℝ _ p).comp contDiff_fst))
  have hb : ∀ i j, ContDiff ℝ ∞ fun q : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) =>
      q.2 p i j := fun i j =>
    (contDiff_apply_apply ℝ ℂ i j).comp ((contDiff_apply ℝ _ p).comp contDiff_snd)
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.star_apply, Matrix.of_apply, Complex.star_def]
  have hre : ∀ {u : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) → ℂ},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ fun q => (u q).re := fun hu => Complex.reCLM.contDiff.comp hu
  exact hre (by fun_prop)

/-- Moving is smooth inside the unit ball. -/
theorem contDiffAt_moveEntries {q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ)}
    (hq : ∑ l, q.1 l ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => moveEntries q.1 q.2) q := by
  have hsq : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => CharacterVariety.nearOneRe q.1) q :=
    ContDiffAt.sqrt (CharacterVariety.contDiff_one_sub_sum_sq.contDiffAt.comp q contDiffAt_fst)
      (ne_of_gt (sub_pos.2 hq))
  have hN : ∀ i j, ContDiffAt ℝ ∞
      (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => nearOneMatrix q.1 i j) q := fun i j => by
    have hl : ∀ l, ContDiffAt ℝ ∞
        (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => ((q.1 l : ℝ) : ℂ)) q := fun l =>
      (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ l).comp contDiff_fst)).contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) =>
        ((CharacterVariety.nearOneRe q.1 : ℝ) : ℂ)) q :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp q hsq
    fin_cases i <;> fin_cases j <;>
      simp [nearOneMatrix, ofCoords, Complex.real_smul] <;> fun_prop
  refine contDiffAt_pi.2 fun p => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have hb : ∀ i j, ContDiffAt ℝ ∞
      (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => q.2 p i j) q := fun i j =>
    ((contDiff_apply_apply ℝ ℂ i j).comp ((contDiff_apply ℝ _ p).comp contDiff_snd)).contDiffAt
  have hN' : ∀ i j, ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) =>
      (starRingEnd ℂ) (nearOneMatrix q.1 i j)) q := fun i j =>
    Complex.conjCLE.contDiff.contDiffAt.comp q (hN i j)
  simp only [moveEntries, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.of_apply,
    Complex.star_def]
  fun_prop

/-- Along conjugation by small coordinates the slice equations have derivative the linearised
conjugation. -/
theorem hasFDerivAt_sliceEntries_move (x z : SUTwoTuple ι) :
    HasFDerivAt (fun r => sliceEntries (entries x) (moveEntries r (entries z)))
      (orbitSlice x (tupleCoe z) 1) 0 := by
  have hn : HasFDerivAt (fun r => (nearOne r : Matrix (Fin 2) (Fin 2) ℂ)) ofCoordsCLM 0 := by
    have := ((CharacterVariety.contDiffAt_nearOne (s := 0) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
    exact this.congr_fderiv (ContinuousLinearMap.ext CharacterVariety.fderiv_nearOne_zero)
  have hns : HasFDerivAt (fun r => star (nearOne r : Matrix (Fin 2) (Fin 2) ℂ))
      (starCLM.comp ofCoordsCLM) 0 := starCLM.hasFDerivAt.comp 0 hn
  have h := (sliceMap x).hasFDerivAt.comp 0
    (hasFDerivAt_pi.2 fun p => (hn.mul_const' (z p : Matrix (Fin 2) (Fin 2) ℂ)).mul' hns)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun r => ?_
    rw [CharacterVariety.orbitSlice_apply]
    show sliceMap x _ = sliceMap x _
    congr 1
    funext p
    simp only [CharacterVariety.nearOne_zero, Submonoid.coe_one, star_one, one_mul, mul_one,
      MulOpposite.op_one, one_smul, tupleCoe]
    show (z p : Matrix (Fin 2) (Fin 2) ℂ) * star (ofCoords r) +
      ofCoords r * (z p : Matrix _ _ ℂ) = _
    rw [(CharacterVariety.isSUTwoMatrix_ofCoords _).1, mul_neg]
    abel
  · have hev : ∀ᶠ r : Fin 3 → ℝ in 𝓝 0, ∑ l, r l ^ 2 ≤ 1 := by
      have hc : Continuous fun r : Fin 3 → ℝ => ∑ l, r l ^ 2 := by fun_prop
      exact ((hc.tendsto 0).eventually (eventually_le_nhds (by simp)))
    filter_upwards [hev] with r hr
    rw [moveEntries_entries hr, sliceEntries_entries, tupleCoe_conjugate]
    rfl

omit [Fintype ι] in
/-- The entries of a tuple are continuous. -/
theorem continuous_tupleEntries : Continuous (entries : SUTwoTuple ι → ι → Fin 2 → Fin 2 → ℂ) :=
  continuous_pi fun j => continuous_pi fun r => continuous_pi fun s =>
    (continuous_subtype_val.comp (continuous_apply j)).matrix_elem r s

omit [Fintype ι] in
/-- The topology of tuples is that of their entries. -/
theorem isInducing_tupleEntries :
    Topology.IsInducing (entries : SUTwoTuple ι → ι → Fin 2 → Fin 2 → ℂ) := by
  have := CharacterVariety.compactSpace_suTwo
  exact (continuous_tupleEntries.isClosedEmbedding fun a b h => funext fun i => Subtype.ext
    (Matrix.ext fun r c => congrFun (congrFun (congrFun h i) r) c)).isInducing

/-- The agreement is continuous in both tuples. -/
theorem continuous_agreement :
    Continuous fun q : SUTwoTuple ι × SUTwoTuple ι => agreement q.1 (tupleCoe q.2) := by
  simp only [CharacterVariety.agreement_apply, tupleCoe]
  fun_prop

omit [Fintype ι] in
/-- Conjugation is continuous in the element and the tuple. -/
theorem continuous_conjugate :
    Continuous fun z : SUTwoTuple ι × SUTwoGroup => conjugate z.2 z.1 :=
  continuous_pi fun p => by
    show Continuous fun z : SUTwoTuple ι × SUTwoGroup => z.2 * z.1 p * z.2⁻¹
    fun_prop

omit [Fintype ι] in
/-- Near an element with no `su(2)` part conjugation is that by small coordinates, continuously
chosen. -/
theorem exists_coords_of_toCoords_eq_zero {k : SUTwoGroup}
    (hc : toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) = 0) :
    ∃ r : SUTwoGroup → Fin 3 → ℝ, Continuous r ∧ r k = 0 ∧
      ∀ᶠ l in 𝓝 k, ∀ y : SUTwoTuple ι, conjugate l y = conjugate (nearOne (r l)) y := by
  have hcont : Continuous fun l : SUTwoGroup => toCoords (l : Matrix (Fin 2) (Fin 2) ℂ) :=
    toCoords.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hre : ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ≠ 0 := fun h0 => by
    have := CharacterVariety.suTwo_sq_add k
    simp [hc, h0] at this
  have hre' : Continuous fun l : SUTwoGroup => ((l : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · refine ⟨fun l => -toCoords (l : Matrix (Fin 2) (Fin 2) ℂ), hcont.neg, by simp [hc], ?_⟩
    filter_upwards [(hre'.tendsto k).eventually (eventually_lt_nhds hneg)] with l hl y
    have hsq := CharacterVariety.suTwo_sq_add l
    have hsum : 1 - ∑ m, (-toCoords (l : Matrix (Fin 2) (Fin 2) ℂ)) m ^ 2 =
        (-((l : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) ^ 2 := by
      simp only [Pi.neg_apply, neg_sq]
      linarith
    have hle : ∑ m, (-toCoords (l : Matrix (Fin 2) (Fin 2) ℂ)) m ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (-((l : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re)]
    have hN : (nearOne (-toCoords (l : Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        -(l : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [CharacterVariety.coe_nearOne hle]
      conv_rhs => rw [CharacterVariety.suTwo_eq_re_add l]
      have hw : CharacterVariety.nearOneRe (-toCoords (l : Matrix (Fin 2) (Fin 2) ℂ)) =
          -((l : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
        rw [CharacterVariety.nearOneRe, hsum]
        exact Real.sqrt_sq (by linarith)
      simp only [nearOneMatrix, hw]
      rw [← neg_one_smul ℝ (toCoords _), CharacterVariety.ofCoords_smul]
      simp [add_comm]
    funext p
    refine Subtype.ext ?_
    simp [conjugate, CassonHeegaard.coe_inv, hN]
  · refine ⟨fun l => toCoords (l : Matrix (Fin 2) (Fin 2) ℂ), hcont, hc, ?_⟩
    filter_upwards [(hre'.tendsto k).eventually (eventually_gt_nhds hpos)] with l hl y
    rw [CharacterVariety.nearOne_toCoords hl]

/-- Near a close pair the slice equations have one small solution, smooth in the entries. -/
theorem IsClose.exists_smooth_critical {x₀ z₀ : SUTwoTuple ι} (h : IsClose x₀ z₀) :
    ∃ (U : Set ((ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ)))
      (V : Set (((ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ)) × (Fin 3 → ℝ)))
      (R : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) → Fin 3 → ℝ),
      IsOpen U ∧ (entries x₀, entries z₀) ∈ U ∧ IsOpen V ∧ ((entries x₀, entries z₀), 0) ∈ V ∧
      ContDiffOn ℝ ∞ R U ∧ R (entries x₀, entries z₀) = 0 ∧ (∀ ab ∈ U, ∑ l, R ab l ^ 2 < 1) ∧
      ∀ q ∈ V, ∑ l, q.2 l ^ 2 < 1 ∧
        (sliceEntries q.1.1 (moveEntries q.2 q.1.2) = 0 → q.2 = R q.1) := by
  obtain ⟨hx, hz, hlt, h1, h2⟩ := h
  have := CharacterVariety.compactSpace_suTwo
  let E := ι → Fin 2 → Fin 2 → ℂ
  let B : Set ((E × E) × (Fin 3 → ℝ)) := {q | ∑ l, q.2 l ^ 2 < 1}
  have hB : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  let f : (E × E) × (Fin 3 → ℝ) → (E × E) × (Fin 3 → ℝ) :=
    fun q => (q.1, sliceEntries q.1.1 (moveEntries q.2 q.1.2))
  have hf : ContDiffOn ℝ ∞ f B := fun q hq => by
    have m1 : ContDiffAt ℝ ∞ (fun q : (E × E) × (Fin 3 → ℝ) => (q.2, q.1.2)) q :=
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt
    have m2 : ContDiffAt ℝ ∞ (fun q : (E × E) × (Fin 3 → ℝ) => moveEntries q.2 q.1.2) q :=
      ContDiffAt.comp (f := fun q : (E × E) × (Fin 3 → ℝ) => (q.2, q.1.2))
        (g := fun p : (Fin 3 → ℝ) × E => moveEntries p.1 p.2) q
        (contDiffAt_moveEntries (q := (q.2, q.1.2)) hq) m1
    have m3 : ContDiffAt ℝ ∞
        (fun q : (E × E) × (Fin 3 → ℝ) => (q.1.1, moveEntries q.2 q.1.2)) q :=
      (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk m2
    have m4 : ContDiffAt ℝ ∞
        (fun q : (E × E) × (Fin 3 → ℝ) => sliceEntries q.1.1 (moveEntries q.2 q.1.2)) q :=
      ContDiffAt.comp (f := fun q : (E × E) × (Fin 3 → ℝ) => (q.1.1, moveEntries q.2 q.1.2))
        (g := fun p : E × E => sliceEntries p.1 p.2) q contDiff_sliceEntries.contDiffAt m3
    exact (contDiffAt_fst.prodMk m4).contDiffWithinAt
  set q₀ : (E × E) × (Fin 3 → ℝ) := ((entries x₀, entries z₀), 0) with hq₀
  have hq₀B : q₀ ∈ B := by simp [B, hq₀]
  have hd := ((hf.contDiffAt (hB.mem_nhds hq₀B)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ f q₀) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hfst : v.1 = 0 := by
      have hd1 := (ContinuousLinearMap.fst ℝ (E × E) (Fin 3 → ℝ)).hasFDerivAt.comp q₀ hd
      have := hd1.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := q₀))
      show ContinuousLinearMap.fst ℝ (E × E) (Fin 3 → ℝ) v = 0
      rw [← this, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hd2 := ((ContinuousLinearMap.snd ℝ (E × E) (Fin 3 → ℝ)).hasFDerivAt.comp q₀ hd).comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (entries x₀, entries z₀) (0 : Fin 3 → ℝ))
    have e2 := hd2.unique (hasFDerivAt_sliceEntries_move x₀ z₀)
    have e3 := DFunLike.congr_fun e2 v.2
    have hv' : v = (0, v.2) := Prod.ext hfst rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e3
    rw [← hv', hv, map_zero] at e3
    rw [hv', h1 (e3.symm.trans (map_zero _).symm), Prod.mk_zero_zero]
  have hbij : Bijective (fderiv ℝ f q₀) :=
    ⟨hinj, (fderiv ℝ f q₀).toLinearMap.surjective_of_injective hinj⟩
  obtain ⟨e, he₀, heB, hef, hes⟩ :=
    SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv hB hf hq₀B hbij
  have hmove0 : ∀ (z : SUTwoTuple ι), moveEntries 0 (entries z) = entries z := fun z => by
    rw [moveEntries_entries (by simp), CharacterVariety.nearOne_zero, conjugate_one]
  have hf₀ : f q₀ = q₀ := by
    have hs : sliceMap x₀ (tupleCoe z₀) = 0 := by
      have e1 : conjTuple 1 z₀ = tupleCoe z₀ := by rw [← tupleCoe_conjugate, conjugate_one]
      rw [← e1]
      refine CharacterVariety.sliceMap_conjTuple_eq_zero fun l => ?_
      rw [e1, ← tupleCoe_conjugate]
      by_cases hl : conjugate l z₀ = z₀
      · rw [hl]
      · exact (hlt l hl).le
    simp [f, hq₀, hmove0, sliceEntries_entries, hs]
  let P : E × E → (E × E) × (Fin 3 → ℝ) := fun ab => e.symm (ab, 0)
  let U₁ : Set (E × E) := {ab | (ab, (0 : Fin 3 → ℝ)) ∈ e.target}
  have hU₁ : IsOpen U₁ := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hP : ContDiffOn ℝ ∞ P U₁ :=
    hes.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun ab hab => hab
  have hab₀ : (entries x₀, entries z₀) ∈ U₁ := by
    have := e.map_source he₀
    rwa [hef, hf₀] at this
  have hP₀ : P (entries x₀, entries z₀) = q₀ := by
    have := e.left_inv he₀
    rwa [hef, hf₀] at this
  let R : E × E → Fin 3 → ℝ := fun ab => (P ab).2
  have hRs : ContDiffOn ℝ ∞ R U₁ := contDiff_snd.comp_contDiffOn hP
  have hR₀ : R (entries x₀, entries z₀) = 0 := congrArg Prod.snd hP₀
  have hRb : ∀ ab ∈ U₁, ∑ l, R ab l ^ 2 < 1 := fun ab hab => by
    have h3 : P ab ∈ B := heB (e.map_target hab)
    exact h3
  have hVR : ∀ q ∈ e.source, ∑ l, q.2 l ^ 2 < 1 ∧
      (sliceEntries q.1.1 (moveEntries q.2 q.1.2) = 0 → q.2 = R q.1) := by
    intro q hq
    refine ⟨heB hq, fun h0 => ?_⟩
    have he : e q = (q.1, 0) := (hef q).trans (Prod.ext rfl h0)
    have hl : e.symm (q.1, 0) = q := by rw [← he, e.left_inv hq]
    exact (congrArg Prod.snd hl).symm
  exact ⟨U₁, e.source, R, hU₁, hab₀, e.open_source, he₀, hRs, hR₀, hRb, hVR⟩

/-- Near a close pair the nearest conjugate depends smoothly on the entries. -/
theorem IsClose.exists_smooth_nearest {x₀ z₀ : SUTwoTuple ι} (h : IsClose x₀ z₀) :
    ∃ U : Set ((ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ)), IsOpen U ∧
      (entries x₀, entries z₀) ∈ U ∧
      ∃ K : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ,
        ContDiffOn ℝ ∞ K U ∧ ∀ x y, (entries x, entries y) ∈ U →
          ∃ k, IsClose x (conjugate k y) ∧ entries (conjugate k y) = K (entries x, entries y) := by
  obtain ⟨U₁, V, R, hU₁, hab₀, hV, hV₀, hR, hR₀, hRb, hcrit⟩ := h.exists_smooth_critical
  obtain ⟨hx, hz, hlt, h1, h2⟩ := h
  have := CharacterVariety.compactSpace_suTwo
  let K : (ι → Fin 2 → Fin 2 → ℂ) × (ι → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ :=
    fun ab => moveEntries (R ab) ab.2
  have hK : ContDiffOn ℝ ∞ K U₁ := fun ab hab =>
    (ContDiffAt.comp (g := fun q : (Fin 3 → ℝ) × (ι → Fin 2 → Fin 2 → ℂ) => moveEntries q.1 q.2) ab
      (contDiffAt_moveEntries (q := (R ab, ab.2)) (hRb ab hab))
      ((hR.contDiffAt (hU₁.mem_nhds hab)).prodMk contDiffAt_snd)).contDiffWithinAt
  have hpair : Continuous fun xy : SUTwoTuple ι × SUTwoTuple ι => (entries xy.1, entries xy.2) :=
    (continuous_tupleEntries.comp continuous_fst).prodMk
      (continuous_tupleEntries.comp continuous_snd)
  let W : Set (SUTwoTuple ι × SUTwoTuple ι) := (fun xy => (entries xy.1, entries xy.2)) ⁻¹' U₁
  have hW : W ∈ 𝓝 (x₀, z₀) := (hU₁.preimage hpair).mem_nhds hab₀
  let Z : SUTwoTuple ι × SUTwoTuple ι → SUTwoTuple ι :=
    fun xy => conjugate (nearOne (R (entries xy.1, entries xy.2))) xy.2
  have hZ : ∀ xy ∈ W, entries (Z xy) = K (entries xy.1, entries xy.2) := fun xy hxy =>
    (moveEntries_entries (hRb _ hxy).le xy.2).symm
  have hZ₀ : Z (x₀, z₀) = z₀ := by
    simp [Z, hR₀, CharacterVariety.nearOne_zero, conjugate_one]
  have hZc : ContinuousAt Z (x₀, z₀) :=
    (isInducing_tupleEntries.continuousOn_iff.2
      ((hK.continuousOn.comp hpair.continuousOn fun xy hxy => hxy).congr hZ)).continuousAt hW
  have hev : ∀ᶠ xy in 𝓝 (x₀, z₀), ∀ k ∈ (Set.univ : Set SUTwoGroup),
      agreement xy.1 (tupleCoe (Z xy)) ≤ agreement xy.1 (tupleCoe (conjugate k xy.2)) →
        ∃ r, ((entries xy.1, entries xy.2), r) ∈ V ∧
          conjugate k xy.2 = conjugate (nearOne r) xy.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
    by_cases hk : conjugate k z₀ = z₀
    · obtain ⟨r, hr, hr0, hrk⟩ :=
        exists_coords_of_toCoords_eq_zero (ι := ι) (toCoords_eq_zero_of_conjugate_eq hz hk)
      have hcont : Continuous fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup =>
          ((entries z.1.1, entries z.1.2), r z.2) :=
        (hpair.comp continuous_fst).prodMk (hr.comp continuous_snd)
      have hsrc : ∀ᶠ z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup in 𝓝 ((x₀, z₀), k),
          ((entries z.1.1, entries z.1.2), r z.2) ∈ V :=
        (hcont.tendsto _).eventually (hV.mem_nhds (by rw [hr0]; exact hV₀))
      filter_upwards [hsrc, (continuous_snd.tendsto ((x₀, z₀), k)).eventually hrk] with z hzs hzk _
      exact ⟨r z.2, hzs, hzk _⟩
    · have hag1 : Continuous fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup =>
          (z.1.1, conjugate z.2 z.1.2) :=
        continuous_fst.fst.prodMk (Continuous.comp
          (g := fun w : SUTwoTuple ι × SUTwoGroup => conjugate w.2 w.1)
          (f := fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup => (z.1.2, z.2))
          continuous_conjugate (continuous_fst.snd.prodMk continuous_snd))
      have hag2 : ContinuousAt (fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup =>
          (z.1.1, Z z.1)) ((x₀, z₀), k) :=
        continuousAt_fst.fst.prodMk (ContinuousAt.comp (g := Z)
          (f := fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup => z.1) (x := ((x₀, z₀), k)) hZc
          continuousAt_fst)
      have hA : ContinuousAt (fun z : (SUTwoTuple ι × SUTwoTuple ι) × SUTwoGroup =>
          agreement z.1.1 (tupleCoe (conjugate z.2 z.1.2)) -
            agreement z.1.1 (tupleCoe (Z z.1))) ((x₀, z₀), k) := by
        have c1 := (continuous_agreement (ι := ι)).continuousAt.comp
          (hag1.continuousAt (x := ((x₀, z₀), k)))
        have c2 := ContinuousAt.comp
          (g := fun q : SUTwoTuple ι × SUTwoTuple ι => agreement q.1 (tupleCoe q.2))
          (continuous_agreement (ι := ι)).continuousAt hag2
        exact c1.sub c2
      have hneg : agreement x₀ (tupleCoe (conjugate k z₀)) -
          agreement x₀ (tupleCoe (Z (x₀, z₀))) < 0 := by
        rw [hZ₀]; linarith [hlt k hk]
      filter_upwards [hA.eventually_lt continuousAt_const hneg] with z hz h
      linarith
  have hgood : ∀ᶠ xy in 𝓝 (x₀, z₀), CharacterVariety.IsIrreducibleTuple xy.1 ∧
      CharacterVariety.IsIrreducibleTuple (Z xy) ∧
      Injective (orbitSlice xy.1 (tupleCoe (Z xy)) 1) ∧
      Injective (orbitSlice (Z xy) (tupleCoe xy.1) 1) := by
    have hopen : IsOpen {q : SUTwoTuple ι × SUTwoTuple ι |
        Injective (orbitSlice q.1 (tupleCoe q.2) 1)} :=
      ContinuousLinearMap.isOpen_injective.preimage continuous_orbitSlice_pair
    have hirr : ∀ (w : SUTwoTuple ι), Injective (orbitSlice w (tupleCoe w) 1) →
        CharacterVariety.IsIrreducibleTuple w := fun w hw X hX hcomm => by
      have h0 : orbitSlice w (tupleCoe w) 1 (toCoords X) = 0 := by
        rw [CharacterVariety.orbitSlice_apply, hX.ofCoords_toCoords]
        simp only [mul_one, tupleCoe, hcomm, sub_self]
        exact map_zero _
      exact hX.eq_zero (hw (h0.trans (map_zero _).symm))
    have e1 := CharacterVariety.injective_orbitSlice_self hx (.inl rfl)
    have e2 := CharacterVariety.injective_orbitSlice_self hz (.inl rfl)
    have hs : ∀ (u v : SUTwoTuple ι × SUTwoTuple ι → SUTwoTuple ι) (u₀ v₀ : SUTwoTuple ι),
        ContinuousAt u (x₀, z₀) → ContinuousAt v (x₀, z₀) → u (x₀, z₀) = u₀ → v (x₀, z₀) = v₀ →
        Injective (orbitSlice u₀ (tupleCoe v₀) 1) →
        ∀ᶠ xy in 𝓝 (x₀, z₀), Injective (orbitSlice (u xy) (tupleCoe (v xy)) 1) := by
      rintro u v _ _ hu hv rfl rfl hq
      exact (hu.prodMk hv).preimage_mem_nhds (hopen.mem_nhds (x := (u (x₀, z₀), v (x₀, z₀))) hq)
    have c1 : ContinuousAt (fun xy : SUTwoTuple ι × SUTwoTuple ι => xy.1) (x₀, z₀) :=
      continuousAt_fst
    filter_upwards [hs (fun xy => xy.1) Z x₀ z₀ c1 hZc rfl hZ₀ h1,
      hs Z (fun xy => xy.1) z₀ x₀ hZc c1 hZ₀ rfl h2,
      hs (fun xy => xy.1) (fun xy => xy.1) x₀ x₀ c1 c1 rfl rfl e1,
      hs Z Z z₀ z₀ hZc hZc hZ₀ hZ₀ e2] with xy a b c d
    exact ⟨hirr _ c, hirr _ d, a, b⟩
  obtain ⟨O, hOsub, hO, hmem⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hev hgood) hW)
  obtain ⟨U₂, hU₂, hU₂O⟩ :=
    ((isInducing_tupleEntries.prodMap isInducing_tupleEntries).isOpen_iff).1 hO
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hab₀, (hU₂O.symm.subset hmem : (x₀, z₀) ∈ _)⟩, K,
    hK.mono inter_subset_left, fun x y hxy => ?_⟩
  obtain ⟨⟨hmax, hgx, hgz, hi1, hi2⟩, hxyW⟩ := hOsub (hU₂O.subset hxy.2 : (x, y) ∈ O)
  have hc : Continuous fun k : SUTwoGroup => agreement x (tupleCoe (conjugate k y)) :=
    Continuous.comp (g := fun w : SUTwoTuple ι × SUTwoTuple ι => agreement w.1 (tupleCoe w.2))
      (f := fun k : SUTwoGroup => (x, conjugate k y)) continuous_agreement
      (continuous_const.prodMk (Continuous.comp
        (g := fun w : SUTwoTuple ι × SUTwoGroup => conjugate w.2 w.1)
        (f := fun k : SUTwoGroup => (y, k)) continuous_conjugate
        (continuous_const.prodMk continuous_id)))
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hstar : ∀ k, agreement x (tupleCoe (Z (x, y))) ≤ agreement x (tupleCoe (conjugate k y)) →
      (∀ l, agreement x (tupleCoe (conjugate l y)) ≤ agreement x (tupleCoe (conjugate k y))) →
      conjugate k y = Z (x, y) := by
    intro k hk hkmax
    obtain ⟨r, hr, hrk⟩ := hmax k trivial hk
    obtain ⟨hrb, huniq⟩ := hcrit _ hr
    have hs : sliceMap x (tupleCoe (conjugate k y)) = 0 := by
      rw [tupleCoe_conjugate]
      exact CharacterVariety.sliceMap_conjTuple_eq_zero fun l => by
        simpa only [← tupleCoe_conjugate] using hkmax l
    have he : r = R (entries x, entries y) := huniq (by
      rw [moveEntries_entries hrb.le, sliceEntries_entries, ← hrk, hs])
    rw [hrk]
    simp only [Z, he]
  have hZm : conjugate m y = Z (x, y) := hstar m (hm (Set.mem_univ _)) fun l => hm (Set.mem_univ l)
  refine ⟨(nearOne (R (entries x, entries y))), ⟨hgx, hgz, fun k hk => ?_, hi1, hi2⟩,
    hZ (x, y) hxyW⟩
  change agreement x (tupleCoe (conjugate k (Z (x, y)))) < agreement x (tupleCoe (Z (x, y)))
  by_contra! hle
  have hge : ∀ l, agreement x (tupleCoe (conjugate l y)) ≤ agreement x (tupleCoe (Z (x, y))) :=
    fun l => hZm ▸ hm (Set.mem_univ l)
  have e1 : conjugate k (Z (x, y)) = conjugate (k * m) y := by
    rw [← hZm, conjugate_conjugate]
  rw [e1] at hle
  exact hk (e1.trans (hstar _ hle fun l => (hge l).trans hle))

end Casson.HeegaardLift

end
