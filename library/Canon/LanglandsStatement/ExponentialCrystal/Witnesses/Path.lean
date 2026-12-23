import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap

/-!
# Exponentials of cycles with nilpotent class

Let `z` be a cycle of degree zero of a commutative dg algebra over a ring containing `ℚ`.  If its
class is nilpotent, `exp z` makes sense in homology, but not yet on cycles.  A path from `1` to a
cycle of this class is a polynomial `f + dt g`, `dt² = 0`, with cycles as coefficients of `f`, with
`f(0) = 1` and `f' = z f + d g`.  Paths multiply, and a path given on the faces of a simplex extends
to the simplex.

## Main definitions and results

* `LanglandsStatement.IsExpPath z p`, with `IsExpPath.mul`, `IsExpPath.map`.
* `LanglandsStatement.exists_isExpPath`: paths with prescribed images.
* `LanglandsStatement.IsExpPath.toZeroHomology_value`: the end of a path has class `exp z`.
-/

noncomputable section

universe u

open CategoryTheory CommDGAlgCat Polynomial

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- Polynomials `f + dt g` with coefficients in a dg algebra; only their product is used. -/
@[ext] structure PathRing (R : CommDGAlgCat.{u} k) : Type u where
  /-- The polynomial `f`. -/
  fst : R.obj.carrier[X]
  /-- The polynomial `g`. -/
  snd : R.obj.carrier[X]

/-- The sign of the degree, as a map of rings. -/
def PathRing.signHom (R : CommDGAlgCat.{u} k) : R.obj.carrier →+* R.obj.carrier where
  toFun := degreeSign R
  map_one' := degreeSign_one
  map_mul' := degreeSign_mul
  map_zero' := map_zero _
  map_add' := map_add _

/-- In products `dt² = 0`, and `dt` anticommutes with the coefficients of odd degree. -/
instance (R : CommDGAlgCat.{u} k) : Monoid (PathRing R) where
  one := ⟨1, 0⟩
  mul p q := ⟨p.fst * q.fst, p.fst.map (PathRing.signHom R) * q.snd + p.snd * q.fst⟩
  mul_assoc p q r := PathRing.ext (mul_assoc _ _ _) (by
    change (p.fst * q.fst).map _ * r.snd + (_ * q.snd + p.snd * q.fst) * r.fst =
      _ * (_ * r.snd + q.snd * r.fst) + p.snd * (q.fst * r.fst)
    rw [Polynomial.map_mul]
    noncomm_ring)
  one_mul p := PathRing.ext (one_mul _) (by
    change (1 : R.obj.carrier[X]).map _ * p.snd + 0 * p.fst = p.snd
    rw [Polynomial.map_one, one_mul, zero_mul, add_zero])
  mul_one p := PathRing.ext (mul_one _) (by
    change _ * 0 + p.snd * 1 = p.snd
    rw [mul_zero, mul_one, zero_add])

/-- A map of dg algebras, applied to the coefficients. -/
def pathMap {R S : CommDGAlgCat.{u} k} (φ : R ⟶ S) : PathRing R →* PathRing S where
  toFun p := ⟨p.fst.map φ.hom.toAlgHom.toRingHom, p.snd.map φ.hom.toAlgHom.toRingHom⟩
  map_one' := PathRing.ext (Polynomial.map_one _) (Polynomial.map_zero _)
  map_mul' p q := PathRing.ext (Polynomial.map_mul _) (by
    change Polynomial.map _ (p.fst.map _ * q.snd + p.snd * q.fst) = Polynomial.map _ _ * _ + _ * _
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map,
      Polynomial.map_map]
    exact congrArg (Polynomial.map · p.fst * _ + _) (RingHom.ext (map_degreeSign φ)))

theorem pathMap_id (R : CommDGAlgCat.{u} k) (p : PathRing R) : pathMap (𝟙 R) p = p :=
  PathRing.ext Polynomial.map_id Polynomial.map_id

theorem pathMap_comp {R S T : CommDGAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) (p : PathRing R) :
    pathMap (φ ≫ ψ) p = pathMap ψ (pathMap φ p) :=
  PathRing.ext (Polynomial.map_map _ _ _).symm (Polynomial.map_map _ _ _).symm

/-- `f + dt g` is a path of exponentials of a cycle `z`: `f(0) = 1` and `f' = z f + d g`. -/
structure IsExpPath {R : CommDGAlgCat.{u} k} (z : zeroCycles R) (p : PathRing R) : Prop where
  coeff_zero : p.fst.coeff 0 = 1
  fst_mem : ∀ n, p.fst.coeff n ∈ zeroCycles R
  snd_mem : ∀ n, p.snd.coeff n ∈ R.obj.deg 1
  derivative : ∀ n, (derivative p.fst).coeff n = z.1 * p.fst.coeff n + R.obj.d (p.snd.coeff n)

namespace IsExpPath

variable {R S : CommDGAlgCat.{u} k} {z w : zeroCycles R} {p q : PathRing R}

theorem one : IsExpPath (0 : zeroCycles R) (1 : PathRing R) where
  coeff_zero := Polynomial.coeff_one_zero
  fst_mem n := by
    change (1 : R.obj.carrier[X]).coeff n ∈ _
    rw [Polynomial.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  snd_mem n := zero_mem _
  derivative n := by
    change (Polynomial.derivative (1 : R.obj.carrier[X])).coeff n =
      0 * (1 : R.obj.carrier[X]).coeff n + R.obj.d 0
    simp

/-- The coefficients of `f` have degree zero, so there is no sign. -/
theorem snd_mul (hp : IsExpPath z p) (q : PathRing R) :
    (p * q).snd = p.fst * q.snd + p.snd * q.fst := by
  refine congrArg (· * q.snd + _) (Polynomial.ext fun n => (Polynomial.coeff_map _ n).trans ?_)
  refine (degreeSign_apply (hp.fst_mem n).1).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]

theorem mul (hp : IsExpPath z p) (hq : IsExpPath w q) : IsExpPath (z + w) (p * q) where
  coeff_zero := by
    change (p.fst * q.fst).coeff 0 = 1
    rw [Polynomial.mul_coeff_zero, hp.coeff_zero, hq.coeff_zero, one_mul]
  fst_mem n := by
    change (p.fst * q.fst).coeff n ∈ _
    rw [Polynomial.coeff_mul]
    exact sum_mem fun i _ => mul_mem (hp.fst_mem _) (hq.fst_mem _)
  snd_mem n := by
    rw [hp.snd_mul, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
    · simpa using SetLike.mul_mem_graded (hp.fst_mem i.1).1 (hq.snd_mem i.2)
    · simpa using SetLike.mul_mem_graded (hp.snd_mem i.1) (hq.fst_mem i.2).1
  derivative n := by
    rw [hp.snd_mul]
    change (Polynomial.derivative (p.fst * q.fst)).coeff n =
      (z.1 + w.1) * (p.fst * q.fst).coeff n + R.obj.d ((p.fst * q.snd + p.snd * q.fst).coeff n)
    rw [Polynomial.derivative_mul, Polynomial.coeff_add, Polynomial.coeff_add, map_add]
    simp only [Polynomial.coeff_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : p.fst.coeff i.1 * w.1 = w.1 * p.fst.coeff i.1 :=
      congrArg Subtype.val (mul_comm (⟨_, hp.fst_mem i.1⟩ : zeroCycles R) w)
    rw [hp.derivative, hq.derivative, R.obj.d_mul _ (hp.fst_mem i.1).1,
      R.obj.d_mul _ (hp.snd_mem i.1), (hp.fst_mem i.1).2, (hq.fst_mem i.2).2]
    simp only [add_mul, mul_add, ← mul_assoc, h₁, zero_mul, mul_zero, smul_zero, add_zero,
      zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
    abel

theorem map (φ : R ⟶ S) (hp : IsExpPath z p) : IsExpPath (zeroCyclesMap φ z) (pathMap φ p) where
  coeff_zero := by
    change (p.fst.map _).coeff 0 = 1
    rw [Polynomial.coeff_map, hp.coeff_zero, map_one]
  fst_mem n := by
    change (p.fst.map _).coeff n ∈ _
    rw [Polynomial.coeff_map]
    exact (zeroCyclesMap φ ⟨_, hp.fst_mem n⟩).2
  snd_mem n := by
    change (p.snd.map _).coeff n ∈ _
    rw [Polynomial.coeff_map]
    exact φ.hom.map_mem (hp.snd_mem n)
  derivative n := by
    change (Polynomial.derivative (p.fst.map φ.hom.toAlgHom.toRingHom)).coeff n =
      φ.hom.toAlgHom z.1 * (p.fst.map φ.hom.toAlgHom.toRingHom).coeff n +
        S.obj.d ((p.snd.map φ.hom.toAlgHom.toRingHom).coeff n)
    rw [Polynomial.derivative_map, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_map, hp.derivative, map_add, map_mul]
    exact congrArg (_ + ·) (φ.hom.map_d _)

/-- The coefficient of the next power of `t`. -/
theorem succ_smul_coeff (hp : IsExpPath z p) (n : ℕ) :
    ((n : k) + 1) • p.fst.coeff (n + 1) = z.1 * p.fst.coeff n + R.obj.d (p.snd.coeff n) := by
  rw [← hp.derivative, Polynomial.coeff_derivative, add_smul, one_smul, mul_add, mul_one,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]

/-- The end of a path. -/
def value (hp : IsExpPath z p) : zeroCycles R :=
  ⟨p.fst.eval 1, by
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun n _ => by simpa using hp.fst_mem n⟩

theorem value_one : (one (R := R)).value = 1 :=
  Subtype.ext Polynomial.eval_one

theorem value_mul (hp : IsExpPath z p) (hq : IsExpPath w q) :
    (hp.mul hq).value = hp.value * hq.value :=
  Subtype.ext (Polynomial.eval₂_mul_noncomm _ _ fun _ => Commute.one_right _)

theorem value_map (φ : R ⟶ S) (hp : IsExpPath z p) :
    (hp.map φ).value = zeroCyclesMap φ hp.value :=
  Subtype.ext (Polynomial.eval_one_map φ.hom.toAlgHom.toRingHom p.fst)

/-- The classes of the coefficients are the terms of the exponential series. -/
theorem factorial_smul_coeff (hp : IsExpPath z p) (n : ℕ) :
    (n.factorial : k) • toZeroHomology R ⟨p.fst.coeff n, hp.fst_mem n⟩ =
      toZeroHomology R z ^ n := by
  induction n with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_smul, pow_zero, ← map_one (toZeroHomology R)]
    exact congrArg _ (Subtype.ext hp.coeff_zero)
  | succ n ih =>
    have h : ((n : k) + 1) • toZeroHomology R ⟨p.fst.coeff (n + 1), hp.fst_mem (n + 1)⟩ =
        toZeroHomology R z * toZeroHomology R ⟨p.fst.coeff n, hp.fst_mem n⟩ := by
      rw [← map_smul, ← map_mul]
      refine (toZeroHomology_eq_iff).2 ⟨p.snd.coeff n, hp.snd_mem n, ?_⟩
      exact (sub_eq_of_eq_add' (hp.succ_smul_coeff n)).symm
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm, mul_smul, h, mul_comm,
      ← smul_mul_assoc, ih, pow_succ]

theorem pow_eq_zero (hp : IsExpPath z p) : toZeroHomology R z ^ (p.fst.natDegree + 1) = 0 := by
  rw [← hp.factorial_smul_coeff]
  refine (congrArg _ ((congrArg (toZeroHomology R) (Subtype.ext ?_)).trans (map_zero _))).trans
    (smul_zero _)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt p.fst.natDegree.lt_succ_self

variable [Algebra ℚ k]

theorem toZeroHomology_value (hp : IsExpPath z p) :
    toZeroHomology R hp.value = nilpotentExp (k := k) (toZeroHomology R z) := by
  let : Module ℚ R.zeroHomology := Module.compHom _ (algebraMap ℚ k)
  have h (n : ℕ) : toZeroHomology R ⟨p.fst.coeff n, hp.fst_mem n⟩ =
      (n.factorial : ℚ)⁻¹ • toZeroHomology R z ^ n := by
    rw [← hp.factorial_smul_coeff, ← map_natCast (algebraMap ℚ k)]
    exact (inv_smul_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) _).symm
  refine Eq.trans ?_ (IsNilpotent.exp_eq_sum hp.pow_eq_zero).symm
  rw [← Finset.sum_congr rfl fun n _ => h n, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  refine (Polynomial.eval_eq_sum_range 1).trans ((Finset.sum_congr rfl fun n _ => ?_).trans
    (AddSubmonoidClass.coe_finsetSum _ _).symm)
  rw [one_pow, mul_one]

end IsExpPath

variable [Algebra ℚ k]

/-- **Paths with prescribed images.**  A cycle with nilpotent class has a path of exponentials with
given first coefficients of `dt`; under each map that takes these to the coefficients of a path
without further terms, the image is that path. -/
theorem exists_isExpPath {R : CommDGAlgCat.{u} k} (z : zeroCycles R)
    (hz : IsNilpotent (toZeroHomology R z)) (g : ℕ → R.obj.carrier) (hg : ∀ n, g n ∈ R.obj.deg 1)
    (N : ℕ) : ∃ p : PathRing R, IsExpPath z p ∧ ∀ {S : CommDGAlgCat.{u} k} (φ : R ⟶ S)
      (x : PathRing S), IsExpPath (zeroCyclesMap φ z) x →
        (∀ n < N, x.snd.coeff n = φ.hom.toAlgHom (g n)) →
        (∀ n, N ≤ n → x.fst.coeff n = 0 ∧ x.snd.coeff n = 0) → pathMap φ p = x := by
  obtain ⟨M, hM⟩ := hz
  obtain ⟨h, hh, hd⟩ : ∃ h ∈ R.obj.deg 1, R.obj.d h = z.1 ^ (M + 1) := by
    have h0 : toZeroHomology R (z ^ (M + 1)) = 0 := by rw [map_pow, pow_succ, hM, zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  let g' : ℕ → R.obj.carrier := fun n => if n < N then g n else 0
  let c : ℕ → k := fun n => algebraMap ℚ k ((n : ℚ) + 1)⁻¹
  have hc (n : ℕ) : c n * ((n : k) + 1) = 1 := by
    rw [← map_natCast (algebraMap ℚ k), ← map_one (algebraMap ℚ k), ← map_add, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n)]
  let f : ℕ → R.obj.carrier := fun n =>
    Nat.rec 1 (fun n x => c n • (z.1 * x + R.obj.d (g' n))) n
  have hf₀ : f 0 = 1 := rfl
  have hf (n : ℕ) : f (n + 1) = c n • (z.1 * f n + R.obj.d (g' n)) := rfl
  have hg' (n : ℕ) : g' n ∈ R.obj.deg 1 := by
    unfold g'
    split_ifs
    exacts [hg n, zero_mem _]
  have hfm (n : ℕ) : f n ∈ zeroCycles R := by
    induction n with
    | zero => exact one_mem _
    | succ n ih =>
      rw [hf]
      refine Subalgebra.smul_mem _ (add_mem (mul_mem z.2 ih) ⟨?_, R.obj.d_d _⟩) _
      simpa using R.obj.d_mem (hg' n)
  obtain ⟨r, hr⟩ : ∃ r : k, f (N + M) = r • (z.1 ^ M * f N) := by
    clear_value c
    clear hd hM hh
    induction M with
    | zero => exact ⟨1, by rw [one_smul, pow_zero, one_mul, add_zero]⟩
    | succ M ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨c (N + M) * r, ?_⟩
      have h0 : g' (N + M) = 0 := if_neg (by omega)
      rw [← add_assoc, hf, h0, map_zero, add_zero, hr, mul_smul_comm, smul_smul, ← mul_assoc,
        ← pow_succ']
  let e : R.obj.carrier := -(r • (h * f N))
  have he : e ∈ R.obj.deg 1 := neg_mem (Submodule.smul_mem _ _ (by
    simpa using SetLike.mul_mem_graded hh (hfm N).1))
  have hde : z.1 * f (N + M) + R.obj.d e = 0 := by
    rw [map_neg, map_smul, R.obj.d_mul _ hh, (hfm N).2, mul_zero, smul_zero, add_zero, hd, hr,
      mul_smul_comm, ← mul_assoc, ← pow_succ', add_neg_cancel]
  let G : ℕ → R.obj.carrier := fun n => if n < N then g n else if n = N + M then e else 0
  let P (a : ℕ → R.obj.carrier) : R.obj.carrier[X] :=
    ∑ n ∈ Finset.range (N + M + 1), monomial n (a n)
  have hP (a : ℕ → R.obj.carrier) (n : ℕ) :
      (P a).coeff n = if n < N + M + 1 then a n else 0 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
  refine ⟨⟨P f, P G⟩, ⟨?_, fun n => ?_, fun n => ?_, fun n => ?_⟩, fun {S} φ x hx hxg hx0 => ?_⟩
  · exact (hP f 0).trans (if_pos (by omega))
  · refine (hP f n).symm ▸ ?_
    split_ifs
    exacts [hfm n, zero_mem _]
  · refine (hP G n).symm ▸ ?_
    unfold G
    split_ifs
    exacts [hg n, he, zero_mem _, zero_mem _]
  · change (Polynomial.derivative (P f)).coeff n = z.1 * (P f).coeff n + R.obj.d ((P G).coeff n)
    rw [Polynomial.coeff_derivative, hP, hP, hP]
    rcases lt_trichotomy n (N + M) with hn | rfl | hn
    · have h₁ : G n = g' n := by
        unfold G g'
        rw [if_neg hn.ne]
      have h₂ : f (n + 1) * ((n : R.obj.carrier) + 1) = ((n : k) + 1) • f (n + 1) := by
        rw [add_smul, one_smul, mul_add, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
          Nat.cast_comm]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), h₁, h₂, hf, smul_smul, mul_comm,
        hc, one_smul]
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), zero_mul]
      refine hde.symm.trans (congrArg (z.1 * f (N + M) + R.obj.d ·) ?_)
      unfold G
      rw [if_neg (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul, mul_zero, map_zero,
        add_zero]
  · have hφg (n : ℕ) : φ.hom.toAlgHom (g' n) = x.snd.coeff n := by
      unfold g'
      split_ifs with h
      exacts [(hxg n h).symm, (map_zero _).trans (hx0 n (not_lt.1 h)).2.symm]
    have hφf (n : ℕ) : φ.hom.toAlgHom (f n) = x.fst.coeff n := by
      induction n with
      | zero => exact (map_one _).trans hx.coeff_zero.symm
      | succ n ih =>
        rw [hf, map_smul, map_add, map_mul, ih, φ.hom.map_d, hφg]
        refine (congrArg (c n • ·) (hx.succ_smul_coeff n).symm).trans ?_
        rw [smul_smul, hc, one_smul]
    refine PathRing.ext (Polynomial.ext fun n => ?_) (Polynomial.ext fun n => ?_)
    · refine (Polynomial.coeff_map _ n).trans ((congrArg φ.hom.toAlgHom (hP f n)).trans ?_)
      split_ifs with h
      exacts [hφf n, (map_zero _).trans (hx0 n (by omega)).1.symm]
    · refine (Polynomial.coeff_map _ n).trans ((congrArg φ.hom.toAlgHom (hP G n)).trans ?_)
      unfold G
      split_ifs with h₁ h₂ h₃
      · exact (hxg n h₂).symm
      · rw [map_neg, map_smul, map_mul, hφf, (hx0 N le_rfl).1, mul_zero, smul_zero, neg_zero]
        exact (hx0 n (by omega)).2.symm
      exacts [(map_zero _).trans (hx0 n (by omega)).2.symm,
        (map_zero _).trans (hx0 n (by omega)).2.symm]

end LanglandsStatement
