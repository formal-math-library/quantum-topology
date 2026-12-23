import Canon.Lemmas.FurtherTheory.StolzTeichner.ProductUnit
import Canon.Lemmas.FurtherTheory.StolzTeichner.StableClass
import Mathlib.Algebra.DirectSum.Ring

/-!
# The homotopy ring of a ring spectrum

The homotopy groups `π_kR = colim π_{k+n}(R_n)` of an orthogonal ring spectrum `R` form a graded
ring. The product of the classes of loops `p : Iᵈ → R_n` and `q : Iᵉ → R_m`, of degrees `k = d - n`
and `l = e - m`, is `(-1)ⁿˡ` times the class of the loop `(s, t) ↦ p(s) q(t)` in `R_{n+m}`. If `R`
is commutative, the product changes by the sign `(-1)ᵏˡ` when the factors are exchanged.

## Main definitions

* `FurtherTheory.homotopyRing`: the graded ring of the homotopy groups of a ring spectrum.
-/

open CategoryTheory DirectSum FurtherNotions

noncomputable section

namespace FurtherTheory

open StableConjugation

/-- The homotopy group `π_kR = colim π_{k+n}(R_n)` of an orthogonal ring spectrum `R`. -/
def HomotopyPiece (R : OrthogonalRing) (k : ℤ) : Type :=
  OrthogonalSpectrum.naiveHomotopyGroup R.toMatrixGroupSpectrum k

namespace HomotopyPiece

instance (R : OrthogonalRing) (k : ℤ) : AddCommGroup (HomotopyPiece R k) :=
  inferInstanceAs (AddCommGroup (OrthogonalSpectrum.naiveHomotopyGroup R.toMatrixGroupSpectrum k))

variable {R S T : OrthogonalRing} {d e n m : ℕ} {k l r : ℤ}

/-- The class in `π_kR` of a loop `Iᵈ → R_n`, where `d = k + n`. -/
def ofLoop (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) (R.X n) (R.base n)) : HomotopyPiece R k :=
  OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k hd hn ⟦p⟧

theorem exists_ofLoop (x : HomotopyPiece R k) : ∃ (d n : ℕ) (hd : (d : ℤ) = k + n)
    (hn : (-k).toNat + 2 ≤ n) (p : GenLoop (Fin d) (R.X n) (R.base n)), ofLoop hd hn p = x :=
  exists_naiveClass x

theorem ofLoop_congr (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    {p q : GenLoop (Fin d) (R.X n) (R.base n)} (h : GenLoop.Homotopic p q) :
    ofLoop hd hn p = ofLoop hd hn q :=
  congrArg (OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k hd hn) (Quotient.sound h)

theorem ofLoop_transAt (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (i : Fin d)
    (p q : GenLoop (Fin d) (R.X n) (R.base n)) :
    ofLoop hd hn (GenLoop.transAt i p q) = ofLoop hd hn p + ofLoop hd hn q :=
  naiveClass_transAt (X := R.toMatrixGroupSpectrum) hd hn i p q

theorem ofLoop_stabilize (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) (R.X n) (R.base n)) :
    ofLoop (by omega) (by omega) (stabilize R.toMatrixGroupSpectrum p) = ofLoop hd hn p :=
  naiveClass_stabilize R.toMatrixGroupSpectrum k hd hn p

/-- The homomorphism `π_lR → π_rR` that sends the class of a loop `q` to the class of `p · q`, for a
loop `p : Iᵈ → R_n` with `d + l = n + r`. -/
def mulLeft (p : GenLoop (Fin d) (R.X n) (R.base n)) (l r : ℤ) (h : d + l = n + r) :
    HomotopyPiece R l →+ HomotopyPiece R r :=
  classLift R.toMatrixGroupSpectrum l
    (fun _ _ _ _ q => ofLoop (by omega) (by omega) (R.mulLoop p q))
    (fun _ _ _ _ _ _ h => ofLoop_congr _ _ (mulLoop_homotopic R (.refl p) h))
    (fun _ _ _ _ j q q' => by rw [mulLoop_transAt_right, ofLoop_transAt])
    fun _ _ _ _ q => by
      rw [mulLoop_stabilize]
      exact ofLoop_stabilize _ _ _

theorem mulLeft_ofLoop (p : GenLoop (Fin d) (R.X n) (R.base n)) (h : d + l = n + r)
    (he : (e : ℤ) = l + m) (hm : (-l).toNat + 2 ≤ m) (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    mulLeft p l r h (ofLoop he hm q) = ofLoop (by omega) (by omega) (R.mulLoop p q) :=
  classLift_naiveClass (X := R.toMatrixGroupSpectrum) _ _ _ _ he hm q

/-- The suspension of `p` changes the product `p · q` by the sign `(-1)ˡ`. -/
theorem mulLeft_stabilize (p : GenLoop (Fin d) (R.X n) (R.base n)) (h : d + l = n + r)
    (y : HomotopyPiece R l) :
    mulLeft (stabilize R.toMatrixGroupSpectrum p) l r (by omega) y =
      l.negOnePow • mulLeft p l r h y := by
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
  have h1 : stabilize R.toMatrixGroupSpectrum p =
      R.mulLoop p (stabilize R.toMatrixGroupSpectrum (unitLoop R)) :=
    ((mulLoop_stabilize p (unitLoop R)).trans (congrArg (stabilize R.toMatrixGroupSpectrum)
      (GenLoop.ext _ _ fun t => (R.μ_unit n _).2))).symm
  rw [mulLeft_ofLoop, h1]
  refine (naiveClass_mulLoop_assoc R (by omega) (by omega) _ _ _).trans ?_
  refine (mulLeft_ofLoop p h (by omega) (by omega) _).symm.trans ?_
  rw [← map_zsmul_unit]
  exact congrArg (mulLeft p l r h) (naiveClass_unit_mulLoop R he hm q)

variable (R k l) in
/-- The product `π_kR × π_lR → π_{k+l}R`. -/
def pairing : HomotopyPiece R k →+ HomotopyPiece R l →+ HomotopyPiece R (k + l) :=
  classLift R.toMatrixGroupSpectrum k
    (fun _ n _ _ p => (n * l).negOnePow • mulLeft p l (k + l) (by omega))
    (fun _ _ _ _ p p' h => congrArg _ (AddMonoidHom.ext fun y => by
      obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
      rw [mulLeft_ofLoop, mulLeft_ofLoop]
      exact ofLoop_congr _ _ (mulLoop_homotopic R h (.refl q))))
    (fun _ _ _ _ i p p' => by
      rw [← smul_add]
      refine congrArg _ (AddMonoidHom.ext fun y => ?_)
      obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
      rw [AddMonoidHom.add_apply, mulLeft_ofLoop, mulLeft_ofLoop, mulLeft_ofLoop,
        mulLoop_transAt_left, ofLoop_transAt])
    fun _ n hd _ p => by
      ext y
      rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, mulLeft_stabilize p (by omega) y,
        smul_smul, ← Int.negOnePow_add]
      refine congrArg (· • _) ((Int.negOnePow_eq_iff _ _).2 ⟨l, ?_⟩)
      push_cast
      ring

theorem pairing_ofLoop (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (he : (e : ℤ) = l + m)
    (hm : (-l).toNat + 2 ≤ m) (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    pairing R k l (ofLoop hd hn p) (ofLoop he hm q) =
      (n * l).negOnePow • ofLoop (by omega) (by omega) (R.mulLoop p q) := by
  rw [← mulLeft_ofLoop p (by omega) he hm q]
  exact DFunLike.congr_fun (classLift_naiveClass (X := R.toMatrixGroupSpectrum) _ _ _ _ hd hn p)
    (ofLoop he hm q)

theorem mk_ofLoop {k' : ℤ} (hk : k = k') (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) (R.X n) (R.base n)) :
    GradedMonoid.mk (A := HomotopyPiece R) k (ofLoop hd hn p) =
      GradedMonoid.mk k' (ofLoop (hk ▸ hd) (hk ▸ hn) p) := by
  subst hk
  rfl

theorem mk_smul {k k' : ℤ} {x : HomotopyPiece R k} {y : HomotopyPiece R k'}
    (h : GradedMonoid.mk (A := HomotopyPiece R) k x = GradedMonoid.mk k' y) (u : ℤˣ) :
    GradedMonoid.mk (A := HomotopyPiece R) k (u • x) = GradedMonoid.mk k' (u • y) := by
  cases h
  rfl

instance : GradedMonoid.GOne (HomotopyPiece R) where
  one := ofLoop (zero_add _).symm le_rfl (stabilize R.toMatrixGroupSpectrum
    (stabilize R.toMatrixGroupSpectrum (unitLoop R)))

instance : GradedMonoid.GMul (HomotopyPiece R) where
  mul {k l} x y := pairing R k l x y

/-- The product of the classes of loops in the graded monoid. -/
theorem smul_ofLoop_mul (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (he : (e : ℤ) = l + m)
    (hm : (-l).toNat + 2 ≤ m) (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) (u v : ℤˣ) :
    GradedMonoid.mk k (u • ofLoop hd hn p) * GradedMonoid.mk l (v • ofLoop he hm q) =
      GradedMonoid.mk (k + l)
        ((u * v * (n * l).negOnePow) • ofLoop (by omega) (by omega) (R.mulLoop p q)) := by
  refine congrArg (GradedMonoid.mk (k + l)) ?_
  show pairing R k l (u • _) (v • _) = _
  rw [Units.smul_def, Units.smul_def v, map_zsmul, map_zsmul, AddMonoidHom.smul_apply,
    pairing_ofLoop, mul_smul, mul_smul, Units.smul_def u, Units.smul_def v]
  exact smul_comm _ _ _

theorem mul_unit (x : GradedMonoid (HomotopyPiece R)) : x * 1 = x := by
  obtain ⟨k, x⟩ := x
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  refine (congrArg (GradedMonoid.mk (k + 0))
    (pairing_ofLoop hd hn (zero_add _).symm le_rfl p _)).trans ?_
  rw [mul_zero, Int.negOnePow_zero, one_smul, mulLoop_stabilize, mulLoop_stabilize,
    show R.mulLoop p (unitLoop R) = p from GenLoop.ext _ _ fun t => (R.μ_unit n _).2]
  refine (mk_ofLoop (add_zero k) _ _ _).trans (congrArg (GradedMonoid.mk k) ?_)
  exact (ofLoop_stabilize (by omega) (by omega) _).trans (ofLoop_stabilize hd hn p)

theorem unit_mul (x : GradedMonoid (HomotopyPiece R)) : 1 * x = x := by
  obtain ⟨k, x⟩ := x
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  have h1 : mulLeft (unitLoop R) k k (by omega) (ofLoop hd hn p) = ofLoop hd hn p := by
    rw [mulLeft_ofLoop]
    refine StableSign.naiveClass_congr (X := R.toMatrixGroupSpectrum) (zero_add d) (zero_add n) _ p
      fun t => (mul_heq R (zero_add n) rfl (zero_add n) _ _).trans (heq_of_eq ?_)
    exact ((R.μ_unit n _).1).trans (congrArg p (funext fun i => congrArg t (Fin.ext (zero_add _))))
  refine (congrArg (GradedMonoid.mk (0 + k))
    (pairing_ofLoop (zero_add _).symm le_rfl hd hn _ p)).trans ?_
  refine (mk_smul (mk_ofLoop (zero_add k) _ _ _) _).trans (congrArg (GradedMonoid.mk k) ?_)
  rw [← mulLeft_ofLoop _ (by omega) hd hn p, mulLeft_stabilize _ (by omega),
    mulLeft_stabilize _ (by omega), h1, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  rw [Int.negOnePow_even _ ⟨2 * k, by push_cast; ring⟩, one_smul]

theorem mul_assoc' (x y z : GradedMonoid (HomotopyPiece R)) : x * y * z = x * (y * z) := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  obtain ⟨k, z⟩ := z
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
  obtain ⟨f, l, hf, hl, r, rfl⟩ := exists_ofLoop z
  have h1 := smul_ofLoop_mul hd hn he hm p q 1 1
  have h2 := smul_ofLoop_mul he hm hf hl q r 1 1
  simp only [one_smul, one_mul] at h1 h2
  have h3 := smul_ofLoop_mul (k := i + j) (l := k) (by omega) (by omega) hf hl (R.mulLoop p q) r
    (n * j).negOnePow 1
  have h4 := smul_ofLoop_mul (k := i) (l := j + k) hd hn (by omega) (by omega) p
    (R.mulLoop q r) 1 (m * k).negOnePow
  simp only [one_smul, one_mul, mul_one] at h3 h4
  refine (congrArg (· * GradedMonoid.mk k _) h1).trans (h3.trans (Eq.trans ?_ (h4.symm.trans
    (congrArg (GradedMonoid.mk i _ * ·) h2.symm))))
  have h : (n * j).negOnePow * ((n + m : ℕ) * k).negOnePow =
      (m * k).negOnePow * (n * (j + k)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    push_cast
    ring
  rw [h]
  refine mk_smul ((mk_ofLoop (add_assoc i j k) _ _ _).trans (congrArg (GradedMonoid.mk _) ?_)) _
  exact naiveClass_mulLoop_assoc R _ _ p q r

/-- **Graded commutativity**: `x y = (-1)^(kl) y x` for `x ∈ π_kR` and `y ∈ π_lR`, if `R` is
commutative. -/
theorem mul_comm' (hR : IsCommutativeRing R) (x : HomotopyPiece R k) (y : HomotopyPiece R l) :
    GradedMonoid.mk k x * GradedMonoid.mk l y =
      GradedMonoid.mk (l + k) ((k * l).negOnePow • pairing R l k y x) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
  rw [pairing_ofLoop]
  refine (congrArg (GradedMonoid.mk (k + l)) ((pairing_ofLoop hd hn he hm p q).trans
    (naiveClass_mulLoop_comm hR hd he (by omega) p q))).trans ?_
  exact mk_smul (mk_smul (mk_ofLoop (add_comm k l) _ _ _) _) _

end HomotopyPiece

open HomotopyPiece

/-- The homotopy groups `π_kR` of a ring spectrum `R` form a graded ring. The product of the classes
of `p : Sᵏ⁺ⁿ → R_n` and `q : Sˡ⁺ᵐ → R_m` is `(-1)ⁿˡ` times the class of `p · q`, and the unit maps
`Sⁿ → R_n` represent `1`. It is the only structure of graded ring with this product
(`FurtherTheory.eq_homotopyRing_iff`); if `R` is commutative, the ring is graded commutative
(`FurtherTheory.HomotopyPiece.mul_comm'`).

See more: lurie-ha p.1200, schwede-symmetric-spectra p.123, schwede-global-homotopy-theory p.364
Convention: homotopy groups are taken for the trivial group; ring spectra are orthogonal, so that these groups are the naive ones; the sign `(-1)ⁿˡ` belongs to spheres `Sᵏ⁺ⁿ` with the `k` coordinates first. -/
protected instance homotopyRing (R : OrthogonalRing) : GRing (HomotopyPiece R) where
  mul_zero x := map_zero _
  zero_mul y := DFunLike.congr_fun (map_zero _) y
  mul_add x y z := map_add _ y z
  add_mul x y z := DFunLike.congr_fun (map_add _ x y) z
  one_mul := unit_mul
  mul_one := mul_unit
  mul_assoc := mul_assoc'
  natCast n := n • GradedMonoid.GOne.one
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • GradedMonoid.GOne.one
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

end FurtherTheory
