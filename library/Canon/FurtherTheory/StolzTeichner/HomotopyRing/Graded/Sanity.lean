import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereGroups

/-!
# Tests for the homotopy ring of a ring spectrum

The product of the classes of loops, the unit, graded commutativity and maps of ring spectra. The
sphere is the example: its homotopy ring vanishes in negative degrees and is the ring of integers in
degree zero.
-/

namespace FurtherTheory

open CategoryTheory DirectSum FurtherNotions

namespace HomotopyPiece

open StableConjugation

variable {R S : OrthogonalRing} {d e n m : ℕ} {k l : ℤ}

/-- The product of the classes of two loops `p : Iᵏ⁺ⁿ → R_n` and `q : Iˡ⁺ᵐ → R_m` is the class of
`p · q`, up to the sign `(-1)ⁿˡ`. -/
theorem of_mul_of_eq (hk : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (hl : (e : ℤ) = l + m)
    (hm : (-l).toNat + 2 ≤ m) (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    of (HomotopyPiece R) k (OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k hk hn ⟦p⟧) *
        of _ l (OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum l hl hm ⟦q⟧) =
      of _ (k + l) ((n * l).negOnePow •
        OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum (k + l) (by omega) (by omega)
          ⟦R.mulLoop p q⟧) :=
  (of_mul_of _ _).trans
    (congrArg (of (HomotopyPiece R) (k + l)) (pairing_ofLoop hk hn hl hm p q))

variable (R) in
/-- The unit map `Sⁿ → R_n` in the coordinates of the cube. -/
noncomputable def unitLoops : ∀ n, GenLoop (Fin n) (R.X n) (R.base n)
  | 0 => unitLoop R
  | n + 1 => stabilize R.toMatrixGroupSpectrum (unitLoops n)

/-- The unit maps `Sⁿ → R_n` represent the unit of the homotopy ring. -/
theorem one_eq (hn : 2 ≤ n) : (1 : ⨁ k, HomotopyPiece R k) = of _ 0
    (OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum 0 (zero_add _).symm hn
      ⟦unitLoops R n⟧) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine ih.trans (congrArg (of (HomotopyPiece R) 0) ?_)
    exact (ofLoop_stabilize (zero_add _).symm hn (unitLoops R n)).symm

/-- The homotopy ring of a commutative ring spectrum is commutative up to the sign `(-1)ᵏˡ`. -/
theorem of_mul_of_comm (hR : IsCommutativeRing R) (x : HomotopyPiece R k) (y : HomotopyPiece R l) :
    of (HomotopyPiece R) k x * of _ l y = (k * l).negOnePow • (of _ l y * of _ k x) := by
  rw [of_mul_of, of_mul_of, Units.smul_def, ← map_zsmul]
  exact of_eq_of_gradedMonoid_eq (mul_comm' hR x y)

/-- The homotopy groups of the ring spectrum underlying a commutative ring spectrum are those of its
underlying sequential spectrum. -/
theorem nonempty_addEquiv (A : CommutativeRingSpectrum) :
    Nonempty ((⨁ k, Additive ((underlyingSpectrum.obj A).homotopyGroup k)) ≃+
      ⨁ k, HomotopyPiece A.obj k) :=
  ⟨DFinsupp.mapRange.addEquiv (homotopyGroupEquiv A)⟩

section Map

/-- The homomorphism `π_kR → π_kS` induced by a map of ring spectra. -/
noncomputable def map (φ : R ⟶ S) (k : ℤ) : HomotopyPiece R k →+ HomotopyPiece S k :=
  classLift R.toMatrixGroupSpectrum k (fun _ _ hd hn p => ofLoop hd hn (mapLoop φ.toHom p))
    (fun _ n hd hn _ _ h => ofLoop_congr hd hn
      (ContinuousMap.HomotopicRel.comp_continuousMap h ⟨φ.f n, φ.continuous_f n⟩))
    (fun _ _ hd hn i p q => by
      refine Eq.trans ?_ (ofLoop_transAt hd hn i _ _)
      refine congrArg (ofLoop hd hn) (GenLoop.ext _ _ fun t => ?_)
      change φ.f _ (GenLoop.transAt i p q t) = _
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split_ifs <;> rfl)
    fun _ _ hd hn p => by
      rw [← ofLoop_stabilize hd hn]
      exact congrArg (ofLoop (by omega) (by omega)) (mapLoop_stabilize φ.toHom p)

theorem map_ofLoop (φ : R ⟶ S) (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) (R.X n) (R.base n)) :
    map φ k (ofLoop hd hn p) = ofLoop hd hn (mapLoop φ.toHom p) :=
  classLift_naiveClass (X := R.toMatrixGroupSpectrum) _ _ _ _ hd hn p

/-- A map of ring spectra induces a homomorphism of graded rings, which sends the class of a loop to
the class of its image. -/
theorem exists_ringHom (φ : R ⟶ S) : ∃ f : (⨁ k, HomotopyPiece R k) →+* ⨁ k, HomotopyPiece S k,
    ∀ {d n : ℕ} {k : ℤ} (hk : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
      (p : GenLoop (Fin d) (R.X n) (R.base n)),
      f (of _ k (OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k hk hn ⟦p⟧)) = of _ k
        (OrthogonalSpectrum.naiveClass S.toMatrixGroupSpectrum k hk hn ⟦mapLoop φ.toHom p⟧) := by
  refine ⟨toSemiring (fun k => (of (HomotopyPiece S) k).comp (map φ k)) (congrArg (of _ 0) ?_)
    fun {k l} x y => (congrArg (of (HomotopyPiece S) (k + l)) ?_).trans (of_mul_of _ _).symm,
    fun hk hn p => (toSemiring_of _ _ _ _ _).trans (congrArg (of _ _) (map_ofLoop φ hk hn p))⟩
  · refine (map_ofLoop φ _ _ _).trans (congrArg (ofLoop _ _) ?_)
    refine (mapLoop_stabilize φ.toHom _).trans (congrArg (stabilize S.toMatrixGroupSpectrum)
      ((mapLoop_stabilize φ.toHom _).trans (congrArg (stabilize S.toMatrixGroupSpectrum) ?_)))
    exact GenLoop.ext _ _ fun t => φ.f_ι
  · obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
    obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
    refine (congrArg (map φ (k + l)) (pairing_ofLoop hd hn he hm p q)).trans (Eq.trans ?_
      (congrArg₂ (fun x y => pairing S k l x y) (map_ofLoop φ hd hn p)
        (map_ofLoop φ he hm q)).symm)
    rw [pairing_ofLoop, Units.smul_def, map_zsmul, map_ofLoop]
    exact congrArg (_ • ofLoop _ _ ·) (GenLoop.ext _ _ fun t => φ.f_μ _ _ _ rfl _ _)

end Map

/-- Example: the homotopy ring vanishes when the unit of the ring spectrum is the base point. -/
theorem subsingleton_of_ι_eq_base (h : R.ι = R.base 0) : Subsingleton (⨁ k, HomotopyPiece R k) := by
  refine subsingleton_of_zero_eq_one (Eq.symm ((one_eq le_rfl).trans ?_))
  refine (congrArg (of (HomotopyPiece R) 0) (Eq.trans ?_ (naiveClass_const R.toMatrixGroupSpectrum
    (zero_add _).symm le_rfl))).trans (map_zero _)
  refine congrArg (fun p => OrthogonalSpectrum.naiveClass _ 0 _ _ ⟦p⟧) (GenLoop.ext _ _ fun t => ?_)
  refine (congrArg (R.σ 1 1 2 rfl · _) ?_).trans (R.σ_base 1 1 2 rfl _)
  exact (congrArg (R.σ 0 1 1 rfl · _) h).trans (R.σ_base 0 1 1 rfl _)

/-- Example: the homotopy groups of the sphere vanish in negative degrees. -/
theorem subsingleton_sphere (hk : k < 0) : Subsingleton (HomotopyPiece sphereRing.obj k) :=
  subsingleton_sphere_of_neg hk

/-- A ring whose additive group is infinite cyclic is the ring of integers. -/
theorem nonempty_ringEquiv_int {R : Type*} [Ring R] (e : R ≃+ ℤ) : Nonempty (R ≃+* ℤ) := by
  have he (x : R) : x = e x • e.symm 1 := e.injective (by
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one])
  have h1 : e 1 * e (e.symm 1 * e.symm 1) = 1 := by
    have h : e.symm 1 = e 1 • (e.symm 1 * e.symm 1) := by
      rw [← mul_smul_comm, ← he 1, mul_one]
    rw [← smul_eq_mul, ← map_zsmul, ← h, e.apply_symm_apply]
  refine ⟨(RingEquiv.ofBijective (Int.castRingHom R) ⟨fun a b h => ?_, fun x => ?_⟩).symm⟩
  · have h : e (a • 1) = e (b • 1) := congrArg e (by simpa using h)
    rw [map_zsmul, map_zsmul] at h
    exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h1) h
  · refine ⟨e x * e (e.symm 1 * e.symm 1), ?_⟩
    rw [eq_intCast, ← zsmul_one]
    refine e.injective ?_
    rw [map_zsmul, smul_eq_mul, mul_assoc, mul_comm (e _) (e 1), h1, mul_one]

/-- Example: the homotopy ring of the sphere is the ring of integers in degree zero. -/
theorem nonempty_sphere_ringEquiv_int : Nonempty (HomotopyPiece sphereRing.obj 0 ≃+* ℤ) :=
  nonempty_ringEquiv_int (R := HomotopyPiece sphereRing.obj 0) sphereZeroEquiv.symm

end HomotopyPiece

end FurtherTheory
