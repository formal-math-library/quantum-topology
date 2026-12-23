import Canon.FurtherTheory.StolzTeichner.HomotopyRing
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Loops
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.CoefficientMap

/-!
# The homotopy groups of the Eilenberg–MacLane ring spectrum

The ring spectrum of a commutative ring `R` has `π₀ = R`, and no homotopy groups in other degrees.
An element `r` of `R` belongs to the class of the loops that send a point of the `n`-cube to the
`r`-fold multiple of its image in the `n`-sphere.

## Main definitions and results

* `ComplementaryLemmas.LinearSphereRing.toHomotopyRing`: the homomorphism from `R` to `π₀`, with
  `ComplementaryLemmas.LinearSphereRing.bijective_toHomotopyRing`.
* `ComplementaryLemmas.LinearSphereRing.subsingleton_homotopyPiece`: the other groups are trivial.
-/

open FurtherTheory FurtherTheory.StableConjugation OrthogonalSpectrum FurtherNotions
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open LinearSphere

variable (R : Type) [CommRing R]

/-- The Eilenberg–MacLane ring spectrum has no homotopy groups in degrees other than zero. -/
theorem subsingleton_homotopyPiece {k : ℤ} (hk : k ≠ 0) :
    Subsingleton (HomotopyPiece (linearSphereRing R).obj k) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨d, n, hd, hn, p, rfl⟩ := HomotopyPiece.exists_ofLoop x
    exact (HomotopyPiece.ofLoop_congr hd hn (homotopic_const (by omega) p)).trans
      (naiveClass_const (reducedLinearization R) hd hn)

variable {R}

/-- The class of the multiples of the fundamental loop. -/
def multipleClass (r : R) (n : ℕ) (hn : 2 ≤ n) : HomotopyRing (linearSphereRing R) :=
  HomotopyRing.mk ⟨⟨n, hn⟩, multipleLoop r n⟩

theorem homotopyGroupEquiv_multipleClass (r : R) (n : ℕ) (hn : 2 ≤ n) :
    homotopyGroupEquiv (linearSphereRing R) 0 (multipleClass r n hn) =
      loopClass (X := reducedLinearization R) hn (multipleLoop r n) :=
  HomotopyRing.homotopyGroupEquiv_ofLoop hn _

theorem stabLoops_multipleLoop (r : R) (n m : ℕ) :
    stabLoops (X := reducedLinearization R) (multipleLoop r n) m = multipleLoop r (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg stabLoop ih).trans (stabilize_multipleLoop r (n + m))

theorem multipleClass_add (r : R) (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    multipleClass r (n + m) (hn.trans (n.le_add_right m)) = multipleClass r n hn := by
  refine (homotopyGroupEquiv (linearSphereRing R) 0).injective ?_
  rw [homotopyGroupEquiv_multipleClass, homotopyGroupEquiv_multipleClass, ← stabLoops_multipleLoop]
  exact loopClass_stabLoops hn _ m

theorem mulLoop_multipleLoop (r s : R) (n m : ℕ) :
    (linearSphereRing R).obj.mulLoop (n := n) (m := m) (multipleLoop r n) (multipleLoop s m) =
      multipleLoop (r * s) (n + m) := by
  classical
  refine GenLoop.ext _ _ fun t => LinearSphere.ext fun x => ?_
  refine (congrArg₂ (· * ·) (coeff_multipleLoop r (fun i => t (Fin.castAdd m i)) fun i =>
    x (Fin.castAdd m i)) (coeff_multipleLoop s (fun j => t (Fin.natAdd n j)) fun j =>
      x (Fin.natAdd n j))).trans (Eq.trans ?_ (coeff_multipleLoop (r * s) t x).symm)
  have hx : (∀ i, t i = place (x i)) ↔ (∀ i, t (Fin.castAdd m i) = place (x (Fin.castAdd m i))) ∧
      ∀ j, t (Fin.natAdd n j) = place (x (Fin.natAdd n j)) :=
    ⟨fun h => ⟨fun i => h _, fun j => h _⟩, fun h => Fin.addCases h.1 h.2⟩
  simp only [hx]
  split_ifs <;> simp_all

theorem unitLoop_eq : unitLoop (linearSphereRing R).obj = multipleLoop (1 : R) 0 := by
  classical
  refine GenLoop.ext _ _ fun t => LinearSphere.ext fun x => ?_
  exact (value_one x).trans ((coeff_multipleLoop 1 t x).trans (if_pos fun i => i.elim0)).symm

variable (R) in
/-- The ring homomorphism from `R` to `π₀`. -/
def toHomotopyRing : R →+* HomotopyRing (linearSphereRing R) :=
  RingHom.mk' {
    toFun := fun r => multipleClass r 2 le_rfl
    map_one' := congrArg (fun p => HomotopyRing.mk (A := linearSphereRing R) ⟨⟨2, le_rfl⟩, p⟩)
      (((congrArg (fun p => stabilize _ (stabilize _ p)) unitLoop_eq).trans
        ((congrArg (stabilize _) (stabilize_multipleLoop (1 : R) 0)).trans
          (stabilize_multipleLoop (1 : R) 1))).symm)
    map_mul' := fun r s => by
      refine (multipleClass_add (r * s) 2 le_rfl 2).symm.trans ?_
      refine Eq.trans ?_ (HomotopyRing.mk_mul _ _).symm
      exact congrArg (fun p => HomotopyRing.mk ⟨⟨2 + 2, _⟩, p⟩)
        (mulLoop_multipleLoop r s 2 2).symm }
    fun r s => by
      refine (homotopyGroupEquiv (linearSphereRing R) 0).injective ?_
      refine Eq.trans ?_ (map_add (homotopyGroupEquiv (linearSphereRing R) 0) _ _).symm
      refine (homotopyGroupEquiv_multipleClass _ _ _).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (homotopyGroupEquiv_multipleClass r _ _) (homotopyGroupEquiv_multipleClass s _ _)).symm)
      refine Eq.trans (congrArg (loopClass _) ?_) (naiveClass_sumLoop _ _ _ _)
      refine GenLoop.ext _ _ fun t => LinearSphere.ext fun x => ?_
      classical
      refine (coeff_multipleLoop (r + s) t x).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (coeff_multipleLoop r t x) (coeff_multipleLoop s t x)).symm)
      split_ifs
      exacts [rfl, (add_zero 0).symm]

theorem bijective_toHomotopyRing : Function.Bijective (toHomotopyRing R) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun x => ?_⟩
  · have h : loopClass (X := reducedLinearization R) le_rfl (multipleLoop r 2) =
        loopClass (X := reducedLinearization R) le_rfl GenLoop.const :=
      (homotopyGroupEquiv_multipleClass r 2 le_rfl).symm.trans ((congrArg _ hr).trans
        ((map_zero _).trans (naiveClass_const (reducedLinearization R) _ _).symm))
    obtain ⟨m, hm⟩ := (loopClass_eq_iff le_rfl).1 h
    have hc : stabLoops (X := reducedLinearization R) (GenLoop.const : Loop R 2 2) m =
        GenLoop.const := by
      clear hm
      induction m with
      | zero => rfl
      | succ m ih => exact (congrArg stabLoop ih).trans stabilize_const
    rw [hc, stabLoops_multipleLoop] at hm
    exact eq_zero_of_homotopic hm
  · obtain ⟨⟨⟨n, hn⟩, p⟩, rfl⟩ := HomotopyRing.mk_surjective x
    obtain ⟨r, hr⟩ := exists_homotopic_multipleLoop p
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨r, (multipleClass_add r 2 le_rfl m).symm.trans ?_⟩
    refine (homotopyGroupEquiv (linearSphereRing R) 0).injective ?_
    exact (homotopyGroupEquiv_multipleClass r _ hn).trans
      ((loopClass_eq_of_homotopic (X := reducedLinearization R) hn hr).symm.trans
        (HomotopyRing.homotopyGroupEquiv_ofLoop hn p).symm)

end ComplementaryLemmas.LinearSphereRing
