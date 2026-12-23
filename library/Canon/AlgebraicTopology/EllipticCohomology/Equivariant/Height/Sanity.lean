import Canon.AlgebraicTopology.Chromatic.Landweber.Sanity
import Canon.AlgebraicTopology.ComplexOriented.Periodic.Sanity
import Canon.AlgebraicTopology.EllipticCohomology.Equivariant.Height
import Canon.Lemmas.ComplementaryLemmas.FormalHeight.CoordinateLaw
import Canon.Models.FurtherNotions.PeriodicCohomology.Coordinates
import Canon.Models.FurtherNotions.PeriodicCohomology.QuillenGroup
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the height of a cohomology theory

In characteristic `0` every law has height `≤ 0`, in characteristic `p` none has; over `ZMod p` the
multiplicative law has height `≤ 1` and the additive law has no finite height.  Singular cohomology
with coefficients in a ring `R`, made periodic by elements or by an invertible module, has height
`≤ n` if and only if `R` contains the rational numbers.
-/

namespace CohomologyHeightSanity

universe u

open CategoryTheory PowerSeries FormalGroup FormalGroup.FGL

variable (p : ℕ) [hp : Fact p.Prime]

/-- The additive formal group law `𝔾ₐ`. -/
noncomputable abbrev ga (R : Type*) [CommRing R] : FGL R := ⟨FormalGroup.𝔾ₐ⟩

/-- The multiplicative formal group law `𝔾ₘ`. -/
noncomputable abbrev gm (R : Type*) [CommRing R] : FGL R := ⟨FormalGroup.𝔾ₘ⟩

lemma hasSubst_vec {S : Type*} [CommRing S] (a : PowerSeries S) (ha : constantCoeff a = 0) :
    MvPowerSeries.HasSubst ![a, (X : PowerSeries S)] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i
    · exact ha
    · exact constantCoeff_X

lemma nSeries_ga (S : Type*) [CommRing S] (n : ℕ) :
    (FormalGroup.𝔾ₐ : FormalGroup S).nSeries n = (n : PowerSeries S) * X := by
  induction n with
  | zero => simp only [FormalGroup.nSeries, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hs := hasSubst_vec ((n : PowerSeries S) * X) (by simp)
    rw [FormalGroup.nSeries, ih, FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_succ]
    ring

lemma nSeries_gm (S : Type*) [CommRing S] (n : ℕ) :
    (FormalGroup.𝔾ₘ : FormalGroup S).nSeries n = (1 + X : PowerSeries S) ^ n - 1 := by
  induction n with
  | zero => simp only [FormalGroup.nSeries, pow_zero, sub_self]
  | succ n ih =>
    have hs := hasSubst_vec ((1 + X : PowerSeries S) ^ n - 1) (by simp)
    rw [FormalGroup.nSeries, ih, FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

lemma one_add_X_pow_sub_one {S : Type*} [CommRing S] (hp0 : (p : S) = 0) :
    (1 + X : PowerSeries S) ^ p - 1 = X ^ p := by
  have h : (p : PowerSeries S) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := S)) p, hp0, map_zero]
  rw [add_pow_prime_eq hp.out, h]
  simp only [one_pow, mul_one, zero_mul, one_mul, _root_.add_zero, add_sub_cancel_left]

omit hp in
/-- In characteristic `0` every law has height `≤ 0`. -/
theorem hasHeightAtMost_zero_of_charZero {K : Type*} [Field K] [CharZero K] (F : FGL K) :
    F.HasHeightAtMost 0 := fun _ hq h =>
  Nat.cast_ne_zero.2 hq.out.ne_zero (h one_ne_zero).1

/-- In characteristic `p` no law has height `≤ 0`: `[p](t)` is a power series in `t ^ p`. -/
theorem not_hasHeightAtMost_zero_of_charP {K : Type*} [Field K] [CharP K p] (F : FGL K) :
    ¬ F.HasHeightAtMost 0 := fun h =>
  h p ((ComplementaryLemmas.FormalGroup.hasHeightAtLeast_one_iff F).2 (CharP.cast_eq_zero K p))

/-- Over a ring of characteristic `p` the additive law has height `≥ n` for every `n`. -/
lemma ga_hasHeightAtLeast {S : Type*} [CommRing S] (hp0 : (p : S) = 0) (n : ℕ) :
    (ga S).HasHeightAtLeast p n := fun _ => ⟨hp0, 0, by
  rw [nSeries_ga, map_zero, ← map_natCast (PowerSeries.C (R := S)) p, hp0, map_zero, zero_mul]⟩

/-- The additive law over `ZMod p` has no finite height. -/
theorem ga_zmod_not_hasHeightAtMost (n : ℕ) : ¬ (ga (ZMod p)).HasHeightAtMost n :=
  fun h => h p (ga_hasHeightAtLeast p (ZMod.natCast_self p) (n + 1))

/-- The multiplicative law over `ZMod p` has height `≤ 1`. -/
theorem gm_zmod_hasHeightAtMost_one : (gm (ZMod p)).HasHeightAtMost 1 := fun q hq h => by
  obtain ⟨hq0, T, hT⟩ := h two_ne_zero
  rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.out hq.out] at hq0
  subst hq0
  rw [nSeries_gm, one_add_X_pow_sub_one p (ZMod.natCast_self p)] at hT
  have hc := congrArg (coeff p) hT
  rw [coeff_X_pow_self, coeff_expand_of_not_dvd] at hc
  · exact one_ne_zero hc
  · intro hd
    have h21 := (pow_dvd_pow_iff hp.out.ne_zero hp.out.prime.not_isUnit).1
      (by simpa using hd : p ^ 2 ∣ p ^ 1)
    omega

omit hp in
lemma expand_congr {S : Type*} [CommRing S] {a b : ℕ} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
    (φ : PowerSeries S) : PowerSeries.expand a ha φ = PowerSeries.expand b hb φ := by
  subst h; rfl

omit hp in
/-- A law of height `≤ n` has height `≤ n + 1`. -/
lemma hasHeightAtMost_succ_law {K : Type*} [Field K] {F : FGL K} {n : ℕ}
    (h : F.HasHeightAtMost n) : F.HasHeightAtMost (n + 1) := fun q hq h' => h q fun _ => by
  obtain ⟨hp0, T, hT⟩ := h' (by omega)
  refine ⟨hp0, PowerSeries.expand q hq.out.ne_zero T, ?_⟩
  rw [hT, ← PowerSeries.expand_mul]
  exact expand_congr (pow_succ q (n + 1)) _ _ T

omit hp in
/-- A theory of height `≤ n` has height `≤ n + 1`. -/
theorem hasHeightAtMost_succ (T : MultiplicativeCohomologyTheory.{u}) (n : ℕ)
    (h : T.HasHeightAtMost n) : T.HasHeightAtMost (n + 1) := by
  obtain ⟨he, hw, μ, G, hG⟩ := h
  exact ⟨he, hw, μ, G, fun 𝔭 => (hG 𝔭).imp fun F hF => ⟨hF.1, hasHeightAtMost_succ_law hF.2⟩⟩

omit hp in
/-- The height at a point does not depend on the coordinate. -/
theorem hasHeightAtMost_iff_of_hasCoordinateLaw {S K : Type u} [CommRing S] [Field K] {φ : S →+* K}
    {G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}} {F F' : FGL K}
    (h : ComplementaryLemmas.HasCoordinateLaw (CommRingCat.ofHom φ) G F)
    (h' : ComplementaryLemmas.HasCoordinateLaw (CommRingCat.ofHom φ) G F') (n : ℕ) :
    F.HasHeightAtMost n ↔ F'.HasHeightAtMost n :=
  forall₂_congr fun q _ => not_congr (h.hasHeightAtLeast_iff h' q (n + 1))

/-- A theory of height `≤ 0` is rational: every prime number is invertible in `A⁰(∗)`. -/
theorem isUnit_natCast_of_hasHeightAtMost_zero (T : MultiplicativeCohomologyTheory.{u})
    (h : T.HasHeightAtMost 0) : IsUnit (p : T.coeff 0) := by
  by_contra hu
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hu
  obtain ⟨_, _, _, _, hG⟩ := h
  obtain ⟨F, -, hF⟩ := hG ⟨m, hm.isPrime⟩
  have h0 : (p : m.ResidueField) = 0 := by
    rw [← map_natCast (algebraMap (T.coeff 0) m.ResidueField) p]
    exact Ideal.algebraMap_residueField_eq_zero.2 hpm
  have : CharP m.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).2 h0
  exact not_hasHeightAtMost_zero_of_charP p F hF

open QuillenFormalGroupSanity in
omit hp in
/-- Degenerate case: the zero theory has height `≤ 0`, as its ring `A⁰(∗)` has no primes. -/
theorem zeroTheory_hasHeightAtMost : zeroTheory.{0}.HasHeightAtMost 0 :=
  have h (n : ℤ) : Subsingleton (zeroTheory.{0}.coeff n) := inferInstanceAs (Subsingleton PUnit)
  ⟨zeroTheory_isEvenPeriodic.1, EllipticCohomologyTheory.zero.weaklyPeriodic, segreMap,
    zeroQuillenSegre, fun 𝔭 => (𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      ((h 0).elim 0 1 ▸ 𝔭.asIdeal.zero_mem))).elim⟩

section Example

open QuillenFormalGroupSanity ComplementaryLemmas ComplementaryLemmas.PeriodicCohomology
open ComplementaryLemmas.ProjectiveSpace AlgebraicTopology

variable {R : Type} [CommRing R] (w : RingWeights R) (hw : (1 : R) ∈
    AddSubgroup.closure {a | ∃ r s, w.part (-1) r = r ∧ w.part 1 s = s ∧ r * s = a})

/-- The values of a point of a formal group of singular cohomology add up. -/
lemma pointValue_add {μ} (G : w.theory.ClassicalQuillenFormalGroup μ)
    (B : CommAlgCat.{0} (w.theory.coeff 0)) (g h : G.toFunctor.obj B) :
    w.pointValue _ B (G.iso.hom.app B (g + h)) =
      w.pointValue _ B (G.iso.hom.app B g) + w.pointValue _ B (G.iso.hom.app B h) := by
  obtain ⟨⟨χ, _⟩, h₁, h₂, h₃⟩ := G.add_eq B g h
  have e (f : TopCat.of (Point × Point) ⟶ TopCat.of Point)
      (φ : w.theory.DegreeZero (TopCat.of Point) →+* B)
      (hφ : χ.toRingHom.comp (w.theory.degreeZeroMap f) = φ) (l : w.theory.self.coeff (-2)) :
      φ (w.lineClass (X := TopCat.of Point) (x ℤ) l) =
        χ (w.lineClass (X := TopCat.of (Point × Point))
          (singularCohomologyB.map ℤ ℤ 2 f.hom (x ℤ)) l) := by
    subst hφ
    exact congrArg χ (w.map_lineClass f (x ℤ) l)
  refine Subtype.ext (LinearMap.ext fun l => (e μ _ h₃.symm l).trans ?_)
  refine (congrArg (fun c => χ (w.lineClass (X := TopCat.of (Point × Point)) c l))
    (map_multiplication G.unit_left G.unit_right (x ℤ))).trans ?_
  refine (congrArg χ (w.lineClass_add _ _ l)).trans ((map_add χ _ _).trans ?_)
  exact (congrArg₂ _ (e _ _ h₁ l) (e _ _ h₂ l)).symm

include hw in
/-- Every classical Quillen formal group of singular cohomology is the additive group of the line
`A⁻²(∗)`. -/
lemma nonempty_iso_quillenFormalGroup {μ} (G : w.theory.ClassicalQuillenFormalGroup μ) :
    Nonempty (G.toFunctor ≅ (w.quillenFormalGroup hw G.unit_left G.unit_right).toFunctor) :=
  ⟨NatIso.ofComponents (fun B => AddEquiv.toAddCommGrpIso (AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun g => w.pointValue _ B (G.iso.hom.app B g)) (pointValue_add w G B))
      ((w.bijective_pointValue hw _ B).comp (G.iso.app B).toEquiv.bijective))) fun f => by
        ext g
        exact congrArg (w.pointValue _ _) (congrArg (fun k => k g) (G.iso.hom.naturality f))⟩

/-- A number is invertible in `A⁰(∗)` if and only if it is invertible in the coefficients `R`. -/
lemma isUnit_natCast_coeff_iff (q : ℕ) : IsUnit (q : w.theory.coeff 0) ↔ IsUnit (q : R) := by
  refine ⟨fun h => map_natCast w.coefficientHom q ▸ h.map w.coefficientHom, fun h => ?_⟩
  obtain ⟨s, hs⟩ := h.exists_right_inv
  obtain ⟨k, hk⟩ := w.exists_algebraMap (w.part 0 s) (w.part_part 0 s)
  refine .of_mul_eq_one k (w.injective_algebraMap ?_)
  rw [map_mul, map_natCast, map_one, hk, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, hs, w.part_one]

include hw in
/-- **Singular cohomology.**  The theory `Aⁿ(X) = ∏ Hⁿ⁺²ᵏ(X; Rₖ)` has an additive formal group, so
it has height `≤ n` if and only if the ring `R` contains the rational numbers. -/
theorem singular_hasHeightAtMost_iff (n : ℕ) :
    w.theory.HasHeightAtMost n ↔ ∀ q : ℕ, q.Prime → IsUnit (q : R) := by
  refine ⟨fun ⟨_, _, μ, G, hG⟩ q hq => by_contra fun hu => ?_, fun h => ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits
      (mt (isUnit_natCast_coeff_iff w q).1 hu)
    obtain ⟨F, hF, hn⟩ := hG ⟨m, hm.isPrime⟩
    obtain ⟨e⟩ := nonempty_iso_quillenFormalGroup w hw G
    have h := w.hasCoordinateLaw_of_isLocalRing hw (algebraMap (w.theory.coeff 0) m.ResidueField)
    have hG' : HasCoordinateLaw _ G.toFunctor _ :=
      ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e _) ≪≫ h.some⟩
    exact hn q ((hF.hasHeightAtLeast_iff hG' q (n + 1)).2 (ga_hasHeightAtLeast q
      ((map_natCast _ q).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 hqm)) (n + 1)))
  · exact ⟨w.isEven, (MultiplicativeCohomologyTheory.isWeaklyTwoPeriodic_iff _).2
      (w.isWeaklyPeriodic hw), segreMap,
      w.quillenFormalGroup hw segreMap_unit_left segreMap_unit_right, fun 𝔭 => ⟨_,
        w.hasCoordinateLaw_of_isLocalRing hw (algebraMap _ 𝔭.asIdeal.ResidueField), fun q hq hn =>
          (((isUnit_natCast_coeff_iff w q).2 (h q hq.out)).map
            (algebraMap _ 𝔭.asIdeal.ResidueField)).ne_zero
              ((map_natCast _ q).trans (hn n.succ_ne_zero).1)⟩⟩

/-- The theory over the even functions on the circle whose group `A²(∗)` is the module of sections
of the Möbius bundle has height `≤ 0`, although it is not periodic. -/
theorem mobius_hasHeightAtMost_zero :
    mobius.theory.HasHeightAtMost 0 ∧ ¬ mobius.theory.IsPeriodic :=
  ⟨(singular_hasHeightAtMost_iff _ one_mem_closure_mobius 0).2 fun q hq =>
    map_natCast (algebraMap ℝ C(S, ℝ)) q ▸ (IsUnit.mk0 (q : ℝ)
      (Nat.cast_ne_zero.2 hq.ne_zero)).map (algebraMap ℝ C(S, ℝ)), not_isPeriodic_mobius⟩

/-- Periodic singular cohomology with coefficients `ZMod q` has no finite height. -/
theorem zmod_not_hasHeightAtMost (q n : ℕ) [hq : Fact q.Prime] :
    ¬ (RingWeights.trivial (ZMod q)).theory.HasHeightAtMost n := fun h =>
  ((singular_hasHeightAtMost_iff _ (AddSubgroup.subset_closure ⟨1, 1, rfl, rfl, mul_one 1⟩) n).1 h q
    hq.out).ne_zero (ZMod.natCast_self q)

end Example

end CohomologyHeightSanity
