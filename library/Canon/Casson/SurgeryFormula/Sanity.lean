/-
Tests for Casson's surgery formula on the set of oriented integral homology 3-spheres.
-/
import Canon.Casson.SurgeryFormula
import Canon.Casson.Basic.Sanity
import Canon.Manifold3.FiniteType.Sanity
import Canon.Manifold.OrientedDiffeomorphic.Sanity
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Tests for Casson's surgery formula

No map is shown here to obey the formula: that one exists is Casson's theorem.  The tests link
the notion with `Casson.IsCassonInvariant`, give the values that the formula forces, and show
maps that fail it.

* Link with the Casson invariant.  A map of classes obeys the formula exactly when the function
  of manifolds that it gives is a Casson invariant; every Casson invariant is given by exactly
  one map of classes, which obeys the formula; so exactly one map obeys the formula if and only
  if there is exactly one Casson invariant, the statement of Casson's theorem.
* The first clause: the 3-sphere has one class, whichever orientation it is given, so the clause
  says that the map vanishes at the class of the 3-sphere with its standard orientation.
* The second clause asks nothing of tubes that reverse orientation, along which there is no
  oriented surgery: read through such a tube the slope `1/n` would be `-1/n`.
* The second clause, in the form of the source: the values at the surgeries with slopes
  `1/(n + 1)` and `1/n` differ by half of the second derivative, as rational numbers; the two
  surgeries are homology spheres, so nothing is asked of them beyond the surgery.
* Consequences: after `n` steps, twice the difference between the values at the surgery with
  slope `1/n` and at the given homology sphere is `n * Δ''(1)`; two maps obeying the formula
  agree at a surgery as soon as they agree at the previous one.
* Values: at the surgery with slope `1/m` on the trefoil of the 3-sphere the value is `m`; the
  surgery with slope `1` is a class other than that of the 3-sphere, with value `1`; a map
  obeying the formula takes every integer value.
* Non-examples: bounded maps, among them the zero map, the constant maps and the map that is `0`
  at the 3-sphere and `1` elsewhere; the double and the negative of a map obeying the formula,
  and the sum of two such maps, so that the factor and the sign of the formula matter.
-/

namespace Casson.SurgeryFormulaSanity

open scoped Manifold ContDiff LaurentPolynomial

open Manifold3

variable {lam lam' : HomologySphereClass → ℤ}

/-! ### Maps of classes and functions of manifolds -/

/-- The function of oriented integral homology spheres given by a map of their classes: its
value on a homology sphere is the value of the map at the class of that homology sphere. -/
def ofClass (lam : HomologySphereClass → ℤ) : Casson.Sanity.Invariant :=
  fun M _ _ _ _ o hM =>
    lam (HomologySphereClass.mk (@BordismB.ClosedOrientedManifold.mk 3 M _ _ hM.2.2.1 _ _ o) hM)

/-- **Link with the Casson invariant.**  A map of classes obeys Casson's surgery formula exactly
when the function of oriented integral homology spheres that it gives is a Casson invariant:
the invariance under orientation-preserving diffeomorphisms, which a Casson invariant has by
definition, is what makes a function of manifolds a map of classes. -/
theorem obeysSurgeryFormula_iff_isCassonInvariant (lam : HomologySphereClass → ℤ) :
    ObeysSurgeryFormula lam ↔ IsCassonInvariant (ofClass lam) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun o h => h1 o h, ?_⟩
    · intro M _ _ _ _ o hM N _ _ _ _ o' hN f hf
      exact congrArg lam (Quot.sound ⟨f, hf⟩)
    · intro M _ _ _ _ o hM K T m n N _ _ _ _ oN hN N' _ _ _ _ oN' hN' Δ hT hmn s1 s0 hΔ
      exact h2 (@BordismB.ClosedOrientedManifold.mk 3 M _ _ hM.2.2.1 _ _ o) hM K T m n
        (@BordismB.ClosedOrientedManifold.mk 3 N _ _ hN.2.2.1 _ _ oN) hN
        (@BordismB.ClosedOrientedManifold.mk 3 N' _ _ hN'.2.2.1 _ _ oN') hN' Δ hT s1.2.1 hmn
        s1 s0 hΔ
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun o h => h2 o h, ?_⟩
    intro M hM K T m n N hN N' hN' Δ hT _ hmn s1 s0 hΔ
    exact h3 M.carrier M.orientation hM K T m n N.carrier N.orientation hN N'.carrier
      N'.orientation hN' Δ hT hmn s1 s0 hΔ

/-- A map of classes is determined by the function of manifolds that it gives: every class is
the class of a homology sphere. -/
theorem ofClass_injective : Function.Injective ofClass := by
  intro lam₁ lam₂ h
  funext x
  induction x using Quot.ind with
  | mk a =>
    exact congrArg (fun F : Casson.Sanity.Invariant => F a.1.carrier a.1.orientation a.2) h

/-- **Casson invariants are the maps of classes that obey the formula.**  Every Casson invariant
is the function of manifolds given by exactly one map of classes, and that map obeys Casson's
surgery formula. -/
theorem existsUnique_obeysSurgeryFormula_and_ofClass_eq {Lam : Casson.Sanity.Invariant}
    (h : IsCassonInvariant Lam) :
    ∃! lam : HomologySphereClass → ℤ, ObeysSurgeryFormula lam ∧ ofClass lam = Lam := by
  have hinv := h.1
  let lam₀ : HomologySphereClass → ℤ :=
    Quot.lift (fun M : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier} => Lam M.1.carrier M.1.orientation M.2)
      (fun M N ⟨f, hf⟩ => hinv M.1.carrier M.1.orientation M.2 N.1.carrier N.1.orientation N.2
        f hf)
  have hlift : ofClass lam₀ = Lam := rfl
  exact ⟨lam₀, ⟨(obeysSurgeryFormula_iff_isCassonInvariant lam₀).2 h, hlift⟩,
    fun lam' h' => ofClass_injective (h'.2.trans hlift.symm)⟩

/-- **Casson's theorem for maps of classes.**  Exactly one map from the set of oriented integral
homology spheres to the integers obeys Casson's surgery formula if and only if there is exactly
one Casson invariant. -/
theorem existsUnique_obeysSurgeryFormula_iff :
    (∃! lam : HomologySphereClass → ℤ, ObeysSurgeryFormula lam) ↔
      ∃! Lam : Casson.Sanity.Invariant, IsCassonInvariant Lam := by
  constructor
  · rintro ⟨lam, h, huniq⟩
    refine ⟨ofClass lam, (obeysSurgeryFormula_iff_isCassonInvariant lam).1 h, fun Lam hLam => ?_⟩
    obtain ⟨lam', ⟨h', rfl⟩, -⟩ := existsUnique_obeysSurgeryFormula_and_ofClass_eq hLam
    rw [huniq lam' h']
  · rintro ⟨Lam, h, huniq⟩
    obtain ⟨lam, ⟨hlam, rfl⟩, -⟩ := existsUnique_obeysSurgeryFormula_and_ofClass_eq h
    exact ⟨lam, hlam, fun lam' h' => ofClass_injective
      (huniq _ ((obeysSurgeryFormula_iff_isCassonInvariant lam').1 h'))⟩

/-! ### The first clause -/

/-- The 3-sphere has one class: with any orientation, the unit sphere of `ℝ⁴` has the class of
the sphere with its standard orientation. -/
theorem mk_sphere_eq
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : IsIntegralHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HomologySphereClass.mk
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } h =
      HomologySphereClass.mk FiniteTypeSanity.sphere
        FiniteTypeSanity.isIntegralHomologySphere_sphere := by
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · rfl
  · exact ((FiniteTypeSanity.mk_eq_mk_iff FiniteTypeSanity.sphere
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := -Manifold.sphereOrientation 3 }
      FiniteTypeSanity.isIntegralHomologySphere_sphere h).2
      (Manifold.Orientation.diffeomorphic_neg_sphereOrientation 3)).symm

/-- A map obeying Casson's surgery formula vanishes at the class of the 3-sphere. -/
theorem sphere_eq_zero (h : ObeysSurgeryFormula lam) :
    lam (HomologySphereClass.mk FiniteTypeSanity.sphere
        FiniteTypeSanity.isIntegralHomologySphere_sphere) = 0 :=
  h.1 _ _

/-- A map obeying Casson's surgery formula vanishes at the class of every homology sphere to
which an orientation-preserving diffeomorphism carries the 3-sphere. -/
theorem eq_zero_of_diffeomorphic_sphere (h : ObeysSurgeryFormula lam)
    (M : BordismB.ClosedOrientedManifold 3) (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hd : (Manifold.sphereOrientation 3).Diffeomorphic M.orientation) :
    lam (HomologySphereClass.mk M hM) = 0 := by
  rw [← (FiniteTypeSanity.mk_sphere_eq_iff M hM).2 hd]
  exact sphere_eq_zero h

/-! ### The second clause -/

/-- A tube that does not preserve the orientation of `M` has no oriented surgeries, so the
formula is only asked of the slopes `μ + n ℓ` taken with the orientation of `M`. -/
theorem not_isOrientedDehnSurgery_of_not_preservesOrientation
    {M N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} (hT : ¬ T.PreservesOrientation M.orientation) (n : ℤ) :
    ¬ IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N.orientation :=
  fun h => hT h.2.1

/-- The surgery formula with the slopes `1/(n + 1)` and `1/n`, for one knot, one zero-framed
tube and one integer. -/
theorem surgery_formula (h : ObeysSurgeryFormula lam)
    (M N N' : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hN' : IsIntegralHomologySphere (𝓡 3) N'.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (h1 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) N.orientation)
    (h0 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N'.orientation)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    2 * (lam (HomologySphereClass.mk N hN) - lam (HomologySphereClass.mk N' hN')) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) :=
  h.2 M hM K T (n + 1) n N hN N' hN' Δ hT h1.2.1 rfl h1 h0 hΔ

/-- **The formula as the source writes it.**  For a map obeying Casson's surgery formula, the
values at the surgeries with slopes `1/(n + 1)` and `1/n` along a knot differ by half of the
second derivative at `1` of the normalised Alexander polynomial of the knot, as rational
numbers. -/
theorem sub_eq_half_secondDerivative (h : ObeysSurgeryFormula lam)
    (M N N' : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hN' : IsIntegralHomologySphere (𝓡 3) N'.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (h1 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) N.orientation)
    (h0 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N'.orientation)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    (lam (HomologySphereClass.mk N hN) : ℚ) - lam (HomologySphereClass.mk N' hN') =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) : ℤ) / 2 := by
  have e := surgery_formula h M N N' hM hN hN' hT h1 h0 hΔ
  rw [← e]
  push_cast
  ring

/-- **The surgeries of the formula are homology spheres.**  A closed oriented 3-manifold obtained
from an integral homology sphere by oriented Dehn surgery with slope `1/n` in a zero-framed tube
of a knot is an integral homology sphere.  So the formula holds for all such surgeries: nothing
is asked of them beyond the surgery. -/
theorem surgery_formula_of_isOrientedDehnSurgery (h : ObeysSurgeryFormula lam)
    (M N N' : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (h1 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) N.orientation)
    (h0 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N'.orientation)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    2 * (lam (HomologySphereClass.mk N
          (h1.isIntegralHomologySphere_of_isIntegralHomologySphere hM hT (Or.inl rfl))) -
        lam (HomologySphereClass.mk N'
          (h0.isIntegralHomologySphere_of_isIntegralHomologySphere hM hT (Or.inl rfl)))) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) :=
  surgery_formula h M N N' hM _ _ hT h1 h0 hΔ

/-- **After `n` steps.**  Let `K` be a knot in an oriented integral homology sphere `M` with a
zero-framed tube `T` that preserves the orientation, and `Δ` its normalised Alexander
polynomial.  For a map obeying Casson's surgery formula, twice the difference of the values at
a surgery with slope `1/n` along `T` and at `M` is `n * Δ''(1)`. -/
theorem two_mul_sub_eq_mul_of_surgery (h : ObeysSurgeryFormula lam)
    (M N : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (hTo : T.PreservesOrientation M.orientation)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (n : ℤ)
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N.orientation) :
    2 * (lam (HomologySphereClass.mk N hN) - lam (HomologySphereClass.mk M hM)) =
      n * LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) :=
  Casson.Sanity.two_mul_sub_eq_mul_of_surgery
    ((obeysSurgeryFormula_iff_isCassonInvariant lam).1 h) ⟨M.carrier, M.orientation, hM⟩ T hT hTo
    hΔ n ⟨N.carrier, N.orientation, hN⟩ hs

/-- Two maps obeying Casson's surgery formula that agree at the surgery with slope `1/n` along a
knot agree at the surgery with slope `1/(n + 1)`. -/
theorem eq_of_eq_of_surgery (h : ObeysSurgeryFormula lam) (h' : ObeysSurgeryFormula lam')
    (M N N' : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hN' : IsIntegralHomologySphere (𝓡 3) N'.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (h1 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) N.orientation)
    (h0 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N'.orientation)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (heq : lam (HomologySphereClass.mk N' hN') = lam' (HomologySphereClass.mk N' hN')) :
    lam (HomologySphereClass.mk N hN) = lam' (HomologySphereClass.mk N hN) := by
  have e1 := surgery_formula h M N N' hM hN hN' hT h1 h0 hΔ
  have e2 := surgery_formula h' M N N' hM hN hN' hT h1 h0 hΔ
  omega

/-! ### Values -/

/-- **Values at the surgeries on the trefoil.**  A map obeying Casson's surgery formula takes the
value `m` at the class of every oriented integral homology sphere obtained from the 3-sphere by
surgery with slope `1/m` on the trefoil `T(2, 3)`, measured in its zero-framed tube. -/
theorem trefoil_surgery_eq (h : ObeysSurgeryFormula lam) (h23 : Int.gcd 2 3 = 1) (m : ℤ)
    (N : BordismB.ClosedOrientedManifold 3) (hN : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => m) N.orientation) :
    lam (HomologySphereClass.mk N hN) = m :=
  Casson.Sanity.trefoil_surgery_eq ((obeysSurgeryFormula_iff_isCassonInvariant lam).1 h) h23 m
    ⟨N.carrier, N.orientation, hN⟩ hs

/-- **A class other than that of the 3-sphere, with value `1`.**  The surgery with slope `1` on
the trefoil exists; it is an oriented integral homology sphere whose class is not the class of
the 3-sphere, and every map obeying Casson's surgery formula takes the value `1` there. -/
theorem exists_trefoil_surgery_mk_ne_and_eq_one (h : ObeysSurgeryFormula lam)
    (h23 : Int.gcd 2 3 = 1) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (hN : IsIntegralHomologySphere (𝓡 3) N.carrier),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => 1) N.orientation ∧
        HomologySphereClass.mk N hN ≠
          HomologySphereClass.mk FiniteTypeSanity.sphere
        FiniteTypeSanity.isIntegralHomologySphere_sphere ∧
        lam (HomologySphereClass.mk N hN) = 1 := by
  obtain ⟨N, _, _, _, _, oN, hs, hN, -, hne⟩ :=
    exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h23
  refine ⟨@BordismB.ClosedOrientedManifold.mk 3 N _ _ hN.2.2.1 _ _ oN, hN, hs, fun e => ?_,
    trefoil_surgery_eq h h23 1 _ hN hs⟩
  obtain ⟨f, -⟩ := (FiniteTypeSanity.mk_eq_mk_iff _ _ _ _).1 e
  exact hne.false f.toHomeomorph

/-- **A map obeying Casson's surgery formula takes every integer value**: the value `m` at the
surgery with slope `1/m` on the trefoil, which exists and is an integral homology sphere. -/
theorem surjective (h : ObeysSurgeryFormula lam) : Function.Surjective lam := fun m => by
  obtain ⟨N, _, _, _, _, oN, hs, hN⟩ :=
    exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 rfl m
  exact ⟨HomologySphereClass.mk (@BordismB.ClosedOrientedManifold.mk 3 N _ _ hN.2.2.1 _ _ oN) hN,
    trefoil_surgery_eq h rfl m _ hN hs⟩

/-! ### Non-examples -/

/-- A bounded map does not obey Casson's surgery formula. -/
theorem not_obeysSurgeryFormula_of_bounded (B : ℤ) (hB : ∀ x, |lam x| ≤ B) :
    ¬ ObeysSurgeryFormula lam := fun h => by
  obtain ⟨x, hx⟩ := surjective h (|B| + 1)
  have h1 := hB x
  rw [hx] at h1
  have h2 := le_abs_self B
  have h3 := le_abs_self (|B| + 1)
  have h4 := abs_nonneg B
  omega

/-- The zero map does not obey Casson's surgery formula: the formula forces the value `1` at the
surgery with slope `1` on the trefoil. -/
theorem not_obeysSurgeryFormula_zero : ¬ ObeysSurgeryFormula fun _ => 0 := fun h => by
  obtain ⟨N, hN, hs, -, e⟩ := exists_trefoil_surgery_mk_ne_and_eq_one h rfl
  exact zero_ne_one e

/-- No constant map obeys Casson's surgery formula. -/
theorem not_obeysSurgeryFormula_const (c : ℤ) : ¬ ObeysSurgeryFormula fun _ => c :=
  not_obeysSurgeryFormula_of_bounded |c| fun _ => le_rfl

open Classical in
/-- The map that is `0` at the class of the 3-sphere and `1` at every other class does not obey
Casson's surgery formula, although it has the values that the formula forces at the 3-sphere
and at the surgery with slope `1` on the trefoil: the surgery with slope `1/2` needs the
value `2`. -/
theorem not_obeysSurgeryFormula_indicator :
    ¬ ObeysSurgeryFormula fun x =>
      if x = HomologySphereClass.mk FiniteTypeSanity.sphere
        FiniteTypeSanity.isIntegralHomologySphere_sphere then 0 else 1 :=
  not_obeysSurgeryFormula_of_bounded 1 fun x => by
    split_ifs <;> simp

/-- The double of a map obeying Casson's surgery formula does not obey it: the factor of the
formula matters. -/
theorem not_obeysSurgeryFormula_two_mul (h : ObeysSurgeryFormula lam) :
    ¬ ObeysSurgeryFormula fun x => 2 * lam x := fun h' => by
  obtain ⟨N, hN, hs, -, e⟩ := exists_trefoil_surgery_mk_ne_and_eq_one h rfl
  have e' : 2 * lam (HomologySphereClass.mk N hN) = 1 := trefoil_surgery_eq h' rfl 1 N hN hs
  omega

/-- The negative of a map obeying Casson's surgery formula does not obey it: the sign of the
formula matters. -/
theorem not_obeysSurgeryFormula_neg (h : ObeysSurgeryFormula lam) :
    ¬ ObeysSurgeryFormula fun x => -lam x := fun h' => by
  obtain ⟨N, hN, hs, -, e⟩ := exists_trefoil_surgery_mk_ne_and_eq_one h rfl
  have e' : -lam (HomologySphereClass.mk N hN) = 1 := trefoil_surgery_eq h' rfl 1 N hN hs
  omega

/-- The sum of two maps obeying Casson's surgery formula does not obey it. -/
theorem not_obeysSurgeryFormula_add (h : ObeysSurgeryFormula lam)
    (h' : ObeysSurgeryFormula lam') : ¬ ObeysSurgeryFormula fun x => lam x + lam' x := fun h'' => by
  obtain ⟨N, hN, hs, -, e⟩ := exists_trefoil_surgery_mk_ne_and_eq_one h rfl
  have e' := trefoil_surgery_eq h' rfl 1 N hN hs
  have e'' : lam (HomologySphereClass.mk N hN) + lam' (HomologySphereClass.mk N hN) = 1 :=
    trefoil_surgery_eq h'' rfl 1 N hN hs
  omega

end Casson.SurgeryFormulaSanity
