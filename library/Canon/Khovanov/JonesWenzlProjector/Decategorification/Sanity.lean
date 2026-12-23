/-
Tests for finite type, classes of complexes and the Laurent expansion.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.EulerClass
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.TemperleyLieb.GenericClassification
import Canon.Lemmas.TemperleyLieb.TLBasic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests for decategorification

Bounded complexes, and complexes bounded above whose least powers of `q` go to infinity, have
finite type; a repeated summand does not, nor does a complex that is unbounded above.  The class
of a bounded complex is the alternating sum over its degrees.  The class of a complex with one summand is the signed
series of that summand, infinitely many summands add up coefficientwise, and expanding rational
functions is a ring homomorphism into the series in positive powers of `q`.
-/

namespace BarNatan

open CategoryTheory HahnSeries
open scoped LaurentSeries RatFunc

namespace DecategorificationSanity

variable {R : Type} [CommRing R] {k n : ℕ} {sh : ComplexShape ℤ}

/-- Finitely many summands in all give finite type. -/
theorem isFiniteType_of_finite (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh)
    [Finite (Σ p, (P.X p).ι)] : IsFiniteType P := by
  refine ⟨?_, fun _ => Set.toFinite _⟩
  obtain ⟨a, ha⟩ := (Set.finite_range fun x : Σ p, (P.X p).ι => x.1).bddAbove
  exact ⟨a, fun i hi =>
    haveI : IsEmpty (P.X i).ι := ⟨fun u => not_lt.2 (ha ⟨⟨i, u⟩, rfl⟩) hi⟩
    isZero_mat_of_isEmpty _⟩

/-- A complex that vanishes outside the degrees from `a` to `b` has finitely many summands. -/
theorem finite_summands_of_bounded [Nontrivial R]
    (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh) (a b : ℤ)
    (h : ∀ i, i < a ∨ b < i → Limits.IsZero (P.X i)) : Finite (Σ p, (P.X p).ι) := by
  refine Finite.of_surjective
    (fun z : Σ p : Set.Icc a b, (P.X (p : ℤ)).ι => (⟨(z.1 : ℤ), z.2⟩ : Σ p, (P.X p).ι)) ?_
  rintro ⟨p, u⟩
  have hp : p ∈ Set.Icc a b := by
    by_contra hp
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
    exact not_isZero_of_summand u (h p hp)
  exact ⟨⟨⟨p, hp⟩, u⟩, rfl⟩

/-- The bounded complexes of the source's category have finite type, whatever their shifts. -/
theorem isFiniteType_of_bounded [Nontrivial R]
    (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh) (a b : ℤ)
    (h : ∀ i, i < a ∨ b < i → Limits.IsZero (P.X i)) : IsFiniteType P :=
  haveI := finite_summands_of_bounded P a b h
  isFiniteType_of_finite P

/-- The complex of one smoothing has finite type. -/
theorem isFiniteType_diagramComplex (O : Smoothing k) :
    IsFiniteType (diagramComplex ℚ sh O) := by
  obtain ⟨x, -, -, hx⟩ := diagramComplex_summands (R := ℚ) sh O
  have : Subsingleton (Σ p, ((diagramComplex ℚ sh O).X p).ι) :=
    ⟨fun a b => (hx a).trans (hx b).symm⟩
  exact isFiniteType_of_finite _

/-- The complex with the summand `O{m p}` in every degree `p` allowed by `s` and no
differential. -/
noncomputable def sumComplex (R : Type) [CommRing R] {k : ℕ} (sh : ComplexShape ℤ)
    (s : ℤ → Prop) [DecidablePred s] (m : ℤ → ℤ) (O : ℤ → Smoothing k) :
    HomologicalComplex (Mat_ (ShiftedDotted R k)) sh where
  X p := ⟨{_u : Unit // s p}, fun _ => ShiftedDotted.of R (O p) (m p)⟩
  d _ _ := 0

/-- The same summand in every degree `p ≤ 0`: not of finite type, though bounded above and
finite in each degree. -/
theorem not_isFiniteType_constant (O : Smoothing k) :
    ¬ IsFiniteType (sumComplex ℚ sh (· ≤ 0) (fun _ => 0) fun _ => O) := fun h => by
  have hfin := h.2 1
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => (⟨-(j : ℤ), ⟨(), show -(j : ℤ) ≤ 0 by omega⟩⟩ :
      Σ p, ((sumComplex ℚ sh (· ≤ 0) (fun _ => 0) fun _ => O).X p).ι))
    (fun i j hij => by simpa using congrArg Sigma.fst hij) (fun j => ?_) hfin
  show (0 : ℤ) - (O.loopCount : ℤ) < 1
  omega

/-- Shifts that grow at least as fast as the depth give finite type, though the summands are
infinite in number. -/
theorem isFiniteType_growing (D : TemperleyLiebB.Diagram n n) (m : ℤ → ℤ) (hm : ∀ p ≤ 0, -p ≤ m p) :
    IsFiniteType (sumComplex ℚ sh (· ≤ 0) m fun _ => Smoothing.ofDiagram D) := by
  refine ⟨⟨0, fun i hi => ?_⟩, fun N => ?_⟩
  · haveI : IsEmpty ((sumComplex ℚ sh (· ≤ 0) m fun _ => Smoothing.ofDiagram D).X i).ι :=
      ⟨fun u => not_lt.2 u.2 hi⟩
    exact isZero_mat_of_isEmpty _
  refine Set.Finite.of_finite_image (f := Sigma.fst) ((Set.finite_Icc (-N) 0).subset ?_) ?_
  · rintro _ ⟨⟨p, u, hp⟩, hx, rfl⟩
    have hx' : m p - (0 : ℤ) < N := hx
    have := hm p hp
    exact ⟨by simp only; omega, hp⟩
  · rintro ⟨p, u⟩ - ⟨p', u'⟩ - h
    obtain rfl : p = p' := h
    exact congrArg (Sigma.mk p) (Subtype.ext rfl)

/-- A complex that is unbounded above has no finite type, though its shifts grow with the
degree: the source's complexes are bounded from above. -/
theorem not_isFiniteType_growing_up (O : Smoothing k) :
    ¬ IsFiniteType (sumComplex ℚ sh (0 ≤ ·) (fun p => p) fun _ => O) := fun h => by
  obtain ⟨a, ha⟩ := h.1
  exact not_isZero_of_summand
    (M := (sumComplex ℚ sh (0 ≤ ·) (fun p => p) fun _ => O).X (max a 0 + 1))
    ⟨(), show (0 : ℤ) ≤ max a 0 + 1 by omega⟩ (ha _ (by omega))

/-- The smoothing of no points with `c` circles. -/
def circlesSmoothing (c : ℕ) : Smoothing 0 where
  pair q := q.elim0
  pair_pair q := q.elim0
  pair_ne q := q.elim0
  noncrossing q := q.elim0
  Loop := Fin c

/-- Circles lower the least power of `q`: growing shifts with as many circles are not of finite
type. -/
theorem not_isFiniteType_circles :
    ¬ IsFiniteType (sumComplex ℚ sh (· ≤ 0) (fun p => -p) fun p => circlesSmoothing p.natAbs) :=
  fun h => by
  have hfin := h.2 1
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => (⟨-(j : ℤ), ⟨(), show -(j : ℤ) ≤ 0 by omega⟩⟩ :
      Σ p, ((sumComplex ℚ sh (· ≤ 0) (fun p => -p) fun p => circlesSmoothing p.natAbs).X p).ι))
    (fun i j hij => by simpa using congrArg Sigma.fst hij) (fun j => ?_) hfin
  show - -(j : ℤ) - (Fintype.card (Fin (-(j : ℤ)).natAbs) : ℤ) < 1
  simp

/-- For a complex bounded above whose objects have no circles, finite type says that the least
shift in a degree tends to infinity as the degree tends to `-∞`. -/
theorem isFiniteType_iff_of_loopless [Nontrivial R]
    (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh) (hP : boundedAbove P)
    (h0 : ∀ x : Σ p, (P.X p).ι, ((P.X x.1).X x.2).smoothing.loopCount = 0) :
    IsFiniteType P ↔
      ∀ N : ℤ, ∃ A : ℤ, ∀ x : Σ p, (P.X p).ι, x.1 < A → N ≤ ((P.X x.1).X x.2).shift := by
  have hl : ∀ x : Σ p, (P.X p).ι,
      ((P.X x.1).X x.2).lowDegree = ((P.X x.1).X x.2).shift := fun x => by
    simp [ShiftedDotted.lowDegree, h0 x]
  refine ⟨fun h N => ?_, fun h => ⟨hP, fun N => ?_⟩⟩
  · obtain ⟨A, hA⟩ := ((h.2 N).image Sigma.fst).bddBelow
    refine ⟨A, fun x hx => ?_⟩
    by_contra hN
    exact absurd (hA ⟨x, show _ < N by rw [hl]; omega, rfl⟩) (not_le.2 hx)
  · obtain ⟨A, hA⟩ := h N
    obtain ⟨a, ha⟩ := hP
    have hfin : (Sigma.fst ⁻¹' Set.Icc A a : Set (Σ p, (P.X p).ι)).Finite := by
      have : (Sigma.fst ⁻¹' Set.Icc A a : Set (Σ p, (P.X p).ι)) ⊆
          Set.range fun z : (Σ p : Set.Icc A a, (P.X (p : ℤ)).ι) =>
            (⟨(z.1 : ℤ), z.2⟩ : Σ p, (P.X p).ι) :=
        fun z hz => ⟨⟨⟨z.1, hz⟩, z.2⟩, rfl⟩
      exact (Set.finite_range _).subset this
    refine hfin.subset ?_
    rintro ⟨p, i⟩ hx
    refine ⟨?_, ?_⟩
    · by_contra hp
      have h1 := hA ⟨p, i⟩ (not_le.1 hp)
      have h2 : ((P.X p).X i).lowDegree < N := hx
      rw [hl ⟨p, i⟩] at h2
      exact absurd h1 (not_le.2 h2)
    · by_contra hp
      exact not_isZero_of_summand i (ha p (not_le.1 hp))

/-- **The class of a bounded complex**, as the source defines it: the finite sum over the degrees
`p` of `(-1) ^ p` times `q ^ k (q + q⁻¹) ^ c` times the diagram, over the summands `D{k}`. -/
theorem eulerClass_of_bounded [Nontrivial R]
    (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh) (a b : ℤ)
    (h : ∀ i, i < a ∨ b < i → Limits.IsZero (P.X i)) :
    eulerClass P (isFiniteType_of_bounded P a b h) =
      ∑ p ∈ Finset.Icc a b, ∑ i : (P.X p).ι,
        (((p.negOnePow : ℤ) : ℚ) • (HahnSeries.single ((P.X p).X i).shift (1 : ℚ) *
          loopSeries ^ ((P.X p).X i).smoothing.loopCount)) •
          TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n ((P.X p).X i).smoothing.toDiagram := by
  classical
  refine (TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n).repr.injective (Finsupp.ext fun E => ?_)
  rw [eulerClass, Module.Basis.repr_sum_self]
  ext m
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, HahnSeries.coeff_sum, smul_eq_mul]
  show eulerCoeff P E m = _
  rw [eulerCoeff, finsum_eq_sum_of_support_subset _
    (s := (Finset.Icc a b).sigma fun p => (Finset.univ : Finset (P.X p).ι)), Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hE <;> simp [ShiftedDotted.series]
  · rintro ⟨p, u⟩ -
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, and_true,
      Finset.coe_Icc, Set.mem_Icc]
    by_contra hp
    rw [not_and_or, not_le, not_le] at hp
    exact not_isZero_of_summand u (h p hp)

/-- The loop value is `q + q⁻¹`. -/
theorem loopSeries_coeff :
    loopSeries.coeff 1 = 1 ∧ loopSeries.coeff (-1) = 1 ∧
      ∀ e : ℤ, e ≠ 1 → e ≠ -1 → loopSeries.coeff e = 0 := by
  refine ⟨?_, ?_, fun e h1 h2 => ?_⟩ <;> simp_all [loopSeries]

/-- The loop value times `q` is `q² + 1`. -/
theorem loopSeries_mul_q :
    loopSeries * single (1 : ℤ) (1 : ℚ) = single 2 1 + 1 := by
  rw [loopSeries, add_mul, single_mul_single, single_mul_single, mul_one]
  norm_num

/-- A complex of finite type with one summand has the signed series of this summand as its
class. -/
theorem eulerClass_of_unique (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh)
    (hP : IsFiniteType P) (x : Σ p, (P.X p).ι) (hx : ∀ y, y = x) :
    eulerClass P hP =
      (((x.1.negOnePow : ℤ) : ℚ⸨X⸩) * (HahnSeries.single ((P.X x.1).X x.2).shift 1 *
        loopSeries ^ ((P.X x.1).X x.2).smoothing.loopCount)) •
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n ((P.X x.1).X x.2).smoothing.toDiagram := by
  have key : ∀ E m, eulerCoeff P E m = if ((P.X x.1).X x.2).smoothing.toDiagram = E
      then ((x.1.negOnePow : ℤ) : ℚ) * ((P.X x.1).X x.2).series.coeff m else 0 := fun E m => by
    rw [eulerCoeff, finsum_eq_single _ x fun y hy => absurd (hx y) hy]
  rw [eulerClass, Finset.sum_eq_single ((P.X x.1).X x.2).smoothing.toDiagram]
  · congr 1
    ext m
    show eulerCoeff P _ m = _
    rw [key, if_pos rfl, ← zsmul_eq_mul, ← zsmul_eq_mul]
    rfl
  · intro E _ hE
    rw [show HahnSeries.ofSuppBddBelow (eulerCoeff P E) (bddBelow_support_eulerCoeff hP E) = 0
      from by ext m; exact (key E m).trans (if_neg fun h => hE h.symm), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A diagram read as a shifted smoothing has that diagram. -/
theorem toDiagram_of (D : TemperleyLiebB.Diagram n n) (s : ℤ) :
    (ShiftedDotted.of R (Smoothing.ofDiagram D) s).smoothing.toDiagram = D := by
  show (Smoothing.ofDiagram D).toDiagram = D
  exact Subtype.ext (funext fun y => by simp [Smoothing.toDiagram, Smoothing.ofDiagram])

/-- The class of a crossingless diagram alone in degree `0` is that diagram. -/
theorem eulerClass_diagramComplex (D : TemperleyLiebB.Diagram n n) :
    eulerClass (diagramComplex ℚ sh (Smoothing.ofDiagram D)) (isFiniteType_diagramComplex _) =
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n D := by
  obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := ℚ) sh (Smoothing.ofDiagram D)
  rw [eulerClass_of_unique _ _ x hx, hX, h0]
  have h1 := toDiagram_of (R := ℚ) D 0
  have h2 : (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) 0).smoothing.loopCount = 0 :=
    Fintype.card_fin 0
  have h3 : (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) 0).shift = 0 := rfl
  rw [h1, h2, h3]
  simp

/-- The classes tell a diagram from its reflection: `e₀ e₁` and `e₁ e₀` on three strands have the
classes of the products in the two orders, which differ. -/
theorem eulerClass_asymmetric :
    let e : Fin 2 → TemperleyLiebB.Diagram 3 3 := fun i =>
      TemperleyLiebB.Diagram.cupCap (n := 3) i (by omega)
    eulerClass (diagramComplex ℚ sh (Smoothing.ofDiagram ((e 1).comp (e 0))))
        (isFiniteType_diagramComplex _) =
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 3 (e 0) *
        TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 3 (e 1) ∧
    eulerClass (diagramComplex ℚ sh (Smoothing.ofDiagram ((e 1).comp (e 0))))
        (isFiniteType_diagramComplex _) ≠
      eulerClass (diagramComplex ℚ sh (Smoothing.ofDiagram ((e 0).comp (e 1))))
        (isFiniteType_diagramComplex _) := by
  intro e
  rw [eulerClass_diagramComplex, eulerClass_diagramComplex, TemperleyLiebB.TL.basis_mul_basis,
    show (e 1).loops (e 0) = 0 by decide +kernel, pow_zero, one_smul]
  exact ⟨rfl, fun h => absurd ((TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 3).injective h)
    (by decide +kernel)⟩

/-- **A class of the homotopy category**: homotopy equivalent complexes of finite type have the
same class. -/
theorem eulerClass_eq_of_homotopyEquiv (hc : StepsByOne sh)
    (P Q : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) sh) (hP : IsFiniteType P)
    (hQ : IsFiniteType Q) (e : HomotopyEquiv P Q) : eulerClass P hP = eulerClass Q hQ := by
  rw [eulerClass_eq_signedClass, eulerClass_eq_signedClass]
  exact signedClass_eq_of_homotopyEquiv hc _ _ e

/-- **Stacking multiplies**: stacking a diagram on top multiplies the class by that diagram on
the left, each circle that closes counting `q + q⁻¹`. -/
theorem eulerClass_stack_diagram (hc : StepsByOne sh) (A : TemperleyLiebB.Diagram n n)
    (P : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) sh) (hP : IsFiniteType P)
    (hb : boundedAbove P) :
    ∃ h : IsFiniteType (stackComplex hc (diagramComplex ℚ sh (Smoothing.ofDiagram A)) P
      (boundedAbove_diagramComplex ℚ sh _) hb),
    eulerClass _ h = TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n A * eulerClass P hP := by
  obtain ⟨h', e⟩ := exists_signedClass_stack_diagram hc A hP.hasFiniteType hb
  refine ⟨⟨boundedAbove_stackComplex hc _ _, fun N => (h' N).subset fun x hx => ?_⟩, ?_⟩
  · show ShiftedDotted.leastExponent 1 _ < N
    rw [ShiftedDotted.leastExponent_eq, Units.val_one, one_mul]
    exact hx
  · rw [eulerClass_eq_signedClass hP]
    exact (eulerClass_eq_signedClass _).trans e

/-- **The order of a class**: when no summand has low degree below `N`, no coefficient has a power
of `q` below `N`. -/
theorem eulerCoeff_eq_zero_of_lt (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh)
    (N : ℤ) (hN : ∀ x : Σ p, (P.X p).ι, N ≤ ((P.X x.1).X x.2).lowDegree)
    (E : TemperleyLiebB.Diagram n n) {m : ℤ} (hm : m < N) : eulerCoeff P E m = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun x => by
    rw [ShiftedDotted.coeff_series_eq_zero _ (hm.trans_le (hN x)), mul_zero, ite_self]

/-- A summand in an odd degree counts with sign `-1`. -/
theorem eulerClass_odd_degree (D : TemperleyLiebB.Diagram n n) :
    ∃ h : IsFiniteType (sumComplex ℚ sh (· = -1) (fun _ => 3) fun _ => Smoothing.ofDiagram D),
    eulerClass _ h =
      (-HahnSeries.single (3 : ℤ) (1 : ℚ)) • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n D := by
  have hu : ∀ y : Σ p, ((sumComplex ℚ sh (· = -1) (fun _ => 3)
      fun _ => Smoothing.ofDiagram D).X p).ι, y = ⟨-1, ⟨(), rfl⟩⟩ := fun ⟨p, u, hp⟩ => by
    subst hp
    rfl
  haveI : Subsingleton (Σ p, ((sumComplex ℚ sh (· = -1) (fun _ => 3)
      fun _ => Smoothing.ofDiagram D).X p).ι) := ⟨fun a b => (hu a).trans (hu b).symm⟩
  refine ⟨isFiniteType_of_finite _, ?_⟩
  rw [eulerClass_of_unique (sumComplex ℚ sh (· = -1) (fun _ => 3) fun _ => Smoothing.ofDiagram D)
    _ ⟨-1, ⟨(), rfl⟩⟩ hu]
  congr 1
  · have h2 : (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) 3).smoothing.loopCount = 0 :=
      Fintype.card_fin 0
    show (((-1 : ℤ).negOnePow : ℤ) : ℚ⸨X⸩) *
      (HahnSeries.single (3 : ℤ) (1 : ℚ) *
        loopSeries ^ (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) 3).smoothing.loopCount) = _
    rw [h2, Int.negOnePow_neg, Int.negOnePow_one]
    simp
  · congr 1
    exact toDiagram_of D 3

/-- A circle alone has the class `q + q⁻¹` times the empty diagram. -/
theorem eulerClass_circle :
    eulerClass (n := 0) (diagramComplex ℚ sh (circlesSmoothing 1)) (isFiniteType_diagramComplex _) =
      (HahnSeries.single (1 : ℤ) (1 : ℚ) + HahnSeries.single (-1) 1) •
        TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 0 (TemperleyLiebB.Diagram.id 0) := by
  obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := ℚ) sh (circlesSmoothing 1)
  rw [eulerClass_of_unique _ _ x hx, hX, h0]
  have h2 : (ShiftedDotted.of ℚ (circlesSmoothing 1) 0).smoothing.loopCount = 1 :=
    Fintype.card_fin 1
  have h3 : (ShiftedDotted.of ℚ (circlesSmoothing 1) 0).shift = 0 := rfl
  have hsub : ∀ D : TemperleyLiebB.Diagram 0 0, D = TemperleyLiebB.Diagram.id 0 := fun D =>
    Subtype.ext (funext fun z => by rcases z with z | z <;> exact z.elim0)
  rw [h2, h3, hsub (ShiftedDotted.of ℚ (circlesSmoothing 1) 0).smoothing.toDiagram]
  simp [loopSeries]

/-- Infinitely many summands add up coefficientwise: the class of `1{2j}` in the degrees `-j`
has coefficient `(-1) ^ j` at `q ^ (2 j)`, as `(1 + q²)⁻¹` has. -/
theorem eulerCoeff_geometric (j : ℕ) :
    eulerCoeff (sumComplex ℚ sh (· ≤ 0) (fun p => -2 * p)
      fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      (TemperleyLiebB.Diagram.id n) (2 * j) = (-1) ^ j := by
  have hd := toDiagram_of (R := ℚ) (TemperleyLiebB.Diagram.id n) (-2 * (-(j : ℤ)))
  have hs : ∀ p : ℤ, (ShiftedDotted.of ℚ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      (-2 * p)).series = HahnSeries.single (-2 * p) 1 := fun p => by
    show HahnSeries.single (-2 * p) (1 : ℚ) * loopSeries ^ Fintype.card (Fin 0) = _
    simp
  rw [eulerCoeff, finsum_eq_single _ ⟨-(j : ℤ), ⟨(), show -(j : ℤ) ≤ 0 by omega⟩⟩]
  · refine (if_pos hd).trans ?_
    show (((-(j : ℤ)).negOnePow : ℤ) : ℚ) * (ShiftedDotted.of ℚ _ (-2 * (-(j : ℤ)))).series.coeff _
      = _
    rw [hs, coeff_single, if_pos (by ring), mul_one, Int.negOnePow_neg]
    simp [Int.negOnePow_def]
  · rintro ⟨p, u, hp⟩ hne
    have hpj : p ≠ -(j : ℤ) := fun h => by subst h; exact hne rfl
    split_ifs
    · show _ * (ShiftedDotted.of ℚ _ (-2 * p)).series.coeff _ = 0
      rw [hs, coeff_single, if_neg (by omega), mul_zero]
    · rfl

/-- Expanding coefficientwise is the change of coefficients of the Temperley–Lieb algebras along
the ring homomorphism of rational functions into Laurent series. -/
theorem laurentExpand_eq_mapCoeff (h : algebraMap (RatFunc ℚ) ℚ⸨X⸩
      (RatFunc.X + RatFunc.X⁻¹) = loopSeries)
    (x : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) :
    laurentExpand x = TemperleyLiebB.TL.mapCoeff (algebraMap (RatFunc ℚ) ℚ⸨X⸩) _ n h x := by
  conv_rhs => rw [← (TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n).sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun E _ => by
    rw [TemperleyLiebB.TL.mapCoeff_smul, TemperleyLiebB.TL.mapCoeff_basis]

/-- The two loop values correspond. -/
theorem map_loopValue :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩ (RatFunc.X + RatFunc.X⁻¹) = loopSeries := by
  rw [map_add, map_inv₀, RatFunc.coe_X, HahnSeries.inv_single, inv_one]
  rfl

/-- Expansion respects the products, so the loop value goes to the loop value. -/
theorem laurentExpand_mul
    (x y : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) :
    laurentExpand (x * y) = laurentExpand x * laurentExpand y := by
  simp only [laurentExpand_eq_mapCoeff map_loopValue, map_mul]

/-- A rational coefficient is expanded as a Laurent series. -/
theorem laurentExpand_smul_basis (r : RatFunc ℚ) (D : TemperleyLiebB.Diagram n n) :
    laurentExpand (r • TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n D) =
      (algebraMap (RatFunc ℚ) ℚ⸨X⸩ r) • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n D := by
  rw [laurentExpand_eq_mapCoeff map_loopValue, TemperleyLiebB.TL.mapCoeff_smul,
    TemperleyLiebB.TL.mapCoeff_basis]

/-- Expansion loses nothing. -/
theorem laurentExpand_injective :
    Function.Injective (laurentExpand (n := n)) := by
  have key : ∀ x E, (TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n).repr (laurentExpand x) E =
      algebraMap (RatFunc ℚ) ℚ⸨X⸩
        ((TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n).repr x E) := by
    intro x E
    rw [laurentExpand, Module.Basis.repr_sum_self]
  intro x y h
  refine (TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n).repr.injective
    (Finsupp.ext fun E => (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective ?_)
  rw [← key, ← key, h]

/-- The expansion is in positive powers of `q`: `1 / (1 - q)` is `1 + q + q² + ⋯`. -/
theorem expand_geometric (e : ℤ) :
    (algebraMap (RatFunc ℚ) ℚ⸨X⸩ (1 - RatFunc.X)⁻¹).coeff e = if e < 0 then 0 else 1 := by
  have h : (algebraMap (RatFunc ℚ) ℚ⸨X⸩ (1 - RatFunc.X)⁻¹) =
      ((PowerSeries.mk 1 : PowerSeries ℚ) : ℚ⸨X⸩) := by
    rw [map_inv₀, map_sub, map_one, RatFunc.coe_X]
    refine inv_eq_of_mul_eq_one_left ?_
    have h1 := congrArg (fun f : PowerSeries ℚ => (f : ℚ⸨X⸩))
      (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
    simpa [PowerSeries.coe_mul, PowerSeries.coe_sub, PowerSeries.coe_X] using h1
  rw [h, PowerSeries.coeff_coe]
  simp

/-- Circles may be traded against shifts: when every shift is at least twice the number of
circles, finitely many shifts below each bound give finite type. -/
theorem isFiniteType_of_loops_le (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh)
    (h : ∀ x : Σ p, (P.X p).ι,
      2 * (((P.X x.1).X x.2).smoothing.loopCount : ℤ) ≤ ((P.X x.1).X x.2).shift)
    (hs : ∀ N : ℤ, {x : Σ p, (P.X p).ι | ((P.X x.1).X x.2).shift < N}.Finite)
    (hb : boundedAbove P) :
    IsFiniteType P := ⟨hb, fun N => (hs (2 * N)).subset fun x hx => by
  have h1 := h x
  have h2 : ((P.X x.1).X x.2).shift - ((P.X x.1).X x.2).smoothing.loopCount < N := hx
  show ((P.X x.1).X x.2).shift < 2 * N
  omega⟩

/-- Two equal summands in one degree count twice. -/
theorem eulerCoeff_double (D : TemperleyLiebB.Diagram n n) (s : ℤ) (m : ℤ) :
    let P : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) sh :=
      { X := fun p => ⟨{_b : Bool // p = 0}, fun _ => ShiftedDotted.of ℚ (Smoothing.ofDiagram D) s⟩
        d := fun _ _ => 0 }
    eulerCoeff P D m = 2 * (HahnSeries.single s (1 : ℚ)).coeff m := by
  intro P
  classical
  let x : Σ p, (P.X p).ι := ⟨0, ⟨false, rfl⟩⟩
  let y : Σ p, (P.X p).ι := ⟨0, ⟨true, rfl⟩⟩
  have hxy : x ≠ y := fun h => Bool.false_ne_true
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2))
  have hall : ∀ z, z = x ∨ z = y := by
    rintro ⟨p, b, hp⟩
    subst hp
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hser : (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) s).series = HahnSeries.single s 1 := by
    show HahnSeries.single s (1 : ℚ) * loopSeries ^ Fintype.card (Fin 0) = _
    simp
  rw [eulerCoeff, finsum_eq_sum_of_support_subset _ (s := {x, y})
    (fun z _ => by rcases hall z with rfl | rfl <;> simp), Finset.sum_pair hxy]
  rw [if_pos (show ((P.X x.1).X x.2).smoothing.toDiagram = D from toDiagram_of D s)]
  show ((((0 : ℤ).negOnePow : ℤˣ) : ℤ) : ℚ) *
      (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) s).series.coeff m +
    ((((0 : ℤ).negOnePow : ℤˣ) : ℤ) : ℚ) *
      (ShiftedDotted.of ℚ (Smoothing.ofDiagram D) s).series.coeff m = _
  rw [hser, Int.negOnePow_zero]
  push_cast
  ring

/-- The class of the infinite complex with `1{2j}` in the degrees `-j` is
`1 - q² + q⁴ - ⋯`, that is `(1 + q²)⁻¹`, times the identity. -/
theorem eulerClass_geometric :
    ∃ h : IsFiniteType (sumComplex ℚ sh (· ≤ 0) (fun p => -2 * p)
      fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)),
    eulerClass _ h = (1 + HahnSeries.single (2 : ℤ) (1 : ℚ))⁻¹ •
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n (TemperleyLiebB.Diagram.id n) := by
  classical
  have h : IsFiniteType (sumComplex ℚ sh (· ≤ 0) (fun p => -2 * p)
      fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) :=
    isFiniteType_growing _ _ fun p hp => by omega
  refine ⟨h, ?_⟩
  have hs : ∀ p : ℤ, (ShiftedDotted.of ℚ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      (-2 * p)).series = HahnSeries.single (-2 * p) 1 := fun p => by
    show HahnSeries.single (-2 * p) (1 : ℚ) * loopSeries ^ Fintype.card (Fin 0) = _
    simp
  have hodd : ∀ m : ℤ, (∀ j : ℕ, m ≠ 2 * j) →
      eulerCoeff (sumComplex ℚ sh (· ≤ 0) (fun p => -2 * p)
        fun _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
        (TemperleyLiebB.Diagram.id n) m = 0 := fun m hm => by
    refine finsum_eq_zero_of_forall_eq_zero fun ⟨p, u, hp⟩ => ?_
    split_ifs
    · show _ * (ShiftedDotted.of ℚ _ (-2 * p)).series.coeff m = 0
      rw [hs, HahnSeries.coeff_single,
        if_neg (fun e => hm (-p).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)), mul_zero]
    · rfl
  rw [eulerClass, Finset.sum_eq_single (TemperleyLiebB.Diagram.id n)]
  · congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    ext m
    rw [mul_add, mul_one, HahnSeries.coeff_add, show m = m - 2 + 2 by ring,
      HahnSeries.coeff_mul_single_add, mul_one, sub_add_cancel, HahnSeries.coeff_one]
    simp only [HahnSeries.coeff_ofSuppBddBelow]
    by_cases hm : ∃ j : ℕ, m = 2 * j
    · obtain ⟨j, rfl⟩ := hm
      rw [eulerCoeff_geometric]
      cases j with
      | zero =>
        rw [hodd _ (fun i => by omega)]
        simp
      | succ j =>
        rw [show 2 * ((j + 1 : ℕ) : ℤ) - 2 = 2 * (j : ℕ) by push_cast; ring, eulerCoeff_geometric,
          if_neg (by omega), pow_succ]
        ring
    · simp only [not_exists] at hm
      rw [hodd _ hm, zero_add, if_neg (by simpa using hm 0)]
      exact hodd _ fun j => by
        have := hm (j + 1)
        push_cast at this
        omega
  · intro E _ hE
    rw [show HahnSeries.ofSuppBddBelow _ (bddBelow_support_eulerCoeff h E) = 0 from by
      ext m
      refine finsum_eq_zero_of_forall_eq_zero fun ⟨p, u⟩ => if_neg fun e => hE ?_
      exact e.symm.trans (toDiagram_of _ (-2 * p)), zero_smul]
  · exact fun hh => absurd (Finset.mem_univ _) hh

/-- The loop value in the algebra over Laurent series: `e² = (q + q⁻¹) e`. -/
theorem gen_mul_gen_loopSeries :
    TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 2 (TemperleyLiebB.Diagram.cupCap 0 (by decide)) *
        TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 2 (TemperleyLiebB.Diagram.cupCap 0 (by decide)) =
      loopSeries •
        TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 2
          (TemperleyLiebB.Diagram.cupCap 0 (by decide)) := by
  rw [← TemperleyLiebB.TL.gen_eq, TemperleyLiebB.TL.gen_mul_self]

/-- The expansion of `p₂ = 1 - [2]⁻¹ e` has only positive powers of `q` at `e`, alternating:
`p₂ = 1 - (q - q³ + q⁵ - ⋯) e`. -/
theorem laurentExpand_jonesWenzl_two :
    laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2) =
      1 - (HahnSeries.single (1 : ℤ) (1 : ℚ) * (1 + HahnSeries.single (2 : ℤ) (1 : ℚ))⁻¹) •
        TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries 2 (TemperleyLiebB.Diagram.cupCap 0 (by decide)) := by
  have h2 : TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2 =
      1 - Ring.inverse (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) •
        TemperleyLiebB.TL.gen (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 0 (Nat.lt_succ_self 1) := by
    have h : TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2 =
        TemperleyLiebB.TL.addStrand _ _ 1 1 -
        ((Polynomial.Chebyshev.S (RatFunc ℚ) (0 : ℕ)).eval (RatFunc.X + RatFunc.X⁻¹) *
            Ring.inverse ((Polynomial.Chebyshev.S (RatFunc ℚ) ((0 : ℕ) + 1)).eval
              (RatFunc.X + RatFunc.X⁻¹))) •
          (TemperleyLiebB.TL.addStrand _ _ 1 1 *
            TemperleyLiebB.TL.gen _ _ 0 (Nat.lt_succ_self 1) *
            TemperleyLiebB.TL.addStrand _ _ 1 1) := rfl
    rw [h, TemperleyLiebB.TL.addStrand_one]
    simp
  have hq : loopSeries = HahnSeries.single (-1 : ℤ) (1 : ℚ) *
      (1 + HahnSeries.single (2 : ℤ) (1 : ℚ)) := by
    rw [loopSeries, mul_add, mul_one, HahnSeries.single_mul_single, mul_one, add_comm]
    norm_num
  rw [h2, laurentExpand_eq_mapCoeff map_loopValue, map_sub, map_one,
    TemperleyLiebB.TL.mapCoeff_smul, TemperleyLiebB.TL.gen_eq,
    TemperleyLiebB.TL.mapCoeff_basis, Ring.inverse_eq_inv', map_inv₀, map_loopValue, hq, mul_inv,
    HahnSeries.inv_single]
  norm_num

end DecategorificationSanity

end BarNatan
