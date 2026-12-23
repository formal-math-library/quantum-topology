/-
The space of states of BF-like theories on a polarised closed manifold.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.RegularFunctional
import Mathlib.RingTheory.LaurentSeries

/-!
# The space of states of a BF-like theory

On a closed oriented manifold `N` of dimension `n` with a part in the `A`-representation the
variables of states are composite boundary fields, possibly together with residual coordinates.
A regular functional is a finite combination of integrals, over configurations of distinct points
of `N`, of a smooth form on the compactified configurations wedged with the fields, several of
which may sit at one point.  A state is a formal functional with formal Laurent series in `ħ` as
values whose homogeneous components are of this kind order by order.

## Main definitions

* `FieldTheoryResults.BVBFV.boundarySpace`: the composite boundary fields alone.
* `FieldTheoryResults.BVBFV.IsSmoothOnCompactification`: smooth forms on compactified configurations.
* `FieldTheoryResults.BVBFV.IsConfigurationSum`: a combination of configuration integrals.
* `FieldTheoryResults.BVBFV.IsRegularState`: each component of a functional is regular.
* `FieldTheoryResults.BVBFV.stateSpace`: the space of states.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The empty manifold has the charts of every model. -/
@[reducible] def emptyChartedSpace (n : ℕ) : ChartedSpace (EuclideanHalfSpace (n + 1)) Empty :=
  ChartedSpace.empty _ _

attribute [local instance] emptyChartedSpace

/-- The empty manifold is smooth. -/
theorem emptyIsManifold (n : ℕ) : IsManifold (𝓡∂ (n + 1)) ∞ Empty where
  compatible := fun h => absurd h (Set.notMem_empty _)

attribute [local instance] emptyIsManifold

/-- The orientation of the empty manifold of dimension `n + 1`. -/
def emptyOrientation (n : ℕ) : Manifold.Orientation (𝓡∂ (n + 1)) Empty where
  toFun x := x.elim
  locally_const x := x.elim

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

variable (n N) in
/-- The composite boundary fields on `N`, with no residual coordinates. -/
abbrev boundarySpace (ι : Type) (aPart : Set N) : GradedSpace :=
  compositeSpace n N ι Empty aPart Empty.elim

/-- The kind of a composite field: its representation, word and form degree. -/
abbrev FieldKind (ι : Type) : Type :=
  Bool × {I : List ι // I ≠ []} × ℕ

/-- A composite field with all its form degrees: its representation and word. -/
abbrev WordKind (ι : Type) : Type :=
  Bool × {I : List ι // I ≠ []}

/-- The composite field `c` in form degree `q`. -/
abbrev WordKind.inDegree {ι : Type} (c : WordKind ι) (q : ℕ) : FieldKind ι :=
  (c.1, c.2, q)

/-- The forms that a field of the given kind takes as values. -/
abbrev KindForms (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type} (aPart : Set N)
    (c : FieldKind ι) : Submodule ℝ ((y : N) → TangentSpace (𝓡 n) y [⋀^Fin c.2.2]→L[ℝ] ℝ) :=
  sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2

/-- The positions of the points of `S` relative to their mean, zero for the other points. -/
def centredPositions {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m))
    (i : Fin m) : EuclideanSpace ℝ (Fin D) :=
  if i ∈ S then x i - (S.card : ℝ)⁻¹ • ∑ j ∈ S, x j else 0

/-- The scale of the cluster `S`: the norm of its centred positions. -/
def clusterScale {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m)) : ℝ :=
  Real.sqrt (∑ i, ‖centredPositions x S i‖ ^ 2)

/-- The space in which the compactified configurations of `m` points of `ℝ^D` lie: positions, and
a normalised cluster for each set of points. -/
abbrev BlowupSpace (D m : ℕ) : Type :=
  (Fin m → EuclideanSpace ℝ (Fin D)) × (Finset (Fin m) → Fin m → EuclideanSpace ℝ (Fin D))

/-- The map of distinct points to their positions and normalised clusters, the closure of whose
image is the compactified configuration space. -/
def blowupMap {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D)) : BlowupSpace D m :=
  (x, fun S i => (clusterScale x S)⁻¹ • centredPositions x S i)

/-- The value on tangent vectors `w` of the pull-back to configurations, along an embedding `ε`
and the blow-up map, of a form on the space of the compactified configurations. -/
def blowupPullback {D m q : ℕ} (ε : N → EuclideanSpace ℝ (Fin D))
    (Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → N)
    (w : Fin q → PowerVector n m) : ℝ :=
  Θ (blowupMap (ε ∘ y)) fun a => fderiv ℝ blowupMap (ε ∘ y) fun i =>
    (show EuclideanSpace ℝ (Fin D) from
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i) (w a i))

/-- The form `κ`, given on configurations of `m` distinct points of `N`, is **smooth on the
compactified configurations**: it is the restriction of a smooth form on the compactified
configuration space of the closed manifold `N`, a manifold with corners with the distinct points as
its interior (`QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_exists_compactified`).  For a
smooth embedding of `N` in a Euclidean space that space is the closure of the distinct points with
their normalised clusters; the form is the restriction of a smooth form on the space around it. -/
def IsSmoothOnCompactification {m q : ℕ}
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ (D : ℕ) (ε : N → EuclideanSpace ℝ (Fin D)),
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε → Topology.IsEmbedding ε →
    (∀ y, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) →
    ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ y, Function.Injective y → ∀ w, κ y w = blowupPullback ε Θ y w

variable (n N) in
/-- **A summand of a regular functional**, one configuration integral taking `k` fields: a
coefficient, a number of points, the point at which each field sits and a smooth form on the
compactified configurations of the points.  Its integral is that over the compactified configuration
space, a manifold with corners, of the form times the fields:
`QuantisationTheory.BVBFV.configurationIntegral_integrand`.  For any coefficient, points and places of
the fields the forms are exactly those that in all coordinates with corners of the compactified
space extend smoothly to vanishing relative scales:
`QuantisationTheory.BVBFV.range_configurationTerm`.  The form of the source depends on the residual
fields too; the form here does not contain them, and a state has terms of its own for each list of
residual coordinates (`IsRegularState`).

In the source every point carries a field, and a point without one is integrated out, which gives a
new form.  Here such points are kept.  The sums are the same
(`QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span_surjective`).

See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.54
Convention: points without a field, which p.54 integrates out, are kept; residual fields: a state has terms for each list of them (IsRegularState); points of both boundary parts numbered together, each field vanishing off its part; a complex form is two real ones with coefficients; words: IsConfigurationSum. In full: points of both boundary parts numbered together, a field vanishing off its part putting its point there. -/
structure ConfigurationTerm (k : ℕ) where
  /-- The coefficient. -/
  weight : ℂ
  /-- The number of points. -/
  points : ℕ
  /-- The point of each field. -/
  place : Fin k → Fin points
  /-- The degree of the form. -/
  degree : ℕ
  /-- The form. -/
  kernel : (Fin points → N) → PowerVector n points [⋀^Fin degree]→L[ℝ] ℝ
  /-- The form is smooth on the compactified configurations. -/
  isSmooth : IsSmoothOnCompactification kernel

variable {ι : Type} {aPart : Set N} {k : ℕ}

/-- The form of a term wedged with the pulled-back fields, as an integrand on configurations. -/
def ConfigurationTerm.integrand (t : ConfigurationTerm n N k) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) :
    (Fin 0 → Empty) → (Fin t.points → N) →
      (Fin (0 * (n + 1) + t.points * n) → ConfigurationVector n 0 t.points) → ℂ :=
  fun _ y w =>
    (wedgeValue (⟨t.degree, t.kernel y⟩ :: List.ofFn fun a =>
      (⟨(c a).2.2, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (c a).2.2]→L[ℝ] ℝ from
          (β a).1 (y (t.place a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (t.place a))⟩ : HomForm (PowerVector n t.points)))
      (fun r => (w r).2) : ℂ)

/-- The exponent of the Koszul sign that brings the parameters of the fields in front of the
integral: each passes the integral, the form of the term and the forms of the fields before it. -/
def ConfigurationTerm.parameterExponent (t : ConfigurationTerm n N k) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) : ℤ :=
  ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
    ((t.points * n + t.degree + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)

variable [T2Space N] [CompactSpace N]

/-- The value of a term on composite fields of form degrees `q`, the parameters of the fields
standing on the left: its coefficient times the Koszul sign times the integral. -/
def ConfigurationTerm.value (oN : Manifold.Orientation (𝓡 n) N) (t : ConfigurationTerm n N k)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) : ℂ :=
  t.weight * (((t.parameterExponent c q).negOnePow : ℤˣ) : ℤ) *
    configurationIntegral (emptyOrientation n) oN (t.integrand (fun a => (c a).inDegree (q a)) β)

/-- The values of `k` composite fields of the words `c` in all form degrees. -/
abbrev FieldFunction (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type} (aPart : Set N)
    {k : ℕ} (c : Fin k → WordKind ι) : Type :=
  ∀ q : Fin k → ℕ, (∀ a, KindForms n N aPart ((c a).inDegree (q a))) → ℂ

/-- The function `Φ` of `k` composite fields, given in all form degrees, is a **regular
functional**: a finite linear combination of integrals over configurations of distinct points of a
smooth form on the compactified configurations wedged with the fields, sums of their parts of all
form degrees, pulled back from their points.

For an `A`-part that is a union of components these are the regular functionals of the source, in
which every point carries a field: the combinations of integrals over products of the compactified
configuration spaces of the two parts of the boundary, which are manifolds with corners, of a form
times the fields, where each point carries a field and the form is left by integrating further
points out of a smooth one (`QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span_surjective`).
Here these further points are kept, so that the forms are smooth
(`QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span_prod`, and for the whole boundary at once
`QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span`).

They are needed.  On a boundary of positive dimension smooth forms with a field at every point give
fewer functionals (`QuantisationTheory.BVBFV.exists_isConfigurationSum_ne_of_surjective_place`), and
the simple operators of p.57 lead out of these
(`QuantisationTheory.BVBFV.exists_fieldDerivative_notMem_smoothSpan`).  The regular functionals are
the smallest class that contains these and admits such operators
(`QuantisationTheory.BVBFV.isConfigurationSum_iff_forall_fieldDerivative`).

See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.54
Convention: points without a field are kept, as the form left when p.54 integrates them out need not be smooth; the integral is taken over the distinct points, the open dense part of the compactification; one form for all form degrees of the fields, whose parameters stand on the left. -/
def IsConfigurationSum (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (Φ : FieldFunction n N aPart c) : Prop :=
  ∃ ts : List (ConfigurationTerm n N k), ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum

/-- The zero function of fields is regular. -/
theorem isConfigurationSum_zero (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι) :
    IsConfigurationSum (aPart := aPart) oN c fun _ _ => 0 :=
  ⟨[], by simp⟩

/-- A sum of two regular functions of fields is regular. -/
theorem IsConfigurationSum.add {oN : Manifold.Orientation (𝓡 n) N} {c : Fin k → WordKind ι}
    {Φ Ψ : FieldFunction n N aPart c} (hΦ : IsConfigurationSum oN c Φ)
    (hΨ : IsConfigurationSum oN c Ψ) :
    IsConfigurationSum oN c fun q β => Φ q β + Ψ q β := by
  obtain ⟨ts, hv⟩ := hΦ
  obtain ⟨us, hw⟩ := hΨ
  exact ⟨ts ++ us, fun q β => by simp [hv, hw]⟩

/-- A multiple of a regular function of fields is regular. -/
theorem IsConfigurationSum.const_mul {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (hΦ : IsConfigurationSum oN c Φ) (z : ℂ) :
    IsConfigurationSum oN c fun q β => z * Φ q β := by
  obtain ⟨ts, hv⟩ := hΦ
  refine ⟨ts.map fun t => { t with weight := z * t.weight }, fun q β => ?_⟩
  simp only [hv]
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [ConfigurationTerm.value, Function.comp_apply, mul_assoc]
  rfl

variable {ρ : Type} {deg : ρ → ℕ}

/-- The coefficient of a product of Laurent series vanishing below given orders is a finite sum
over the orders of the first factor. -/
theorem coeff_mul_eq_sum_Icc {a x : LaurentSeries ℂ} {a₀ e₀ : ℤ}
    (ha : ∀ i, i < a₀ → a.coeff i = 0) (hx : ∀ i, i < e₀ → x.coeff i = 0) (e : ℤ) :
    (a * x).coeff e = ∑ i ∈ Finset.Icc a₀ (e - e₀), a.coeff i * x.coeff (e - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) (fun p hp hne => ?_)
    (fun p hp hne q hq hne' h => ?_) (fun i hi hne => ?_) fun p hp hne => ?_
  · have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    have he := (Finset.mem_antidiagonal.1 hp).2.2
    refine Finset.mem_Icc.2 ⟨not_lt.1 fun h => h1 (ha _ h), ?_⟩
    have := not_lt.1 fun h => h2 (hx _ h)
    linarith
  · have h1 := (Finset.mem_antidiagonal.1 hp).2.2
    have h2 := (Finset.mem_antidiagonal.1 hq).2.2
    exact Prod.ext h (by linarith [h])
  · refine ⟨(i, e - i), Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by ring⟩, hne, rfl⟩
  · have h1 := (Finset.mem_antidiagonal.1 hp).2.2
    rw [show e - p.1 = p.2 by linarith]

/-- A residual coordinate vector as a variable. -/
def residualVariable (x : (Bool × ι × ρ) × ℝ) : (compositeSpace n N ι ρ aPart deg).Point :=
  ⟨Sum.inl x.1, x.2⟩

/-- The list of some residual variables followed by fields of given kinds. -/
def variableList (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) : List (compositeSpace n N ι ρ aPart deg).Point :=
  r.map residualVariable ++ List.ofFn fun a => ⟨Sum.inr (c a), β a⟩

/-- The coefficient of `ħ ^ e` of `F` on residual variables followed by composite fields, as a
function of the fields in all form degrees. -/
def orderCoefficient (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → WordKind ι) (e : ℤ) :
    FieldFunction n N aPart c :=
  fun q β => (F (variableList r (fun a => (c a).inDegree (q a)) β)).coeff e

/-- The functional `F` is **regular**: on given residual variables and composite fields of given
words its orders in `ħ` are bounded below and each of them is a regular functional of the fields.
Derivatives of the fields are not inserted.  For finitely many letters and residual coordinates a
formal functional that is symmetric in the letters of composite fields is regular exactly if it is a
formal sum of linear combinations of integral expressions in composite fields:
`FieldTheoryResults.BVBFV.isRegularState_iff_isFormalSum`.  If the `A`-part is a union of components, then a
functional is regular exactly if it and its derivation have logarithmic corners:
`QuantisationTheory.BVBFV.isRegularState_iff`.

See more: cmr-perturbative-quantum-gauge p.54
See more: cmr-perturbative-quantum-gauge p.56
Convention: coefficients in formal Laurent series are read order by order, for given residual variables and words with one lower bound; the constant factor `T_M` of all states is not written. -/
def IsRegularState (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι),
    (∃ e₀ : ℤ, ∀ e < e₀, ∀ q β, orderCoefficient F r c e q β = 0) ∧
      ∀ e : ℤ, IsConfigurationSum oN c (orderCoefficient F r c e)

/-- The functional is symmetric in the letters of each composite field: exchanging neighbouring
letters costs the Koszul sign of the fields inserted there, of degree `d - 2` for `[𝔸^I]` and `1`
for `[𝔹_I]`. -/
def IsLetterSymmetric {R : Type} [Ring R]
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) : Prop :=
  ∀ (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (inA : Bool) (u v : List ι)
    (a b : ι) (q : ℕ) (α : sideForms n N (bif inA then aPart else aPartᶜ) q),
    F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
      koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)

/-- Sums of regular functionals are regular. -/
theorem IsRegularState.add {oN : Manifold.Orientation (𝓡 n) N}
    {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : IsRegularState oN F) (hG : IsRegularState oN G) : IsRegularState oN (F + G) := by
  intro r k c
  obtain ⟨⟨e₀, he⟩, hs⟩ := hF r k c
  obtain ⟨⟨e₁, he'⟩, hs'⟩ := hG r k c
  refine ⟨⟨min e₀ e₁, fun e h q β => ?_⟩, fun e => (hs e).add (hs' e)⟩
  have h1 := he e (h.trans_le (min_le_left _ _)) q β
  have h2 := he' e (h.trans_le (min_le_right _ _)) q β
  simp only [orderCoefficient] at h1 h2
  simp [orderCoefficient, h1, h2]

/-- A finite sum of regular functions of fields is regular. -/
theorem isConfigurationSum_finsetSum {α : Type} {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} (s : Finset α) {Φ : α → FieldFunction n N aPart c}
    (h : ∀ i ∈ s, IsConfigurationSum oN c (Φ i)) :
    IsConfigurationSum oN c fun q β => ∑ i ∈ s, Φ i q β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConfigurationSum_zero oN c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Multiples of regular functionals by Laurent series are regular. -/
theorem IsRegularState.smul {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : IsRegularState oN F) (a : LaurentSeries ℂ) : IsRegularState oN (a • F) := by
  intro r k c
  obtain ⟨⟨e₀, he⟩, hs⟩ := hF r k c
  obtain ⟨a₀, ha⟩ : ∃ a₀ : ℤ, ∀ i, i < a₀ → a.coeff i = 0 :=
    ⟨a.order, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi⟩
  have key : ∀ e, orderCoefficient (a • F) r c e = fun q β =>
      ∑ i ∈ Finset.Icc a₀ (e - e₀), a.coeff i * orderCoefficient F r c (e - i) q β := fun e => by
    funext q β
    exact coeff_mul_eq_sum_Icc ha (fun i hi => he i hi q β) e
  refine ⟨⟨a₀ + e₀, fun e h q β => ?_⟩, fun e => ?_⟩
  · rw [key]
    dsimp only
    rw [Finset.Icc_eq_empty (by linarith)]
    simp
  · rw [key]
    exact isConfigurationSum_finsetSum _ fun i _ => (hs (e - i)).const_mul (a.coeff i)

variable (ι ρ aPart deg) in
/-- **The space of states** of a BF-like theory on the polarised closed manifold `N`, of dimension
`n`, with values in formal functions of residual coordinates `ρ`.  For finitely many letters and
coordinates its members are exactly the formal sums of the regular functionals of the source, the
linear combinations of integrals over configurations of points of products of composite fields
(`FieldTheoryResults.BVBFV.mem_stateSpace_iff_isFormalSum`): they are the closure of the span of the regular
functionals over the Laurent series in `ħ`
(`FieldTheoryResults.BVBFV.mem_stateSpace_iff_forall_exists_mem_span`).  They are given here as the formal
functionals with formal Laurent series in `ħ` as values that are symmetric in the letters of
composite fields and regular in every degree.  For no residual coordinates the space is `H_Σ`, else
`H_Σ` completed tensor the formal functions on the residual fields.

The closure is needed for exponentials of boundary fields
(`FieldTheoryResults.BVBFV.exists_exponential_notMem_span`).  In a regular functional each point may be asked
to carry a field, and the points of the two parts of the boundary may be counted apart, if forms are
allowed that are left by integrating points out (`FieldTheoryResults.BVBFV.regularFunctionals_eq_span_parts`);
these need not be smooth (`FieldTheoryResults.BVBFV.exists_isExpression_notMem_span`).  A constant factor of
all states, such as `T_M` of the source, makes no difference
(`FieldTheoryResults.BVBFV.exists_mem_stateSpace_smul_iff`).

See more: cmr-perturbative-quantum-gauge p.52
See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.54
Convention: formal sums: families of components, letters counted; `T_M`, a constant factor of all states, divided out; all composite fields; letters of degree `a` exchanged with `(-1)^(a²+d-1)`, by p.52's `•`: `(-1)^d` in `[𝔸^I]`, `-1` in `[𝔹_I]`; `aPart` a union of components, else field differential 0. In full: formal sums are families of components, letters counted; all composite fields, on which `Ω` acts; letters of degree `a` exchanged with `(-1)^(a²+d-1)`, as `•` commutes by p.52's signs; `T_M` not written. -/
def stateSpace (oN : Manifold.Orientation (𝓡 n) N) :
    Submodule (LaurentSeries ℂ)
      (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) where
  carrier := {F | F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) ∧
    IsLetterSymmetric F ∧ IsRegularState oN F}
  add_mem' := fun h h' => ⟨Submodule.add_mem _ h.1 h'.1, fun pre post inA u v a b q α => by
    simp only [Pi.add_apply, h.2.1 pre post inA u v a b q α, h'.2.1 pre post inA u v a b q α,
      mul_add], h.2.2.add h'.2.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ _ _ _ _ _ => by simp, fun r k c =>
    ⟨⟨0, fun _ _ _ _ => rfl⟩, fun _ => isConfigurationSum_zero oN c⟩⟩
  smul_mem' := fun a F h => ⟨Submodule.smul_mem _ a h.1, fun pre post inA u v b b' q α => by
    simp only [Pi.smul_apply, smul_eq_mul, h.2.1 pre post inA u v b b' q α]
    ring, h.2.2.smul a⟩

end FieldTheoryResults.BVBFV
