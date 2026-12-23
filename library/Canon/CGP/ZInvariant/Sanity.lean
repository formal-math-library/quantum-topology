/-
Tests for the invariant `Z` of closed decorated cobordisms.
-/
import Canon.CGP.AdmissibleTriple
import Canon.CGP.ZInvariant
import Canon.CGP.ZInvariant.Witnesses.Compatible
import Canon.CGP.ZInvariant.Witnesses.ModifiedValue
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.CGP.DeltaTwo
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.Modification.ClassUnique
import Canon.Lemmas.CGP.Modification.Example
import Canon.Lemmas.CGP.Modification.PuncturedSpace
import Canon.Lemmas.CGP.Modification.UnknotExample
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SphereClassCobordism
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SphereUnknotValue
import Canon.Lemmas.CGP.SurgeryCobordism
import Canon.Lemmas.CGP.SurgeryValueClosed
import Canon.Lemmas.CGP.ValueDisjointUnion
import Canon.Lemmas.Kirby.SurgeryBetti
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# Tests for the invariant `Z` of closed decorated cobordisms

The scalars `λ` and `η` are compared with the formulas of the source at small levels and through the
relations that fix them; `δ = λ Δ₊` is the number of formula (6); the dependence of `Z` on the
weight is formula (7); for `r ≥ 2` not divisible by `4` the empty decorated cobordism of weight `n`
has the value `δ ^ n` and no other; at the level `2`, where `δ = i`, the empty decorated cobordism
of weight `1` has the value `i`; for a class which is not integral, and for a graph without ribbons,
the invariant `N` is the one computed from a surgery presentation of the triple itself; a local
modification is made along an edge with a projective colour, adds two coupons and gives a compatible
triple; it adds an edge coloured by a typical module `V_α` with `α` not an integer, on whose
meridians the new class is not integral, and a graph without a projective colour has no
modification; the graph `Γ_α` put in the place of the edge has the same value `F(Γ_α) = Id_P` as the
edge; the new class has a non-integral value on a closed curve, so the values of `N` on the modified
triple are computed from its own surgery presentations, and on the meridians of an edge coloured
`V_α` it takes the value `α + r - 1`; in the 3-sphere charted over the half-space, the graph made of
two coupons joined by an edge coloured by the projective module `V_α ⊗ V_{-α}`, `α` not an integer,
with the zero class, has a local modification, the edge being replaced by `Γ_α` with `W = V_{-α}`,
so local modifications exist at every level, and so has at the level `2` the unknot coloured `V_0`
with its class of value `1`; a modification keeps the coupons of the graph; in a Hausdorff manifold
the new class is the only compatible class with its values on the closed curves outside the cube;
for an integral class the values computed from a modification are values of `N`, and in the
3-sphere, with the zero class, the graph made of two coupons joined by an edge coloured `V_α ⊗
V_α^*`, `α` not an integer, has the value `d(α)`, computed from a modification or from its own
presentation; in the 3-sphere charted over the half-space, with the zero class, the closure of an
expression cut on an edge coloured `V_α`, with colours of degree `0`, has the value `d(α) ⟨T⟩`: the
unknot has the value `d(α)`, and for odd `r` the unknot coloured `V_0` is a compatible triple with
an edge of projective colour and the value `1`; a triple with a value of `N` has a closed manifold,
connected, compact, Hausdorff and without boundary points, so the triples of the half-space have no
value, and there is no value for `r = 1`; a triple with a value is admissible, also when the value
is computed from a local modification: it is compatible, and its class has a non-integral value on a
closed curve or its graph a ribbon of projective colour, so the unknot of the 3-sphere coloured by
`V_a`, `a` an integer not divisible by `r`, with the zero class, has no value; for an integral class
on a manifold which is not the 3-sphere there is no computable surgery presentation, and every value
is computed from a local modification; a decorated cobordism with a value of `Z` has no boundary
point, so both its ends are empty; for `r = 1` and for `4 ∣ r`, outside the range of the source, no
decorated cobordism has a value of `Z`, not even the empty one; the 3-sphere with the closure of an
expression cut on an edge coloured `V_α`, with colours of degree `0`, the zero class and the weight
`n`, is a closed decorated cobordism with the value `δ ^ n η d(α) ⟨T⟩` of `Z`, and for odd `r` the
3-sphere with the unknot coloured `V_0` has the value `δ ^ n η`; on a decorated cobordism with a
connected manifold a value of `Z` is `δ ^ n η λ ^ b₁ v` for a value `v` of `N` on the whole
manifold, formula (4) with one component, which at the level `2`, where `η = 1 / 2` and `λ = 1 / 4`,
reads `i ^ n · 1 / 2 · (1 / 4) ^ b₁ · v`; formula (5) gives this number by a surgery presentation,
the number of its components and its signature; the product of values of `Z` on two decorated
cobordisms is a value on every disjoint union of them, whether its parts are connected or not; the
surgery on the unknot with framing `0`, whose first Betti number is `1`, without graph and with a
class which is not integral, has the value `δ ^ n η λ ∑_{k ∈ H_r} d(α + k)²`, which is `1 / 2` at
the level `2` for `α = 1 / 2` and the weight `0`; the unknot coloured `V_α` with the class of value
`α + r - 1` on its meridians has the value `d(α)` of `N`, so at the level `2` the unknot coloured
`V_0`, with the class of value `1`, has the value `-1`; the 3-sphere with the unknot coloured `V_α`
and, as class of the decorated cobordism, minus that class has the value `δ ^ n η d(α)` of `Z`, so
that `Z` reads the class of the cobordism with this sign.
-/

namespace CGP

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory

/-- At level `1`, `λ = 1`. -/
theorem lambda_one : lambda 1 = 1 := by
  simp [lambda]

/-- At level `1`, `η = 1`. -/
theorem eta_one : eta 1 = 1 := by
  simp [eta]

/-- At level `2`, where `r' = 1`, `λ = 1 / 4`. -/
theorem lambda_two : lambda 2 = 1 / 4 := by
  simp [lambda]
  norm_num

/-- At level `2`, where `r' = 1`, `η = 1 / 2`. -/
theorem eta_two : eta 2 = 1 / 2 := by
  simp [eta]

/-- At level `3`, `λ = √3 / 9`. -/
theorem lambda_three : lambda 3 = (Real.sqrt 3 : ℂ) / 9 := by
  have h : ¬ Even 3 := by decide
  simp [lambda, h]
  norm_num

/-- `λ η = 1 / r³`. -/
theorem lambda_mul_eta {r : ℕ} (hr : r ≠ 0) : lambda r * eta r = 1 / (r : ℂ) ^ 3 := by
  have h := sqrt_level_ne_zero hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  unfold lambda eta
  field_simp

/-- `λ² r⁴ = r'`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`. -/
theorem lambda_sq_mul {r : ℕ} (hr : r ≠ 0) :
    lambda r ^ 2 * (r : ℂ) ^ 4 = ((if Even r then (r : ℝ) / 2 else r : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
  have h : (0 : ℝ) ≤ if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · exact (half_pos h0).le
    · exact h0.le
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  unfold lambda
  rw [div_pow, div_mul_eq_mul_div, ← Complex.ofReal_pow, Real.sq_sqrt h]
  field_simp

/-- `η² r² r' = 1`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`. -/
theorem eta_sq_mul {r : ℕ} (hr : r ≠ 0) :
    eta r ^ 2 * ((r : ℂ) ^ 2 * ((if Even r then (r : ℝ) / 2 else r : ℝ) : ℂ)) = 1 := by
  have h0 : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
  have h : (0 : ℝ) ≤ if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · exact (half_pos h0).le
    · exact h0.le
  have hs := sqrt_level_ne_zero hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have e : ((if Even r then (r : ℝ) / 2 else r : ℝ) : ℂ) =
      (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  rw [e]
  unfold eta
  field_simp

/-- Formula (6) of the source: for `r` not divisible by `4`, the scalar `δ = λ Δ₊` is
`q^{-3/2} e^{-i(s+1)π/4}`, where `s` is the remainder of `r` modulo `4`; it is not zero. -/
theorem lambda_mul_deltaPlus_eq {r : ℕ} (h4 : ¬ 4 ∣ r) :
    lambda r * deltaPlus r =
        qPow r (-3 / 2) *
          Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) ∧
      lambda r * deltaPlus r ≠ 0 :=
  ⟨lambda_mul_deltaPlus h4, lambda_mul_deltaPlus_ne_zero h4⟩

/-- Formula (6) of the source: `δ = λ Δ₊` is also the inverse of `λ Δ₋`. -/
theorem lambda_mul_deltaPlus_eq_inv {r : ℕ} (h4 : ¬ 4 ∣ r) :
    lambda r * deltaPlus r = (lambda r * deltaMinus r)⁻¹ := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  refine eq_inv_of_mul_eq_one_left ?_
  have hs := sqrt_level_ne_zero hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hq : qPow r (-3 / 2) * qPow r (3 / 2) = 1 := by
    rw [← QPow.add]
    norm_num [QPow.zero]
  have he : Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) *
      Complex.exp (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  unfold lambda deltaPlus deltaMinus
  rw [if_neg h4, if_neg h4]
  field_simp
  rw [neg_div] at hq
  linear_combination (qPow r (-(3 / 2)) * qPow r (3 / 2)) * he + hq

/-- At level `2`, `δ = q^{-3/2} e^{-3iπ/4}`. -/
theorem lambda_mul_deltaPlus_two :
    lambda 2 * deltaPlus 2 = qPow 2 (-3 / 2) * Complex.exp (-(Complex.I * 3 * Real.pi / 4)) := by
  rw [lambda_mul_deltaPlus (by decide)]
  norm_num

variable {r : ℕ} [NeZero r]

/-- Formula (7) of the source: the values of `Z` on a decorated cobordism of weight `n` are the
values on the same cobordism with the weight `0`, multiplied by `δ ^ n`. -/
theorem DecoratedCobordism.isValue_iff_weight {E E' : DecoratedSurface r}
    (X : DecoratedCobordism E E') (z : ℂ) :
    X.IsValue z ↔ ∃ c : ℂ, ({ X with weight := 0 } : DecoratedCobordism E E').IsValue c ∧
      z = (lambda r * deltaPlus r) ^ X.weight * c := by
  constructor
  · rintro ⟨hr, hr4, n, U, v, h1, h2, h3, h4, rfl⟩
    exact ⟨_, ⟨hr, hr4, n, U, v, h1, h2, h3, h4, by rw [zpow_zero, one_mul]⟩, rfl⟩
  · rintro ⟨c, ⟨hr, hr4, n, U, v, h1, h2, h3, h4, rfl⟩, rfl⟩
    refine ⟨hr, hr4, n, U, v, h1, h2, h3, h4, ?_⟩
    rw [zpow_zero, one_mul]

/-- Changing the weight of a decorated cobordism from `n` to `n'` multiplies the values of `Z`
by `δ ^ (n' - n)`. -/
theorem DecoratedCobordism.IsValue.weight {E E' : DecoratedSurface r}
    {X : DecoratedCobordism E E'} {z : ℂ} (h : X.IsValue z) (n' : ℤ) :
    ({ X with weight := n' } : DecoratedCobordism E E').IsValue
      ((lambda r * deltaPlus r) ^ (n' - X.weight) * z) := by
  obtain ⟨hr, h4, n, U, v, h1, h2, h3, hU, rfl⟩ := h
  refine ⟨hr, h4, n, U, v, h1, h2, h3, hU, ?_⟩
  rw [← mul_assoc, ← zpow_add₀ (lambda_mul_deltaPlus_ne_zero h4), sub_add_cancel]

/-- The first computed value, for `r ≥ 2` not divisible by `4`: the invariant `Z` of the empty
decorated cobordism of weight `n` is `δ ^ n`, and it has no other value.  In particular
`Z(∅) = 1` for the weight `0`. -/
theorem DecoratedCobordism.isValue_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n : ℤ) (z : ℂ) :
    (DecoratedCobordism.empty (r := r) n).IsValue z ↔ z = (lambda r * deltaPlus r) ^ n :=
  DecoratedCobordism.isValue_empty_iff hr h4 n z

/-- `Z(∅) = 1`: the empty decorated cobordism of weight `0` has the value `1`, for `r ≥ 2` not
divisible by `4`. -/
theorem DecoratedCobordism.isValue_empty_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    (DecoratedCobordism.empty (r := r) 0).IsValue 1 :=
  (DecoratedCobordism.isValue_empty_iff hr h4 0 1).2 (zpow_zero _).symm

/-- The number `2` is not a value of `Z` on the empty decorated cobordism of weight `0`. -/
theorem DecoratedCobordism.not_isValue_empty_zero_two :
    ¬ (DecoratedCobordism.empty (r := r) 0).IsValue 2 := by
  intro h
  have h2 := (DecoratedCobordism.isValue_empty_iff h.two_le h.not_four_dvd 0 2).1 h
  rw [zpow_zero] at h2
  norm_num at h2

/-- A computed value at the level `2`, where `λ = 1 / 4`, `Δ₊ = 4 i` and `δ = λ Δ₊ = i`: the
empty decorated cobordism of weight `1` has the value `i` of `Z`. -/
theorem DecoratedCobordism.isValue_empty_one_two :
    (DecoratedCobordism.empty (r := 2) 1).IsValue Complex.I :=
  (DecoratedCobordism.isValue_empty_iff le_rfl (by decide) 1 Complex.I).2
    (by rw [zpow_one, lambda_mul_deltaPlus_two_eq_I])

/-- `Z` is multiplicative on the empty decorated cobordisms: the value on the gluing of those of
weights `n` and `n'`, which is their disjoint union, is the product of the two values. -/
theorem DecoratedCobordism.isValue_empty_add (n n' : ℤ) {z z' : ℂ}
    (hz : (DecoratedCobordism.empty (r := r) n).IsValue z)
    (hz' : (DecoratedCobordism.empty (r := r) n').IsValue z') :
    (DecoratedCobordism.empty (r := r) (n + n')).IsValue (z * z') := by
  have hr := hz.two_le
  have h4 := hz.not_four_dvd
  rw [DecoratedCobordism.isValue_empty_iff hr h4] at hz hz' ⊢
  rw [hz, hz', zpow_add₀ (lambda_mul_deltaPlus_ne_zero h4)]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- Case 1 of the source: a value computed from a surgery presentation of the triple itself is a
value of `N`. -/
theorem IsTripleValue.of_isSurgeryValue {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) : IsTripleValue T w x :=
  Or.inl h

/-- For a class which is not integral, with a value outside `ℤ / 2ℤ` on some closed curve, every
value of `N` is computed from a surgery presentation of the triple itself: no modification of
the graph is used. -/
theorem IsTripleValue.isSurgeryValue_of_not_integral {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) {y : ↥(T.support)ᶜ} (γ : Path y y)
    (hγ : ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
      ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsSurgeryValue r T w x := by
  rcases h with h | ⟨hint, -⟩
  · exact h
  · obtain ⟨n, hn⟩ := hint y γ
    exact (hγ n hn).elim

/-- The modified triple is compatible, as the source asks of the class `ω'`. -/
theorem IsProjectiveModification.isCompatible {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') : IsCompatible r T' w' := by
  obtain ⟨P, W, α, f, g, N, β, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- The modification is made along an edge with a projective colour: the graph has a point of
a ribbon coloured by a projective module. -/
theorem IsProjectiveModification.exists_projective {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ z ∈ T.strands, Projective z.2.2.2 := by
  obtain ⟨P, W, α, f, g, N, β, hP, -, -, -, -, -, -, -, h1, -⟩ := h
  have h3 : ((⟨β (1 / 2, 1 / 2, 0), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, 0)
      (0, 0, 1), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, 0) (1, 0, 0), P⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)) ∈
        (ManifoldFigure.part T.figure (β '' cube)).1 := by
    rw [h1]
    refine ⟨((1 / 2, 1 / 2, 0), (0, 0, 1), (1, 0, 0), P), ?_, rfl⟩
    refine ⟨((1 / 2, 1 / 2), (1, 0), P, true), rfl, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1,
      one_pos, 0, ?_⟩
    simp [outward]
  exact ⟨_, h3.1, hP⟩

/-- A triple is never a local modification of itself: in the cube the modified graph has two
coupons, and the graph has none. -/
theorem not_isProjectiveModification_self (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ¬ IsProjectiveModification T w T w := by
  rintro ⟨P, W, α, f, g, N, β, -, -, -, -, -, -, -, -, h1, h2, -⟩
  have h := congrArg Prod.snd (h1.symm.trans h2)
  have e1 : (Figure.image (𝓡∂ (2 + 1)) β (RibbonDiagramB.figure
      (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))))).2 = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro w ⟨w₀, hw₀, -⟩
    exact hw₀
  rw [e1] at h
  have h3 : ((β ∘ squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square,
      Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
        (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
          (FreeMonoidalCategory.of (W, true)))).inv)) :
      (unitSquare → X) × Arrow (WeightModuleB r)) ∈ (∅ : Set _) := by
    rw [h]
    exact ⟨_, Or.inl ⟨_, Or.inr rfl, rfl⟩, rfl, IsSameCoupon.refl _⟩
  exact Set.notMem_empty _ h3

/-- A ribbon graph without ribbons has no local modification: there is no edge to modify. -/
theorem not_isProjectiveModification_of_strands_eq_empty (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hT : T.strands = ∅) (T' : InManifold (WeightModuleB r) o)
    (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ¬ IsProjectiveModification T w T' w' := by
  intro h
  obtain ⟨z, hz, -⟩ := h.exists_projective
  rw [hT] at hz
  exact Set.notMem_empty _ hz

/-- For a ribbon graph without ribbons the invariant `N` is the one computed from a surgery
presentation of the triple itself, whatever the class. -/
theorem IsTripleValue.isSurgeryValue_of_strands_eq_empty {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) (hT : T.strands = ∅) : IsSurgeryValue r T w x := by
  rcases h with h | ⟨-, T', w', hmod, -⟩
  · exact h
  · exact (not_isProjectiveModification_of_strands_eq_empty T w hT T' w' hmod).elim

/-- Real examples: cutting an edge.  For `r ≥ 2` not divisible by `4`, let `T` be an expression
in elementary graphs with both ends coloured `V_α`, `α` an integer multiple of `r`, and
`F(T) = a id`, and let the ribbon diagram `Λ` of the cube draw its closure, with all colours
homogeneous of degree `0` (so `r` is odd and `α` is an even multiple of `r`).  Then `Λ`, read in
the 3-sphere charted over the half-space, with the zero class, is a compatible triple, and
`d(α) a` is a value of `N`. -/
theorem isTripleValue_cut (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {a : ℂ}
    (ha : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α))
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hΛ : Λ.figure = T.closure.figure)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ)) :
    IsTripleValue (halfSpaceSphereGraph Λ) 0 (modifiedDim r α * a) := by
  refine Or.inl ?_
  obtain ⟨z, ⟨ρ, s, hs, b, hb, c, hc, d, rfl⟩, hz⟩ :=
    RibbonDiagramB.mem_colours_figure_of_isotopic_closure (RibbonDiagramB.IsotopicB.refl _) hΛ
      (Relation.EqvGen.refl _)
  have hcol : Λ.colouring.ribbon ρ = typicalModule r α := hz
  exact isSurgeryValue_halfSpaceSphereGraph h4 Λ hdeg
    ⟨ρ, hcol ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩ (fun i : Fin 0 => i.elim0)
    (isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inr hα) hΛ ha)

/-- Real example, for `r ≥ 2` not divisible by `4`.  The unknot with framing `0` of the
3-sphere, charted over the half-space, coloured by a typical module `V_α`, `α` an integer
multiple of `r`, that is homogeneous of degree `0` (so `r` is odd and `α` is an even multiple of
`r`), with the zero class: the modified dimension `d(α)` is a value of `N`. -/
theorem isTripleValue_unknot (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∃ n : ℤ, α = n * r)
    (hdeg : WeightModuleB.hasDegree r 0 (typicalModule r α)) :
    ∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure ∧
        IsTripleValue (halfSpaceSphereGraph Λ) 0 (modifiedDim r α) := by
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_id
    (FreeMonoidalCategory.of (typicalModule r α, true))).closure
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r α) (typicalModule r α) true)))
  have h := isTripleValue_cut hr h4 hα
    (T := RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))) (a := 1)
    (by rw [one_smul]; rfl) Λ hΛ fun ρ => (hcol ρ).symm ▸ hdeg
  exact ⟨Λ, hΛ, by rwa [mul_one] at h⟩

/-- Real example, a compatible admissible triple.  For odd `r ≥ 3` the module `V_0` is
projective and homogeneous of degree `0`, so the unknot of the 3-sphere, charted over the
half-space, coloured by `V_0`, with framing `0` and the zero class, is a connected compatible
triple with an edge of projective colour; `1 = d(0)` is a value of `N`. -/
theorem isTripleValue_unknot_zero (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        (∃ ρ, Projective (Λ.colouring.ribbon ρ)) ∧
        IsCompatible r (halfSpaceSphereGraph Λ) 0 ∧ IsTripleValue (halfSpaceSphereGraph Λ) 0 1 := by
  have hα : ∃ n : ℤ, (0 : ℂ) = n * r := ⟨0, by simp⟩
  have hdeg : WeightModuleB.hasDegree r 0 (typicalModule r 0) :=
    hasDegree_zero_typicalModule_zero hr
  obtain ⟨Λ, hΛ, hv⟩ := isTripleValue_unknot (r := r) hr2
    (fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h)) hα hdeg
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r 0 :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r 0) (typicalModule r 0) true)))
  obtain ⟨ρ₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  refine ⟨Λ, hΛ, ⟨ρ₀, hcol ρ₀ ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩,
    isCompatible_zero (halfSpaceSphereDrawing Λ) fun ρ => (hcol ρ).symm ▸ hdeg, ?_⟩
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  rwa [h1] at hv

/-- Case 2 of the source: for an integral class, a value computed from a surgery presentation of
a local modification of the triple along an edge with a projective colour is a value of `N`. -/
theorem IsTripleValue.of_isProjectiveModification {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (hint : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hmod : IsProjectiveModification T w T' w') (hx : IsSurgeryValue r T' w' x) :
    IsTripleValue T w x :=
  Or.inr ⟨hint, T', w', hmod, hx⟩

/-- A triple with a value of `N` is closed: its manifold, the result of a surgery on the
3-sphere, has no boundary point. -/
theorem IsTripleValue.isInteriorPoint {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) (y : X) : (𝓡∂ (2 + 1)).IsInteriorPoint y := by
  rcases h with h | ⟨-, T', w', -, h⟩
  exacts [h.isInteriorPoint y, h.isInteriorPoint y]

/-- A triple with a value of `N` has a compact manifold. -/
theorem IsTripleValue.compactSpace {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) : CompactSpace X := by
  rcases h with h | ⟨-, T', w', -, h⟩
  exacts [h.compactSpace_of_halfSpace, h.compactSpace_of_halfSpace]

/-- A triple with a value of `N` has a Hausdorff manifold. -/
theorem IsTripleValue.t2Space {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) : T2Space X := by
  rcases h with h | ⟨-, T', w', -, h⟩
  · obtain ⟨n, L, Tb, φ, hφ⟩ := h.exists_isSurgeryMap
    exact hφ.1
  · obtain ⟨n, L, Tb, φ, hφ⟩ := h.exists_isSurgeryMap
    exact hφ.1

/-- A triple with a value of `N` has a connected manifold. -/
theorem IsTripleValue.connectedSpace {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) : ConnectedSpace X := by
  obtain ⟨n, L, Tb, φ, hφ⟩ : ∃ (n : ℕ) (L : Knot.Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ := by
    rcases h with h | ⟨-, T', w', -, h⟩
    exacts [h.exists_isSurgeryMap, h.exists_isSurgeryMap]
  have : BoundarylessManifold (𝓡∂ 3) X := ⟨fun y => hφ.isInteriorPoint y⟩
  let ψ := Manifold.OverEuclidean.diffeomorph 3 X ∞
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o ψ
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (hφ.comp_diffeomorph ψ ho').isOrientedDehnSurgery.pathConnectedSpace
  exact ψ.symm.surjective.connectedSpace ψ.symm.continuous

/-- A triple with a value of `N` is compatible, as the sources ask: the class gives to the
meridians of every edge the degree of its colour.  When the value is computed from a local
modification, this follows from the compatibility of the modified triple. -/
theorem IsTripleValue.isCompatible {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) : IsCompatible r T w := by
  have := h.t2Space
  rcases h with h | ⟨-, T', w', hmod, -⟩
  exacts [h.2.1, hmod.isCompatible_left]

/-- Failing example. No triple of the half-space has a value of `N`: the half-space has boundary
points, and the invariant is defined for closed manifolds. -/
theorem not_isTripleValue_euclideanHalfSpace
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) (EuclideanHalfSpace (2 + 1))}
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsTripleValue T w x := by
  intro h
  have h0 : (⟨0, by simp⟩ : EuclideanHalfSpace (2 + 1)) ∈
      (𝓡∂ (2 + 1)).boundary (EuclideanHalfSpace (2 + 1)) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 rfl
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint _) h0

/-- Failing example. For `r = 1`, outside the range `r ≥ 2` of the sources, no triple has a
value of `N`. -/
theorem not_isTripleValue_of_lt_two (hr : r < 2) (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsTripleValue T w x := by
  rintro (h | ⟨-, T', w', -, h⟩)
  · obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, -, -, hv, -⟩ := h
    exact absurd hv.1 (not_le.2 hr)
  · obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, -, -, hv, -⟩ := h
    exact absurd hv.1 (not_le.2 hr)

/-- The modified graph has a new edge: one of its ribbons is coloured by a typical module `V_α`
with `α` not an integer. -/
theorem IsProjectiveModification.exists_typical {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ∃ z ∈ T'.strands, z.2.2.2 = typicalModule r α := by
  obtain ⟨P, W, α, f, g, N, β, -, hα, -, -, -, -, -, -, -, h2, -⟩ := h
  obtain ⟨z, hz, hzV⟩ : typicalModule r α ∈ (RibbonDiagramB.figure
      ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
          ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
            (FreeMonoidalCategory.of (W, true))) f).comp
        (RibbonDiagramB.coupon _ (FreeMonoidalCategory.of (P, true)) g))).colours :=
    RibbonDiagramB.strandColours_subset_colours_figure _
      (Or.inl (Or.inr ⟨(typicalModule r α, true), by simp [RibbonDiagramB.ends], rfl⟩))
  have h3 : ((⟨β z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)) ∈
        (ManifoldFigure.part T'.figure (β '' cube)).1 := by
    rw [h2]
    exact ⟨z, hz, rfl⟩
  exact ⟨α, hα, _, h3.1, hzV⟩

/-- The purpose of the modification: the new class is not integral.  The modified graph has a
ribbon on whose meridians the class `ω'` takes no value of `ℤ / 2ℤ`: the new edge, whose colour
`V_α` is homogeneous of the degree `α + r - 1` modulo `2`. -/
theorem IsProjectiveModification.exists_ribbon_not_integral
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ V : WeightModuleB r, (∃ z ∈ T'.strands, z.2.2.2 = V) ∧
      ∀ (e : Set X) (μ : C(Circle, ↥(T'.support)ᶜ)), T'.IsEdge e V → T'.IsMeridian e μ →
      ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w' ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨α, hα, z, hz, hzV⟩ := h.exists_typical
  refine ⟨typicalModule r α, ⟨z, hz, hzV⟩, fun e μ he hμ n hn => ?_⟩
  have hdeg := h.isCompatible e _ he μ hμ
  rw [hasDegree_typicalModule_iff, hn] at hdeg
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 hdeg)
  refine hα (n + 1 - r - k * 2) ?_
  have hk' : (k : ℂ) * 2 = (n : ℂ) - (α + r - 1) := by
    rw [← hk]
    simp
  push_cast
  linear_combination hk'

/-- Failing example. A ribbon graph none of whose ribbons has a projective colour has no local
modification: there is no edge with a projective colour to modify. -/
theorem not_isProjectiveModification_of_forall_not_projective
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hT : ∀ z ∈ T.strands, ¬ Projective z.2.2.2) (T' : InManifold (WeightModuleB r) o)
    (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ¬ IsProjectiveModification T w T' w' := by
  intro h
  obtain ⟨z, hz, hP⟩ := h.exists_projective
  exact hT z hz hP

/-- The standing hypothesis of the source.  For `4 ∣ r`, where the scalar `δ = λ Δ₊` is not
defined by the source, no decorated cobordism has a value of `Z`; not even the empty one. -/
theorem DecoratedCobordism.not_isValue_of_four_dvd (h4 : 4 ∣ r) {E E' : DecoratedSurface r}
    (X : DecoratedCobordism E E') (z : ℂ) : ¬ X.IsValue z :=
  fun h => h.not_four_dvd h4

/-- A decorated cobordism with a value of `Z` has no boundary point: each of its components has
a value of `N`. -/
theorem DecoratedCobordism.IsValue.isInteriorPoint {E E' : DecoratedSurface r}
    {X : DecoratedCobordism E E'} {z : ℂ} (h : X.IsValue z) (y : X.toBordismB.carrier) :
    (𝓡∂ (2 + 1)).IsInteriorPoint y := by
  obtain ⟨-, -, n, U, v, -, -, hU, hv, -⟩ := h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU ▸ Set.mem_univ y)
  obtain ⟨oU, T, w, -, -, -, hT⟩ := hv i
  exact hT.isInteriorPoint ⟨y, hi⟩

/-- The invariant `Z` is defined for closed decorated cobordisms: if a decorated cobordism has a
value, then its two ends are surfaces without points. -/
theorem DecoratedCobordism.IsValue.isEmpty {E E' : DecoratedSurface r}
    {X : DecoratedCobordism E E'} {z : ℂ} (h : X.IsValue z) :
    IsEmpty E.surface.carrier ∧ IsEmpty E'.surface.carrier := by
  have key : ∀ s : E.surface.carrier ⊕ E'.surface.carrier, False := fun s =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint _)
      (show X.toBordismB.boundaryMap s ∈ (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier from
        X.toBordismB.range_boundaryMap ▸ Set.mem_range_self s)
  exact ⟨⟨fun a => key (Sum.inl a)⟩, ⟨fun a => key (Sum.inr a)⟩⟩

/-- Failing example. A decorated cobordism with a point on its incoming end has no value of
`Z`. -/
theorem DecoratedCobordism.not_isValue_of_nonempty {E E' : DecoratedSurface r}
    [Nonempty E.surface.carrier] (X : DecoratedCobordism E E') (z : ℂ) : ¬ X.IsValue z :=
  fun h => not_isEmpty_of_nonempty E.surface.carrier h.isEmpty.1

/-- The standing hypothesis of the source.  For `r = 1`, outside the range `r ≥ 2` of the
source, no decorated cobordism has a value of `Z`; not even the empty one. -/
theorem DecoratedCobordism.not_isValue_of_lt_two (hr : r < 2) {E E' : DecoratedSurface r}
    (X : DecoratedCobordism E E') (z : ℂ) : ¬ X.IsValue z :=
  fun h => absurd h.two_le (not_le.2 hr)

/-- At the level `1` the empty decorated cobordism of weight `0` has no value of `Z`, although
`δ ^ 0 = 1` makes sense there. -/
theorem DecoratedCobordism.not_isValue_empty_one (z : ℂ) :
    ¬ (DecoratedCobordism.empty (r := 1) 0).IsValue z :=
  DecoratedCobordism.not_isValue_of_lt_two one_lt_two _ z

/-- The modification does not change the value of the Reshetikhin–Turaev functor.  In the cube,
the vertical ribbon coloured by `P` is replaced by a graph `Γ` from `(P, +)` to `(P, +)`, the
graph `Γ_α`, with `F(Γ) = g ∘ f = Id_P`, the value of `F` on the ribbon. -/
theorem IsProjectiveModification.exists_eval_eq {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ (P : WeightModuleB r) (β : ℝ × ℝ × ℝ → X)
      (Γ : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
        (FreeMonoidalCategory.of (P, true))),
      ManifoldFigure.part T.figure (β '' cube) =
        Figure.image (𝓡∂ (2 + 1)) β
          (RibbonDiagramB.figure (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true)))) ∧
      ManifoldFigure.part T'.figure (β '' cube) = Figure.image (𝓡∂ (2 + 1)) β Γ.figure ∧
      RibbonDiagramB.eval (WeightModuleB.twist r) Γ =
        RibbonDiagramB.eval (WeightModuleB.twist r)
          (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))) := by
  obtain ⟨P, W, α, f, g, N, β, -, -, hfg, -, -, -, -, -, h1, h2, -⟩ := h
  exact ⟨P, β, _, h1, h2, hfg⟩

/-- The new class is not integral: in the complement of the modified graph there is a closed
curve, a meridian of the new edge, on which `ω'` takes no value of `ℤ / 2ℤ`. -/
theorem IsProjectiveModification.exists_loop_not_integral
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ (y : ↥(T'.support)ᶜ) (γ : Path y y), ∀ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w' ≠
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨V, ⟨z, hz, rfl⟩, hV⟩ := h.exists_ribbon_not_integral
  obtain ⟨e, μ, -, he, hμ⟩ := T'.exists_isMeridian_of_mem_strands hz
  exact ⟨_, FundamentalGroup.circleLoop μ, hV e μ he hμ⟩

/-- The modification is made once.  The values of `N` on the modified triple `(X, T', ω')`,
whose class is not integral, are computed from its own surgery presentations. -/
theorem IsProjectiveModification.isSurgeryValue_of_isTripleValue
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') {x : ℂ} (hx : IsTripleValue T' w' x) :
    IsSurgeryValue r T' w' x := by
  obtain ⟨y, γ, hγ⟩ := h.exists_loop_not_integral
  exact hx.isSurgeryValue_of_not_integral γ hγ

/-- The value of the new class on the new edge.  On every meridian of a ribbon of the modified
graph coloured by a typical module `V_α`, the class `ω'` takes the value `α + r - 1` modulo `2`,
the degree of `V_α`. -/
theorem IsProjectiveModification.evalLoop_typical {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') {α : ℂ} {e : Set X} {μ : C(Circle, ↥(T'.support)ᶜ)}
    (he : T'.IsEdge e (typicalModule r α)) (hμ : T'.IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (FundamentalGroup.circleLoop μ) w' =
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  (hasDegree_typicalModule_iff r α _).1 (h.isCompatible e _ he μ hμ)

/-- At an even level the new class does not take the value `α` on the meridians of the new edge:
it takes the value `α + 1`, the degree of `V_α`. -/
theorem IsProjectiveModification.evalLoop_typical_of_even {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') (hr : Even r) {α : ℂ} {e : Set X}
    {μ : C(Circle, ↥(T'.support)ᶜ)} (hedge : T'.IsEdge e (typicalModule r α))
    (hμ : T'.IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w' =
          ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w' ≠ (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨k, hk⟩ := hr
  rw [h.evalLoop_typical hedge hμ]
  refine ⟨(QuotientAddGroup.eq_iff_sub_mem).2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨(k : ℤ) - 1, ?_⟩), fun he => ?_⟩
  · rw [hk, zsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 he)
    have h2 : ((2 * m + 1 : ℤ) : ℂ) = ((r : ℤ) : ℂ) := by
      rw [zsmul_eq_mul] at hm
      push_cast
      linear_combination hm
    have h3 : 2 * m + 1 = (r : ℤ) := by exact_mod_cast h2
    omega

/-- The condition `g ∘ f = Id_P`.  If no ribbon of the old graph is coloured by a zero module,
then the new graph has a coupon whose morphism is not zero. -/
theorem IsProjectiveModification.exists_coupon_ne_zero {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w')
    (hT : ∀ z ∈ T.strands, ¬ Limits.IsZero z.2.2.2) :
    ∃ c ∈ T'.figure.2, c.2.hom ≠ 0 := by
  obtain ⟨P, W, α, f, g, N, β, -, -, hfg, -, -, -, -, -, h1, h2, -⟩ := h
  have hP : ¬ Limits.IsZero P := by
    have h3 : ((⟨β (1 / 2, 1 / 2, 0), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, 0)
        (0, 0, 1), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, 0) (1, 0, 0), P⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)) ∈
          (ManifoldFigure.part T.figure (β '' cube)).1 := by
      rw [h1]
      refine ⟨((1 / 2, 1 / 2, 0), (0, 0, 1), (1, 0, 0), P), ?_, rfl⟩
      refine ⟨((1 / 2, 1 / 2), (1, 0), P, true), rfl, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1,
        one_pos, 0, ?_⟩
      simp [outward]
    exact hT _ h3.1
  set e : Arrow (WeightModuleB r) :=
    Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
      (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv) with he
  have h4 : ((β ∘ squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square, e) :
      (unitSquare → X) × Arrow (WeightModuleB r)) ∈
        (ManifoldFigure.part T'.figure (β '' cube)).2 := by
    rw [h2]
    exact ⟨_, Or.inl ⟨_, Or.inr rfl, rfl⟩, rfl, IsSameCoupon.refl _⟩
  refine ⟨_, h4.1, fun hzero => hP ((Limits.IsZero.iff_id_eq_zero P).2 ?_)⟩
  have hz : (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
      (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv = 0 := hzero
  have hf : f = 0 := (cancel_mono (RibbonDiagramB.rowIso
      ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv).1
    (((cancel_epi (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom).1
      (hz.trans Limits.comp_zero.symm)).trans Limits.zero_comp.symm)
  rw [← hfg, hf, Limits.zero_comp]

/-- The class is modified locally: there is a compact set outside which the old class and the new
one take the same value on every closed curve of the complement of both graphs. -/
theorem IsProjectiveModification.exists_isCompact_evalLoop_eq
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ K : Set X, IsCompact K ∧ ∀ (y : ↥(T.support)ᶜ) (γ : Path y y) (y' : ↥(T'.support)ᶜ)
      (γ' : Path y' y'), (∀ t, (γ t : X) = γ' t) → (∀ t, (γ t : X) ∉ K) →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ' w' := by
  obtain ⟨P, W, α, f, g, N, β, -, -, -, -, hcube, hβ, -, -, -, -, -, ⟨ι, ι', hι, hι', heq⟩, -⟩ := h
  have hK : IsCompact (β '' cube) :=
    (cube_eq_Icc ▸ isCompact_Icc : IsCompact cube).image_of_continuousOn
      (hβ.continuousOn.mono hcube)
  refine ⟨β '' cube, hK, fun y γ y' γ' hγ hout => ?_⟩
  have hmem : ∀ t, (γ t : X) ∉ T.support ∪ β '' cube := fun t h => h.elim (γ t).2 (hout t)
  let y₀ : ↥(T.support ∪ β '' cube)ᶜ := ⟨γ 0, hmem 0⟩
  let δ : Path y₀ y₀ :=
    { toFun := fun t => ⟨γ t, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := rfl
      target' := by
        apply Subtype.ext
        show (γ 1 : X) = γ 0
        rw [γ.target, γ.source] }
  have e : singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) δ
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) δ
          (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w') :=
    congrArg _ heq
  rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map] at e
  have h1 := singularCohomologyB.evalLoop_congr γ (δ.map ι.continuous)
    (fun t => Subtype.ext ((hι (δ t)).symm : (γ t : X) = (ι (δ t) : X))) w
  have h2 := singularCohomologyB.evalLoop_congr γ' (δ.map ι'.continuous)
    (fun t => Subtype.ext ((hγ t).symm.trans (hι' (δ t)).symm : (γ' t : X) = (ι' (δ t) : X))) w'
  exact h1.trans (e.trans h2.symm)

/-- The modification leaves the rest of the graph as it is: every coupon of the old graph, which
has none in the cube, is a coupon of the new one, with its morphism. -/
theorem IsProjectiveModification.coupons_subset {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') : T.coupons ⊆ T'.coupons := by
  obtain ⟨P, W, α, f, g, N, β, -, -, -, -, -, -, -, -, h1, -, h3, -⟩ := h
  intro c hc
  have hne : (Set.range c.1 ∩ (β '' cube)ᶜ).Nonempty := by
    by_contra hempty
    have hin : c ∈ (ManifoldFigure.part T.figure (β '' cube)).2 := by
      refine ⟨hc, c.1 ⟨(0, 0), by simp [unitSquare]⟩, Set.mem_range_self _, ?_⟩
      by_contra hout
      exact hempty ⟨_, Set.mem_range_self _, hout⟩
    rw [h1] at hin
    obtain ⟨w₀, hw₀, -⟩ := hin
    exact hw₀
  have h4 : c ∈ (ManifoldFigure.part T'.figure (β '' cube)ᶜ).2 := h3 ▸ ⟨hc, hne⟩
  exact h4.1

/-- The new class is unique.  In a Hausdorff manifold a local modification comes with an embedded
cube such that the new class is the only compatible class of the new graph which agrees with the
old class away from the old graph and the cube. -/
theorem IsProjectiveModification.exists_cube_unique [T2Space X]
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ (β : ℝ × ℝ × ℝ → X) (ι : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T.support)ᶜ))
        (ι' : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ)),
      ContinuousOn β cube ∧ Set.InjOn β cube ∧ (∀ y, (ι y : X) = y) ∧ (∀ y, (ι' y : X) = y) ∧
        ∀ v : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
          IsCompatible r T' v ∧
              singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
                singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' v ↔
            v = w' :=
  h.exists_cube_class_iff

/-- Real example of a local modification, in the 3-sphere charted over the half-space.  Let `α`
be a complex number which is not an integer and `P = V_α ⊗ V_{-α}`, a projective module
homogeneous of degree `0`.  For all morphisms `a : 𝟙 → P` and `b : P → 𝟙`, let `T` be the graph
drawn by the coupon `a`, an edge coloured `P` and the coupon `b`; with the zero class, which is
integral, it is a compatible triple.  The graph `T'` in which the edge is replaced by the graph
`Γ_α`, with `W = V_{-α}` and `f = g = Id_P`, carries a class `ω'` with which it is a local
modification of `T` with the zero class. -/
theorem isProjectiveModification_typical {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (a : 𝟙_ (WeightModuleB r) ⟶ typicalModule r α ⊗ typicalModule r (-α))
    (b : typicalModule r α ⊗ typicalModule r (-α) ⟶ 𝟙_ (WeightModuleB r)) :
    ∃ w' : singularCohomologyB ℤ
        ↥((RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))
              (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsProjectiveModification
        (RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.id
              (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))) 0
        (RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))
              (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))) w' :=
  exists_isProjectiveModification_typical hα a b

/-- The same example with any second colour `W`, homogeneous of the degree opposite to that of
`V_α`: the edge coloured `V_α ⊗ W` is replaced by `Γ_α` with `f = g = Id`, in which the ribbon
coloured `V_α` runs on the left of the one coloured `W`. -/
theorem isProjectiveModification_typical_tensor {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {W : WeightModuleB r} (hW : WeightModuleB.hasDegree r
      (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W)
    (a : 𝟙_ (WeightModuleB r) ⟶ typicalModule r α ⊗ W)
    (b : typicalModule r α ⊗ W ⟶ 𝟙_ (WeightModuleB r)) :
    ∃ w' : singularCohomologyB ℤ
        ↥((RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ W)) (𝟙 (typicalModule r α ⊗ W))).comp
              (RibbonDiagramB.coupon (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true))
                FreeMonoidalCategory.unit b)))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsProjectiveModification
        (RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true)) a).comp
            ((RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true))).comp
              (RibbonDiagramB.coupon (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true))
                FreeMonoidalCategory.unit b)))) 0
        (RibbonSkein.cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ W)) (𝟙 (typicalModule r α ⊗ W))).comp
              (RibbonDiagramB.coupon (FreeMonoidalCategory.of (typicalModule r α ⊗ W, true))
                FreeMonoidalCategory.unit b)))) w' := by
  have hP : WeightModuleB.hasDegree r 0 (typicalModule r α ⊗ W) := by
    have h := WeightModuleB.hasDegree_tensor ((hasDegree_typicalModule_iff r α _).2 rfl) hW
    rwa [add_neg_cancel] at h
  exact exists_isProjectiveModification_halfSpaceSphere _ _ _ _ hα
    (projective_typicalModule_tensor (Or.inl hα) _) (Category.id_comp _) hP hW
    (fun _ hz => colour_eq_of_mem_figure_coupon_unit_of a hz ▸ hP)
    (fun _ hz => colour_eq_of_mem_figure_coupon_of_unit b hz ▸ hP)

/-- Local modifications exist, at every level: a graph of the 3-sphere, charted over the
half-space, with the zero class, and a local modification of it, whose class has a value which
is not integral on a closed curve. -/
theorem exists_isProjectiveModification :
    ∃ (T T' : InManifold (WeightModuleB r)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification T 0 T' w' ∧
        ∃ (y : ↥(T'.support)ᶜ) (γ : Path y y), ∀ n : ℤ,
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w' ≠
            ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have hα : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := by
    intro n h
    have h2 : ((2 * n : ℤ) : ℂ) = (1 : ℤ) := by
      push_cast
      rw [← h]
      norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  obtain ⟨w', h⟩ := isProjectiveModification_typical (r := r) hα 0 0
  exact ⟨_, _, w', h, h.exists_loop_not_integral⟩

/-- The triple that needs a modification in the source: at the level `2` the unknot coloured by
the projective module `V_0`, with its integral class of value `1` on the meridians, has no coupon,
and a local modification along its one edge, for any `α` which is not an integer. -/
theorem exists_isProjectiveModification_integral_unknot {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ∃ (T T' : InManifold (WeightModuleB 2)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.coupons = ∅ ∧ (∀ e X, T.IsEdge e X ↔ e = T.support ∧ X = typicalModule 2 0) ∧
      (∀ e μ, T.IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w =
            ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
          ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      IsProjectiveModification T w T' w' := by
  obtain ⟨T, w, T', w', h1, -, h3, -, h5, h6, h7⟩ := exists_isProjectiveModification_unknot_two hα
  exact ⟨T, T', w, w', h1, h3, h5, h6, h7⟩

/-- Real example with a class which is not zero, and is kept: for every value `a` there is a
local modification in space minus an axis such that, outside every compact set, the old class and
the new one take the value `a` on some closed curve around the axis. -/
theorem exists_isProjectiveModification_evalLoop_eq {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (T T' : InManifold (WeightModuleB r) axisSpaceOrientation)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification T w T' w' ∧
      ∃ (y : ↥(T.support)ᶜ) (γ : Path y y) (y' : ↥(T'.support)ᶜ) (γ' : Path y' y'),
        (∀ t, (γ t : AxisSpace) = γ' t) ∧
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = a ∧
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ' w' = a := by
  obtain ⟨T, T', w, w', h1, h2, h3, h4, h5, hloop⟩ := exists_modification_axisSpace (r := r) α a
  have hmod : IsProjectiveModification T w T' w' := by
    refine ⟨typicalModule r α ⊗ typicalModule r (-α), typicalModule r (-α), α, 𝟙 _, 𝟙 _,
      Set.univ, axisSlab, projective_typicalModule_tensor (Or.inl hα) _, hα, Category.id_comp _,
      isOpen_univ, Set.subset_univ _,
      isOrientedCube_toAxisSpace_axisCube.comp_slab.1.contMDiffOn,
      ((toAxisSpace.injective.comp isOpenEmbedding_axisCube.injective).comp
        ((squeeze_injective true).comp (squeeze_injective false))).injOn,
      fun p _ => isOrientedCube_toAxisSpace_axisCube.comp_slab.2.1 p, ?_⟩
    rw [cube_eq_Icc]
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨K, hK, hKeq⟩ := hmod.exists_isCompact_evalLoop_eq
  obtain ⟨y, γ, y', γ', hγ, hout, hval⟩ := hloop K hK
  exact ⟨T, T', w, w', hmod, y, γ, y', γ', hγ, hval,
    (hKeq y γ y' γ' hγ hout).symm.trans hval⟩

/-- Real examples on a closed manifold with points: cutting an edge. For `r ≥ 2` not divisible by
`4`, let `T` be an expression in elementary graphs drawn in the cube, with both ends coloured `V_α`,
`α` not an integer or an integer multiple of `r`, and `F(T) = a id`, and let `Λ` draw its closure,
with all colours homogeneous of degree `0` and one of them projective. The 3-sphere with the graph
drawn by `Λ`, the zero class and the weight `n` is a closed decorated cobordism from the empty
decorated surface to itself, and `δ ^ n η d(α) a` is a value of `Z`: the 3-sphere is connected with
`b₁ = 0`, and `N = d(α) a`. -/
theorem DecoratedCobordism.isValue_sphere_cut (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {a : ℂ}
    (ha : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α))
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    (hΛ : Λ.figure = T.closure.figure)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) :
    (DecoratedCobordism.sphere Λ hdeg hproj n).IsValue
      ((lambda r * deltaPlus r) ^ n * (eta r * (modifiedDim r α * a))) :=
  DecoratedCobordism.isValue_sphere h4 Λ hdeg hproj n
    (isRenormalizedValue_of_figure_eq_closure_typical hr hα hΛ ha)

/-- Real example, a closed decorated cobordism with points.  For odd `r ≥ 3`, the 3-sphere with
the unknot coloured by `V_0`, of framing `0`, the zero class and the weight `n` is a closed
decorated cobordism from the empty decorated surface to itself, and `δ ^ n η` is a value of `Z`:
the 3-sphere is connected with `b₁ = 0`, and `N = d(0) = 1`. -/
theorem DecoratedCobordism.isValue_sphere_unknot_zero (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
      (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ)),
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        (DecoratedCobordism.sphere Λ hdeg hproj n).IsValue
          ((lambda r * deltaPlus r) ^ n * eta r) := by
  obtain ⟨Λ, hΛ, hproj, hcomp, -⟩ := isTripleValue_unknot_zero (r := r) hr2 hr
  have hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ) := fun ρ => by
    obtain ⟨μ, hμ⟩ := (halfSpaceSphereDrawing Λ).exists_isMeridian ρ
    have h := hcomp _ _ ((halfSpaceSphereDrawing Λ).isEdge ρ) μ hμ
    rwa [map_zero] at h
  refine ⟨Λ, hdeg, hproj, hΛ, ?_⟩
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨k, hk⟩ := hr
    omega
  have h := DecoratedCobordism.isValue_sphere_cut hr2 h4 (α := 0) (Or.inr ⟨0, by simp⟩)
    (T := RibbonDiagramB.id _) (a := 1) (by rw [one_smul]; rfl) hΛ hdeg hproj n
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  rwa [h1, mul_one, mul_one] at h

/-- The class of a triple with a value of `N` has a value outside `ℤ / 2ℤ` on a closed curve, or
its graph has a ribbon of projective colour. -/
theorem IsTripleValue.exists_loop_not_integral_or_projective
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) :
    (∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T.strands, Projective z.2.2.2 := by
  rcases h with h | ⟨-, T', w', hmod, -⟩
  · exact h.exists_loop_not_integral_or_projective
  · exact Or.inr hmod.exists_projective

/-- A triple with a value of `N` is admissible, as the sources ask. -/
theorem IsTripleValue.isAdmissible {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x) : IsAdmissible r T w := by
  have := h.connectedSpace
  refine ⟨h.isCompatible, fun y => ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  rcases h.exists_loop_not_integral_or_projective with ⟨z, γ, hγ⟩ | ⟨z, hz, hρ⟩
  exacts [Or.inl ⟨z, γ, Set.mem_univ _, hγ⟩, Or.inr ⟨z, hz, Set.mem_univ _, hρ⟩]

/-- Failing example. A triple which is not admissible has no value of `N`: the class is integral
and no ribbon of the graph has a projective colour. -/
theorem not_isTripleValue_of_integral_of_forall_not_projective
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hint : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hT : ∀ z ∈ T.strands, ¬ Projective z.2.2.2) (x : ℂ) : ¬ IsTripleValue T w x := by
  intro h
  rcases h.exists_loop_not_integral_or_projective with ⟨y, γ, hγ⟩ | ⟨z, hz, hρ⟩
  · obtain ⟨n, hn⟩ := hint y γ
    exact hγ n hn
  · exact hT z hz hρ

/-- Failing example in the 3-sphere.  The unknot coloured by the module `V_a`, for an integer `a`
that is not a multiple of `r`, with the zero class, has no value of `N`: the module is not
projective and the class is integral, so the triple is not admissible.  The unknot is drawn by
some diagram, and this holds for every diagram that draws it. -/
theorem not_isTripleValue_unknot_of_not_dvd {a : ℤ} (ha : ¬ (r : ℤ) ∣ a) :
    (∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r (a : ℂ), true))).closure.figure) ∧
    ∀ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r (a : ℂ), true))).closure.figure →
      ∀ x : ℂ, ¬ IsTripleValue (halfSpaceSphereGraph Λ) 0 x := by
  refine ⟨(RibbonDiagramB.isDrawn_id _).closure, fun Λ hΛ x => ?_⟩
  refine not_isTripleValue_of_integral_of_forall_not_projective _ _ (fun y γ => ⟨0, ?_⟩)
    (fun z hz hρ => ?_) x
  · rw [map_zero, Int.cast_zero, QuotientAddGroup.mk_zero]
  · obtain ⟨ρ, s, -, -, hzρ⟩ := (halfSpaceSphereDrawing Λ).exists_strand_of_mem_strands hz
    have hcol : Λ.colouring.ribbon ρ = typicalModule r (a : ℂ) :=
      Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
        (RibbonDiagramB.paint_figure_id (typicalModule r (a : ℂ)) (typicalModule r (a : ℂ))
          true))) ρ
    exact not_isProjective_typicalModule ha (hcol ▸ hzρ ▸ hρ)

/-- Case 2 of the source: an integral class has no computable surgery presentation, unless the
manifold is the 3-sphere.  For an integral class on a manifold which is not homeomorphic to the
3-sphere, every value of `N` is computed from a local modification of the triple along an edge
with a projective colour. -/
theorem IsTripleValue.exists_isProjectiveModification_of_integral
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsTripleValue T w x)
    (hint : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hX : ¬ Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ X)) :
    ∃ (T' : InManifold (WeightModuleB r) o)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification T w T' w' ∧ IsSurgeryValue r T' w' x := by
  rcases h with h | ⟨-, T', w', hmod, hx⟩
  · exact (hX (h.nonempty_homeomorph_sphere_of_integral hint)).elim
  · exact ⟨T', w', hmod, hx⟩

/-- Formula (4) of the source for a connected manifold, where `b₀ = 1`: a value of `Z` on a
decorated cobordism with a connected manifold is `δ ^ n η λ ^ b₁ v`, where `v` is a value of `N`
on the one component, the whole manifold, with the graph of the cobordism and, since the meridians
turn the other way, minus the restriction of its class. -/
theorem DecoratedCobordism.IsValue.exists_eq_of_connectedSpace {E E' : DecoratedSurface r}
    {X : DecoratedCobordism E E'} [ConnectedSpace X.toBordismB.carrier] {z : ℂ}
    (h : X.IsValue z) :
    ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1))
        (⊤ : TopologicalSpace.Opens X.toBordismB.carrier))
      (T : InManifold (WeightModuleB r) oU)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (v : ℂ),
      oU.Preserves X.toBordismB.orientation Subtype.val ∧
      (ManifoldFigure.map Subtype.val T.figure).IsSame X.graph.figure ∧
      (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
          (∀ y, (ι y : X.toBordismB.carrier) = y.1.1) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
            (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
      IsTripleValue T w v ∧
      z = (lambda r * deltaPlus r) ^ X.weight *
        (eta r * lambda r ^ (bettiNumber 1 X.toBordismB.carrier).toNat * v) := by
  obtain ⟨-, -, n, U, v, hconn, hdisj, hcover, hcomp, rfl⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.toBordismB.carrier)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x₀)
  -- the component `U i₀` is open and closed, so it is the whole manifold
  have hclosed : IsClosed (U i₀ : Set X.toBordismB.carrier) := by
    have hc : (U i₀ : Set X.toBordismB.carrier)ᶜ =
        ⋃ j ∈ {j | j ≠ i₀}, (U j : Set X.toBordismB.carrier) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y)
        exact ⟨j, fun hji => hy (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hy
        exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj j i₀ hji)).le_bot ⟨hj, hy⟩
    rw [← isOpen_compl_iff, hc]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have htop : U i₀ = ⊤ := TopologicalSpace.Opens.ext
    (IsClopen.eq_univ ⟨hclosed, (U i₀).isOpen⟩ ⟨x₀, hi₀⟩)
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hji
    obtain ⟨y, hy⟩ := (hconn j).1
    exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj j i₀ hji)).le_bot
      ⟨hy, htop ▸ Set.mem_univ y⟩
  have hn : n = 1 := by
    have h1 : Fintype.card (Fin n) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨i₀, hall⟩
    rwa [Fintype.card_fin] at h1
  subst hn
  have hi : i₀ = 0 := Subsingleton.elim _ _
  subst hi
  have key : ∀ V : TopologicalSpace.Opens X.toBordismB.carrier, V = ⊤ →
      (∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) V) (T : InManifold (WeightModuleB r) oU)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves X.toBordismB.orientation Subtype.val ∧
        (ManifoldFigure.map Subtype.val T.figure).IsSame (X.graph.figure.part V) ∧
        (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
          (∀ y, (ι y : X.toBordismB.carrier) = y.1.1) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
            (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
          IsTripleValue T w (v 0)) →
      ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1))
          (⊤ : TopologicalSpace.Opens X.toBordismB.carrier))
        (T : InManifold (WeightModuleB r) oU)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves X.toBordismB.orientation Subtype.val ∧
        (ManifoldFigure.map Subtype.val T.figure).IsSame X.graph.figure ∧
        (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
          (∀ y, (ι y : X.toBordismB.carrier) = y.1.1) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
            (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
        IsTripleValue T w (v 0) := by
    rintro V rfl ⟨oU, T, w, ho, hfig, hw, hv⟩
    refine ⟨oU, T, w, ho, ?_, hw, hv⟩
    rwa [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ] at hfig
  obtain ⟨oU, T, w, ho, hfig, hw, hv⟩ := hcomp 0
  obtain ⟨oU', T', w', ho', hfig', hw', hv'⟩ := key (U 0) htop ⟨oU, T, w, ho, hfig, hw, hv⟩
  exact ⟨oU', T', w', v 0, ho', hfig', hw', hv', by rw [pow_one, Fin.prod_univ_one]⟩

/-- Formula (4) of the source at the level `2`, where `r' = 1`: there `η = 1 / 2`, `λ = 1 / 4`
and `δ = i`, so a value of `Z` on a decorated cobordism of weight `n` with a connected manifold
is `i ^ n · 1 / 2 · (1 / 4) ^ b₁ · v`, where `v` is a value of `N` on the whole manifold. -/
theorem DecoratedCobordism.IsValue.exists_eq_two :
    eta 2 = 1 / 2 ∧
      ∀ {E E' : DecoratedSurface 2} {X : DecoratedCobordism E E'}
        [ConnectedSpace X.toBordismB.carrier] {z : ℂ}, X.IsValue z →
        ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1))
            (⊤ : TopologicalSpace.Opens X.toBordismB.carrier))
          (T : InManifold (WeightModuleB 2) oU)
          (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
          (v : ℂ),
          oU.Preserves X.toBordismB.orientation Subtype.val ∧
          (ManifoldFigure.map Subtype.val T.figure).IsSame X.graph.figure ∧
          IsTripleValue T w v ∧
          z = Complex.I ^ X.weight *
            (1 / 2 * (1 / 4) ^ (bettiNumber 1 X.toBordismB.carrier).toNat * v) := by
  refine ⟨eta_two, fun h => ?_⟩
  obtain ⟨oU, T, w, v, ho, hfig, -, hv, rfl⟩ := h.exists_eq_of_connectedSpace
  exact ⟨oU, T, w, v, ho, hfig, hv, by rw [lambda_mul_deltaPlus_two_eq_I, eta_two, lambda_two]⟩

/-- The first Betti number of the result of a surgery is the nullity of the linking matrix. -/
theorem toNat_bettiNumber_add_inertia {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B =
      (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)) :
    (bettiNumber 1 X).toNat + (B.posInertia + B.negInertia) = m := by
  have : BoundarylessManifold (𝓡∂ 3) X := ⟨fun y => hφ.isInteriorPoint y⟩
  let ψ := Manifold.OverEuclidean.diffeomorph 3 X ∞
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o ψ
  have h := hφ.comp_diffeomorph ψ ho'
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube Tb) : PathConnectedSpace L.complement)
  have := h.1
  have := h.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty (Manifold.OverEuclidean 3 X) := inferInstance
  obtain ⟨e⟩ := h.nonempty_linearEquiv_ker x
  have hsym : B.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [hB, Matrix.map_apply, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.linkingMatrix_isSymm _).apply i j)
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hB, ← e.finrank_eq, finrank_characters, ← hB] at hr
  rw [hsym.posInertia_add_negInertia, add_comm,
    bettiNumber_eq_of_homotopyEquiv 1 ψ.toHomeomorph.toHomotopyEquiv]
  exact hr

/-- Formula (5) of the source.  If a link of `m` components with the linking matrix `B` is a
computable surgery presentation of a compatible triple, and `v` is the value `F'(L ∪ T)` with Kirby
colours on the link, then the triple has a value `x` of `N` such that the number `η λ ^ b₁ x` of
formula (4) is `η λ ^ m δ ^ (-σ) v`, where `σ` is the signature of `B`. -/
theorem IsTripleValue.exists_eq_of_isComputablePresentation (h4 : ¬ 4 ∣ r)
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hT : IsCompatible r T w) {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {κ : Fin m → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin m → ℂ} {v : ℂ}
    (hP : IsComputablePresentation T w Tb φ Λ κ g) (hα : ∀ i, (α i : ℂ ⧸ _) = g (κ i))
    (hv : IsKirbyColouredValue r Λ κ α v) :
    ∃ x, IsTripleValue T w x ∧
      eta r * lambda r ^ (bettiNumber 1 X).toNat * x =
        eta r * lambda r ^ m * (lambda r * deltaPlus r) ^
          (-((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
            (Int.cast : ℤ → ℝ)).signature) * v := by
  refine ⟨_, Or.inl ⟨h4, hT, m, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩, ?_⟩
  have hb := toNat_bettiNumber_add_inertia hP.1.1.1 rfl
  have hd := lambda_mul_deltaPlus_ne_zero h4
  have hi := lambda_mul_deltaPlus_eq_inv h4
  have hm : lambda r * deltaMinus r = (lambda r * deltaPlus r)⁻¹ := by rw [hi, inv_inv]
  have h0 : lambda r ≠ 0 := left_ne_zero_of_mul hd
  have hp : deltaPlus r ≠ 0 := right_ne_zero_of_mul hd
  have hn : deltaMinus r ≠ 0 := right_ne_zero_of_mul (hm ▸ inv_ne_zero hd)
  rw [surgeryNormalization, Matrix.signature]
  generalize ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).posInertia = p at hb ⊢
  generalize ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).negInertia = s at hb ⊢
  rw [← hb, neg_sub, zpow_sub₀ hd, zpow_natCast, zpow_natCast, pow_add, pow_add]
  have h1 : (lambda r * deltaPlus r) ^ s * (lambda r * deltaMinus r) ^ s = 1 := by
    rw [← mul_pow, hm, mul_inv_cancel₀ hd, one_pow]
  rw [mul_pow, mul_pow] at h1
  rw [mul_pow, mul_pow]
  field_simp
  linear_combination -(eta r * v) * h1

/-- `Z(M₁ ⊔ M₂) = Z(M₁) Z(M₂)`: the product of a value of `Z` on each of two decorated
cobordisms is a value on any disjoint union of the two. -/
theorem DecoratedCobordism.IsValue.mul_of_isDisjointUnion {r : ℕ} [NeZero r]
    {E₁ E₁' E₂ E₂' : DecoratedSurface r} {M₁ : DecoratedCobordism E₁ E₁'}
    {M₂ : DecoratedCobordism E₂ E₂'} {X : DecoratedCobordism (E₁.sum E₂) (E₁'.sum E₂')}
    {z₁ z₂ : ℂ} (h₁ : M₁.IsValue z₁) (h₂ : M₂.IsValue z₂)
    (hX : DecoratedCobordism.IsDisjointUnion M₁ M₂ X) : X.IsValue (z₁ * z₂) :=
  DecoratedCobordism.IsValue.disjointUnion hX h₁ h₂

/-- Value with `b₁ = 1`, for `r ≥ 2` not divisible by `4` and `α` not an integer: the surgery on
the unknot with framing `0`, a manifold with first Betti number `1`, without graph, with a class
that is the class of `α` up to sign on a meridian of the unknot and with the weight `n`, has the
value `δ ^ n η λ ∑_{k ∈ H_r} d(α + k)²`: formula (4) with the factor `λ` once. -/
theorem DecoratedCobordism.exists_isValue_bettiNumber_one {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (n : ℤ) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      X.graph.support = ∅ ∧ X.weight = n ∧ bettiNumber 1 X.toBordismB.carrier = 1 ∧
      X.IsValue ((lambda r * deltaPlus r) ^ n *
        (eta r * lambda r * ∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2)) :=
  DecoratedCobordism.exists_isValue_roundSurgery hr h4 hα n

/-- At the level `2` the square of the modified dimension is `2` at a number `β` with
`q ^ (2 β) = -i`. -/
theorem modifiedDim_two_sq {β : ℂ} (hβ : ∀ n : ℤ, β ≠ n) (h : qPow 2 (2 * β) = -Complex.I) :
    modifiedDim 2 β ^ 2 = 2 := by
  have hi : qPow 2 (-(2 * β)) = Complex.I := by
    rw [QPow.neg, h, inv_neg, Complex.inv_I, neg_neg]
  have h1 : qBrace 2 β ^ 2 = -2 := by
    have e : qBrace 2 β ^ 2 =
        qPow 2 (2 * β) + qPow 2 (-(2 * β)) - 2 * (qPow 2 β * qPow 2 (-β)) := by
      rw [qBrace, show -(2 * β) = -β + -β by ring, show 2 * β = β + β by ring, QPow.add, QPow.add]
      ring
    rw [e, h, hi, QPow.mul_neg]
    ring
  have h2 : qBrace 2 (((2 : ℕ) : ℂ) * β) ^ 2 = -4 := by
    rw [qBrace, Nat.cast_ofNat, h, hi]
    linear_combination 4 * Complex.I_sq
  have hd : modifiedDim 2 β = (-1) ^ (2 - 1) * ((2 : ℕ) : ℂ) * qBrace 2 β /
      qBrace 2 (((2 : ℕ) : ℂ) * β) := ModifiedDim.eq_of_not_int two_ne_zero hβ
  rw [hd, div_pow, h2, mul_pow, mul_pow, h1]
  norm_num

/-- A computed value with `b₁ = 1` at the level `2`, where `η = 1 / 2`, `λ = 1 / 4` and the two
modified dimensions of the Kirby colour `Ω_{1/2}` are `±√2`: a decorated cobordism without graph
and with weight `0` on the surgery on the unknot with framing `0` has the value
`1 / 2 · 1 / 4 · 4 = 1 / 2`.  Without the factor `λ ^ b₁` it would be `2`. -/
theorem DecoratedCobordism.exists_isValue_bettiNumber_one_two :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty 2) (DecoratedSurface.empty 2),
      X.graph.support = ∅ ∧ X.weight = 0 ∧ bettiNumber 1 X.toBordismB.carrier = 1 ∧
      X.IsValue (1 / 2) := by
  have hα : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := by
    intro n hn
    have h : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * hn
    have := Int.cast_injective h
    omega
  obtain ⟨X, h0, h1, h2, hX⟩ :=
    DecoratedCobordism.exists_isValue_bettiNumber_one (r := 2) le_rfl (by decide) hα 0
  refine ⟨X, h0, h1, h2, ?_⟩
  have hw : weightSet 2 = {-1, 1} := by decide
  have hk : ∀ k : ℤ, k = -1 ∨ k = 1 → modifiedDim 2 (1 / 2 + k) ^ 2 = 2 := by
    intro k hk
    refine modifiedDim_two_sq (fun n hn => hα (n - k) (by push_cast; linear_combination hn)) ?_
    have hq : qPow 2 (2 * (1 / 2 + (k : ℂ))) =
        Complex.exp (Real.pi / 2 * Complex.I) * Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) := by
      rw [qPow, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hq, Complex.exp_pi_div_two_mul_I]
    rcases hk with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [zpow_zero, one_mul, eta_two, lambda_two, hw, Finset.sum_pair (by decide),
    hk _ (Or.inl rfl), hk _ (Or.inr rfl)] at hX
  norm_num at hX ⊢
  exact hX

/-- Real example of the source's convention on meridians, at every level `r ≥ 2` not divisible
by `4`: the unknot of the 3-sphere coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, with the class that takes
the degree `α + r - 1` of the colour on the meridians, is a compatible triple and `d(α)` is a
value of `N`. -/
theorem exists_isTripleValue_unknot_degree {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ w, IsCompatible r (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)) w ∧
      (∀ e μ,
        (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)).IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      IsTripleValue (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)) w
        (modifiedDim r α) := by
  obtain ⟨w, hm, hc, hv⟩ := exists_isSurgeryValue_halfSpace_unknot hr h4 hα
  exact ⟨w, hc, hm, Or.inl hv⟩

/-- Real example at the even level `2`: the unknot coloured by the projective module `V_0`, whose
degree is `1`, with the class that takes the value `1` on its meridians, is a compatible triple
and `d(0) = -1` is a value of `N`. -/
theorem exists_isTripleValue_unknot_two :
    ∃ w, IsCompatible 2 (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule 2 0) true)) w ∧
      (∀ e μ,
        (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule 2 0) true)).IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      IsTripleValue (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule 2 0) true)) w
        (-1) := by
  obtain ⟨w, hc, hm, hv⟩ := exists_isTripleValue_unknot_degree (r := 2) (α := 0) le_rfl (by decide)
    (Or.inr ⟨0, by simp⟩)
  have h0 : modifiedDim 2 0 = (-1) ^ (2 - 1) := ModifiedDim.zero 2
  rw [h0, show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num] at hv
  exact ⟨w, hc, fun e μ h => (hm e μ h).trans (by norm_num), hv⟩

/-- Real example of case 2 of the source, at every level `r ≥ 2` not divisible by `4`.  Let `α` be a
complex number which is not an integer, and let `T` be the graph of the 3-sphere made of a coupon
coloured by the coevaluation of `V_α`, an edge coloured by the projective module `V_α ⊗ V_α^*` and a
coupon coloured by the evaluation of `V_α`, with the zero class, which is integral.  Then `d(α)` is
a value of `N` on a local modification of `T` along its edge, hence a value of `N` on `T`; and the
presentation of `T` itself by the empty link gives the same number. -/
theorem exists_isTripleValue_of_isProjectiveModification {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ∃ T : InManifold (WeightModuleB r)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)),
      T.figure = Figure.image (𝓡∂ (2 + 1)) halfSpaceStereo
        (RibbonDiagramB.figure
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
              (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))
              (η_ (typicalModule r α) (typicalModule r α)ᘁ)).comp
            ((RibbonDiagramB.id _).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ (typicalModule r α)ᘁ, true))
                FreeMonoidalCategory.unit (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r)
                  (typicalModule r α)))))) ∧
      (∃ T' w', IsProjectiveModification T 0 T' w' ∧ IsSurgeryValue r T' w' (modifiedDim r α)) ∧
      IsTripleValue T 0 (modifiedDim r α) ∧ IsSurgeryValue r T 0 (modifiedDim r α) := by
  obtain ⟨h, w', hmod, h'⟩ := exists_isProjectiveModification_isSurgeryValue hr h4 hα
  exact ⟨_, RibbonSkein.figure_cubeGraph _ _, ⟨_, w', hmod, h'⟩,
    Or.inr ⟨fun y γ => ⟨0, by rw [map_zero, Int.cast_zero, QuotientAddGroup.mk_zero]⟩, _, w', hmod,
      h'⟩, h⟩

set_option maxHeartbeats 1000000 in
-- unifying the carrier of the sphere bordism with the 3-sphere over the half-space is slow
/-- The dependence of `Z` on the class. For `r ≥ 2` not divisible by `4` and `α` not an integer,
let `ω` be the class with the value `α + r - 1` on the right-hand meridians of the unknot coloured
`V_α`. The 3-sphere with this unknot, the class `-ω`, as decorated cobordisms read it, and the
weight `n` has the value `δ ^ n η d(α)` of `Z`. The class `ω` in the place of `-ω` would not be
compatible, as `α + r - 1` is not congruent to its opposite modulo `2`. -/
theorem DecoratedCobordism.exists_isValue_sphere_unknot_degree {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (n : ℤ) :
    ∃ (w : singularCohomologyB ℤ
        ↥((halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (hw : IsCompatible r (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)) w)
      (hP : ∃ ρ, Projective ((Diagram.roundAnnulus (typicalModule r α) true).colouring.ribbon ρ)),
      (∀ e μ,
        (halfSpaceSphereGraph (Diagram.roundAnnulus (typicalModule r α) true)).IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (DecoratedCobordism.ofClosedClass (E := DecoratedSurface.empty r)
          (E' := DecoratedSurface.empty r) (BordismB.sphere 2)
          (halfSpaceSphereDrawing (Diagram.roundAnnulus (typicalModule r α) true)) w hw hP
            n).IsValue ((lambda r * deltaPlus r) ^ n * (eta r * modifiedDim r α)) := by
  obtain ⟨w, hm, hc, hv⟩ := exists_isSurgeryValue_halfSpace_unknot hr h4 (Or.inl hα)
  exact ⟨w, hc, ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule (Or.inl hα)⟩, hm,
    DecoratedCobordism.isValue_ofClosedClass_sphere hr h4 _ hc _ n hv⟩

end CGP
