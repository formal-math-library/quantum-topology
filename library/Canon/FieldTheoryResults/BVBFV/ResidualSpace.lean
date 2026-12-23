/-
Spaces of residual fields larger than cohomology.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes

/-!
# Spaces of residual fields with gauge-fixing data

The minimal residual fields of a BF-like theory are the two relative cohomologies of a polarised
manifold.  Larger ones are finite-dimensional complexes of forms with the same cohomology.  The
propagator then contracts the forms onto such a
complex, and the differential of the complex gives a quadratic term `∫ ⟨b, da⟩` of the action on
residual fields.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace P`: representatives, their differential and a propagator.
* `FieldTheoryResults.BVBFV.ResidualSpace.ofBases`: the cohomological residual fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.state`: the Feynman series with the quadratic residual term.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ}

/-- A **space of residual fields with gauge-fixing data** on the polarised manifold `P`, for
each component of the coefficient space.

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.36
See more: cmr-perturbative-quantum-gauge p.43
Convention: the field shift is one; the BV form is the one with canonical coordinates for the two dual families; the residual fields are linear, given by a contraction onto a subcomplex of forms (cohomology is the minimal one); `K² = 0` is not asked of it, as the source does not rely on this (p. 40); by duality the dual complex has the other relative cohomology, which is not repeated.

In detail:

* forms `chi r` of degree `deg r` vanishing on `∂₁M` and `chiDual r` of degree `d - deg r`
  vanishing on `∂₂M`, dual for the integral;
* a differential `D` with `d (chi r) = Σ D r s chi s` and
  `d (chiDual s) = Σ (-1) ^ (d + deg r) D r s chiDual r`, such that the complex spanned by the
  `chi` has the cohomology of `(M, ∂₁M)`;
* a propagator: a form of degree `d - 1` smooth on two-point configurations, vanishing when the
  first point is on `∂₁M` or the second on `∂₂M`, whose differential off the diagonal is
  `(-1) ^ (d - 1) Σ (-1) ^ (d deg r) chi r × chiDual r`, normalised to one on small spheres.

Equivalently, the `chi` and `chiDual` are finitely many dual forms, and the propagator is smooth on
two-point configurations and the kernel of a contraction of the forms vanishing on `∂₁M` onto the
span of the `chi` (`FieldTheoryResults.BVBFV.exists_residualSpace_iff`). The complex spanned by the `chiDual`
has the cohomology of `(M, ∂₂M)` (`QuantisationTheory.BVBFV.exists_cocycle`,
`QuantisationTheory.BVBFV.exists_coboundary`). Such a space has at least as many coordinates in each
degree as the cohomology of `(M, ∂₁M)` has dimensions
(`QuantisationTheory.BVBFV.finrank_cohomologyA_le_card`), and the smallest ones are the cohomological
ones (`QuantisationTheory.BVBFV.forall_finrank_eq_card_iff`,
`QuantisationTheory.BVBFV.exists_equiv_ofBases`). -/
structure ResidualSpace (P : PolarisedManifold n) where
  /-- The index of the coordinates of one component. -/
  Res : Type
  /-- There are finitely many. -/
  [fintypeRes : Fintype Res]
  /-- The form degrees. -/
  deg : Res → ℕ
  /-- They are at most the dimension. -/
  deg_le : ∀ r, deg r ≤ n + 1
  /-- The forms of the `A`-fields. -/
  chi : ∀ r, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)
  /-- The forms of the `B`-fields. -/
  chiDual : ∀ r, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)
  /-- The two families are dual. -/
  duality : ∀ r s, deg r = deg s →
    (r = s → P.wedgeIntegral (chiDual r).1 (chi s).1 = 1) ∧
      (r ≠ s → P.wedgeIntegral (chiDual r).1 (chi s).1 = 0)
  /-- The matrix of the de Rham differential. -/
  differential : Res → Res → ℝ
  /-- It raises the form degree by one. -/
  differential_eq_zero : ∀ r s, deg s ≠ deg r + 1 → differential r s = 0
  /-- It is the differential of the forms of the `A`-fields. -/
  extDeriv_chi : ∀ r x (w : Fin (deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (chi r).1 x w =
      ∑ s, differential r s * wedgeValue [⟨deg s, (chi s).1 x⟩] w
  /-- Its transpose is the differential of the forms of the `B`-fields. -/
  extDeriv_chiDual : ∀ s x (w : Fin (n + 1 - deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (chiDual s).1 x w =
      ∑ r, (-1) ^ (n + 1 + deg r) * differential r s *
        wedgeValue [⟨n + 1 - deg r, (chiDual r).1 x⟩] w
  /-- Every class relative to `∂₁M` is the class of a cycle of the complex. -/
  exists_cycle : ∀ (q : ℕ) (α : P.closedA q), ∃ a : Res → ℝ,
    (∀ r, deg r ≠ q → a r = 0) ∧ (∀ s, ∑ r, a r * differential r s = 0) ∧
      ∃ β : P.closedA q, P.classA q β = P.classA q α ∧
        ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          β.1.1 x w = ∑ r, a r * wedgeValue [⟨deg r, (chi r).1 x⟩] w
  /-- A cycle of the complex whose form is exact is a boundary of the complex. -/
  exists_primitive : ∀ (q : ℕ) (a : Res → ℝ) (β : P.closedA q),
    (∀ r, deg r ≠ q → a r = 0) →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, a r * wedgeValue [⟨deg r, (chi r).1 x⟩] w) →
    P.classA q β = 0 → ∃ c : Res → ℝ, ∀ s, ∑ r, c r * differential r s = a s
  /-- The propagator. -/
  propagator : P.PairForm n
  /-- It is smooth on the two-point configuration space. -/
  smooth_propagator : IsSmoothOnTwoPoints P propagator
  /-- It vanishes with the first point on `∂₁M`. -/
  propagator_aPart : ∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y →
    ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      propagator (P.incl z, y)
        (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0
  /-- It vanishes with the second point on `∂₂M`. -/
  propagator_bPart : ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z →
    ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      propagator (x, P.incl z)
        (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0
  /-- Its differential is the kernel of the projection onto the complex. -/
  extDeriv_propagator : ∀ x : P.M × P.M, x.1 ≠ x.2 →
    ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) propagator x w =
        ∑ r, (-1) ^ (n + (n + 1) * deg r) * crossValue ((chi r).1 x.1) ((chiDual r).1 x.2) w
  /-- It is normalised on small spheres. -/
  propagator_sphere : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) propagator))
      (𝓝[>] 0) (𝓝 1)

variable {P : PolarisedManifold n}

instance (W : ResidualSpace P) : Fintype W.Res := W.fintypeRes

/-- The forms entering the Feynman rules: the representatives of the residual fields and the
propagator, as plain data; their laws stay with the space.  The series made from them by pairing
the field insertions is the sum over the Feynman graphs of the source
(`FieldTheoryResults.BVBFV.ResidualSpace.graphSum_eq_feynmanState`).

See more: cmr-perturbative-quantum-gauge p.50 -/
abbrev ResidualSpace.gaugeData (W : ResidualSpace P) : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := W.Res
  deg := W.deg
  chi r := (W.chi r).1
  chiDual r := (W.chiDual r).1
  eta := W.propagator

/-- A form on the model space of degree above the dimension is zero. -/
theorem form_eq_zero_of_finrank_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ} (h : Module.finrank ℝ E < q) (f : E [⋀^Fin q]→L[ℝ] ℝ) :
    f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun hv => ?_
  have := hv.fintype_card_le_finrank
  simp at this
  omega

/-- A combination of the basis classes of one degree vanishes only for zero coefficients. -/
theorem basisA_combination_eq_zero {gf : GaugeFixing P} (c : ResidualBases gf) (p : Fin (n + 2))
    (a : Fin (c.rank p) → ℝ) (h : ∑ j, a j • c.basisA p j = 0) : a = 0 :=
  funext fun j => Fintype.linearIndependent_iff.1 (c.basisA p).linearIndependent a h j

/-- The value of the representative of a combination of classes. -/
theorem value_repA_sum {gf : GaugeFixing P} {q m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → P.cohomologyA q) (x : P.M) (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (gf.repA q (∑ j, a j • u j)).1.1 x w = ∑ j, a j * (gf.repA q (u j)).1.1 x w := by
  let ev : P.cohomologyA q →ₗ[ℝ] ℝ :=
    { toFun := fun y => (gf.repA q y).1.1 x w
      map_add' := fun y z => by simp only [map_add]; rfl
      map_smul' := fun c y => by simp only [map_smul]; rfl }
  show ev (∑ j, a j • u j) = ∑ j, a j * ev (u j)
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A combination of the representatives supported in one degree is the representative of the
combination of the classes. -/
theorem sum_representatives {gf : GaugeFixing P} (c : ResidualBases gf) (p : Fin (n + 2))
    (a : (Σ q : Fin (n + 2), Fin (c.rank q)) → ℝ) (ha : ∀ r, r.1 ≠ p → a r = 0) (x : P.M)
    (w : Fin (p : ℕ) → EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ r : (Σ q : Fin (n + 2), Fin (c.rank q)),
      a r * wedgeValue [⟨(r.1 : ℕ), (gf.repA _ (c.basisA r.1 r.2)).1.1 x⟩] w) =
      (gf.repA _ (∑ j, a ⟨p, j⟩ • c.basisA p j)).1.1 x w := by
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single p (fun b _ hb =>
    Finset.sum_eq_zero fun j _ => ?_) (fun h => absurd (Finset.mem_univ p) h)).trans
      ((Finset.sum_congr rfl fun j _ => ?_).trans (value_repA_sum _ _ x w).symm))
  · exact mul_eq_zero_of_left (ha ⟨b, j⟩ hb) _
  · exact congrArg (_ * ·) (wedgeValue_singleton_apply _ _)

/-- The **minimal residual fields**: the representatives of dual bases of the two relative
cohomologies with zero differential, and the propagator of the gauge fixing. Every space of residual
fields without differential is of this form (`QuantisationTheory.BVBFV.exists_equiv_ofBases`).

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.50 -/
def ResidualSpace.ofBases {gf : GaugeFixing P} (c : ResidualBases gf) : ResidualSpace P where
  Res := Σ p : Fin (n + 2), Fin (c.rank p)
  fintypeRes := Sigma.instFintype
  deg r := (r.1 : ℕ)
  deg_le r := Nat.lt_succ_iff.1 r.1.2
  chi r := (gf.repA _ (c.basisA r.1 r.2)).1
  chiDual r := (gf.repB _ (c.basisB r.1 r.2)).1
  duality := by
    rintro ⟨p, i⟩ ⟨p', j⟩ h
    obtain rfl : p = p' := Fin.ext h
    exact ⟨fun e => by cases e; exact (c.duality p i i).trans (if_pos rfl),
      fun e => (c.duality p i j).trans (if_neg fun he => e (by rw [he]))⟩
  differential _ _ := 0
  differential_eq_zero _ _ _ := rfl
  extDeriv_chi r x w := by
    have h : Manifold.extDeriv (𝓡∂ (n + 1)) (gf.repA _ (c.basisA r.1 r.2)).1.1 = 0 :=
      LinearMap.mem_ker.1 (gf.repA _ (c.basisA r.1 r.2)).2
    rw [Finset.sum_eq_zero fun s _ => zero_mul _]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w) (congrFun h x)
  extDeriv_chiDual r x w := by
    have h : Manifold.extDeriv (𝓡∂ (n + 1)) (gf.repB _ (c.basisB r.1 r.2)).1.1 = 0 :=
      LinearMap.mem_ker.1 (gf.repB _ (c.basisB r.1 r.2)).2
    rw [Finset.sum_eq_zero fun s _ => by rw [mul_zero, zero_mul]]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w) (congrFun h x)
  exists_cycle := by
    classical
    intro q α
    by_cases hq : q < n + 2
    · let p : Fin (n + 2) := ⟨q, hq⟩
      let a : (Σ b : Fin (n + 2), Fin (c.rank b)) → ℝ := fun r =>
        if h : r.1 = p then (c.basisA p).repr (P.classA q α) (Fin.cast (by rw [h]) r.2) else 0
      refine ⟨a, fun r hr => dif_neg fun h => hr (congrArg Fin.val h),
        fun s => Finset.sum_eq_zero fun r _ => mul_zero _,
        gf.repA q (P.classA q α), gf.classA_repA _ _, fun x w => ?_⟩
      refine Eq.trans ?_ (sum_representatives c p a (fun r hr => dif_neg hr) x w).symm
      have e : ∑ j, a ⟨p, j⟩ • c.basisA p j = P.classA q α := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((c.basisA p).sum_repr _)
        simp [a]
      rw [e]
    · refine ⟨0, fun _ _ => rfl, fun s => Finset.sum_eq_zero fun r _ => zero_mul _, α, rfl,
        fun x w => ?_⟩
      refine Eq.trans ?_ (Finset.sum_eq_zero fun r _ => zero_mul _).symm
      exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ => f w)
        (form_eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) (α.1.1 x))
  exists_primitive := by
    classical
    intro q a β ha hβ h0
    refine ⟨0, fun s => ?_⟩
    refine (Finset.sum_eq_zero fun r _ => zero_mul _).trans ?_
    obtain ⟨p, i⟩ := s
    by_cases hp : (p : ℕ) = q
    swap; · exact (ha ⟨p, i⟩ hp).symm
    subst hp
    have e : gf.repA _ (∑ j, a ⟨p, j⟩ • c.basisA p j) = β := by
      refine Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun w => ?_))
      exact (sum_representatives c p a (fun r hr => ha r fun h => hr (Fin.ext h)) x w).symm.trans
        (hβ x w).symm
    have hz : ∑ j, a ⟨p, j⟩ • c.basisA p j = 0 := by rw [← gf.classA_repA _ (∑ j, _), e, h0]
    exact (congrFun (basisA_combination_eq_zero c p _ hz) i).symm
  propagator := gf.propagator
  smooth_propagator := gf.isPropagator.1
  propagator_aPart := gf.isPropagator.2.1
  propagator_bPart := gf.isPropagator.2.2.1
  extDeriv_propagator x hx w := c.extDeriv_propagator x hx w
  propagator_sphere := gf.isPropagator.2.2.2.2

variable {ι : Type} (V : Interaction n P.M ι) (W : ResidualSpace P)

/-- The bilinear coefficient `Q` of `∫ ⟨b, da⟩` on two residual coordinates, a `z⁺` and a `z`:
`(-1) ^ ((1 - p) (d - p)) D s r` for `z⁺_r` before `z^s`, `p` the degree of `chi s`, and with
the Koszul sign in the other order. -/
def ResidualSpace.actionCoefficient [DecidableEq ι] :
    Bool × ι × W.Res → Bool × ι × W.Res → ℝ
  | (false, i, r), (true, j, s) => if i = j then
      (((1 - (W.deg s : ℤ)) * ((n : ℤ) + 1 - W.deg s)).negOnePow : ℤ) * W.differential s r
    else 0
  | (true, j, s), (false, i, r) => if i = j then
      koszulSign ℝ (1 - (W.deg s : ℤ)) ((W.deg r : ℤ) - 2) *
        ((((1 - (W.deg s : ℤ)) * ((n : ℤ) + 1 - W.deg s)).negOnePow : ℤ) * W.differential s r)
    else 0
  | _, _ => 0

/-- `(i/ħ) ∫_M ⟨b, da⟩` as a formal function of the variables of the state. -/
def ResidualSpace.residualAction [DecidableEq ι] :
    List (W.gaugeData.variables ι).Point → StateRing
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =>
      constantCoefficient (Complex.I *
        (((show ℝ from v) * (show ℝ from w) * W.actionCoefficient x y : ℝ) : ℂ)) (-1)
  | _ => 0

/-- The **Feynman series on a space of residual fields**, the state up to its constant factor
`T_M`: the exponential of the residual action `(i/ħ) ∫_M ⟨b, da⟩` times the sum over graphs with
the representatives and the propagator of the space, a formal variable counting the interaction
vertices. It is the exponential of the action on residual fields plus the sum over the connected
Feynman graphs (`FieldTheoryResults.BVBFV.ResidualSpace.state_eq_exp`). The connected graphs enter by
`(i/ħ) ∑ (-iħ) ^ loops(Γ) / |Aut Γ| ∫ ω_Γ`, a sum over their isomorphism classes, up to the sign of
the constants (`FieldTheoryResults.BVBFV.ResidualSpace.state_eq_exp_loops`). The states of a BF-like theory on
this space are exactly the multiples of this series by a torsion half-density:
`FieldTheoryResults.BVBFV.isState_iff`.

See more: cmr-perturbative-quantum-gauge p.49
See more: cmr-perturbative-quantum-gauge p.50
Convention: the full state without its torsion factor, which `IsNormalisedState` adds; the quadratic term is the value of the free action on residual fields, which is zero for cohomological ones. -/
def ResidualSpace.state [Fintype ι] [DecidableEq ι] :
    List (W.gaugeData.variables ι).Point → StateRing :=
  mul (exp W.residualAction) (feynmanState V W.gaugeData P.orientation P.boundaryOrientation)

end FieldTheoryResults.BVBFV
