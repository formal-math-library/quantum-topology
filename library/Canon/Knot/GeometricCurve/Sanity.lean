/-
Tests of geometric curves of knots.
-/
import Canon.Knot.GeometricCurve
import Canon.Knot.PeripheralPair.Sanity
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Family
import Canon.Lemmas.Knot.CuspLimit
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume

/-!
# Geometric curves

The figure-eight knot has the elliptic curve `w² = (x² + x + 1) (x² - 3 x + 1)`, whose pairs lie on
the factor of its A-polynomial other than `l - 1`.  The surface of the pairs of `l` and `m` itself,
of genus `3`, covers it twice and is not one.  The great circle of the 3-sphere has none, and nor
has a torus knot, whose group is not that of a hyperbolic manifold.  No geometric curve is a proper
open part of another.  At the complete structure the functions give the shape of the cusp, which is
not real.
-/

noncomputable section

open Filter Set Matrix Topology
open scoped Manifold OnePoint MatrixGroups

namespace Knot.GeometricCurveSanity

open SphereTube (greatCircle)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- At the complete structure `x = 1` and `l = -1`. -/
theorem apply_complete {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {x l : X → ℂ} {c : X} (h : IsGeometricCurve K x l c) : x c = 1 ∧ l c = -1 := by
  obtain ⟨y, μ, ℓ, ρ, -, -, -, -, hℓ, hev⟩ := h.deforms_faithful
  exact ⟨h.map_point, hev.self_of_nhds.2.2.1.symm.trans hℓ⟩

/-- **The shape of the cusp**: at the complete structure the quotient of `l + 1` by `x - 1` has a
limit, which is not real. -/
theorem exists_tendsto_im_ne_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x l : X → ℂ} {c : X}
    (h : IsGeometricCurve K x l c) :
    ∃ τ : ℂ, τ.im ≠ 0 ∧ Tendsto (fun p => (l p + 1) / (x p - 1)) (𝓝[≠] c) (𝓝 τ) := by
  obtain ⟨y, μ, ℓ, ρ, hp, hρ, hd, hμ, hℓ, hev⟩ := h.deforms_faithful
  exact hp.exists_tendsto_im_ne_zero (fun γ => (hρ γ).self_of_nhds) hd hμ hℓ hev h.nonconstant

/-- The functions have no removable singularities: the value at a point is given by the others. -/
theorem eq_of_forall_ne {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {x x' l : X → ℂ} {c q : X} (h : IsGeometricCurve K x l c) (h' : IsGeometricCurve K x' l c)
    (hq : ∀ p, p ≠ q → x p = x' p) : x q = x' q := by
  set e := chartAt ℂ q
  have key := ((h.meromorphic q).1.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (h'.meromorphic q).1).1 ?_
  · simpa [e] using key.self_of_nhds
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_target.mem_nhds (mem_chart_target ℂ q))] with z hz ht
    refine hq _ fun h0 => hz ?_
    rw [← e.right_inv ht, h0]
    rfl

/-- The great circle has no geometric curve: its longitude is trivial. -/
theorem not_isGeometricCurve_greatCircle (x l : X → ℂ) (c : X) :
    ¬IsGeometricCurve greatCircle x l c := fun h => by
  obtain ⟨y, μ, ℓ, ρ, hp, -, -, -, hℓ, -⟩ := h.deforms_faithful
  rw [((SphereTube.isPeripheralPair_greatCircle_iff μ ℓ).1 hp).2, map_one] at hℓ
  norm_num at hℓ

/-- What commutes with a matrix `a (1 + t E₀₁)`, where `a t ≠ 0`, is of the same form. -/
theorem eq_of_commute {A B : SL(2, ℂ)} (hA : A 1 0 = 0 ∧ A 0 0 = A 1 1) (h0 : A 0 1 ≠ 0)
    (h : Commute A B) : B 1 0 = 0 ∧ B 0 0 = B 1 1 := by
  have e : (A : Matrix (Fin 2) (Fin 2) ℂ) * B = B * A := congrArg Subtype.val h.eq
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2] at e00 e01
  exact ⟨(mul_eq_zero.1 (by linear_combination e00 : A 0 1 * B 1 0 = 0)).resolve_left h0,
    sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination -e01 :
      A 0 1 * (B 0 0 - B 1 1) = 0)).resolve_left h0)⟩

/-- A group that is faithful in `PSL(2, ℂ)`, with a parabolic element and with a centre, is
commutative. -/
theorem mul_comm_of_center {G : Type*} [Group G] {ρ : G →* SL(2, ℂ)}
    (hρ : Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ)) {μ z : G}
    (hμ : ρ μ 1 0 = 0) (hμ' : ρ μ 0 0 = -1) (hz1 : z ≠ 1) (hz : ∀ g, g * z = z * g) (a b : G) :
    a * b = b * a := by
  have key : ∀ g, g ≠ 1 → ρ g 1 0 = 0 ∧ ρ g 0 0 = ρ g 1 1 → ρ g 0 1 ≠ 0 := by
    intro g hg h0 h1
    have hc : ρ g ∈ Subgroup.center SL(2, ℂ) := Subgroup.mem_center_iff.2 fun B => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2, h1, mul_comm]
    exact hg (hρ (((QuotientGroup.eq_one_iff _).2 hc).trans (map_one _).symm))
  have h1 : μ ≠ 1 := by
    rintro rfl
    rw [map_one] at hμ'
    norm_num at hμ'
  have hd := (ρ μ).det_coe
  rw [Matrix.det_fin_two, hμ', hμ, mul_zero, sub_zero] at hd
  have h2 : ρ μ 1 0 = 0 ∧ ρ μ 0 0 = ρ μ 1 1 := ⟨hμ, by linear_combination hμ' + hd⟩
  have hz' := eq_of_commute h2 (key μ h1 h2) (Commute.map (hz μ) ρ)
  have hall (g) := eq_of_commute hz' (key z hz1 hz') (Commute.map (hz g).symm ρ)
  refine hρ (congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))
    (?_ : ρ (a * b) = ρ (b * a)))
  rw [map_mul, map_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hall a).1, (hall a).2, (hall b).1, (hall b).2,
      mul_comm, add_comm]

/-- A torus knot has no geometric curve: its group has a centre, so that it is not the group of a
hyperbolic manifold of finite volume. -/
theorem not_isGeometricCurve_torusKnot (p q : ℤ) (hpq : Int.gcd p q = 1) (x l : X → ℂ) (c : X) :
    ¬IsGeometricCurve (torusKnot p q hpq) x l c := fun h => by
  obtain ⟨y, μ, ℓ, ρ, hp, -, ⟨hf, -⟩, hμ, hℓ, hev⟩ := h.deforms_faithful
  obtain ⟨e⟩ := nonempty_mulEquiv_fundamentalGroup_complement_torusKnot p q hpq y
  obtain ⟨z, hz1, hz⟩ := PresentedGroup.exists_ne_one_forall_mul_comm_zpowRelator p q hpq
  have hc := mul_comm_of_center hf hev.self_of_nhds.2.1 hμ (z := e.symm z)
    (fun h0 => hz1 ((e.symm_apply_eq.1 h0).trans (map_one e))) fun g => e.injective
      ((map_mul _ _ _).trans ((congrArg _ (e.apply_symm_apply z)).trans ((hz _).trans
        ((congrArg (· * e g) (e.apply_symm_apply z).symm).trans (map_mul _ _ _).symm))))
  have h1 : ℓ ∈ commutator (FundamentalGroup (torusKnot p q hpq).complement y) := by
    rw [← Abelianization.ker_of]
    exact hp.abelianization_of_eq_one
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer.2 fun a _ =>
    Subgroup.mem_centralizer_iff.2 fun b _ => hc b a, Subgroup.mem_bot] at h1
  rw [h1, map_one] at hℓ
  norm_num at hℓ

open FurtherTheory.FigureEightCurve in
/-- The pairs lie on `x² + ℓ (-1 + x + 2 x² + x³ - x⁴) + ℓ² x² = 0`, the factor other than
`ℓ - 1` of the A-polynomial, for `x = m²`. -/
theorem aPolynomial_figureEight {p : Surface} (hp : proj p ≠ ∞) (h0 : meridianSq p ≠ 0) :
    meridianSq p ^ 2 + FurtherTheory.FigureEightCurve.longitude p *
      (-1 + meridianSq p + 2 * meridianSq p ^ 2 + meridianSq p ^ 3 - meridianSq p ^ 4) +
        FurtherTheory.FigureEightCurve.longitude p ^ 2 * meridianSq p ^ 2 = 0 :=
  aPolynomial_eq_zero hp h0

open FurtherTheory.FigureEightCurve in
/-- The figure-eight knot has a geometric curve: the elliptic curve
`w² = (x² + x + 1) (x² - 3 x + 1)`, at the point `(1, i √3)`. -/
theorem isGeometricCurve_figureEight :
    IsGeometricCurve figureEight.toSphere meridianSq FurtherTheory.FigureEightCurve.longitude
      complete where
  surface := { toIsManifold := isManifold, toT2Space := inferInstance }
  compact := inferInstance
  connected := inferInstance
  meromorphic p := ⟨meromorphicNFAt_meridianSq p, meromorphicNFAt_longitude p⟩
  injOn := exists_finite_injOn
  aPolynomial := exists_aPolynomial
  nonconstant := eventually_meridianSq_ne
  deforms_faithful := exists_family

open FurtherTheory.FigureEightCurve in
/-- There the longitude has the eigenvalue `-1`. -/
theorem longitude_figureEight : FurtherTheory.FigureEightCurve.longitude complete = -1 :=
  longitude_complete

open FigureEightSurface in
/-- The surface of the pairs of `l` and `m` of the figure-eight knot, of genus `3`, covers its
geometric curve twice and is not one. -/
theorem not_isGeometricCurve_cover :
    ¬IsGeometricCurve figureEight.toSphere (fun p : FigureEightSurface.Surface => meridian p ^ 2)
      FigureEightSurface.longitude FigureEightSurface.complete := fun h => by
  obtain ⟨s, hs, hi⟩ := h.injOn
  choose w hw using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (k := ℂ) (poly (n + 1)) two_pos
  have hw' : ∀ n, w n ^ 2 = poly (-(n + 1)) := fun n => by rw [hw, poly, poly]; ring
  set a : ℕ → FigureEightSurface.Surface := fun n => point ((n : ℂ) + 1, w n) (hw n)
  set b : ℕ → FigureEightSurface.Surface := fun n => point (-((n : ℂ) + 1), w n) (hw' n)
  have hcoord : ∀ n, (affine (a n)).1 = n + 1 ∧ (affine (b n)).1 = -(n + 1) := fun n => by
    simp [a, b]
  have ha : Function.Injective a := fun m n h => by
    have h1 := (hcoord m).1
    rw [h, (hcoord n).1] at h1
    exact_mod_cast (add_right_cancel h1).symm
  have hb : Function.Injective b := fun m n h => by
    have h1 := (hcoord m).2
    rw [h, (hcoord n).2] at h1
    exact_mod_cast (add_right_cancel (neg_injective h1)).symm
  obtain ⟨n, hn⟩ := ((hs.preimage ha.injOn).union (hs.preimage hb.injOn)).infinite_compl.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hn
  have h1 : a n = b n := hi hn.1 hn.2 (Prod.ext ?_ ?_)
  · have h2 := (hcoord n).1
    rw [h1, (hcoord n).2, neg_eq_iff_add_eq_zero, ← two_mul] at h2
    exact (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero n)) h2
  · simp only [a, b, FigureEightSurface.longitude_point, longitudeValue, longitudePoly]
    ring
  · simp only [a, b, meridian_point]
    ring

/-- A curve is a whole component: none is a proper open part of another. -/
theorem surjective_of_isOpenEmbedding {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x l : X → ℂ} {c : X}
    {f : Y → X} {c' : Y} (hf : IsOpenEmbedding f) (h : IsGeometricCurve K x l c)
    (h' : IsGeometricCurve K (x ∘ f) (l ∘ f) c') : Function.Surjective f := by
  have := h.surface.toT2Space
  have := h.connected
  have := h'.compact
  have := h'.connected
  exact range_eq_univ.1 (IsClopen.eq_univ
    ⟨(isCompact_range hf.continuous).isClosed, hf.isOpen_range⟩ (range_nonempty f))

/-- A plane is not one: the curve is compact. -/
theorem not_isGeometricCurve_plane
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x l : ℂ → ℂ) (c : ℂ) :
    ¬IsGeometricCurve K x l c := fun h =>
  not_compactSpace_iff.2 inferInstance h.compact

open FurtherTheory.FigureEightCurve in
/-- Without one of its points the curve of the figure-eight knot is none: the curve is compact, so
it has its ideal points. -/
theorem not_isGeometricCurve_punctured {q : Surface} (hq : complete ≠ q) :
    ¬IsGeometricCurve (X := (⟨{q}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens Surface))
      figureEight.toSphere (fun p => meridianSq p)
      (fun p => FurtherTheory.FigureEightCurve.longitude p) ⟨complete, hq⟩ := fun h => by
  have hc : IsClosed ({q}ᶜ : Set Surface) := (isCompact_iff_compactSpace.2 h.compact).isClosed
  rcases isClopen_iff.1 ⟨hc, isOpen_compl_singleton⟩ with h0 | h1
  · exact notMem_empty complete (h0 ▸ hq)
  · exact (h1 ▸ mem_univ q : q ∈ ({q}ᶜ : Set Surface)) rfl

open FurtherTheory.FigureEightCurve in
attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace in
/-- The sphere `l = 1`, with the coordinate `x`, on which the A-polynomial vanishes too, is no part
of the curve: the curve is connected. -/
theorem not_isGeometricCurve_sum :
    ¬IsGeometricCurve figureEight.toSphere
      (Sum.elim meridianSq TopologicalRecursion.SphereCurve.coord)
      (Sum.elim FurtherTheory.FigureEightCurve.longitude fun _ => 1) (Sum.inl complete) := by
  intro h
  have := h.connected
  rcases isClopen_iff.1 (isClopen_range_inl (X := Surface) (Y := OnePoint ℂ)) with h0 | h1
  · exact notMem_empty _ (h0 ▸ mem_range_self complete)
  · obtain ⟨p, hp⟩ := h1 ▸ mem_univ (Sum.inr ∞ : Surface ⊕ OnePoint ℂ)
    cases hp

end Knot.GeometricCurveSanity

end
