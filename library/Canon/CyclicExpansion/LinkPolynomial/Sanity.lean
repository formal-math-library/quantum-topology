/-
Tests for the polynomial of a banded link.
-/
import Canon.CyclicExpansion.LinkPolynomial
import Canon.CyclicExpansion.Sanity
import Canon.Lemmas.CyclicExpansion.LinkPolynomial
import Canon.WRT.LinkTrace.Sanity
import Canon.Lemmas.Checks.CyclicExpansion.Witnesses.BandTwist
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.CyclicExpansion.RiemannSum

/-!
# Tests for `CyclicExpansion.IsLinkPolynomial`

* Examples in the 3-sphere: the great circle with its band of framing `0` has the polynomial
  `-A ^ 2 - A ^ (-2)`, and with the band of framing `1` the polynomial `A ^ 5 + A`, the Kauffman
  brackets of the framed unknots; the empty banded link has the polynomial `1` and no other.
* Examples in a surface times a circle, `S¹ × S²`: a circle fibre with its product band has the
  polynomial `0`; an unknot in a ball has the polynomial `-A ^ 2 - A ^ (-2)`, as in the 3-sphere;
  the empty banded link has the polynomial `1` and no other.
* Values: with the trivial colour on every component the polynomial is `1`; a component with the
  colour `0` gives the polynomial `0`.
* Non-examples: a banded link in a manifold that is not compact has no polynomial; `0` is not a
  polynomial of the empty banded link of the 3-sphere.
* Full twists in the bands multiply the polynomial by units of `ℤ[A, A⁻¹]`.
* The usual colour `2` on every component gives the traces `WRT.IsLinkTrace` of the banded link.
* The polynomial is unique, and is the value of `polynomial` at the traces; it is a topological
  invariant of the banded link.
* With the norm that the source prints, the largest coefficient, the traces have the expansion with
  the same polynomial and with no other.
* The oscillating part, by Proposition 1.4 (3) of the source: at the roots of unity `u e^{iπθ/p}`,
  `u ^ (2β) = 1`, the sums over `ℤ` tend to `∑_α u ^ α ∫ f_α(x) e^{2πiβθx} dx`, so the traces of
  a banded link with a polynomial converge at the standard roots `-e^{iπ/p}`; for the traces of
  `hatSeq` the polynomial is `0` and that limit is not: the exponent and the scale are pinned.
* Theorem 1.1 of the source: outside a finite set of limits the evaluations of the traces tend to
  those of the polynomial, at the rate `1/p`; the sums over `ℤ` are no part of the remainder.
-/

namespace CyclicExpansion

open scoped Manifold ContDiff
open Polynomial Filter Topology Metric

/-- The generator `A` of `ℚ[A]/(φ_{2p}(A))`, `p ≠ 0`, as a unit, with inverse `-A ^ (p - 1)`. -/
noncomputable def rootUnitRat (p : ℕ) (hp : p ≠ 0) : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root _) (-AdjoinRoot.root _ ^ (p - 1)) (by
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
      root_pow_eq_neg_one_rat p hp, neg_neg])

/-- A sequence whose values at the even `p = 2r ≥ 6` are those of a sequence with a cyclic
expansion has the polynomial of that sequence only. -/
theorem eq_of_forall_eq {tr x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P Q : LaurentPolynomial ℤ} (h : ∀ r : ℕ, 3 ≤ r → tr (2 * r) = x (2 * r))
    (hP : HasCyclicExpansionWith tr P) (hQ : HasCyclicExpansionWith x Q) : P = Q :=
  hP.eq_of_forall_eq hQ h

/-- Value.  With the trivial colour `1` on every component the polynomial is `1`: the trivial
colour removes the component. -/
theorem eq_one_of_isLinkPolynomial_one :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK (fun _ => 1) P → P = 1 := by
  intro M _ _ _ o k K TK P h
  obtain ⟨tr, htr, hP⟩ := h
  refine eq_of_forall_eq (x := fun _ => 1) (fun r hr => ?_) hP hasCyclicExpansionWith_one
  exact WRT.LinkTraceSanity.eq_one_of_isColouredLinkTrace_one _ _ r M o k K TK _
    (htr r hr (rootUnitRat (2 * r) (by omega)) rfl)

/-- Value.  A component with the colour `0`, which is outside the range of the source, gives the
polynomial `0`. -/
theorem eq_zero_of_isLinkPolynomial_zero :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (j : Fin k)
      (P : LaurentPolynomial ℤ), c j = 0 → IsLinkPolynomial o TK c P → P = 0 := by
  intro M _ _ _ o k K TK c j P hj h
  obtain ⟨tr, htr, hP⟩ := h
  have h0 : HasCyclicExpansionWith (fun p => (0 : AdjoinRoot (cyclotomic (2 * p) ℚ))) 0 :=
    hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => by rw [map_zero, map_zero]
  refine eq_of_forall_eq (x := fun _ => 0) (fun r hr => ?_) hP h0
  exact WRT.LinkTraceSanity.eq_zero_of_isColouredLinkTrace_zero _ _ r M o k K TK c j _ hj
    (htr r hr (rootUnitRat (2 * r) (by omega)) rfl)

/-- Property.  `κ j` full twists in the band of the `j`-th component, which has the colour `c j`,
multiply the polynomial by the unit `∏ j, μ_{c j - 1} ^ κ j` with `μ_n = (-1) ^ n A ^ (n (n + 2))`.
So a link without bands has a polynomial up to units. -/
theorem isLinkPolynomial_twist {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {k : ℕ} {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}
    (hTK : TK.PreservesOrientation o) {c : Fin k → ℕ} {P : LaurentPolynomial ℤ}
    (h : IsLinkPolynomial o TK c P) (κ : Fin k → ℤ) :
    IsLinkPolynomial o (TK.twist κ) c
      (((∏ j, WRT.twistFactor (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (c j - 1) ^ κ j :
        (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * P) :=
  Checks.CyclicExpansion.isLinkPolynomial_twist hTK h κ

/-- Example and value.  In the 3-sphere the empty banded link has the polynomial `1`, and no
other. -/
theorem isLinkPolynomial_sphere_fin_zero_iff :
    ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (TK : Knot.Tube K)
      (c : Fin 0 → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial (Manifold.sphereOrientation 3) TK c P ↔ P = 1 := by
  intro K TK c P
  constructor
  · intro h
    obtain ⟨tr, htr, hP⟩ := h
    refine eq_of_forall_eq (x := fun _ => 1) (fun r hr => ?_) hP hasCyclicExpansionWith_one
    exact (WRT.LinkTraceSanity.isColouredLinkTrace_sphere_fin_zero_iff _ _ r (by omega)
      (WRT.isRoot_cyclotomic_root r) K TK c _).mp (htr r hr (rootUnitRat (2 * r) (by omega)) rfl)
  · rintro rfl
    exact ⟨fun _ => 1, fun r hr A hA =>
      (WRT.LinkTraceSanity.isColouredLinkTrace_sphere_fin_zero_iff _ A r (by omega)
        (by rw [hA]; exact WRT.isRoot_cyclotomic_root r) K TK c _).mpr rfl,
      hasCyclicExpansionWith_one⟩

/-- Non-example.  The polynomial `0` is not a polynomial of the empty banded link of the
3-sphere. -/
theorem not_isLinkPolynomial_sphere_fin_zero_zero :
    ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (TK : Knot.Tube K)
      (c : Fin 0 → ℕ), ¬ IsLinkPolynomial (Manifold.sphereOrientation 3) TK c 0 := by
  intro K TK c h
  exact zero_ne_one ((isLinkPolynomial_sphere_fin_zero_iff K TK c 0).mp h)

/-- Example.  The great circle of the 3-sphere with its band of framing `0` and the usual colour
has the polynomial `-A ^ 2 - A ^ (-2)`, the Kauffman bracket of the unknot: the polynomial of a
link in a ball is its Kauffman bracket. -/
theorem isLinkPolynomial_greatCircle_zero :
    IsLinkPolynomial (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (fun _ => 2)
      (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))) := by
  refine ⟨_, fun r hr A hA => ?_, hasCyclicExpansionWith_loop⟩
  have h := WRT.LinkTraceSanity.isLinkTrace_greatCircle_zero _ A r (by omega)
    (by rw [hA]; exact WRT.isRoot_cyclotomic_root r)
  rw [coe_inv_sq_of_coe_eq_root (2 * r) (by omega) A hA, Units.val_pow_eq_pow_val, hA,
    ← neg_add'] at h
  exact h

/-- Example.  The great circle of the 3-sphere with its band of framing `1` and the usual colour
has the polynomial `A ^ 5 + A`: a positive full twist of the band multiplies the Kauffman bracket
`-A ^ 2 - A ^ (-2)` by `-A ^ 3`. -/
theorem isLinkPolynomial_greatCircle_one :
    IsLinkPolynomial (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 1) (fun _ => 2)
      (LaurentPolynomial.T 5 + LaurentPolynomial.T 1) := by
  refine ⟨fun p => AdjoinRoot.root _ ^ 5 + AdjoinRoot.root _,
    fun r hr A hA => ?_,
    hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => ?_⟩
  · have h := WRT.LinkTraceSanity.isLinkTrace_greatCircle _ A r (by omega)
      (by rw [hA]; exact WRT.isRoot_cyclotomic_root r) 1
    rw [zpow_one, WRT.coe_twistFactor_one, coe_inv_sq_of_coe_eq_root (2 * r) (by omega) A hA,
      Units.val_pow_eq_pow_val, hA] at h
    have hroot := root_pow_eq_neg_one_rat (2 * r) (by omega)
    have e : -AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ 3 *
        (-AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ 2 -
          AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ (2 * (2 * r) - 2)) =
        AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ 5 +
          AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) := by
      have h4 : AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ (2 * (2 * r) - 2) *
          AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ^ 2 = 1 := by
        rw [← pow_add, show 2 * (2 * r) - 2 + 2 = 2 * r * 2 by omega, pow_mul, hroot]
        norm_num
      linear_combination AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) * h4
    rw [e] at h
    exact h
  · have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
    rw [map_add, map_pow, hroot, map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
      zpow_one, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

/-- Example.  In `S¹ × S²`, the product of a closed surface and a circle as in the source, a
circle fibre with its product band and the usual colour has the polynomial `0`: for every oriented
3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is a knot of `M` with a tube
which `φ` carries to a product, the point with the circle coordinate `t` and the disc coordinate
`w` going to `(e^{it}, ψ w)`, and all of whose traces of the levels `p = 2r ≥ 6` vanish.  On the
Hopf link, with surgery of framing `0` on one component, the Kirby colour kills the strand of the
other component, which is the fibre. -/
theorem isLinkPolynomial_circle_prod_sphere_fibre :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
          IsLinkPolynomial o TK (fun _ => 2) 0 := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, ψ, hψ, htr⟩ := WRT.exists_isLinkTrace_circle_prod_sphere_fibre o φ
  have h0 : HasCyclicExpansionWith (fun p => (0 : AdjoinRoot (cyclotomic (2 * p) ℚ))) 0 :=
    hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => by rw [map_zero, map_zero]
  refine ⟨K, TK, ψ, hψ, ⟨fun p => 0, fun r hr A hA => ?_, h0⟩⟩
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  have hprim : IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
    rw [hA, show 4 * r = 2 * (2 * r) by ring]
    exact isPrimitiveRoot_root_rat (2 * r) (by omega)
  exact htr (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) A r hr hprim

/-- Example.  In `S¹ × S²` a link in a ball has its Kauffman bracket as polynomial, as in the
3-sphere: for every oriented 3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is
a banded knot of `M`, an unknot which `φ` carries into the open ball `(S¹ ∖ {1}) × (S² ∖ {v})`,
with the polynomial `-A ^ 2 - A ^ (-2)` for the usual colour. -/
theorem isLinkPolynomial_circle_prod_sphere_ball :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v) ∧
          IsLinkPolynomial o TK (fun _ => 2)
            (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))) := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, v, hball, htr⟩ := WRT.LinkTraceSanity.isLinkTrace_circle_prod_sphere_ball M o φ
  refine ⟨K, TK, v, hball,
    ⟨_, fun r hr A hA => ?_, hasCyclicExpansionWith_loop⟩⟩
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  have hprim : IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
    rw [hA, show 4 * r = 2 * (2 * r) by ring]
    exact isPrimitiveRoot_root_rat (2 * r) (by omega)
  have h := (htr (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) A r (by omega) hprim).2
  rw [coe_inv_sq_of_coe_eq_root (2 * r) (by omega) A hA, Units.val_pow_eq_pow_val, hA,
    ← neg_add'] at h
  exact h

/-- Example and value.  In `S¹ × S²` the empty banded link has the polynomial `1`, and no
other. -/
theorem isLinkPolynomial_circle_prod_sphere_fin_zero_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (_ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K) (c : Fin 0 → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK c P ↔ P = 1 := by
  intro M _ _ _ o φ K TK c P
  have key : ∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      ∀ t, WRT.IsColouredLinkTrace A r o TK c t ↔ t = 1 := by
    intro r hr A hA t
    have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
      ⟨cyclotomic.irreducible_rat (by omega)⟩
    have hprim : IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
      rw [hA, show 4 * r = 2 * (2 * r) by ring]
      exact isPrimitiveRoot_root_rat (2 * r) (by omega)
    exact WRT.LinkTraceSanity.isColouredLinkTrace_circle_prod_sphere_fin_zero_iff _ A r
      (by omega) hprim M o φ K TK c t
  constructor
  · intro h
    obtain ⟨tr, htr, hP⟩ := h
    refine eq_of_forall_eq (x := fun _ => 1) (fun r hr => ?_) hP hasCyclicExpansionWith_one
    exact (key r hr (rootUnitRat (2 * r) (by omega)) rfl _).mp
      (htr r hr (rootUnitRat (2 * r) (by omega)) rfl)
  · rintro rfl
    exact
      ⟨fun _ => 1, fun r hr A hA => (key r hr A hA _).mpr rfl,
        hasCyclicExpansionWith_one⟩

/-- The polynomial is unique: where the banded link has at most one trace at each level, it has
at most one polynomial. -/
theorem eq_of_isLinkPolynomial :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P Q : LaurentPolynomial ℤ),
      (∀ (r : ℕ) (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)
        (t t' : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)),
        WRT.IsColouredLinkTrace A r o TK c t → WRT.IsColouredLinkTrace A r o TK c t' → t = t') →
      IsLinkPolynomial o TK c P → IsLinkPolynomial o TK c Q → P = Q := by
  rintro M _ _ _ o k K TK c P Q huniq ⟨tr, htr, hP⟩ ⟨tr', htr', hQ⟩
  refine hP.eq_of_forall_eq hQ fun r hr => huniq r _ _ _
    (htr r hr (rootUnitRat (2 * r) (by omega)) rfl)
    (htr' r hr (rootUnitRat (2 * r) (by omega)) rfl)

/-- Link to `polynomial`.  A sequence of traces with a cyclic expansion has its `polynomial` as a
polynomial of the banded link. -/
theorem isLinkPolynomial_polynomial :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ)
      (tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)),
      (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
        WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) →
      HasCyclicExpansion tr → IsLinkPolynomial o TK c (polynomial tr) :=
  fun _ _ _ _ _ _ _ _ _ tr htr h =>
    h.hasCyclicExpansionWith_polynomial.isLinkPolynomial htr

/-- Non-example.  A banded link in a manifold that is not compact has no polynomial: it has no
traces. -/
theorem not_isLinkPolynomial_of_noncompactSpace :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [NoncompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      ¬ IsLinkPolynomial o TK c P := by
  rintro M _ _ _ _ o k K TK c P ⟨tr, htr, -⟩
  exact WRT.LinkTraceSanity.not_isColouredLinkTrace_of_noncompactSpace _ _ 3 M o k K TK c _
    (htr 3 le_rfl (rootUnitRat (2 * 3) (by omega)) rfl)

/-- Link.  With the usual colour `2` on every component the traces are those of the banded link
without colours, `WRT.IsLinkTrace`. -/
theorem isLinkPolynomial_two_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK (fun _ => 2) P ↔
        ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
          (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
            (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
            WRT.IsLinkTrace A r o TK (tr (2 * r))) ∧
          HasCyclicExpansionWith tr P :=
  fun _ _ _ _ _ _ _ _ _ => Iff.rfl

/-- Link to `HasCyclicExpansionWith`.  Where the traces are unique and have a cyclic expansion,
its polynomial is the polynomial of the banded link, and the only one. -/
theorem isLinkPolynomial_iff_eq_of_hasCyclicExpansionWith :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ)
      (tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) (P Q : LaurentPolynomial ℤ),
      (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ → ∀ t,
          WRT.IsColouredLinkTrace A r o TK c t ↔ t = tr (2 * r)) →
      HasCyclicExpansionWith tr Q → (IsLinkPolynomial o TK c P ↔ P = Q) := by
  intro M _ _ _ o k K TK c tr P Q htr hQ
  refine ⟨fun ⟨tr', htr', hP⟩ => eq_of_forall_eq (fun r hr => ?_) hP hQ, ?_⟩
  · exact (htr r hr (rootUnitRat (2 * r) (by omega)) rfl _).mp
      (htr' r hr (rootUnitRat (2 * r) (by omega)) rfl)
  · rintro rfl
    exact hQ.isLinkPolynomial fun r hr A hA => (htr r hr A hA _).mpr rfl

/-- The norm that the source prints, the largest coefficient, gives the same polynomial: with it
the traces of a banded link with the polynomial `P` have the expansion (1) with `P`, the
coefficients of the remainder being `O(1/p)`, and with no other Laurent polynomial. -/
theorem exists_forall_repr_abs_le_iff_eq :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK c P →
      ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) ∧
        ∀ Q : LaurentPolynomial ℤ,
          (∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (C : ℝ) (p₀ : ℕ), (∀ α, f α ∈ classC) ∧
            ∀ p : ℕ, p₀ ≤ p → Even p → ∃ e : Fin (p + 1) → ℝ,
              (∑ i, e i • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ) =
                toReal p (tr p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q -
                  cyclicSum p β f) ∧
              ∀ i, |e i| ≤ C / p) ↔ Q = P := by
  intro M _ _ _ o k K TK c P ⟨tr, htr, β, f, C, p₀, hf, hP⟩
  refine ⟨tr, htr, fun Q => ⟨fun ⟨γ, g, D, q₀, hg, hQ⟩ => ?_, ?_⟩⟩
  · refine laurent_eq_of_sInf_sub_finsum_le (fun p => toReal p (tr p)) rootUnit (fun _ => rfl)
      γ β g f (fun α => ⟨(hg α).1, (hg α).2.1⟩) (fun α => ⟨(hf α).1, (hf α).2.1⟩) (max D 0) C
      q₀ (max p₀ 1) (fun p hp hev => ?_) fun p hp hev => ?_
    · obtain ⟨e, he, hle⟩ := hQ p hp hev
      exact sInf_iSup_abs_le_of_forall _ e he (by positivity)
        fun i => (hle i).trans (by gcongr; exact le_max_left D 0)
    · have hp0 : p ≠ 0 := by
        have := le_of_max_le_right hp
        omega
      exact (sInf_iSup_abs_le_sInf_sum_abs _ (exists_repr p hp0 _)).trans
        (hP p (le_of_max_le_left hp) hev)
  · rintro rfl
    refine ⟨β, f, C + 1, max p₀ 1, hf, fun p hp hev => ?_⟩
    have hp0 : p ≠ 0 := by
      have := le_of_max_le_right hp
      omega
    obtain ⟨e, he, hlt⟩ := exists_repr_sum_abs_lt _
      (exists_repr p hp0 (toReal p (tr p) -
        LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q - cyclicSum p β f))
      (show (0 : ℝ) < 1 / p by positivity)
    refine ⟨e, he, fun i => ?_⟩
    have hsum := Finset.single_le_sum (f := fun j => |e j|) (fun j _ => abs_nonneg (e j))
      (Finset.mem_univ i)
    have hle : sInf _ ≤ C / (p : ℝ) := hP p (le_of_max_le_left hp) hev
    rw [add_div]
    linarith [hsum, hlt, hle]

/-- Property.  The polynomial is a topological invariant of the banded link, as Theorem 1.1 of the
source says: a diffeomorphism that preserves the orientations and carries one banded link onto
another, components and bands included, carries a polynomial of the first to one of the second. -/
theorem isLinkPolynomial_of_diffeomorph :
    ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) M)
      (o' : Manifold.Orientation (𝓡 3) N) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (K' : Knot.Link (𝓡 3) N k)
      (TK' : Knot.Tube K') (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      (∀ x, o.PreservesAt o' Φ x) →
      (∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1, Φ (TK j (s, w)) = TK' j (s, w)) →
      IsLinkPolynomial o TK c P → IsLinkPolynomial o' TK' c P := by
  rintro M N _ _ _ _ _ _ o o' Φ k K TK K' TK' c P hΦ hTK ⟨tr, htr, hP⟩
  refine ⟨tr, fun r hr A hA => ?_, hP⟩
  obtain ⟨h2, hroot, n, L, T, g, D, oD, lab, hlink, ⟨h, hh, hsm, hor⟩, hcarry, hrest⟩ :=
    htr r hr A hA
  refine ⟨h2, hroot, n, L, T, Φ ∘ g, D, oD, lab, hlink, ⟨Φ.symm.toHomeomorph.trans h,
    fun x hx => by simpa using hh x hx, Φ.contMDiff.comp_contMDiffOn hsm, fun x hx => ?_⟩,
    fun j s w hw => (congrArg Φ (hcarry j s w hw)).trans (hTK j s w hw), hrest⟩
  have hopen := (T.sublink (Fin.castAddEmb k)).isClosed_closedTube.isOpen_compl
  exact (hΦ (g x)).comp (hor x hx) (Φ.mdifferentiable (by simp) _)
    ((hsm.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp))

/-- Theorem 1.1 of the source.  The traces of a banded link with the polynomial `P` have a finite
set `Ω` of exceptional limits: for every `u` of modulus one outside it, their evaluations at the
primitive `2p`-th roots of unity `φ(A)` tend to `P(u)` as `p` grows along the even integers and
`φ(A)` tends to `u`. -/
theorem exists_forall_norm_algHom_trace_sub_lt :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK c P →
      ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) ∧
        ∃ Ω : Finset ℂ, ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → (u : ℂ) ∉ Ω → ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
            ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
              ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) - u‖ < δ →
                ‖φ (toReal p (tr p)) - LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P‖ < ε :=
  fun _ _ _ _ _ _ _ _ _ _ ⟨tr, htr, h⟩ => ⟨tr, htr, h.exists_forall_norm_algHom_sub_lt⟩

/-- The rate in Theorem 1.1: away from the `m`-th roots of unity, for some `m ≠ 0`, the
evaluations of the traces are within `O(1/p)` of those of the polynomial. -/
theorem exists_norm_algHom_trace_sub_le :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK c P →
      ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) ∧
        ∃ (m : ℕ) (C : ℝ) (p₀ : ℕ), m ≠ 0 ∧ ∀ p : ℕ, p₀ ≤ p → Even p →
          ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
            ‖1 - φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) ^ m‖ * ‖φ (toReal p (tr p)) -
              φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ ≤ C / p :=
  fun _ _ _ _ _ _ _ _ _ _ ⟨tr, htr, h⟩ => ⟨tr, htr, h.exists_norm_algHom_sub_le⟩

/-- The sums over `ℤ` are no part of the remainder.  A banded link whose traces at the levels
`p = 2r ≥ 6` are those of the oscillating sequence `hatSeq` of sums over `ℤ` has the polynomial
`0` and no other, although these traces are within `O(1/p)` of `P(A)` for no `P`. -/
theorem isLinkPolynomial_iff_of_hatSeq :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ → ∀ t,
          WRT.IsColouredLinkTrace A r o TK c t ↔ t = hatSeq (2 * r)) →
      (IsLinkPolynomial o TK c P ↔ P = 0) ∧
        ¬ ∃ (Q : LaurentPolynomial ℤ) (C : ℝ) (p₀ : ℕ), ∀ p : ℕ, p₀ ≤ p → Even p →
          coeffNorm p (toReal p (hatSeq p) -
            LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q) ≤ C / p :=
  fun M _ _ _ o k K TK c P htr =>
    ⟨isLinkPolynomial_iff_eq_of_hasCyclicExpansionWith M o k K TK c hatSeq P 0 htr
      hasCyclicExpansionWith_hatSeq, not_exists_coeffNorm_hatSeq_sub_le⟩

/-- **Proposition 1.4 (3) of the source.**  At the roots of unity `ζ = u e^{iπθ/p}`, with
`u ^ (2β) = 1`, the sums over `ℤ` tend to `∑_α u ^ α ∫ f_α(x) e^{2πiβθx} dx`. -/
theorem tendsto_algHom_cyclicSum {β : ℕ} (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α)) {u : ℂ} (hu : u ^ (2 * β) = 1)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) =
          u * Complex.exp (Real.pi * θ / p * Complex.I) →
        ‖φ (cyclicSum p β f) - ∑ α : Fin (2 * β), u ^ (α : ℕ) *
          ∫ x : ℝ, (f α x : ℂ) * Complex.exp (2 * Real.pi * β * θ * x * Complex.I)‖ < ε := by
  set g : Fin (2 * β) → ℝ → ℂ := fun α x =>
    (f α x : ℂ) * Complex.exp (2 * Real.pi * β * θ * x * Complex.I) with hg
  have hlim : Tendsto (fun p : ℕ => ∑ α : Fin (2 * β),
      u ^ (α : ℕ) * Complex.exp (Real.pi * θ / p * Complex.I) ^ (α : ℕ) *
        ((1 / (p : ℝ)) • ∑ᶠ n : ℤ, g α (n / p))) atTop
      (𝓝 (∑ α : Fin (2 * β), u ^ (α : ℕ) * ∫ x, g α x)) := by
    refine tendsto_finsetSum _ fun α _ => ?_
    have hgc : Continuous (g α) :=
      (Complex.continuous_ofReal.comp (hf α).1).mul (Continuous.cexp (by fun_prop))
    have hgs : HasCompactSupport (g α) :=
      ((hf α).2.comp_left Complex.ofReal_zero).mul_right
    have he : Tendsto (fun p : ℕ => Complex.exp (Real.pi * θ / p * Complex.I)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun p : ℕ => (Real.pi : ℂ) * θ / p * Complex.I) atTop (𝓝 0) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat ((Real.pi : ℂ) * θ)).mul_const Complex.I
      simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp h0
    simpa using ((tendsto_const_nhds (x := u ^ (α : ℕ))).mul (he.pow (α : ℕ))).mul
      (tendsto_smul_finsum_div hgc hgs)
  obtain ⟨p₁, hp₁⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨max p₁ 1, fun p hp φ hφ => ?_⟩
  have hp0 : p ≠ 0 := by omega
  refine lt_of_eq_of_lt ?_ (hp₁ p (le_of_max_le_left hp))
  rw [dist_eq_norm, cyclicSum,
    algHom_smul_sum_finsum_zpow p hp0 φ (rootUnit p) rfl (2 * β) (fun α : Fin (2 * β) => (α : ℕ))
      f hf, hφ]
  rw [Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_smul_comm, mul_finsum' _ _ (finite_support_smul_of_hasCompactSupport
    (M := ℂ) (hf α).1 (hf α).2 p hp0
    (fun n : ℤ => Complex.exp (2 * Real.pi * β * θ * ((n / p : ℝ)) * Complex.I)) |>.subset ?_)]
  · congr 1
    refine finsum_congr fun n => ?_
    have hu0 : u ≠ 0 := fun h => by
      have hα := α.2
      rw [h, zero_pow (by omega)] at hu
      exact zero_ne_one hu
    simp only [hg, Complex.real_smul]
    rw [zpow_add₀ (mul_ne_zero hu0 (Complex.exp_ne_zero _)), zpow_natCast, zpow_mul, mul_pow]
    have h1 : (u * Complex.exp (Real.pi * θ / p * Complex.I)) ^ (2 * (β : ℤ)) =
        Complex.exp (2 * Real.pi * β * θ / p * Complex.I) := by
      rw [show (2 * (β : ℤ)) = ((2 * β : ℕ) : ℤ) by push_cast; ring, zpow_natCast, mul_pow, hu,
        one_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, ← Complex.exp_int_mul]
    push_cast
    ring_nf
  · intro n hn
    simpa [hg, Complex.real_smul] using hn

/-- The traces at the standard roots of unity `-e^{iπ/p}` of a banded link with a polynomial
converge, as in the Witten asymptotic conjecture, proved in the source: to
`P(-1) + ∑_α (-1) ^ α ∫ f_α(x) e^{2πiβx} dx`. -/
theorem exists_tendsto_algHom_trace_standard :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (P : LaurentPolynomial ℤ),
      IsLinkPolynomial o TK c P →
      ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) ∧
        ∃ ℓ : ℂ, ∀ ε : ℝ, 0 < ε → ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
          ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
            φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) = -Complex.exp (Real.pi / p * Complex.I) →
              ‖φ (toReal p (tr p)) - ℓ‖ < ε := by
  rintro M _ _ _ o k K TK c P ⟨tr, htr, β, f, C, p₀, hf, hC⟩
  refine ⟨tr, htr, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂˣ) P +
    ∑ α : Fin (2 * β), (-1 : ℂ) ^ (α : ℕ) *
      ∫ x : ℝ, (f α x : ℂ) * Complex.exp (2 * Real.pi * β * (1 : ℝ) * x * Complex.I),
    fun ε hε => ?_⟩
  obtain ⟨p₁, hp₁⟩ := tendsto_algHom_cyclicSum f (fun α => ⟨(hf α).1, (hf α).2.1⟩)
    (u := -1) (by rw [pow_mul]; norm_num) 1 (ε := ε / 3) (by linarith)
  have hP : Tendsto (fun p : ℕ => ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) *
      (-Complex.exp (Real.pi / p * Complex.I)) ^ e) atTop
      (𝓝 (∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * (-1 : ℂ) ^ e)) := by
    refine tendsto_finsetSum _ fun e _ => ?_
    have h0 : Tendsto (fun p : ℕ => (Real.pi : ℂ) / p * Complex.I) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.pi : ℂ)).mul_const Complex.I
    have h1 : Tendsto (fun p : ℕ => -Complex.exp (Real.pi / p * Complex.I)) atTop (𝓝 (-1)) := by
      simpa using ((Complex.continuous_exp.tendsto 0).comp h0).neg
    exact tendsto_const_nhds.mul
      ((continuousAt_zpow₀ (-1 : ℂ) e (Or.inl (by norm_num))).tendsto.comp h1)
  obtain ⟨p₂, hp₂⟩ := Metric.tendsto_atTop.1 hP (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * |C| / ε)
  refine ⟨max (max p₀ p₁) (max p₂ (N + 1)), fun p hp hev φ hφ => ?_⟩
  have hp0 : p ≠ 0 := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have e1 := hp₁ p (by omega) φ (by rw [hφ]; push_cast; ring_nf)
  have e2 := hp₂ p (by omega)
  have e3 := (norm_algHom_le_sInf_sum_abs p hp0 φ _).trans (hC p (by omega) hev)
  have hCp : C / p < ε / 3 := by
    have hNp : (N : ℝ) < p := by exact_mod_cast (by omega : N < p)
    have h1 := (div_lt_iff₀ hε).1 (hN.trans hNp)
    rw [div_lt_iff₀ hpR]
    nlinarith [le_abs_self C]
  rw [map_sub, map_sub, algHom_laurent_eval₂,
    show φ (rootUnit p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = -Complex.exp (Real.pi / p * Complex.I)
      from hφ] at e3
  rw [dist_eq_norm] at e2
  have heval : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂˣ) P =
      ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * (-1 : ℂ) ^ e := by
    rw [laurent_eval₂_eq_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
  rw [heval]
  calc ‖φ (toReal p (tr p)) - _‖
      = ‖(φ (toReal p (tr p)) - ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) *
          (-Complex.exp (Real.pi / p * Complex.I)) ^ e - φ (cyclicSum p β f)) +
        ((∑ e ∈ P.coeff.support, (P.coeff e : ℂ) *
          (-Complex.exp (Real.pi / p * Complex.I)) ^ e) -
          ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * (-1 : ℂ) ^ e) +
        (φ (cyclicSum p β f) - ∑ α : Fin (2 * β), (-1 : ℂ) ^ (α : ℕ) *
          ∫ x : ℝ, (f α x : ℂ) * Complex.exp (2 * Real.pi * β * (1 : ℝ) * x * Complex.I))‖ := by
        congr 1; ring
    _ ≤ _ + _ + _ := norm_add₃_le
    _ < ε := by linarith

/-- A non-zero oscillating part.  A banded link whose traces are those of `hatSeq` has the
polynomial `0`, yet at the standard roots of unity its traces tend to
`∫ hat(x) e^{2πix} dx`, whose real part is at least `1/64`: the exponent `2βn` and the scale `1/p`
of the sums over `ℤ` are those of the source. -/
theorem tendsto_algHom_trace_of_hatSeq :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ),
      (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ → ∀ t,
          WRT.IsColouredLinkTrace A r o TK c t ↔ t = hatSeq (2 * r)) →
      IsLinkPolynomial o TK c 0 ∧
        1 / 64 ≤ (∫ x : ℝ, ((max 0 (1 - |8 * x|) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * x * Complex.I)).re ∧
        ∀ ε : ℝ, 0 < ε → ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p →
          ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
            φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) = -Complex.exp (Real.pi / p * Complex.I) →
              ‖φ (toReal p (hatSeq p)) - ∫ x : ℝ, ((max 0 (1 - |8 * x|) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * x * Complex.I)‖ < ε := by
  intro M _ _ _ o k K TK c htr
  refine ⟨((isLinkPolynomial_iff_of_hatSeq M o k K TK c 0 htr).1).2 rfl, ?_, fun ε hε => ?_⟩
  · set g : ℝ → ℂ := fun x => ((max 0 (1 - |8 * x|) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * x * Complex.I) with hg
    have hh := (ite_narrowHat_mem_classC ⟨0, by norm_num⟩)
    have hgc : Continuous g := by fun_prop
    have hgs : HasCompactSupport g := by
      have h2 : HasCompactSupport fun x : ℝ => max (0 : ℝ) (1 - |8 * x|) := by
        simpa using hh.2.1
      exact (h2.comp_left Complex.ofReal_zero).mul_right
    refine ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp
      (tendsto_smul_finsum_div hgc hgs)) (eventually_atTop.2 ⟨1, fun p hp => ?_⟩)
    refine (one_div_le_re_finsum_smul_exp (f := fun t => max 0 (1 - |8 * t|))
      (fun t => le_max_left _ _) (fun t ht => max_eq_left ?_) (fun t h0 h1 => le_max_of_le_right ?_)
      p (by omega)).trans_eq ?_
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [Function.comp_apply, Complex.real_smul]
      congr 2
      refine finsum_congr fun n => ?_
      rw [← Complex.exp_int_mul]
      congr 2
      push_cast
      field_simp
  · obtain ⟨p₁, hp₁⟩ := tendsto_algHom_cyclicSum (β := 1)
      (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0)
      (fun α => ⟨(ite_narrowHat_mem_classC α).1, (ite_narrowHat_mem_classC α).2.1⟩)
      (u := -1) (by norm_num) 1 hε
    refine ⟨max p₁ 1, fun p hp φ hφ => ?_⟩
    have h := hp₁ p (le_of_max_le_left hp) φ (by rw [hφ]; push_cast; ring_nf)
    rw [toReal_hatSeq p (by omega)]
    refine lt_of_eq_of_lt ?_ h
    congr 2
    rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 * 1))
      (fun b _ hb => by
        have hb0 : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [hb0])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp

end CyclicExpansion
