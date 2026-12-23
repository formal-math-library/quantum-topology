/-
Tests for projective varieties as complex algebraic varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.ComplexVariety.Sanity
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective
import Canon.Lemmas.Supplements.ComplexVariety.HomogeneousZeros
import Canon.Lemmas.Supplements.ComplexVariety.PlaneInclusion
import Canon.Lemmas.Supplements.ComplexVariety.TwoPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PuncturedLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.CoordinateRatio
import Canon.Lemmas.FurtherNotions.WeightFiltration.ProjectiveIrreducible
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Liouville

/-!
# Tests for projective varieties as complex algebraic varieties

* On a closed subset of a projective space the regular functions are locally the quotients of two
  homogeneous polynomials of the same degree in the homogeneous coordinates, and the Zariski closed
  sets are the sets of zeros of finitely many homogeneous polynomials.
* The Zariski closed sets are the Zariski closed sets of pairs of subspaces, and the regular maps
  to a projective variety are the morphisms of closed sets of pairs of subspaces.  Those between
  projective varieties are proper for the classical topology.
* The fibres of a regular map of a projective variety are Zariski closed, with the points over
  infinity.  The projective line has a regular map to the one-point compactification of the
  punctured line, bijective over it and with the two ends over infinity.
* The quotient of two Plücker coordinates is regular where its denominator is not zero.
* On two disjoint closed sets a function that is constant on each is regular.
* The functions that are regular everywhere on a projective space are constant.
* The quotient of two homogeneous coordinates is regular exactly where its denominator is not zero,
  and its complex conjugate is not regular there.
* On the cuspidal cubic `y² z = x³` the function `y / x` is continuous at the cusp and not regular.
* Every projective variety is isomorphic to the set of zeros of finitely many homogeneous
  polynomials in a projective space.
* The regular functions of a closed subvariety are locally the restrictions of regular functions.
* On a conic with its tangent a function that is regular on both curves need not be regular where
  they touch.
* Projective spaces are irreducible, and the union of two coordinate hyperplanes is not.
* The plane without the origin is the projective plane without a line and a point, with the same
  regular functions; it is neither affine nor projective.
* The nested punctual Hilbert scheme `C^{[1 ≤ 2]}` of a singular germ is a projective line.
-/

namespace FurtherNotions.ProjectiveSanity

open ComplexVariety (Points collapse hyperplanes inclusion puncturedLine)
open ComplexVarietySanity (continuousAt_of_isRegularAt exists_isRegularAt_ne)
open FurtherTheory Filter Module Module.Grassmannian MvPolynomial Set Topology WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {n : ℕ} {Z : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}

/-- On a closed subset of a projective space a function is regular at a point when near the point it
is the quotient of two homogeneous polynomials of the same degree in the homogeneous coordinates. -/
theorem isRegularAt_iff_isHomogeneous (hZ : IsZariskiClosedPair Z) (z : Z → ℂ) (x : Z) :
    (ComplexVariety.ofPair hZ).IsRegularAt z x ↔
      ∃ (d : ℕ) (P Q : MvPolynomial (Fin n) ℂ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
        x.1 ∉ hypersurface Q ∧ ∀ (y : Z) φ, y.1 ∉ hypersurface Q → y.1.1.IsCoframe φ →
          z y = eval (homogeneousCoord φ) P / eval (homogeneousCoord φ) Q := by
  rw [isRegularAt_ofPair, Supplements.isRegularAt_iff_isHomogeneous]

/-- Near a point a regular function is a differentiable function of the homogeneous coordinates. -/
theorem exists_differentiableAt (hZ : IsZariskiClosedPair Z) {z : Z → ℂ} {x : Z}
    (h : (ComplexVariety.ofPair hZ).IsRegularAt z x) {φ} (hφ : x.1.1.IsCoframe φ) :
    ∃ G : (Fin n → ℂ) → ℂ, DifferentiableAt ℂ G (homogeneousCoord φ) ∧
      ∀ᶠ v in 𝓝 (homogeneousCoord φ), ∀ (y : Z) ψ, y.1.1.IsCoframe ψ → homogeneousCoord ψ = v →
        z y = G v := by
  obtain ⟨d, P, Q, -, hQ, hx, hz⟩ := (isRegularAt_iff_isHomogeneous hZ z x).1 h
  have hR (R : MvPolynomial (Fin n) ℂ) (v) : AnalyticAt ℂ (fun v => eval v R) v :=
    AnalyticOnNhd.eval_mvPolynomial R v trivial
  have hQx : eval (homogeneousCoord φ) Q ≠ 0 := fun h0 => hx ((mem_hypersurface_iff hQ hφ).2 h0)
  refine ⟨fun v => eval v P / eval v Q, ((hR P _).fun_div (hR Q _) hQx).differentiableAt, ?_⟩
  filter_upwards [(hR Q _).continuousAt.eventually_ne hQx]
  rintro _ hv y ψ hψ rfl
  exact hz y ψ (fun h0 => hv ((mem_hypersurface_iff hQ hψ).1 h0)) hψ

/-! ## Sets of pairs of subspaces -/

section Pairs

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
  [Module ℂ V'] [FiniteDimensional ℂ V'] {a b a' b' : ℕ}
  {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {T T' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}

/-- The Zariski closed subsets of a projective variety are the Zariski closed sets of pairs of
subspaces. -/
theorem isOpen_ofPair_iff (hS : IsZariskiClosedPair S) {A : Set S} :
    IsOpen[(ComplexVariety.ofPair hS).regular.1] A ↔
      IsZariskiClosedPair (Subtype.val '' Aᶜ) := by
  constructor
  · rintro ⟨A', hA', rfl⟩
    convert isZariskiClosedPair_inter hS hA' using 1
    ext W
    simp
  · intro hA
    refine ⟨(Subtype.val '' Aᶜ)ᶜ, ?_, by ext; simp⟩
    show IsZariskiClosedPair (Subtype.val '' Aᶜ)ᶜᶜ
    rwa [compl_compl]

/-- The regular maps to a projective variety, as a complex variety, are the morphisms of closed sets
of pairs of subspaces. -/
theorem isRegularMap_ofPair_iff (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T)
    (ε : S → T) : (ComplexVariety.ofPair hS).IsRegularMap (.ofPair hT)
      (fun s => (ε s : OnePoint T)) ↔ IsRegularPairMap S T ε :=
  (WeightFiltration.isRegularMap_ofPair_iff hS).trans isRegularOver_coe_iff

/-- The regular maps of projective varieties are proper for the classical topology. -/
theorem isProperMap_of_isRegularMap {m m' : ℕ}
    {S : Set (Grassmannian ℂ (Fin m → ℂ) a × Grassmannian ℂ (Fin m → ℂ) b)}
    {T : Set (Grassmannian ℂ (Fin m' → ℂ) a' × Grassmannian ℂ (Fin m' → ℂ) b')}
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) {ε : S → T}
    (hε : (ComplexVariety.ofPair hS).IsRegularMap (.ofPair hT) fun s => (ε s : OnePoint T)) :
    IsProperMap ε :=
  have := hS.compactSpace
  have := t2Space_pairs T
  (continuous_of_isRegularPairMap ((isRegularMap_ofPair_iff hS hT ε).1 hε)).isProperMap

/-- For a regular map of a projective variety, the points over a given point of `X` and over
infinity form a Zariski closed set. -/
theorem isZariskiClosedPair_fibre {M : Type} [TopologicalSpace M] (X : ComplexVariety M)
    (hS : IsZariskiClosedPair S) {ε : S → OnePoint M}
    (hε : (ComplexVariety.ofPair hS).IsRegularMap X ε) (x : M) :
    IsZariskiClosedPair (Subtype.val '' {s | ε s = x ∨ ε s = OnePoint.infty}) := by
  refine isZariskiClosedPair_of_separating fun W hW => ?_
  by_cases hWS : W ∈ S
  · have hW' : ¬ (ε ⟨W, hWS⟩ = x ∨ ε ⟨W, hWS⟩ = OnePoint.infty) := fun h => hW ⟨_, h, rfl⟩
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (not_or.1 hW').2
    have hxy : x ≠ y := fun h => hW' (Or.inl (h ▸ hy.symm))
    obtain ⟨z, hz, hzy, hzx⟩ := exists_isRegularAt_ne X hxy
    obtain ⟨F, G, hG, h⟩ := (WeightFiltration.isRegularMap_ofPair_iff hS).1 hε ⟨W, hWS⟩ y hy.symm
      (fun t => t.elim 0 z) hz
    refine ⟨F, fun φ ψ hφ hψ => ?_, ?_⟩
    · rw [← h ⟨W, hWS⟩ φ ψ hφ hψ, Function.comp_apply, ← hy]
      exact mul_ne_zero (hG φ ψ hφ hψ) hzy
    · rintro _ ⟨s, hs, rfl⟩ φ ψ hφ hψ
      rw [← h s φ ψ hφ hψ, Function.comp_apply]
      rcases hs with hs | hs
      · rw [hs, OnePoint.elim_some, hzx, mul_zero]
      · rw [hs, OnePoint.elim_infty, mul_zero]
  · obtain ⟨q, -, -, -, hq, hq'⟩ := exists_bihomogeneous_separating hS hWS
    exact ⟨q, hq, by rintro _ ⟨s, -, rfl⟩; exact hq' _ s.2⟩

/-- The projective line has a regular map to the one-point compactification of the punctured line,
bijective over it and with the two ends over infinity. -/
theorem exists_isRegularMap (h : IsZariskiClosedPair (Points 2)) :
    ∃ ε : C(Points 2, OnePoint {z : ℂ // z ≠ 0}),
      (ComplexVariety.ofPair h).IsRegularMap puncturedLine ε ∧
        (∀ z : {z : ℂ // z ≠ 0}, ∃! W, ε W = z) ∧ ε ⁻¹' {OnePoint.infty} = hyperplanes id :=
  ⟨collapse, (WeightFiltration.isRegularMap_ofPair_iff h).2 ComplexVariety.isRegularOver_collapse,
    fun z => ⟨inclusion z, ComplexVariety.collapse_inclusion z,
      fun _ h => (ComplexVariety.collapse_eq_coe.1 h).symm⟩, ComplexVariety.collapse_preimage_infty⟩

/-- The quotient of two Plücker coordinates is regular where its denominator is not zero. -/
theorem isRegularAt_pluckerCoord_div (hT : IsZariskiClosedPair T) {z : T → ℂ} {v w : Fin a' → V'}
    (hz : ∀ (y : T) φ, y.1.1.IsCoframe φ → z y = pluckerCoord φ v / pluckerCoord φ w) {x : T}
    (hx : ∀ φ, x.1.1.IsCoframe φ → pluckerCoord φ w ≠ 0) :
    (ComplexVariety.ofPair hT).IsRegularAt z x := by
  rw [isRegularAt_ofPair]
  refine ⟨X (.inl w) * X (.inl v), X (.inl w) ^ 2, fun φ ψ hφ _ => ?_, fun y φ ψ hφ _ => ?_⟩
  · simpa [pairCoord] using hx φ hφ
  · rw [hz y φ hφ]
    by_cases h : pluckerCoord φ w = 0
    · simp [pairCoord, h]
    · simp [pairCoord]
      field_simp

/-- On the union of two disjoint closed sets the function that is `1` on the first and `0` on the
second is regular. -/
theorem isRegularAt_indicator (hT : IsZariskiClosedPair T) (hT' : IsZariskiClosedPair T')
    (h : Disjoint T T') (x : (T ∪ T' : Set _)) :
    (ComplexVariety.ofPair (isZariskiClosedPair_union hT hT')).IsRegularAt
      (indicator {y | y.1 ∈ T} 1) x := by
  rw [isRegularAt_ofPair]
  rcases x.2 with hx | hx
  · obtain ⟨q, -, -, -, hq, hq'⟩ := exists_bihomogeneous_separating hT' (h.notMem_of_mem_left hx)
    refine ⟨q, q, hq, fun y φ ψ hφ hψ => ?_⟩
    by_cases hy : y.1 ∈ T
    · simp [hy]
    · rw [hq' y.1 (y.2.resolve_left hy) φ ψ hφ hψ, zero_mul]
  · obtain ⟨q, -, -, -, hq, hq'⟩ := exists_bihomogeneous_separating hT (h.notMem_of_mem_right hx)
    refine ⟨0, q, hq, fun y φ ψ hφ hψ => ?_⟩
    by_cases hy : y.1 ∈ T
    · rw [hq' y.1 hy φ ψ hφ hψ, zero_mul, map_zero]
    · simp [hy]

end Pairs

/-! ## Projective spaces -/

/-- On a closed subset of a projective space the Zariski closed sets are the sets of zeros of
finitely many homogeneous polynomials in the homogeneous coordinates. -/
theorem isClosed_iff_isHomogeneous (hZ : IsZariskiClosedPair Z) (A : Set Z) :
    IsClosed[(ComplexVariety.ofPair hZ).regular.1] A ↔
      ∃ S : Finset (MvPolynomial (Fin n) ℂ), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
        ∀ y : Z, y ∈ A ↔ ∀ P ∈ S, y.1 ∈ hypersurface P := by
  rw [← @isOpen_compl_iff _ _ (ComplexVariety.ofPair hZ).regular.1]
  constructor
  · rintro ⟨U, hU, hUA⟩
    obtain ⟨S, hS, h⟩ := Supplements.isZariskiClosedPair_iff_isHomogeneous.1 hU
    exact ⟨S, hS, fun y => not_iff_not.1 ((Set.ext_iff.1 hUA y).symm.trans
      (not_iff_comm.1 (Set.ext_iff.1 h y.1)).symm)⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨{W | ∀ P ∈ S, W ∈ hypersurface P}ᶜ, Supplements.isZariskiClosedPair_iff_isHomogeneous.2
      ⟨S, hS, compl_compl _⟩, Set.ext fun y => not_congr (h y).symm⟩

/-- Every vector but zero is the vector of homogeneous coordinates of a point. -/
theorem exists_point (hZ : Z = univ) {v : Fin n → ℂ} (hv : v ≠ 0) : ∃ (x : Z) (φ : _),
    x.1.1.IsCoframe φ ∧ homogeneousCoord φ = v := by
  obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq hv
  exact ⟨⟨W, hZ.ge (mem_univ W)⟩, _, hW, homogeneousCoord_rowForm _⟩

/-- A point is known from its homogeneous coordinates. -/
theorem eq_of_homogeneousCoord {x y : Z} {φ ψ} (hφ : x.1.1.IsCoframe φ)
    (hψ : y.1.1.IsCoframe ψ) (h : homogeneousCoord φ = homogeneousCoord ψ) : x = y :=
  Subtype.ext (Supplements.eq_of_homogeneousCoord_eq_smul hφ hψ (c := 1) (by rw [h, one_smul]))

/-- The functions that are regular everywhere on a projective space are constant. -/
theorem eq_of_forall_isRegularAt (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) {z : Z → ℂ}
    (h : ∀ x, (ComplexVariety.ofPair hZ).IsRegularAt z x) (x y : Z) : z x = z y := by
  have := hZ.compactSpace
  have hc : Continuous z :=
    continuous_iff_continuousAt.2 fun x => continuousAt_of_isRegularAt _ (h x)
  have key (v w : Fin n → ℂ) (hvw : ∀ t : ℂ, v + t • w ≠ 0) {x y : Z} {φ ψ}
      (hφ : x.1.1.IsCoframe φ) (hψ : y.1.1.IsCoframe ψ) (hv : homogeneousCoord φ = v)
      (hw : homogeneousCoord ψ = v + w) : z x = z y := by
    choose p χ hχ hp using fun t => exists_point h1 (hvw t)
    have hd : Differentiable ℂ fun t => z (p t) := fun t => by
      obtain ⟨G, hG, hz⟩ := exists_differentiableAt _ (h (p t)) (hχ t)
      have hl : DifferentiableAt ℂ (fun t : ℂ => v + t • w) t := by fun_prop
      rw [hp] at hG hz
      refine (hG.comp t hl).congr_of_eventuallyEq ?_
      filter_upwards [hl.continuousAt.eventually hz] with s hs using hs _ _ (hχ s) (hp s)
    have hb : Bornology.IsBounded (range fun t => z (p t)) :=
      (isCompact_range hc).isBounded.subset (range_comp_subset_range p z)
    rw [eq_of_homogeneousCoord hφ (hχ 0) (by rw [hv, hp, zero_smul, add_zero]),
      eq_of_homogeneousCoord hψ (hχ 1) (by rw [hw, hp, one_smul])]
    exact hd.apply_eq_apply_of_bounded hb 0 1
  obtain ⟨φ, hφ⟩ := exists_isCoframe x.1.1
  obtain ⟨ψ, hψ⟩ := exists_isCoframe y.1.1
  by_cases hxy : ∀ t : ℂ, homogeneousCoord φ + t • homogeneousCoord ψ ≠ 0
  · have hyx (t : ℂ) : homogeneousCoord ψ + t • homogeneousCoord φ ≠ 0 := fun h0 => by
      rcases eq_or_ne t 0 with rfl | ht
      · exact homogeneousCoord_ne_zero hψ (by simpa using h0)
      · refine hxy t⁻¹ ?_
        rw [← inv_smul_smul₀ ht (homogeneousCoord φ), ← smul_add, add_comm, h0, smul_zero]
    obtain ⟨q, χ, hχ, hq⟩ := exists_point h1 (hxy 1)
    rw [one_smul] at hq
    exact (key _ _ hxy hφ hχ rfl hq).trans (key _ _ hyx hψ hχ rfl (hq.trans (add_comm _ _))).symm
  · push Not at hxy
    obtain ⟨t, ht⟩ := hxy
    rw [add_eq_zero_iff_eq_neg, ← neg_smul] at ht
    have ht0 : -t ≠ 0 := fun h0 => homogeneousCoord_ne_zero hφ (by rw [ht, h0, zero_smul])
    rw [eq_of_homogeneousCoord hφ (Supplements.isCoframe_smul hψ ht0) ht]

/-- The quotient of two different homogeneous coordinates is regular exactly where its denominator
is not zero. -/
theorem isRegularAt_coordRatio_iff (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) {i k : Fin n}
    (hik : i ≠ k) (x : Z) :
    (ComplexVariety.ofPair hZ).IsRegularAt (fun y => coordRatio y.1.1 i k) x ↔
      x.1 ∉ hypersurface (X i) := by
  constructor
  · intro h hi
    obtain ⟨φ, hφ⟩ := exists_isCoframe x.1.1
    obtain ⟨G, hG, hz⟩ := exists_differentiableAt _ h hφ
    have hi : homogeneousCoord φ i = 0 := (eval_X i).symm.trans (hi φ hφ)
    let v (u : ℂ) : Fin n → ℂ := homogeneousCoord φ + u ^ 2 • Pi.single i 1 + u • Pi.single k 1
    have hv0 : v 0 = homogeneousCoord φ := by simp [v]
    have hvi (u) : v u i = u ^ 2 := by simp [v, hi, hik]
    have hvk (u) : v u k = homogeneousCoord φ k + u := by simp [v, hik.symm]
    have hv : Tendsto v (𝓝[≠] 0) (𝓝 (homogeneousCoord φ)) := by
      rw [← hv0]
      exact (by fun_prop : Continuous v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun u : ℂ => u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have key : ∀ᶠ u in 𝓝[≠] 0, homogeneousCoord φ k + u = u ^ 2 * G (v u) := by
      filter_upwards [hv.eventually hz, self_mem_nhdsWithin] with u h hu0
      obtain ⟨y, ψ, hψ, hy⟩ := exists_point h1 (v := v u) fun h0 => hu0 (by
        simpa using (hvi u).symm.trans (congrFun h0 i))
      rw [← h y ψ hψ hy, coordRatio_eq hψ, hy, hvi, hvk, mul_div_cancel₀ _ (pow_ne_zero 2 hu0)]
    have hk : homogeneousCoord φ k = 0 := by
      simpa using tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.add hu)
        ((hu.pow 2).mul (hG.continuousAt.tendsto.comp hv)) key
    have key : ∀ᶠ u in 𝓝[≠] 0, 1 = u * G (v u) := by
      filter_upwards [key, self_mem_nhdsWithin] with u h hu0
      refine mul_left_cancel₀ hu0 ?_
      rw [mul_one, ← mul_assoc, ← sq, ← h, hk, zero_add]
    simpa using tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (hu.mul (hG.continuousAt.tendsto.comp hv)) key
  · intro hx
    refine (isRegularAt_iff_isHomogeneous _ _ x).2
      ⟨1, X k, X i, isHomogeneous_X _ _, isHomogeneous_X _ _, hx, fun y φ _ hφ => ?_⟩
    rw [coordRatio_eq hφ, eval_X, eval_X]

/-- The complex conjugate of a quotient of homogeneous coordinates is not regular. -/
theorem not_isRegularAt_star_coordRatio (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) {i k : Fin n}
    (hik : i ≠ k) {x : Z} (hx : x.1 ∉ hypersurface (X i)) :
    ¬ (ComplexVariety.ofPair hZ).IsRegularAt (fun y => star (coordRatio y.1.1 i k)) x := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_isCoframe x.1.1
  obtain ⟨G, hG, hz⟩ := exists_differentiableAt _ h hφ
  have hi : homogeneousCoord φ i ≠ 0 := fun h0 =>
    hx ((mem_hypersurface_iff (isHomogeneous_X _ _) hφ).2 ((eval_X i).trans h0))
  let v (w : ℂ) : Fin n → ℂ := homogeneousCoord φ +
    (w * homogeneousCoord φ i - homogeneousCoord φ k) • Pi.single k 1
  have hvi (w) : v w i = homogeneousCoord φ i := by simp [v, hik]
  have hvk (w) : v w k = w * homogeneousCoord φ i := by simp [v]
  have hvd : Differentiable ℂ v := by fun_prop
  set w₀ := homogeneousCoord φ k / homogeneousCoord φ i
  have hv0 : v w₀ = homogeneousCoord φ := by simp [v, w₀, hi]
  rw [← hv0] at hG hz
  have hd : DifferentiableAt ℂ (starRingEnd ℂ) w₀ := by
    refine (hG.comp w₀ (hvd w₀)).congr_of_eventuallyEq ?_
    filter_upwards [(hvd w₀).continuousAt.eventually hz] with w h
    obtain ⟨y, ψ, hψ, hy⟩ := exists_point h1 (v := v w) fun h0 => hi (by
      simpa using (hvi w).symm.trans (congrFun h0 i))
    rw [Function.comp_apply, ← h y ψ hψ hy, coordRatio_eq hψ, hy, hvi, hvk,
      mul_div_cancel_right₀ _ hi]
    rfl
  have e := (hd.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have e1 : fderiv ℂ (starRingEnd ℂ) w₀ 1 = 1 := by simpa using congr($e 1)
  have eI : fderiv ℂ (starRingEnd ℂ) w₀ Complex.I = -Complex.I := by simpa using congr($e Complex.I)
  have := (fderiv ℂ (starRingEnd ℂ) w₀).map_smul Complex.I 1
  rw [e1, smul_eq_mul, mul_one, eI] at this
  exact Complex.I_ne_zero (self_eq_neg.1 this.symm)

/-! ## The cuspidal cubic -/

/-- The polynomial `y² z - x³` of the cuspidal cubic. -/
noncomputable def cuspidalCubic : MvPolynomial (Fin 3) ℂ := X 1 ^ 2 * X 2 - X 0 ^ 3

theorem isHomogeneous_cuspidalCubic : cuspidalCubic.IsHomogeneous 3 :=
  ((isHomogeneous_X_pow 1 2).mul (isHomogeneous_X ℂ 2)).sub (isHomogeneous_X_pow 0 3)

/-- The point `(t² : t³ : 1)` of the cuspidal cubic. -/
theorem exists_point_cuspidalCubic (t : ℂ) : ∃ (x : hypersurface cuspidalCubic) (φ : _),
    x.1.1.IsCoframe φ ∧ homogeneousCoord φ = ![t ^ 2, t ^ 3, 1] := by
  obtain ⟨x, φ, hφ, h⟩ := exists_point rfl (v := ![t ^ 2, t ^ 3, 1]) fun h0 =>
    one_ne_zero (congrFun h0 2)
  refine ⟨⟨x.1, (mem_hypersurface_iff isHomogeneous_cuspidalCubic hφ).2 ?_⟩, φ, hφ, h⟩
  rw [h]
  simp [cuspidalCubic]
  ring

/-- At the cusp of the cubic `y² z = x³` the function `y / x` is continuous and not regular. -/
theorem exists_continuousAt_not_isRegularAt : ∃ x : hypersurface cuspidalCubic,
    ContinuousAt (fun y : hypersurface cuspidalCubic => coordRatio y.1.1 0 1) x ∧
      ¬ (ComplexVariety.ofPair (isZariskiClosedPair_hypersurface
        isHomogeneous_cuspidalCubic)).IsRegularAt (fun y => coordRatio y.1.1 0 1) x := by
  obtain ⟨x, φ, hφ, hx⟩ := exists_point_cuspidalCubic 0
  have hsq (y : hypersurface cuspidalCubic) :
      coordRatio y.1.1 0 1 ^ 2 = coordRatio y.1.1 2 0 := by
    obtain ⟨ψ, hψ⟩ := exists_isCoframe y.1.1
    have h := (mem_hypersurface_iff isHomogeneous_cuspidalCubic hψ).1 y.2
    simp only [cuspidalCubic, map_sub, map_mul, map_pow, eval_X] at h
    rw [coordRatio_eq hψ, coordRatio_eq hψ]
    by_cases h0 : homogeneousCoord ψ 0 = 0
    · simp [h0]
    · have h2 : homogeneousCoord ψ 2 ≠ 0 := fun h2 => h0 (by simpa [h2] using h)
      field_simp
      linear_combination h
  refine ⟨x, ?_, fun h => ?_⟩
  · have hg : ContinuousAt (fun y : hypersurface cuspidalCubic => coordRatio y.1.1 2 0) x :=
      continuousAt_of_isRegularAt _ ((isRegularAt_iff_isHomogeneous
        (isZariskiClosedPair_hypersurface isHomogeneous_cuspidalCubic) _ x).2
        ⟨1, X 0, X 2, isHomogeneous_X _ _, isHomogeneous_X _ _, fun h => by
          simpa [hx] using h φ hφ, fun y ψ _ hψ => by rw [coordRatio_eq hψ, eval_X, eval_X]⟩)
    have h0 : coordRatio x.1.1 0 1 = 0 := by simp [coordRatio_eq hφ, hx]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    convert hg.norm.sqrt.tendsto using 2 with y
    · rw [← hsq, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    · simp [← hsq, h0]
  · obtain ⟨G, hG, hz⟩ := exists_differentiableAt _ h hφ
    choose p ψ hψ hp using exists_point_cuspidalCubic
    have hv : HasDerivAt (fun t : ℂ => ![t ^ 2, t ^ 3, 1]) 0 0 := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using hasDerivAt_pow 2 (0 : ℂ)
      · simpa using hasDerivAt_pow 3 (0 : ℂ)
      · exact hasDerivAt_const 0 1
    rw [hx] at hG hz
    have h1 : HasDerivAt (fun t : ℂ => t) (fderiv ℂ G _ 0) 0 :=
      (hG.hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq (by
        filter_upwards [hv.continuousAt.eventually hz] with t ht
        rw [Function.comp_apply, ← ht (p t) (ψ t) (hψ t) (hp t), coordRatio_eq (hψ t), hp]
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · simp [field])
    simpa using h1.unique (hasDerivAt_id 0)

end FurtherNotions.ProjectiveSanity

namespace Supplements.ProjectiveSanity

open FurtherTheory Filter Module Module.Grassmannian MvPolynomial FurtherNotions Set Topology
  FurtherNotions.ProjectiveSanity FurtherNotions.WeightFiltration
open FurtherNotions.ComplexVariety (Points)

attribute [local instance] Grassmannian.classicalTopology

/-! ## Closed subvarieties -/

/-- **Every projective variety is isomorphic to the set of zeros of finitely many homogeneous
polynomials in a projective space.** -/
theorem exists_equiv_hypersurface {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {a b : ℕ} {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) :
    ∃ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℂ)), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
      ∃ (h : IsZariskiClosedPair {W | ∀ P ∈ S, W ∈ hypersurface P})
        (s : Z ≃ {W | ∀ P ∈ S, W ∈ hypersurface P}),
        (ComplexVariety.ofPair hZ).IsRegularMap (.ofPair h) (fun W => (s W : OnePoint _)) ∧
          (ComplexVariety.ofPair h).IsRegularMap (.ofPair hZ) fun W => (s.symm W : OnePoint _) := by
  obtain ⟨n, Z', hZ', h⟩ := exists_isRegularMap_projectiveSpace hZ
  obtain ⟨S, hS, rfl⟩ := isZariskiClosedPair_iff_isHomogeneous.1 hZ'
  exact ⟨n, S, hS, hZ', h⟩

/-- **The regular functions of a closed subvariety are locally the restrictions of regular
functions.** -/
theorem isRegularAt_iff_exists_inclusion {n : ℕ}
    {Z Z' : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hZ : IsZariskiClosedPair Z) (hZ' : IsZariskiClosedPair Z') (h : Z' ⊆ Z) {z : Z' → ℂ} {x : Z'} :
    (ComplexVariety.ofPair hZ').IsRegularAt z x ↔ ∃ w : Z → ℂ,
      (ComplexVariety.ofPair hZ).IsRegularAt w (inclusion h x) ∧ w ∘ inclusion h = z := by
  simp only [FurtherNotions.ProjectiveSanity.isRegularAt_iff_isHomogeneous]
  constructor
  · rintro ⟨d, P, Q, hP, hQ, hx, hz⟩
    choose φ hφ using fun y : Z => exists_isCoframe y.1.1
    classical
    refine ⟨fun y => if hy : y.1 ∈ Z' then z ⟨y, hy⟩ else
      eval (homogeneousCoord (φ y)) P / eval (homogeneousCoord (φ y)) Q,
      ⟨d, P, Q, hP, hQ, hx, fun y ψ hy hψ => ?_⟩, funext fun y => dif_pos y.2⟩
    by_cases hyZ : y.1 ∈ Z'
    · exact (dif_pos hyZ).trans (hz ⟨y, hyZ⟩ ψ hy hψ)
    · refine (dif_neg hyZ).trans ?_
      obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul hψ (hφ y)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact homogeneousCoord_ne_zero (hφ y) (by rw [hc, zero_smul])
      rw [hc, eval_smul_of_isHomogeneous hP, eval_smul_of_isHomogeneous hQ,
        mul_div_mul_left _ _ (pow_ne_zero d hc0)]
  · rintro ⟨w, ⟨d, P, Q, hP, hQ, hx, hw⟩, rfl⟩
    exact ⟨d, P, Q, hP, hQ, hx, fun y => hw (inclusion h y)⟩

/-! ## A conic and its tangent -/

/-- The polynomial `(y z - x²) y` of a conic with its tangent `y = 0`. -/
noncomputable def tangentConic : MvPolynomial (Fin 3) ℂ := (X 1 * X 2 - X 0 ^ 2) * X 1

theorem isHomogeneous_tangentConic : tangentConic.IsHomogeneous 3 :=
  (((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)).sub (isHomogeneous_X_pow 0 2)).mul
    (isHomogeneous_X ℂ 1)

/-- **Regular on two curves is not regular on their union**: the conic `y z = x²` touches the line
`y = 0` at the point `(0 : 0 : 1)`.  There the function that is `x / z` on the conic and `0` on the
line is not regular. -/
theorem not_isRegularAt_tangentConic {x : hypersurface tangentConic} {φ} (hφ : x.1.1.IsCoframe φ)
    (hx : homogeneousCoord φ = ![0, 0, 1]) : ¬ (ComplexVariety.ofPair
      (isZariskiClosedPair_hypersurface isHomogeneous_tangentConic)).IsRegularAt
        (indicator {y | y.1 ∉ hypersurface (X 1)} fun y => coordRatio y.1.1 2 0) x := by
  intro h
  obtain ⟨G, hG, hz⟩ := exists_differentiableAt _ h hφ
  rw [hx] at hG hz
  -- the derivative along the points `(s : u s : 1)` of one of the two curves
  have key (u : ℂ → ℂ) (c : ℂ) (hu : HasDerivAt u 0 0) (hu0 : u 0 = 0)
      (h : ∀ s, eval ![s, u s, 1] tangentConic = 0) (hc : ∀ s, (if u s = 0 then 0 else s) = c * s) :
      fderiv ℂ G ![0, 0, 1] ![1, 0, 0] = c := by
    have hv : HasDerivAt (fun s : ℂ => ![s, u s, 1]) ![1, 0, 0] 0 := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasDerivAt_id 0
      · exact hu
      · exact hasDerivAt_const 0 1
    have h0 : ![0, u 0, 1] = ![0, 0, (1 : ℂ)] := by rw [hu0]
    refine HasDerivAt.unique (f := fun s => c * s) (x := 0) ?_ (by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c)
    rw [← h0] at hG hz ⊢
    refine (hG.hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_
    filter_upwards [hv.continuousAt.eventually hz] with s hs
    obtain ⟨y, ψ, hψ, hy⟩ := exists_point (n := 3) rfl (v := ![s, u s, 1]) fun h0 =>
      one_ne_zero (congrFun h0 2)
    rw [Function.comp_apply, ← hs ⟨y.1, (mem_hypersurface_iff isHomogeneous_tangentConic hψ).2
      (hy ▸ h s)⟩ ψ hψ hy, ← hc s]
    classical
    simp [indicator_apply, mem_hypersurface_iff (isHomogeneous_X ℂ 1) hψ, coordRatio_eq hψ, hy]
  have h1 := key (fun _ => 0) 0 (hasDerivAt_const _ _) rfl (by simp [tangentConic]) (by simp)
  have h2 := key (fun s => s ^ 2) 1 (by simpa using hasDerivAt_pow 2 (0 : ℂ)) (by simp)
    (by simp [tangentConic]) fun s => by simpa using Eq.symm
  exact zero_ne_one (h1.symm.trans h2)

/-! ## Irreducible varieties -/

/-- **Projective spaces are irreducible.** -/
theorem irreducibleSpace_points {n : ℕ} [NeZero n] (h : IsZariskiClosedPair (Points n)) :
    @IrreducibleSpace (Points n) (ComplexVariety.ofPair h).regular.1 :=
  irreducibleSpace_ofPair h rfl

/-- **The union of two coordinate hyperplanes is reducible.** -/
theorem not_preirreducibleSpace_hypersurface {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    (h : IsZariskiClosedPair (hypersurface (X i * X k))) :
    ¬ @PreirreducibleSpace (hypersurface (X i * X k)) (ComplexVariety.ofPair h).regular.1 :=
  not_preirreducibleSpace_ofPair hik h rfl

/-! ## The plane without the origin -/

/-- **The plane without the origin is quasi-projective**: it is the projective plane without a line
and a point, with the same regular functions. -/
theorem injective_planeInclusion_and_isRegularAt_iff (h : IsZariskiClosedPair (Points 3)) :
    Function.Injective planeInclusion ∧
    range planeInclusion = {W | W.1 ∉ hypersurface (X 0) ∧
      ¬ (W.1 ∈ hypersurface (X 1) ∧ W.1 ∈ hypersurface (X 2))} ∧
    ∀ z v, puncturedPlane.IsRegularAt (z ∘ planeInclusion) v ↔
      (ComplexVariety.ofPair h).IsRegularAt z (planeInclusion v) :=
  ⟨injective_planeInclusion, range_planeInclusion, fun _ _ => isRegularAt_comp_planeInclusion h⟩

/-- **The plane without the origin is neither affine nor projective**: no regular map of a
projective variety takes all its points. -/
theorem not_isAffineChart_and_not_surjective :
    (∀ (n : ℕ) (f : PuncturedPlane → Fin n → ℂ), ¬ IsAffineChart puncturedPlane.regular univ f) ∧
    ∀ (n a b : ℕ) (Z : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b))
      (hZ : IsZariskiClosedPair Z) (ε : Z → PuncturedPlane),
      (ComplexVariety.ofPair hZ).IsRegularMap puncturedPlane (fun s => (ε s : OnePoint _)) →
        ¬ Function.Surjective ε :=
  ⟨fun _ => not_isAffineChart_puncturedPlane,
    fun _ _ _ _ hZ _ => not_surjective_of_isRegularMap_puncturedPlane hZ⟩

/-! ## Hilbert schemes -/

/-- **The punctual Hilbert scheme `C^{[1 ≤ 2]}` of a germ in `(x, y)^2` is a projective line.** -/
theorem exists_isRegularMap_nestedHilbertImage {f : PlaneCurve.convergentSeries}
    (hf : f ∈ PlaneCurve.origin ^ 2) :
    have := PlaneCurve.finite_truncation f (1 + 1)
    let P := ComplexVariety.ofPair (isZariskiClosedPair_univ 2 1 0)
    let H := ComplexVariety.ofPair (PlaneCurve.isZariskiClosedPair_nestedHilbertImage (f := f)
      (le_refl (1 + 1)))
    ∃ e : Points 2 ≃ PlaneCurve.nestedHilbertImage f 1 1 (1 + 1),
      P.IsRegularMap H (fun W => (e W : OnePoint _)) ∧
        H.IsRegularMap P fun W => (e.symm W : OnePoint _) :=
  have := PlaneCurve.finite_truncation f (1 + 1)
  exists_isRegularMap_nestedHilbertImage_one_one hf _ _

end Supplements.ProjectiveSanity
