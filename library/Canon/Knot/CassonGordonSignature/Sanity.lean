/-
Tests for Casson–Gordon bounding pairs and signature invariants.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Obstruction.SignatureExists
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.Trefoil.Value
import Canon.Lemmas.CassonGordon.Uniqueness.Main
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Knot.SmoothCyclicBranchedCover.Sanity
import Canon.Lemmas.Knot.CharacterPair
import Canon.Lemmas.Knot.SphereSqSurgery
import Canon.Knot.TwistedIntersectionMatrix.Sanity
import Canon.Lemmas.Knot.UnknotBoundingPair
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tests for Casson–Gordon signature invariants

* The hermitian signature of a diagonal matrix counts the signs of the real parts of its entries;
  on a real symmetric matrix it is the signature.
* The averaged signature is unique; it is the sign of a constant, `-1` for `-2 sin x` at `π/2`,
  `0` for `2 cos x` at `π/2` and `1` at `0`.
* The smooth double cover branched along the great circle with the zero character has a
  bounding pair with invariant `0`.
* The great circle with the zero character of order `2` has a bounding pair with two copies,
  and its signature invariant vanishes at every `ζ₀`.
* On `S¹ × S²` the cocycle that reads the circle factor modulo `2` and integrally restricts to
  that nonzero character and degree, and to no pair with the zero character.  In a bounding pair
  the values of the character appear on `W`, reversing `W` alone destroys the pair, and one copy
  has connected boundary.
* A bounding pair determines its character: a cocycle without first coordinate forces the zero
  character, and composing the character with an endomorphism of `ℤ/m` composes the cocycle.
* The defect of `-2 sin x` at `π/2` against signature `3` on two copies is `-2`.
* The copies are smooth immersions onto the boundary.
* In a bounding pair the cochain vanishes on every constant path, inside `W` as well.
* For prime power degree and order every bounding pair gives a value, and all bounding pairs,
  whatever their number of copies, give the same one; for the double cover branched along the
  great circle it is `0` and nothing else.
* The double cover of the trefoil has a nonzero character of order three with a bounding pair
  of three copies, empty twisted matrix and signature `2`; all its invariants are `-2/3`.
* A bounding pair has positive order and number of copies, a nonempty boundary carrying the
  boundary of the fundamental chain, and a loop in the boundary of degree `1`.
-/

namespace Knot

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set Filter
open IsZeroSurgeryOfLift (chainImage chainClass circleSimplex)

noncomputable section

namespace IsCassonGordonSignature

section Signature

theorem hermitianSignature_diagonal {k : ℕ} (d : Fin k → ℂ) :
    hermitianSignature (Matrix.diagonal d) =
      ((Finset.univ.filter fun i => 0 < (d i).re).card : ℤ) -
        (Finset.univ.filter fun i => (d i).re < 0).card := by
  have h : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d), Multiset.map_map]
    rfl
  simp only [hermitianSignature, h, Multiset.filter_map, Multiset.card_map, Function.comp_def]
  rfl

theorem hermitianSignature_map_ofReal {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.IsSymm) :
    hermitianSignature (B.map (↑·)) = B.signature := by
  have hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hB
  have h : (B.map ((↑·) : ℝ → ℂ)).charpoly.roots =
      Finset.univ.val.map fun i => (hH.eigenvalues i : ℂ) := by
    rw [show B.map ((↑·) : ℝ → ℂ) = B.map Complex.ofRealHom from rfl, Matrix.charpoly_map,
      hH.charpoly_eq, Polynomial.map_prod, Finset.prod_eq_multiset_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i => (hH.eigenvalues i : ℂ)), Multiset.map_map]
    rfl
  rw [hermitianSignature, Matrix.signature, Matrix.posInertia_eq_card_of_isHermitian hH,
    Matrix.negInertia_eq_card_of_isHermitian hH, h, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, Complex.ofReal_re]
  rfl

theorem hermitianSignature_diagonal_value :
    hermitianSignature (Matrix.diagonal ![(2 : ℂ), 3, -1, 0]) = 1 := by
  rw [hermitianSignature_diagonal]
  simp only [Finset.card_filter, Fin.sum_univ_four]
  simp [Matrix.cons_val]
  norm_num

theorem isAveragedSignature_unique {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {ζ₀ : Circle}
    {s s' : ℚ} (h : IsAveragedSignature A ζ₀ s) (h' : IsAveragedSignature A ζ₀ s') : s = s' := by
  obtain ⟨θ, s₁, s₂, hθ, h₁, h₂, rfl⟩ := h
  obtain ⟨θ', t₁, t₂, hθ', h₁', h₂', rfl⟩ := h'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hθ'.trans hθ.symm)
  have hper : ∀ x, Circle.exp (x + n * (2 * Real.pi)) = Circle.exp x := fun x =>
    Circle.exp_eq_exp.2 ⟨n, rfl⟩
  have hr : Tendsto (fun x => x + n * (2 * Real.pi)) (𝓝[>] θ) (𝓝[>] θ') := by
    rw [hn]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.add continuous_const).tendsto θ).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x (hx : θ < x) => by simp only [mem_Ioi]; linarith)
  have hl : Tendsto (fun x => x + n * (2 * Real.pi)) (𝓝[<] θ) (𝓝[<] θ') := by
    rw [hn]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.add continuous_const).tendsto θ).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x (hx : x < θ) => by simp only [mem_Iio]; linarith)
  obtain ⟨x, hx, hx'⟩ := (h₁.and (hr.eventually h₁')).exists
  obtain ⟨y, hy, hy'⟩ := (h₂.and (hl.eventually h₂')).exists
  rw [hper, hx] at hx'
  rw [hper, hy] at hy'
  rw [hx', hy']

theorem hermitianSignature_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    hermitianSignature A =
      (if 0 < (A 0 0).re then 1 else 0) - (if (A 0 0).re < 0 then 1 else 0) := by
  have hA : A = Matrix.diagonal fun i => A i i := by
    ext i j
    rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]
  rw [hA, hermitianSignature_diagonal]
  simp only [Finset.card_filter, Fin.sum_univ_one, Matrix.diagonal_apply_eq, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem isAveragedSignature_const_iff (ζ₀ : Circle) (s : ℚ) :
    IsAveragedSignature !![(1 : ℂ[T;T⁻¹])] ζ₀ s ↔ s = 1 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ζ₀ := ⟨_, Circle.exp_arg ζ₀⟩
  have h1 : IsAveragedSignature !![(1 : ℂ[T;T⁻¹])] ζ₀ 1 :=
    ⟨θ, 1, 1, hθ, Eventually.of_forall fun x => by simp [hermitianSignature_one],
      Eventually.of_forall fun x => by simp [hermitianSignature_one], by norm_num⟩
  exact ⟨fun h => isAveragedSignature_unique h h1, fun h => h ▸ h1⟩

/-- The value of `i t - i t⁻¹` at `exp (i x)` has real part `-2 sin x`. -/
theorem re_eval_sine (x : ℝ) :
    ((!![LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 -
        LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)] :
      Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]).map
        (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))) 0 0).re =
      -2 * Real.sin x := by
  simp [Circle.coe_exp, ← Complex.exp_neg, Complex.exp_re, Complex.exp_im]
  ring

theorem re_eval_cosine (x : ℝ) :
    ((!![LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)] :
      Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]).map
        (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))) 0 0).re =
      2 * Real.cos x := by
  simp [Circle.coe_exp, ← Complex.exp_neg, Complex.exp_re]
  ring

theorem isAveragedSignature_sine_iff (s : ℚ) :
    IsAveragedSignature
      !![LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 -
        LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) s ↔ s = -1 := by
  have key : ∀ᶠ x in 𝓝 (Real.pi / 2), 0 < Real.sin x :=
    Real.continuous_sin.tendsto _ |>.eventually (Ioi_mem_nhds (by simp))
  have h1 : IsAveragedSignature
      !![LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 -
        LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) (-1) := by
    refine ⟨Real.pi / 2, -1, -1, rfl, ?_, ?_, by norm_num⟩ <;>
      refine (key.filter_mono nhdsWithin_le_nhds).mono fun x hx => ?_ <;>
      rw [hermitianSignature_one, re_eval_sine, if_neg (by linarith), if_pos (by linarith)] <;>
      norm_num
  exact ⟨fun h => isAveragedSignature_unique h h1, fun h => h ▸ h1⟩

theorem isAveragedSignature_cosine_iff (s : ℚ) :
    IsAveragedSignature !![LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) s ↔ s = 0 := by
  have h1 : IsAveragedSignature !![LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) 0 := by
    refine ⟨Real.pi / 2, -1, 1, rfl, ?_, ?_, by norm_num⟩
    · refine eventually_of_mem
        (Ioo_mem_nhdsGT (show Real.pi / 2 < Real.pi by linarith [Real.pi_pos])) fun x hx => ?_
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, Real.pi_pos])
      rw [hermitianSignature_one, re_eval_cosine, if_neg (by linarith), if_pos (by linarith)]
      norm_num
    · refine eventually_of_mem
        (Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])) fun x hx => ?_
      have := Real.cos_pos_of_mem_Ioo
        (show x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
      rw [hermitianSignature_one, re_eval_cosine, if_pos (by linarith), if_neg (by linarith)]
      norm_num
  exact ⟨fun h => isAveragedSignature_unique h h1, fun h => h ▸ h1⟩

theorem isAveragedSignature_cosine_zero_iff (s : ℚ) :
    IsAveragedSignature !![LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)]
      (Circle.exp 0) s ↔ s = 1 := by
  have key : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Real.cos x :=
    Real.continuous_cos.tendsto _ |>.eventually (Ioi_mem_nhds (by simp))
  have h1 : IsAveragedSignature !![LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)]
      (Circle.exp 0) 1 := by
    refine ⟨0, 1, 1, rfl, ?_, ?_, by norm_num⟩ <;>
      refine (key.filter_mono nhdsWithin_le_nhds).mono fun x hx => ?_ <;>
      rw [hermitianSignature_one, re_eval_cosine, if_pos (by linarith), if_neg (by linarith)] <;>
      norm_num
  exact ⟨fun h => isAveragedSignature_unique h h1, fun h => h ▸ h1⟩

/-- The defect of given data is unique. -/
theorem isDefect_unique {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {ζ₀ : Circle} {r : ℕ}
    {sW : ℤ} {σ σ' : ℚ} (h : IsDefect A ζ₀ r sW σ) (h' : IsDefect A ζ₀ r sW σ') : σ = σ' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  rw [isAveragedSignature_unique hs hs']

/-- Twisted signature `-1` against ordinary signature `3` on two copies gives `-2`: the sign
and the number of copies both matter. -/
theorem isDefect_sine_iff (σ : ℚ) :
    IsDefect !![LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 -
        LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) 2 3 σ ↔ σ = -2 := by
  have h : IsDefect !![LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 -
      LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)]
      (Circle.exp (Real.pi / 2)) 2 3 (-2) :=
    ⟨-1, (isAveragedSignature_sine_iff _).2 rfl, by norm_num⟩
  exact ⟨fun h' => isDefect_unique h' h, fun e => e ▸ h⟩

end Signature

end IsCassonGordonSignature

namespace IsCassonGordonBoundingPair

open UnknotSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
  {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M) →+ ZMod m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
  {z : singularChain W 4} {a : singularCochain W (ZMod m × ℤ) 1}

theorem exists_isCassonGordonBoundingPair_cylinder :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (oN : Manifold.Orientation (𝓡 3) Carrier) (z : singularChain (Cylinder oN) 4),
      IsCassonGordonBoundingPair SphereTube.greatCircle o id
        (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
        (BordismB.cylinder (closed oN)).orientation 2 z (cylinderCochain 2) := by
  obtain ⟨oN, g, zN, z, hN, hinj, hran, hsm, hz, hzN, hdz, hg⟩ :=
    exists_greatCircle_copies isSmoothCyclicBranchedCover_one_id
  refine ⟨Manifold.sphereOrientation 3, oN, z, two_pos, two_pos, inferInstance, inferInstance, cylinderCochain_mem 2, Carrier,
    inferInstance, inferInstance, inferInstance, oN, inclusion, _, windingNumber angle, g, zN, 0,
    hN, windingNumber_angle_meridian, hinj, hran, hsm, hz, hzN, zero_mem _,
    by rw [hdz, map_zero, add_zero], fun j c hc => ?_⟩
  · change Finsupp.linearCombination ℤ (cylinderCochain 2)
      (singularChainPush 1 ((g j).comp inclusion) c) = _
    rw [linearCombination_singularChainPush]
    have hd : singularChainBoundary Carrier 1 (chainImage inclusion c) = 0 := by
      change singularChainBoundary Carrier 1 (singularChainPush 1 inclusion c) = 0
      rw [singularChainBoundary_singularChainPush, hc, map_zero]
    rw [AddMonoidHom.zero_apply]
    refine Eq.trans ?_ (congrArg (Prod.mk (0 : ZMod 2))
      (kronecker_mk_cycleClass_symm angleCocycle (chainImage inclusion c) hd).symm)
    have ha : cylinderCochain 2 ∘ singularSimplexMap 1 ((g j).comp inclusion) = fun σ =>
        ((0 : ZMod 2), (angleCocycle : singularCochain Carrier ℤ 1)
          (singularSimplexMap 1 inclusion σ)) :=
      funext fun σ => Prod.ext rfl (by
        change circleCochain ℤ 1 (singularSimplexMap 1 cylinderAngle
            (singularSimplexMap 1 ((g j).comp inclusion) σ)) =
          circleCochain ℤ 1 (singularSimplexMap 1 angle (singularSimplexMap 1 inclusion σ))
        refine congrArg (circleCochain ℤ 1) (SingularSimplex.ext_toMap fun t => ?_)
        rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_singularSimplexMap,
          toMap_singularSimplexMap, ← hg j]
        rfl)
    rw [ha, linearCombination_pair]
    exact congrArg (Prod.mk 0) (linearCombination_singularChainPush 1 inclusion _ c).symm

theorem exists_isCassonGordonBoundingPair_greatCircle :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (W : Type)
      (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4)
      (a : singularCochain W (ZMod 2 × ℤ) 1),
      IsCassonGordonBoundingPair SphereTube.greatCircle o id
        (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2) oW 2 z a := by
  obtain ⟨o, oN, z, h⟩ := exists_isCassonGordonBoundingPair_cylinder
  exact ⟨o, Cylinder oN, inferInstance, inferInstance, inferInstance, _, z, _, h⟩

/-- The invariant of the unknot with the zero character vanishes at every `ζ₀`. -/
theorem exists_isCassonGordonSignature_greatCircle :
    ∃ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ ζ₀ : Circle,
      IsCassonGordonSignature SphereTube.greatCircle o id
        (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2) ζ₀ 0 := by
  obtain ⟨o, oN, z, h⟩ := exists_isCassonGordonBoundingPair_cylinder
  obtain ⟨-, -, -, -, -, N, _, _, _, oN', f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := id h
  refine ⟨o, fun ζ₀ => ⟨Cylinder oN, inferInstance, inferInstance, inferInstance, _, 2, z,
    cylinderCochain 2, 0, 0, 0, h,
    ⟨inferInstance, inferInstance, hz, isTwistedIntersectionMatrix_empty two_pos z⟩,
    isSignature_zero hz, 0, ⟨Complex.arg (ζ₀ : ℂ), 0, 0, Circle.exp_arg ζ₀, ?_, ?_, by norm_num⟩,
    by norm_num⟩⟩ <;>
  exact Filter.Eventually.of_forall fun x => by
    simp [IsCassonGordonSignature.hermitianSignature, Matrix.charpoly]

theorem pos_order_and_copies (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    0 < m ∧ 0 < r :=
  ⟨h.1, h.2.1⟩

/-- The character extends over all of `W`: its cochain vanishes on the constant path at every
point, in the interior too. -/
theorem apply_constant_path (h : IsCassonGordonBoundingPair K o p χ oW r z a) (w : W) :
    a (SingularSimplex.ofMap (ContinuousMap.const _ w)) = 0 := by
  have h2 := congrFun (LinearMap.mem_ker.1 h.2.2.2.2.1)
    (SingularSimplex.ofMap (ContinuousMap.const _ w))
  change ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    a (SingularSimplex.ofMap (ContinuousMap.const _ w)) = 0 at h2
  rw [Fin.sum_univ_three] at h2
  simpa using h2

theorem boundary_nonempty (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    ((𝓡∂ 4).boundary W).Nonempty := by
  obtain ⟨-, hr, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, ⟨-, ν, ψ, γ, -⟩, -, -, hrange, -⟩ := h
  exact ⟨g ⟨0, hr⟩ (f (γ 1)), hrange ▸ ⟨(⟨0, hr⟩, f (γ 1)), rfl⟩⟩

/-- Every copy is a smooth immersion into the boundary: each point of the boundary is the image
of a point of a 3-manifold under a smooth map with injective differential there. -/
theorem exists_smooth_immersion (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    ∀ q ∈ (𝓡∂ 4).boundary W, ∃ (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (g : C(N, W)) (x : N),
      g x = q ∧ range g ⊆ (𝓡∂ 4).boundary W ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) g x) := by
  obtain ⟨-, -, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, hrange, hsm, -⟩ := h
  intro q hq
  rw [← hrange] at hq
  obtain ⟨⟨j, x⟩, rfl⟩ := hq
  exact ⟨N, inferInstance, inferInstance, g j, x, rfl,
    fun _ ⟨y, hy⟩ => hrange ▸ ⟨(j, y), hy⟩, (hsm j).1, (hsm j).2 x⟩

theorem boundary_chain_mem (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    singularChainBoundary W 4 z ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 3 := by
  obtain ⟨-, -, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, hrange, -, -, -, hb, hz, -⟩ := h
  have hb' : singularChainBoundary W 4 b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 3 :=
    singularChainBoundary_mem_singularChainsIn (n := 4) hb
  have hg : ∀ j, chainImage (g j) zN ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 3 := by
    intro j
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    classical
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    rw [← hrange]
    exact ⟨(j, SingularSimplex.toMap τ t), rfl⟩
  have hs := (singularChainsIn W ((𝓡∂ 4).boundary W) 3).add_mem
    (Submodule.sum_mem _ fun j (_ : j ∈ (Finset.univ : Finset (Fin r))) => hg j) hb'
  exact hz.symm ▸ hs

theorem exists_loop_degree_one (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    ∃ c : singularChain W 1,
      singularChainBoundary W 1 c = 0 ∧ (Finsupp.linearCombination ℤ a c).2 = 1 := by
  obtain ⟨-, hr, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b,
    ⟨-, ν, ψ, γ, -, -, -, -, rfl⟩, hd, -, -, -, -, -, -, -, hres⟩ := h
  refine ⟨chainImage ((g ⟨0, hr⟩).comp f) (Finsupp.single (circleSimplex γ) 1),
    singularChainBoundary_chainImage _ (singularChainBoundary_circleSimplex γ), ?_⟩
  rw [hres _ _ (singularChainBoundary_circleSimplex γ)]
  exact hd

theorem cocycle_ne_zero (h : IsCassonGordonBoundingPair K o p χ oW r z a) : a ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, hc⟩ := exists_loop_degree_one h
  simp at hc

theorem not_of_isEmpty [IsEmpty W] : ¬ IsCassonGordonBoundingPair K o p χ oW r z a :=
  fun h => IsEmpty.false (boundary_nonempty h).some

theorem order_and_copies_of_signature {ζ₀ : Circle} {σ : ℚ}
    (h : IsCassonGordonSignature K o p χ ζ₀ σ) :
    0 < m ∧ ∃ r : ℕ, 0 < r ∧ ∃ n : ℤ, 2 * r * σ = n := by
  obtain ⟨W, _, _, _, oW, r, z, a, k, A, sW, hW, -, -,
    ⟨s, ⟨θ, s₁, s₂, -, -, -, rfl⟩, rfl⟩⟩ := h
  obtain ⟨hm, hr⟩ := pos_order_and_copies hW
  refine ⟨hm, r, hr, s₁ + s₂ - 2 * sW, ?_⟩
  have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  push_cast
  field_simp

/-- The character is seen in the boundary: each value of `χ` on a loop that avoids the knot is
the first value of `a` on a cycle of `W`. -/
theorem exists_cycle_of_character (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1) (hc : singularChainBoundary _ 1 c = 0) :
    ∃ e : singularChain W 1, singularChainBoundary W 1 e = 0 ∧
      (Finsupp.linearCombination ℤ a e).1 =
        χ (chainClass (chainImage ⟨Subtype.val, continuous_subtype_val⟩ c)) := by
  obtain ⟨-, hr, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, -, -, -, -, -, -, hres⟩ := h
  exact ⟨_, singularChainBoundary_chainImage _ hc, congrArg Prod.fst (hres ⟨0, hr⟩ c hc)⟩

/-- For the zero character the meridian loop has value `(0, 1)`. -/
theorem exists_loop_meridian
    (h : IsCassonGordonBoundingPair K o p χ oW r z a) (hχ : χ = 0) :
    ∃ c : singularChain W 1,
      singularChainBoundary W 1 c = 0 ∧ Finsupp.linearCombination ℤ a c = (0, 1) := by
  obtain ⟨-, hr, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b,
    ⟨-, ν, ψ, γ, -, -, -, -, rfl⟩, hd, -, -, -, -, -, -, -, hres⟩ := h
  refine ⟨chainImage ((g ⟨0, hr⟩).comp f) (Finsupp.single (circleSimplex γ) 1),
    singularChainBoundary_chainImage _ (singularChainBoundary_circleSimplex γ), ?_⟩
  rw [hres _ _ (singularChainBoundary_circleSimplex γ), hχ, AddMonoidHom.zero_apply, hd]

/-- A cocycle without first coordinate bounds the zero character alone: the part of the cover
off the knot carries all the first homology of the cover. -/
theorem eq_zero_of_fst_eq_zero (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (ha : ∀ σ, (a σ).1 = 0) : χ = 0 := by
  obtain ⟨-, hr, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, ⟨⟨q, -, hc⟩, -⟩, -, -, -, -, -, -, -, -,
    hres⟩ := h
  refine AddMonoidHom.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hc.surjective_map_inclusion_compl v
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 u
  obtain ⟨c, rfl⟩ : ∃ c, (singularChainLinearEquivFinsupp ℤ _ 1).symm c = x :=
    ⟨singularChainLinearEquivFinsupp ℤ _ 1 x, LinearEquiv.symm_apply_apply _ _⟩
  have hc0 : singularChainBoundary _ 1 c = 0 := by
    have h1 := LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
      (X := ↥((p ⁻¹' K.carrier)ᶜ)) 0) ((singularChainLinearEquivFinsupp ℤ _ 1).symm c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [h1, (isCycle_succ_iff ℤ 0 _).1 hx, map_zero]
  have h1 := congrArg Prod.fst (hres ⟨0, hr⟩ c hc0)
  have h0 : ∀ e : singularChain W 1, (Finsupp.linearCombination ℤ a e).1 = 0 := fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ k => simp [ha]
  rw [h0] at h1
  exact (congrArg χ (CassonGordon.map_chainClass_eq _ hc0)).trans h1.symm

/-- Composing the character with an endomorphism of `ℤ/m` composes the cocycle with it. -/
theorem comp_character (h : IsCassonGordonBoundingPair K o p χ oW r z a) (u : ZMod m →+ ZMod m) :
    IsCassonGordonBoundingPair K o p (u.comp χ) oW r z (fun σ => (u (a σ).1, (a σ).2)) := by
  obtain ⟨hm, hr, hT, hW, ha, N, _, _, _, oN, f, μ, d, g, zN, b, hN, hd, hinj, hran, hsm, hz, hzN,
    hb, hdz, hres⟩ := h
  let U : ZMod m × ℤ →+ ZMod m × ℤ := u.prodMap (AddMonoidHom.id ℤ)
  have hU : ∀ e : singularChain W 1, Finsupp.linearCombination ℤ (fun σ => U (a σ)) e =
      U (Finsupp.linearCombination ℤ a e) := fun e => by
    rw [← AddMonoidHom.coe_toIntLinearMap, Finsupp.apply_linearCombination]
    rfl
  refine ⟨hm, hr, hT, hW, ?_, N, _, _, ‹_›, oN, f, μ, d, g, zN, b, hN, hd, hinj, hran, hsm, hz,
    hzN, hb, hdz, fun j c hc => (hU _).trans ((congrArg U (hres j c hc)).trans rfl)⟩
  refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
  have hσ := congrFun (mem_singularCocycles_iff.1 ha) σ
  rw [singularCoboundary_apply_eq_sum] at hσ ⊢
  have := congrArg U hσ
  simp only [map_sum, map_zsmul] at this
  exact this.trans (map_zero U)

open UnknotSurgery in
/-- A nonzero character: on `S¹ × S²` the winding number of the circle factor modulo `2`, beside
the winding number itself as degree, read along the complement of the great circle. -/
theorem isRestriction_angle :
    IsRestriction ((Int.castAddHom (ZMod 2)).comp (windingNumber angle)) (windingNumber angle)
      inclusion inclusion (ContinuousMap.id Carrier)
      (pairCochain ((AddMonoidHom.inl (ZMod 2) ℤ).comp (Int.castAddHom (ZMod 2)))
        (AddMonoidHom.inr (ZMod 2) ℤ) angle angle) := by
  intro c hc
  rw [linearCombination_pairCochain _ _ _ _ _ hc, ContinuousMap.id_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply]
  erw [windingNumber_chainImage angle inclusion hc]
  simp

open UnknotSurgery in
/-- The same cocycle does not restrict to the zero character. -/
theorem not_isRestriction_angle_zero :
    ¬ IsRestriction (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Carrier) →+ ZMod 2)
      (windingNumber angle) inclusion inclusion (ContinuousMap.id Carrier)
      (pairCochain ((AddMonoidHom.inl (ZMod 2) ℤ).comp (Int.castAddHom (ZMod 2)))
        (AddMonoidHom.inr (ZMod 2) ℤ) angle angle) := by
  intro h
  have h1 := h _ (singularChainBoundary_circleSimplex meridian)
  rw [isRestriction_angle _ (singularChainBoundary_circleSimplex meridian)] at h1
  have h2 := (Prod.ext_iff.1 h1).1
  rw [AddMonoidHom.comp_apply] at h2
  erw [windingNumber_angle_meridian] at h2
  simp at h2

/-- Reversing the orientation of `W` alone destroys the pair. -/
theorem not_neg_orientation (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    ¬ IsCassonGordonBoundingPair K o p χ (-oW) r z a := by
  obtain ⟨x, -⟩ := boundary_nonempty h
  obtain ⟨-, -, hT2, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := h
  have := hT2
  obtain ⟨y, hy⟩ := ((𝓡∂ 4).dense_interior (M := W)).nonempty_iff.2 ⟨x⟩
  rintro ⟨-, -, -, -, -, N', _, _, _, oN', f', μ', d', g', zN', b', -, -, -, -, -, hz', -⟩
  exact hz.not_neg_orientation hy hz'

/-- One copy fills a connected boundary: the surgery of a connected complement is connected. -/
theorem isPreconnected_boundary (h : IsCassonGordonBoundingPair K o p χ oW r z a) (hr : r = 1)
    (hK : IsPreconnected (p ⁻¹' K.carrier)ᶜ) : IsPreconnected ((𝓡∂ 4).boundary W) := by
  subst hr
  obtain ⟨-, -, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b,
    ⟨-, ν, ψ, γ, -, ⟨-, -, hsrc, ν', hν', htgt, -, -⟩, -⟩, -, -, hrange, -⟩ := h
  have hψ : IsPreconnected ψ.target := by
    rw [← ψ.toPartialEquiv.image_source_eq_target]
    exact (hsrc ▸ hK).image _ ψ.contMDiffOn_toFun.continuousOn
  have hN : closure ψ.target = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hq : q ∈ ψ.target
    · exact subset_closure hq
    rw [htgt, notMem_compl_iff] at hq
    obtain ⟨⟨w, v⟩, ⟨hw, -⟩, rfl⟩ := hq
    rw [mem_singleton_iff] at hw
    subst hw
    have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, ν' ((s : ℂ), v) ∈ ψ.target := by
      intro s hs
      rw [htgt]
      rintro ⟨⟨w, v'⟩, ⟨hw, -⟩, he⟩
      rw [mem_singleton_iff] at hw
      subst hw
      have h0 : ((0 : ℂ), v') ∈ ν'.source := by rw [hν']; simp
      have hs' : ((s : ℂ), v) ∈ ν'.source := by
        rw [hν']
        simp [abs_of_pos hs.1, hs.2]
      have := congrArg Prod.fst (ν'.toPartialEquiv.injOn h0 hs' he)
      exact hs.1.ne' (Complex.ofReal_eq_zero.1 this.symm)
    have hv : ((0 : ℂ), v) ∈ ν'.source := by rw [hν']; simp
    have hlim : Tendsto (fun s : ℝ => ν' ((s : ℂ), v)) (𝓝[>] 0) (𝓝 (ν' ((0 : ℂ), v))) := by
      refine ((ν'.contMDiffOn_toFun.continuousOn.continuousAt
        (ν'.open_source.mem_nhds hv)).tendsto.comp ?_)
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact mem_closure_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT one_pos) hmem)
  have : PreconnectedSpace N := ⟨hN ▸ hψ.closure⟩
  have himage : (𝓡∂ 4).boundary W = range (g 0) := by
    rw [← hrange]
    ext q
    exact ⟨fun ⟨⟨j, x⟩, hx⟩ => ⟨x, by rwa [Subsingleton.elim j 0] at hx⟩,
      fun ⟨x, hx⟩ => ⟨(0, x), hx⟩⟩
  exact himage ▸ isPreconnected_range (g 0).continuous

/-- There is no invariant where the branch set is empty. -/
theorem not_signature_of_preimage_empty (hp : p ⁻¹' K.carrier = ∅) (ζ₀ : Circle) (σ : ℚ) :
    ¬ IsCassonGordonSignature K o p χ ζ₀ σ := by
  rintro ⟨W, _, _, _, oW, r, z, a, k, A, sW,
    ⟨-, -, -, -, -, N, _, _, _, oN, f, μ, d, g, zN, b, ⟨-, ν, ψ, γ, ⟨-, hcore, -⟩, -⟩, -⟩, -⟩
  have : ν (Circle.exp 0, 0) ∈ p ⁻¹' K.carrier := by
    rw [mem_preimage, hcore]
    exact mem_iUnion.2 ⟨0, 0, rfl⟩
  simp [hp] at this

/-- The great circle fails with the wrong data: the zero cochain, or `W` turned around. -/
theorem greatCircle_not_pair
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) Carrier} {z : singularChain (Cylinder oN) 4}
    (h : IsCassonGordonBoundingPair SphereTube.greatCircle o id
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
      (BordismB.cylinder (closed oN)).orientation 2 z (cylinderCochain 2)) :
    (¬ IsCassonGordonBoundingPair SphereTube.greatCircle o id
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
      (BordismB.cylinder (closed oN)).orientation 2 z 0) ∧
    ¬ IsCassonGordonBoundingPair SphereTube.greatCircle o id
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
      (-(BordismB.cylinder (closed oN)).orientation) 2 z (cylinderCochain 2) :=
  ⟨fun h' => cocycle_ne_zero h' rfl, not_neg_orientation h⟩

/-- For the great circle the cylinder gives the value `0` and no other, whatever basis, whatever
signature is put in. -/
theorem greatCircle_defect_eq_zero {oN : Manifold.Orientation (𝓡 3) Carrier}
    {z : singularChain (Cylinder oN) 4} {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {sW : ℤ} {ζ₀ : Circle} {σ : ℚ}
    (hA : IsTwistedIntersectionMatrix (BordismB.cylinder (closed oN)).orientation
      (cylinderCochain 2) z A)
    (hs : Manifold.IsSignature 1 (BordismB.cylinder (closed oN)).orientation sW)
    (h : IsCassonGordonSignature.IsDefect A ζ₀ 2 sW σ) : σ = 0 := by
  obtain rfl : k = 0 :=
    TwistedIntersectionMatrixSanity.size_eq hA.2.2.2 (isTwistedIntersectionMatrix_empty two_pos z)
  obtain rfl : sW = 0 := isSignature_eq_zero hs
  have h0 : IsCassonGordonSignature.IsDefect A ζ₀ 2 0 0 :=
    ⟨0, ⟨Complex.arg (ζ₀ : ℂ), 0, 0, Circle.exp_arg ζ₀,
      Filter.Eventually.of_forall fun x => by
        simp [IsCassonGordonSignature.hermitianSignature, Matrix.charpoly],
      Filter.Eventually.of_forall fun x => by
        simp [IsCassonGordonSignature.hermitianSignature, Matrix.charpoly], by norm_num⟩,
      by norm_num⟩
  exact IsCassonGordonSignature.isDefect_unique h h0

/-- The smooth double cover branched along the great circle, with the zero character, has a
bounding pair and the value `0` at every `ζ₀`. -/
theorem exists_pair_double_cover :
    ∃ (oN : Manifold.Orientation (𝓡 3) Carrier) (z : singularChain (Cylinder oN) 4),
      IsSmoothCyclicBranchedCover 2 SphereTube.greatCircle (Manifold.sphereOrientation 3)
          BranchedCover.sphereSq ∧
        IsCassonGordonBoundingPair SphereTube.greatCircle (Manifold.sphereOrientation 3)
          BranchedCover.sphereSq
          (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
              (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
          (BordismB.cylinder (closed oN)).orientation 2 z (cylinderCochain 2) ∧
        ∀ ζ₀ : Circle, IsCassonGordonSignature SphereTube.greatCircle
          (Manifold.sphereOrientation 3) BranchedCover.sphereSq
          (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
              (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2) ζ₀ 0 := by
  obtain ⟨oN, hN⟩ := exists_isLiftMeridian_sphereSq isSmoothCyclicBranchedCover_two_sphereSq
  obtain ⟨g, zN, z, hinj, hran, hsm, hz, hzN, hdz, hg⟩ :=
    exists_cylinder_copies (closed oN) turnOver (preserves_neg_turnOver oN)
  have hang : ∀ j, cylinderAngle.comp (g j) = angle := fun j => ContinuousMap.ext fun x =>
    (hg j x).elim (fun h => congrArg angle h)
      fun h => (congrArg angle h).trans (angle_turnOver x)
  have h : IsCassonGordonBoundingPair SphereTube.greatCircle (Manifold.sphereOrientation 3)
      BranchedCover.sphereSq
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2)
      (BordismB.cylinder (closed oN)).orientation 2 z (cylinderCochain 2) := by
    refine ⟨two_pos, two_pos, inferInstance, inferInstance, cylinderCochain_mem 2, Carrier,
      inferInstance, inferInstance, inferInstance, oN, inclusion.comp sphereSqSame, _,
      windingNumber angle, g, zN, 0, hN, windingNumber_angle_meridian, hinj, hran, hsm, hz, hzN,
      zero_mem _, by rw [hdz, map_zero, add_zero], fun j c hc => ?_⟩
    have ha : (cylinderCochain 2 : singularCochain (Cylinder oN) (ZMod 2 × ℤ) 1) =
        pairCochain (0 : ℤ →+ ZMod 2 × ℤ) (AddMonoidHom.inr (ZMod 2) ℤ) cylinderAngle
          cylinderAngle := funext fun σ => by
      change ((0 : ZMod 2), _) = _ + AddMonoidHom.inr (ZMod 2) ℤ _
      simp only [AddMonoidHom.zero_apply, zero_add, AddMonoidHom.inr_apply]
      rfl
    rw [ha, linearCombination_pairCochain _ _ _ _ _ hc, ← ContinuousMap.comp_assoc, hang,
      windingNumber_chainImage _ _ hc]
    simp
  refine ⟨oN, z, isSmoothCyclicBranchedCover_two_sphereSq, h, fun ζ₀ =>
    ⟨Cylinder oN, inferInstance, inferInstance, inferInstance, _, 2, z, cylinderCochain 2, 0, 0, 0,
      h, ⟨inferInstance, inferInstance, hz, isTwistedIntersectionMatrix_empty two_pos z⟩,
      isSignature_zero hz, 0,
      ⟨Complex.arg (ζ₀ : ℂ), 0, 0, Circle.exp_arg ζ₀, ?_, ?_, by norm_num⟩, by norm_num⟩⟩ <;>
  exact Filter.Eventually.of_forall fun x => by
    simp [IsCassonGordonSignature.hermitianSignature, Matrix.charpoly]

/-- The value does not depend on the bounding pair, the number of copies or the basis: for a
cover of prime power degree two values are equal.  So the ordinary signature enters against the
twisted one and the difference is taken per copy. -/
theorem signature_independent_of_pair {n : ℕ} (hn : IsPrimePow n)
    (hc : IsSmoothCyclicBranchedCover n K o p) {ζ₀ : Circle} {σ σ' : ℚ}
    (h : IsCassonGordonSignature K o p χ ζ₀ σ) (h' : IsCassonGordonSignature K o p χ ζ₀ σ') :
    σ = σ' :=
  h.unique hn hc h'

/-- For prime power degree and order every bounding pair, with any number of copies, has a
twisted intersection matrix and so gives a value at every unit complex number. -/
theorem exists_signature_of_pair {n : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (ζ₀ : Circle) : ∃ σ, IsCassonGordonSignature K o p χ ζ₀ σ :=
  h.exists_isCassonGordonSignature hn hm hc ζ₀

/-- The double cover branched along the great circle has the invariant `0` and nothing else,
by whatever bounding pair it is computed. -/
theorem double_cover_signature_iff (ζ₀ : Circle) (σ : ℚ) :
    IsCassonGordonSignature SphereTube.greatCircle (Manifold.sphereOrientation 3)
        BranchedCover.sphereSq
        (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2) ζ₀ σ ↔ σ = 0 := by
  obtain ⟨oN, z, hc, -, h0⟩ := exists_pair_double_cover
  exact ⟨fun h => h.unique Nat.prime_two.isPrimePow hc (h0 ζ₀), fun h => h.symm ▸ h0 ζ₀⟩

end IsCassonGordonBoundingPair

open CassonGordon.Hex in
/-- Three copies of the trefoil's surgery bound a piece with empty twisted matrix and signature
`2`, so the invariant of this character is `(0 - 2) / 3` and nothing else: twisted less ordinary,
per copy. -/
theorem IsCassonGordonSignature.exists_trefoil_signature :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod 3),
      IsSmoothCyclicBranchedCover 2 K o p ∧ χ ≠ 0 ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W)
        (z : singularChain W 4) (a : singularCochain W (ZMod 3 × ℤ) 1),
        IsCassonGordonBoundingPair K o p χ oW 3 z a ∧
          IsTwistedIntersectionMatrix oW a z (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) ∧
          Manifold.IsSignature 1 oW 2) ∧
      ∀ ζ₀ σ, IsCassonGordonSignature K o p χ ζ₀ σ ↔ σ = -2 / 3 := by
  obtain ⟨o, h⟩ := cutOut.exists_isSmoothCyclicBranchedCover_proj 2
  obtain ⟨oN, hN⟩ := exists_orientation_bundle
  obtain ⟨oX, hX, hinv⟩ := exists_orientation_closed
  obtain ⟨oV, hV⟩ := exists_orientation_filling hinv
  obtain ⟨μ, e, hμ, he, hμ0, hμe⟩ := exists_surgeryModel h hN
  obtain ⟨χ, hχ0, hχ⟩ := exists_coverCharacter h hμ hμ0
  obtain ⟨cs, hm, oW, z, hP, hA, hv, -, hpres, hbd⟩ :=
    exists_boundingPair (preservesAt_fillingGerm hX hV hN) hμ (e := e) (by rw [hμe, he]) χ hχ
  obtain ⟨-, hc, hz, -⟩ := id hA
  have hsW := isSignature_fillingPiece hX hinv hV hv hpres hbd hz
  have hval : ∀ ζ, IsCassonGordonSignature _ o _ χ ζ (-2 / 3) := fun ζ =>
    ⟨FillingPiece, _, cs, hm, oW, 3, z, _, 0, 0, 2, hP, hA, hsW, by
      simpa using CassonGordon.isDefect_empty ζ 3 2⟩
  exact ⟨_, _, _, _, _, o, _, χ, h, hχ0, ⟨_, _, cs, hm, oW, z, _, hP, hA, hsW⟩, fun ζ σ =>
    ⟨fun hσ => IsCassonGordonSignature.unique Nat.prime_two.isPrimePow h hσ (hval ζ),
      fun hσ => hσ ▸ hval ζ⟩⟩

/-- The double cover of the trefoil, the link of `z² + w³`, has a nonzero character of order three
all whose signature invariants are `-2/3`: the invariant is the twisted less the ordinary
signature, per copy, and it sees the character. -/
theorem exists_isCassonGordonSignature_eq_neg_two_thirds :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M) →+ ZMod 3),
      IsSmoothCyclicBranchedCover 2 K o p ∧ χ ≠ 0 ∧
        ∀ ζ σ, IsCassonGordonSignature K o p χ ζ σ ↔ σ = -2 / 3 := by
  obtain ⟨M, _, _, _, K, o, p, χ, h, hχ, -, hσ⟩ := IsCassonGordonSignature.exists_trefoil_signature
  exact ⟨M, _, _, _, K, o, p, χ, h, hχ, hσ⟩

end

end Knot
