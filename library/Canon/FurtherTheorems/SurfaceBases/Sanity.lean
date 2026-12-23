/-
Tests of the elements of the collections of arcs and bracelets.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ChebyshevPowers
import Canon.MarkedSurface.BandGraph.CurveElement.Sanity
import Canon.FurtherTheorems.SurfaceBases

/-!
# Tests of the elements of collections of arcs and bracelets

A collection in which no loop is repeated has the same element read with bangles and with bracelets,
and so all cluster monomials occur. With principal coefficients `k` copies of a loop have the `k`-th
Chebyshev polynomial of its element, whose coefficient is the product of the coefficients of the
crossed arcs. For `k` up to six this is the table of the source, and the bangles are positive
combinations of these elements. Without coefficients the polynomials have the coefficient one, and
for principal coefficients this gives other elements.

With principal coefficients the element of every collection has a leading term. With two marked
points it lies in the cluster algebra. In the annulus with principal coefficients two copies of the
core have a Laurent polynomial without minus signs.
-/

noncomputable section

namespace FurtherTheorems.SurfaceBases.Test

open scoped Manifold ContDiff
open ClusterAlgebra Cluster MarkedSurface MarkedSurface.CurveElementTest
  MarkedSurface.CollectionTest

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- The first bracelet of a loop is the loop. -/
theorem curveElement_bracelet_one (ℓ : EssentialLoop (𝓡∂ 2) M) :
    curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet 1), 0))) =
      curveElement hS hbd hT hTri R hB (Sum.inr ℓ) := by
  have hζ := ℓ.exists_isParametrisation.choose_spec
  rw [curveElement_bracelet hS hbd hT hTri R hB hζ 1 le_rfl,
    curveElement_inr hS hbd hT hTri R hB hζ]
  congr 5
  exact ContinuousMap.ext fun u => congrArg _ (pow_one u)

/-- **Bangles and bracelets** have the same element in a collection in which no loop is repeated. -/
theorem braceletProduct_eq_bangleElement (C : CompatibleCollection (𝓡∂ 2) M)
    (hC : ∀ ℓ, C.1 (Sum.inr ℓ) ≤ 1) :
    braceletProduct hS hbd hT hTri R hB C = bangleElement hS hbd hT hTri R hB C := by
  unfold braceletProduct bangleElement CompatibleCollection.bangleProd
  refine Finsupp.prod_congr fun c hc => ?_
  rcases c with γ | ℓ
  · rfl
  · have h1 : C.1 (Sum.inr ℓ) = 1 :=
      le_antisymm (hC ℓ) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hc))
    simp only [h1, pow_one, Sum.elim_inr]
    exact curveElement_bracelet_one hS hbd hT hTri R hB ℓ

/-- **One closed loop**: `k` copies of a loop have the element of the closed loop that runs `k`
times along it, whichever parametrisation `ζ` of the loop is taken. -/
theorem braceletProduct_single {ℓ : EssentialLoop (𝓡∂ 2) M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ℓ.IsParametrisation ζ) (k : ℕ)
    (hk : 1 ≤ k) :
    braceletProduct hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) k⟩ =
      curveElement hS hbd hT hTri R hB
        (Sum.inl (Sum.inr (Sum.inr (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩), 0))) := by
  simp only [braceletProduct, Finsupp.prod, Finsupp.support_single _ (Nat.pos_iff_ne_zero.1 hk),
    Finset.prod_singleton, Finsupp.single_eq_same]
  exact curveElement_bracelet hS hbd hT hTri R hB hζ k hk

/-- Putting two collections without common curves together multiplies their elements. -/
theorem braceletProduct_add (A B C : CompatibleCollection (𝓡∂ 2) M) (h : A.1 + B.1 = C.1)
    (hAB : Disjoint A.1.support B.1.support) :
    braceletProduct hS hbd hT hTri R hB C =
      braceletProduct hS hbd hT hTri R hB A * braceletProduct hS hbd hT hTri R hB B := by
  unfold braceletProduct
  rw [← h, Finsupp.prod_add_index_of_disjoint hAB]

/-- **The cluster monomials** of all seeds that mutations reach are elements of collections of arcs
of ideal triangulations. -/
theorem exists_braceletProduct_eq_monomial {S₁ : SemifieldSeed P F (Fin n)}
    (h₁ : S₀.Reachable S₁) (m : Fin n → ℕ) :
    ∃ (T₁ : Fin n → Arc (𝓡∂ 2) M) (C : CompatibleCollection (𝓡∂ 2) M),
      IsIdealTriangulation (Set.range T₁) ∧ C.1 = ∑ i, Finsupp.single (Sum.inl (T₁ i)) (m i) ∧
      braceletProduct hS hbd hT hTri R hB C = ∏ i, S₁.x i ^ m i := by
  obtain ⟨T₁, C, hT₁, hC, hprod⟩ :=
    Supplements.CurveElementTest.bangleElement_clusterMonomial hS hbd hT hTri R hB h₁ m
  refine ⟨T₁, C, hT₁, hC,
    (braceletProduct_eq_bangleElement hS hbd hT hTri R hB C fun ℓ => ?_).trans hprod⟩
  simp [hC, Finsupp.finsetSum_apply]

/-- **The `k`-th Chebyshev polynomial**: with principal coefficients a loop `ℓ` of multiplicity `k`
has `T k (x_ℓ)`, the coefficient being the product of the `y` of the arcs that `ℓ` crosses. -/
theorem braceletProduct_loop (hy : IsTropicalSemifield S₀.y) {ℓ : EssentialLoop (𝓡∂ 2) M} {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.RunsAround ℓ) (k : ℕ) (hk : 1 ≤ k) :
    braceletProduct hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) k⟩ =
      (Polynomial.dickson 1 (SemifieldSeed.coeff (∏ j, S₀.y (c.label j))) k).eval
        (curveElement hS hbd hT hTri R hB (Sum.inr ℓ)) := by
  simp only [braceletProduct, Finsupp.prod, Finsupp.support_single _ (Nat.pos_iff_ne_zero.1 hk),
    Finset.prod_singleton, Finsupp.single_eq_same]
  exact curveElement_bracelet_principal hS hbd hT hTri R hB hy hc k hk

end General

open AnnulusBand in
/-- **The annulus with principal coefficients.** Two copies of an arc of the triangulation have the
square of its variable. A loop has `u` with `x₀ x₁ u = x₀² + y₁ + y₀ y₁ x₁²`. Two copies of it are
one closed loop, which runs twice along it, with a Laurent polynomial that has no minus sign: it is
`u² - 2 y₀ y₁`, and not `u²`. -/
theorem exists_annulus_braceletProduct : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : (seed gens).B = R.matrix) (ℓ : EssentialLoop (𝓡∂ 2) M),
    let a := (seed gens).x 0
    let b := (seed gens).x 1
    let y : Fin 2 → AnnulusBand.F := fun i => SemifieldSeed.coeff (gens i)
    let x := braceletProduct hS hbd hT hTri R hB
    ∀ C, (C.1 = 0 → x C = 1) ∧ (C.1 = Finsupp.single (Sum.inl (T 0)) 2 → x C = a ^ 2) ∧
      (C.1 = Finsupp.single (Sum.inr ℓ) 1 → a * b * x C = a ^ 2 + (y 1 + y 0 * y 1 * b ^ 2)) ∧
      (C.1 = Finsupp.single (Sum.inr ℓ) 2 → (a * b) ^ 2 * x C =
        a ^ 4 + 2 * y 1 * a ^ 2 + y 1 ^ 2 + 2 * y 0 * y 1 ^ 2 * b ^ 2 +
          y 0 ^ 2 * y 1 ^ 2 * b ^ 4) := by
  obtain ⟨S, _, _, _, _, _, _, _, o, M, T, hS, hbd, hT, hTri, R, hB, ℓ, p, q, β, hy, hu, h2, -⟩ :=
    exists_annulus_bracelets
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, o, M, T, hS, hbd, hT, hTri, R, hB, ℓ, ?_⟩
  intro a b y x C
  obtain ⟨m, hm⟩ := C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (rfl : m = _)
    rfl
  · rintro (rfl : m = _)
    simp only [x, braceletProduct, Finsupp.prod, Finsupp.support_single _ two_ne_zero,
      Finset.prod_singleton, Finsupp.single_eq_same, curveElement_arc, a]
  · rintro (rfl : m = _)
    simp only [x, braceletProduct, Finsupp.prod, Finsupp.support_single _ one_ne_zero,
      Finset.prod_singleton, Finsupp.single_eq_same, curveElement_bracelet_one]
    simpa [y, map_mul] using hu
  · rintro (rfl : m = _)
    simp only [x, braceletProduct, Finsupp.prod, Finsupp.support_single _ two_ne_zero,
      Finset.prod_singleton, Finsupp.single_eq_same]
    rw [h2]
    simp only [map_mul] at hu ⊢
    have hu' : a * b * curveElement hS hbd hT hTri R hB (Sum.inr ℓ) =
      a ^ 2 + (y 1 + y 0 * y 1 * b ^ 2) := hu
    have e := congrArg (· ^ 2) hu'
    linear_combination e

end FurtherTheorems.SurfaceBases.Test

namespace Supplements.SurfaceBasesTest

open scoped Manifold ContDiff
open ClusterAlgebra Cluster FurtherTheory MarkedSurface MarkedSurface.CurveElementTest
  MarkedSurface.CollectionTest FurtherTheorems.SurfaceBases FurtherTheorems.SurfaceBases.Test Polynomial

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- **The source's table of bracelets, and bangles as positive combinations of bracelets**: with
principal coefficients `1` to `6` copies of a loop have the polynomials of the table in the element
`x` of the loop and the product `Y` of the `y` of the arcs that it crosses, and the bangle of `k`
copies is a positive combination of these elements. -/
theorem braceletProduct_table (hy : IsTropicalSemifield S₀.y) {ℓ : EssentialLoop (𝓡∂ 2) M} {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.RunsAround ℓ) :
    let x := curveElement hS hbd hT hTri R hB (Sum.inr ℓ)
    let Y : F := SemifieldSeed.coeff (∏ j, S₀.y (c.label j))
    let bracelet := fun k =>
      braceletProduct hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) k⟩
    (fun k : Fin 6 => bracelet (k + 1)) =
        ![x, x ^ 2 - 2 * Y, x ^ 3 - 3 * x * Y, x ^ 4 - 4 * x ^ 2 * Y + 2 * Y ^ 2,
          x ^ 5 - 5 * x ^ 3 * Y + 5 * x * Y ^ 2,
          x ^ 6 - 6 * x ^ 4 * Y + 9 * x ^ 2 * Y ^ 2 - 2 * Y ^ 3] ∧
      ∀ k, bangleElement hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) k⟩ =
        ∑ j ∈ Finset.range (k / 2 + 1), k.choose j * Y ^ j * bracelet (k - 2 * j) := by
  intro x Y bracelet
  have key : ∀ k, bracelet k = if k = 0 then 1 else (dickson 1 Y k).eval x := fun k => by
    split_ifs with hk
    · simp [bracelet, braceletProduct, hk]
    · exact braceletProduct_loop hS hbd hT hTri R hB hy hc k (Nat.pos_of_ne_zero hk)
  refine ⟨funext fun k => ?_, fun k => (bangle_loop _ _ ℓ k).trans
    ((pow_eq_sum_dickson Y x k).trans (Finset.sum_congr rfl fun j hj => ?_))⟩
  · rw [key, if_neg (Nat.succ_ne_zero _)]
    generalize x = x, Y = Y
    fin_cases k <;> simp [dickson_add_two] <;> ring
  · have := Finset.mem_range.1 hj
    rw [key]
    congr 2
    exact propext (by omega)

/-- **The coefficient one.** Without coefficients `k` copies of a loop have the `k`-th Chebyshev
polynomial with the coefficient one. -/
theorem braceletProduct_loop_of_subsingleton [Subsingleton P] (ℓ : EssentialLoop (𝓡∂ 2) M) (k : ℕ)
    (hk : 1 ≤ k) : braceletProduct hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) k⟩ =
      (dickson 1 1 k).eval (curveElement hS hbd hT hTri R hB (Sum.inr ℓ)) := by
  obtain ⟨d, c, hc⟩ := ℓ.exists_runsAround R
  obtain ⟨s, a, -, -, h⟩ := curveElement_turned hS hbd hT hTri R hB hc
  have hζ := ℓ.exists_isParametrisation.choose_spec
  rw [braceletProduct_single hS hbd hT hTri R hB hζ k hk, h _ hζ k hk, Subsingleton.elim (a k) 1,
    Subsingleton.elim ((∏ j, S₀.y (c.label j)) / s ^ 2) 1, map_one, one_mul]

/-- With principal coefficients the coefficient one gives another element for two copies of any
loop. -/
theorem braceletProduct_ne (hy : IsTropicalSemifield S₀.y) (ℓ : EssentialLoop (𝓡∂ 2) M) :
    braceletProduct hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inr ℓ) 2⟩ ≠
      curveElement hS hbd hT hTri R hB (Sum.inr ℓ) ^ 2 - 2 := by
  obtain ⟨d, c, hc⟩ := ℓ.exists_runsAround R
  have hinj := S₀.algebraicIndependent.algebraMap_injective
  have h0 : (2 : F) ≠ 0 := fun h0 => by
    have e := congrArg (MonoidAlgebra.lift ℤ ℤ _ (1 : P →* ℤ))
      (hinj (a₁ := 2) (a₂ := 0) (by rw [map_ofNat, map_zero, h0]))
    rw [map_ofNat, map_zero] at e
    norm_num at e
  intro h
  rw [braceletProduct_loop hS hbd hT hTri R hB hy hc 2 one_le_two, dickson_two] at h
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_ofNat, Nat.cast_one,
    eval_one] at h
  refine prod_ne_one hy c.label (J := Finset.univ) ⟨⟨0, hc.1.1⟩, Finset.mem_univ _⟩
    (MonoidAlgebra.of_injective (hinj ((mul_left_cancel₀ h0 ?_).trans (map_one _).symm)))
  show 2 * SemifieldSeed.coeff _ = 2 * 1
  linear_combination -h

/-- **The leading terms of collections**: with principal coefficients every collection of arcs and
bracelets has one. -/
theorem hasLeadingTerm_braceletProduct (hy : IsTropicalSemifield S₀.y)
    (C : CompatibleCollection (𝓡∂ 2) M) :
    HasLeadingTerm S₀ (braceletProduct hS hbd hT hTri R hB C) := by
  obtain ⟨h1, hmul, hpow⟩ := hasLeadingTerm_mul S₀
  refine Finset.prod_induction _ _ hmul h1 fun c hc => ?_
  rcases c with γ | ℓ
  · exact hpow _ ((hasLeadingTerm_curveElement hS hbd hT hTri R hB hy).1 (Sum.inl γ)) _
  · exact hasLeadingTerm_bracelet hS hbd hT hTri R hB hy ℓ _
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hc))

/-- **The elements of collections lie in the cluster algebra** if at least two points are marked. -/
theorem braceletProduct_mem_clusterAlgebra (hM : 2 ≤ M.card) (C : CompatibleCollection (𝓡∂ 2) M) :
    braceletProduct hS hbd hT hTri R hB C ∈ S₀.clusterAlgebra := by
  have key := CurveElementTest.curveElement_mem_clusterAlgebra hS hbd hT hTri R hB hM
  refine prod_mem fun c _ => ?_
  rcases c with γ | ℓ
  exacts [pow_mem (key _) _, key _]

end Supplements.SurfaceBasesTest

end
