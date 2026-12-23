/-
Tests for `Canon.FurtherNotions.QuadraticCorrection`.
-/
import Canon.FloerAnalysis.SpinCFour.Sanity
import Canon.Kirby.TwoHandlebody.Sanity
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.SphereCircle
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.TwoFillings
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.TwoHandlebody
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Unique
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.InstantonFloer.Closed.SphereFrame
import Canon.Lemmas.Kirby.OrientedTube
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Basic
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.ConnectingLift
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.SurgeryProducts
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Comparison
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Products
import Canon.FurtherNotions.QuadraticCorrection
import Canon.CGP.QuadraticLinking.Sanity
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.DualClass
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SelfLinking

/-!
# Tests for the quadratic correction function and the products in 4-manifolds

The products:

* failing examples: a manifold with products is compact, so Euclidean space has none; the products
  of a class of `S² × S¹` are not those of the same class for the conjugate structure;
* properties: the products for conjugate structures and for multiples of a class, the first one as
  minus a self-linking number of the 3-manifold, and both as functions of the structure and the
  class, up to multiples of `a²` and of `a`;
* value: at the class `0` of `H¹(M; ℂ/ℤ)` they are integers of the same parity;
* examples: the 3-sphere, the boundary of the ball, and `S² × S¹`, the boundary of `S² × D²`.

The correction function, which has its own tests as `CGP.IsQuadraticLinkingValue`:

* property: there is at most one value;
* value: formula (27), for the products of any surgery presentation;
* examples: the 3-sphere and `S² × S¹`.
-/

namespace FurtherNotions

open AlgebraicTopology ComparisonTheorems.QuadraticLinking CGP.IsQuadraticLinkingValue
  FloerTheory.NegativeDefinite Metric QuadraticCorrection
open scoped Manifold ContDiff

section Products

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {σ : SmoothEulerStructure (𝓡 3) M}
  {a p r : ℂ} {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}

/-- Property. A manifold with products is compact, as the boundary of a handlebody. -/
theorem HasSurgeryProducts.compactSpace (h : HasSurgeryProducts o σ u p r) : CompactSpace M := by
  obtain ⟨n, L, W, _, _, _, oW, j, S, c, x, z, hW, -, hσ, -⟩ := h
  have := hW.compact_finrank.2.1
  exact hσ.1.2.1.compactSpace

/-- Failing example. Euclidean space has no products. -/
theorem not_hasSurgeryProducts_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (σ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (u : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 3)) (ℂ ⧸ AddSubgroup.zmultiples a) 1) :
    ¬ HasSurgeryProducts o σ u p r := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- Property. The conjugate complex spin structure has the opposite Chern class. -/
theorem hasSurgeryProducts_conj_iff [TopologicalSpace.MetrizableSpace M] :
    HasSurgeryProducts o σ.conj u p r ↔ HasSurgeryProducts o σ u p (-r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.conj
    rwa [SmoothEulerStructure.conj_conj_of_boundaryless] at h1
  · have h1 := h.conj
    rwa [neg_neg] at h1

/-- Property. The first product is quadratic in the class and the second one is linear. -/
theorem HasSurgeryProducts.zsmul (h : HasSurgeryProducts o σ u p r) (k : ℤ) :
    HasSurgeryProducts o σ (k • u) (k ^ 2 * p) (k * r) :=
  h.map (f := k • AddMonoidHom.id _) (fun t => by simp) fun x γ => by simp

/-- Property. The first product is minus a self-linking number: if the complex cochain `v` lifts a
cocycle of the class `u` and `μ` is a fundamental cycle of `M`, it is `-(δv ⌣ v)[μ]` up to multiples
of `a²`. -/
theorem HasSurgeryProducts.exists_eq_sub (h : HasSurgeryProducts o σ u p r)
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    (hw : Submodule.Quotient.mk w = u) {v : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ n : ℤ, p = n * a ^ 2 - Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v) μ := by
  subst hw
  have := h.compactSpace
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, x, hz, hj, hσ, -, hx, rfl, -⟩ :=
    exists_filling_of_hasSurgeryProducts h
  obtain ⟨m, -, hm, -⟩ := exists_products_eq hj hσ.1.1 hz hx hv hμ (c := 0) (map_zero _)
  exact ⟨m, hm⟩

/-- Property. On a connected manifold with a positive frame the structure `σ` and the class in
`H¹(M; ℂ/aℤ)` determine the products up to multiples of `a²` and of `a`, whatever the surgery
presentation, the complex spin structure of the 4-manifold and the lift are. -/
theorem HasSurgeryProducts.exists_eq_add [T2Space M] [ConnectedSpace M] {p' r' : ℂ}
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) (h : HasSurgeryProducts o σ u p r)
    (h' : HasSurgeryProducts o σ u p' r') :
    ∃ m n : ℤ, p = p' + m * a ^ 2 ∧ r = r' + n * a := by
  have := h.compactSpace
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, x, hz, hj, hσ, hc, hx, rfl, rfl⟩ :=
    exists_filling_of_hasSurgeryProducts h
  obtain ⟨W', _, _, _, _, _, oW', z', j', S', c', x', hz', hj', hσ', hc', hx', rfl, rfl⟩ :=
    exists_filling_of_hasSurgeryProducts h'
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  choose v hv using fun s => QuotientAddGroup.mk_surjective (w.1 s)
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  obtain ⟨m, n, hm, hn⟩ :=
    exists_products_eq hj hσ.1.1 hz hx hv hμ (mem_relativeCocycles_iff.1 c.2).2
  obtain ⟨m', n', hm', hn'⟩ :=
    exists_products_eq hj' hσ'.1.1 hz' hx' hv hμ (mem_relativeCocycles_iff.1 c'.2).2
  obtain ⟨k, hk⟩ := exists_cochainCup_chernClass_eq he hj hσ hc hj' hσ' hc' hv hμ.boundary_eq_zero
  refine ⟨m - m', n - n' + k, ?_, ?_⟩
  · rw [intersection, intersection, hm, hm']
    push_cast
    ring
  · rw [intersection, intersection, hn, hn', hk]
    push_cast
    ring

/-- The sum of all entries of a symmetric integral matrix has the parity of its trace. -/
private theorem even_sum_sub_sum_diag {m : ℕ} (f : Fin m → Fin m → ℤ) (hf : ∀ i j, f i j = f j i) :
    Even (∑ i, ∑ j, f i j - ∑ i, f i i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih (fun i j => f i.succ j.succ) fun i j => hf _ _
    refine ⟨t + ∑ j : Fin m, f 0 j.succ, ?_⟩
    have h : ∑ i : Fin m, f i.succ 0 = ∑ i : Fin m, f 0 i.succ :=
      Finset.sum_congr rfl fun i _ => hf _ _
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib, h]
    linarith

/-- Value. The products at the class `0` of `H¹(M; ℂ/ℤ)` are integers of the same parity: `x` is
then integral on the discs across the handles, and the Chern class has the parity of the framing on
every handle. -/
theorem HasSurgeryProducts.exists_int
    (h : HasSurgeryProducts o σ
      (0 : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1) p r) :
    ∃ m n : ℤ, p = m ∧ r = n ∧ Even (m - n) := by
  obtain ⟨n, L, W, _, _, _, oW, j, S, c, x, z, hW, hj, -, hc, ⟨g, v, hg, hv, hx⟩, hz, hp, hr⟩ := h
  obtain ⟨T, hT, -, φ, b, η, hd⟩ := hW.exists_preservesOrientation
  have hβ : ∀ i, ∃ k : ℤ, crossValue φ x.1 i = k := fun i => by
    let D := (QuadraticCorrection.ballMap φ).comp (crossDisc T i 2)
    have hD : ∀ w, D (discRim w) ∈ Set.range j := fun w => by
      rw [hj.2.2.1]
      show QuadraticCorrection.ballMap φ _ ∈ _
      rw [ballMap_apply hd]
      refine ball_mem_boundary (SpinSurface.isHandleMaps hd) (T.apply_mem_exterior_iff.2 ?_)
      rw [norm_mul, show ‖((discRim w : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 from Circle.norm_coe _]
      norm_num
    choose μ hμ using hD
    have hμc : Continuous μ := hj.2.1.isInducing.continuous_iff.2
      ((continuous_congr hμ).2 (by fun_prop))
    have e := coe_discValue_eq_evalLoop (D := D) (μ := ⟨μ, hμc⟩) hg hx fun w => (hμ w).symm
    rw [hv, map_zero] at e
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 e)
    exact ⟨k, hk.symm.trans (by simp)⟩
  choose k hk using hβ
  rw [linearCombination_cochainCup_self hT hd hz] at hp
  rw [linearCombination_cochainCup_intCast hT hd hz _ (mem_relativeCocycles_iff.1 c.2).2] at hr
  refine ⟨∑ j, ∑ i, k j * framedLinkingMatrix T j i * k i, ∑ j, capValue φ c.1 j * k j, ?_, ?_, ?_⟩
  · simp [hp, hk]
  · simp [hr, hk]
  · have h1 := even_sum_sub_sum_diag (fun j i => k j * framedLinkingMatrix T j i * k i)
      fun j i => by
        rw [framedLinkingMatrix, (Knot.Link.linkingMatrix_isSymm _ _).apply]
        ring
    have h2 : Even (∑ j, (k j * framedLinkingMatrix T j j * k j - capValue φ c.1 j * k j)) :=
      Finset.even_sum _ fun j _ => by
        obtain ⟨t, ht⟩ := even_capValue_sub_framedLinkingMatrix hT hd hc j
        obtain ⟨s, hs⟩ := Int.even_mul_pred_self (k j)
        refine ⟨framedLinkingMatrix T j j * s - t * k j, ?_⟩
        linear_combination framedLinkingMatrix T j j * hs - k j * ht
    rw [Finset.sum_sub_distrib] at h2
    have h3 := h1.add h2
    rwa [sub_add_sub_cancel] at h3

section Correction

variable [T2Space M] [CompactSpace M] {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}
  {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- Value: formula (27).  The products of a surgery presentation at `ω` give the value
`-(1/8) p - (1/4) r`. -/
theorem HasSurgeryProducts.isQuadraticCorrection (h : HasSurgeryProducts o σ w p r) :
    IsQuadraticCorrection o σ w
      ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := Manifold.metrizableSpace (𝓡 3) M
  obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
  obtain ⟨u, hu, hd⟩ := exists_isPoincareDual_halfHomology hy
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, x, hz, hj, hσ, hc, hx, hp, hr⟩ :=
    exists_filling_of_hasSurgeryProducts (h.conj.map (f := half) (k := 1 / 2)
      (fun t => congrArg _ (mul_comm t (1 / 2))) hu)
  refine ⟨y, hy, W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, u, x, hz, hj, hσ, hc, hd, hx,
    congrArg _ ?_⟩
  rw [← hp, ← hr]
  ring

/-- Property. A closed manifold with a positive frame has at most one value at each class. -/
theorem subsingleton_setOf_isQuadraticCorrection [Nonempty M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) : {ψ | IsQuadraticCorrection o σ w ψ}.Subsingleton :=
  fun _ h _ h' => CGP.IsQuadraticLinkingValue.unique he h h'

/-- Value: formula (27).  So the products of any surgery presentation at `ω` tell whether `ψ` is the
value. -/
theorem HasSurgeryProducts.isQuadraticCorrection_iff_of_isPositiveFrame [Nonempty M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) (h : HasSurgeryProducts o σ w p r) :
    IsQuadraticCorrection o σ w ψ ↔
      ψ = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  ⟨fun h' => subsingleton_setOf_isQuadraticCorrection he h' h.isQuadraticCorrection,
    fun h' => h' ▸ h.isQuadraticCorrection⟩

end Correction

end Products

section Sphere

/-- Example. The closed 4-ball, the handlebody of the link without components, bounds the
3-sphere, and gives the products `0` and `0` for every structure and the class `0`. -/
theorem hasSurgeryProducts_sphere (a : ℂ)
    (σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HasSurgeryProducts (Manifold.sphereOrientation 3) σ
      (0 : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ℂ ⧸ AddSubgroup.zmultiples a) 1) 0 0 := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : (1 : ℕ) < 4)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hr 0 zero_le_one)
  obtain ⟨p, r, h⟩ := QuadraticCorrection.exists_hasSurgeryProducts (Manifold.sphereOrientation 3) σ
    (0 : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
  have h' : HasSurgeryProducts (Manifold.sphereOrientation 3) σ
      (0 : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ℂ ⧸ AddSubgroup.zmultiples a) 1) (0 ^ 2 * p) (0 * r) :=
    h.map (f := 0) (k := 0) (fun t => by simp) fun x γ => by simp
  simpa using h'

/-- Example. On the 3-sphere the correction function has the value `0`, and no other. -/
theorem isQuadraticCorrection_sphere_iff
    {σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {w : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} :
    IsQuadraticCorrection (Manifold.sphereOrientation 3) σ w ψ ↔ ψ = 0 := by
  have := subsingleton_singularCohomology_one_sphere (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (n := 3) (by norm_num)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain rfl := Subsingleton.elim w 0
  simpa using (hasSurgeryProducts_sphere 2 σ).isQuadraticCorrection_iff_of_isPositiveFrame
    (FloerAnalysis.isPositiveFrame_frameMap InstantonFloer.Closed.sphereModel) (ψ := ψ)

end Sphere

section SphereCircle

open SphereDisc

/-- Example. The product of the 2-sphere and the disc, the handlebody of the unknot with framing
zero, bounds `S² × S¹`, and gives the products `0` and `2t` for the class `-[∂θ]` of minus the
velocity `∂θ` of the circles and the class with the value `t` on the circles. -/
theorem hasSurgeryProducts_sphereCircle (a t : ℂ) :
    HasSurgeryProducts BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) (circleClass a t) 0
      (2 * t) := by
  obtain ⟨L, S, c, x, z, hL, hj, hσ, hc, hx, hz, hp, hr⟩ := exists_products a t
  exact ⟨1, L, Filling, _, _, inferInstance, _, boundaryIncl, S, c, x, z, hL, hj, hσ, hc, hx, hz,
    hp, hr⟩

/-- Failing example. For the class of `S² × S¹` with the value `1/4` on the circles the structure
`-[∂θ]` has the products `0` and `1/2`, but its conjugate has not. -/
theorem not_hasSurgeryProducts_sphereCircle_conj :
    ¬ HasSurgeryProducts BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField).conj
      (circleClass 2 (1 / 4)) 0 (1 / 2) := fun h => by
  have := connectedSpace_sphereCircle
  obtain ⟨e, he⟩ := exists_isPositiveFrame_sphereCircle
  obtain ⟨-, n, -, hn⟩ := (hasSurgeryProducts_sphereCircle 2 (1 / 4)).exists_eq_add he
    (hasSurgeryProducts_conj_iff.1 h)
  have h2 : ((2 * n - 1 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination -hn
  have := Int.cast_eq_zero.1 h2
  omega

/-- Example. On `S² × S¹`, with the class `[∂θ]` of the velocity of the circles, the correction
function has the value `t/2`, and no other, at the class with the value `t` on the circles. -/
theorem isQuadraticCorrection_sphereCircle_iff {t : ℂ} {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} :
    IsQuadraticCorrection BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_circleField) (circleClass 2 t) ψ ↔
        ψ = (t / 2 : ℂ) := by
  have := Manifold.metrizableSpace (𝓡 3) BordismB.SphereCircle.Carrier
  have := connectedSpace_sphereCircle
  obtain ⟨e, he⟩ := exists_isPositiveFrame_sphereCircle
  have h := hasSurgeryProducts_sphereCircle 2 t
  rw [← SmoothEulerStructure.conj_mk_eq_mk_neg isRelativeVectorField_circleField,
    hasSurgeryProducts_conj_iff] at h
  rw [h.isQuadraticCorrection_iff_of_isPositiveFrame he]
  ring_nf

end SphereCircle

end FurtherNotions

namespace Supplements

open AlgebraicTopology Metric FurtherNotions FurtherNotions.SphereDisc
open scoped Manifold ContDiff

/-- Example. The product `S² × S¹` bounds the handlebody of the unknot with framing zero.  For some
structure on it, the class with the value `t` on the circles has the products `0` and `2t`. -/
theorem exists_hasSurgeryProducts_sphere_prod_circle (a t : ℂ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N)
      (σ : SmoothEulerStructure (𝓡 3) N)
      (e : N ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (w : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples a) 1),
      (∀ y (μ : C(Circle, N)), (∀ z, e (μ z) = (y, z)) →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          (t : ℂ ⧸ AddSubgroup.zmultiples a)) ∧
      HasSurgeryProducts o σ w 0 (2 * t) := by
  refine ⟨_, _, _, inferInstance, _, _, BordismB.SphereCircle.prod, circleClass a t,
    fun y μ hμ => ?_, hasSurgeryProducts_sphereCircle a t⟩
  rw [show μ = circleAt y from ContinuousMap.ext fun z =>
    (BordismB.SphereCircle.prod.symm_apply_apply (μ z)).symm.trans (congrArg _ (hμ z))]
  exact evalLoop_circleClass a t y

end Supplements
