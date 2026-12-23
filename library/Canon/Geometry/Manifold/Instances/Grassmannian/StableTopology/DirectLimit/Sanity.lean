import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimit

namespace DirectLimitSanity

open Set Topology

/-- The standard inclusion `ℝ³ → ℝ^∞` is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5;
Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_ofEuclidean_three : Continuous (RealInfinity.ofEuclidean 3) :=
  RealInfinity.continuous_ofEuclidean 3

/-- The first coordinate `x ↦ x₀` is a continuous function on `ℝ^∞`, tested stage by stage
through the sequential colimit `ℝ^∞ = lim ℝᵏ`. On `ℝ⁰` it is `0`, on `ℝᵏ` (`k ≥ 1`) a coordinate.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5;
Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_coord_zero : Continuous fun x : RealInfinity ↦ x 0 := by
  refine RealInfinity.isSeqColimit_ofEuclidean.continuous_iff.2 fun k ↦ ?_
  have he : ((fun x : RealInfinity ↦ x 0) ∘ RealInfinity.ofEuclidean k) =
      fun y : EuclideanSpace ℝ (Fin k) ↦ if h : 0 < k then y ⟨0, h⟩ else 0 :=
    funext fun y ↦ RealInfinity.ofEuclidean_apply k y 0
  rw [he]
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact (EuclideanSpace.proj (⟨0, h⟩ : Fin k)).continuous
  · simp only [dif_neg h]
    exact continuous_const

/-- The stabilization `ℙ¹ = G₁(ℝ²) → ℙ² = G₁(ℝ³)`, `ℓ ↦ i(ℓ)` along the standard inclusion
`ℝ² ⊂ ℝ³`, is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5;
Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_stabilize_P1_P2 :
    Continuous fun ℓ : Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 ↦
      (⟨ℓ.1.map (EuclideanSpace.stageInclusion 2).toLinearMap,
        (rank_map_eq (EuclideanSpace.stageInclusion 2).injective ℓ.1).trans ℓ.2⟩ :
        Grassmannian ℝ (EuclideanSpace ℝ (Fin 3)) 1) :=
  Grassmannian.continuous_of_map _ (EuclideanSpace.stageInclusion 2).injective
    (EuclideanSpace.stageInclusion 2).continuous fun _ ↦ rfl

/-- The one-vector frame `(e₀)` of `ℝ²`: `e₀ ≠ 0`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5;
Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem linearIndependent_e₀ :
    LinearIndependent ℝ fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  linearIndependent_unique_iff.2 (by simp)

/--
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5;
Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem toBO_span_e₀ :
    (Grassmannian.toBO (StiefelManifold.span ⟨_, linearIndependent_e₀⟩)).1 =
        Submodule.span ℝ {RealInfinity.ofEuclidean 2 (EuclideanSpace.single 0 1)} ∧
      (Grassmannian.toBO (StiefelManifold.span ⟨_, linearIndependent_e₀⟩)).1 ≠ ⊥ := by
  have h := congrArg Subtype.val (Grassmannian.toBO_span ⟨_, linearIndependent_e₀⟩)
  refine ⟨h.trans ?_, ?_⟩
  · simp [StiefelManifold.span, Set.range_comp]
  · rw [h]
    simp only [StiefelManifold.span, Function.comp_def, Set.range_const, ne_eq,
      Submodule.span_singleton_eq_bot]
    intro h0
    have h1 := congrArg (fun x : RealInfinity ↦ x 0) h0
    simp only [RealInfinity.ofEuclidean_apply] at h1
    simp only [Nat.ofNat_pos, dif_pos, PiLp.single_apply] at h1
    exact one_ne_zero (h1.trans (show (0 : RealInfinity) 0 = 0 from rfl))

/-- The inclusion `G₂(ℝ³) → G₂(ℝ^∞) = BO(2)` is continuous for the quotient topology.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_toBO_two_three :
    Continuous (Grassmannian.toBO (n := 2) (k := 3)) :=
  (Grassmannian.isSeqColimit_toBO 2).continuous 3

/-- The print's special case: the infinite projective space `ℙ^∞ = G₁(ℝ^∞)` is the direct limit of
the sequence `ℙ⁰ ⊂ ℙ¹ ⊂ ℙ² ⊂ ⋯`, `ℙᵏ = G₁(ℝ^{1+k})`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5, Example 4.11.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem projectiveSpace_isSeqColimit :
    IsSeqUnion (fun k ↦ Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + k))) 1)
      fun k ↦ Grassmannian.toBO (n := 1) (k := 1 + k) :=
  Grassmannian.isSeqColimit_toBO_add 1

/-- For every linear subspace `S ⊆ ℝ^∞` (closed or not: in `ℝ^∞` all are), the `n`-planes lying in
`S` form a closed subset of `BO(n)`: the stage criterion reduces it to the planes of `ℝ^{n+k}`
lying in the subspace `ι⁻¹(S)`, closed since `ℝ^{n+k}` is finite-dimensional.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isClosed_setOf_le (n : ℕ) (S : Submodule ℝ RealInfinity) :
    IsClosed {L : BO n | L.1 ≤ S} := by
  refine (BO.isClosed_iff _).2 fun k ↦ ?_
  let T := S.comap (RealInfinity.ofEuclidean (n + k))
  have hT : IsClosed (T : Set (EuclideanSpace ℝ (Fin (n + k)))) :=
    Submodule.closed_of_finiteDimensional T
  refine isClosed_coinduced.2 ?_
  have he : StiefelManifold.span ⁻¹' (Grassmannian.toBO ⁻¹' {L : BO n | L.1 ≤ S}) =
      (Subtype.val : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n → _) ⁻¹'
        {x | ∀ i, x i ∈ T} := by
    ext v
    simp only [mem_preimage, Set.mem_ofPred_eq, Grassmannian.toBO, StiefelManifold.span,
      Submodule.map_le_iff_le_comap, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]
    rfl
  rw [he]
  refine IsClosed.preimage continuous_subtype_val ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ hT.preimage (continuous_apply i)

/-- `ℙ¹ ⊂ ℙ^∞`: the lines of `ℝ^∞` lying in `ℝ² = ι₂(ℝ²)` form a closed subset of `BO(1)`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isClosed_P1_in_Pinfty :
    IsClosed {L : BO 1 | L.1 ≤ LinearMap.range (RealInfinity.ofEuclidean 2)} :=
  isClosed_setOf_le 1 _

/-- The lines of `ℝ^∞` NOT lying in `ℝ²` form an open subset of `BO(1)`: the open-set criterion,
stage by stage.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_not_le_R2 :
    IsOpen {L : BO 1 | ¬ L.1 ≤ LinearMap.range (RealInfinity.ofEuclidean 2)} := by
  refine (BO.isOpen_iff _).2 fun k ↦ ?_
  have h := ((BO.isClosed_iff _).1 isClosed_P1_in_Pinfty k).isOpen_compl
  exact h

/-- The Grassmannian `G₂(ℝ⁴)` of `2`-planes in `ℝ⁴` is locally compact.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Corollary 3.3; Bauer,
Characteristic classes in topology, geometry, and algebra, 3.1.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem locallyCompactSpace_G2_R4 :
    LocallyCompactSpace (Grassmannian ℝ (EuclideanSpace ℝ (Fin 4)) 2) :=
  Grassmannian.locallyCompactSpace_euclidean 2 4

/-- For lines: `BO(1) × ℝ¹` is the direct limit of `ℙᵏ × ℝ¹`.


Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isSeqColimit_BO_one_prod_line :
    IsSeqUnion (fun k ↦ Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + k))) 1 ×
        EuclideanSpace ℝ (Fin 1))
      fun k ↦ Prod.map (Grassmannian.toBO (n := 1) (k := 1 + k))
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
  BO.isSeqColimit_prod 1 (EuclideanSpace ℝ (Fin 1))

/-- A set of `BO(1) × ℝ¹` is open when it is open on every stage `ℙᵏ × ℝ¹`: the lines off `ℝ²`
paired with the open unit ball of `ℝ¹`, tested stage by stage.


Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_not_le_R2_prod_ball :
    IsOpen ({L : BO 1 | ¬ L.1 ≤ LinearMap.range (RealInfinity.ofEuclidean 2)} ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  refine (isSeqColimit_BO_one_prod_line.isOpen_iff _).2 fun k ↦ ?_
  rw [Set.preimage_prod_map_prod]
  exact ((BO.isOpen_iff _).1 isOpen_not_le_R2 k).prod Metric.isOpen_ball

end DirectLimitSanity
