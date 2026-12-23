/-
Two four-manifolds of equal signature and Euler characteristic with different state sums.
-/
import Canon.Bridge.Proofs.CraneYetter.Existence
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.CraneYetter.VecGTrivialCentre
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.SingularHomology.CircleProductSphere

/-!
# Crane–Yetter state sums of a non-modular category

The state sum of trivially braided `ℤ/2`-graded vector spaces is `2 ^ (b₀ - b₁ + b₂)`, so it is
`1` on `S¹ × S³` and `2` on `S¹ × (S¹ × S²)`.  Both manifolds, charted over `ℝ⁴`, are closed,
connected and oriented, and have signature and Euler characteristic zero.

## Main results

* `CraneYetter.Bridge.exists_fourManifold_stateSum_eq_one`,
  `CraneYetter.Bridge.exists_fourManifold_stateSum_eq_two`.
-/

open CategoryTheory AlgebraicTopology Module Metric TensorCat TensorCat.VecG
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

namespace CraneYetter.Bridge

/-- A closed connected oriented manifold over a boundaryless four-dimensional model whose
signature vanishes for every orientation gives one over `ℝ⁴` with a homeomorphic space. -/
theorem exists_euclidean_copy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (hE : finrank ℝ E = 4) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ConnectedSpace M] (o : Manifold.Orientation I M) (hs : Manifold.IsSignature 1 o 0) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : CompactSpace W) (_ : ConnectedSpace W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (o' : Manifold.Orientation (𝓡 4) W),
      Manifold.IsSignature 1 o' 0 ∧ Nonempty (M ≃ₜ W) := by
  obtain ⟨W, _, _, hW, ⟨Φ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace I hE ∞ M
  let h := Φ.toHomeomorph
  have hT : T2Space W := h.t2Space
  have hC : CompactSpace W := h.compactSpace
  have hS : SecondCountableTopology W := h.symm.isEmbedding.secondCountableTopology
  have : ConnectedSpace W := h.surjective.connectedSpace h.continuous
  obtain ⟨o', ho', -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (by norm_num) o Φ
  exact ⟨W, _, hT, hS, hC, inferInstance, _,
    hW, o', hs.map_diffeomorph Φ ho' (by rw [hE, finrank_euclideanSpace_fin]), ⟨h⟩⟩

variable (k : Type) [Field k] [CharZero k]

/-- The state sums of trivially braided `ℤ/2`-graded vector spaces on a space with the Betti
numbers `b₀, b₁, b₂` modulo two of `M` take one value. -/
theorem stateSum_eq_of_homeomorph {M : Type} [TopologicalSpace M] {b₀ b₁ b₂ : ℕ}
    (hb : finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) = b₀ ∧
        finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) = b₁ ∧
        finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) = b₂)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) 1 W] (h : M ≃ₜ W) {o : Manifold.Orientation (𝓡 4) W} {T : TriangulationB W}
    {z : k}
    (hz : IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) W o T z) :
    z = (2 : k) ^ ((b₀ : ℤ) - b₁ + b₂) := by
  rw [hz.eq_two_zpow_bettiModTwo, ← hb.1, ← hb.2.1, ← hb.2.2,
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of (ZMod 2) (ZMod 2)) 0 h).finrank_eq,
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of (ZMod 2) (ZMod 2)) 1 h).finrank_eq,
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of (ZMod 2) (ZMod 2)) 2 h).finrank_eq]

/-- The state sum of trivially braided `ℤ/2`-graded vector spaces exists on every triangulation
of class `C¹` of a closed oriented four-manifold, and there is such a triangulation. -/
theorem exists_isStateSum_vecGTrivial [IsAlgClosed k] {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    (o : Manifold.Orientation (𝓡 4) W) :
    (∃ T : TriangulationB W, T.IsOfClass (𝓡 4) 1) ∧
      ∀ T : TriangulationB W, T.IsOfClass (𝓡 4) 1 → ∃ z : k,
        IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) W o T z :=
  ⟨TriangulationB.exists_isOfClass_one, fun _ hT => exists_isStateSum_of_isOfClass
    (isPremodular_twist _) o finrank_euclideanSpace_fin hT⟩

/-- There is a closed connected oriented four-manifold of signature and Euler characteristic
zero on which every state sum of trivially braided `ℤ/2`-graded vector spaces is `1`. -/
theorem exists_fourManifold_stateSum_eq_one :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : CompactSpace W) (_ : ConnectedSpace W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (o : Manifold.Orientation (𝓡 4) W),
      Manifold.IsSignature 1 o 0 ∧ eulerCharacteristic W = 0 ∧
        ∀ (T : TriangulationB W) (z : k),
          IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) W o T z →
            z = 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := Manifold.pathConnectedSpace_sphere_succ (d := 3) (by norm_num)
  obtain ⟨W, _, _, _, _, _, _, _, o, ho, ⟨h⟩⟩ := exists_euclidean_copy ((𝓡 1).prod (𝓡 3))
    (by simp) (Surface.circleOrientation.prod (Manifold.sphereOrientation 3))
    (Manifold.isSignature_zero_circle_prod_sphereThree _)
  refine ⟨W, _, inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance, o,
    ho, ?_, fun T z hz => ?_⟩
  · rw [← eulerCharacteristic_eq_of_homotopyEquiv h.toHomotopyEquiv]
    exact Manifold.eulerCharacteristic_circle_prod_sphereThree
  · rw [stateSum_eq_of_homeomorph k
      (SingularHomology.finrank_homology_circle_prod_sphereThree (ZMod 2)) h hz]
    norm_num

/-- There is a closed connected oriented four-manifold of signature and Euler characteristic
zero on which every state sum of trivially braided `ℤ/2`-graded vector spaces is `2`. -/
theorem exists_fourManifold_stateSum_eq_two :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : CompactSpace W) (_ : ConnectedSpace W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (o : Manifold.Orientation (𝓡 4) W),
      Manifold.IsSignature 1 o 0 ∧ eulerCharacteristic W = 0 ∧
        ∀ (T : TriangulationB W) (z : k),
          IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) W o T z →
            z = 2 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have := Manifold.pathConnectedSpace_sphere_succ (d := 2) (by norm_num)
  obtain ⟨W, _, _, _, _, _, _, _, o, ho, ⟨h⟩⟩ :=
    exists_euclidean_copy ((𝓡 1).prod ((𝓡 1).prod (𝓡 2))) (by simp)
      (Surface.circleOrientation.prod (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))
      (Manifold.isSignature_zero_circle_prod_circle_prod_sphereTwo _)
  refine ⟨W, _, inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance, o,
    ho, ?_, fun T z hz => ?_⟩
  · rw [← eulerCharacteristic_eq_of_homotopyEquiv h.toHomotopyEquiv]
    exact Manifold.eulerCharacteristic_circle_prod_circle_prod_sphereTwo
  · rw [stateSum_eq_of_homeomorph k
      (SingularHomology.finrank_homology_circle_prod_circle_prod_sphereTwo (ZMod 2)) h hz]
    norm_num

end CraneYetter.Bridge
