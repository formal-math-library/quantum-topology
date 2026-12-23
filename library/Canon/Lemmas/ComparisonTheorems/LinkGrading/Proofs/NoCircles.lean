/-
The two normalisations of the gradings of a diagram of a knot without circles.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatNonzero
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Normalisation
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.EulerCharacteristic
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Assembly

/-!
# Diagrams without circles

A knot with a diagram of genus zero has a diagram of genus one with one generator.  On both the
differentials vanish and the normalised gradings are zero, so the hat homologies agree in every
bidegree.  So if the Euler characteristic of the diagrams of the knot with circles is given by its
Alexander polynomial, so is that of the diagram without circles, and the two normalisations of its
gradings agree.

## Main results

* `ComparisonTheorems.LinkGrading.exists_gradedEulerChar_eq_of_genus_zero`: the Euler characteristic.
* `ComparisonTheorems.LinkGrading.normalisationsAgree_of_genus_zero`: the comparison.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link Metric
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (hcore : ∀ P : LinkPointed 1, P.IsDiagramOfLink (Manifold.sphereOrientation 3) K id →
    P.D.IsAdmissible → ∀ A : NearlySymmetricData P.D,
      Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)) →
      A.HoldsForGenericPath fun J =>
        NormalisationsAgree K (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J id)
  {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hL : Manifold3.IsLinkDiagram 0 1 H₁ H₂ α β w z K)
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (a b : Fin 0 → Set S) {w' z' : Fin 1 → S}
  (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1 H₁ H₂ α β w ι)
  (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
  (J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

include hcore hL hc hwz

/-- **Without circles** the Euler characteristic of the hat homology, for the zero gradings, is
given by the Alexander polynomial of the knot. -/
theorem exists_gradedEulerChar_eq_of_genus_zero :
    ∃ (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) (ε : ℤˣ), K.IsSymmetrizedAlexanderPolynomial Δ ∧
      Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J
          (isRelativeGrading_of_isGrading (isGrading_zero_of_genus_zero a b w' z' J)) e s) =
        (ε : ℤ) • eulerPolynomial id Δ := by
  classical
  -- the genus one diagram of the knot
  have hone : ∀ (v : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ![v 0] = v := fun v =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hK : IsKnotFilteredComplex.IsDiagramOf (fun i : Fin 0 => (i.elim0 : Set S))
      (fun i : Fin 0 => (i.elim0 : Set S)) (w' 0) (z' 0) K := by
    refine ⟨H₁, H₂, α, β, ι, ?_, ?_, fun k => k.elim0, fun k => k.elim0⟩
    · rw [(hwz 0).1, (hwz 0).2, hone, hone]
      exact FloerAnalysis.Grid.isKnotDiagram_of_isLinkDiagram hL
    · rw [(hwz 0).1, hone]
      exact hc
  obtain ⟨D, zD, hk, -, hD, hadm, hsub⟩ :=
    FloerAnalysis.Grid.exists_isKnotDiagramOf_genus_one_of_isDiagramOf hK
  obtain ⟨AD⟩ := Diag.nonempty_analyticData D
  set i₀ : Fin D.k := ⟨0, by omega⟩
  obtain ⟨JD, ⟨⟨M, A⟩, hMA, -⟩, hχ⟩ :=
    FloerAnalysis.Grid.exists_of_holdsForGenericPath AD.toNearlySymmetricData
      (hcore (LinkPointed.ofKnot D hk i₀ zD) (LinkPointed.isDiagramOfLink_ofKnot hk i₀ hD) hadm
        AD.toNearlySymmetricData AD.disjoint_closure)
  obtain ⟨Δ, hΔ⟩ := exists_isSymmetrizedAlexanderPolynomial le_rfl K
  obtain ⟨hrel, hmem⟩ := (hχ Δ _ _ hΔ rfl rfl).1 M A hMA
  obtain ⟨ε, hε⟩ := mem_pair_neg_iff.1 hmem
  -- both complexes have one generator in bidegree zero
  obtain ⟨-, hhat, ⟨x₁⟩, hM0, hA0⟩ := OneGenerator.eq_zero hMA
  obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter a b
  let σ : D.Generator ≃ ↥(torus a ∩ torus b) :=
    { toFun := fun _ => hu.default
      invFun := fun _ => x₁
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun y => (hu.uniq y).symm }
  refine ⟨Δ, ε, hΔ, hε ▸ finsum_congr fun p => ?_⟩
  have e : Nonempty (hatHomology JD hrel p.1 p.2 ≃ₗ[ZMod 2] hatHomology J
      (isRelativeGrading_of_isGrading (isGrading_zero_of_genus_zero a b w' z' J)) p.1 p.2) := by
    rw [hatHomology_eq_model, hatHomology_eq_model]
    exact ⟨bigradedHomologyEquiv σ (fun x => (hM0 x).symm) (fun x => (hA0 x).symm) (fun c =>
      (congrArg _ (LinearMap.congr_fun hhat c)).trans ((map_zero _).trans
        (LinearMap.congr_fun (hatFloerDifferential_eq_zero_of_genus_zero a b w' z' J) _).symm))
      p.1 p.2⟩
  exact congrArg (fun m : ℕ => AddMonoidAlgebra.single p.2 ((p.1.negOnePow : ℤ) * (m : ℤ)))
    e.some.finrank_eq.symm

/-- **The two normalisations agree without circles.** -/
theorem normalisationsAgree_of_genus_zero : NormalisationsAgree K a b w' z' J id := by
  obtain ⟨Δ, ε, hΔ, hε⟩ := exists_gradedEulerChar_eq_of_genus_zero hcore hL a b hc hwz J
  obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter a b
  refine normalisationsAgree_of_isGrading (fun x y => ?_)
    (isGrading_zero_of_genus_zero a b w' z' J) hΔ hε ?_
  · exact ⟨Quot.mk _ ⟨PointModel.disk SymmetricProductSpace.mk,
        PointModel.isWhitneyDisk_disk SymmetricProductSpace.mk a b x y⟩, 0, fun _ => 0, fun _ => 0,
      (PointModel.hasClassMaslovIndex_iff _ a b _ 0).2 rfl,
      fun i => (PointModel.hasClassMultiplicity_iff _ a b _ _ 0).2 rfl,
      fun i => (PointModel.hasClassMultiplicity_iff _ a b _ _ 0).2 rfl⟩
  · have hδ := hatFloerDifferential_eq_zero_of_genus_zero a b w' z' J
    by_contra! hne
    obtain ⟨c, hc⟩ := ker_le_range_of_finrank_bigradedHomology
      (fun x y h => absurd (DFunLike.congr_fun (LinearMap.congr_fun hδ _) y) h) hne
      (LinearMap.mem_ker.2 (LinearMap.congr_fun hδ (Finsupp.single hu.default 1)))
    exact Finsupp.single_ne_zero.2 one_ne_zero (hc.symm.trans (LinearMap.congr_fun hδ c))

end ComparisonTheorems.LinkGrading
