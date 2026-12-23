/-
The large surgery isomorphism from triangles and the invariance of the minus complex.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ClassComparisons
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassAssembly
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryReduction
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MiddleHooksExist
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingBreakings

/-!
# The large surgery isomorphism from triangles

Triangles give the invariance along moves.  Their linearised equations are Fredholm, so the
triangles beside the generators of a winding triple are odd in number and breakings are even, and
the middle classes of the winding diagrams are hooks.  No class drops over a step between
neighbours, so the classes of a frame compare, and the hat homology of every large surgery is the
sum of the hooks.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hasClassComparisons_of_triangles`: the classes of a frame.
* `FloerAnalysis.Surgery.exists_linearEquiv_hatSurgeryHomology_of_triangles`: the isomorphism.
-/

noncomputable section

open Set Function Module HeegaardFloer Manifold3
open scoped Manifold ContDiff DirectSum ENNReal

open Metric (sphere)

namespace FloerAnalysis.Surgery

private theorem two_lt_three : (2 : ℝ≥0∞) < 3 := by norm_num

private instance fact_one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K}

/-- **The classes of a frame of a knot compare with the hooks**, given the theorem on
triangles. -/
theorem WindingFrame.hasClassComparisons_of_triangles (I : BP.MoveInputs)
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
    (hz : T.IsZeroFramed)
    (hY : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (q : ℝ × ℝ), |q.2| ≤ 1 / 2 → F.band j q ∉ K')
    {R : ℤ → ℕ}
    (hhook : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
      MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
        (∃ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J ∧
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J →
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L) :
    F.HasClassComparisons R := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hYT : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (T : Knot.Tube K) (o : Manifold.Orientation (𝓡 3) N), T.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o := fun a b => by
    obtain ⟨N, _, _, _, _, _, o, h⟩ := hY a b
    exact ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, T, o, hz, h⟩
  refine hasClassComparisons_of_hooks_and_steps I (moves_connect_pointed_diagrams_proved _).2.2
    hK hs hYT hhook (fun Hb H hW M hM C₀ B₀ hE => ?_)
    fun _ _ _ _ hM C => ⟨0, fun _ _ _ _ _ _ h h' =>
      exists_step_classes I two_lt_three ENNReal.ofNat_ne_top
        (fun N => fredholm_triangle two_lt_three ENNReal.ofNat_ne_top N) htri hYT hM h h' C⟩
  · refine exists_middle_hooks hK hz (fun a b => ?_) hfd hW (fun a b Δ hmem => ?_)
      two_lt_three ENNReal.ofNat_ne_top (fun a b r hr hr0 Δ => fredholm_triangle two_lt_three
        ENNReal.ofNat_ne_top _ Δ 0 1 2 (by decide) (by decide) (by decide)) C₀ B₀ hE
    · obtain ⟨N, _, _, _, _, _, o, h⟩ := hY a b
      exact ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, o, h⟩
    · obtain ⟨N, _, _, _, _, _, o, hN, hDW, hDZ⟩ := hY a b
      exact F.exists_generic_hasEvenBreakings two_lt_three ENNReal.ofNat_ne_top (hK a b)
        (isAdmissible_of_isOrientedDehnSurgery hz (by positivity) hN hDW rfl)
        (isAdmissible_of_isOrientedDehnSurgery hz (by positivity) hN hDZ rfl) Δ hmem
        fun J hJ T _ =>
          have h₁ : (0 : Fin 3) ≠ 1 := by decide
          have h₂ : (1 : Fin 3) ≠ 2 := by decide
          have h₃ : (0 : Fin 3) ≠ 2 := by decide
          have hab := (hJ 0 1 (by decide)).path
          have hbc := (hJ 1 2 (by decide)).path
          have hac := (hJ 0 2 (by decide)).path
          ⟨Δ.hasTriangleFredholm h₁ h₂ h₃ hab hbc hac two_lt_three ENNReal.ofNat_ne_top T,
            Δ.hasTriangleFredholmIndex h₁ h₂ h₃ hab hbc hac two_lt_three ENNReal.ofNat_ne_top T⟩

/-- **The large surgery isomorphism from the theorem on triangles, the invariance of the minus
complex.** -/
theorem exists_linearEquiv_hatSurgeryHomology_of_triangles
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
    (hinv : ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {q : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) q.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 q.1.1
                  q.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀) :
    (∃ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) ∧
    ∃ N : ℤ, ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3))
        (z : D.Surface),
      0 < D.genus →
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
      D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        (∃ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∧
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J →
          IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ q : ℤ, N ≤ q → ∀ T : Knot.Tube K, T.IsZeroFramed →
          ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
            (o : Manifold.Orientation (𝓡 3) Y),
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => q)
              (fun _ => 1) o →
            (∃ D' : PointedDiagram,
              D'.k = 1 ∧ D'.IsAdmissible ∧ D'.IsDiagramOf o ∧ Nonempty (AnalyticData D')) ∧
              ∀ D' : PointedDiagram, D'.k = 1 → D'.IsAdmissible → D'.IsDiagramOf o →
                ∀ A : AnalyticData D', A.HoldsForGenericPath fun J' =>
                  Nonempty (hatFloerHomology (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.w J'
                    ≃ₗ[ZMod 2]
                      ⨁ s : {s : ℤ // -q < 2 * s ∧ 2 * s ≤ q}, hatSurgeryHomology C (s : ℤ)) :=
  have I := moveInputs_of_triangles htri
  exists_linearEquiv_hatSurgeryHomology_of_inputs I hinv
    fun _ hR _ _ _ _ _ _ _ hK hs _ hz hY hfd =>
      WindingFrame.hasClassComparisons_of_triangles I hK hs hz hY hfd hR htri

end FloerAnalysis.Surgery

end
