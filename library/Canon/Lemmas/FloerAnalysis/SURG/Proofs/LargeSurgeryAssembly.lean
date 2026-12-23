/-
The hat ranks of the large surgeries from the classes of the winding diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.SURG.EndClassChain
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryInputs
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurgeryAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot

/-!
# The hat ranks of the large surgeries

For a frame of a knot let the hat complexes of the winding diagrams have, for generic paths, odd
classes of which those near the middle have the rank `R (t + κ)` and of which none drops in rank
when one turn moves across the middle.  If `R` is one far from zero, invariance along moves makes
the sum of `R` over the window the hat rank of every surgery with large slope on every zero-framed
tube.  With the hooks of the knot complexes of the diagrams of the knot in the place of `R` this
is the large surgery isomorphism.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.HasClassComparisons`: what is used of the classes.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_isHatRank_large`: the hat ranks.
* `FloerAnalysis.Surgery.exists_linearEquiv_hatSurgeryHomology_of_classes`: the isomorphism.
-/

open Set Function Module HeegaardFloer Manifold3
open scoped Manifold ContDiff DirectSum

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

/-- Two properties of generic paths hold together for generic paths. -/
private theorem holdsForGenericPath_and {D : PointedDiagram} {A : AnalyticData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨G, hG, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨G, hG, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d)

/-- The winding diagram with `a` and `b` turns and the basepoint `w`. -/
abbrev windingDiagram (a b : ℕ) : PointedDiagram :=
  (F.tripleW a b).pair 0 1 (by decide)

/-- For generic paths the classes of the labels `lab` of the hat complexes of the winding diagrams
with at least `N` turns are odd, those near the middle have the ranks `R (t + κ)`, and none
drops in rank when one turn moves across the middle. -/
def HasClassComparisons (R : ℤ → ℕ) : Prop :=
  ∃ (lab : ∀ a b, (F.windingDiagram a b).Generator → ZMod (a + b + 1)) (N : ℕ) (B C κ : ℤ),
    (∀ a b : ℕ, N ≤ a → N ≤ b → ∀ l,
      Odd (Nat.card {x // lab a b x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
    (∀ a b : ℕ, N ≤ a → N ≤ b → ∀ A : AnalyticData (F.windingDiagram a b),
      A.HoldsForGenericPath fun J =>
        (∀ x y, (F.windingDiagram a b).hatDifferential J (Finsupp.single x 1) y ≠ 0 →
          lab a b y = lab a b x) ∧
        ∀ t : ℤ, B - t < a → B + t ≤ b →
          finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
            {((C - a - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) =
            R (t + κ)) ∧
    ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ (A : AnalyticData (F.windingDiagram a (b + 1)))
      (A' : AnalyticData (F.windingDiagram (a + 1) b)),
      A.HoldsForGenericPath fun J => A'.HoldsForGenericPath fun J' => ∀ t : ℤ,
        finrank (ZMod 2) (differentialHomology (levelComponent (lab a (b + 1)) (lab a (b + 1))
          {((C - a - t : ℤ) : ZMod (a + (b + 1) + 1))}
          ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent (lab (a + 1) b) (lab (a + 1) b)
          {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1))}
          ((F.windingDiagram (a + 1) b).hatDifferential J')))

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The hat ranks of the large surgeries**, from the classes of a frame whose winding families
present the surgeries. -/
theorem exists_isHatRank_large (I : BP.MoveInputs)
    (hjoin : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o : Manifold.Orientation (𝓡 3) N) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hz : T.IsZeroFramed) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hdiag : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      (F.windingDiagram a b).IsDiagramOf o)
    {R : ℤ → ℕ} (hC : F.HasClassComparisons R) {M : ℕ}
    (hfar : ∀ s : ℤ, M ≤ s.natAbs → R s = 1) :
    ∃ N₀ : ℤ, ∀ p : ℤ, N₀ ≤ p → ∀ T' : Knot.Tube K, T'.IsZeroFramed →
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => p) (fun _ => 1) o →
          IsHatRank o (∑ s ∈ slopeWindow p, R s) := by
  obtain ⟨lab, N, B, C, κ, hodd, hmid, hstep⟩ := hC
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose W hWt hW2 hWc hWch hWm oW hW hD using hdiag
  have hWn : ∀ a b, ConnectedSpace (W a b) := fun a b =>
    have := (hW a b).pathConnectedSpace
    inferInstance
  have hA : ∀ a b, (F.windingDiagram a b).IsAdmissible := fun a b =>
    isAdmissible_of_isOrientedDehnSurgery hz (by positivity) (hW a b) (hD a b) rfl
  choose r hr using fun a b =>
    exists_isHatRank (o := oW a b) I (hjoin (W a b) (oW a b))
  let A := fun a b => (Diag.nonempty_analyticData (F.windingDiagram a b)).some
  -- the properties of the paths along which the chain of classes is formed
  let good := fun (a b : ℕ) (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) =>
    ((F.windingDiagram a b).hatDifferential J ∘ₗ (F.windingDiagram a b).hatDifferential J = 0 ∧
      finrank (ZMod 2) (differentialHomology ((F.windingDiagram a b).hatDifferential J)) = r a b) ∧
    ((∀ x y, (F.windingDiagram a b).hatDifferential J (Finsupp.single x 1) y ≠ 0 →
        lab a b y = lab a b x) ∧
      ∀ t : ℤ, B - t < a → B + t ≤ b →
        finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
          {((C - a - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) =
          R (t + κ)) ∧
    (N < b → (A (a + 1) (b - 1)).HoldsForGenericPath fun J' => ∀ t : ℤ,
      finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
        {((C - a - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent (lab (a + 1) (b - 1))
        (lab (a + 1) (b - 1))
        {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + (b - 1) + 1))}
        ((F.windingDiagram (a + 1) (b - 1)).hatDifferential J'))))
  have hgood : ∀ a b, N ≤ a → N ≤ b → (A a b).HoldsForGenericPath (good a b) := by
    intro a b ha hb
    have h₁ := (hr a b).holdsForGenericPath_differential I rfl (hD a b) (hA a b) (A a b)
    have h₂ := hmid a b ha hb (A a b)
    have h₃ : (A a b).HoldsForGenericPath fun J =>
        (N < b → (A (a + 1) (b - 1)).HoldsForGenericPath fun J' => ∀ t : ℤ,
          finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
            {((C - a - t : ℤ) : ZMod (a + b + 1))}
            ((F.windingDiagram a b).hatDifferential J))) ≤
          finrank (ZMod 2) (differentialHomology (levelComponent (lab (a + 1) (b - 1))
            (lab (a + 1) (b - 1))
            {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + (b - 1) + 1))}
            ((F.windingDiagram (a + 1) (b - 1)).hatDifferential J')))) := by
      by_cases hb' : N < b
      · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨G, hG, hd, h⟩ := hstep a b ha (by omega) (A a (b + 1)) (A (a + 1) b)
        exact ⟨G, hG, hd, fun J hJ _ => h J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J h => absurd h hb'
    exact holdsForGenericPath_and h₁ (holdsForGenericPath_and h₂ h₃)
  have : ∀ a b, Finite (F.windingDiagram a b).Generator := fun a b =>
    (F.windingDiagram a b).finite_generator
  obtain ⟨N', hN'⟩ := exists_finrank_eq_sum_of_steps
    (Pth := fun a b => {J // good a b J}) (X := fun a b => (F.windingDiagram a b).Generator)
    (lab := lab) (δ := fun a b J => (F.windingDiagram a b).hatDifferential J.1)
    (N := N) (C₀ := C) (fun _ _ _ _ J => J.2.1.1) (fun _ _ _ _ J => J.2.2.1.1) hodd
    (fun _ _ _ _ J => J.2.2.1.2)
    (fun a b ha hb J => by
      obtain ⟨J', h', hle⟩ := INV.exists_and (A (a + 1) b).toNearlySymmetricData
        (hgood (a + 1) b (by omega) hb) (J.2.2.2 (by omega))
      exact ⟨⟨J', h'⟩, hle⟩) hfar
  have hrank : ∀ a b : ℕ, max N' N ≤ a → max N' N ≤ b →
      r a b = ∑ s ∈ slopeWindow ((a + b + 1 : ℕ) : ℤ), R s := by
    intro a b ha hb
    obtain ⟨J, -, -, hJ⟩ := (A a b).exists_generic_near_complexStructure
      (hgood a b (le_of_max_le_right ha) (le_of_max_le_right hb)) Filter.univ_mem
    exact hJ.1.2.symm.trans (hN' a b (le_of_max_le_left ha) (le_of_max_le_left hb) ⟨J, hJ⟩)
  refine ⟨2 * (max N' N : ℕ) + 1, fun p hp T' hT' Y _ _ _ _ o hY => ?_⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℕ, max N' N ≤ b ∧ p = ((max N' N + b + 1 : ℕ) : ℤ) :=
    ⟨(p - (max N' N : ℕ) - 1).toNat, by omega, by omega⟩
  rw [← hrank _ b le_rfl hb]
  obtain ⟨Ξ, hΞo, hΞ⟩ := T.exists_diffeomorph_of_sphereLinkingNumber_eq T' ho hY.2.1 fun i => by
    rw [(T'.abelianization_parallel_eq_one_iff i (T'.parallelLoop i) fun _ => rfl).1 (hT' i),
      (T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hz i)]
  obtain ⟨φ, hφ⟩ := (hW (max N' N) b).exists_diffeomorph (hY.of_eqOn_closedBall ho Ξ hΞo hΞ)
  exact (hr _ b).of_diffeomorph φ hφ

end WindingFrame

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Large surgeries, hat version, from the classes of the winding diagrams.**  Let `R` be one far
from zero, let every diagram of the knot have for a generic path a knot complex, any one with
hooks of the ranks `R`, and let every frame of the knot compare its classes with `R`.  Then the
hat homology of every large surgery is the direct sum of the hooks. -/
theorem exists_linearEquiv_hatSurgeryHomology_of_classes (I : BP.MoveInputs)
    (hjoin : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o : Manifold.Orientation (𝓡 3) N) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {R : ℤ → ℕ} {M : ℕ} (hfar : ∀ s : ℤ, M ≤ s.natAbs → R s = 1)
    (hhook : ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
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
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    (hclasses : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] (d : ℕ) (F : WindingFrame S d),
      (∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) →
      (∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ F.core) →
          ∀ z, u z = u 0) →
      ∀ T : Knot.Tube K, T.IsZeroFramed →
      (∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
        (o : Manifold.Orientation (𝓡 3) N),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
        ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
        ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) →
      (∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
          HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
          F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
          ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') →
        F.HasClassComparisons R) :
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
          ∀ p : ℤ, N ≤ p → ∀ T : Knot.Tube K, T.IsZeroFramed →
          ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
            (o : Manifold.Orientation (𝓡 3) Y),
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
              (fun _ => 1) o →
            (∃ D' : PointedDiagram,
              D'.k = 1 ∧ D'.IsAdmissible ∧ D'.IsDiagramOf o ∧ Nonempty (AnalyticData D')) ∧
              ∀ D' : PointedDiagram, D'.k = 1 → D'.IsAdmissible → D'.IsDiagramOf o →
                ∀ A : AnalyticData D', A.HoldsForGenericPath fun J' =>
                  Nonempty (hatFloerHomology (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.w J'
                    ≃ₗ[ZMod 2]
                      ⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, hatSurgeryHomology C (s : ℤ)) := by
  obtain ⟨T, hz, ho, S, _, _, _, _, d, F, hK, hs, hY, hfd⟩ := exists_windingFrame_surgeries K
  obtain ⟨N₀, hN₀⟩ := F.exists_isHatRank_large I hjoin hz ho
    (fun a b => by
      obtain ⟨N, _, _, _, _, _, o, hN, hw, -⟩ := hY a b
      exact ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, o, hN, hw⟩)
    (hclasses S d F hK hs T hz hY hfd) hfar
  exact exists_linearEquiv_hatSurgeryHomology_of_ranks hN₀ hhook

end FloerAnalysis.Surgery

end
