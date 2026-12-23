/-
The comparison of the classes of a frame from one choice of paths.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.StepRanks
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurgeryAdmissible

/-!
# The comparison of the classes of a frame

The surgery label of lifts that agree in the bands has odd classes in the winding diagrams with
many turns.  Given the hooks of its middle classes at some paths near the complex structure, they
have at generic paths of all data the ranks of the hooks of the knot.  If two neighbours have two
paths at which no class drops over the step, this holds at generic paths of all data, as the
diagrams present surgeries, so are admissible.  The classes of the frame then compare with these
ranks.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isAdmissible_windingDiagram`: admissibility.
* `FloerAnalysis.Surgery.WindingFrame.hasClassComparisons_of_hooks_and_steps`: the comparison.
-/

open Set Function Module HeegaardFloer Manifold3
open scoped Manifold ContDiff Real Topology

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The winding diagrams of a frame that present surgeries of positive slopes on a knot in the
three-sphere are admissible. -/
theorem isAdmissible_windingDiagram
    (hY : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (T : Knot.Tube K) (o : Manifold.Orientation (𝓡 3) N), T.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) (a b : ℕ) :
    (F.windingDiagram a b).IsAdmissible := by
  obtain ⟨N, _, _, _, _, _, T, o, hz, hN, hD, -⟩ := hY a b
  exact isAdmissible_of_isOrientedDehnSurgery hz (by positivity) hN hD rfl

/-- **The comparison of the classes of a frame of a knot** with the ranks of the hooks of its
diagrams, from the hooks of the middle classes near the complex structure and the steps between
neighbours at some paths of one choice of data each. -/
theorem hasClassComparisons_of_hooks_and_steps (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 →
      D.IsDiagramOf (Manifold.sphereOrientation 3) → D'.IsDiagramOf (Manifold.sphereOrientation 3) →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
    (hY : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (T : Knot.Tube K) (o : Manifold.Orientation (𝓡 3) N), T.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    {R : ℤ → ℕ}
    (hhook : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
      MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
        (∃ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J ∧
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J →
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    (hhooks : ∀ (Hb H : Fin d → ℝ → ℝ), IsWindingData (F.band F.μ) F.lower F.core F.longFamily
        (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H →
      ∀ M : Fin d → ℝ × ℝ → ℝ, F.IsBandLifts Hb M →   ∀ C₀ B₀ : ℤ,
        (∀ a b : ℕ, B₀ < a → B₀ ≤ b → ∀ Hw : Fin d → ℝ → ℝ, F.IsWindingLifts a b M Hw →
          let lab := fun x : (F.windingDiagram a b).Generator =>
            surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
          ∀ t : ℤ, B₀ - t < a → B₀ + t ≤ b →
            ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
                {x // lab x ∈ ({((C₀ - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
              ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
                v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
                t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
                (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
                  (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        ∃ B : ℤ, B₀ ≤ B ∧ ∀ a b : ℕ, B < a → B ≤ b → ∀ Hw : Fin d → ℝ → ℝ,
          F.IsWindingLifts a b M Hw →
          (F.windingDiagram a b).IsAdmissible ∧
          ∃ (A₁ : AnalyticData (F.windingDiagram a b))
            (A₂ : AnalyticData ((F.tripleW a b).pair 0 2 (by decide))),
            ∀ P₁, A₁.HoldsForGenericPath P₁ → ∃ P₂, A₂.HoldsForGenericPath P₂ ∧
              ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
                O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
                ∀ J₂ ∈ O, A₂.IsPath J₂ → P₂ J₂ → ∃ J₁, P₁ J₁ ∧
                  let lab := fun x : (F.windingDiagram a b).Generator =>
                    surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
                  ∀ (C : KnotFloer.KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
                    (κ : ℤ),
                    C.differential = minusDifferential (range ∘ F.lower) (range ∘ F.core)
                      (fun _ : Fin 1 => F.wPoint) J₂ →
                    (∀ v, C.alexander v = F.coreGrading Hb v.1 + κ) →
                    ∀ t : ℤ, B - t < a → B + t ≤ b →
                      finrank (ZMod 2) (differentialHomology (levelComponent lab lab
                        {((C₀ - a - t : ℤ) : ZMod (a + b + 1))}
                        ((F.windingDiagram a b).hatDifferential J₁))) =
                        finrank (ZMod 2) (hatSurgeryHomology C (t + κ)))
    (hstep : ∀ (Hb H : Fin d → ℝ → ℝ), IsWindingData (F.band F.μ) F.lower F.core F.longFamily
        (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H →
      ∀ M : Fin d → ℝ × ℝ → ℝ, F.IsBandLifts Hb M → ∀ C : ℤ, ∃ N : ℕ,
      ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ Hw Hw' : Fin d → ℝ → ℝ, F.IsWindingLifts a (b + 1) M Hw →
        F.IsWindingLifts (a + 1) b M Hw' →
        ∃ (A₀ : AnalyticData (F.windingDiagram a (b + 1)))
          (A₀' : AnalyticData (F.windingDiagram (a + 1) b)),
          ∀ P P', A₀.HoldsForGenericPath P → A₀'.HoldsForGenericPath P' →
            ∃ J J', P J ∧ P' J' ∧
            let lab := fun x : (F.windingDiagram a (b + 1)).Generator =>
              surgeryLabel (a + (b + 1) + 1) (F.winding a (b + 1)) Hw x.1
            let lab' := fun x : (F.windingDiagram (a + 1) b).Generator =>
              surgeryLabel (a + 1 + b + 1) (F.winding (a + 1) b) Hw' x.1
            ∀ t : ℤ, finrank (ZMod 2) (differentialHomology (levelComponent lab lab
                {((C - a - t : ℤ) : ZMod (a + (b + 1) + 1))}
                ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
              finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
                {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1))}
                ((F.windingDiagram (a + 1) b).hatDifferential J')))) :
    F.HasClassComparisons R := by
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  choose Hw hHw using fun a b => exists_windingLifts (a := a) (b := b) hW hM
  obtain ⟨C, B, κ, hm⟩ := exists_middle_ranks I hjoin hK hs hhook hW hM (hhooks Hb H hW M hM)
  obtain ⟨N, hstep'⟩ := hstep Hb H hW M hM C
  refine ⟨fun a b x => surgeryLabel (a + b + 1) (F.winding a b) (Hw a b) x.1,
    max N (B.toNat + 1), B, C, κ, fun a b ha hb => ?_, fun a b ha hb A => ?_,
    fun a b ha hb A A' => ?_⟩
  · exact (hm a b (by omega) (by omega) (Hw a b) (hHw a b)).1
  · exact (hm a b (by omega) (by omega) (Hw a b) (hHw a b)).2 A
  · obtain ⟨A₀, A₀', h⟩ := hstep' a b (by omega) (by omega) (Hw a (b + 1)) (Hw (a + 1) b)
      (hHw a (b + 1)) (hHw (a + 1) b)
    exact holdsForGenericPath_step_ranks (hHw a (b + 1)) (hHw (a + 1) b)
      (isAdmissible_windingDiagram hY a (b + 1)) (isAdmissible_windingDiagram hY (a + 1) b)
      (C := C - a) (C' := C - (a + 1 : ℕ)) h A A'

end FloerAnalysis.Surgery.WindingFrame

end
