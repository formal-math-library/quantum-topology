/-
The middle classes of the winding diagrams have the hook ranks at generic paths of all data.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameKnotComplex
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryAssembly
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MiddleClasses

/-!
# The ranks of the middle classes

The surgery label of lifts along a winding family is constant along classes of discs, so the
homology of its classes does not depend on the regular path or on the data.  One generic path of
one choice of data at which the middle classes are hooks therefore gives the ranks of the hooks at
generic paths of all data: the middle clause of the comparison of classes.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsWindingLifts.surgeryLabel_eq`: classes keep the label.
* `FloerAnalysis.Surgery.WindingFrame.holdsForGenericPath_middle_ranks`: all data.
* `FloerAnalysis.Surgery.WindingFrame.exists_middle_ranks`: the middle clause from the hooks near
  the complex structure.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff Real Topology

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {M : Fin d → ℝ × ℝ → ℝ} {Hw : Fin d → ℝ → ℝ}

/-- **Classes of discs keep the surgery label** of lifts along a winding family. -/
theorem IsWindingLifts.surgeryLabel_eq (hHw : F.IsWindingLifts a b M Hw)
    {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)) x y) :
    surgeryLabel (a + b + 1) (F.winding a b) Hw y =
      surgeryLabel (a + b + 1) (F.winding a b) Hw x :=
  surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
    (fun i u => F.map_lower i u) hHw.isLift hHw.add_two_pi (fun j => by
      simp only [windingDegree]
      split_ifs
      · rw [Int.cast_neg, neg_eq_zero]
        exact_mod_cast ZMod.natCast_self (a + b + 1)
      · exact Int.cast_zero) φ

/-- **Ranks at all data from one.**  If some data have, among the paths of any generic property,
one at which the middle classes have the ranks `R (t + κ)`, then at generic paths of all data the
differential keeps the label and the middle classes have these ranks. -/
theorem holdsForGenericPath_middle_ranks (hHw : F.IsWindingLifts a b M Hw)
    (hadm : (F.windingDiagram a b).IsAdmissible) {R : ℤ → ℕ} {C B κ : ℤ}
    {A₀ : AnalyticData (F.windingDiagram a b)}
    (h : ∀ P, A₀.HoldsForGenericPath P → ∃ J, P J ∧
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      ∀ t : ℤ, B - t < a → B + t ≤ b →
        finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {((C - a - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) =
          R (t + κ))
    (A : AnalyticData (F.windingDiagram a b)) :
    A.HoldsForGenericPath fun J =>
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      (∀ x y, (F.windingDiagram a b).hatDifferential J (Finsupp.single x 1) y ≠ 0 →
          lab y = lab x) ∧
        ∀ t : ℤ, B - t < a → B + t ≤ b →
          finrank (ZMod 2) (differentialHomology (levelComponent lab lab
            {((C - a - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) =
            R (t + κ) := by
  obtain ⟨G, hG, hd, hGJ⟩ := A.holdsForGenericPath_haveIsomorphicClasses A₀ hadm
  refine ⟨G, hG, hd, fun J hJ => ⟨fun x y hxy => ?_, fun t h1 h2 => ?_⟩⟩
  · exact PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (fun x y φ _ => hHw.surgeryLabel_eq φ) hxy
  · obtain ⟨J', hiso, hrank⟩ := h _ (hGJ J hJ)
    exact (hiso.finrank_eq _ (fun x y φ _ => hHw.surgeryLabel_eq φ) _).trans (hrank t h1 h2)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The middle clause.**  Suppose that for many turns, for any property generic for some data of
the winding diagram, every path near the complex structure with some property generic for some
data of the knot's diagram has beside it a path with the given property at which the middle
classes are the hooks of every knot complex graded by the levels.  Then the middle classes have,
at generic paths of all data, the ranks of the hooks of the knot shifted by one constant. -/
theorem exists_middle_ranks (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 →
      D.IsDiagramOf (Manifold.sphereOrientation 3) → D'.IsDiagramOf (Manifold.sphereOrientation 3) →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
    {R : ℤ → ℕ}
    (hhook : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
      MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
        (∃ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J ∧
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J →
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    {Hb H : Fin d → ℝ → ℝ} (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
      (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) (hM : F.IsBandLifts Hb M)
    (hhooks : ∀ C₀ B₀ : ℤ,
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
                      finrank (ZMod 2) (hatSurgeryHomology C (t + κ))) :
    ∃ C B κ : ℤ, ∀ a b : ℕ, B < a → B ≤ b → ∀ Hw : Fin d → ℝ → ℝ,
      F.IsWindingLifts a b M Hw →
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∀ A : AnalyticData (F.windingDiagram a b), A.HoldsForGenericPath fun J =>
          (∀ x y, (F.windingDiagram a b).hatDifferential J (Finsupp.single x 1) y ≠ 0 →
              lab y = lab x) ∧
            ∀ t : ℤ, B - t < a → B + t ≤ b →
              finrank (ZMod 2) (differentialHomology (levelComponent lab lab
                {((C - a - t : ℤ) : ZMod (a + b + 1))}
                ((F.windingDiagram a b).hatDifferential J))) = R (t + κ) := by
  have hodd := odd_card_generator_core hK I hjoin
  obtain ⟨C₀, B₀, hcls⟩ := F.exists_middle_classes hW hM hodd
  obtain ⟨κ, hκ⟩ := exists_shift_knotComplex hK hs hhook hodd hW
  obtain ⟨B, hB, hh⟩ := hhooks C₀ B₀ fun a b ha hb Hw hHw => (hcls a b ha hb Hw hHw).2.2
  refine ⟨C₀, B, κ, fun a b ha hb Hw hHw =>
    ⟨(hcls a b (hB.trans_lt ha) (hB.trans hb) Hw hHw).2.1, fun A => ?_⟩⟩
  obtain ⟨hadm, A₁, A₂, hA⟩ := hh a b ha hb Hw hHw
  refine holdsForGenericPath_middle_ranks hHw hadm (A₀ := A₁) (fun P hP => ?_) A
  obtain ⟨P₂, hP₂, O, hO, hJ₂⟩ := hA P hP
  obtain ⟨J₂, hJO, hpath, hPJ, C, hC, -, hA', hR⟩ := hκ a b A₂ hP₂ hO
  obtain ⟨J₁, hPJ₁, hrank⟩ := hJ₂ J₂ hJO hpath hPJ
  exact ⟨J₁, hPJ₁, fun t h1 h2 => (hrank C κ hC hA' t h1 h2).trans (hR _)⟩

end FloerAnalysis.Surgery.WindingFrame

end
