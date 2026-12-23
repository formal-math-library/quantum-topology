/-
Lemmas only: the classes that meet neither kind of points of a marked diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass.Basic

/-!
# Blocked classes

The complex of a level of a marked diagram counts, with the signs of a system of orientations, the
rigid discs between the generators of the level in the classes that meet neither the basepoints nor
the further points.  On a rigid diagram no such class joins a generator to itself.  A diagram
may have the integers at a greatest level with nothing above.

## Main results

* `FarFloer.Signs.lineGroup`: the homology of a level.
* `FarFloer.Signs.HasTopLine`: the integers at the greatest level.
* `FarFloer.Signs.not_isBlockedClass_self`: no blocked class from a generator to itself.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The homology over the integers of the complex of the level `b`. -/
def lineGroup (D : PointedDiagram) (z : Finset D.Surface)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (L : D.Generator → ℤ) (b : ℤ) : ModuleCat ℤ :=
  o.signedHomology J (IsBlockedClass D z) {x | L x = b}

/-- For all data and a generic path some system of orientations gives, in the levels of the
further points, no homology above some level and the integers at it. -/
def HasTopLine (P : MarkedDiagram) : Prop :=
  ∀ A : AnalyticData P.1, A.HoldsForGenericPath fun J =>
    ∃ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ) (a : ℤ),
      P.1.IsLevel P.2 L ∧ (∀ b, a < b → Subsingleton (lineGroup P.1 P.2 o J L b)) ∧
        Nonempty (lineGroup P.1 P.2 o J L a ≃+ ℤ)

/-- **Coherent systems of orientations exist** for the data of a pointed diagram. -/
theorem nonempty_pointedOrientation {D : PointedDiagram} (A : AnalyticData D) :
    Nonempty (CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact nonempty_coherentOrientation hF fun J hJ => isTamedPath_of_isNearlySymmetricPathFor
    hdiag hg D.isCurveFamily_lower D.isCurveFamily_upper D.contMDiff_lower D.contMDiff_upper hVT hJ

/-- On a rigid diagram no class of index one from a generator to itself meets neither kind of
points. -/
theorem not_isBlockedClass_self {D : PointedDiagram} {z : Finset D.Surface} (hR : IsRigid D z)
    (x : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) x) :
    ¬ IsBlockedClass D z x x φ := by
  rintro ⟨hone, hw, hz⟩
  obtain ⟨f, μ, hf, hμ⟩ := exists_hasClass φ
  have ha := fun i => (D.isClosed_circles i).1
  have hb := fun i => (D.isClosed_circles i).2
  have hfw : ∀ p ∈ range D.w, f p = 0 := by
    rintro _ ⟨i, rfl⟩
    exact ((hf _ (D.w_notMem i) 0).1 ((hw i 0).2 rfl)).symm
  have hzero : EqOn f 0 (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun p hp =>
    hR.eq_zero f (hf.isPeriodicDomain ha hb hfw)
      (fun q hq => ((hf _ (hR.vanishes.mem_offCurves hq) 0).1 ((hz q hq 0).2 rfl)).symm) p hp
  have h := D.maslovIndex_eq_measures x x hμ hf
  rw [eulerMeasure_congr hzero, pointMeasure_congr hzero] at h
  have h1 : μ = 1 := hone μ hμ
  subst h1
  have hp : pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (0 : D.Surface → ℤ) = fun _ => 0 :=
    funext fun p => by simp [pointMeasureAt]
  simp [eulerMeasure, regionValue, pointMeasure, hp] at h

end FarFloer.Signs

end
