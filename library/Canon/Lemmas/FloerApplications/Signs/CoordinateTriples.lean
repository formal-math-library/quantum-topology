/-
Coordinate frames and coordinate systems of orientations for two and three families of circles.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple

/-!
# Coordinate systems for two and three families of circles

The tori of two or three crossing families of smooth circles without triple points have one
coordinate frame each, standard at the common points of any two.  So there are coordinate systems of
orientations, and those of three families carry systems for the triangles.

## Main results

* `FarFloer.Signs.exists_isCoordinateSystem`: coordinate systems for two families.
* `FarFloer.Signs.exists_coordinateTriple`: the frames.
* `FarFloer.Signs.exists_coordinateTriangleSystems`: the systems.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerTheory.RectangleSigns
open FloerAnalysis.Orientation (IsTamedPath exists_isSignSystem_insertion)

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

/-- **Coordinate systems exist** for two crossing families of smooth circles. -/
theorem exists_isCoordinateSystem (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) :
    ∃ o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)), IsCoordinateSystem o := by
  obtain ⟨f, hf, P, hP⟩ := exists_coordinateFrames (C := ![a, b])
    (fun i => by fin_cases i; exacts [ha, hb])
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact hab)
    (fun i => by fin_cases i; exacts [has, hbs]) fun i j l h h' => by omega
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨hF, hα, hβ⟩ := hP 0 1 (by decide)
  exact ⟨_, isCoordinateSystem_orientationOfSigns hs hins hF (hα ▸ hf 0) (hβ ▸ hf 1)⟩

/-- **Coordinate frames for three families of circles**: the tori of crossing families of smooth
circles without a common point have one coordinate frame each, standard at the common points of any
two. -/
theorem exists_coordinateTriple (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅) :
    ∃ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)),
      F.ExtendsLocally ∧ IsCoordinateFrame (torus (range ∘ a)) F.ab.frameα ∧
        IsCoordinateFrame (torus (range ∘ b)) F.ab.frameβ ∧
        IsCoordinateFrame (torus (range ∘ c)) F.ac.frameβ := by
  obtain ⟨f, hf, P, hP⟩ := exists_coordinateFrames (C := ![a, b, c])
    (fun i => by fin_cases i; exacts [ha, hb, hc])
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | assumption)
    (fun i => by fin_cases i; exacts [has, hbs, hcs])
    fun i j l h h' => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact absurd h' (by decide) | exact hno
  refine ⟨FramedQuadruple.commonTriple P hP (i := 0) (j := 1) (l := 2) (by decide) (by decide),
    ⟨(hP _ _ _).1, (hP _ _ _).1, (hP _ _ _).1⟩, ?_, ?_, ?_⟩
  · exact (hP 0 1 (by decide)).2.1 ▸ hf 0
  · exact (hP 0 1 (by decide)).2.2 ▸ hf 1
  · exact (hP 0 2 (by decide)).2.2 ▸ hf 2

/-- **Coordinate systems for three families of circles**: some coordinate systems of the three pairs
carry, at any tamed paths at the vertices, a system of orientations of the triangles on all tamed
families. -/
theorem exists_coordinateTriangleSystems (hd : 0 < d)
    (hno : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    ∃ (Oab : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (Obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (Oac : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      IsCoordinateSystem Oab ∧ IsCoordinateSystem Obc ∧ IsCoordinateSystem Oac ∧
      ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab →
        IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) Jbc →
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) Jac →
        ∃ G, Nonempty (FarFloer.ContactIndependence.TriangleOrientation Oab Obc Oac Jab Jbc Jac
          {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K}
          G) := by
  obtain ⟨F, hF, hfa, hfb, hfc⟩ := exists_coordinateTriple ha hb hc hab hbc hac has hbs hcs
    (torus_inter_inter_eq_empty hd hno)
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  exact ⟨_, _, _, isCoordinateSystem_orientationOfSigns hs hins hF.1 hfa hfb,
    isCoordinateSystem_orientationOfSigns hs hins hF.2.1 (hfb.congr F.frame_β)
      (hfc.congr F.frame_γ),
    isCoordinateSystem_orientationOfSigns hs hins hF.2.2 (hfa.congr F.frame_α) hfc,
    fun Jab Jbc Jac hJ _ _ => ⟨∅, nonempty_triangleOrientation hF hs hins o ho
      (hasTriangleGlueLaws hF hs hsgn) hJ fun x hx => hx.elim⟩⟩

end FarFloer.Signs

end
