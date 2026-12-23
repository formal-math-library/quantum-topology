import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FaceData
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingFill
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingSmoothMove
import Canon.Lemmas.HigherCat.ExtendedSingular

/-!
# The smoothed frames form a Kan complex

A horn of smoothed frames is a horn of frames with smoothings on the faces: the frames extend to
the extended simplex, and the smoothings are filled along the frames composed with the retraction
onto the horn.

## Main results

* `CobordismSingularities.StrataSmoothing.exists_smoothFrame`: smoothed frames on faces extend
  along a retraction.
* `CobordismSingularities.StrataSmoothing.kanComplex_smoothFrames`: the smoothed frames form a Kan
  complex.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Smoothed frames on faces, agreeing on common faces and lying over a family of frames on the
simplex, are the restrictions of a smoothed family, over the frames composed with a retraction. -/
theorem exists_smoothFrame (β : C(ExtSimplex (l + 1), X.TopFrame)) (F : Finset (Fin (l + 2)))
    (r : C(ExtSimplex (l + 1), ExtSimplex (l + 1)))
    (hr : ∀ a ∈ F, ∀ s : ExtSimplex (l + 1), s.1 a = 0 → r s = s)
    (hrF : (∀ s, ∃ a ∈ F, (r s).1 a = 0) ∨
      (F = Finset.univ ∧ ∀ s, r s ∈ ExtSimplex.simplexAndHyperplanes (l + 1)))
    (p : Fin (l + 2) → X.SmoothFrame l) (hp : AgreeOnFaces X F p)
    (hβ : ∀ a ∈ F, (p a).1.1 = β.comp ⟨ExtSimplex.map a.succAbove, ExtSimplex.continuous_map _⟩) :
    ∃ P : X.SmoothFrame (l + 1), P.1.1 = β.comp r ∧
      ∀ a ∈ F, restrictFrame X a.succAbove P = (p a).1 := by
  obtain ⟨T, hT, hTF⟩ := exists_isSmoothing_fill β F r hr hrF (fun a ↦ (p a).1.2)
    (fun a ha ↦ exists_isSmoothMove_of_isSmoothing
      (β := β.comp ⟨ExtSimplex.map a.succAbove, ExtSimplex.continuous_map _⟩)
      (hβ a ha ▸ (p a).2))
    (fun a ha b hb m f g e ↦ congrArg Prod.snd (hp a ha b hb m f g e))
  refine ⟨⟨(β.comp r, T), hT⟩, rfl, fun a ha ↦ Prod.ext ?_ (hTF a ha)⟩
  rw [hβ a ha]
  exact ContinuousMap.ext fun s ↦ congrArg β (hr a ha _ (ExtSimplex.map_succAbove_val_self a s))

/-- A map of a horn into the smoothed frames extends to the simplex. -/
theorem exists_horn_extension (i : Fin (l + 2))
    (s : (Λ[l + 1, i] : SSet.{0}) ⟶ X.smoothFrames) :
    ∃ P : Δ[l + 1] ⟶ X.smoothFrames, Λ[l + 1, i].ι ≫ P = s := by
  classical
  obtain ⟨p, hp, hext, hframe⟩ := exists_faceData_of_horn X i s
  obtain ⟨β, hβ⟩ := SSet.KanComplex.hornFilling (s ≫ X.forgetSmoothing)
  have hr : ∀ x, ∃ a ∈ ({i}ᶜ : Finset (Fin (l + 2))), (ExtSimplex.hornRetract i x).1 a = 0 :=
    fun x ↦
      let ⟨j, hj⟩ := ExtSimplex.exists_hornRetract_eq_zero i x
      ⟨i.succAbove j, by simp, hj⟩
  obtain ⟨P, -, hP⟩ := exists_smoothFrame X (SSet.yonedaEquiv β) {i}ᶜ
    ⟨ExtSimplex.hornRetract i, ExtSimplex.continuous_hornRetract i⟩
    (fun a ha x hx ↦ ExtSimplex.hornRetract_eq_self (by simpa using ha) hx)
    (.inl hr) p (fun a ha b hb ↦ hp a (by simpa using ha) b (by simpa using hb))
    (fun a ha ↦ hframe β hβ a (by simpa using ha))
  exact ⟨_, hext P fun a ha ↦ hP a (by simpa using ha)⟩

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- **The smoothed frames form a Kan complex.** -/
theorem kanComplex_smoothFrames : SSet.KanComplex X.smoothFrames := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  refine ⟨fun {s _} _ ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_horn_extension _ i s
  exact ⟨⟨{ l := P, fac_left := hP, fac_right := by subsingleton }⟩⟩

end CobordismSingularities.StrataSmoothing
