import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.Predifferential
import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK.OpPlanarAndPredifferential
import Canon.Lemmas.AdditionalLemmas.GridSpectra
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans

namespace SSet.PredifferentialSanity

universe u

open CategoryTheory MonoidalClosed Limits Simplicial Opposite ExcisivePresheafSanity

/-- If `α : F ⟶ Ω^∞ ∘ f` exhibits a predifferential, `Ω^∞ ∘ f` is multilinear.
Catalogue: ht-def-predifferential-of-a-functor. -/
theorem multilinear_omegaInfty {ι : Type u} {C : ι → SSet.{u}} {D : SSet.{u}}
    {F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌} {f : ∏ᶜ C ⟶ (spectrumObjects D : SSet.{u})}
    {c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌} (h : IsPredifferential C f c) :
    IsReducedInEachVariable C (f ≫ omegaInfty D) ∧
      IsExcisiveInEachVariable C (fun _ ↦ 1) (f ≫ omegaInfty D) := by
  have h' := reflection_apex h.2.1
  rw [h.1, homOfVertex_diagramVertex] at h'
  exact h'

/-- Into a final ∞-category every functor has a predifferential.
Catalogue: ht-def-predifferential-of-a-functor. -/
theorem exists_isPredifferential_of_isTerminal {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    (hD : IsTerminal D) (F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌) :
    ∃ (f : ∏ᶜ C ⟶ (spectrumObjects D : SSet.{u}))
      (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌), IsPredifferential C f c := by
  let hE : IsTerminal ((ihom (∏ᶜ C)).obj D) := hD.isTerminalObj (ihom (∏ᶜ C))
  have hS : IsTerminal (spectrumObjects D : SSet.{u}) :=
    isTerminal_toSSet (hD.isTerminalObj (ihom _)) _ fun _ _ _ ↦
      ⟨fun _ _ _ ↦ isHomTerminal_of_isTerminal hD _, fun _ ↦ isLimitOver_of_isTerminal hD _ _ _ _⟩
  exact ⟨hS.from _, yonedaEquiv ((isTerminal_coconeSpace hE _).from Δ[0]),
    (subsingleton_of_isTerminal hE ⦋0⦌).elim _ _,
    isReflection_of_isTerminal hE _ (fun _ ↦ ⟨fun _ _ ↦ isHomTerminal_of_isTerminal hD _,
      fun _ _ ↦ isNExcisive_of_isTerminal hD _ _⟩) _,
    fun _ _ ↦ isHomTerminal_of_isTerminal hS _, fun _ _ ↦ isNExcisive_of_isTerminal hS _ _⟩

/-- A functor to spectra that is reduced and excisive in each variable is a predifferential of the
functor to spaces that it gives under `Ω^∞`.
Catalogue: ht-def-predifferential-of-a-functor. -/
theorem exists_isPredifferential_omegaInfty {ι : Type (u + 1)} {C : ι → SSet.{u + 1}}
    {f : ∏ᶜ C ⟶ (spectrumObjects infinityCategoryOfSpaces.{u} : SSet.{u + 1})}
    (hf : IsReducedInEachVariable C f) (he : IsExcisiveInEachVariable C (fun _ ↦ 1) f) :
    ∃ c : (coconeSpace (yonedaEquiv.symm (diagramVertex (f ≫ omegaInfty _)))) _⦋0⦌,
      IsPredifferential C f c := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have ht : IsHomTerminal infinityCategoryOfSpaces.{u} kanComplexNerve.point.{u} :=
    isHomTerminal_pt
  obtain ⟨c, hc, h⟩ := AdditionalLemmas.exists_isReflection_self
    (fun G ↦ IsReducedInEachVariable C (homOfVertex G) ∧
      IsExcisiveInEachVariable C (fun _ ↦ 1) (homOfVertex G))
    (x := diagramVertex (f ≫ omegaInfty _)) (by
      rw [homOfVertex_diagramVertex]
      refine ⟨fun x hx ↦ ?_, fun i x q hq ↦ ?_⟩
      · have h := (AdditionalLemmas.isHomTerminal_evalAt_iff _ _).2
          (AdditionalLemmas.isHomTerminal_value ht (hf x hx) (nerveEquiv.symm ⟨(0, 0)⟩))
        exact h
      · have h := AdditionalLemmas.preservesCartesianSquares_omegaInfty
          FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan ht _ (he i x q hq)
        simpa only [Category.assoc] using h)
  exact ⟨c, hc, h, hf, he⟩

/-- On the point every functor has the zero spectrum as its only predifferential. -/
theorem isHomTerminal_of_isPredifferential_point {D : SSet.{u}}
    {F : ((ihom (∏ᶜ fun _ : PUnit.{u + 1} ↦ (Δ[0] : SSet.{u}))).obj D) _⦋0⦌}
    {f : (∏ᶜ fun _ : PUnit.{u + 1} ↦ (Δ[0] : SSet.{u})) ⟶ (spectrumObjects D : SSet.{u})}
    {c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌} (h : IsPredifferential _ f c)
    (x : (∏ᶜ fun _ : PUnit.{u + 1} ↦ (Δ[0] : SSet.{u})) _⦋0⦌) :
    IsHomTerminal (spectrumObjects D : SSet.{u}) (f.app _ x) :=
  h.2.2.1 x ⟨PUnit.unit, isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩

/-- The functors with a natural transformation that exhibits them as a predifferential are the
predifferentials as a structure. -/
theorem exists_isPredifferential_iff {ι : Type u} {C : ι → SSet.{u}} {D : SSet.{u}}
    {F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌} (f : ∏ᶜ C ⟶ (spectrumObjects D : SSet.{u})) :
    (∃ c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌, IsPredifferential C f c) ↔
      ∃ P : Predifferential C F, P.deriv = f :=
  ⟨fun ⟨c, h₁, h₂, h₃⟩ ↦ ⟨⟨f, c, h₁, h₂, h₃⟩, rfl⟩,
    fun ⟨P, hP⟩ ↦ hP ▸ ⟨P.unit, P.apex_eq, P.isDifferentiation, P.deriv_mem_exc⟩⟩

end SSet.PredifferentialSanity
