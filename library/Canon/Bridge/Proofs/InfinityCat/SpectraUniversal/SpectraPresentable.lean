import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorEvaluation
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Spectra are presentable

Spectra are the local objects of a small set of edges of presheaves on the opposite of the
cylinder of the band, so they are presentable.  Evaluation of presheaves at a vertex and the
inclusion of the local objects have left adjoints, so `Ω^∞`, their composite up to an equivalence,
has one.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.4.

## Main results

* `InfinityFoundations.exists_isPresentable_spectra`
* `InfinityFoundations.exists_isLeftAdjoint_omegaInfinity`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open InfinityCat (Band IsEquivalence IsLeftAdjoint)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityFoundations

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

/-- An equivalence of quasicategories is a left adjoint of an inverse. -/
theorem exists_isLeftAdjoint_of_isEquivalence {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {θ : A ⟶ B} (hθ : IsEquivalence θ) :
    ∃ g : B ⟶ A, IsLeftAdjoint θ g ∧ InfinityCat.AreNaturallyEquivalent (g ≫ θ) (𝟙 B) := by
  let A' : QCat.{u} := ⟨A, inferInstance⟩
  let B' : QCat.{u} := ⟨B, inferInstance⟩
  obtain ⟨Ψ, hadj, -, -, ⟨ε⟩⟩ :=
    InfinityCat.exists_adjoints_of_isEquivalence (C := A') (D := B')
      (Φ := ObjectProperty.homMk θ) hθ
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 hadj
  exact ⟨Ψ.hom, adj.isLeftAdjoint,
    @InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ ε.hom
      ⟨ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩⟩

/-- **Spectra are presentable and `Ω^∞` has a left adjoint.** -/
theorem exists_isPresentable_spectra_and_isLeftAdjoint :
    ∃ _ : Quasicategory spectra.{w}, InfinityCat.IsPresentable.{w} spectra.{w} ∧
      ∃ L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w},
        IsLeftAdjoint L omegaInfinity.{w} := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let J := B.op
  let P := presheaves.{w} J
  let S := kanComplexNerve.{w}
  have : Quasicategory S := quasicategory_kanComplexNerve
  have : Quasicategory (Δ[1] : SSet.{w + 1}) := ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory B := quasicategory_tensor
  have : Quasicategory J := JoyalHorn.quasicategory_op
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : Quasicategory spectra.{w} := quasicategory_spectra
  have hJ : ∀ n, Small.{w} (J.obj n) := fun n => small_obj_band n
  have hJop : ∀ n, Small.{w} (J.op.obj n) := fun n => by
    have := hJ n
    exact inferInstanceAs (Small.{w} (J.obj _))
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding J
  obtain ⟨χ, hχ⟩ := id hj.2
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  obtain ⟨W, hWs, hWloc, -⟩ := exists_spectrumEdges.{0} j hφ
  obtain ⟨θ, hθ, -, hΩ⟩ := exists_isEquivalence_localSubcategory_spectra W hWloc
  have hP : InfinityCat.IsPresentable.{w} P := isPresentable_presheaves_filtered
  obtain ⟨hZq, hZ⟩ := hP.exists_isPresentable_localSubcategory W
  refine ⟨inferInstance, hθ.isPresentable_iff.1 hZ, ?_⟩
  obtain ⟨L₀, hL₀⟩ := hP.exists_isLeftAdjoint_localSubcategory W
  obtain ⟨F, ⟨adj⟩⟩ := InfinityCat.exists_leftAdjoint_evalAt hJop
    (InfinityCat.hasSmallColimits_kanComplexNerve.{w})
    (opObjEquiv.symm (opObjEquiv.symm ((ι₁ : nerve Band.{w + 1} ⟶ B).app _
      (staircaseToBand.app _ (staircaseVertex 0)))) : J.op _⦋0⦌)
  obtain ⟨g, hg, hgθ⟩ := exists_isLeftAdjoint_of_isEquivalence hθ
  have hF : IsLeftAdjoint F.hom (evalAt S (opObjEquiv.symm (opObjEquiv.symm
      ((ι₁ : nerve Band.{w + 1} ⟶ B).app _ (staircaseToBand.app _ (staircaseVertex 0)))) :
        J.op _⦋0⦌)) := adj.isLeftAdjoint
  have h := (hF.comp hL₀).comp hg
  rw [hΩ] at h
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have e : InfinityCat.AreNaturallyEquivalent (g ≫ θ ≫ omegaInfinity.{w}) omegaInfinity.{w} := by
    simpa only [Category.assoc, Category.id_comp] using hgθ.comp_right omegaInfinity.{w}
  exact ⟨_, h.of_natEquiv_right (InfinityCat.areNaturallyEquivalent_iff_natEquiv.1 e)⟩

/-- **Spectra are presentable.** -/
theorem exists_isPresentable_spectra :
    ∃ _ : Quasicategory spectra.{w}, InfinityCat.IsPresentable.{w} spectra.{w} :=
  let ⟨h, h', _⟩ := exists_isPresentable_spectra_and_isLeftAdjoint.{w}
  ⟨h, h'⟩

/-- **`Ω^∞` has a left adjoint.** -/
theorem exists_isLeftAdjoint_omegaInfinity :
    ∃ L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}, IsLeftAdjoint L omegaInfinity.{w} :=
  let ⟨_, _, h⟩ := exists_isPresentable_spectra_and_isLeftAdjoint.{w}
  h

end InfinityFoundations
