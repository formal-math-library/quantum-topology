/-
Rigid holomorphic curves with boundary have signs.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.Rigid
import Canon.Lemmas.BareCurves.Linear.RotationSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns

/-!
# The sign of a rigid curve exists

## Main results

* `BareCurves.IsRigid.isFraming`: the normal operator of a rigid curve is bijective.
* `BareCurves.exists_hasSignFor`: **a rigid curve has a sign**.
-/

open Manifold SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The normal operator of a rigid curve with Maslov class zero is bijective. -/
theorem IsRigid.isFraming (hr : IsRigid J i u) (hu : IsBorderedCurve J i u)
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u Ω) {I : S → E →L[ℝ] E}
    (hI : IsNormalRotation J u I) :
    Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
        Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E) := by
  obtain ⟨hπ, hsec, A, hA, hop⟩ := isSubbundle_normal hu hI
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -⟩ := exists_bundleRealisation hu hπ
  rw [← hsec] at hU
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hA0 : (fun p => (0 : ℝ) • A p) ∈ bundlePotentials J u fun p => -(I p).comp (I p) :=
    fun w hw => (hT' _).1 (T0.smul_mem 0 ((hT' _).2 (hA w hw)))
  obtain ⟨h1, h2⟩ := hR ⟨_, hA0⟩
  have h3 : R.Realises (normalOperator J u I 0) (L ⟨_, hA0⟩) :=
    h1.congr fun w hw => hop 0 w (hU ▸ hw)
  have h4 := R.isFraming_of_injective h3 h2 (b := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    (fun j => j.elim0) (fun j => j.elim0) (by rw [index_eq_zero hu hI hΩ hA0 hU hT R h1 h2]; rfl)
    fun w hw p h => ⟨hr.eq_zero hu hI (hU ▸ hw) ?_, Subsingleton.elim _ _⟩
  · rw [← hU]
    exact ⟨fun j => j.elim0, h4.2.1, h4.2.2.1, h4.2.2.2.1, fun g hg =>
      h4.2.2.2.2 g ((hT' g).2 (mem_normalForms_iff.1 hg).1)⟩
  · have h5 := congrArg Prod.fst h
    simpa [Border.extend] using h5

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **A rigid curve** with Maslov class zero has a sign. -/
theorem exists_hasSignFor (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u Ω) (hr : IsRigid J i u) :
    ∃ σ : ℤˣ, HasSignFor J i closes u σ := by
  obtain ⟨I, f, hI, hf1, hf2, hA⟩ := exists_isAdapted hu hc
  have hf : IsFrameFor (E := E) i closes u f := ⟨hf1, hf2⟩
  obtain ⟨σ, hσ⟩ := exists_hasRotationSign hu
    (hf.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI hA) (hr.isFraming hu hΩ hI)
  exact ⟨σ, hasSignFor_iff.2 ⟨hu.isHolomorphic, I, f, hI, hf, hA, hσ⟩⟩

end BareCurves

end
