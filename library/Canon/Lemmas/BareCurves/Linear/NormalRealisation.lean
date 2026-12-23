/-
The normal operators along a curve with boundary as realised Fredholm operators.
-/
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.SmallTerms
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.DenseTargets

/-!
# Normal operators are realised by Fredholm operators

The operators that define the sign of a curve with boundary form a path of Fredholm operators of
index zero.

## Main result

* `BareCurves.exists_normalRealisation`
-/

open Filter FloerAnalysis.Orientation Manifold Set SingularInstanton SkeinCount
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- **The normal operators** along a curve with boundary are realised by a path of Fredholm
operators, of index zero if there is a complex volume form.  Forms that vanish near the boundary are
dense, forms that vary continuously do so in the Banach space, and small terms of order one are
small. -/
theorem exists_normalRealisation (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    ∃ (U0 : Submodule ℝ (S → E)) (T0 T1 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (W V : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (R : Realisation U0 T0 (pointForms S E) W V) (L : ℝ → W →L[ℝ] V),
      (U0 : Set (S → E)) = normalSections u i I ∧
        (T0 : Set _) = bundleForms J u (fun p => -(I p).comp (I p)) ∧
        (T1 : Set _) = normalForms J u I ∧
        (∀ f, f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0) ∧
        (∀ (y : V) (η : ℝ), 0 < η → ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η) ∧
        (∀ r, R.Realises (normalOperator J u I r) (L r) ∧ IsFredholm (L r) ∧
          ∀ Ω, IsRealVolume J i u Ω → (L r).toLinearMap.index = 0) ∧ Continuous L ∧
        (∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → T0),
          (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
            (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
              Continuous fun τ => R.tgt (f τ)) ∧
        ∀ {Θ : Type} [TopologicalSpace Θ] (τ₀ : Θ)
          (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E), IsSmallTerm u τ₀ G →
          ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0), f.1 = G τ w.1 →
            ‖R.tgt f‖ ≤ ε * ‖R.emb w‖ := by
  obtain ⟨hπ, hsec, A, hA, hop⟩ := isSubbundle_normal hu hI
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, hf, -, hsmall⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by
      rw [hT']
      simp [normalForms, bundleForms, neg_eq_iff_eq_neg, and_assoc])
  have hr (r : ℝ) : (fun p => r • A p) ∈ bundlePotentials J u fun p => -(I p).comp (I p) :=
    fun w hw => (hT' _).1 (T0.smul_mem r ((hT' _).2 (hA w hw)))
  have hR' (r : ℝ) : R.Realises (normalOperator J u I r) (L ⟨_, hr r⟩) :=
    (hR _).1.congr fun w hw => hop r w (hU ▸ hw)
  refine ⟨U0, T0, T1, W, V, _, _, inferInstance, _, _, inferInstance, R, fun r => L ⟨_, hr r⟩, hU,
    hT, hT1, hT1', fun y η hη => ?_,
    fun r => ⟨hR' r, (hR _).2, fun Ω hΩ =>
      index_eq_zero hu hI hΩ (hr r) hU hT R (hR ⟨_, hr r⟩).1 (hR _).2⟩,
    hcont (fun r : ℝ => ⟨_, hr r⟩) fun w hw => ?_, hf,
    fun τ₀ G hG => hsmall τ₀ G hG.1 hG.2 hG.3 hG.4 hG.5⟩
  · obtain ⟨f, hf, hfy⟩ := hd y η hη
    exact ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩
  · have h1 := contMDiff_field_iff.1 ((hA w hw).1.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := (𝓡∂ 2).tangent) (M := ℝ)))
    exact (contMDiff_field_iff.2 fun p => ⟨(h1 p).1, (contMDiffAt_fst.smul (h1 p).2
      ).congr_of_eventuallyEq (.of_forall fun _ => map_smul _ _ _)⟩).continuous

end BareCurves

end
