/-
Lemmas only: systems of orientations carried between a based diagram and its image, with all counts.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.CarriedSystems

/-!
# Carried systems and the counts of the hat classes

The systems carried between a based diagram and its image under a diffeomorphism have the same
signed counts of the hat classes between corresponding generators, and not only the same homology.

## Main results

* `ComparisonTheorems.HatHomology.exists_pushed_counts`: to the image.
* `ComparisonTheorems.HatHomology.exists_pulled_counts`: back from it.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.SymFamily FarFloer.Based FarFloer.Sutured

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- Systems with the same signs of the discs of a path have the same counts. -/
theorem signedCount_eq_of_diskSign_eq {E : BasedDiagram}
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ E.lower)) (torus (range ∘ E.upper))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ E.lower)) (torus (range ∘ E.upper))}
    {K : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    {x y : E.Generator}
    (h : ∀ φ O, o.diskSign (x := x) (y := y) K φ O = o'.diskSign (x := x) (y := y) K φ O)
    (C : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 → Prop) :
    o.signedCount K x y C = o'.signedCount K x y C := by
  simp only [CoherentOrientation.signedCount, h]

variable (D : BasedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}
  (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
  (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
  (hΦ : ∀ (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u →
      ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
        ((symmetricMap h).comp u)
        (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
          (torus (range ∘ (D.pushforward h hh).upper))
          (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
  {A' : AnalyticData (D.pushforward h hh)}
  (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (pullbackPath Φ K))

include hA hB hΦ hP

/-- **The pushed system.**  A system for all tamed paths gives one for the data on the image with
the same signed counts. -/
theorem exists_pushed_counts
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ∃ o' : Systems A', ∀ K, A'.IsPath K → ∀ x y : D.Generator,
      o'.signedCount K (D.pushGenerator h hh x) (D.pushGenerator h hh y)
          (IsHatClass (D.pushforward h hh) (D.pushGenerator h hh x) (D.pushGenerator h hh y)) =
        õ.signedCount (pullbackPath Φ K) x y (IsHatClass D x y) := by
  have hα : Φ '' torus (range ∘ D.lower) = torus (range ∘ (D.pushforward h hh).lower) :=
    D.image_torus_push h hA
  have hβ : Φ '' torus (range ∘ D.upper) = torus (range ∘ (D.pushforward h hh).upper) :=
    D.image_torus_push h hB
  have hα' := image_symm_eq hα
  have hβ' := image_symm_eq hβ
  have hPc : ContinuousOn (pullbackPath Φ) {K | A'.IsPath K} := fun K hK =>
    (tendsto_pullbackPath Φ hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ K ∈ {K | A'.IsPath K}, Intertwines Φ.symm K (pullbackPath Φ K) := fun K _ =>
    (intertwines_pullbackPath Φ K).symm
  have hP' : MapsTo (pullbackPath Φ) {K | A'.IsPath K}
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun K hK => hP K hK
  refine ⟨pullbackOrientation hα' hβ' hP' hPc hPi õ, fun K hK x y => ?_⟩
  have hback : ∀ w : D.Generator, intersectionImage hα' hβ' (D.pushGenerator h hh w) = w :=
    fun w => Subtype.ext ((congrArg Φ.symm (hA _ w.2.1).symm).trans (Φ.symm_apply_apply _))
  have hC : ∀ φ', IsHatClass D (intersectionImage hα' hβ' (D.pushGenerator h hh x))
        (intersectionImage hα' hβ' (D.pushGenerator h hh y)) (classImage hα' hβ' rfl rfl φ') ↔
      IsHatClass (D.pushforward h hh) (D.pushGenerator h hh x) (D.pushGenerator h hh y) φ' := by
    rintro ⟨u⟩
    refine (D.isHatClass_classImage_iff h hh hA hB hΦ (x' := D.pushGenerator h hh x)
      (y' := D.pushGenerator h hh y) (Φ.apply_symm_apply _) (Φ.apply_symm_apply _) _).symm.trans
        (iff_of_eq (congrArg _ ?_))
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.apply_symm_apply _))
  refine (signedCount_pullback hα' hβ' hP' hPc hPi õ hK hC).symm.trans ?_
  rw [hback x, hback y]

/-- **The pulled system.**  Every system for the data on the image has one for all tamed paths with
the same signed counts. -/
theorem exists_pulled_counts (o' : Systems A') :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ K, A'.IsPath K → ∀ x y : D.Generator,
        o'.signedCount K (D.pushGenerator h hh x) (D.pushGenerator h hh y)
            (IsHatClass (D.pushforward h hh) (D.pushGenerator h hh x) (D.pushGenerator h hh y)) =
          õ.signedCount (pullbackPath Φ K) x y (IsHatClass D x y) := by
  have : NeZero (D.pushforward h hh).d := ⟨(D.pushforward h hh).d_pos.ne'⟩
  have hα : Φ '' torus (range ∘ D.lower) = torus (range ∘ (D.pushforward h hh).lower) :=
    D.image_torus_push h hA
  have hβ : Φ '' torus (range ∘ D.upper) = torus (range ∘ (D.pushforward h hh).upper) :=
    D.image_torus_push h hB
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  obtain ⟨O⟩ := nonempty_coherentOrientation hF
    (P := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) fun _ h => h
  -- the base system on the image
  let B : Set (EndomorphismPath 𝓘(ℝ, Fin (D.pushforward h hh).d → ℂ)
      (SymmetricProductSpace (D.pushforward h hh).Surface (D.pushforward h hh).d)) :=
    {K | IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K ∧
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (pullbackPath Φ K)}
  have hBmaps : MapsTo (pullbackPath Φ) B
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := fun _ hK => hK.2
  have hBc : ContinuousOn (pullbackPath Φ) B := fun K hK =>
    (tendsto_pullbackPath Φ hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  let Ob := pullbackOrientation (image_symm_eq hα) (image_symm_eq hβ) hBmaps hBc
    (fun K _ => (intertwines_pullbackPath Φ K).symm) O
  -- the twist
  have hl' := fun k => contMDiff_circle_angle ((D.pushforward h hh).lower_isSmoothEmbedding k)
  have hu' := fun k => contMDiff_circle_angle ((D.pushforward h hh).upper_isSmoothEmbedding k)
  obtain ⟨F', hF'⟩ :=
    exists_framedTori (D.pushforward h hh).isCurveFamily_lower
      (D.pushforward h hh).isCurveFamily_upper (D.pushforward h hh).crosses hl' hu'
  have hJi := A'.toNearlySymmetricData.isPath_complexStructurePath
  have hsub : {K | A'.IsPath K} ⊆ B := fun K hK => ⟨hK.1, hP K hK⟩
  obtain ⟨o₂, ho₂⟩ := FarFloer.Signs.exists_extension_of_base
    (hasFlatCharts_tori (D.pushforward h hh).isCurveFamily_lower
      (D.pushforward h hh).isCurveFamily_upper (D.pushforward h hh).crosses hl' hu') hF'
    (paths_subset_tamed A') (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁) hJi
    (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε =>
      FarFloer.Signs.hasSignRatio_one_of_boundary_const F' hJi (fun _ _ _ => rfl)
        ⟨w, hw, rfl, hwx⟩ hε)
    Ob hsub o'
  -- carried back
  have hQmaps : MapsTo (pullbackPath Φ.symm)
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} B := fun J hJ =>
    ⟨(isAlmostComplexPath_iff (intertwines_pullbackPath Φ.symm J)).1 hJ.1,
      (eq_pullbackPath (intertwines_pullbackPath Φ.symm J).symm) ▸ hJ⟩
  have hQc : ContinuousOn (pullbackPath Φ.symm)
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hQi : ∀ J ∈ {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J},
      Intertwines Φ J (pullbackPath Φ.symm J) := fun J _ =>
    (intertwines_pullbackPath Φ.symm J).symm
  refine ⟨pullbackOrientation hα hβ hQmaps hQc hQi o₂, fun K hK x y => ?_⟩
  have himage : ∀ w : D.Generator, intersectionImage hα hβ w = D.pushGenerator h hh w :=
    fun w => Subtype.ext (hA _ w.2.1)
  have key := signedCount_pullback hα hβ hQmaps hQc hQi o₂ (J := pullbackPath Φ K) (hP K hK)
    (x := x) (y := y) (C := IsHatClass D x y)
    (C' := IsHatClass (D.pushforward h hh) (intersectionImage hα hβ x) (intersectionImage hα hβ y))
    fun φ => D.isHatClass_classImage_iff h hh hA hB hΦ rfl rfl φ
  rw [himage x, himage y, show pullbackPath Φ.symm (pullbackPath Φ K) = K from
    (eq_pullbackPath (intertwines_pullbackPath Φ K).symm).symm] at key
  rw [← key]
  exact signedCount_eq_of_diskSign_eq (fun φ P => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := o')
    hK (hsub hK) (fun r b hr hb => ho₂ φ K r b hK hr hb) P).symm) _

end ComparisonTheorems.HatHomology

end
