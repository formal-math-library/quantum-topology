/-
Translates of smooth Euler structures by all classes of first homology.
-/
import Canon.Lemmas.EulerStructure.Bijection.Proofs.RegularNeighborhood
import Canon.Lemmas.EulerStructure.Bijection.TurnedOver
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.InteriorManifold
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.PushInterior
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The existence of translates

On a connected three-manifold, which may have boundary and need not be orientable, every class of
first homology is that of a simple closed curve in the interior with a regular neighbourhood.
Every smooth Euler structure is the class of a field that runs against the curve there, and the
field turned over gives the translate of the structure by the class.

## Main results

* `SmoothEulerStructure.exists_isRegularNeighborhood_cycleClass`: the curve and its neighbourhood.
* `SmoothEulerStructure.exists_isTranslate`: every smooth Euler structure of a connected
  three-manifold has a translate by every class of first homology.
-/

open Set Function Module AlgebraicTopology
open HandleCalculus.Wall (IsEmbeddedLoop)
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

/-- A smooth embedded closed curve in a three-manifold without boundary has a regular neighbourhood,
also after an embedding onto an open set of a manifold with boundary. -/
theorem exists_isRegularNeighborhood_of_isEmbeddedLoop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] [T2Space X] {δ : C(Circle, X)} (hδ : ContMDiff (𝓡 1) (𝓡 3) ∞ δ)
    (hδe : IsEmbeddedLoop (𝓡 3) δ) {j : X → M} (hj : IsLocalDiffeomorph (𝓡 3) I ∞ j)
    (hji : Injective j) :
    ∃ V, IsRegularNeighborhood I V ∧ ∀ s, V (s, 0) = j (δ (Circle.exp s)) := by
  obtain ⟨M', hKM, N, ι, U, r, hι, hU, hr, hmem, hinv⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := 3)
      (isCompact_range δ.continuous) (range_nonempty _)
  let δ' : Circle → M' := fun θ => ⟨δ θ, hKM (mem_range_self θ)⟩
  have hδ' : ContMDiff (𝓡 1) (𝓡 3) ∞ δ' := fun θ =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (hδ θ)
  have hc := HandleCalculus.Wall.contMDiff_comp_circleExp hδ'
  exact exists_isRegularNeighborhood_of_retraction hι hU hr hmem hinv hc
    (fun s t => by
      rw [eq_comm, Subtype.ext_iff, hδe.1.eq_iff, Circle.exp_eq_exp])
    (fun s x y hxy => by
      have h1 : mfderiv 𝓘(ℝ) (𝓡 3) (fun u => δ (Circle.exp u)) s =
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : M' → X) (δ' (Circle.exp s))).comp
            (mfderiv 𝓘(ℝ) (𝓡 3) (fun u => δ' (Circle.exp u)) s) :=
        mfderiv_comp s ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hc.mdifferentiableAt (by simp))
      refine hδe.2 s ?_
      rw [h1]
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : M' → X) _) hxy)
    (fun y : M' => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val M' y)
      (hj _)) (hji.comp Subtype.val_injective)

/-- Every class of first homology of a connected three-manifold is that of a simple closed curve in
the interior which has a regular neighbourhood. -/
theorem exists_isRegularNeighborhood_cycleClass {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [ConnectedSpace M] (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃ (V : ℝ × ℂ → M) (l : C(stdSimplex ℝ (Fin 2), M)), IsRegularNeighborhood I V ∧
      (∀ x, l x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 l) = h := by
  -- the same manifold, charted on a Euclidean space
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let J := I.transContinuousLinearEquiv e
  obtain ⟨X, _, _, _, _, ι, hι, hιo, hιr⟩ := Manifold.exists_interiorManifold J M
  -- a closed curve of the class, in the interior
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x₀ h
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_representsLoop_self (Additive.toMul a)
  obtain ⟨Q, -, -, hQ⟩ := ModelWithCorners.exists_push_interior (J := J)
    (isCompact_singleton (x := x₀)) isOpen_univ (subset_univ _)
  obtain ⟨f, hf, hf0, -, -, hf1⟩ := Manifold.exists_interiorPush (I := J)
    (hQ x₀ (mem_singleton _)) (isCompact_range c.continuous)
  choose γ hγ using fun θ => hιr.ge (hf1 (c θ) (mem_range_self θ))
  have hγc : Continuous γ := hιo.isInducing.continuous_iff.2
    ((hf.comp (continuous_const.prodMk c.continuous)).congr fun θ => (hγ θ).symm)
  obtain ⟨δ₀, hδ₀, hγ₀⟩ := FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic (n := 3) ⟨γ, hγc⟩
  obtain ⟨δ, hδ, hδe, hγ₁⟩ :=
    FloerAnalysis.LoopSurgery.exists_isEmbeddedLoop_homotopic (n := 3) (by norm_num) hδ₀
  let ιc : C(X, M) := ⟨ι, hιo.continuous⟩
  have hhom : c.Homotopic (ιc.comp δ) := by
    refine ContinuousMap.Homotopic.trans ⟨{
      toFun := fun x => f (x.1, c x.2)
      continuous_toFun := hf.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))
      map_zero_left := fun θ => hf0 _
      map_one_left := fun θ => (hγ θ).symm }⟩
      ((ContinuousMap.Homotopic.refl ιc).comp (hγ₀.trans hγ₁))
  obtain ⟨V, hV, hV0⟩ := exists_isRegularNeighborhood_of_isEmbeddedLoop hδ hδe hι hιo.injective
  refine ⟨V, (ιc.comp δ).comp Circle.loopSimplex, ⟨fun p => ?_, hV.2⟩, fun x => ?_, ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (hV.1 p)
      ((ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm.isLocalDiffeomorph _)
  · exact (congrArg (ιc.comp δ) (Circle.loopSimplex_apply x)).trans (hV0 _).symm
  · rw [← ofMul_toMul a, ← cycleClass_loopChain hc, symm_loopChain]
    exact (Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ hhom).symm

/-- **Translates exist.**  Every smooth Euler structure of a connected three-manifold, with or
without boundary, has a translate by every class of first homology. -/
theorem exists_isTranslate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s : SmoothEulerStructure I M) :
    ∃ t, IsTranslate h s t := by
  induction s using Quotient.ind with
  | _ G =>
    obtain ⟨V, l, hV, hl, hlh⟩ := exists_isRegularNeighborhood_cycleClass hE I h
    obtain ⟨hd, τ, hτ, hturn⟩ := id hV
    have hττ : ∀ w, τ (τ w) = w := by
      rcases hτ with rfl | rfl
      · exact fun w => rfl
      · exact Complex.conj_conj
    obtain ⟨u, hu, hGu, huV⟩ := exists_straight hturn hd hττ G.2
    obtain ⟨v, hv, hvV, hvo⟩ := exists_turned_over hturn hd hu huV
    exact ⟨mk v hv, V, l, u, v, hu, hv, hV, hl, hlh, fun θ r hr => ⟨huV (θ, r) hr, by
      rw [← Manifold3.ZeroSurgery.twistCoords_eq]
      exact hvV (θ, r) hr⟩, hvo, (Quotient.sound hGu).symm, rfl⟩

end SmoothEulerStructure
