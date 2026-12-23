/-
The handlebody of the 0-framed Hopf link in the product of two 2-spheres.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Knot.Framing
import Canon.Knot.Standard
import Canon.Lasagna.HandleCoordinates
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Lasagna.HandleClass.Coordinates
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.HandleMaps
import Canon.Lemmas.Lasagna.SphereSquare.Orientations
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.SingularHomology.ChartBall

/-!
# The handles of the Hopf link in `S² × S²`

The handlebody of a 0-framed Hopf link is `S² × S²` less an open ball, for each orientation, and its
second homology is that of `S² × S²`.  So the cores of the two handles give coordinates there.

## Main results

* `StatementNotions.surjective_homologyMap_of_range`: the complement of an open ball carries the
  homology off the dimension.
* `StatementNotions.exists_hopf_handles`: the handlebody in `S² × S²` and the coordinates.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology Set Function CategoryTheory Lasagna

noncomputable section

namespace StatementNotions

section Homology

variable (R : Type) [CommRing R] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X W : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace W]

/-- A manifold has no local homology along an open ball of a chart off the dimension. -/
theorem isZero_homologyAlong_of_chart (e : OpenPartialHomeomorph X E) {C K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hC : Convex ℝ C) (hCK : C ⊆ K) (hne : C.Nonempty)
    {i : ℕ} (hi : i ≠ Module.finrank ℝ E) :
    Limits.IsZero (homologyAlong R (e.symm '' C) i) := by
  obtain ⟨c, hc⟩ := hne
  have hy : e.symm c ∈ e.symm '' C := mem_image_of_mem _ hc
  have := homologyAlong.isIso_restrict_singleton_of_mem_symm_image R e hK hKt hC hCK hy i
  refine Limits.IsZero.of_iso ?_ (asIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i))
  have hs : e.symm c ∈ e.source := e.map_target (hKt (hCK hc))
  have h1 := homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank R
    (e.source.domRestrict e) e.isOpenEmbedding_restrict ⟨e.symm c, hs⟩ hi
  have h2 := homologyAlong.bijective_map R (Subtype.val : e.source → X)
    e.open_source.isOpenEmbedding_subtypeVal ⟨e.symm c, hs⟩ i
  have := ModuleCat.isZero_iff_subsingleton.1 h1
  have := h2.2.subsingleton
  exact ModuleCat.isZero_iff_subsingleton.2 this

/-- The complement of an open ball carries the homology off the dimension. -/
theorem surjective_homologyMap_of_range [CompactSpace W] (ι : C(W, X)) (hinj : Injective ι)
    (e : OpenPartialHomeomorph X E) {C K : Set E} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hC : Convex ℝ C) (hCK : C ⊆ K) (hne : C.Nonempty) (hr : range ι = (e.symm '' C)ᶜ)
    {i : ℕ} (hi : i ≠ Module.finrank ℝ E) :
    Surjective (HomologicalComplex.homologyMap (singularChainMap R ι) i).hom := by
  have h0 := ModuleCat.isZero_iff_subsingleton.1
    (isZero_homologyAlong_of_chart R e hK hKt hC hCK hne hi)
  intro x
  obtain ⟨z, rfl⟩ := (bijective_homologyMap_subtype_val_of_eq_univ R (univ : Set X) rfl i).2 x
  have hex := (relativeHomology.fromAbsolute_eq_zero_iff R univ (e.symm '' C)ᶜ
    (subset_univ _) i z).1 (Subsingleton.elim _ _)
  rw [← hr] at hex
  obtain ⟨y, rfl⟩ := hex
  let h : W ≃ₜ range ι := (ι.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hq := quasiIso_singularChainMap_of_homotopyEquiv R (h : C(W, range ι)) h.toHomotopyEquiv
    fun _ => rfl
  have hi' : IsIso (HomologicalComplex.homologyMap (singularChainMap R (h : C(W, range ι))) i) :=
    inferInstance
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (singularChainMap R (h : C(W, range ι))) i)).2 y
  have hcomp : HomologicalComplex.homologyMap (singularChainMap R ι) i =
      HomologicalComplex.homologyMap (singularChainMap R (h : C(W, range ι))) i ≫
        HomologicalComplex.homologyMap
          (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(range ι, X))) i := by
    rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp]
    rfl
  refine ⟨w, ?_⟩
  rw [hcomp, ← inclusionHomologyMap_comp_homologyMap_subtype_val R (subset_univ (range ι)) i]
  rfl

end Homology

/-- A ball in a manifold is an open ball of a chart. -/
theorem exists_ballChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {o : Manifold.Orientation I X} (φ : Ball o) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)),
      closedBall 0 1 ⊆ e.target ∧ ⇑e.symm = φ.toFun := by
  obtain ⟨U, hU, hcU, hsm, hinj, hpres, -⟩ := φ.exists_open'
  obtain ⟨e, he, -, hφ, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (n := ∞) hU hinj
    fun p hp => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (by
        filter_upwards [hU.mem_nhds hp] with q hq using hsm.contMDiffAt (hU.mem_nhds hq)) (by
        obtain ⟨A, hA, -⟩ := hpres p hp
        exact (funext hA) ▸ A.bijective)
  exact ⟨e.symm, hcU.trans he.ge, hφ⟩

/-- **The handles of the Hopf link in `S² × S²`.**  For each orientation of `S² × S²` the
handlebody of a 0-framed link that is the Hopf link up to orientations embeds as the complement of
an open ball, and the cores of its handles give coordinates on the second homology. -/
theorem exists_hopf_handles (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.UnorientedEquivalent Knot.hopfLink.toSphere) (T : Knot.Tube L) (hT : T.IsZeroFramed)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o' : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (η : Fin 2 → ℂ × ℂ → W)
      (κ' : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin 2 → ℤ))
      (ι : C(W, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (b : Ball o)
      (κ : (singularHomologyB ℤ 2).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₗ[ℤ] (Fin 2 → ℤ)),
      IsHandleCoordinates o' g η T κ' ∧ ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι ∧
      Function.Injective ι ∧ o'.Preserves o ι ∧ Set.range ι = (b.toFun '' ball 0 1)ᶜ ∧
      ∀ x, κ ((singularHomologyB ℤ 2).map (TopCat.ofHom ι) x) = κ' x := by
  -- it is enough to find the embedding
  suffices h : ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o' : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (η : Fin 2 → ℂ × ℂ → W)
      (ι : W → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (b : Ball o), IsHandleMaps o' T g η ∧ ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι ∧
      Function.Injective ι ∧ o'.Preserves o ι ∧ Set.range ι = (b.toFun '' ball 0 1)ᶜ by
    obtain ⟨W, _, _, _, _, _, o', g, η, ι, b, h, hι, hinj, ho, hr⟩ := h
    obtain ⟨κ', hκ', -⟩ := h.exists_isHandleCoordinates
    obtain ⟨κ₀⟩ := SphereSquare.nonempty_homology_linearEquiv
    obtain ⟨e, he, heb⟩ := exists_ballChart b
    let ι' : C(W, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨ι, hι.continuous⟩
    have hsurj := surjective_homologyMap_of_range ℤ ι' hinj e (isCompact_closedBall 0 1) he
      (convex_ball 0 1) ball_subset_closedBall (nonempty_ball.2 one_pos) (heb ▸ hr) (i := 2)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    let f := ((singularHomologyB ℤ 2).map (TopCat.ofHom ι')).hom
    have hf : Bijective f := by
      refine ⟨?_, hsurj⟩
      have h1 : Injective ((κ₀.toLinearMap ∘ₗ f) ∘ₗ κ'.symm.toLinearMap) :=
        OrzechProperty.injective_of_surjective_endomorphism _
          ((κ₀.surjective.comp hsurj).comp κ'.symm.surjective)
      intro x y hxy
      have h2 := h1 (a₁ := κ' x) (a₂ := κ' y) (by simp [hxy])
      exact κ'.injective h2
    refine ⟨W, _, ‹_›, _, ‹_›, o', g, η, κ', ι', b, (LinearEquiv.ofBijective f hf).symm.trans κ',
      hκ', hι, hinj, ho, hr, fun x => ?_⟩
    exact congrArg κ' ((LinearEquiv.ofBijective f hf).symm_apply_apply x)
  obtain ⟨W, _, _, _, _, _, o', ι, φ, hι, hinj, hor, hr, hdata⟩ :=
    SphereSquare.Handlebody.exists_handlebody
  obtain ⟨g, η, h⟩ := hdata L hL T hT
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg o SphereSquare.productOrientation with rfl | rfl
  · exact ⟨W, _, ‹_›, ‹_›, _, ‹_›, o', g, η, ι, φ, h, hι, hinj, hor, hr⟩
  obtain ⟨ψ, hψ⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 2) two_pos
    (Manifold.sphereOrientation 2)
  let f := ψ.prodCongr (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
  have hf : SphereSquare.productOrientation.Preserves (-SphereSquare.productOrientation) f := by
    rw [SphereSquare.productOrientation, ← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.Preserves.prodMap hψ
      (Manifold.Orientation.preserves_diffeomorph_refl _) (ψ.mdifferentiable (by simp))
      mdifferentiable_id
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, o', g, η, f ∘ ι, φ.push f hf, h, f.contMDiff.comp hι,
    f.injective.comp hinj, fun x => (hf _).comp (hor x) (f.mdifferentiable (by simp) _)
      (hι.mdifferentiable (by simp) x), ?_⟩
  rw [range_comp, hr, image_compl_eq (f := ⇑f) f.bijective, ← image_comp]
  rfl

end StatementNotions
