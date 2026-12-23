import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimitProd

open Set Topology

noncomputable section

namespace RealInfinity

/-- The standard inclusion `ι_k : ℝᵏ → ℝ^∞` is continuous for the direct limit topology of `ℝ^∞`:
it lands in the stage `ℝᵏ`, coordinate by coordinate continuously.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example (finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_ofEuclidean (k : ℕ) : Continuous (ofEuclidean k) := by
  let _ := stageTopology
  have hmem : ∀ y, ofEuclidean k y ∈ stage k := fun y ↦ by
    rw [← range_ofEuclidean]
    exact ⟨y, rfl⟩
  let χ : EuclideanSpace ℝ (Fin k) → stage k := fun y ↦ ⟨ofEuclidean k y, hmem y⟩
  have hχ : Continuous χ := by
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    have he : ∀ y, ((fun x : stage k ↦ ⇑(x : RealInfinity)) ∘ χ) y i =
        if h : i < k then y ⟨i, h⟩ else 0 := fun y ↦ ofEuclidean_apply k y i
    simp only [he]
    by_cases h : i < k
    · simp only [dif_pos h]
      exact (EuclideanSpace.proj (⟨i, h⟩ : Fin k)).continuous
    · simp only [dif_neg h]
      exact continuous_const
  exact (isSeqColimit_stage.continuous k).comp hχ

/-- `ℝ^∞` is the sequential colimit of the Euclidean spaces `ℝᵏ` along the standard inclusions
`ι_k = RealInfinity.ofEuclidean k`: this is the usual description of `ℝ^∞` as the union of
the `ℝᵏ`, with the stages taken as Euclidean spaces rather than as subsets.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example (finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isSeqColimit_ofEuclidean :
    IsSeqUnion (fun k ↦ EuclideanSpace ℝ (Fin k)) fun k ↦ ofEuclidean k where
  injective := ofEuclidean_injective
  exists_comp k := ⟨EuclideanSpace.stageInclusion k,
    (EuclideanSpace.stageInclusion k).continuous,
    funext fun x ↦ ofEuclidean_stageInclusion k x⟩
  exists_eq x := by
    obtain ⟨k, hk⟩ := exists_stage_mem x
    rw [← range_ofEuclidean] at hk
    obtain ⟨y, hy⟩ := hk
    exact ⟨k, y, hy⟩
  isOpen_iff U := by
    refine ⟨fun hU k ↦ hU.preimage (continuous_ofEuclidean k), fun hU ↦ ?_⟩
    let _ := stageTopology
    refine (isSeqColimit_stage.isOpen_iff U).2 fun k ↦ ?_
    let ψ : stage k → EuclideanSpace ℝ (Fin k) :=
      fun x ↦ WithLp.toLp 2 fun i : Fin k ↦ (x : RealInfinity) i
    have hψ : Continuous ψ := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (continuous_apply (i : ℕ)).comp continuous_induced_dom)
    have hcomp : ∀ x : stage k, ofEuclidean k (ψ x) = x := fun x ↦ by
      refine Finsupp.ext fun i ↦ ?_
      refine (ofEuclidean_apply k (ψ x) i).trans ?_
      split_ifs with h
      · rfl
      · exact (x.2 i (not_lt.1 h)).symm
    have he : ((↑) : stage k → RealInfinity) ⁻¹' U = ψ ⁻¹' (ofEuclidean k ⁻¹' U) := by
      ext x
      simp only [mem_preimage, hcomp]
    rw [he]
    exact (hU k).preimage hψ

end RealInfinity

namespace Grassmannian

variable {n : ℕ}

/-- A continuous injective linear map `f : V → W` induces a continuous map `G_n(V) → G_n(W)`,
`X ↦ f(X)`: on frames it is `v ↦ f ∘ v`, and `G_n` carries the quotient topology of the frames.
The map is given through any `g` with `g X = f(X)`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example (finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (f : V →ₗ[ℝ] W)
    (hf : Function.Injective f) (hc : Continuous f) {g : Grassmannian ℝ V n → Grassmannian ℝ W n}
    (hg : ∀ X, (g X).1 = X.1.map f) : Continuous g := by
  refine continuous_coinduced_dom.2 ?_
  let F : StiefelManifold ℝ V n → StiefelManifold ℝ W n := fun v ↦
    ⟨f ∘ v.1, v.2.map' f (LinearMap.ker_eq_bot.2 hf)⟩
  have hF : Continuous F := (continuous_pi fun i ↦
    hc.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  have he : g ∘ StiefelManifold.span = StiefelManifold.span ∘ F := by
    funext v
    refine Subtype.ext ?_
    simp only [Function.comp_apply, hg, StiefelManifold.span, F, Submodule.map_span,
      Set.range_comp]
  rw [he]
  exact continuous_coinduced_rng.comp hF

/-- The image under `G_n(ℝᵏ) → BO(n)` of the span of a frame `v` of `ℝᵏ` is the span of the frame
`ι_k ∘ v` of `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example (finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem toBO_span {k : ℕ} (v : StiefelManifold ℝ (EuclideanSpace ℝ (Fin k)) n) :
    toBO v.span = StiefelManifold.span ⟨RealInfinity.ofEuclidean k ∘ v.1,
      v.2.map' _ (LinearMap.ker_eq_bot.2 (RealInfinity.ofEuclidean_injective k))⟩ := by
  refine Subtype.ext ?_
  simp only [toBO, StiefelManifold.span, Submodule.map_span, Set.range_comp]

/-- `G_n(ℝ^∞) = BO(n)`, with Canon's quotient topology, is the sequential colimit of the finite
Grassmannians `G_n(ℝᵏ)` along the inclusions `Grassmannian.toBO`: a subset of `BO(n)` is open
exactly when its trace on every `G_n(ℝᵏ)` is open. The stages with `k < n` are empty.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11: The Grassmannian manifold and the universal bundle, §11.2;
Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isSeqColimit_toBO (n : ℕ) :
    IsSeqUnion (fun k ↦ Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n)
      fun k ↦ toBO (n := n) (k := k) := by
  have hcont : ∀ k, Continuous (toBO (n := n) (k := k)) := fun k ↦
    continuous_of_map (RealInfinity.ofEuclidean k) (RealInfinity.ofEuclidean_injective k)
      (RealInfinity.continuous_ofEuclidean k) fun _ ↦ rfl
  refine ⟨fun k ↦ toBO_injective n k, fun k ↦ ?_, fun L ↦ ?_, fun U ↦ ?_⟩
  · let s := (EuclideanSpace.stageInclusion k).toLinearMap
    have hs : Function.Injective s := (EuclideanSpace.stageInclusion k).injective
    let u : Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n →
        Grassmannian ℝ (EuclideanSpace ℝ (Fin (k + 1))) n := fun ℓ ↦
      ⟨ℓ.1.map s, (rank_map_eq hs ℓ.1).trans ℓ.2⟩
    have hιs : (RealInfinity.ofEuclidean (k + 1)).comp s = RealInfinity.ofEuclidean k :=
      LinearMap.ext fun x ↦ RealInfinity.ofEuclidean_stageInclusion k x
    refine ⟨u, continuous_of_map s hs (EuclideanSpace.stageInclusion k).continuous
      fun _ ↦ rfl, funext fun ℓ ↦ Subtype.ext ?_⟩
    show (ℓ.1.map s).map (RealInfinity.ofEuclidean (k + 1)) = ℓ.1.map (RealInfinity.ofEuclidean k)
    rw [← Submodule.map_comp, hιs]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_range_toBO n).symm ▸ mem_univ L)
    obtain ⟨y, hy⟩ := hk
    exact ⟨k, y, hy⟩
  · refine ⟨fun hU k ↦ hU.preimage (hcont k), fun hU ↦ ?_⟩
    let T : Set (Fin n → RealInfinity) :=
      {v | ∃ h : LinearIndependent ℝ v, StiefelManifold.span ⟨v, h⟩ ∈ U}
    have hP : IsSeqUnion (fun k ↦ Fin n → EuclideanSpace ℝ (Fin k))
        fun k (f : Fin n → EuclideanSpace ℝ (Fin k)) i ↦ RealInfinity.ofEuclidean k (f i) :=
      IsSeqUnion.pi fun _ ↦ RealInfinity.isSeqColimit_ofEuclidean
    have hT : IsOpen T := by
      refine (hP.isOpen_iff T).2 fun k ↦ ?_
      have hV : IsOpen {x : Fin n → EuclideanSpace ℝ (Fin k) | LinearIndependent ℝ x} :=
        isOpen_setOfPred_linearIndependent
      have hS : IsOpen (StiefelManifold.span ⁻¹' (toBO ⁻¹' U) :
          Set (StiefelManifold ℝ (EuclideanSpace ℝ (Fin k)) n)) :=
        isOpen_coinduced.1 (hU k)
      convert hV.isOpenMap_subtype_val _ hS using 1
      ext x
      constructor
      · rintro ⟨h, hx⟩
        have hx' : LinearIndependent ℝ x := LinearIndependent.of_comp _ h
        refine ⟨⟨x, hx'⟩, ?_, rfl⟩
        show toBO (StiefelManifold.span ⟨x, hx'⟩) ∈ U
        rw [toBO_span]
        exact hx
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v.2.map' _ (LinearMap.ker_eq_bot.2 (RealInfinity.ofEuclidean_injective k)), ?_⟩
        have hv' : toBO (StiefelManifold.span (K := ℝ) ⟨v.1, v.2⟩) ∈ U := hv
        rw [toBO_span] at hv'
        exact hv'
    refine isOpen_coinduced.2 (isOpen_induced_iff.2 ⟨T, hT, ?_⟩)
    ext v
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨v.2, hv⟩⟩

/-- `G_n(ℝ^∞) = BO(n)` is the sequential colimit of the print's stages
`G_n(ℝⁿ) ⊂ G_n(ℝⁿ⁺¹) ⊂ ⋯ ⊂ G_n(ℝ^{n+k}) ⊂ ⋯`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11: The Grassmannian manifold and the universal bundle, §11.2;
Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isSeqColimit_toBO_add (n : ℕ) :
    IsSeqUnion (fun k ↦ Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n)
      fun k ↦ toBO (n := n) (k := n + k) :=
  (isSeqColimit_toBO n).shift n

/-- Each finite Grassmannian `G_n(ℝᵏ)` is locally compact: it is the image of the open subset
`V_n(ℝᵏ)` of the locally compact `(ℝᵏ)ⁿ` under the open continuous surjection
`q = StiefelManifold.span`. (The print has `G_n(ℝ^{n+k})` compact, Lemma 5.1; only local
compactness is used with Lemma 5.5.)


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Corollary 3.3; Miller,
Lectures on Algebraic Topology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem locallyCompactSpace_euclidean (n k : ℕ) :
    LocallyCompactSpace (Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n) := by
  have : LocallyCompactSpace (StiefelManifold ℝ (EuclideanSpace ℝ (Fin k)) n) :=
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k))
      (ι := Fin n)).locallyCompactSpace
  exact IsOpenQuotientMap.locallyCompactSpace
    ⟨span_surjective, continuous_coinduced_rng, isOpenMap_span⟩

end Grassmannian

namespace BO

/-- The usual criterion: a subset of `G_n(ℝ^∞) = BO(n)` is open if and only if its
intersection with `G_n(ℝ^{n+k})` (its preimage under `Grassmannian.toBO`) is open as a subset
of `G_n(ℝ^{n+k})` for each `k`.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11: The Grassmannian manifold and the universal bundle, §11.2;
Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_iff {n : ℕ} (U : Set (BO n)) :
    IsOpen U ↔ ∀ k, IsOpen (Grassmannian.toBO (n := n) (k := n + k) ⁻¹' U) :=
  (Grassmannian.isSeqColimit_toBO_add n).isOpen_iff U

/-- The print's criterion for closed sets: a subset of `G_n(ℝ^∞) = BO(n)` is closed if and only if
its intersection with `G_n(ℝ^{n+k})` is closed as a subset of `G_n(ℝ^{n+k})` for each `k`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11: The Grassmannian manifold and the universal bundle, §11.2;
Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isClosed_iff {n : ℕ} (C : Set (BO n)) :
    IsClosed C ↔ ∀ k, IsClosed (Grassmannian.toBO (n := n) (k := n + k) ⁻¹' C) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  simp only [preimage_compl, isOpen_compl_iff]

/-- Lemma 5.5 for `G_n(ℝ^∞) × Y`, `Y` locally compact: the product topology on `BO(n) × Y` is the
direct limit topology of the stages `G_n(ℝ^{n+k}) × Y`. With `Y = X₀` this is
`G_n(ℝ^∞) × X₀`; the print's `U × X₀` is an open subset, not treated here.


Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7; Randal-Williams, Characteristic classes and K-theory.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isSeqColimit_prod (n : ℕ) (Y : Type*) [TopologicalSpace Y] [LocallyCompactSpace Y] :
    IsSeqUnion (fun k ↦ Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n × Y)
      fun k ↦ Prod.map (Grassmannian.toBO (n := n) (k := n + k)) (id : Y → Y) :=
  haveI := fun k ↦ Grassmannian.locallyCompactSpace_euclidean n (n + k)
  (Grassmannian.isSeqColimit_toBO_add n).prod_const

end BO
