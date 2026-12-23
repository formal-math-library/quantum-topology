/-
Curves in a thickened compact surface as links in thickened closed surfaces.
-/
import Canon.Lemmas.Checks.StableReidemeister.ClosedHull
import Canon.Lemmas.Checks.StableReidemeister.Forward

/-!
# Closed models of curves

Closed curves in the thickening of a compact surface, possibly with boundary, are compared with a
link in the thickening of a closed surface: both come from one compact surface which embeds in the
two.  Joined systems of curves have isotopic closed models, and a closed model of curves over a
marked diagram has a regular projection.
-/

open Set Function Topology Skein.Fibred Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

section Embedding

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [TopologicalSpace F₂]
  [ChartedSpace H₁ F₁] [ChartedSpace H₂ F₂] [IsManifold I₁ ∞ F₁] [IsManifold I₂ ∞ F₂]
  {o₁ : Manifold.Orientation I₁ F₁} {o₂ : Manifold.Orientation I₂ F₂} {f : F₁ → F₂} {n : ℕ}

/-- A smooth family of core systems whose points are images of interior points under an embedding
is the image of a smooth family of core systems. -/
theorem IsOrientedEmbedding.exists_isCoreFamily (hf : IsOrientedEmbedding o₁ o₂ f)
    {C : ℝ → Fin n → ℝ → F₂} (hC : IsCoreFamily I₂ C)
    (h : ∀ u i s, ∃ x, I₁.IsInteriorPoint x ∧ f x = C u i s) :
    ∃ C₁ : ℝ → Fin n → ℝ → F₁, IsCoreFamily I₁ C₁ ∧ ∀ u i s, f (C₁ u i s) = C u i s := by
  have := FiniteDimensional.complete ℝ E₁
  have := FiniteDimensional.complete ℝ E₂
  choose C₁ hint heq using h
  refine ⟨C₁, ⟨fun i q => ?_, fun u hu => ?_⟩, heq⟩
  · have hloc := hf.isLocalDiffeomorphAt (hint q.1 i q.2)
    have hmem : C q.1 i q.2 ∈ hloc.localInverse.source :=
      heq q.1 i q.2 ▸ hloc.localInverse_mem_source
    have h1 := (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse.open_source.mem_nhds hmem)).comp q (hC.1 i q)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hC.1 i).continuous.continuousAt.eventually
      (hloc.localInverse.open_source.mem_nhds hmem)] with p hp
    exact hf.injective ((heq p.1 i p.2).trans (hloc.localInverse_right_inv hp).symm)
  · obtain ⟨c₁, h1, h2⟩ := hf.exists_isCoreSystem (hC.2 u hu) fun i s => ⟨_, hint u i s, heq u i s⟩
    have h3 : c₁ = C₁ u := funext fun i => funext fun s =>
      hf.injective ((h2 i s).trans (heq u i s).symm)
    exact h3 ▸ h1

/-- At the image of an interior point the inverse of an embedding is differentiable and preserves
the orientations. -/
theorem IsOrientedEmbedding.preservesAt_invFun [Nonempty F₁] (hf : IsOrientedEmbedding o₁ o₂ f)
    {x : F₁} (hx : I₁.IsInteriorPoint x) :
    MDifferentiableAt I₂ I₁ (invFun f) (f x) ∧ o₂.PreservesAt o₁ (invFun f) (f x) := by
  have := FiniteDimensional.complete ℝ E₁
  have := FiniteDimensional.complete ℝ E₂
  have hloc := hf.isLocalDiffeomorphAt hx
  have hmem := hloc.localInverse_mem_source
  have h1 : invFun f =ᶠ[𝓝 (f x)] hloc.localInverse := by
    filter_upwards [hloc.localInverse.open_source.mem_nhds hmem] with y hy
    exact (congrArg (invFun f) (hloc.localInverse_right_inv hy).symm).trans
      (leftInverse_invFun hf.injective _)
  have h2 : MDifferentiableAt I₂ I₁ (invFun f) (f x) :=
    ((hloc.localInverse_contMDiffOn.contMDiffAt (hloc.localInverse.open_source.mem_nhds
      hmem)).mdifferentiableAt (by simp)).congr_of_eventuallyEq h1
  refine ⟨h2, (hf.preserves x).of_comp_right ?_ h2 (hf.mdifferentiableAt x)⟩
  rw [invFun_comp hf.injective]
  exact o₁.preservesAt_id x

end Embedding

/-- Curves joined to a link in a thickened surface are an isotopic link. -/
theorem exists_withLink_of_joined {P : Virtual.SurfaceLink}
    {c : Fin P.n → ℝ → P.S × unitInterval} (h : Joined (P.model.prod (𝓡∂ 1)) P.link c) :
    ∃ (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
      (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
      (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x),
      P.IsIsotopic (P.withLink L h₁ h₂) ∧ ∀ i t, L i t = c i t :=
  ⟨linkOf h.right,
    fun i t => (isInteriorPoint_thick_iff.1 (h.right.isInteriorPoint_of_two_pi i t)).2, fun x => by
      obtain ⟨i, t, hx⟩ := P.meets x
      exact ⟨i, t, connectedComponent_eq hx ▸ h.mem_connectedComponent i t⟩,
    ⟨_, _, _, ⟨Equiv.refl _, Joined.isotopicB (L' := linkOf h.right) h⟩, rfl⟩, fun _ _ => rfl⟩

/-- The link `P` in a thickened closed surface is a **closed model** of the curves `c` in a
thickened compact surface: both come from curves in the thickening of a compact surface which
embeds in the two surfaces, the components being matched in some way. -/
def IsClosedModel {Z : CompactSurface} {n : ℕ} (c : Fin n → ℝ → Z.carrier × unitInterval)
    (P : Virtual.SurfaceLink) : Prop :=
  ∃ (W : CompactSurface) (j : W.carrier → Z.carrier) (s : W.carrier → P.S)
    (e : Fin n ≃ Fin P.n) (b : Fin n → ℝ → W.carrier × unitInterval),
    IsOrientedEmbedding W.orientation Z.orientation j ∧
      IsOrientedEmbedding W.orientation P.orientation s ∧
      (∀ i t, (𝓡∂ 2).IsInteriorPoint (b i t).1) ∧ (∀ i t, Prod.map j id (b i t) = c i t) ∧
      ∀ i t, Prod.map s id (b i t) = P.link (e i) t

/-- **Joined systems of curves have isotopic closed models.** -/
theorem exists_isClosedModel_of_joined {Z : CompactSurface} {n : ℕ}
    {c c' : Fin n → ℝ → Z.carrier × unitInterval} (h : Joined ((𝓡∂ 2).prod (𝓡∂ 1)) c c') :
    ∃ P Q : Virtual.SurfaceLink, P.IsIsotopic Q ∧ IsClosedModel c P ∧ IsClosedModel c' Q := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨C, hC, rfl, rfl⟩ := h
  -- the trace of the isotopy on the surface
  let q (i : Fin n) (p : ℝ × ℝ) : Z.carrier := (C p.1 i (2 * Real.pi * p.2)).1
  have hq (i : Fin n) : Continuous (q i) := continuous_fst.comp (hC.1 i).continuous
  let K (i : Fin n) : Set Z.carrier := q i '' (Icc 0 1 ×ˢ Icc 0 1)
  have hmem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n) (s : ℝ) : q i (u, s) ∈ K i := by
    have h1 : Periodic (fun s => q i (u, s)) 1 := fun s => congrArg Prod.fst ((hC.2 u hu).2.1 i s)
    obtain ⟨t, ht, hst⟩ := h1.exists_mem_Ico₀ one_pos s
    exact ⟨(u, t), ⟨hu, Ico_subset_Icc_self ht⟩, hst.symm⟩
  obtain ⟨S, _, _, _, _, _, o, W, j, s, hj, hs, hK, hmeets⟩ := exists_closedHull Z
    (K := ⋃ i, K i) (A := range fun i => q i (0, 0))
    (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hq i))
    (iUnion_subset fun i => by
      rintro _ ⟨⟨u, t⟩, hp, rfl⟩
      exact (isInteriorPoint_thick_iff.1 ((hC.2 u hp.1).2.2.2.2 i t)).1)
    fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _
        (hq i).continuousOn).subset_connectedComponentIn
          ⟨(0, 0), by simp, rfl⟩ (subset_iUnion K i) hi
  -- the family in the thickened surfaces
  have hC' : IsCoreFamily ((𝓡∂ 2).prod (𝓡∂ 1)) fun u i s => C (step u) i (2 * Real.pi * s) :=
    ⟨fun i => (hC.1 i).comp ((contDiff_step.comp contDiff_fst).prodMk contDiff_snd).contMDiff,
      fun u _ => hC.2 _ (step_mem_Icc u)⟩
  obtain ⟨B, hB, hBC⟩ := hj.thicken.exists_isCoreFamily hC' fun u i t => by
    obtain ⟨w, hw, hjw⟩ := hK (mem_iUnion.2 ⟨i, hmem (step_mem_Icc u) i t⟩)
    exact ⟨(w, (C (step u) i (2 * Real.pi * t)).2), isInteriorPoint_thick_iff.2 ⟨hw,
      (isInteriorPoint_thick_iff.1 ((hC.2 _ (step_mem_Icc u)).2.2.2.2 i t)).2⟩, Prod.ext hjw rfl⟩
  let a (u : ℝ) (i : Fin n) (t : ℝ) : S × unitInterval := Prod.map s id (B u i (t / (2 * Real.pi)))
  have hBS : Joined ((𝓡 2).prod (𝓡∂ 1)) (a 0) (a 1) := joined_of_isCoreFamily (hs.isCoreFamily hB)
    (fun i t => by simp only [a, mul_div_cancel_left₀ t hpi])
    fun i t => by simp only [a, mul_div_cancel_left₀ t hpi]
  let L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S × unitInterval) n := linkOf hBS.left
  have hL (x : S × unitInterval) : ∃ i t, L i t ∈ connectedComponent x := by
    obtain ⟨w, ⟨i, hi⟩, hw⟩ := hmeets x.1
    obtain rfl : w = (B 0 i (0 / (2 * Real.pi))).1 := hj.injective (by
      have h2 := congrArg Prod.fst (hBC 0 i (0 / (2 * Real.pi)))
      rw [step_eq_zero (by norm_num), zero_div] at h2
      rw [zero_div]
      exact hi.symm.trans h2.symm)
    refine ⟨i, 0, ?_⟩
    rw [connectedComponent_prod, PreconnectedSpace.connectedComponent_eq_univ x.2]
    exact ⟨hw, mem_univ _⟩
  let P : Virtual.SurfaceLink :=
    { E := EuclideanSpace ℝ (Fin 2), H := EuclideanSpace ℝ (Fin 2), model := 𝓡 2
      finrank_eq := finrank_euclideanSpace_fin, S := S, orientation := o, n := n, link := L
      mem_interior i t := (isInteriorPoint_thick_iff.1 (hBS.left.isInteriorPoint_of_two_pi i t)).2
      meets := hL }
  obtain ⟨L', h₁, h₂, hiso, hL'⟩ := exists_withLink_of_joined (P := P) hBS
  refine ⟨P, P.withLink L' h₁ h₂, hiso,
    ⟨W, j, s, Equiv.refl _, fun i t => B 0 i (t / (2 * Real.pi)), hj, hs, fun i t => ?_,
      fun i t => ?_, fun i t => rfl⟩,
    ⟨W, j, s, Equiv.refl _, fun i t => B 1 i (t / (2 * Real.pi)), hj, hs, fun i t => ?_,
      fun i t => ?_, fun i t => (hL' i t).symm⟩⟩
  · exact (isInteriorPoint_thick_iff.1 ((hB.2 0 (by simp)).2.2.2.2 i _)).1
  · rw [hBC, step_eq_zero (by norm_num), mul_div_cancel₀ t hpi]
  · exact (isInteriorPoint_thick_iff.1 ((hB.2 1 (by simp)).2.2.2.2 i _)).1
  · rw [hBC, step_eq_one (by norm_num), mul_div_cancel₀ t hpi]

namespace IsClosedModel

variable {Z : CompactSurface} {n : ℕ} {c : Fin n → ℝ → Z.carrier × unitInterval}
  {P : Virtual.SurfaceLink}

/-- The image of the curves under an embedding has the same closed models. -/
theorem map {Z' : CompactSurface} {f : Z.carrier → Z'.carrier} (h : IsClosedModel c P)
    (hf : IsOrientedEmbedding Z.orientation Z'.orientation f) :
    IsClosedModel (fun i t => (Prod.map f id (c i t) : Z'.carrier × unitInterval)) P := by
  obtain ⟨W, j, s, e, b, hj, hs, hint, hbc, hbP⟩ := h
  exact ⟨W, _, s, e, b, hf.comp hj, hs, hint, fun i t => congrArg (Prod.map f id) (hbc i t), hbP⟩

/-- Relabelled curves have the same closed models. -/
theorem reindex {m : ℕ} (h : IsClosedModel c P) (e : Fin m ≃ Fin n) :
    IsClosedModel (fun i => c (e i)) P := by
  obtain ⟨W, j, s, e', b, hj, hs, hint, hbc, hbP⟩ := h
  exact ⟨W, j, s, e.trans e', fun i => b (e i), hj, hs, fun i => hint _, fun i => hbc _,
    fun i => hbP _⟩

/-- The projections of curves and of a closed model correspond under maps which preserve the
orientations. -/
theorem exists_map [Nonempty P.S] (h : IsClosedModel c P) :
    ∃ (e : Fin n ≃ Fin P.n) (f : P.S → Z.carrier) (g : Z.carrier → P.S), ∀ i t,
      P.link (e i) t = (g (c i t).1, (c i t).2) ∧ f (P.proj (e i) t) = (c i t).1 ∧
      (MDifferentiableAt P.model (𝓡∂ 2) f (P.proj (e i) t) ∧
        P.orientation.PreservesAt Z.orientation f (P.proj (e i) t)) ∧
      MDifferentiableAt (𝓡∂ 2) P.model g (c i t).1 ∧
        Z.orientation.PreservesAt P.orientation g (c i t).1 := by
  obtain ⟨W, j, s, e, b, hj, hs, hint, hbc, hbP⟩ := h
  obtain ⟨i₀, t₀, -⟩ := P.meets (Classical.arbitrary P.S, 0)
  have : Nonempty W.carrier := ⟨(b (e.symm i₀) t₀).1⟩
  have hlj := leftInverse_invFun hj.injective
  have hls := leftInverse_invFun hs.injective
  refine ⟨e, j ∘ invFun s, s ∘ invFun j, fun i t => ?_⟩
  have h1 := hs.preservesAt_invFun (hint i t)
  have h2 := hj.preservesAt_invFun (hint i t)
  have h3 : P.proj (e i) t = s (b i t).1 := congrArg Prod.fst (hbP i t).symm
  rw [h3, ← hbc, ← hbP]
  refine ⟨Prod.ext (congrArg s (hlj _).symm) rfl, congrArg j (hls _), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (hj.mdifferentiableAt _).comp _ h1.1
  · exact (hj.preserves _).comp h1.2 (hj.mdifferentiableAt _) h1.1
  · exact (hs.mdifferentiableAt _).comp _ h2.1
  · exact (hs.preserves _).comp h2.2 (hs.mdifferentiableAt _) h2.1

/-- A closed model of curves over a marked diagram has a regular projection. -/
theorem isRegular (h : IsClosedModel c P) {D : MarkedDiagram (𝓡∂ 2) Z.carrier n}
    (hD : ∀ i t, (c i t).1 = D i t) : P.IsRegular := by
  rcases isEmpty_or_nonempty P.S with hP | hP
  · exact ⟨fun i t => isEmptyElim (P.proj i t), fun i _ _ s => isEmptyElim (P.proj i s),
      fun i _ s => isEmptyElim (P.proj i s)⟩
  obtain ⟨e, f, g, h⟩ := h.exists_map
  have hproj (i : Fin n) : P.proj (e i) = g ∘ D i := funext fun t =>
    (congrArg Prod.fst (h i t).1).trans (congrArg g (hD i t))
  have hbij (i : Fin n) (t : ℝ) : MDifferentiableAt (𝓡∂ 2) P.model g (D i t) ∧
      Bijective (mfderiv (𝓡∂ 2) P.model g (D i t)) := by
    obtain ⟨h1, A, hA, -⟩ := (h i t).2.2.2
    have h2 : ⇑(mfderiv (𝓡∂ 2) P.model g (c i t).1) = A := funext fun v => (hA v).symm
    have h3 := h2 ▸ A.bijective
    rw [hD] at h1 h3
    exact ⟨h1, h3⟩
  have htan (i : Fin n) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) P.model (P.proj (e i)) t =
      (mfderiv (𝓡∂ 2) P.model g (D i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D i) t) := by
    rw [hproj]
    exact mfderiv_comp t (hbij i t).1 ((D.contMDiff i t).mdifferentiableAt (by simp))
  have hst {i j : Fin n} {s t : ℝ} (h1 : P.proj (e i) s = P.proj (e j) t) : D i s = D j t := by
    rw [← hD, ← hD, ← (h i s).2.1, ← (h j t).2.1, h1]
  have hheight {i j : Fin n} {s t : ℝ} (h1 : SameParam i j s t) :
      P.height (e i) s = P.height (e j) t := by
    obtain ⟨rfl, k, hk⟩ := h1
    have h2 : Periodic (P.link (e i)) (2 * Real.pi) := P.link.periodic (e i)
    have h3 := h2.int_mul k t
    rw [← hk, add_sub_cancel] at h3
    exact congrArg (fun x : P.S × unitInterval => (x.2 : ℝ)) h3
  refine ⟨fun i t h1 => ?_, fun i j k s t u h1 h2 => ?_, fun i j s t h1 h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    refine D.mfderiv_ne_zero' i t (ContinuousLinearMap.ext_ring ((hbij i t).2.1 ?_))
    exact ((congrArg (fun A => A (1 : ℝ)) (htan i t)).symm.trans h1).trans
      (map_zero (mfderiv (𝓡∂ 2) P.model g (D i t))).symm
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := e.surjective k
    exact (D.no_triple (hst h1) (hst h2)).imp hheight (.imp hheight hheight)
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have h3 := D.transversal (hst h1) fun h3 => h2 (hheight h3)
    have key (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] P.E) (hA : Injective A)
        {v w : EuclideanSpace ℝ (Fin 2)} (hvw : LinearIndependent ℝ ![v, w]) :
        LinearIndependent ℝ ![A v, A w] :=
      LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hvw a b
        (hA (by rw [map_add, map_smul, map_smul, hab, map_zero]))
    have h4 := key _ (hbij i s).2.1 h3
    have h5 (i : Fin n) (t : ℝ) : P.tangent (e i) t =
        mfderiv (𝓡∂ 2) P.model g (D i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D i) t (1 : ℝ)) :=
      congrArg (fun A => A (1 : ℝ)) (htan i t)
    rw [h5, h5, ← hst h1]
    exact h4

end IsClosedModel

end Checks.StableReidemeister
