/-
A side flow carried by an orientation preserving diffeomorphism.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Transport of side flows

An orientation preserving diffeomorphism carries a side flow to one across the image of the side,
its zeros, discs, states and domains to those of the image, and an isolated state to an isolated
one.

## Main definitions

* `Canon.Sutured.SideFlow.map`

## Main results

* `Canon.Sutured.unstableIn_fieldImage`, `Canon.Sutured.stableIn_fieldImage`
* `Canon.Sutured.SideFlow.IsIsolated.map`, `Canon.Sutured.HasIsolatedFlow.map`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {h s : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
private theorem injective_coe : Function.Injective Φ := Φ.injective

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
private theorem surjective_coe : Function.Surjective Φ := Φ.surjective

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The field of the image at the image of a point. -/
theorem fieldImage_apply (x : M) : fieldImage Φ X (Φ x) = differential (𝓡 3) (𝓡 3) Φ x (X x) := by
  rw [fieldImage, Φ.symm_apply_apply]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A transported function has at the image the rate that the function had. -/
theorem rateAlong_fieldImage {u : M → ℝ} {x : M} (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) :
    rateAlong (fieldImage Φ X) (u ∘ Φ.symm) (Φ x) = rateAlong X u x := by
  have hu' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ Φ.symm) (Φ x) :=
    (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (Φ.symm (Φ x)) by
      rwa [Φ.symm_apply_apply]).comp (Φ x) (Φ.symm.mdifferentiable (by simp) _)
  have hd := mfderiv_comp x hu' (Φ.mdifferentiable (by simp) x)
  rw [show (u ∘ Φ.symm) ∘ Φ = u from funext fun z => congrArg u (Φ.symm_apply_apply z)] at hd
  exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ Φ.symm) (Φ x)) (fieldImage_apply Φ x)).trans
    (DFunLike.congr_fun hd (X x)).symm

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The image field of the image field under the inverse is the field. -/
theorem fieldImage_symm : fieldImage Φ.symm (fieldImage Φ X) = X := by
  funext x
  have hd := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) x
    (Φ.symm.mdifferentiable (by simp) (Φ x)) (Φ.mdifferentiable (by simp) x)
  rw [show (Φ.symm : N → M) ∘ Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at hd
  change differential (𝓡 3) (𝓡 3) Φ.symm (Φ x) (fieldImage Φ X (Φ x)) = X x
  rw [fieldImage_apply]
  exact (DFunLike.congr_fun hd (X x)).symm

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The image of an integral curve is one of the image field. -/
theorem isMIntegralCurveOn_fieldImage {c : ℝ → M} {J : Set ℝ}
    (hc : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => X y) J) :
    IsMIntegralCurveOn (I := 𝓡 3) (Φ ∘ c) (fun y => fieldImage Φ X y) J := fun t ht => by
  have h := (Φ.mdifferentiable (by simp) (c t)).hasMFDerivAt.comp_hasMFDerivWithinAt t (hc t ht)
  refine h.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
  refine ((mfderiv (𝓡 3) (𝓡 3) Φ (c t)).map_smul r (X (c t))).trans ?_
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v) (fieldImage_apply Φ (c t)).symm

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
private theorem image_unstableIn_subset (p : M) :
    Φ '' unstableIn h X p ⊆ unstableIn (h ∘ Φ.symm) (fieldImage Φ X) (Φ p) := by
  rintro _ ⟨x, ⟨c, hc, hpos, rfl, hlim⟩, rfl⟩
  exact ⟨Φ ∘ c, isMIntegralCurveOn_fieldImage Φ hc, fun t ht => by
    simpa using hpos t ht, rfl, (Φ.continuous.tendsto p).comp hlim⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
private theorem image_stableIn_subset (p : M) :
    Φ '' stableIn h X p ⊆ stableIn (h ∘ Φ.symm) (fieldImage Φ X) (Φ p) := by
  rintro _ ⟨x, ⟨c, hc, hpos, rfl, hlim⟩, rfl⟩
  exact ⟨Φ ∘ c, isMIntegralCurveOn_fieldImage Φ hc, fun t ht => by
    simpa using hpos t ht, rfl, (Φ.continuous.tendsto p).comp hlim⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The disc out of the image of a zero is the image of the disc. -/
theorem unstableIn_fieldImage (p : M) :
    unstableIn (h ∘ Φ.symm) (fieldImage Φ X) (Φ p) = Φ '' unstableIn h X p := by
  refine Subset.antisymm (fun y hy => ?_) (image_unstableIn_subset Φ p)
  refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
  simpa [fieldImage_symm, Function.comp_assoc, Function.comp_def] using
    image_unstableIn_subset Φ.symm (h := h ∘ Φ.symm) (Φ p) (mem_image_of_mem _ hy)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The disc into the image of a zero is the image of the disc. -/
theorem stableIn_fieldImage (p : M) :
    stableIn (h ∘ Φ.symm) (fieldImage Φ X) (Φ p) = Φ '' stableIn h X p := by
  refine Subset.antisymm (fun y hy => ?_) (image_stableIn_subset Φ p)
  refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
  simpa [fieldImage_symm, Function.comp_assoc, Function.comp_def] using
    image_stableIn_subset Φ.symm (h := h ∘ Φ.symm) (Φ p) (mem_image_of_mem _ hy)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A chart carried by a diffeomorphism. -/
theorem symm_trans_mem_maximalAtlas {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ N := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas he).comp Φ.symm.contMDiff.contMDiffOn fun y hy => hy.2
  · exact Φ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun y hy => hy.1)

/-- What a chart with vertical orbits at a crossing becomes under a diffeomorphism. -/
theorem exists_image_chart {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (hΦ : o.Preserves o' Φ) {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp : p ∈ e.source) (h0 : e p = 0)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p)}
    (hb : ∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))
    (hbo : b.orientation = o.toFun p) :
    ∃ e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, Φ p ∈ e'.source ∧ e' (Φ p) = 0 ∧
      (∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (Φ p)),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e' (Φ p) (b' k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b'.orientation = o'.toFun (Φ p)) ∧
      (∀ q, q ∈ e'.source ↔ Φ.symm q ∈ e.source) ∧ (∀ q, e' q = e (Φ.symm q)) ∧
      ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e' (Φ x) (fieldImage Φ X (Φ x)) =
        mfderiv (𝓡 3) (𝓡 3) e x (X x) := by
  set e' := Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hmem : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := symm_trans_mem_maximalAtlas Φ he
  have hsrc : ∀ q, q ∈ e'.source ↔ Φ.symm q ∈ e.source := fun q =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hchain : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x =
      (mfderiv (𝓡 3) (𝓡 3) e' (Φ x)).comp (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x hx => by
    have hx' : Φ x ∈ e'.source := (hsrc _).2 (by rwa [Φ.symm_apply_apply])
    have hd' : MDifferentiableAt (𝓡 3) (𝓡 3) e' (Φ x) :=
      ((contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
        (e'.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have hd := mfderiv_comp x hd' (Φ.mdifferentiable (by simp) x)
    rwa [show (e' : N → _) ∘ Φ = e from funext fun z => congrArg e (Φ.symm_apply_apply z)] at hd
  obtain ⟨A, hA, hAo⟩ := hΦ p
  refine ⟨e', hmem, (hsrc _).2 (by rwa [Φ.symm_apply_apply]),
    (congrArg e (Φ.symm_apply_apply p)).trans h0, ⟨b.map A, fun k => ?_, ?_⟩, hsrc, fun q => rfl,
    fun x hx => ?_⟩
  · rw [Basis.map_apply, hA]
    exact (DFunLike.congr_fun (hchain p hp) (b k)).symm.trans (hb k)
  · rw [Basis.orientation_map, hbo]
    refine Eq.trans ?_ hAo
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  · exact (congrArg (mfderiv (𝓡 3) (𝓡 3) e' (Φ x)) (fieldImage_apply Φ x)).trans
      (DFunLike.congr_fun (hchain x hx) (X x)).symm

namespace SideFlow

variable {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  (F : SideFlow o h s) (hΦ : o.Preserves o' Φ) (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h)
  (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s)

/-- The image of a side flow under an orientation preserving diffeomorphism. -/
def map : SideFlow o' (h ∘ Φ.symm) (s ∘ Φ.symm) where
  field := fieldImage Φ F.field
  height := F.height ∘ Φ.symm
  size := F.size
  low := Φ ∘ F.low
  high := Φ ∘ F.high
  contMDiff_field := contMDiff_fieldImage Φ F.contMDiff_field
  contMDiff_height := F.contMDiff_height.comp Φ.symm.contMDiff
  injective := by
    rw [← Sum.comp_elim]
    exact (injective_coe Φ).comp F.injective
  low_zero i := by
    obtain ⟨h1, h2, h3⟩ := F.low_zero i
    exact ⟨by simpa using h1, h2.map (e := Φ) isOpen_univ (mem_univ _) (Φ.isLocalDiffeomorph _)
      (fun x _ => fieldImage_apply Φ x), by simpa using h3⟩
  high_zero j := by
    obtain ⟨h1, h2, h3⟩ := F.high_zero j
    exact ⟨by simpa using h1, h2.map (e := Φ) isOpen_univ (mem_univ _) (Φ.isLocalDiffeomorph _)
      (fun x _ => fieldImage_apply Φ x), by simpa using h3⟩
  zeros y hy h0 := by
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [fieldImage_apply] at h0
    have hx : F.field x = 0 :=
      (bijective_differential (Φ.isLocalDiffeomorph x) (by simp)).1 (h0.trans (map_zero _).symm)
    rcases F.zeros x (by simpa using hy) hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [.inl ⟨i, rfl⟩, .inr ⟨j, rfl⟩]
  increases y hy h0 := by
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [rateAlong_fieldImage Φ ((F.contMDiff_height x).mdifferentiableAt (by simp))]
    refine F.increases x (by simpa using hy) fun hx => h0 ?_
    rw [fieldImage_apply, hx]
    exact map_zero _
  rate_edge := by
    obtain ⟨c, hc, hedge⟩ := F.rate_edge
    refine ⟨c ∘ Φ.symm, hc.comp Φ.symm.continuous, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [rateAlong_fieldImage Φ (hh x)]
    simpa using hedge x (by simpa using hy)
  rate_sign y hy hy' := by
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    rw [rateAlong_fieldImage Φ (hs x)]
    exact F.rate_sign x (by simpa using hy) (by simpa using hy')
  height_edge y hy := F.height_edge (Φ.symm y) hy
  no_low_low i k hik := by
    simp only [Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage]
    exact (disjoint_image_iff (injective_coe Φ)).2 (F.no_low_low i k hik)
  no_high_high j k hjk := by
    simp only [Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage]
    exact (disjoint_image_iff (injective_coe Φ)).2 (F.no_high_high j k hjk)
  transverse i j y hy := by
    simp only [Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage] at hy
    rw [← image_inter (injective_coe Φ)] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨e, he, hpe, h0, ⟨b, hb, hbo⟩, hfl, hdisc⟩ := F.transverse i j p hp
    obtain ⟨e', he', hpe', h0', hb', hsrc, hval, hdf⟩ :=
      exists_image_chart Φ (X := F.field) hΦ he hpe h0 hb hbo
    refine ⟨e', he', hpe', h0', hb', fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x, Φ x = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
      have hx : x ∈ e.source := by simpa using (hsrc _).1 hq
      exact ⟨by simpa using (hfl x hx).1, (hdf x hx).trans (hfl x hx).2⟩
    · obtain ⟨x, rfl⟩ : ∃ x, Φ x = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
      have hx : x ∈ e.source := by simpa using (hsrc _).1 hq
      simp only [Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage,
        (injective_coe Φ).mem_set_image, hval, Φ.symm_apply_apply]
      exact hdisc x hx

/-- The connections of the image. -/
theorem connection_map (i j : Fin F.size) :
    (F.map Φ hΦ hh hs).connection i j = Φ '' F.connection i j := by
  simp only [connection, map, Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage,
    image_inter (injective_coe Φ)]

/-- The regular set of the image. -/
theorem regular_map : (F.map Φ hΦ hh hs).regular = Φ '' F.regular := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  simp only [regular, map, Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage,
    (injective_coe Φ).mem_set_image, Set.mem_sdiff, mem_ofPred_eq, Φ.symm_apply_apply, mem_union,
    mem_iUnion]

/-- The states of the image are the images of the states. -/
theorem isState_map_iff {x : Set M} : (F.map Φ hΦ hh hs).IsState (Φ '' x) ↔ F.IsState x := by
  have key : ∀ (σ : Equiv.Perm (Fin F.size)) (p : Fin F.size → M),
      (∀ i, p i ∈ F.connection i (σ i)) →
      (⋃ i, connectedComponentIn ((F.map Φ hΦ hh hs).connection i (σ i)) (Φ (p i))) =
        Φ '' ⋃ i, connectedComponentIn (F.connection i (σ i)) (p i) := fun σ p hp => by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    exact (congrArg (connectedComponentIn · (Φ (p i))) (connection_map Φ F hΦ hh hs i (σ i))).trans
      (Φ.toHomeomorph.image_connectedComponentIn (hp i)).symm
  constructor
  · rintro ⟨σ, q, hq, hx⟩
    have hq' : ∀ i, Φ.symm (q i) ∈ F.connection i (σ i) := fun i => by
      obtain ⟨z, hz, hzq⟩ := connection_map Φ F hΦ hh hs i (σ i) ▸ hq i
      rw [← hzq, Φ.symm_apply_apply]
      exact hz
    refine ⟨σ, Φ.symm ∘ q, hq', (injective_coe Φ).image_injective ?_⟩
    refine hx.trans (Eq.trans ?_ (key σ _ hq'))
    exact iUnion_congr fun i => congrArg _ (Φ.apply_symm_apply (q i)).symm
  · rintro ⟨σ, p, hp, rfl⟩
    exact ⟨σ, Φ ∘ p,
      fun i => (connection_map Φ F hΦ hh hs i (σ i)).symm ▸ mem_image_of_mem Φ (hp i),
      (key σ p hp).symm⟩

/-- A domain of the image comes from a domain. -/
theorem IsDomain.of_map {x y : Set M} {D : N → ℤ}
    (hD : (F.map Φ hΦ hh hs).IsDomain (Φ '' x) (Φ '' y) D) : F.IsDomain x y (D ∘ Φ) := by
  obtain ⟨hloc, hsut, hcor⟩ := hD
  rw [regular_map] at hloc hsut
  have htend : ∀ q, Tendsto Φ (𝓝[F.regular] q) (𝓝[Φ '' F.regular] Φ q) := fun q =>
    Φ.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
  refine ⟨fun q hq => (htend q).eventually (hloc _ (mem_image_of_mem _ hq)),
    fun q hq hq' => (htend q).eventually (hsut _ (by simpa [map] using hq)
      (by simpa [map] using hq')), fun i j p hp => ?_⟩
  obtain ⟨e, he, hpe, h0, ⟨b, hb, hbo⟩, hfl, v, hv, hsum⟩ :=
    hcor i j (Φ p) ((connection_map Φ F hΦ hh hs i j).symm ▸ mem_image_of_mem Φ hp)
  have hΦ' : o'.Preserves o Φ.symm := fun z => by
    have hz := hΦ (Φ.symm z)
    have hz' : o'.PreservesAt o Φ.symm (Φ (Φ.symm z)) :=
      Manifold.Orientation.PreservesAt.of_comp_right hz
        ((o.preservesAt_id _).congr_of_eventuallyEq (Eventually.of_forall fun w =>
          (Φ.symm_apply_apply w).symm))
        (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
    rwa [Φ.apply_symm_apply] at hz'
  obtain ⟨e', he', hpe', h0', hb', hsrc, hval, hdf⟩ :=
    exists_image_chart Φ.symm (X := fieldImage Φ F.field) hΦ' he hpe h0 hb hbo
  rw [Φ.symm_apply_apply] at hpe' h0' hb'
  refine ⟨e', he', hpe', h0', hb', fun q hq => ?_, v, fun q hq h0q h1q => ?_, ?_⟩
  · have hq' : Φ q ∈ e.source := (hsrc q).1 hq
    obtain ⟨h1, h2, h3⟩ := hfl (Φ q) hq'
    have hd := hdf (Φ q) hq'
    rw [Φ.symm_apply_apply, fieldImage_symm] at hd
    simp only [map, Function.comp_apply, unstableIn_fieldImage, stableIn_fieldImage,
      (injective_coe Φ).mem_set_image] at h2 h3
    simp only [hval]
    exact ⟨hd.trans h1, h2, h3⟩
  · simp only [hval] at h0q h1q ⊢
    exact hv (Φ q)
      ⟨(hsrc q).1 hq.1, (regular_map Φ F hΦ hh hs).symm ▸ mem_image_of_mem Φ hq.2⟩ h0q h1q
  · rwa [(injective_coe Φ).mem_set_image, (injective_coe Φ).mem_set_image] at hsum

/-- The image of an isolated state is isolated. -/
theorem IsIsolated.map {x : Set M} (hx : F.IsIsolated x) :
    (F.map Φ hΦ hh hs).IsIsolated (Φ '' x) := by
  refine ⟨(isState_map_iff Φ F hΦ hh hs).2 hx.1, fun y D hy hD hpos q hq => ?_⟩
  obtain ⟨y, rfl⟩ := (surjective_coe Φ).image_surjective y
  rw [regular_map] at hpos hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact hx.2 y (D ∘ Φ) ((isState_map_iff Φ F hΦ hh hs).1 hy)
    (hD.imp (IsDomain.of_map Φ F hΦ hh hs) (IsDomain.of_map Φ F hΦ hh hs))
    (fun q hq => hpos _ (mem_image_of_mem Φ hq)) r hr

end SideFlow

/-- An orientation preserving diffeomorphism carries the property of having an isolated flow. -/
theorem HasIsolatedFlow.map {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) N} (H : HasIsolatedFlow o h s) (hΦ : o.Preserves o' Φ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    HasIsolatedFlow o' (h ∘ Φ.symm) (s ∘ Φ.symm) :=
  have ⟨F, x, hx⟩ := H
  ⟨F.map Φ hΦ hh hs, Φ '' x, hx.map Φ F hΦ hh hs⟩

end Canon.Sutured
