/-
Pushes of an immersed tube along the plane of one chart of its core.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericPoints
import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.CircleExp

/-!
# Pushing an immersed tube in one chart of its core

An immersed tube over a surface, read in a chart of the surface by the plane, is a local
diffeomorphism of `ℂ × ℂ`.  Implanting a small push there moves the tube and its core: the moved
tube is again immersed, agrees with the given one off the support of the push, and the cores are
regularly homotopic.

## Main definitions and results

* `DiscEmbedding.IsTubeOn s f F`: `F` is an immersed tube with core `f` over `s`.
* `DiscEmbedding.IsPlaneChart s c`: `c` is a chart of the interior of `s` by the plane.
* `DiscEmbedding.pushTube`, `DiscEmbedding.pushCore`: the moved tube and its core.
* `DiscEmbedding.IsTubeOn.eventually_isTubeOn_pushTube`: small pushes keep tubes immersed.
* `DiscEmbedding.IsTubeOn.eventually_isRegularHomotopicOn_pushCore`: and move the core by a
  regular homotopy.
* `DiscEmbedding.IsTubeOn.exists_push`: a small push which puts the moved points in general
  position with a set of points of several surfaces and keeps apart what was apart.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The plane of complex numbers as the Euclidean plane. -/
def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The map `F` is an immersed tube over `s` whose core is `f`. -/
structure IsTubeOn (s : Set X) (f : X → M) (F : X × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The tube is smooth. -/
  contMDiffOn : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (s ×ˢ univ)
  /-- Its differential is bijective. -/
  bijective : ∀ x ∈ s, ∀ v,
    Bijective (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (s ×ˢ univ) (x, v))
  /-- Its core is `f`. -/
  apply_zero : ∀ x ∈ s, F (x, 0) = f x

/-- The partial homeomorphism `c` is a chart of the interior of `s` by the whole plane. -/
structure IsPlaneChart (s : Set X) (c : OpenPartialHomeomorph ℂ X) : Prop where
  /-- It is defined on the plane. -/
  source_eq : c.source = univ
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c c.source
  /-- So is its inverse. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ c.symm c.target
  /-- Its values lie inside `s`. -/
  target_subset : c.target ⊆ interior s

/-- The tube read in the chart. -/
def tubeReading (F : X × EuclideanSpace ℝ (Fin 2) → M) (c : OpenPartialHomeomorph ℂ X)
    (p : ℂ × ℂ) : M :=
  F (c p.1, planeEquiv p.2)

/-- The pushed tube. -/
def pushTube (F : X × EuclideanSpace ℝ (Fin 2) → M) (c : OpenPartialHomeomorph ℂ X) (χ : ℂ → ℝ)
    (A : Fin 6 → ℂ × ℂ) : X × EuclideanSpace ℝ (Fin 2) → M :=
  domainImplant F (tubeReading F c) (c.target ×ˢ univ)
    (fun p => (c.symm p.1, planeEquiv.symm p.2)) (pushMap χ A)

/-- The core of the pushed tube. -/
def pushCore (f : X → M) (F : X × EuclideanSpace ℝ (Fin 2) → M) (c : OpenPartialHomeomorph ℂ X)
    (χ : ℂ → ℝ) (A : Fin 6 → ℂ × ℂ) : X → M :=
  domainImplant f (tubeReading F c) c.target (fun x => (c.symm x, 0)) (pushMap χ A)

variable {s : Set X} {f : X → M} {F : X × EuclideanSpace ℝ (Fin 2) → M}
  {c : OpenPartialHomeomorph ℂ X} {χ : ℂ → ℝ} {A : Fin 6 → ℂ × ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The pushed tube at the points of the chart. -/
theorem pushTube_of_mem {x : X} (hx : x ∈ c.target) (v : EuclideanSpace ℝ (Fin 2)) :
    pushTube F c χ A (x, v) = tubeReading F c (pushMap χ A (c.symm x, planeEquiv.symm v)) :=
  domainImplant_of_mem _ (by exact ⟨hx, mem_univ _⟩)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- Off the support of the push the tube stays. -/
theorem pushTube_of_notMem {x : X} (hx : x ∉ c '' {z | χ z ≠ 0})
    (v : EuclideanSpace ℝ (Fin 2)) : pushTube F c χ A (x, v) = F (x, v) := by
  by_cases hxt : x ∈ c.target
  · have hz : χ (c.symm x) = 0 := by
      by_contra h
      exact hx ⟨c.symm x, h, c.right_inv hxt⟩
    rw [pushTube_of_mem hxt, pushMap_eq_of_eq_zero A (p := (c.symm x, planeEquiv.symm v)) hz]
    simp [tubeReading, c.right_inv hxt]
  · exact domainImplant_of_notMem _ fun h => hxt h.1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The values of the pushed tube over the chart are values of the tube there. -/
theorem exists_pushTube_eq (hc : c.source = univ) {x : X} (hx : x ∈ c.target)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ y ∈ c.target, ∃ w, pushTube F c χ A (x, v) = F (y, w) :=
  ⟨_, c.map_source (hc ▸ mem_univ _), _, pushTube_of_mem hx v⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The pushed core at the points of the chart. -/
theorem pushCore_apply (hc : c.source = univ) (z : ℂ) :
    pushCore f F c χ A (c z) = tubeReading F c (push χ A z) := by
  have hz : z ∈ c.source := hc ▸ mem_univ z
  rw [pushCore, domainImplant_of_mem _ (c.map_source hz), c.left_inv hz, pushMap_apply_zero]

/-- The tube read in a chart is a local diffeomorphism. -/
theorem IsTubeOn.isLocalDiffeomorphAt_tubeReading [IsManifold (𝓡 2) ∞ X]
    [IsManifold (𝓡∂ 4) ∞ M] [BoundarylessManifold (𝓡 2) X] (hT : IsTubeOn s f F)
    (hc : IsPlaneChart s c) (p : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (tubeReading F c) p := by
  have hz : p.1 ∈ c.source := hc.source_eq ▸ mem_univ _
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c p.1 :=
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn c hc.contMDiffOn hc.contMDiffOn_symm hz
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeEquiv p.2 :=
    planeEquiv.toDiffeomorph.isLocalDiffeomorph _
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ (Prod.map c planeEquiv) p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1.prodMap h2
  have hint : interior s ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))) ∈
      𝓝 (c p.1, planeEquiv p.2) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hc.target_subset (c.map_source hz), mem_univ _⟩
  have hnhds : s ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 (c p.1, planeEquiv p.2) :=
    mem_of_superset hint (prod_mono interior_subset Subset.rfl)
  have h4 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (c p.1, planeEquiv p.2) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hint] with y hy
      exact hT.contMDiffOn.contMDiffAt
        (mem_of_superset ((isOpen_interior.prod isOpen_univ).mem_nhds hy)
          (prod_mono interior_subset Subset.rfl))
    · rw [← mfderivWithin_of_mem_nhds hnhds]
      exact hT.bijective _ (interior_subset (hc.target_subset (c.map_source hz))) _
  exact IsLocalDiffeomorphAt.comp _ M h3 h4

/-- The core of a tube is a smooth immersion. -/
theorem IsTubeOn.contMDiffOn_core (hT : IsTubeOn s f F) : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f s :=
  (hT.contMDiffOn.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hx => ⟨hx, mem_univ _⟩).congr fun x hx => (hT.apply_zero x hx).symm

/-- The core of a tube has injective differential. -/
theorem IsTubeOn.injective_mfderivWithin_core (hT : IsTubeOn s f F)
    (hs : UniqueMDiffOn (𝓡 2) s) {x : X} (hx : x ∈ s) :
    Injective (mfderivWithin (𝓡 2) (𝓡∂ 4) f s x) := by
  have heq : EqOn f (F ∘ fun y => (y, (0 : EuclideanSpace ℝ (Fin 2)))) s :=
    fun y hy => (hT.apply_zero y hy).symm
  have hF : MDifferentiableWithinAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (s ×ˢ univ) (x, 0) :=
    (hT.contMDiffOn _ ⟨hx, mem_univ _⟩).mdifferentiableWithinAt (by simp)
  have hincl : MDifferentiableWithinAt (𝓡 2) ((𝓡 2).prod (𝓡 2))
      (fun y : X => (y, (0 : EuclideanSpace ℝ (Fin 2)))) s x :=
    mdifferentiableWithinAt_id.prodMk mdifferentiableWithinAt_const
  have hsub : s ⊆ (fun y : X => (y, (0 : EuclideanSpace ℝ (Fin 2)))) ⁻¹' (s ×ˢ univ) :=
    fun y hy => ⟨hy, mem_univ _⟩
  have hinj : Injective (mfderivWithin (𝓡 2) ((𝓡 2).prod (𝓡 2))
      (fun y : X => (y, (0 : EuclideanSpace ℝ (Fin 2)))) s x) := by
    rw [show (fun y : X => (y, (0 : EuclideanSpace ℝ (Fin 2)))) =
        fun y => (id y, (fun _ => (0 : EuclideanSpace ℝ (Fin 2))) y) from rfl,
      mfderivWithin_prodMk mdifferentiableWithinAt_id mdifferentiableWithinAt_const (hs x hx),
      mfderivWithin_id (hs x hx), mfderivWithin_const]
    exact fun a b h => congrArg Prod.fst h
  rw [mfderivWithin_congr heq (heq hx), mfderivWithin_comp x hF hincl hsub (hs x hx)]
  exact (hT.bijective x hx 0).1.comp hinj

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The lift of the tube over the chart. -/
theorem isLiftOn_tube (hc : IsPlaneChart s c) :
    IsLiftOn (tubeReading F c) univ F (c.target ×ˢ univ)
      (fun p => (c.symm p.1, planeEquiv.symm p.2)) :=
  ⟨c.open_target.prod isOpen_univ,
    (hc.contMDiffOn_symm.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk
      (planeEquiv.symm.continuous.comp continuous_snd).continuousOn,
    fun _ _ => mem_univ _, fun p hp => by simp [tubeReading, c.right_inv hp.1]⟩

/-- The lift of the core over the chart. -/
theorem IsTubeOn.isLiftOn_core (hT : IsTubeOn s f F) (hc : IsPlaneChart s c) :
    IsLiftOn (tubeReading F c) univ f c.target (fun x => (c.symm x, 0)) :=
  ⟨c.open_target, hc.contMDiffOn_symm.continuousOn.prodMk continuousOn_const,
    fun _ _ => mem_univ _, fun x hx => by
      simp [tubeReading, c.right_inv hx,
        hT.apply_zero x (interior_subset (hc.target_subset hx))]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Outside the image of the closed support the push fixes the lifted points. -/
theorem pushMap_symm_eq {x : X} (hxt : x ∈ c.target) (hx : x ∉ c '' tsupport χ) (w : ℂ) :
    pushMap χ A (c.symm x, w) = (c.symm x, w) :=
  pushMap_eq_of_eq_zero A (image_eq_zero_of_notMem_tsupport fun h =>
    hx ⟨_, h, c.right_inv hxt⟩)

/-- The image of the support of a cut-off is compact. -/
theorem IsPlaneChart.isCompact_image (hc : IsPlaneChart s c) (hs : HasCompactSupport χ) :
    IsCompact (c '' tsupport χ) :=
  hs.image_of_continuousOn (c.continuousOn.mono (hc.source_eq ▸ subset_univ _))

/-- A small push has invertible differential everywhere. -/
theorem eventually_bijective_fderiv_pushMap_everywhere (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ p, Bijective (fderiv ℝ (pushMap χ A) p) := by
  filter_upwards [eventually_bijective_fderiv_pushMap (hχ.of_le (by simp)) hsupp] with A hA p
  by_cases hp : p.1 ∈ tsupport χ
  · have h1 : (fun q : ℂ × ℂ => pushMap χ A (q + (0, -p.2)) + (0, p.2)) = pushMap χ A := by
      funext q
      simp only [pushMap, Prod.fst_add, add_zero]
      ext <;> simp; ring
    rw [← h1, fderiv_add_const, fderiv_comp_add_right,
      show p + ((0 : ℂ), -p.2) = (p.1, 0) by ext <;> simp]
    exact hA p.1 hp
  · have h1 : pushMap χ A =ᶠ[𝓝 p] id := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp)] with q hq
      exact pushMap_eq_of_eq_zero A (image_eq_zero_of_notMem_tsupport hq)
    rw [h1.fderiv_eq, fderiv_id]
    exact bijective_id

variable [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡∂ 4) ∞ M]
  [BoundarylessManifold (𝓡 2) X]

/-- **Small pushes keep the tube immersed.** -/
theorem IsTubeOn.eventually_isTubeOn_pushTube (hT : IsTubeOn s f F)
    (hs : UniqueMDiffOn (𝓡 2) s) (hc : IsPlaneChart s c) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), IsTubeOn s (pushCore f F c χ A) (pushTube F c χ A) := by
  filter_upwards [eventually_bijective_fderiv_pushMap_everywhere hχ hsupp] with A hA
  have hK : IsClosed ((c '' tsupport χ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hc.isCompact_image hsupp).isClosed.prod isClosed_univ
  have hKU : (c '' tsupport χ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ c.target ×ˢ univ := by
    refine prod_mono ?_ Subset.rfl
    rintro _ ⟨z, -, rfl⟩
    exact c.map_source (hc.source_eq ▸ mem_univ z)
  have hfix : ∀ p ∈ c.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      p ∉ (c '' tsupport χ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))) →
      pushMap χ A (c.symm p.1, planeEquiv.symm p.2) = (c.symm p.1, planeEquiv.symm p.2) :=
    fun p hp hpK => pushMap_symm_eq hp.1 (fun h => hpK ⟨h, mem_univ _⟩) _
  have hsm : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (pushTube F c χ A) (s ×ˢ univ) :=
    fun p hp => (isLiftOn_tube hc).contMDiffWithinAt_domainImplant_const
      (fun z _ => hT.isLocalDiffeomorphAt_tubeReading hc z) hK hKU (contDiff_pushMap hχ A)
      (mapsTo_univ _ _) hfix (hT.contMDiffOn p hp)
  refine ⟨hsm, fun x hx v => ?_, fun x hx => ?_⟩
  · have hinj : Injective (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (pushTube F c χ A)
        (s ×ˢ univ) (x, v)) :=
      (isLiftOn_tube hc).injective_mfderivWithin_domainImplant
      (fun z _ => hT.isLocalDiffeomorphAt_tubeReading hc z) hK hKU (contDiff_pushMap hχ A)
      (mapsTo_univ _ _) hfix (fun z => (hA z).1) ((hs.prod uniqueMDiffOn_univ) _ ⟨hx, mem_univ _⟩)
      (hT.contMDiffOn _ ⟨hx, mem_univ _⟩) (hT.bijective x hx v).1
    let L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4) :=
      (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (pushTube F c χ A)
        (s ×ˢ univ) (x, v)).toLinearMap
    exact ⟨hinj,
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).1 hinj)⟩
  · by_cases hxt : x ∈ c.target
    · rw [pushTube_of_mem hxt, pushCore, domainImplant_of_mem _ hxt]
      simp
    · rw [pushTube_of_notMem (by
        rintro ⟨z, -, rfl⟩
        exact hxt (c.map_source (hc.source_eq ▸ mem_univ z))), pushCore,
        domainImplant_of_notMem _ hxt, hT.apply_zero x hx]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡∂ 4) ∞ M]
  [BoundarylessManifold (𝓡 2) X] in
/-- Off the support of the push the core stays. -/
theorem IsTubeOn.pushCore_of_notMem (hT : IsTubeOn s f F) (hc : IsPlaneChart s c) {x : X}
    (hx : x ∉ c '' {z | χ z ≠ 0}) : pushCore f F c χ A x = f x :=
  (hT.isLiftOn_core hc).domainImplant_eq (K := c '' {z | χ z ≠ 0}) (fun y hy hy' =>
    pushMap_eq_of_eq_zero A (by
      by_contra h
      exact hy' ⟨_, h, c.right_inv hy⟩)) hx

/-- **Small pushes move the core by a regular homotopy.** -/
theorem IsTubeOn.eventually_isRegularHomotopicOn_pushCore (hT : IsTubeOn s f F)
    (hs : UniqueMDiffOn (𝓡 2) s) (hc : IsPlaneChart s c) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) s (interior s) f
      (pushCore f F c χ A) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_bijective_fderiv_pushMap_everywhere hχ hsupp)
  filter_upwards [ball_mem_nhds (0 : Fin 6 → ℂ × ℂ) hr] with A hA
  have hKU : c '' tsupport χ ⊆ c.target := by
    rintro _ ⟨z, -, rfl⟩
    exact c.map_source (hc.source_eq ▸ mem_univ z)
  have hbij : ∀ t : ℝ, ∀ p, Bijective (fderiv ℝ (pushMap χ (Real.smoothTransition t • A)) p) := by
    refine fun t => hball ?_
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one t)) (mem_ball_zero_iff.1 hA)
  have hh : ContDiff ℝ ∞ fun r : ℝ × (ℂ × ℂ) =>
      pushMap χ (Real.smoothTransition r.1 • A) r.2 :=
    contDiff_snd.add (ContDiff.sum fun j _ =>
      (((contDiff_pi.1 (contDiff_quadFeatures hχ) j).comp contDiff_fst).comp contDiff_snd).smul
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
  have hfix : ∀ t : ℝ, ∀ x ∈ c.target, x ∉ c '' tsupport χ →
      pushMap χ (Real.smoothTransition t • A) (c.symm x, 0) = (c.symm x, 0) :=
    fun t x hx hxK => pushMap_symm_eq hx hxK _
  have hq : ∀ z ∈ (univ : Set (ℂ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
      (tubeReading F c) z := fun z _ => hT.isLocalDiffeomorphAt_tubeReading hc z
  refine ⟨fun p => pushCore f F c χ (Real.smoothTransition p.1 • A) p.2, c '' tsupport χ,
    hc.isCompact_image hsupp, hKU.trans hc.target_subset, fun p hp => ?_, fun t x hx => ?_,
    fun x => ?_, fun x => by simp [Real.smoothTransition.one], fun t x hx => ?_,
    fun t x _ hb => ?_⟩
  · exact (hT.isLiftOn_core hc).contMDiffWithinAt_domainImplant hq
      (hc.isCompact_image hsupp).isClosed hKU hh (fun _ _ _ => mem_univ _) hfix
      (hT.contMDiffOn_core p.2 hp.2)
  · exact (hT.isLiftOn_core hc).injective_mfderivWithin_domainImplant hq
      (hc.isCompact_image hsupp).isClosed hKU (contDiff_pushMap hχ _) (mapsTo_univ _ _) (hfix t)
      (fun z => (hbij t z).1) (hs x hx) (hT.contMDiffOn_core x hx)
      (hT.injective_mfderivWithin_core hs hx)
  · refine (hT.isLiftOn_core hc).domainImplant_eq (K := ∅) (fun y _ _ => ?_) (notMem_empty x)
    simp [pushMap, Real.smoothTransition.zero]
  · exact (hT.isLiftOn_core hc).domainImplant_eq (hfix t) hx
  · by_cases hxU : x ∈ c.target
    · have hqi : ∀ z, (𝓡∂ 4).IsInteriorPoint (tubeReading F c z) := fun z =>
        ((hq z (mem_univ z)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      refine absurd hb (not_or.2 ⟨not_not.2 ?_, not_not.2 ?_⟩)
      · simp only [pushCore, domainImplant_of_mem _ hxU]
        exact hqi _
      · rw [← (hT.isLiftOn_core hc).apply_eq x hxU]
        exact hqi _
    · exact domainImplant_of_notMem _ hxU

/-- The pushed core is continuous in the coefficient and the point together. -/
theorem IsTubeOn.continuousOn_pushCore (hT : IsTubeOn s f F) (hc : IsPlaneChart s c)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    ContinuousOn (fun r : (Fin 6 → ℂ × ℂ) × X => pushCore f F c χ r.1 r.2) (univ ×ˢ s) := by
  intro p hp
  have hKU : c '' tsupport χ ⊆ c.target := by
    rintro _ ⟨z, -, rfl⟩
    exact c.map_source (hc.source_eq ▸ mem_univ z)
  have hh : ContDiff ℝ ∞ fun r : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => pushMap χ r.1 r.2 :=
    contDiff_snd.add (ContDiff.sum fun j _ =>
      (((contDiff_pi.1 (contDiff_quadFeatures hχ) j).comp contDiff_fst).comp contDiff_snd).smul
        ((contDiff_apply ℝ (ℂ × ℂ) j).comp contDiff_fst))
  exact ((hT.isLiftOn_core hc).contMDiffWithinAt_domainImplant
    (fun z _ => hT.isLocalDiffeomorphAt_tubeReading hc z) (hc.isCompact_image hsupp).isClosed
    hKU hh (fun _ _ _ => mem_univ _) (fun v x hx hxK => pushMap_symm_eq hx hxK _)
    (hT.contMDiffOn_core p.2 hp.2)).continuousWithinAt

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡∂ 4) ∞ M]
  [BoundarylessManifold (𝓡 2) X] in
/-- A map followed by a chart has the tangent plane of the map. -/
theorem IsPlaneChart.range_mfderiv_comp (hc : IsPlaneChart s c) {g : X → M} {z : ℂ}
    (hg : MDifferentiableAt (𝓡 2) (𝓡∂ 4) g (c z)) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
        (mfderiv (𝓡 2) (𝓡∂ 4) g (c z)).toLinearMap) =
      LinearMap.range (show ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (g ∘ c) z).toLinearMap) := by
  have hd := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn c hc.contMDiffOn
    hc.contMDiffOn_symm (hc.source_eq ▸ mem_univ z)
  rw [mfderiv_comp z hg (hd.mdifferentiableAt (by simp))]
  refine (LinearMap.range_comp_of_range_eq_top
    (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
      (mfderiv (𝓡 2) (𝓡∂ 4) g (c z)).toLinearMap)
    (f := (show ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z).toLinearMap)) (LinearMap.range_eq_top.2 ?_)).symm
  intro y
  exact (hd.mfderivToContinuousLinearEquiv (by simp)).surjective y

omit [T2Space X] in
/-- Where a nonnegative cut-off vanishes the push does not turn the core. -/
theorem IsTubeOn.mfderiv_pushCore_comp (hT : IsTubeOn s f F) (hc : IsPlaneChart s c)
    (hχ : ContDiff ℝ ∞ χ) (hnn : ∀ z, 0 ≤ χ z) {z : ℂ} (hz : χ z = 0) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (pushCore f F c χ A ∘ c) z =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (f ∘ c) z := by
  have hd0 : fderiv ℝ χ z = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun w => hz ▸ hnn w)
  have hk : ∀ j, HasFDerivAt (fun w => quadFeatures χ w j) (0 : ℂ →L[ℝ] ℝ) z := fun j => by
    have hm := ((contDiff_pi.1 (contDiff_monomials (n := (1 : WithTop ℕ∞))) j).differentiable
      one_ne_zero z).hasFDerivAt
    have hχd := (hχ.differentiable (by simp) z).hasFDerivAt
    rw [hd0] at hχd
    have h : HasFDerivAt (χ * fun w => monomials w j) (0 : ℂ →L[ℝ] ℝ) z :=
      (hχd.mul hm).congr_fderiv (by simp [hz])
    exact h
  have hpush : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (push χ A) z
      (ContinuousLinearMap.inl ℝ ℂ ℂ) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).add
      (HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) =>
        (hk j).smul_const (A j))
    refine h.congr_fderiv ?_
    ext v <;> simp
  have hincl : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun w : ℂ => (w, (0 : ℂ))) z
      (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
    HasFDerivAt.hasMFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z))
  have hq : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (tubeReading F c) p := fun p =>
    (hT.isLocalDiffeomorphAt_tubeReading hc p).mdifferentiableAt (by simp)
  have e1 : pushCore f F c χ A ∘ c = tubeReading F c ∘ push χ A :=
    funext fun w => pushCore_apply hc.source_eq w
  have e2 : f ∘ c = tubeReading F c ∘ fun w : ℂ => (w, (0 : ℂ)) := funext fun w => by
    simp [tubeReading, hT.apply_zero _ (interior_subset (hc.target_subset
      (c.map_source (hc.source_eq ▸ mem_univ w))))]
  have hpz : push χ A z = (z, (0 : ℂ)) := by
    rw [← pushMap_apply_zero, pushMap_eq_of_eq_zero A (p := (z, (0 : ℂ))) hz]
  rw [e1, e2, ((hq (push χ A z)).hasMFDerivAt.comp z hpush).mfderiv,
    ((hq (z, (0 : ℂ))).hasMFDerivAt.comp z hincl).mfderiv, hpz]

/-- The tangent plane of a map at a point, as a linear map of model spaces. -/
def corePlane (g : X → M) (x : X) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
    (mfderiv (𝓡 2) (𝓡∂ 4) g x).toLinearMap

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡∂ 4) ∞ M]
  [BoundarylessManifold (𝓡 2) X] in
/-- The core of a tube is differentiable inside. -/
theorem IsTubeOn.contMDiffAt_core (hT : IsTubeOn s f F) (hc : IsPlaneChart s c) (z : ℂ) :
    ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ f (c z) :=
  hT.contMDiffOn_core.contMDiffAt (mem_interior_iff_mem_nhds.1
    (hc.target_subset (c.map_source (hc.source_eq ▸ mem_univ z))))

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡∂ 4) ∞ M]
  [BoundarylessManifold (𝓡 2) X] in
/-- A chart of the core parametrises a piece of a set of surface points. -/
theorem IsTubeOn.isParametrisedBy (hT : IsTubeOn s f F) (hc : IsPlaneChart s c) {P : Type*}
    {val : P → M} {D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} {j : X → P}
    (hval : ∀ x, val (j x) = f x) (hD : ∀ x, D (j x) = corePlane f x) :
    IsParametrisedBy val D (j ∘ c) := by
  have hcomp : val ∘ (j ∘ c) = f ∘ c := funext fun z => hval _
  refine ⟨?_, fun z => ?_⟩
  · rw [hcomp]
    exact fun z => ((hT.contMDiffAt_core hc z).of_le (by simp)).comp z
      ((hc.contMDiffOn.contMDiffAt
        (c.open_source.mem_nhds (hc.source_eq ▸ mem_univ z))).of_le (by simp))
  · rw [hcomp, comp_apply, hD]
    exact hc.range_mfderiv_comp ((hT.contMDiffAt_core hc z).mdifferentiableAt (by simp))

/-- Off the support of a nonnegative cut-off the tangent planes of the core stay. -/
theorem IsTubeOn.range_corePlane_pushCore (hT : IsTubeOn s f F) (hc : IsPlaneChart s c)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (hnn : ∀ z, 0 ≤ χ z)
    (hT' : IsTubeOn s (pushCore f F c χ A) (pushTube F c χ A)) {x : X}
    (hx : x ∉ c '' {z | χ z ≠ 0}) :
    LinearMap.range (corePlane (pushCore f F c χ A) x) = LinearMap.range (corePlane f x) := by
  by_cases hxt : x ∈ c.target
  · obtain ⟨z, rfl⟩ : ∃ z, c z = x := ⟨c.symm x, c.right_inv hxt⟩
    have hz : χ z = 0 := by
      by_contra h
      exact hx ⟨z, h, rfl⟩
    rw [corePlane, corePlane,
      hc.range_mfderiv_comp ((hT'.contMDiffAt_core hc z).mdifferentiableAt (by simp)),
      hc.range_mfderiv_comp ((hT.contMDiffAt_core hc z).mdifferentiableAt (by simp)),
      hT.mfderiv_pushCore_comp hc hχ hnn hz]
  · have hxK : x ∉ c '' tsupport χ := by
      rintro ⟨z, -, rfl⟩
      exact hxt (c.map_source (hc.source_eq ▸ mem_univ z))
    have heq : pushCore f F c χ A =ᶠ[𝓝 x] f := by
      filter_upwards [(hc.isCompact_image hsupp).isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hT.pushCore_of_notMem hc fun h => hy (image_mono (subset_tsupport χ) h)
    simp only [corePlane]
    rw [heq.mfderiv_eq]

/-- **A small push in general position.** The points of finitely many parametrised surfaces, one
of which is the core of an immersed tube, can be moved by a small push in a chart of that core so
that the moved points are in general position with a given set and with each other, and so that
the given pairs of points stay apart. -/
theorem IsTubeOn.exists_push [T2Space M] (hT : IsTubeOn s f F) (hs : UniqueMDiffOn (𝓡 2) s)
    (hc : IsPlaneChart s c) (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (hnn : ∀ z, 0 ≤ χ z) {P : Type*} [TopologicalSpace P] [T2Space P] {κ : Type*} [Finite κ]
    {val : P → M} {D : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {pt : κ → ℂ → P} {T : Set P} {j : X → P} (hj : IsClosedEmbedding j)
    (hval : ∀ x, val (j x) = f x) (hD : ∀ x, D (j x) = corePlane f x)
    (hpar : ∀ k, IsParametrisedBy val D (pt k)) (hptc : ∀ k, Continuous (pt k))
    (hcov : T ⊆ ⋃ k, range (pt k)) (hgen : IsInGeneralPosition val D T)
    {O : Set P} {KC : Set (P × P)} (hvalc : ContinuousOn val O) (hjO : ∀ x, j x ∈ O → x ∈ s)
    (hKC : IsCompact KC) (hKO : KC ⊆ O ×ˢ O) (hsymm : ∀ r ∈ KC, r.swap ∈ KC)
    (hsep : ∀ r ∈ KC, r.1 ∈ range j → r.2 ∉ range j) (hne : ∀ r ∈ KC, val r.1 ≠ val r.2) :
    ∃ A, IsTubeOn s (pushCore f F c χ A) (pushTube F c χ A) ∧
      IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) s (interior s) f (pushCore f F c χ A) ∧
      ∀ (val' : P → M) (D' : P → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)),
        (∀ x, val' (j x) = pushCore f F c χ A x) →
        (∀ x, D' (j x) = corePlane (pushCore f F c χ A) x) →
        (∀ u ∉ range j, val' u = val u ∧ D' u = D u) →
        IsInGeneralPosition val' D' (T ∪ (j ∘ c) '' {z | χ z ≠ 0}) ∧
          ∀ r ∈ KC, val' r.1 ≠ val' r.2 := by
  have hopen : ∀ k, IsOpen (pt k ⁻¹' ((j ∘ c) '' tsupport χ)ᶜ) := fun k => by
    rw [image_comp]
    exact (((hc.isCompact_image hsupp).image hj.continuous).isClosed.isOpen_compl).preimage
      (hptc k)
  have hS : IsCompact ((Prod.map j id) ⁻¹' KC) :=
    (hj.prodMap IsClosedEmbedding.id).isCompact_preimage hKC
  have hkeep : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ z ∈ (Prod.map j id) ⁻¹' KC,
      pushCore f F c χ A z.1 ≠ val z.2 := by
    refine (hS.eventually_forall_of_forall_eventually
      (P := fun A z => z ∈ (Prod.map j id) ⁻¹' KC → pushCore f F c χ A z.1 ≠ val z.2)
      fun z hz => ?_).mono fun A h z hz => h z hz hz
    have hzs : z.1 ∈ s := hjO _ (hKO hz).1
    have hcont : ContinuousWithinAt (fun r : (Fin 6 → ℂ × ℂ) × (X × P) =>
        (pushCore f F c χ r.1 r.2.1, val r.2.2)) (univ ×ˢ (s ×ˢ O)) (0, z) := by
      have h1 : ContinuousWithinAt (fun r : (Fin 6 → ℂ × ℂ) × (X × P) =>
          pushCore f F c χ r.1 r.2.1) (univ ×ˢ (s ×ˢ O)) (0, z) :=
        ContinuousWithinAt.comp (g := fun r : (Fin 6 → ℂ × ℂ) × X => pushCore f F c χ r.1 r.2)
          (f := fun r : (Fin 6 → ℂ × ℂ) × (X × P) => (r.1, r.2.1))
          ((hT.continuousOn_pushCore hc hχ hsupp) (0, z.1) ⟨mem_univ _, hzs⟩)
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousWithinAt
          fun r hr => ⟨mem_univ _, hr.2.1⟩
      have h2 : ContinuousWithinAt (fun r : (Fin 6 → ℂ × ℂ) × (X × P) => val r.2.2)
          (univ ×ˢ (s ×ˢ O)) (0, z) :=
        ContinuousWithinAt.comp (g := val) (f := fun r : (Fin 6 → ℂ × ℂ) × (X × P) => r.2.2)
          (hvalc z.2 (hKO hz).2) (continuous_snd.comp continuous_snd).continuousWithinAt
          fun r hr => hr.2.2
      exact h1.prodMk h2
    have h0 : (pushCore f F c χ 0 z.1, val z.2) ∈ (diagonal M)ᶜ := by
      rw [mem_compl_iff, mem_diagonal_iff, show pushCore f F c χ 0 z.1 = f z.1 from
        (hT.isLiftOn_core hc).domainImplant_eq (K := ∅) (fun y _ _ => by simp [pushMap])
          (notMem_empty _), ← hval]
      exact hne _ hz
    have hev := hcont.preimage_mem_nhdsWithin (isClosed_diagonal.isOpen_compl.mem_nhds h0)
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with r hr hrK
    exact hr ⟨mem_univ _, hjO _ (hKO hrK).1, (hKO hrK).2⟩
  obtain ⟨A, ⟨hT', hhom, hk⟩, hae⟩ := exists_of_eventually_of_ae
    ((hT.eventually_isTubeOn_pushTube hs hc hχ hsupp).and
      ((hT.eventually_isRegularHomotopicOn_pushCore hs hc hχ hsupp).and hkeep))
    (ae_isInGeneralPosition (q := tubeReading F c) (hT.isLocalDiffeomorphAt_tubeReading hc)
      (hχ.of_le (by simp)) (e := j ∘ c) hpar hcov hopen hgen)
  refine ⟨A, hT', hhom, fun val' D' hv hD' hfix => ⟨?_, fun r hr => ?_⟩⟩
  · refine hae val' D' (hT'.isParametrisedBy hc hv hD') (fun z => ?_) fun u hu => ?_
    · rw [comp_apply, hv, pushCore_apply hc.source_eq]
    · by_cases hur : u ∈ range j
      · obtain ⟨x, rfl⟩ := hur
        have hx : x ∉ c '' {z | χ z ≠ 0} := fun h => hu (by rw [image_comp]; exact ⟨x, h, rfl⟩)
        refine ⟨by rw [hv, hval, hT.pushCore_of_notMem hc hx], ?_⟩
        rw [hD', hD]
        exact hT.range_corePlane_pushCore hc hχ hsupp hnn hT' hx
      · obtain ⟨h1, h2⟩ := hfix u hur
        exact ⟨h1, by rw [h2]⟩
  · obtain ⟨u, w⟩ := r
    by_cases hu : u ∈ range j
    · obtain ⟨x, rfl⟩ := hu
      rw [hv, (hfix w (hsep _ hr (mem_range_self x))).1]
      exact hk (x, w) hr
    · by_cases hw : w ∈ range j
      · obtain ⟨y, rfl⟩ := hw
        rw [hv, (hfix u hu).1]
        exact (hk (y, u) (hsymm _ hr)).symm
      · rw [(hfix u hu).1, (hfix w hw).1]
        exact hne _ hr

end DiscEmbedding
