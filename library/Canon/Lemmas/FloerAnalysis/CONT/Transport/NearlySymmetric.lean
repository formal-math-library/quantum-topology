/-
Nearly symmetric and generic paths under a biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.CONT.Transport.PushedMetric
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap

/-!
# The nearly symmetric paths under a biholomorphism of surfaces

A biholomorphism `σ : S → S'` that carries a metric `g` to a metric `g'` carries the nearly
symmetric structures and paths for `(a, b, B, V, g)` to those for their images, and its pullback
is a homeomorphism of the two spaces of paths.  So properties of a generic path correspond.

## Main results

* `FloerAnalysis.Transport.realMap`: `σ` as a real diffeomorphism.
* `FloerAnalysis.Transport.isNearlySymmetricPathFor_symMap`,
  `FloerAnalysis.Transport.isNearlySymmetric_symMap`: nearly symmetric data and paths correspond.
* `FloerAnalysis.Transport.holdsForGenericPath_symMap`: generic properties correspond.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter

namespace FloerAnalysis.Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ}

/-- A biholomorphism of surfaces as a diffeomorphism over the reals. -/
noncomputable def realMap (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' :=
  realDiffeomorph (⟨σ.toEquiv, contMDiff_omega (σ.mdifferentiable (by simp)),
    contMDiff_omega (σ.symm.mdifferentiable (by simp))⟩ : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')

variable {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x}

omit [Nonempty S] [Nonempty S'] in
/-- The real derivative of a biholomorphism commutes with multiplication by `i`. -/
theorem mfderiv_realMap_mul_I (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (x : S) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (realMap σ) x (Complex.I * v)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (realMap σ) x v) :=
  mfderiv_real_smul_I (σ.mdifferentiable (by simp) x) v

/-- `g'` is the image of `g` under `σ`. -/
def IsImageMetric (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x) :
    Prop :=
  ∀ (x : S) (v w : ℂ), g'.inner (σ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (realMap σ) x v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (realMap σ) x w) = g.inner x v w

omit [Nonempty S] [Nonempty S'] in
/-- Every metric has an image. -/
theorem exists_isImageMetric (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) :
    ∃ g', IsImageMetric σ g g' :=
  exists_metric_map (realMap σ) g

omit [Nonempty S] [Nonempty S'] in
/-- The metric is the image of its image under the inverse. -/
theorem IsImageMetric.symm (h : IsImageMetric σ g g') : IsImageMetric σ.symm g' g := by
  intro y v w
  have key : ∀ (y' : S') (_ : y' = y) (p q : ℂ), g'.inner y' p q = g'.inner y p q := by
    rintro y' rfl p q
    rfl
  refine (h (σ.symm y) _ _).symm.trans ((key _ (σ.apply_symm_apply y) _ _).trans ?_)
  exact congrArg₂ (fun p q => g'.inner y p q) (mfderiv_mfderiv_symm (realMap σ) y v)
    (mfderiv_mfderiv_symm (realMap σ) y w)

/-- The image of a nearly symmetric path is nearly symmetric. -/
theorem isNearlySymmetricPathFor_symMap (hg : IsImageMetric σ g g')
    {V : Set (SymmetricProductSpace S d)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJJ : Intertwines (realDiffeomorph (symMap (d := d) σ)) J J')
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (symMap σ '' V) g' J' := by
  have hI : pullbackPath (realDiffeomorph (symMap (d := d) σ))
      (complexStructurePath (SymmetricProductSpace S' d)) =
        complexStructurePath (SymmetricProductSpace S d) :=
    (eq_pullbackPath (intertwines_smul_I (symMap (d := d) σ))).symm
  refine isNearlySymmetricPathFor_of_intertwines (h := realMap σ)
    (Φ := realDiffeomorph (symMap (d := d) σ)) isClosed_empty (empty_subset V)
    (fun p _ => symMap_mk σ p) (fun x v w => ?_) hJJ hJ.1 (fun s hs x hx v => ?_) hJ.2.2
  · refine (congrArg (fun u : ℂ => g'.inner (σ x) u _) (mfderiv_realMap_mul_I σ x v).symm).trans ?_
    exact hg x (Complex.I * v) w
  · rw [hI]
    exact hJ.2.1 s hs x hx v

variable {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {π ρ : Equiv.Perm (Fin d)}
  (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k)) {B : Set S} {B' : Set S'}
  {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d)}
  (hB : B' = σ '' B) (hV : V' = symMap σ '' V) (hg : IsImageMetric σ g g')

include ha hb hB hV hg

/-- The image of a nearly symmetric structure is nearly symmetric for the image data. -/
theorem isNearlySymmetric_symMap
    {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {F' : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hFF : Intertwines (realDiffeomorph (symMap (d := d) σ)) (fun _ => F) (fun _ => F'))
    (h : IsNearlySymmetric a b B V g F) : IsNearlySymmetric a' b' B' V' g' F' := by
  obtain ⟨⟨hfin, hdisj, hVo, hdiag, hBV, hT, hI⟩, hJ⟩ := h
  subst hB hV
  have hU : (⋃ k, a' k ∪ b' k) = σ '' ⋃ k, a k ∪ b k := by
    simp only [iUnion_union_distrib, image_union, image_iUnion, ha, hb]
    exact congrArg₂ (· ∪ ·) (π.iSup_comp (g := fun k => σ '' a k))
      (ρ.iSup_comp (g := fun k => σ '' b k))
  refine ⟨⟨hfin.image σ, hU ▸ disjoint_image_of_injective σ.injective hdisj,
    (symMap (d := d) σ).toHomeomorph.isOpenMap V hVo, ?_, ?_, ?_, fun y v w => ?_⟩,
    isNearlySymmetricPathFor_symMap hg hFF hJ⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, hdiag ⟨fun k => σ.symm (p k), fun hi => hp fun i j hij => hi
      (congrArg σ.symm hij), rfl⟩, ?_⟩
    simp
  · rintro _ ⟨p, ⟨k, q, hq, hqp⟩, rfl⟩
    refine ⟨_, hBV ⟨fun k => σ.symm (p k), ⟨k, ?_⟩, rfl⟩, ?_⟩
    · show σ.symm (p k) ∈ B
      rwa [← hqp, σ.symm_apply_apply]
    · simp
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 hT hx
        (Or.inl ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha hxT))
    · exact Set.disjoint_left.1 hT hx
        (Or.inr ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb hxT))
  · obtain ⟨x, rfl⟩ := σ.surjective y
    obtain ⟨v, rfl⟩ := ModuliTransport.mfderiv_surjective (realMap σ) x v
    obtain ⟨w, rfl⟩ := ModuliTransport.mfderiv_surjective (realMap σ) x w
    refine (congrArg₂ (fun p q : ℂ => g'.inner (σ x) p q) (mfderiv_realMap_mul_I σ x v).symm
      (mfderiv_realMap_mul_I σ x w).symm).trans ?_
    exact (hg x _ _).trans ((hI x v w).trans (hg x v w).symm)

/-- The image of a path of the space of nearly symmetric paths lies in the image space. -/
theorem mem_nearlySymmetricPaths_symMap
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJJ : Intertwines (realDiffeomorph (symMap (d := d) σ)) J J')
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) :
    J' ∈ nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      {F | IsNearlySymmetric a' b' B' V' g' F} :=
  ⟨hV ▸ isNearlySymmetricPathFor_symMap hg hJJ hJ.1, fun s hs =>
    isNearlySymmetric_symMap ha hb hB hV hg (fun _ => hJJ s) (hJ.2 s hs)⟩

/-- The image data have nearly symmetric structures when the data have. -/
theorem exists_isNearlySymmetric_symMap (h : ∃ F, IsNearlySymmetric a b B V g F) :
    ∃ F', IsNearlySymmetric a' b' B' V' g' F' := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun x => NearlySymmetricTransport.transport (realDiffeomorph (symMap (d := d) σ))
    (fun _ => F) 0 x, isNearlySymmetric_symMap ha hb hB hV hg
      (NearlySymmetricTransport.intertwines_transport _ _) hF⟩

/-- **Generic properties correspond.**  A property that follows for the image of every path with
the property `P` holds for a generic path of the image data when `P` does for the data. -/
theorem holdsForGenericPath_symMap (h : ∃ F, IsNearlySymmetric a b B V g F)
    (h' : ∃ F, IsNearlySymmetric a' b' B' V' g' F)
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    {P' : (ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : ∀ J J', Intertwines (realDiffeomorph (symMap (d := d) σ)) J J' → P J → P' J')
    (hgen : HoldsForGenericPath h P) : HoldsForGenericPath h' P' := by
  obtain ⟨G, hGδ, hGd, hG⟩ := hgen
  set Φ := realDiffeomorph (symMap (d := d) σ) with hΦ
  have hback : ∀ k, a k = σ.symm '' a' (π.symm k) := eq_symm_image ha
  have hback' : ∀ k, b k = σ.symm '' b' (ρ.symm k) := eq_symm_image hb
  have hBb : B = σ.symm '' B' := by subst hB; simp [image_image]
  have hVb : V = symMap σ.symm '' V' := by
    subst hV
    rw [image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans (image_id' V)).symm
  let f : nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      {F | IsNearlySymmetric a' b' B' V' g' F} →
      nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} :=
    fun J => ⟨pullbackPath Φ J.1, mem_nearlySymmetricPaths_symMap (σ := σ.symm) hback hback'
      hBb hVb hg.symm (intertwines_pullbackPath Φ J.1).symm J.2⟩
  let k : nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} →
      nearlySymmetricPaths SymmetricProductSpace.mk V' g'
        {F | IsNearlySymmetric a' b' B' V' g' F} :=
    fun J => ⟨pullbackPath Φ.symm J.1, mem_nearlySymmetricPaths_symMap ha hb hB hV hg
      (intertwines_pullbackPath Φ.symm J.1).symm J.2⟩
  let e : nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      {F | IsNearlySymmetric a' b' B' V' g' F} ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} :=
    { toFun := f
      invFun := k
      left_inv := fun J => Subtype.ext
        (eq_pullbackPath (intertwines_pullbackPath Φ J.1).symm).symm
      right_inv := fun J => Subtype.ext
        (eq_pullbackPath (intertwines_pullbackPath Φ.symm J.1).symm).symm
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_iff_continuousAt]
        exact fun J => (tendsto_pullbackPath Φ J.2.1.1).comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun A => A.2.1.1⟩)
      continuous_invFun := by
        rw [continuous_induced_rng, continuous_iff_continuousAt]
        exact fun J => (tendsto_pullbackPath Φ.symm J.2.1.1).comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun A => A.2.1.1⟩) }
  exact ⟨e ⁻¹' G, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap,
    fun J hJ => hP _ _ (intertwines_pullbackPath Φ J.1) (hG _ hJ)⟩

end FloerAnalysis.Transport
