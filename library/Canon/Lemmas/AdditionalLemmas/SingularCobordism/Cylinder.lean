/-
The product of a link with singular bundle data and the unit interval.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.SharedLemmasB.OrientedThreeManifolds
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.ProductData
import Canon.Lemmas.InstantonFloer.CylinderGluing
import Canon.Lemmas.InstantonFloer.CylinderSurface
import Canon.Lemmas.FurtherProofs.SingularDetection.LinkLocus

/-!
# The identity cobordism of a link with singular bundle data

For a closed oriented 3-manifold `Y` with a link `K` and singular bundle data `P`, the product
`[0, 1] × (Y, K, P)` is a cobordism with singular bundle data from `(Y, K, P)` to itself.  It is a
cylinder, and it is glued from two copies of itself.

* `AdditionalLemmas.SingularCobordism.cylinder`: the cobordism.
* `AdditionalLemmas.SingularCobordism.isCylinder_cylinder`,
  `AdditionalLemmas.SingularCobordism.isGluing_cylinder`: the two properties.
-/

open Set Topology MulOpposite InstantonFloer InstantonFloer.OrientedCylinder
open Manifold Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.SingularCobordism

/-- The closed oriented 3-manifold in the form that the cylinder bordism uses. -/
abbrev base (M : OrientedThreeManifold) : BordismB.ClosedOrientedManifold 3 :=
  (SharedLemmasB.OrientedThreeManifolds.equiv M).1

/-- The cylinder over a 3-manifold as a product. -/
def toProdHomeomorph (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] :
    Space 3 Y ≃ₜ Icc (0 : ℝ) 1 × Y :=
  (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × Y) _).symm

/-- A link is a smooth submanifold. -/
theorem isSmoothSubmanifold_link (X : ThreeManifoldWithLink) :
    IsSmoothSubmanifold (𝓡 3) X.link := by
  obtain ⟨h, h', -⟩ := FarTopology.Excision.isLinkLocus_of_isSmoothLink
    X.orientation.toOrientation X.isSmoothLink
  refine ⟨h, fun x hx => ?_⟩
  obtain ⟨φ, hφ, hxφ, hφK⟩ := h' x ⟨hx, notMem_empty x⟩
  refine ⟨φ, hφ, hxφ, fun y hy => (hφK y hy).trans ⟨fun h i hi => ?_, fun h => ?_⟩⟩
  · fin_cases i
    · simp at hi
    · exact h.1
    · exact h.2
  · exact ⟨h 1 (by simp), h 2 (by simp)⟩

/-- The product of a link with the unit interval, as a cobordism of pairs. -/
def linkCylinder (X : ThreeManifoldWithLink) : LinkCobordism X X where
  toOrientedCobordism := orientedCylinder (base X.toOrientedThreeManifold) X.orientation
  surface := cylinderOver X.link
  isSmoothSubmanifold := isSmoothSubmanifold_cylinderOver (by norm_num) (isSmoothSubmanifold_link X)
  preimage_incl := preimage_incl_cylinderOver (base X.toOrientedThreeManifold) X.link

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y}

/-- A level of the product of singular bundle data with the unit interval is identified with the
data. -/
theorem isBundleIdentification_level (P : SingularBundleData Y K) (hK : IsClosed K)
    (t : Icc (0 : ℝ) 1) :
    IsBundleIdentification P.bundle (ProductData.bundle (toProdHomeomorph Y) P) P.reduction
      (ProductData.reduction (toProdHomeomorph Y) P) (fun y => (ofProd (t, y) : Space 3 Y)) ∅
      fun r => ProductData.total (toProdHomeomorph Y) P hK (t, r) := by
  refine ⟨?_, fun r _ r' _ h => ?_, fun r _ => ⟨?_, fun g => ?_, fun _ => ?_⟩⟩
  · exact ((ProductData.total _ P hK).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  · exact congrArg Prod.snd ((ProductData.total _ P hK).injective h)
  · rw [ProductData.proj_total, ProductDouble.proj_lift]
    rfl
  · exact (ProductData.smul_total hK t r g).symm
  · exact Filter.Eventually.of_forall fun r' => ProductData.total_mem_reduction hK t r'

/-- A map of the unit interval to itself gives an identification of the product of singular bundle
data with part of itself. -/
theorem isBundleIdentification_reparam (P : SingularBundleData Y K) (hK : IsClosed K)
    {s : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hs : Continuous s) (hi : Function.Injective s) :
    IsBundleIdentification (ProductData.bundle (toProdHomeomorph Y) P)
      (ProductData.bundle (toProdHomeomorph Y) P) (ProductData.reduction (toProdHomeomorph Y) P)
      (ProductData.reduction (toProdHomeomorph Y) P)
      (fun p : Space 3 Y => ofProd (s (toProd p).1, (toProd p).2)) ∅
      fun r => ProductData.total (toProdHomeomorph Y) P hK
        (s ((ProductData.total (toProdHomeomorph Y) P hK).symm r).1,
          ((ProductData.total (toProdHomeomorph Y) P hK).symm r).2) := by
  have key : ∀ r, ∃ t q, ProductData.total (toProdHomeomorph Y) P hK (t, q) = r := fun r =>
    ⟨_, _, (ProductData.total (toProdHomeomorph Y) P hK).apply_symm_apply r⟩
  refine ⟨?_, fun r _ r' _ h => ?_, fun r _ => ?_⟩
  · have h := (ProductData.total (toProdHomeomorph Y) P hK).symm.continuous
    exact ((ProductData.total _ P hK).continuous.comp ((hs.comp (continuous_fst.comp h)).prodMk
      (continuous_snd.comp h))).continuousOn
  · obtain ⟨t, q, rfl⟩ := key r
    obtain ⟨t', q', rfl⟩ := key r'
    simp only [Homeomorph.symm_apply_apply] at h
    have h1 := (ProductData.total _ P hK).injective h
    rw [hi (congrArg Prod.fst h1), show q = q' from congrArg Prod.snd h1]
  · obtain ⟨t, q, rfl⟩ := key r
    refine ⟨?_, fun g => ?_, fun _ => Filter.Eventually.of_forall fun r' => ?_⟩
    · simp only [Homeomorph.symm_apply_apply]
      rw [ProductData.proj_total, ProductDouble.proj_lift, ProductData.proj_total,
        ProductDouble.proj_lift]
      rfl
    · rw [ProductData.smul_total]
      simp only [Homeomorph.symm_apply_apply]
      rw [ProductData.smul_total]
    · obtain ⟨t', q', rfl⟩ := key r'
      simp only [Homeomorph.symm_apply_apply]
      rfl

variable (Z : SingularLink)

/-- The link of an object is closed. -/
theorem isClosed_link : IsClosed Z.link := (isSmoothSubmanifold_link Z.toThreeManifoldWithLink).1

/-- A function has a differential onto at a point when it has one along a map through this point. -/
theorem surjective_mfderiv_of_comp {E E' H H' X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X'] {f : X → ℂ} {g : X' → ℂ}
    {s : X' → X} {y : X'} {x : X} (hx : s y = x) (hg : ∀ y, f (s y) = g y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hs : MDifferentiableAt I' I s y)
    (h : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) g y)) :
    Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f x) := by
  subst hx
  obtain rfl : f ∘ s = g := funext hg
  rw [mfderiv_comp y hf hs] at h
  exact Function.Surjective.of_comp h

/-- The product of singular bundle data in standard form with the unit interval is in standard
form: the normal coordinates of the link are normal coordinates of the surface. -/
theorem isStandardAlong_product : IsStandardAlong (𝓡∂ (3 + 1))
    (S := (cylinderOver Z.link : Set (Space 3 Z.Y)))
    (ProductData.bundle (toProdHomeomorph Z.Y) Z.bundleData)
    (ProductData.reduction (toProdHomeomorph Z.Y) Z.bundleData) := by
  intro x hx
  obtain ⟨V, z, hV, hxV, hz, hz0, hzs, τ, hτ, hp, hne, he, hr, hc⟩ := Z.isStandard _ hx
  let ψ := BordismB.cylinderDiffeomorphSwap (base Z.toOrientedThreeManifold)
  have hψ : ContMDiff (𝓡∂ (3 + 1)) (𝓡 3) ∞ fun w => (ψ w).1 := contMDiff_fst.comp ψ.contMDiff
  have hV' : IsOpen (ProductDouble.over (toProdHomeomorph Z.Y) V) := hV.preimage hψ.continuous
  have hz' : ContMDiffOn (𝓡∂ (3 + 1)) 𝓘(ℝ, ℂ) ∞ (fun w => z (ψ w).1)
      (ProductDouble.over (toProdHomeomorph Z.Y) V) := hz.comp hψ.contMDiffOn fun w hw => hw
  refine ⟨ProductDouble.over (toProdHomeomorph Z.Y) V, fun w => z (ψ w).1, hV', hxV, hz',
    fun w hw => hz0 _ hw, fun w hw => ?_,
    ProductData.exists_frames (isClosed_link Z) hτ hp hne he hr hc⟩
  let s : Z.Y → Space 3 Z.Y := fun y => ψ.symm (y, (ψ w).2)
  have hs : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ s :=
    ψ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hsw : s (ψ w).1 = w := ψ.symm_apply_apply w
  exact surjective_mfderiv_of_comp (X' := Z.Y) (I' := 𝓡 3) hsw
    (fun y => congrArg (fun q => z q.1) (ψ.apply_symm_apply (y, (ψ w).2)))
    ((hz'.contMDiffAt (hV'.mem_nhds hw.1)).mdifferentiableAt (by simp))
    (hs.mdifferentiable (by simp) _) (hzs _ hw)

/-- The product of singular bundle data with the unit interval, identified with the data at the two
ends. -/
def cylinderData :
    CobordismBundleData (linkCylinder Z.toThreeManifoldWithLink) Z.bundleData Z.bundleData where
  Δ := Icc (0 : ℝ) 1 × Z.bundleData.E
  cover := ProductDouble.cover (toProdHomeomorph Z.Y) Z.bundleData.cover
  isDoubleCover := ProductDouble.isDoubleCover_cover _ _ Z.bundleData.isDoubleCover
  bundle := ProductData.bundle (toProdHomeomorph Z.Y) Z.bundleData
  reduction := ProductData.reduction (toProdHomeomorph Z.Y) Z.bundleData
  locallyTrivial_reduction := ProductData.locallyTrivial_reduction
  isStandard := isStandardAlong_product Z
  Φ := Sum.elim (fun r => ProductData.total _ Z.bundleData (isClosed_link Z) (⊥, r))
    fun r => ProductData.total _ Z.bundleData (isClosed_link Z) (⊤, r)
  isIdentification_inl := by
    have h : (fun y => (linkCylinder Z.toThreeManifoldWithLink).incl (.inl y)) =
        fun y => (ofProd (⊥, y) : Space 3 Z.Y) :=
      funext fun y => cylinder_incl_inl (base Z.toOrientedThreeManifold) y
    rw [h]
    exact isBundleIdentification_level Z.bundleData (isClosed_link Z) ⊥
  isIdentification_inr := by
    have h : (fun y => (linkCylinder Z.toThreeManifoldWithLink).incl (.inr y)) =
        fun y => (ofProd (⊤, y) : Space 3 Z.Y) :=
      funext fun y => cylinder_incl_inr (base Z.toOrientedThreeManifold) y
    rw [h]
    exact isBundleIdentification_level Z.bundleData (isClosed_link Z) ⊤

/-- **The identity cobordism** `[0, 1] × (Y, K, P)`. -/
def cylinder : SingularLinkCobordism Z Z where
  toLinkCobordism := linkCylinder Z.toThreeManifoldWithLink
  bundleData := cylinderData Z

/-- The product with the unit interval is a cylinder. -/
theorem isCylinder_cylinder : (cylinder Z).IsCylinder := by
  let e := ProductData.total (toProdHomeomorph Z.Y) Z.bundleData (isClosed_link Z)
  refine ⟨BordismB.cylinderDiffeomorphSwap (base Z.toOrientedThreeManifold),
    isCylinder_orientedCylinder (base Z.toOrientedThreeManifold) Z.orientation,
    image_cylinderOver (base Z.toOrientedThreeManifold) Z.link,
    fun r => ((e.symm r).2, (e.symm r).1),
    (continuous_snd.comp e.symm.continuous).prodMk (continuous_fst.comp e.symm.continuous),
    fun r r' h => ?_, fun r => ?_, fun g r => ?_, fun r _ => ?_, fun q => ?_, fun q => ?_⟩
  · exact e.symm.injective (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · obtain ⟨⟨t, q⟩, rfl⟩ := e.surjective r
    have h1 : ((cylinder Z).bundleData.bundle.proj (e (t, q))).proj =
        (ofProd (t, (Z.bundleData.bundle.proj q).proj) : Space 3 Z.Y) :=
      ProductDouble.proj_lift (toProdHomeomorph Z.Y) Z.bundleData.cover t _
    simp only [Homeomorph.symm_apply_apply]
    rw [h1]
    rfl
  · obtain ⟨⟨t, q⟩, rfl⟩ := e.surjective r
    have h1 : op g • e (t, q) = e (t, op g • q) := ProductData.smul_total (isClosed_link Z) t q g
    change ((e.symm (op g • e (t, q))).2, (e.symm (op g • e (t, q))).1) = _
    rw [h1]
    simp only [Homeomorph.symm_apply_apply]
  · exact Filter.Eventually.of_forall fun r' => Iff.rfl
  · exact Prod.ext (congrArg Prod.snd (e.symm_apply_apply (⊥, q)))
      (congrArg Prod.fst (e.symm_apply_apply (⊥, q)))
  · exact Prod.ext (congrArg Prod.snd (e.symm_apply_apply (⊤, q)))
      (congrArg Prod.fst (e.symm_apply_apply (⊤, q)))

/-- The product with the unit interval is glued from two copies of itself. -/
theorem isGluing_cylinder :
    (cylinder Z).IsGluing (cylinder Z) (cylinder Z) := by
  let e := ProductData.total (toProdHomeomorph Z.Y) Z.bundleData (isClosed_link Z)
  have hs : ∀ {a : ℝ}, Continuous (segMap a (1 / 2)) := fun {a} =>
    continuous_projIcc.comp (by fun_prop)
  have hi : ∀ {a : ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, a + 1 / 2 * t ∈ Icc (0 : ℝ) 1) →
      Function.Injective (segMap a (1 / 2)) := fun {a} ha t t' h => by
    have h1 := congrArg Subtype.val h
    rw [coe_segMap ha, coe_segMap ha] at h1
    exact Subtype.ext (by linarith)
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 + 1 / 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 + 1 / 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have key : ∀ (s : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) (q : Z.bundleData.bundle.E),
      e (s (e.symm (e (t, q))).1, (e.symm (e (t, q))).2) = e (s t, q) := fun s t q => by
    rw [e.symm_apply_apply]
  refine ⟨lowerHalf, upperHalf, orientedCylinder_isGluing (base Z.toOrientedThreeManifold)
    Z.orientation, ?_, ?_, _, _,
    isBundleIdentification_reparam Z.bundleData (isClosed_link Z) hs (hi h0),
    isBundleIdentification_reparam Z.bundleData (isClosed_link Z) hs (hi h1),
    fun q => ?_, fun q => ?_, fun q => ?_⟩
  · ext p
    exact iff_of_eq (congrArg (· ∈ Z.link) (snd_toProd_lowerHalf p))
  · ext p
    exact iff_of_eq (congrArg (· ∈ Z.link) (snd_toProd_upperHalf p))
  · refine (key _ ⊥ q).trans (congrArg (fun t => e (t, q)) (Subtype.ext ?_))
    rw [coe_segMap h0]
    simp
  · refine (key _ ⊤ q).trans (congrArg (fun t => e (t, q)) (Subtype.ext ?_))
    rw [coe_segMap h1]
    norm_num
  · refine (key _ ⊤ q).trans
      ((congrArg (fun t => e (t, q)) (Subtype.ext ?_)).trans (key _ ⊥ q).symm)
    rw [coe_segMap h0, coe_segMap h1]
    norm_num

end AdditionalLemmas.SingularCobordism
