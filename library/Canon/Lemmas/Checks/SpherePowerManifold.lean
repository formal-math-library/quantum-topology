/-
Powers of the two-sphere in a normed space as manifolds.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Powers of the two-sphere as manifolds

Along a compact manifold placed in a normed space by an injective immersion, the functions which
extend smoothly to the whole space are the smooth ones of the manifold.  So the image of such a
manifold is a power of the two-sphere, in the sense of smooth maps of the whole spaces, exactly
when the manifold is diffeomorphic to the product of so many two-spheres.

## Main results

* `Checks.SpherePower.contMDiff_iff_exists_extension`: smooth functions are those that extend.
* `Checks.SpherePower.isSpherePower_range_iff`: powers of the two-sphere are manifolds
  diffeomorphic to the product.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SpherePower

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : Y → E}

/-- A neighbourhood of a compact submanifold of a normed space retracts onto it. -/
theorem exists_retraction [Nonempty Y] (he : ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) e y)) :
    ∃ (U : Set E) (r : E → Y), IsOpen U ∧ ContMDiffOn 𝓘(ℝ, E) (𝓡 k) ∞ r U ∧ (∀ y, e y ∈ U) ∧
      ∀ y, r (e y) = y := by
  have hL : ContMDiff 𝓘(ℝ, E) (𝓡 (Module.finrank ℝ E)) ∞ (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).contDiff.contMDiff
  obtain ⟨U, r, hU, hr, hm, hi⟩ := Manifold.exists_smooth_retraction_of_embedding (hL.comp he)
    ((toEuclidean (E := E)).injective.comp hinj) fun y => by
      rw [mfderiv_comp y (hL.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, (toEuclidean (E := E)).fderiv]
      exact (toEuclidean (E := E)).injective.comp (hd y)
  exact ⟨toEuclidean (E := E) ⁻¹' U, r ∘ toEuclidean (E := E),
    hU.preimage (toEuclidean (E := E)).continuous, hr.comp hL.contMDiffOn subset_rfl, hm, hi⟩

/-- **Smoothness by extension.**  A function on a compact submanifold of a normed space is smooth
exactly when it is the restriction of a smooth function of the whole space. -/
theorem contMDiff_iff_exists_extension (he : ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) e y)) (f : Y → F) :
    ContMDiff (𝓡 k) 𝓘(ℝ, F) ∞ f ↔ ∃ G : E → F, ContDiff ℝ ∞ G ∧ ∀ y, G (e y) = f y := by
  refine ⟨fun hf => ?_, fun ⟨G, hG, h⟩ => (funext h : G ∘ e = f) ▸ hG.contMDiff.comp he⟩
  cases isEmpty_or_nonempty Y with
  | inl _ => exact ⟨fun _ => 0, contDiff_const, fun y => isEmptyElim y⟩
  | inr _ =>
    obtain ⟨U, r, hU, hr, hm, hi⟩ := exists_retraction he hinj hd
    obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
      (t := fun x => {w : F | ∀ y, e y = x → w = f y})
      (fun x u hu v hv a b _ _ hab y h => by rw [hu y h, hv y h, ← add_smul, hab, one_smul])
      fun x => by
        by_cases hx : x ∈ range e
        · obtain ⟨y, rfl⟩ := hx
          exact ⟨U, hU.mem_nhds (hm y), f ∘ r, hf.comp_contMDiffOn hr, fun _ _ z hz => by
            rw [comp_apply, ← hz, hi]⟩
        · exact ⟨(range e)ᶜ, (isCompact_range he.continuous).isClosed.isOpen_compl.mem_nhds hx,
            fun _ => 0, contMDiffOn_const, fun z hz y hy => absurd ⟨y, hy⟩ hz⟩
    exact ⟨G, G.contMDiff.contDiff, fun y => hG _ y rfl⟩

/-- The model of a product of `n` surfaces. -/
abbrev productModel (n : ℕ) := ModelWithCorners.pi fun _ : Fin n => 𝓡 2

variable {n : ℕ}

/-- A map to the product of two-spheres is smooth exactly when its components are. -/
theorem contMDiff_product_iff {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    ContMDiff I (productModel n) ∞ f ↔ ∀ i, ContMDiff I (𝓡 2) ∞ fun x => f x i := by
  have h : ∀ x, ContMDiffAt I (productModel n) ∞ f x ↔
      ∀ i, ContMDiffAt I (𝓡 2) ∞ (fun x => f x i) x := fun x => by
    rw [contMDiffAt_iff_target, continuousAt_pi, contMDiffAt_pi_space, ← forall_and]
    exact forall_congr' fun i => (contMDiffAt_iff_target (I' := 𝓡 2)).symm
  exact ⟨fun hf i x => (h x).1 (hf x) i, fun hf x => (h x).2 fun i => hf i x⟩

/-- The projections of the product of two-spheres. -/
theorem hasMFDerivAt_apply (i : Fin n) (p : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    HasMFDerivAt (productModel n) (𝓡 2)
      (fun q : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => q i) p
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin 2)) i) := by
  refine ⟨(continuous_apply i).continuousAt, HasFDerivWithinAt.congr_of_eventuallyEq
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin 2))
      i).hasFDerivWithinAt ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := productModel n) p] with u hu
    exact (extChartAt (𝓡 2) (p i)).right_inv ⟨hu.1 i trivial, hu.2 i trivial⟩
  · exact congrArg (extChartAt (𝓡 2) (p i)) ((extChartAt (𝓡 2) (p i)).left_inv
      (mem_extChartAt_source (p i)))

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The coordinates of the points of the product of two-spheres. -/
def coordinates (p : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin n) :
    EuclideanSpace ℝ (Fin 3) :=
  p i

/-- The coordinates of the points of the product of two-spheres depend smoothly on the points. -/
theorem contMDiff_coordinates :
    ContMDiff (productModel n) 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 3)) ∞ (coordinates (n := n)) :=
  contMDiff_pi_space.2 fun i =>
    (contMDiff_coe_sphere (n := 2)).comp (contMDiff_product_iff.1 contMDiff_id i)

/-- The coordinates of the points of the product are the tuples of unit vectors of `ℝ³`. -/
theorem range_coordinates :
    range (coordinates (n := n)) = univ.pi fun _ => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Subset.antisymm (by rintro _ ⟨p, rfl⟩ i -; exact (p i).2)
    fun q hq => ⟨fun i => ⟨q i, hq i trivial⟩, rfl⟩

/-- A point of the product of two-spheres is determined by its coordinates. -/
theorem injective_coordinates : Injective (coordinates (n := n)) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

/-- The product of two-spheres is immersed by its coordinates. -/
theorem injective_mfderiv_coordinates (p : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Injective (mfderiv (productModel n) 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 3)) coordinates p) := by
  have hc := (contMDiff_coordinates (n := n)).mdifferentiableAt (x := p) (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun i => ?_
  have h1 : HasMFDerivAt (productModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (q i : EuclideanSpace ℝ (Fin 3))) p _ :=
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      (hasMFDerivAt_apply i p)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin 3))
    i).hasMFDerivAt.comp p hc.hasMFDerivAt
  have h3 := congrArg (fun L => L v) (h1.mfderiv.symm.trans h2.mfderiv)
  refine (injective_mvfderiv_subtypeVal_sphere (n := 2) (p i)).eq_iff.1 ?_
  exact (h3.trans (congrFun hv i)).trans (map_zero _).symm

/-- **Powers of the two-sphere as manifolds.**  The image of a compact manifold under an injective
immersion in a normed space is a power of the two-sphere exactly when the manifold is diffeomorphic
to the product of so many two-spheres. -/
theorem isSpherePower_range_iff (he : ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) e y)) :
    SymplecticKhovanov.IsSpherePower n (range e) ↔
      Nonempty (Y ≃ₘ^∞⟮𝓡 k, productModel n⟯ (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  constructor
  · rintro ⟨f, g, hf, hg, hb, hl, hr⟩
    rw [← range_coordinates] at hb hl
    have hgm : ∀ y, g (e y) ∈ range (coordinates (n := n)) := fun y => by
      obtain ⟨_, ⟨p, rfl⟩, h⟩ := hb.surjOn ⟨y, rfl⟩
      exact ⟨p, by rw [← h, hl ⟨p, rfl⟩]⟩
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)).2 zero_le_one
    obtain ⟨y₀, -⟩ := hb.mapsTo ⟨fun _ : Fin n => ⟨v, hv⟩, rfl⟩
    have : Nonempty Y := ⟨y₀⟩
    obtain ⟨U, r, hU, hrs, hm, hi⟩ := exists_retraction he hinj hd
    have hfr : ∀ p : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        e (r (f (coordinates p))) = f (coordinates p) := fun p => by
      obtain ⟨y, hy⟩ := hb.mapsTo ⟨p, rfl⟩
      rw [← hy, hi]
    choose Φ hΦ using hgm
    refine ⟨⟨⟨Φ, fun p => r (f (coordinates p)), fun y => ?_, fun p => ?_⟩, ?_, fun p => ?_⟩⟩
    · exact (congrArg r ((congrArg f (hΦ y)).trans (hr ⟨y, rfl⟩))).trans (hi y)
    · exact injective_coordinates (by rw [hΦ, hfr, hl ⟨p, rfl⟩])
    · refine contMDiff_product_iff.2 fun i => ?_
      have h : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun y => g (e y) i :=
        contMDiff_pi_space.1 (hg.contMDiff.comp he) i
      exact (h.codRestrict_sphere (n := 2) fun y => by rw [← hΦ]; exact (Φ y i).2).congr
        fun y => Subtype.ext (congrFun (hΦ y) i)
    · refine (hrs.contMDiffAt (hU.mem_nhds ?_)).comp p
        ((hf.contMDiff.comp contMDiff_coordinates) p)
      obtain ⟨y, hy⟩ := hb.mapsTo ⟨p, rfl⟩
      exact hy ▸ hm y
  · rintro ⟨Φ⟩
    have hs := contMDiff_coordinates.comp Φ.contMDiff
    obtain ⟨g, hg, hge⟩ := (contMDiff_iff_exists_extension he hinj hd (coordinates ∘ Φ)).1 hs
    obtain ⟨f, hf, hfe⟩ := (contMDiff_iff_exists_extension hs
      (injective_coordinates.comp Φ.injective) (fun y => by
        rw [mfderiv_comp y (contMDiff_coordinates.mdifferentiableAt (by simp))
          (Φ.contMDiff.mdifferentiableAt (by simp))]
        exact (injective_mfderiv_coordinates _).comp
          (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective) e).1 he
    have hΦ : Surjective Φ := Φ.surjective
    refine ⟨f, g, hf, hg, ?_⟩
    rw [← range_coordinates, ← hΦ.range_comp]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y, (hfe y).symm⟩
    · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
      rw [hfe, hfe] at h
      rw [hinj h]
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, hfe y⟩
    · rintro _ ⟨y, rfl⟩
      rw [hfe, hge]
    · rintro _ ⟨y, rfl⟩
      rw [hge, hfe]

end Checks.SpherePower
