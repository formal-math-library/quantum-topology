/-
Tests for the space of unparametrised holomorphic disks.
-/
import Canon.FloerAnalysis.ModuliTopology
import Canon.FloerAnalysis.Translation.Sanity
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.HeegaardFloer.SphereBigons
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tests for `FloerAnalysis.UnparametrizedModuliSpace`

* The source's form.  The points are the orbits of the disks under the translations of the strip:
  every point is the orbit of a disk, and two disks have the same orbit exactly when one is
  `(s, t) ↦ u (s, t + t₀)` for the other `u`.  The passage to orbits is an open map, as it is for
  the quotient by a group of homeomorphisms.
* The action of `ℝ`.  It is free on the disks that are not constant: for two of them with the same
  orbit exactly one translation takes one to the other.  When the class has no constant disk, as
  between two different points, every orbit is homeomorphic to `ℝ` and the space is Hausdorff.
* The class.  Between the unit circle and itself the orbit of the inclusion of the disk is a point
  of the space of the class of the inclusion and not of the space of the class of its mirror image.
* Genus two.  The orbits of the disks in a set of homotopy classes are the disjoint union of the
  spaces of its classes.
* Values.  The bigon between the real axis and the unit circle without `-i` gives a space with one
  point; with the ends exchanged the space is empty.
* The source's kind.  For two great circles on the Riemann sphere, with the complex structure of
  its first symmetric power, each of the four bigons gives a space with one point.
* A space that is not zero-dimensional.  In the plane, both subsets being the whole plane, the
  disks `z ↦ a (z² + 1)` go from `0` to `0`.  Their orbits depend continuously on `a`, so the
  topology is not discrete; the supremum norm is a translation invariant continuous function, so
  orbits with different `|a|` are separated by open sets and the topology is not the indiscrete
  one.
* Uniform, not pointwise.  The disks `z ↦ (z² + 1) (((1 + z) / 2)ⁿ - ((1 + z) / 2)^(3n))` tend to
  zero at every point but their supremum norms do not; their orbits do not converge to the orbit
  of zero.
-/

namespace FloerAnalysis

namespace ModuliTopologySanity

open scoped Manifold ContDiff Topology

open Metric Set Filter HeegaardFloer HeegaardFloer.ModuliSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- Property. Every point of the space is the orbit of a holomorphic disk of the class, and the
passage to orbits is continuous. -/
theorem surjective_and_continuous_mk :
    Function.Surjective (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) ∧
      Continuous (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) :=
  ⟨fun ⟨_, u, hu, hO⟩ => ⟨⟨u, hu⟩, Subtype.ext hO.symm⟩, continuous_coinduced_rng⟩

/-- Two disks of the class have the same orbit exactly when one is a translate of the other. -/
theorem mk_eq_mk_iff (u v : moduliSpace I J Tα Tβ x y φ) :
    UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v ↔ IsTranslate u.1 v.1 := by
  constructor
  · intro h
    have hv : v.1 ∈ {w | IsTranslate v.1 w} := isTranslate_refl v.1
    rwa [← show {w | IsTranslate u.1 w} = {w | IsTranslate v.1 w} from congrArg Subtype.val h]
      at hv
  · intro h
    exact Subtype.ext ((eq_setOf_isTranslate_of_mem
      (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u).2).2 _ h)

/-- The source's form. Two disks of the class have the same orbit exactly when one is the other
moved along the strip `[0, 1] × ℝ` in the direction of `ℝ`. -/
theorem mk_eq_mk_iff_strip [T2Space X] (u v : moduliSpace I J Tα Tβ x y φ) :
    UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v ↔
      ∃ t₀ : ℝ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
        diskExtension v.1 (stripMap w) = diskExtension u.1 (stripMap (w + t₀ * Complex.I)) :=
  (mk_eq_mk_iff u v).trans isTranslate_iff_strip

/-- Property. The orbits of the disks of an open set of disks form an open set: the topology is
that of the quotient by the group of translations. -/
theorem isOpenMap_mk : IsOpenMap (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) := by
  intro U hU
  change IsOpen (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹'
    (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ '' U))
  rw [isOpen_iff_forall_mem_open]
  rintro v ⟨u, hu, huv⟩
  obtain ⟨c, hc, hcu⟩ := isTranslate_iff.1 (isTranslate_symm ((mk_eq_mk_iff u v).1 huv))
  have hmem : ∀ w : moduliSpace I J Tα Tβ x y φ,
      w.1.comp (diskTranslation c hc) ∈ moduliSpace I J Tα Tβ x y φ := fun w =>
    sUnion_unparametrizedModuli.subset
      ⟨_, (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ w).2, isTranslate_iff.2 ⟨c, hc, rfl⟩⟩
  let f : moduliSpace I J Tα Tβ x y φ → moduliSpace I J Tα Tβ x y φ := fun w =>
    ⟨w.1.comp (diskTranslation c hc), hmem w⟩
  have hf : Continuous f :=
    ((ContinuousMap.continuous_precomp (diskTranslation c hc)).comp
      continuous_subtype_val).subtype_mk _
  refine ⟨f ⁻¹' U, fun w hw => ⟨f w, hw, ?_⟩, hU.preimage hf, ?_⟩
  · exact (mk_eq_mk_iff _ _).2 (isTranslate_symm (isTranslate_iff.2 ⟨c, hc, rfl⟩))
  · rw [mem_preimage, show f v = u from Subtype.ext hcu.symm]
    exact hu

/-- The source's form in genus two.  Let `Φ` be a set of homotopy classes, such as a class modulo
spliced spheres.  The orbit of a disk in one of the classes of `Φ` is a point of the space of
exactly one class of `Φ`, so these orbits are the disjoint union of the spaces of the classes. -/
theorem existsUnique_class_of_orbit (Φ : Set (WhitneyClass Tα Tβ x y))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∃ ψ ∈ Φ, u ∈ moduliSpace I J Tα Tβ x y ψ) :
    ∃! ψ, ψ ∈ Φ ∧ ∃ O : UnparametrizedModuliSpace I J Tα Tβ x y ψ,
      O.1 = {v | IsTranslate u v} := by
  obtain ⟨ψ, hψ, hu⟩ := hu
  refine ⟨ψ, ⟨hψ, UnparametrizedModuliSpace.mk I J Tα Tβ x y ψ ⟨u, hu⟩, rfl⟩, ?_⟩
  rintro ψ' ⟨-, O, hO⟩
  have hu' : u ∈ moduliSpace I J Tα Tβ x y ψ' :=
    sUnion_unparametrizedModuli.subset ⟨O.1, O.2, hO ▸ isTranslate_refl u⟩
  obtain ⟨-, h, hq, -⟩ := hu
  obtain ⟨-, h', hq', -⟩ := hu'
  exact hq'.symm.trans hq

/-- Property. The translations act freely on the disks that are not constant: such a disk has the
same orbit as another disk exactly when one and only one translation takes it to the other. -/
theorem mk_eq_mk_iff_existsUnique [T2Space X] {u : moduliSpace I J Tα Tβ x y φ}
    (hu : ∃ z z', u.1 z ≠ u.1 z') (v : moduliSpace I J Tα Tβ x y φ) :
    UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v ↔ ∃! τ : ℝ, v.1 = translate τ u.1 := by
  rw [mk_eq_mk_iff, TranslationSanity.isTranslate_iff_exists_translate]
  refine ⟨fun ⟨τ, hτ⟩ => ⟨τ, hτ, fun σ hσ => ?_⟩, fun h => h.exists⟩
  have h : translate (-τ + σ) u.1 = u.1 := by
    rw [TranslationSanity.translate_add, ← hσ, hτ, TranslationSanity.translate_neg_translate]
  linarith [translate_free hu h]

/-- Property. When no disk of the class is constant, the orbit of a disk is a line: the disks on it
form a subspace of `M_J(φ)` that is homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_orbit [T2Space X]
    (h : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    (O : UnparametrizedModuliSpace I J Tα Tβ x y φ) :
    Nonempty (ℝ ≃ₜ ↥(UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹' {O})) := by
  obtain ⟨u, rfl⟩ := surjective_and_continuous_mk.1 O
  let f : ℝ → moduliSpace I J Tα Tβ x y φ := fun τ => ⟨translate τ u.1,
    translate_mem_moduliSpace u.2 τ⟩
  have hf : Continuous f := Continuous.subtype_mk
    (TranslationSanity.continuous_translate.comp (by fun_prop : Continuous fun τ : ℝ => (τ, u.1))) _
  have hp := isProperMap_translate h fun τ u hu => translate_mem_moduliSpace hu τ
  have hi : Function.Injective f := fun σ τ hστ => by
    have h1 : translate (-τ + σ) u.1 = u.1 := by
      rw [TranslationSanity.translate_add, show translate σ u.1 = translate τ u.1 from
        congrArg Subtype.val hστ, TranslationSanity.translate_neg_translate]
    linarith [translate_free (h _ u.2) h1]
  have hprop : IsProperMap f := by
    refine isProperMap_iff_ultrafilter.2 ⟨hf, fun U q hq => ?_⟩
    obtain ⟨⟨τ, v⟩, hv, hU⟩ := (isProperMap_iff_ultrafilter.1 hp).2
      (𝒰 := U.map fun τ => (τ, u)) (y := (q, u)) (by
        rw [Ultrafilter.coe_map, tendsto_map'_iff]
        exact hq.prodMk_nhds tendsto_const_nhds)
    obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 hv
    refine ⟨τ, h1, ?_⟩
    rw [Ultrafilter.coe_map] at hU
    exact (continuous_fst.tendsto (τ, v)).comp hU
  have hr : range f = UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹'
      {UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u} := by
    ext v
    rw [mem_preimage, mem_singleton_iff, eq_comm, mk_eq_mk_iff,
      TranslationSanity.isTranslate_iff_exists_translate]
    exact exists_congr fun τ => ⟨fun e => (congrArg Subtype.val e).symm, fun e => Subtype.ext e.symm⟩
  rw [← hr]
  exact ⟨(Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf hi
    hprop.isClosedMap).isEmbedding.toHomeomorph⟩

/-- Property. When no disk of the class is constant, the space is Hausdorff: the translations act
properly. -/
theorem t2Space_of_nonconstant [T2Space X]
    (h : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z') :
    T2Space (UnparametrizedModuliSpace I J Tα Tβ x y φ) := by
  have hq : IsOpenQuotientMap (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) :=
    ⟨surjective_and_continuous_mk.1, surjective_and_continuous_mk.2, isOpenMap_mk⟩
  rw [t2Space_iff_of_isOpenQuotientMap hq]
  convert (isProperMap_translate h fun τ u hu => translate_mem_moduliSpace hu τ).isClosed_range
    using 1
  ext ⟨v, u⟩
  rw [mem_ofPred_eq, eq_comm, mk_eq_mk_iff, TranslationSanity.isTranslate_iff_exists_translate]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨(τ, u), Prod.ext (Subtype.ext hτ.symm) rfl⟩
  · rintro ⟨⟨τ, w⟩, hw⟩
    obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 hw
    exact ⟨τ, (congrArg Subtype.val h1).symm⟩

/-- Property. For two different points `x` and `y` no disk is constant. -/
theorem exists_ne_of_ne (hxy : x ≠ y) :
    ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z' := by
  rintro u ⟨-, hu, -⟩
  have h1 := hu.1 ⟨-Complex.I, by simp⟩ rfl
  have h2 := hu.2.1 ⟨Complex.I, by simp⟩ rfl
  exact ⟨_, _, h1.symm ▸ h2.symm ▸ hxy⟩

/-- Property. Between two different points the space is Hausdorff and every orbit is a line. -/
theorem t2Space_and_orbit_of_ne [T2Space X] (hxy : x ≠ y) :
    T2Space (UnparametrizedModuliSpace I J Tα Tβ x y φ) ∧
      ∀ O : UnparametrizedModuliSpace I J Tα Tβ x y φ,
        Nonempty (ℝ ≃ₜ ↥(UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹' {O})) :=
  ⟨t2Space_of_nonconstant (exists_ne_of_ne hxy), nonempty_homeomorph_orbit (exists_ne_of_ne hxy)⟩

end General

section Bigon

open ModelDisk

/-- The class of the upper half disk, between the real axis and the unit circle without `-i`. -/
noncomputable abbrev bigonClass :
    WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (-1) 1 :=
  Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk_puncturedCircle⟩

/-- Value. A bigon gives a space with exactly one point. -/
theorem nonempty_homeomorph_bigon :
    Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I) {w : ℂ | w.im = 0}
        {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (-1) 1 bigonClass ≃ₜ Unit) := by
  have := (Set.subsingleton_singleton (a := {v | IsTranslate bigonDisk v})).coe_sort
  rw [← unparametrizedModuli_bigonDisk] at this
  have : Subsingleton (UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I)
      {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (-1) 1 bigonClass) := this
  have hne : UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I)
      {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (-1) 1 bigonClass :=
    ⟨_, unparametrizedModuli_bigonDisk ▸ Set.mem_singleton _⟩
  have := uniqueOfSubsingleton hne
  exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- Non-example. With the two ends exchanged no class has a point. -/
theorem isEmpty_bigon_reversed
    (φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} 1 (-1)) :
    IsEmpty (UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I) {w : ℂ | w.im = 0}
        {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} 1 (-1) φ) :=
  Set.isEmpty_coe_sort.2 (unparametrizedModuli_bigonDisk_reversed φ).2

/-- Non-example. The class matters: between the unit circle and itself there are two classes of
Whitney disks from `-i` to `i` such that the orbit of the inclusion of the disk is a point of the
space of the first and not of the space of the second. -/
theorem exists_orbit_incl_mem_notMem :
    ∃ φ φ' : WhitneyClass (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-Complex.I) Complex.I,
      (∃ O : UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I) (sphere (0 : ℂ) 1)
          (sphere (0 : ℂ) 1) (-Complex.I) Complex.I φ, O.1 = {v | IsTranslate incl v}) ∧
        ¬ ∃ O : UnparametrizedModuliSpace 𝓘(ℝ, ℂ) (mulStructure Complex.I) (sphere (0 : ℂ) 1)
          (sphere (0 : ℂ) 1) (-Complex.I) Complex.I φ', O.1 = {v | IsTranslate incl v} := by
  obtain ⟨φ, φ', h, h'⟩ := exists_setOf_isTranslate_incl_mem_unparametrizedModuli_notMem
  exact ⟨φ, φ', ⟨⟨_, h⟩, rfl⟩, fun ⟨O, hO⟩ => h' (hO ▸ O.2)⟩

end Bigon

section Sphere

open SphereMaslov SphereLift Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  powerCharted power_isManifold power_isManifold_real

/-- The class of the `i`-th of the four bigons of two great circles. -/
noncomputable abbrev sphereClass (i : Fin 4) :
    WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) (pt (corner i))
      (pt (-corner i)) :=
  Quot.mk _ ⟨bigon i, isWhitneyDisk_bigon i⟩

/-- Example. Two great circles on the Riemann sphere are the circles of a diagram with two
basepoints.  For the complex structure of the first power of the sphere, the class of each of the
four bigons gives a space with exactly one point. -/
theorem nonempty_homeomorph_sphere_bigon (i : Fin 4) :
    Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
        (torus.model qS unitCircle) (pt (corner i)) (pt (-corner i)) (sphereClass i) ≃ₜ Unit) := by
  have h : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
      (torus.model qS unitCircle) (pt (corner i)) (pt (-corner i)) (sphereClass i) =
      {{v | IsTranslate (bigon i) v}} := unparametrizedModuli_bigon (isWhitneyDisk_bigon i)
  have := (Set.subsingleton_singleton (a := {v | IsTranslate (bigon i) v})).coe_sort
  rw [← h] at this
  have : Subsingleton (UnparametrizedModuliSpace 𝓘(ℝ, Fin 1 → ℂ) sphereJ
      (torus.model qS realCircle) (torus.model qS unitCircle) (pt (corner i)) (pt (-corner i))
      (sphereClass i)) := this
  have hne : UnparametrizedModuliSpace 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
      (torus.model qS unitCircle) (pt (corner i)) (pt (-corner i)) (sphereClass i) :=
    ⟨_, h.symm.subset (Set.mem_singleton _)⟩
  have := uniqueOfSubsingleton hne
  exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

end Sphere

section Plane

open Complex

/-- Multiplication by `i` on every tangent space of the plane. -/
noncomputable abbrev planeStructure :
    ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- The class of the constant disk at `0`, both subsets being the whole plane. -/
noncomputable abbrev planeClass : WhitneyClass (univ : Set ℂ) univ (0 : ℂ) 0 :=
  Quot.mk _ ⟨ContinuousMap.const _ 0, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => mem_univ _,
    fun _ _ _ => mem_univ _⟩

/-- The unparametrised holomorphic disks of the plane from `0` to `0`. -/
abbrev planeSpace : Type :=
  UnparametrizedModuliSpace 𝓘(ℝ, ℂ) planeStructure univ univ 0 0 planeClass

/-- A continuous map of the closed disk that vanishes at `±i` and is holomorphic inside is a
holomorphic disk of the class. -/
theorem mem_planeModuli {f : ℂ → ℂ} (hd : Differentiable ℂ f) (h1 : f (-I) = 0) (h2 : f I = 0) :
    (⟨fun z => f z, hd.continuous.comp continuous_subtype_val⟩ : C(closedBall (0 : ℂ) 1, ℂ)) ∈
      moduliSpace 𝓘(ℝ, ℂ) planeStructure univ univ 0 0 planeClass := by
  refine ⟨isAlmostComplexPath_mulStructure (c := I) I_mul_I,
    ⟨fun z hz => by simp [hz, h1], fun z hz => by simp [hz, h2], fun _ _ _ => mem_univ _,
      fun _ _ _ => mem_univ _⟩,
    (subsingleton_whitneyClass_of_convex convex_univ convex_univ 0 0).elim _ _, ?_⟩
  refine (isHolomorphicDisk_mulStructure_I_iff _).2 ?_
  refine hd.differentiableOn.congr fun z hz => ?_
  rw [diskExtension_of_mem _ (ball_subset_closedBall hz)]
  rfl

/-- The disk `z ↦ a (z² + 1)`. -/
noncomputable def member (a : ℝ) : moduliSpace 𝓘(ℝ, ℂ) planeStructure univ univ 0 0 planeClass :=
  ⟨_, mem_planeModuli (f := fun z => (a : ℂ) * (z ^ 2 + 1)) (by fun_prop) (by simp) (by simp)⟩

/-- The orbit of the disk `z ↦ a (z² + 1)`. -/
noncomputable def orbit (a : ℝ) : planeSpace :=
  UnparametrizedModuliSpace.mk _ _ _ _ _ _ _ (member a)

/-- Example. The orbits of the family depend continuously on the parameter. -/
theorem continuous_orbit : Continuous orbit := by
  refine continuous_coinduced_rng.comp (Continuous.subtype_mk ?_ _)
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => (p.1 : ℂ) * ((p.2 : ℂ) ^ 2 + 1) by
      fun_prop)

/-- A translate has the same supremum norm. -/
theorem norm_eq_of_isTranslate {u v : C(closedBall (0 : ℂ) 1, ℂ)} (h : IsTranslate u v) :
    ‖v‖ = ‖u‖ := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 h
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => u.norm_coe_le_norm _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => ?_
    have := (u.comp (diskTranslation c hc)).norm_coe_le_norm
      (diskTranslation (-c) (by rwa [abs_neg]) z)
    rwa [ContinuousMap.comp_apply, diskTranslation_neg_comp] at this

/-- The supremum norm of the disks of an orbit. -/
noncomputable def size (O : planeSpace) : ℝ :=
  ‖(surjective_and_continuous_mk.1 O).choose.1‖

/-- The size of the orbit of a disk is the supremum norm of the disk. -/
theorem size_mk (u : moduliSpace 𝓘(ℝ, ℂ) planeStructure univ univ 0 0 planeClass) :
    size (UnparametrizedModuliSpace.mk _ _ _ _ _ _ _ u) = ‖u.1‖ :=
  norm_eq_of_isTranslate (isTranslate_symm ((mk_eq_mk_iff _ _).1
    (surjective_and_continuous_mk.1 (UnparametrizedModuliSpace.mk _ _ _ _ _ _ _ u)).choose_spec))

/-- Property. The supremum norm is a continuous function on the space. -/
theorem continuous_size : Continuous size :=
  continuous_coinduced_dom.2
    ((continuous_norm.comp continuous_subtype_val).congr fun u => (size_mk u).symm)

/-- The size in the family. -/
theorem size_orbit (a : ℝ) : size (orbit a) = |a| * ‖(member 1).1‖ := by
  have : (member a).1 = (a : ℂ) • (member 1).1 := by
    ext z
    simp [member]
    ring
  rw [orbit, size_mk, this, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- The family is not zero. -/
theorem norm_member_one_pos : 0 < ‖(member 1).1‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := congrArg (fun f : C(closedBall (0 : ℂ) 1, ℂ) =>
    f ⟨0, mem_closedBall_self zero_le_one⟩) h
  simp [member] at this

/-- Example. Different non-negative parameters give different points of the space. -/
theorem injOn_orbit : InjOn orbit (Ici 0) := fun a ha b hb h => by
  have := congrArg size h
  rw [size_orbit, size_orbit, abs_of_nonneg ha, abs_of_nonneg hb] at this
  exact mul_right_cancel₀ norm_member_one_pos.ne' this

/-- Value. The space of these disks is not discrete. -/
theorem not_discreteTopology : ¬ DiscreteTopology planeSpace := by
  intro h
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) continuous_orbit
    (x := 0) (y := 1)
  exact zero_ne_one (injOn_orbit (by simp) (by simp) this)

/-- Property. Orbits with different parameters are separated by open sets. -/
theorem exists_isOpen_separating {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    ∃ U : Set planeSpace, IsOpen U ∧ orbit a ∈ U ∧ orbit b ∉ U :=
  ⟨size ⁻¹' {size (orbit b)}ᶜ, isOpen_compl_singleton.preimage continuous_size,
    fun h => by
      rw [mem_singleton_iff, size_orbit, size_orbit, abs_of_nonneg ha, abs_of_nonneg hb] at h
      exact hab (mul_right_cancel₀ norm_member_one_pos.ne' h),
    fun h => h rfl⟩

/-- The disk `z ↦ (z² + 1) (((1 + z) / 2)ⁿ - ((1 + z) / 2)^(3n))`, a peak near `1`. -/
noncomputable def peak (n : ℕ) : moduliSpace 𝓘(ℝ, ℂ) planeStructure univ univ 0 0 planeClass :=
  ⟨_, mem_planeModuli (f := fun z => (z ^ 2 + 1) * (((1 + z) / 2) ^ n - ((1 + z) / 2) ^ (3 * n)))
    (by fun_prop) (by simp) (by simp)⟩

/-- Example. The peaks tend to zero at every point of the closed disk. -/
theorem tendsto_peak_apply (z : closedBall (0 : ℂ) 1) :
    Tendsto (fun n => (peak n).1 z) atTop (𝓝 0) := by
  by_cases hz : (z : ℂ) = 1
  · simp [peak, hz]
  have hlt : ‖(1 + (z : ℂ)) / 2‖ < 1 := by
    have h1 := mem_closedBall_zero_iff.1 z.2
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_lt_one two_pos]
    refine lt_of_le_of_ne ((norm_add_le _ _).trans (by simp; linarith)) fun h => ?_
    have hn : ‖(z : ℂ)‖ = 1 := by
      have := norm_add_le (1 : ℂ) z
      simp only [norm_one] at this
      linarith
    have hray : SameRay ℝ (1 : ℂ) z :=
      sameRay_iff_norm_add.2 (by rw [h, norm_one, hn]; norm_num)
    exact hz (by simpa [hn] using sameRay_iff_norm_smul_eq.1 hray)
  have h3 : Tendsto (fun n : ℕ => ((1 + (z : ℂ)) / 2) ^ (3 * n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).comp
      (tendsto_id.const_mul_atTop' (by norm_num))
  simpa [peak] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).sub h3).const_mul ((z : ℂ) ^ 2 + 1)

/-- Value. Uniform convergence, not pointwise: the orbits of the peaks do not converge to the
orbit of the constant disk. -/
theorem not_tendsto_mk_peak :
    ¬ Tendsto (fun n => UnparametrizedModuliSpace.mk _ _ _ _ _ _ _ (peak n)) atTop
      (𝓝 (orbit 0)) := by
  intro h
  have h0 := (continuous_size.tendsto _).comp h
  rw [size_orbit, abs_zero, zero_mul] at h0
  have hev := (h0.eventually (eventually_lt_nhds (show (0 : ℝ) < 3 / 8 by norm_num))).and
    (eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := hev.exists
  rw [Function.comp_apply, size_mk] at hn
  set r : ℝ := (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hrn : r ^ n = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hmem : ((2 * r - 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := (peak n).1.norm_coe_le_norm ⟨_, hmem⟩
  have hval : (peak n).1 ⟨_, hmem⟩ = ((((2 * r - 1) ^ 2 + 1) * (3 / 8) : ℝ) : ℂ) := by
    have e : (1 + ((2 * r - 1 : ℝ) : ℂ)) / 2 = (r : ℂ) := by push_cast; ring
    simp only [peak, ContinuousMap.coe_mk, e, ← Complex.ofReal_pow, pow_mul', hrn]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at key
  nlinarith [sq_nonneg (2 * r - 1)]

end Plane

end ModuliTopologySanity

end FloerAnalysis
