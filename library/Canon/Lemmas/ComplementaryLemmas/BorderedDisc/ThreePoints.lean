import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.ConformalDisc
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Marked
import Canon.Lemmas.JacobiGroup.CircleOrder
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Discs with three marked boundary points

A stable surface with one boundary circle, three marked points on it and genus zero is conformally
the closed disc.  Automorphisms of the disc move three boundary points to any others in the same
cyclic order, and every automorphism keeps the cyclic order.  So there are exactly two such surfaces
up to isomorphism.

## Main definitions

* `ComplementaryLemmas.BorderedDisc.IsCounterclockwise`: the cyclic order of three points of the circle.
* `ComplementaryLemmas.BorderedDisc.threePoints`: the disc with three marked points in the moduli space.

## Main results

* `ComplementaryLemmas.BorderedDisc.exists_iso_marked`: a conformal disc is a disc with marked points.
* `ComplementaryLemmas.BorderedDisc.threePoints_eq_iff`: only the cyclic order of the points matters.
* `ComplementaryLemmas.BorderedDisc.card_moduli`: the moduli space has two points.
-/

open Set Metric Topology
open scoped Manifold Real
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {r : ℕ}

/-- A surface with one hole and no nodes that is conformally a disc is a disc with marked points. -/
theorem exists_iso_marked {S : MarkedBorderedSurface 0 1 r 0} (hn : S.nodes = 0) (hh : S.holes = 1)
    {Φ : S.carrier → OnePoint ℂ} {Ψ : OnePoint ℂ → S.carrier}
    (hb : BijOn Φ S.coords.surface DiscSurface.coords.surface)
    (hinv : InvOn Ψ Φ S.coords.surface DiscSurface.coords.surface)
    (hΦ : ContinuousOn Φ S.coords.surface) (hΨ : ContinuousOn Ψ DiscSurface.coords.surface)
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.coords.surface)) :
    ∃ (m : Fin r → Circle) (hm : Function.Injective m), S.Iso (marked m hm) ∧ ∀ i,
      Φ (S.coords.boundaryParam (S.boundaryMark i).1 (S.boundaryMark i).2) =
        ((m i : ℂ) : OnePoint ℂ) := by
  have hbi := bijOn_interior hb hinv hΦ hΨ
  have hφ (i ζ) : ∃ ξ : Circle, Φ (S.coords.boundaryParam i ζ) = ((ξ : ℂ) : OnePoint ℂ) := by
    have hx := boundaryParam_mem_surface S.coords i ζ
    obtain ⟨j, ξ, h⟩ := exists_boundaryParam_eq DiscSurface.coords (hb.mapsTo hx) fun h => by
      obtain ⟨y, hy, hyx⟩ := hbi.surjOn h
      rw [hb.injOn (interior_subset hy) hx hyx] at hy
      exact boundaryParam_notMem_interior _ _ _ hy
    exact ⟨ξ, h.symm.trans (DiscSurface.boundaryParam_eq j ξ)⟩
  choose φ hφ using hφ
  have hφc (i) : Continuous (φ i) := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.comp
      (IsEmbedding.subtypeVal (p := (· ∈ Submonoid.unitSphere ℂ)))).continuous_iff.2 ?_
    exact (hΦ.comp_continuous (continuous_boundaryParam S.coords i)
      fun ζ => boundaryParam_mem_surface _ _ _).congr (hφ i)
  have hφi {i j ζ ξ} (h : φ i ζ = φ j ξ) : i = j ∧ ζ = ξ :=
    eq_of_boundaryParam_eq S.coords (hb.injOn (boundaryParam_mem_surface _ i ζ)
      (boundaryParam_mem_surface _ j ξ) (by rw [hφ, hφ, h]))
  have : Subsingleton (Fin S.holes) := by
    rw [hh]
    infer_instance
  have hφb (i) : Function.Bijective (φ i) := by
    refine ⟨fun ζ ξ h => (hφi h).2, fun ξ => ?_⟩
    obtain ⟨x, hx, hxξ⟩ := hb.surjOn (boundaryParam_mem_surface DiscSurface.coords 0 ξ)
    obtain ⟨j, ζ, rfl⟩ := exists_boundaryParam_eq S.coords hx fun h =>
      boundaryParam_notMem_interior _ _ _ (hxξ ▸ hbi.mapsTo h)
    rw [hφ, DiscSurface.boundaryParam_eq, OnePoint.coe_eq_coe] at hxξ
    exact ⟨ζ, Subsingleton.elim j i ▸ Circle.ext hxξ⟩
  let ψ (i) : Circle ≃ₜ Circle :=
    (isHomeomorph_iff_continuous_bijective.2 ⟨hφc i, hφb i⟩).homeomorph
  refine ⟨fun i => φ _ (S.boundaryMark i).2, fun i j h => ?_, ⟨Φ, Ψ, finCongr hh, ψ, finCongr hn,
    hb, hinv, hΦ, hΨ, hd, fun i ζ => ?_, fun k => (finCongr hn k).elim0, fun i => ?_,
    fun i => i.elim0⟩, fun i => hφ _ _⟩
  · exact Sum.inl_injective (S.injective_special (Prod.ext (hφi h).1 (hφi h).2))
  · exact (hφ i ζ).trans (DiscSurface.boundaryParam_eq _ _).symm
  · exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl

/-- An automorphism of the disc that takes marked points to marked points. -/
theorem iso_marked {m m' : Fin r → Circle} (hm : Function.Injective m)
    (hm' : Function.Injective m') {f g : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hfm : MapsTo f (closedBall 0 1) (closedBall 0 1))
    (hgm : MapsTo g (closedBall 0 1) (closedBall 0 1))
    (hinv : InvOn g f (closedBall 0 1) (closedBall 0 1)) (h : ∀ i, f (m i) = m' i) :
    (marked m hm).Iso (marked m' hm') := by
  have hinv' : InvOn (OnePoint.map g) (OnePoint.map f) DiscSurface.coords.surface
      DiscSurface.coords.surface := by
    rw [DiscSurface.surface_eq]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact congrArg _ (hinv.1 hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact congrArg _ (hinv.2 hz)
  have hmaps {k : ℂ → ℂ} (hk : MapsTo k (closedBall 0 1) (closedBall 0 1)) :
      MapsTo (OnePoint.map k) DiscSurface.coords.surface DiscSurface.coords.surface := by
    rw [DiscSurface.surface_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨k z, hk hz, rfl⟩
  obtain ⟨m'', hm'', hiso, hmi⟩ := exists_iso_marked (S := marked m hm) rfl rfl
    (hinv'.bijOn (hmaps hfm) (hmaps hgm)) hinv'
    (DiscSurface.surface_eq ▸ DiscSurface.continuousOn_map hf)
    (DiscSurface.surface_eq ▸ DiscSurface.continuousOn_map hg)
    (DiscSurface.interior_surface ▸ DiscSurface.mdifferentiableOn_map isOpen_ball hd)
  obtain rfl : m'' = m' := funext fun i => by
    have h1 := hmi i
    change OnePoint.map f (DiscSurface.coords.boundaryParam 0 (m i)) = _ at h1
    rw [DiscSurface.boundaryParam_eq, OnePoint.map_some, OnePoint.coe_eq_coe, h] at h1
    exact (Circle.ext h1).symm
  exact hiso

/-- The three points of the circle follow one another counterclockwise. -/
def IsCounterclockwise (m : Fin 3 → Circle) : Prop :=
  Circle.angleDiff (m 0) (m 1) < Circle.angleDiff (m 0) (m 2)

/-- Three different points follow one another counterclockwise in exactly one of the two orders. -/
theorem isCounterclockwise_swap {m : Fin 3 → Circle} (hm : Function.Injective m) :
    IsCounterclockwise (m ∘ Equiv.swap 1 2) ↔ ¬ IsCounterclockwise m := by
  change Circle.angleDiff (m 0) (m 2) < Circle.angleDiff (m 0) (m 1) ↔ _
  rw [IsCounterclockwise, not_lt, lt_iff_le_and_ne]
  refine and_iff_left fun h => absurd (hm ?_) (by decide : (2 : Fin 3) ≠ 1)
  rw [← Circle.exp_angleDiff_mul (x := m 0) (y := m 2), h, Circle.exp_angleDiff_mul]

/-- The points `-i`, `i`, `-1` of the circle. -/
def corner (i : Fin 3) : Circle :=
  Circle.exp (![-(π / 2), π / 2, π] i)

/-- They follow one another counterclockwise. -/
theorem isCounterclockwise_corner : IsCounterclockwise corner := by
  have := Real.pi_pos
  change Circle.angleDiff (Circle.exp (-(π / 2))) (Circle.exp (π / 2)) <
    Circle.angleDiff (Circle.exp (-(π / 2))) (Circle.exp π)
  rw [Circle.angleDiff_exp (by linarith) (by linarith),
    Circle.angleDiff_exp (by linarith) (by linarith)]
  linarith

/-- They are different. -/
theorem corner_injective : Function.Injective corner := fun i j h => by
  have := Real.pi_pos
  have hmem (i : Fin 3) : ![-(π / 2), π / 2, π] i ∈ Ico (-(π / 2)) (3 * π / 2) := by
    fin_cases i <;> constructor <;> simp <;> linarith
  have := Circle.exp_injOn_Ico (by linarith) (hmem i) (hmem j) h
  fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> linarith

/-- The points in the plane. -/
theorem coe_corner : (corner 0 : ℂ) = -Complex.I ∧ (corner 1 : ℂ) = Complex.I ∧
    (corner 2 : ℂ) = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Complex.ext ?_ ?_ <;>
    simp [corner]

/-- The disc with three marked points is determined by their cyclic order. -/
theorem iso_of_isCounterclockwise {m : Fin 3 → Circle} (hm : Function.Injective m)
    (σ : Equiv.Perm (Fin 3)) (h : IsCounterclockwise (m ∘ σ)) :
    (marked (corner ∘ σ.symm) (corner_injective.comp σ.symm.injective)).Iso (marked m hm) := by
  have hne : m (σ 0) ≠ m (σ 1) := fun h => absurd (σ.injective (hm h)) (by decide)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (m (σ 0))
  have hb (i : Fin 3) : Circle.exp (a + Circle.angleDiff (m (σ 0)) (m (σ i))) = m (σ i) := by
    rw [Circle.exp_add, ha, mul_comm, Circle.exp_angleDiff_mul]
  obtain ⟨f, g, hf, hg, hd, -, hfm, hgm, -, -, hgf, hfg, h0, h1, h2, -⟩ :=
    FloerAnalysis.exists_triangleAutomorphism
      (lt_add_of_pos_right a (Circle.angleDiff_pos hne)) (add_lt_add_right h a)
      (add_lt_add_right (Circle.angleDiff_lt_two_pi _ _) a)
  have hf' (j : Fin 3) : f (corner j) = m (σ j) := by
    fin_cases j
    exacts [(congrArg f coe_corner.1).trans (h0.trans (congrArg Subtype.val ha)),
      (congrArg f coe_corner.2.1).trans (h1.trans (congrArg Subtype.val (hb 1))),
      (congrArg f coe_corner.2.2).trans (h2.trans (congrArg Subtype.val (hb 2)))]
  exact iso_marked _ hm hf hg hd hfm hgm ⟨hgf, hfg⟩ fun i =>
    (hf' _).trans (by rw [σ.apply_symm_apply])

/-- A conformal map of the disc to itself keeps the cyclic order of boundary points. -/
theorem isCounterclockwise_comp {Φ : OnePoint ℂ → OnePoint ℂ}
    (hb : BijOn Φ DiscSurface.coords.surface DiscSurface.coords.surface)
    (hbi : BijOn Φ (interior DiscSurface.coords.surface) (interior DiscSurface.coords.surface))
    (hΦ : ContinuousOn Φ DiscSurface.coords.surface)
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior DiscSurface.coords.surface))
    {φ : Circle → Circle} (hφ : ∀ ζ : Circle, Φ (ζ : ℂ) = (φ ζ : ℂ)) :
    IsCounterclockwise (φ ∘ corner) := by
  have := Real.pi_pos
  rw [DiscSurface.surface_eq] at hb hΦ
  rw [DiscSurface.interior_surface] at hbi hd
  let h (z : ℂ) : ℂ := chartZero (Φ z)
  have hh {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : Φ z = (h z : OnePoint ℂ) := by
    obtain ⟨w, -, hw⟩ := hb.mapsTo (mem_image_of_mem _ hz)
    simp only [h]
    rw [← hw, chartZero_coe]
  have hcircle (ζ : Circle) : h ζ = φ ζ := by
    simp only [h]
    rw [hφ, chartZero_coe]
  have hchart := mdifferentiable_of_mem_atlas (I := 𝓘(ℂ)) chartZero_mem_atlas
  have hhd : DifferentiableOn ℂ h (ball 0 1) := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    refine hchart.1.comp (hd.comp (hchart.2.mono (subset_univ _)) fun z hz => ⟨z, hz, rfl⟩)
      fun z hz => ?_
    change Φ z ∈ chartZero.source
    rw [chartZero_source, hh (ball_subset_closedBall hz)]
    exact mem_range_self _
  have hhc : ContinuousOn h (closedBall 0 1) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_iff.2
      ((hΦ.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)).congr
        fun z hz => (hh hz).symm)
  have hhi : InjOn h (closedBall 0 1) := fun z hz w hw hzw => OnePoint.coe_injective
    (hb.injOn (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) (by rw [hh hz, hh hw, hzw]))
  have hhs : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [show h z = φ ⟨z, hz⟩ from hcircle ⟨z, hz⟩]
    exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hhb : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hbi.mapsTo (mem_image_of_mem _ hz)
    rw [hh (ball_subset_closedBall hz), OnePoint.coe_eq_coe] at hwz
    rwa [← hwz]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hhd
    (hhi.mono ball_subset_closedBall) h0
  have hL : HasFDerivAt h (deriv h 0 • ContinuousLinearMap.id ℝ ℂ) 0 :=
    ((hhd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).congr_fderiv (by ext v; simp [mul_comm])
  obtain ⟨ψ, hψ, hmono, hend⟩ := FloerAnalysis.exists_increasing_boundary hhc hhi hhs hhb
    (by simp) hL (by
      rw [HeegaardFloer.ModelDisk.clm_det_smul]
      simpa [ContinuousLinearMap.det] using hd0)
  have hexp {t : ℝ} (ht : t ∈ Icc (-(π / 2)) (3 * π / 2)) :
      φ (Circle.exp t) = Circle.exp (ψ t) :=
    Circle.ext ((hcircle _).symm.trans (hψ t ht).symm)
  have m0 : -(π / 2) ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨le_rfl, by linarith⟩
  have m1 : π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, by linarith⟩
  have m2 : π ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, by linarith⟩
  have l1 := hmono m0 m1 (by linarith)
  have l2 := hmono m1 m2 (by linarith)
  have l3 := hmono m2 (right_mem_Icc.2 (by linarith)) (by linarith)
  change Circle.angleDiff (φ (Circle.exp (-(π / 2)))) (φ (Circle.exp (π / 2))) <
    Circle.angleDiff (φ (Circle.exp (-(π / 2)))) (φ (Circle.exp π))
  rw [hexp m0, hexp m1, hexp m2, Circle.angleDiff_exp (by linarith) (by linarith),
    Circle.angleDiff_exp (by linarith) (by linarith)]
  linarith

/-- An isomorphism of discs keeps the cyclic order of the marked points. -/
theorem isCounterclockwise_of_iso {m : Fin 3 → Circle} (hm : Function.Injective m)
    (h : (marked corner corner_injective).Iso (marked m hm)) : IsCounterclockwise m := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, -, hmark, -⟩ := h
  have h := isCounterclockwise_comp hb (bijOn_interior hb hinv hΦ hΨ) hΦ hd
    (φ := ψ (0 : Fin 1)) fun ζ =>
      (congrArg Φ (DiscSurface.boundaryParam_eq 0 ζ).symm).trans
        ((hbd (0 : Fin 1) ζ).trans (DiscSurface.boundaryParam_eq _ _))
  convert h using 1
  exact funext fun i => congrArg Prod.snd (hmark i)

/-- A stable surface of type `(0, 1, 3, 0)` is a disc with three marked points. -/
theorem exists_iso_of_isStable {S : MarkedBorderedSurface 0 1 3 0} (hS : S.IsStable) :
    ∃ (m : Fin 3 → Circle) (hm : Function.Injective m), S.Iso (marked m hm) := by
  have := S.compactSpace
  obtain ⟨hn, hh, hX⟩ := eq_of_isStable_three hS
  obtain ⟨Φ, hb, hΦ, hd⟩ := exists_conformal hX hh S.coords
  have hK : IsCompact DiscSurface.coords.surface :=
    DiscSurface.surface_eq ▸ (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hinv : InvOn (Function.invFunOn Φ DiscSurface.coords.surface) Φ DiscSurface.coords.surface
      S.coords.surface := hb.invOn_invFunOn
  have hΨ := hb.image_eq ▸ Jordan.continuousOn_invFunOn hK hΦ hb.injOn
  have hbi := bijOn_interior hb hinv hΦ hΨ
  obtain ⟨m, hm, h, -⟩ := exists_iso_marked hn hh (hinv.symm.bijOn
    (mapsTo_of_invOn hb hinv) hb.mapsTo) hinv.symm hΨ hΦ
    (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior isOpen_interior hd
      hbi (hinv.mono interior_subset interior_subset) (hΨ.mono interior_subset))
  exact ⟨m, hm, h⟩

/-- The disc with three marked points as a point of the moduli space. -/
def threePoints (m : Fin 3 → Circle) (hm : Function.Injective m) :
    MarkedBorderedSurface.Moduli 0 1 3 0 :=
  Quot.mk _ ⟨marked m hm, isStable_marked_iff.2 le_rfl⟩

/-- Two triples of marked points on the disc give the same point of the moduli space if and only if
they have the same cyclic order. -/
theorem threePoints_eq_iff {m m' : Fin 3 → Circle} (hm : Function.Injective m)
    (hm' : Function.Injective m') :
    threePoints m hm = threePoints m' hm' ↔ (IsCounterclockwise m ↔ IsCounterclockwise m') := by
  have h1 {n : Fin 3 → Circle} (hn : Function.Injective n) (h : IsCounterclockwise n) :
      (marked corner corner_injective).Iso (marked n hn) := iso_of_isCounterclockwise hn 1 h
  have h2 {n : Fin 3 → Circle} (hn : Function.Injective n) (h : ¬ IsCounterclockwise n) :=
    iso_of_isCounterclockwise hn _ ((isCounterclockwise_swap hn).2 h)
  refine mk_eq_mk_iff.trans ⟨fun h => ⟨fun k =>
    isCounterclockwise_of_iso hm' (iso_trans (h1 hm k) h), fun k =>
    isCounterclockwise_of_iso hm (iso_trans (h1 hm' k) (iso_symm h))⟩, fun h => ?_⟩
  by_cases k : IsCounterclockwise m
  · exact iso_trans (iso_symm (h1 hm k)) (h1 hm' (h.1 k))
  · exact iso_trans (iso_symm (h2 hm k)) (h2 hm' (mt h.2 k))

/-- Every point of the moduli space is a disc with three marked points. -/
theorem exists_threePoints_eq (x : MarkedBorderedSurface.Moduli 0 1 3 0) :
    ∃ m hm, threePoints m hm = x := by
  obtain ⟨S⟩ := x
  obtain ⟨m, hm, h⟩ := exists_iso_of_isStable S.2
  exact ⟨m, hm, mk_eq_mk_iff.2 (iso_symm h)⟩

/-- **The moduli space of discs with three marked boundary points has exactly two points**, the two
cyclic orders. -/
theorem card_moduli : Nat.card (MarkedBorderedSurface.Moduli 0 1 3 0) = 2 := by
  have hs := corner_injective.comp (Equiv.swap (1 : Fin 3) 2).injective
  have hc := (isCounterclockwise_swap corner_injective).not.2 (not_not.2 isCounterclockwise_corner)
  refine Nat.card_eq_two_iff.2 ⟨threePoints corner corner_injective, threePoints _ hs, fun h =>
    hc (((threePoints_eq_iff _ _).1 h).1 isCounterclockwise_corner), eq_univ_of_forall fun x => ?_⟩
  obtain ⟨m, hm, rfl⟩ := exists_threePoints_eq x
  rw [mem_insert_iff, mem_singleton_iff, threePoints_eq_iff, threePoints_eq_iff]
  by_cases k : IsCounterclockwise m
  · exact .inl (iff_of_true k isCounterclockwise_corner)
  · exact .inr (iff_of_false k hc)

end ComplementaryLemmas.BorderedDisc
