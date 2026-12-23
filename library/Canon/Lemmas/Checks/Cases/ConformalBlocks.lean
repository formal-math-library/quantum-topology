/-
The 3-sphere cut along a torus, with a meridian, its disc and a core circle.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.TorusMeridianPants
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.TrivalentGraph
import Canon.Topology.DeformationRetract

/-!
# A setting for conformal blocks

The theorem on conformal blocks bases (`WRT.exists_conformalBlocksBasis`) takes a Heegaard splitting
of the 3-sphere, a pants decomposition of its surface by curves that bound discs in the first
handlebody, and a trivalent graph dual to the discs onto which the handlebody retracts.  All its
hypotheses hold at once in genus one: the surface is the torus of the points with two coordinates of
equal modulus, the handlebody is a solid torus `D² × S¹`, with one disc `D² × {1}` and one closed
edge `{0} × S¹`.

## Main statements

* `Checks.ConformalBlocks.exists_splitting`: the splitting, on the flat torus;
* `Checks.ConformalBlocks.exists_case`: the curve, the disc and the graph.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ConformalBlocks

open Surface Manifold WRT

/-- The flat torus is the product of two circles, the second coordinate written first. -/
def toTorus : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle :=
  FlatTorus.circleProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)

/-- The two-sided collar of the round torus in the 3-sphere. -/
def bicollar (q : FlatTorus 2 × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Clifford.bicollar (toTorus q.1, q.2)

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bicollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ bicollar := fun q =>
  IsLocalDiffeomorphAt.comp (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (toTorus.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q)
    (Clifford.isLocalDiffeomorph_bicollar _)

/-- The collar is injective. -/
theorem injective_bicollar : Function.Injective bicollar := fun p q h => by
  have h1 := Prod.ext_iff.1 (Clifford.injective_bicollar h)
  exact Prod.ext (toTorus.injective h1.1) h1.2

/-- One of the two orientations of the 3-sphere makes the collar preserve orientation. -/
theorem exists_preserves_bicollar (oT : Manifold.Orientation (𝓡 2) (FlatTorus 2)) :
    ∃ oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Skein.thickenedOrientation oT).Preserves oN bicollar := by
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 bicollar :=
    isLocalDiffeomorph_bicollar.contMDiff.of_le (by norm_num)
  have hf' : ∀ x, Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) bicollar x) :=
    fun x => (isLocalDiffeomorph_bicollar.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have := Circle.connectedSpace
  have := toTorus.symm.surjective.connectedSpace toTorus.symm.continuous
  rcases Manifold.Orientation.eq_or_eq_neg (Skein.thickenedOrientation oT)
    ((Manifold.sphereOrientation 3).comap bicollar hf hf') with h | h
  · exact ⟨_, (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h⟩
  · exact ⟨-Manifold.sphereOrientation 3, (Manifold.Orientation.preserves_iff_eq_comap hf hf').2
      (h.trans (Manifold.Orientation.comap_neg ..).symm)⟩

/-- The second coordinate of the point `(z, v)` of the solid torus has the squared modulus
`‖z‖ ^ 2 / 2`. -/
theorem normSq₂_cliffordOuter (x : closedBall (0 : ℂ) 1 × Circle) :
    Clifford.normSq₂ (Complex.cliffordOuter x) = ‖(x.1 : ℂ)‖ ^ 2 / 2 := by
  rw [Complex.cliffordOuter, Clifford.normSq₂_spherePair, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]

/-- The solid torus is the first handlebody. -/
theorem range_cliffordOuter : range Complex.cliffordOuter =
    (Clifford.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ h
    have h1 := (Clifford.mem_upper_iff _).1 h
    rw [normSq₂_cliffordOuter] at h1
    linarith [Complex.norm_sq_le_one_of_mem_closedBall y.1]
  · intro h
    by_contra hx
    obtain ⟨y, rfl⟩ := (Complex.range_cliffordInner_union.symm ▸ mem_univ x :
      x ∈ range Complex.cliffordInner ∪ range Complex.cliffordOuter).resolve_right hx
    have hy : ‖(y.1 : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 y.1.2).lt_of_ne fun h1 =>
      hx (Complex.range_cliffordInner_inter.symm.subset ⟨y, h1, rfl⟩).2
    refine h ((Clifford.mem_upper_iff _).2 ?_)
    rw [Complex.cliffordInner, Clifford.normSq₂_spherePair, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.cliffordRadius_sq]
    nlinarith [norm_nonneg (y.1 : ℂ)]

/-- The solid torus as a homeomorphism onto the first handlebody. -/
def handlebodyHomeomorph : closedBall (0 : ℂ) 1 × Circle ≃ₜ
    ((Clifford.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _) :=
  Complex.isClosedEmbedding_cliffordOuter.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_cliffordOuter)

/-- Its values are those of the parametrisation. -/
theorem coe_handlebodyHomeomorph (x : closedBall (0 : ℂ) 1 × Circle) :
    (handlebodyHomeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Complex.cliffordOuter x :=
  rfl

/-- The meridian disc `D² × {1}`. -/
def disc : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Complex.cliffordOuter '' {x | x.2 = 1}

/-- The core circle `{0} × S¹`. -/
def core : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Complex.cliffordOuter '' {x | (x.1 : ℂ) = 0}

/-- The meridian `{1} × S¹`, in the coordinates of `toTorus`. -/
def curve : Set (FlatTorus 2) := {p | (toTorus p).1 = 1}

/-- The disc is properly embedded in the first handlebody. -/
theorem isProperDisc_disc : Manifold3.IsProperDisc
    (X := ((Clifford.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
    (Subtype.val ⁻¹' disc) := by
  refine ⟨fun z => handlebodyHomeomorph (z, 1),
    handlebodyHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft 1), ?_, ?_⟩
  · ext x
    obtain ⟨x, rfl⟩ := handlebodyHomeomorph.surjective x
    rw [mem_preimage, coe_handlebodyHomeomorph, disc,
      Complex.cliffordOuter_injective.mem_set_image]
    exact ⟨fun ⟨z, hz⟩ => (congrArg Prod.snd (handlebodyHomeomorph.injective hz)).symm,
      fun h => ⟨x.1, congrArg handlebodyHomeomorph (Prod.ext rfl h.symm)⟩⟩
  · have h := TopManifold.preimage_boundary (n := 3) handlebodyHomeomorph
    rw [TopManifold.boundary_solidTorus] at h
    exact congrArg (fun S => (fun z : closedBall (0 : ℂ) 1 => (z, (1 : Circle))) ⁻¹' S) h

/-- The core is a simple closed curve. -/
theorem isSimpleClosedCurve_core : IsSimpleClosedCurve core := by
  refine ⟨fun v => Complex.cliffordOuter (⟨0, by simp⟩, v),
    Complex.isClosedEmbedding_cliffordOuter.isEmbedding.comp (isEmbedding_prodMkRight _), ?_⟩
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨z, v⟩, h, rfl⟩
    exact ⟨v, congrArg Complex.cliffordOuter (Prod.ext (Subtype.ext (Eq.symm h)) rfl)⟩

/-- The core meets the disc in one point. -/
theorem existsUnique_mem_core_inter_disc : ∃! x, x ∈ core ∩ disc := by
  refine ⟨Complex.cliffordOuter (⟨0, by simp⟩, 1), ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, h⟩
  rw [disc, Complex.cliffordOuter_injective.mem_set_image] at h
  exact congrArg Complex.cliffordOuter (Prod.ext (Subtype.ext hx) h)

/-- The first handlebody retracts by deformation onto the core. -/
theorem isDeformationRetract_core : Topology.IsDeformationRetract
    (X := ((Clifford.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
    (Subtype.val ⁻¹' core) := by
  let e := handlebodyHomeomorph
  let H : unitInterval × (closedBall (0 : ℂ) 1 × Circle) → closedBall (0 : ℂ) 1 × Circle :=
    fun p => (⟨(1 - (p.1 : ℝ)) • (p.2.1 : ℂ), (convex_closedBall _ _).starConvex
      (mem_closedBall_self zero_le_one) |>.smul_mem p.2.1.2 (by simpa using p.1.2.2)
        (by simpa using p.1.2.1)⟩, p.2.2)
  have hH : Continuous H := by fun_prop
  refine ⟨⟨fun x => e (H (1, e.symm x)), by fun_prop⟩, fun x => ?_,
    ⟨{ toFun := fun p => e (H (p.1, e.symm p.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun x => ?_
       map_one_left := fun x => rfl
       prop' := fun t x hx => ?_ }⟩⟩
  · exact ⟨H (1, e.symm x), show (1 - (1 : ℝ)) • ((e.symm x).1 : ℂ) = 0 by simp, rfl⟩
  · simp [H]
  · obtain ⟨y, hy, hyx⟩ := hx
    obtain rfl : e y = x := Subtype.ext hyx
    have hy0 : (y.1 : ℂ) = 0 := hy
    exact congrArg e ((congrArg (fun z => H (t, z)) (e.symm_apply_apply y)).trans
      (Prod.ext (Subtype.ext (by simp [H, hy0])) rfl))

/-- On the Heegaard surface the collar is the boundary of the solid torus. -/
theorem bicollar_zero (p : FlatTorus 2) : bicollar (p, 0) =
    Complex.cliffordOuter (⟨(toTorus p).2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
      (toTorus p).1) := by
  have h : Clifford.weight 0 = 1 / 2 := by simp [Clifford.weight]
  refine (Complex.spherePair_eq_iff (h := Clifford.bicollar_aux (toTorus p, 0))).2 ⟨?_, ?_⟩
  · simp only [h, Complex.cliffordRadius, Circle.norm_coe, one_pow]
  · simp [h, div_eq_inv_mul]

/-- The disc meets the Heegaard surface in the meridian. -/
theorem disc_inter : disc ∩
    ((Clifford.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪ Clifford.upper)ᶜ =
      (fun p => bicollar (p, 0)) '' curve := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, v⟩, rfl : v = 1, rfl⟩, h⟩
    have hz : ‖(z : ℂ)‖ = 1 := by
      have h1 : ¬ _ := fun h1 => h (.inl ((Clifford.mem_lower_iff _).2 h1))
      rw [normSq₂_cliffordOuter] at h1
      have := Complex.norm_sq_le_one_of_mem_closedBall z
      nlinarith [norm_nonneg (z : ℂ)]
    refine ⟨toTorus.symm (1, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩), ?_, ?_⟩
    · simp [curve]
    · simp [bicollar_zero]
  · rintro ⟨p, hp, rfl⟩
    have hp1 : (toTorus p).1 = 1 := hp
    refine ⟨⟨_, hp1, (bicollar_zero p).symm⟩, ?_⟩
    rintro (h | h)
    · exact lt_irrefl _ ((Clifford.bicollar_mem_lower_iff _).1 h)
    · exact lt_irrefl _ ((Clifford.bicollar_mem_upper_iff _).1 h)

/-- The meridian is a pants decomposition of the torus. -/
theorem isPantsDecomposition_curve : IsPantsDecomposition {curve} := by
  classical
  let e := FlatTorus.circleProd.toHomeomorph.symm
  have he : e '' {x | x.2 = 1} = curve := by
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  obtain ⟨-, ⟨hc, -⟩, hmax⟩ := isPantsDecomposition_finset_meridian
  rw [Finset.coe_singleton] at hc hmax
  refine ⟨⟨1, flatTorusClosedOriented.isOfType⟩, ⟨?_, pairwise_singleton _ _⟩,
    fun Q hQ hcQ d hd => ?_⟩
  · rintro _ rfl
    rw [← he, isSimpleClosedCurve_image_homeomorph, isContractibleCurve_image_homeomorph]
    exact hc _ rfl
  · have h1 := hmax (y := {c | e '' c ∈ Q}) ⟨fun c hc => ?_, fun a ha b hb hab => ?_⟩
      (singleton_subset_iff.2 (show e '' _ ∈ Q from he ▸ hcQ rfl))
      (show e '' (e.symm '' d) ∈ Q by simpa [image_image] using hd)
    · exact (Eq.trans (by simp [image_image]) (congrArg (fun c => e '' c) h1)).trans he
    · have h2 := hQ.1 _ hc
      rwa [isSimpleClosedCurve_image_homeomorph, isContractibleCurve_image_homeomorph] at h2
    · have h2 : _ ∧ _ := hQ.2 ha hb fun h => hab (e.injective.image_injective h)
      rwa [disjoint_image_iff e.injective, CurveSystem.ambientIsotopic_image_homeomorph_iff] at h2

/-- The vertical band over the meridian is a framed link. -/
theorem exists_framedLink_curve : ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (FlatTorus 2 × ℝ),
    (L : Set (FlatTorus 2 × ℝ)) = curve ×ˢ Icc (-1) 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let γ : ℝ → FlatTorus 2 := fun t => FlatTorus.proj (t • v)
  have hl : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => t • v :=
    (contDiff_id.smul contDiff_const).contMDiff
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := (FlatTorus.contMDiff_proj ∞).comp hl
  have hd (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0 := fun h => by
    have h1 := ((hasDerivAt_id t).smul_const v).hasFDerivAt.hasMFDerivAt
    have h2 := ((FlatTorus.contMDiff_proj 1).mdifferentiable one_ne_zero (t • v)).hasMFDerivAt
    have h3 := (h2.comp t h1).mfderiv.symm.trans h
    rw [FlatTorus.mfderiv_proj] at h3
    have h4 : (1 : ℝ) • v = 0 := (one_smul ℝ _).symm.trans (congrArg (fun L => L (1 : ℝ)) h3)
    simp [v] at h4
  obtain ⟨k, β, hβ, h⟩ := Skein.exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2) (n := 1)
    (γ := fun _ => γ) (a := fun _ => -1) (b := fun _ => 1) (fun _ => by norm_num) (fun _ => hγ)
    (fun _ t => by
      simp only [γ, add_smul, one_smul]
      exact FlatTorus.proj_add_single_one _ _) (fun _ => hd)
    (fun _ t t' h => by
      obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
      exact ⟨n, by simp [v] at hn; linarith⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ t => BoundarylessManifold.isInteriorPoint (x := γ t))
  refine ⟨⟨_, k, β, hβ, rfl⟩, h.symm.trans ?_⟩
  have hr : range γ = curve := by
    have h1 (x : EuclideanSpace ℝ (Fin 2)) : FlatTorus.proj x ∈ curve ↔ ∃ n : ℤ, x 1 = n := by
      have h2 : (toTorus (FlatTorus.proj x)).1 = Circle.exp (2 * Real.pi * x 1) :=
        congrArg Prod.snd (FlatTorus.circleProd_proj x)
      rw [curve, mem_ofPred_eq, h2, Circle.exp_eq_one]
      exact exists_congr fun n => by rw [mul_comm, mul_left_inj' Real.two_pi_pos.ne']
    ext p
    obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective p
    rw [h1]
    refine ⟨fun ⟨t, ht⟩ => by simpa [v] using FlatTorus.proj_eq_proj_iff.1 ht 1, fun ⟨n, hn⟩ =>
      ⟨x 0, FlatTorus.proj_eq_proj_iff.2 fun i => ?_⟩⟩
    fin_cases i
    · exact ⟨0, by simp [v]⟩
    · exact ⟨n, by simp [v, hn]⟩
  simp [hr, iUnion_const]

/-- The 3-sphere cut along the round torus. -/
theorem exists_splitting : ∃ s : HeegaardSplitting flatTorusClosedOriented.orientation 1,
    s.lower = Clifford.lower ∧ s.upper = Clifford.upper ∧ s.bicollar = bicollar := by
  obtain ⟨oN, h⟩ := exists_preserves_bicollar flatTorusClosedOriented.orientation
  refine ⟨.ofIsHeegaardSplitting oN Clifford.lower Clifford.upper bicollar
    Clifford.isHeegaardSplitting isLocalDiffeomorph_bicollar injective_bicollar h ?_
    (fun p t ht => (Clifford.bicollar_mem_lower_iff _).2 ht)
    (fun p t ht => (Clifford.bicollar_mem_upper_iff _).2 ht), rfl, rfl, rfl⟩
  rw [← Clifford.image_bicollar_zero]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(toTorus q.1, q.2), hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(toTorus.symm q.1, q.2), hq, by simp [bicollar]⟩

/-- **A setting for conformal blocks.**  For the 3-sphere cut along the round torus, the meridian,
its disc and the core circle meet all the conditions of `WRT.exists_conformalBlocksBasis`. -/
theorem exists_case : ∃ (s : HeegaardSplitting flatTorusClosedOriented.orientation 1)
    (γ : Unit → Set (FlatTorus 2)) (D edge : Unit → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    Function.Injective γ ∧ IsPantsDecomposition (range γ) ∧
    (∀ e, ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (FlatTorus 2 × ℝ),
      (L : Set (FlatTorus 2 × ℝ)) = γ e ×ˢ Icc (-1) 1) ∧
    (∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e)) ∧
    (∀ e, D e ⊆ (s.upper : Set _)ᶜ) ∧
    (∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ = (fun p => s.bicollar (p, 0)) '' γ e) ∧
    Manifold3.IsTrivalentGraph (V := Empty) Empty.elim Empty.elim edge ∧
    (∀ e, edge e ⊆ (s.upper : Set _)ᶜ) ∧
    Topology.IsDeformationRetract
      (X := ((s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' ⋃ e, edge e) ∧
    (∀ e e', e ≠ e' → Disjoint (edge e) (D e')) ∧
    ∀ e, ∃! x, x ∈ edge e ∩ D e := by
  obtain ⟨s, hl, hu, hb⟩ := exists_splitting
  refine ⟨s, fun _ => curve, fun _ => disc, fun _ => core, Function.injective_of_subsingleton _,
    ?_, fun _ => exists_framedLink_curve, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    ⟨Function.injective_of_subsingleton _, fun v => v.elim, fun e e' h => absurd rfl h,
      fun _ => .inl ⟨fun v => v.elim, isSimpleClosedCurve_core⟩⟩,
    fun _ => ?_, ?_, fun e e' h => absurd rfl h, fun _ => existsUnique_mem_core_inter_disc⟩
  · rw [range_const]
    exact isPantsDecomposition_curve
  · rw [hu]
    exact isProperDisc_disc
  · rw [hu, ← range_cliffordOuter]
    exact image_subset_range ..
  · rw [hl, hu, hb]
    exact disc_inter
  · rw [hu, ← range_cliffordOuter]
    exact image_subset_range ..
  · rw [hu, iUnion_const]
    exact isDeformationRetract_core

end Checks.ConformalBlocks
