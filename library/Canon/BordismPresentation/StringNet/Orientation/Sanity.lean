/-
Tests for oriented piecewise-linear surfaces and their discs.
-/
import Canon.BordismPresentation.StringNet.Orientation
import Canon.BordismPresentation.StringNet.Witnesses.Plane
import Canon.Lemmas.BordismPresentation.StringNet.Cells.SquareTorus
import Canon.Lemmas.BordismPresentation.StringNet.Planar.SphereCells
import Canon.Lemmas.PL.AffineGerm
import Canon.Lemmas.PL.MoebiusSign
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc

/-!
# Tests for `SurfaceOrientation` and `IsEmbeddedDisc`

The plane with the identity chart is oriented, and with it no atlas containing both the identity and
the conjugation is one. The standard square and its translates and dilates are discs of the plane;
the conjugated square, which reverses the orientation, and a constant map, which is not injective
and is positive at no point, are none; a disc of a part lies in that part. Every disc of every
surface is a topological embedding of the square with a closed image, and only its values on the
square matter. The sphere is oriented as the surface of the octahedron, and the torus of the plane
modulo integral translations is oriented with the sections of the quotient map as charts. Two
atlases that are compatible give the same discs, so only the oriented structure matters; the
opposite orientation of the plane has the conjugated square as a disc and the square as none.

A surface has an orientation exactly when it is an orientable piecewise-linear manifold in the sense
of `PL.IsOrientableB`; a connected one has at most two. The Möbius strip has none.
-/

namespace BordismPresentation.StringNet.OrientationSanity

open Set Filter Topology
open scoped Manifold Complex ComplexConjugate

/-- The square is a disc of the plane. -/
theorem isEmbeddedDisc_id : IsEmbeddedDisc planeOrientation univ (id : ℂ → ℂ) :=
  isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (mapsTo_univ _ _)

/-- The square translated and doubled is a disc of the plane. -/
theorem isEmbeddedDisc_two_mul_add (c : ℂ) :
    IsEmbeddedDisc planeOrientation univ (fun z : ℂ => (2 : ℝ) • z + c) := by
  refine isEmbeddedDisc_affine
    (((2 : ℝ) • LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap + AffineMap.const ℝ ℂ c) ?_ (mapsTo_univ _ _)
  have : (((2 : ℝ) • LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap + AffineMap.const ℝ ℂ c).linear =
      (2 : ℝ) • LinearMap.id := by ext; simp
  rw [this, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
  norm_num

/-- The conjugated square is no disc: it reverses the orientation. -/
theorem not_isEmbeddedDisc_conj : ¬ IsEmbeddedDisc planeOrientation univ (conj : ℂ → ℂ) := by
  intro h
  have hz : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hdet := det_pos_of_isPositiveAt (Complex.conjAe.toLinearMap.toAffineMap)
    (h.positive _ hz) (Eventually.of_forall fun _ => rfl)
  simp [Complex.det_conjAe] at hdet
  linarith

/-- A constant map is no disc: it is not injective. -/
theorem not_isEmbeddedDisc_const (c : ℂ) :
    ¬ IsEmbeddedDisc planeOrientation univ (fun _ => c) := by
  intro h
  have h0 : (0 : ℂ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 : (1 : ℂ) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨by simp, by simp⟩⟩
  exact zero_ne_one (h.injOn h0 h1 rfl)

/-- A disc lies in its part of the surface: the square is none of the plane without the origin. -/
theorem not_isEmbeddedDisc_id_compl : ¬ IsEmbeddedDisc planeOrientation {0}ᶜ (id : ℂ → ℂ) :=
  fun h => h.mapsTo ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ rfl

/-- Folding the square at the middle of its lower side, so that the two halves of that side fall
together, gives no disc, although it is injective and positive inside the square. -/
theorem not_isEmbeddedDisc_fold (σ : SurfaceOrientation ℂ) :
    ¬ IsEmbeddedDisc σ univ
      fun z => ⟨|z.re - 1 / 2| - z.im, max (-z.im) (min (z.re - 1 / 2) z.im)⟩ := by
  intro h
  have h0 : (0 : ℂ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 : (1 : ℂ) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨by simp, by simp⟩⟩
  exact zero_ne_one (h.injOn h0 h1 (by apply Complex.ext <;> norm_num))

/-- A shear that is piecewise linear only inside the square gives no disc. It moves the points over
`x` up by a convex function of `x` that is affine between the powers `s` of `1 / 2`, where it takes
the value `s ^ 2`, and they accumulate at the left side. -/
theorem not_isEmbeddedDisc_shear (σ : SurfaceOrientation ℂ) :
    ¬ IsEmbeddedDisc σ univ fun z => ⟨z.re,
      z.im + z.re ^ 2 - Metric.infDist z.re (range fun n : ℕ => (1 / 2 : ℝ) ^ n) ^ 2⟩ := by
  intro h
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ unitSquare := fun x hx => ⟨hx, le_rfl, zero_le_one⟩
  obtain ⟨u, hu, A, hA⟩ := (PL.isPLMap_model_iff.1 h.isPLMap).2 ⟨(0 : ℝ), hmem 0 (by simp)⟩
  have hpow : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  -- near the corner the map agrees at each power `s` with one of finitely many affine maps
  have hev : ∀ᶠ n : ℕ in atTop, ∃ a ∈ A, ((1 / 2 : ℝ) ^ n) ^ 2 = (a ((1 / 2 : ℝ) ^ n : ℝ)).im := by
    have ht : Tendsto (fun n : ℕ => (⟨((1 / 2 : ℝ) ^ n : ℝ), hmem _ (hpow n)⟩ : unitSquare)) atTop
        (𝓝 ⟨(0 : ℝ), hmem 0 (by simp)⟩) :=
      tendsto_subtype_rng.2 ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    filter_upwards [ht hu] with n hn
    obtain ⟨a, ha, h1⟩ := hA _ hn
    refine ⟨a, ha, Eq.trans ?_ (congrArg Complex.im h1)⟩
    change _ = 0 + ((1 / 2 : ℝ) ^ n) ^ 2 - Metric.infDist ((1 / 2 : ℝ) ^ n) (range _) ^ 2
    rw [Metric.infDist_zero_of_mem (mem_range_self n)]
    ring
  -- but a line meets the parabola in at most two points
  have hfin : ∀ a : ℂ →ᵃ[ℝ] ℂ,
      {n : ℕ | ((1 / 2 : ℝ) ^ n) ^ 2 = (a ((1 / 2 : ℝ) ^ n : ℝ)).im}.Finite := by
    intro a
    have ha : ∀ x : ℝ, (a x).im = x * ((a 1).im - (a 0).im) + (a 0).im := fun x => by
      simpa [AffineMap.lineMap_apply] using congrArg Complex.im (a.apply_lineMap 0 1 x)
    have hinj : Function.Injective fun n : ℕ => (1 / 2 : ℝ) ^ n :=
      pow_right_injective₀ (by norm_num) (by norm_num)
    refine Set.Finite.preimage (s := {t : ℝ | t ^ 2 = (a t).im}) hinj.injOn ?_
    rcases {t : ℝ | t ^ 2 = (a t).im}.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · exact h0 ▸ finite_empty
    · refine (toFinite {t, (a 1).im - (a 0).im - t}).subset fun s hs => ?_
      have h1 : (s - t) * (s - ((a 1).im - (a 0).im - t)) = 0 := by
        have hs' : s ^ 2 = _ := hs
        have ht' : t ^ 2 = _ := ht
        rw [ha] at hs' ht'
        linear_combination hs' - ht'
      exact (mul_eq_zero.1 h1).imp sub_eq_zero.1 sub_eq_zero.1
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at hev
  refine infinite_univ ((hev.union (A.finite_toSet.biUnion fun a _ => hfin a)).subset
    fun n _ => ?_)
  by_cases hn : ∃ a ∈ A, ((1 / 2 : ℝ) ^ n) ^ 2 = (a ((1 / 2 : ℝ) ^ n : ℝ)).im
  · obtain ⟨a, ha, h1⟩ := hn
    exact Or.inr (mem_biUnion ha h1)
  · exact Or.inl hn

/-- An orientation cannot contain both the identity and the conjugation as charts. -/
theorem not_conj_mem_charts (σ : SurfaceOrientation ℂ)
    (hσ : OpenPartialHomeomorph.refl ℂ ∈ σ.charts) :
    Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph ∉ σ.charts := by
  intro hc
  obtain ⟨u, hu, A, hA, hsel⟩ := σ.compatible _ hσ _ hc 0 ⟨mem_univ _, mem_univ _⟩
  let T : ℂ →ᵃ[ℝ] ℂ := Complex.conjAe.toLinearMap.toAffineMap
  have hmem : T ∈ A := by
    refine PL.affineMap_mem_of_forall_exists_eq T A ⟨_, mem_interior_iff_mem_nhds.2 hu⟩
      fun y hy => ?_
    obtain ⟨b, hb, hb'⟩ := hsel y hy
    exact ⟨b, hb, by simpa [T] using hb'⟩
  have hdet := hA T hmem
  simp [T, Complex.det_conjAe] at hdet
  linarith

/-- A constant map is positive at no point, for any orientation of any surface. -/
theorem not_isPositiveAt_const {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S) (c : S) (z : ℂ) :
    ¬ σ.IsPositiveAt (fun _ => c) z := by
  intro h
  obtain ⟨e, he, hc⟩ := σ.exists_chart c
  obtain ⟨u, hu, A, hA, hsel⟩ := h e he hc
  have hmem : AffineMap.const ℝ ℂ (e c) ∈ A := by
    refine PL.affineMap_mem_of_forall_exists_eq _ A ⟨z, mem_interior_iff_mem_nhds.2 hu⟩
      fun y hy => ?_
    obtain ⟨b, hb, hb'⟩ := hsel y hy
    exact ⟨b, hb, by simpa using hb'⟩
  have hdet := hA _ hmem
  simp at hdet

/-- A disc is a topological embedding of the closed square. -/
theorem isEmbedding_disc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) : IsEmbedding (unitSquare.domRestrict h) := by
  have := σ.t2Space
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1
    (IsCompact.reProdIm isCompact_Icc isCompact_Icc)
  exact (hd.isPLMap.1.isClosedEmbedding fun x y e =>
    Subtype.ext (hd.injOn x.2 y.2 e)).isEmbedding

/-- The image of a disc is a closed part of the surface. -/
theorem isClosed_image_disc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) : IsClosed (h '' unitSquare) :=
  have := σ.t2Space
  ((IsCompact.reProdIm isCompact_Icc isCompact_Icc).image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1)).isClosed

/-- Only the values on the square matter for a disc. -/
theorem isEmbeddedDisc_congr {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h h' : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) (hh : EqOn h h' unitSquare) : IsEmbeddedDisc σ U h' := by
  have hsub : openUnitSquare ⊆ unitSquare := fun _ hw =>
    ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  refine ⟨?_, hd.injOn.congr hh, hd.mapsTo.congr hh, fun z hz e he hze => ?_⟩
  · rw [show unitSquare.domRestrict h' = unitSquare.domRestrict h from
      funext fun w => (hh w.2).symm]
    exact hd.isPLMap
  · refine PL.signedSelection_congr 𝓘(ℝ, ℂ) (hd.positive z hz e he (hh (hsub hz) ▸ hze)) ?_
    filter_upwards [(isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz] with w hw
    exact congrArg e (hh (hsub hw)).symm

/-- Every point of an oriented surface is the centre of discs, as small as one likes. -/
theorem exists_disc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S) {x : S} {O : Set S}
    (hO : O ∈ 𝓝 x) : ∃ h : ℂ → S, IsEmbeddedDisc σ O h ∧ h ⟨1 / 2, 1 / 2⟩ = x := by
  obtain ⟨g, hg, -, -, hd⟩ := StringNets.exists_chartDisc (σ := σ) hO
    (isCompact_Icc.reProdIm isCompact_Icc) ⟨1 / 2, 1 / 2⟩
  exact ⟨g, hd (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _), hg⟩

/-- The quotient map to the square torus is positive everywhere. -/
theorem isPositiveAt_torus (z : ℂ) : Torus.orientation.IsPositiveAt Torus.proj z :=
  Torus.isPositiveAt_proj (g := id) (a := AffineMap.id ℝ ℂ) (by simp) continuousAt_id ∅ (by simp)
    (Eventually.of_forall fun _ => ⟨_, Or.inl rfl, rfl⟩)

/-- Compatible atlases of positive charts give the same discs. -/
theorem isEmbeddedDisc_of_compatible {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ τ : SurfaceOrientation S}
    (hc : ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source ∩ e'.source,
      PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e' ∘ e.symm) (e x))
    {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) : IsEmbeddedDisc τ U h := by
  classical
  refine ⟨hd.isPLMap, hd.injOn, hd.mapsTo, fun z hz e' he' hz' => ?_⟩
  obtain ⟨e, he, hze⟩ := σ.exists_chart (h z)
  obtain ⟨u, hu, A, hA, hsel⟩ := hd.positive z hz e he hze
  obtain ⟨u', hu', B, hB, hsel'⟩ := hc e he e' he' (h z) ⟨hze, hz'⟩
  have hsq : unitSquare ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
      fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hct : ContinuousAt h z :=
    (continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1).continuousAt hsq
  have hev : ∀ᶠ y in 𝓝 z, h y ∈ e.source ∧ e (h y) ∈ u' := Eventually.and
    (hct.preimage_mem_nhds (e.open_source.mem_nhds hze))
    (((e.continuousAt hze).comp hct).preimage_mem_nhds hu')
  refine ⟨_, inter_mem hu hev, (B ×ˢ A).image fun p => p.1.comp p.2, fun a ha => ?_,
    fun y hy => ?_⟩
  · obtain ⟨⟨b, a'⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨hb, ha'⟩ := Finset.mem_product.1 hp
    have h1 := hB b hb
    have h2 := hA a' ha'
    simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2 ⊢
    change 0 < LinearMap.det (b.linear ∘ₗ a'.linear)
    rw [LinearMap.det_comp]
    exact mul_pos h1 h2
  · obtain ⟨a, ha, hya⟩ := hsel y hy.1
    obtain ⟨b, hb, hyb⟩ := hsel' (e (h y)) hy.2.2
    refine ⟨_, Finset.mem_image_of_mem _ (show (b, a) ∈ B ×ˢ A from Finset.mem_product.2 ⟨hb, ha⟩),
        ?_⟩
    simp only [Function.comp_apply, id_eq, e.left_inv hy.2.1] at hya hyb ⊢
    simp [hyb, hya]

/-- The plane has an opposite orientation, in which the conjugated square is a disc and the
square is none. -/
theorem exists_opposite :
    ∃ τ : SurfaceOrientation ℂ, IsEmbeddedDisc τ univ (conj : ℂ → ℂ) ∧
      ¬ IsEmbeddedDisc τ univ (id : ℂ → ℂ) := by
  let T : ℂ →ᵃ[ℝ] ℂ := Complex.conjAe.toLinearMap.toAffineMap
  let c := Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph
  let τ : SurfaceOrientation ℂ :=
    { charts := {c}
      subset_maximalAtlas := by
        rintro e rfl
        refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
        refine PL.mem_plGroupoid.2 ⟨fun x _ => ?_, fun x _ => ?_⟩ <;>
          exact PL.isAffineSelectionAt_of_eventually_eq_affine T
            (Eventually.of_forall fun _ => rfl)
      exists_chart := fun x => ⟨_, rfl, mem_univ x⟩
      compatible := by
        rintro e rfl e' rfl x -
        exact ⟨univ, univ_mem, {AffineMap.id ℝ ℂ}, by simp,
          fun y _ => ⟨_, Finset.mem_singleton_self _, by
            change conj (conj y) = y
            exact Complex.conj_conj y⟩⟩ }
  refine ⟨τ, ⟨?_, star_injective.injOn, mapsTo_univ _ _, fun z _ => ?_⟩, fun h => ?_⟩
  · exact PL.isPLMap_model_iff.2 ⟨Complex.continuous_conj.comp continuous_subtype_val, fun p =>
      PL.isAffineSelectionAt_of_eventually_eq_affine T (Eventually.of_forall fun _ => rfl)⟩
  · rintro e rfl -
    exact ⟨univ, univ_mem, {AffineMap.id ℝ ℂ}, by simp,
      fun y _ => ⟨_, Finset.mem_singleton_self _, by simp [c]⟩⟩
  · obtain ⟨u, hu, A, hA, hsel⟩ :=
      h.positive ⟨1 / 2, 1 / 2⟩ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ c rfl
        (mem_univ _)
    have hmem : T ∈ A := by
      refine PL.affineMap_mem_of_forall_exists_eq T A ⟨_, mem_interior_iff_mem_nhds.2 hu⟩
        fun y hy => ?_
      obtain ⟨b, hb, hb'⟩ := hsel y hy
      exact ⟨b, hb, by simpa [T, c] using hb'⟩
    have hdet := hA T hmem
    simp [T, Complex.det_conjAe] at hdet
    linarith

/-- The sphere, as the surface of the octahedron, is an oriented surface: it is compact and some
square in it is a disc. -/
theorem nonempty_sphere :
    Nonempty (SurfaceOrientation StringNets.Octahedron) ∧
      CompactSpace StringNets.Octahedron ∧
      IsEmbeddedDisc StringNets.Octahedron.orientation univ StringNets.Octahedron.front :=
  ⟨⟨StringNets.Octahedron.orientation⟩,
    isCompact_iff_compactSpace.1 (show IsCompact {v : Fin 3 → ℝ | |v 0| + |v 1| + |v 2| = 1} from
      Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
        ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun v hv => by
          have hv : |v 0| + |v 1| + |v 2| = 1 := hv
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          rw [Real.norm_eq_abs]
          fin_cases i <;> simp <;> linarith [abs_nonneg (v 0), abs_nonneg (v 1),
              abs_nonneg (v 2)])),
    StringNets.Octahedron.isEmbeddedDisc_front⟩

section Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- An orientation gives every chart of the piecewise-linear structure a sign at every point: `1` if
the chart is positive there and `-1` if it is negative. -/
theorem exists_sign (σ : SurfaceOrientation S) : ∃ s : OpenPartialHomeomorph S ℂ → S → ℤˣ,
    (∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, s e y = s e x) ∧
    (∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S,
      ∀ e' ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source ∩ e'.source,
        PL.IsSignedAffineSelectionAt (s e x * s e' x) id (e' ∘ e.symm) (e x)) ∧
    ∀ e ∈ σ.charts, ∀ x ∈ e.source, s e x = 1 := by
  choose c hc hxc using σ.exists_chart
  have hcm : ∀ x, c x ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S := fun x =>
    σ.subset_maximalAtlas (hc x)
  have hone : ∀ x, ∀ e ∈ σ.charts, x ∈ e.source → PL.transitionSign 𝓘(ℝ, ℂ) (c x) e x = 1 :=
    fun x e he hx => PL.transitionSign_eq_of 𝓘(ℝ, ℂ) (σ.compatible _ (hc x) _ he x ⟨hxc x, hx⟩)
  refine ⟨fun e x => PL.transitionSign 𝓘(ℝ, ℂ) (c x) e x, fun e he x hx => ?_,
    fun e he e' he' x hx => ?_, fun e he x hx => hone x e he hx⟩
  · filter_upwards [PL.eventually_transitionSign_eq (hcm x) he ⟨hxc x, hx⟩,
      (c x).open_source.mem_nhds (hxc x), e.open_source.mem_nhds hx] with y hy hyc hye
    rw [← hy, ← PL.transitionSign_mul (hcm y) (hcm x) he (hxc y) hyc hye,
      hone y _ (hc x) hyc, one_mul]
  · have h := PL.transitionSign_spec he he' hx
    rwa [← PL.transitionSign_mul he (hcm x) he' hx.1 (hxc x) hx.2,
      PL.transitionSign_symm (hcm x) he (hxc x) hx.1] at h

/-- A connected surface has at most two orientations: the positive charts of one of them are all
positive or all negative for the other. -/
theorem compatible_or_opposite [ConnectedSpace S] (σ τ : SurfaceOrientation S) :
    ∃ ε : ℤˣ, ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source ∩ e'.source,
      PL.IsSignedAffineSelectionAt ε id (e' ∘ e.symm) (e x) := by
  obtain ⟨s, hs, hs', hσ⟩ := exists_sign σ
  obtain ⟨t, ht, ht', hτ⟩ := exists_sign τ
  let u : S → ℤˣ := fun x => s (chartAt ℂ x) x * t (chartAt ℂ x) x
  -- the product of the two signs of a chart does not depend on the chart
  have hu : ∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source, s e x * t e x = u x := by
    intro e he x hx
    have hc := (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas x
    have h := PL.sign_unique_of_selection 𝓘(ℝ, ℂ) (hs' e he _ hc x ⟨hx, mem_chart_source ℂ x⟩)
      (ht' e he _ hc x ⟨hx, mem_chart_source ℂ x⟩)
    exact (by decide : ∀ a b c d : ℤˣ, a * b = c * d → a * c = b * d) _ _ _ _ h
  have hconst : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq u).2 fun x => by
    have hc := (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas x
    have hx := mem_chart_source ℂ x
    filter_upwards [hs _ hc x hx, ht _ hc x hx, (chartAt ℂ x).open_source.mem_nhds hx]
      with y h h' hy
    rw [← hu _ hc y hy, h, h']
  refine ⟨u (Classical.arbitrary S), fun e he e' he' x hx => ?_⟩
  have h := hs' e (σ.subset_maximalAtlas he) e' (τ.subset_maximalAtlas he') x hx
  rwa [hσ e he x hx.1, one_mul, ← mul_one (s e' x), ← hτ e' he' x hx.2,
    hu e' (τ.subset_maximalAtlas he') x hx.2,
    hconst.apply_eq_of_preconnectedSpace x (Classical.arbitrary S)] at h

/-- A Hausdorff piecewise-linear surface has an orientation exactly when it is an orientable
piecewise-linear manifold. -/
theorem nonempty_iff_isOrientable [T2Space S] :
    Nonempty (SurfaceOrientation S) ↔ PL.IsOrientableB 𝓘(ℝ, ℂ) S := by
  constructor
  · rintro ⟨σ⟩
    obtain ⟨s, h1, h2, -⟩ := exists_sign σ
    exact ⟨s, h1, h2⟩
  · rintro ⟨s, h1, h2⟩
    refine ⟨⟨{e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S | ∀ x ∈ e.source, s e x = 1},
      fun e he => he.1, fun x => ?_, fun e he e' he' x hx => ?_, inferInstance⟩⟩
    · -- a chart around `x`, reflected if it is negative at `x`
      set c := chartAt ℂ x
      have hc : c ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S :=
        (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas x
      have hx : x ∈ c.source := mem_chart_source ℂ x
      obtain ⟨T, hT⟩ : ∃ T : ℂ ≃L[ℝ] ℂ,
          0 < ((s c x : ℤ) : ℝ) * LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) := by
        rcases Int.units_eq_one_or (s c x) with h | h
        · exact ⟨.refl ℝ ℂ, by simp [h, show ((.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = .id from rfl]⟩
        · exact ⟨Complex.conjCLE, by simp [h]⟩
      obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1
        ((c.continuousAt_symm (c.map_source hx)).eventually
          (by rw [c.left_inv hx]; exact h1 c hc x hx))
      let f := T.toHomeomorph.toOpenPartialHomeomorph.restrOpen V hVo
      have hf : f ∈ PL.plGroupoid 𝓘(ℝ, ℂ) := PL.mem_plGroupoid.2
        ⟨fun _ _ => PL.isAffineSelectionAt_of_eventually_eq_affine
            (T : ℂ →ₗ[ℝ] ℂ).toAffineMap (Eventually.of_forall fun _ => rfl),
          fun _ _ => PL.isAffineSelectionAt_of_eventually_eq_affine
            (T.symm : ℂ →ₗ[ℝ] ℂ).toAffineMap (Eventually.of_forall fun _ => rfl)⟩
      have he : c ≫ₕ f ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S := by
        refine mem_maximalAtlas_iff.2 fun e' he' => ?_
        replace he' := (PL.plGroupoid 𝓘(ℝ, ℂ)).subset_maximalAtlas he'
        constructor
        · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.trans_assoc]
          exact (PL.plGroupoid 𝓘(ℝ, ℂ)).trans ((PL.plGroupoid 𝓘(ℝ, ℂ)).symm hf)
            ((PL.plGroupoid 𝓘(ℝ, ℂ)).compatible_of_mem_maximalAtlas hc he')
        · rw [← OpenPartialHomeomorph.trans_assoc]
          exact (PL.plGroupoid 𝓘(ℝ, ℂ)).trans
            ((PL.plGroupoid 𝓘(ℝ, ℂ)).compatible_of_mem_maximalAtlas he' hc) hf
      refine ⟨c ≫ₕ f, ⟨he, fun y hy => ?_⟩, ⟨hx, by simpa [f] using hxV⟩⟩
      have hyc : y ∈ c.source := hy.1
      have hyV : c y ∈ V := by simpa [f] using hy.2
      have hs : s c y = s c x := by simpa [c.left_inv hyc] using hV hyV
      have h := PL.sign_unique_of_selection 𝓘(ℝ, ℂ) (h2 c hc _ he y ⟨hyc, hy⟩)
        ⟨c.target, c.open_target.mem_nhds (c.map_source hyc), {(T : ℂ →ₗ[ℝ] ℂ).toAffineMap},
          fun a ha => by rw [Finset.mem_singleton.1 ha]; exact hT,
          fun z hz => ⟨_, Finset.mem_singleton_self _, congrArg T (c.right_inv hz)⟩⟩
      rwa [hs, mul_eq_left] at h
    · have h := h2 e he.1 e' he'.1 x hx
      rwa [he.2 x hx.1, he'.2 x hx.2, one_mul] at h

end Signs

section Moebius

open Manifold Manifold.MoebiusStrip

/-- A chart of the strip, read in `ℂ`. -/
noncomputable def complexChart (c : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ)) :
    OpenPartialHomeomorph MoebiusStrip ℂ :=
  c ≫ₕ Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph

/-- The open Möbius strip with its two charts, read in `ℂ`. -/
noncomputable local instance : ChartedSpace ℂ MoebiusStrip where
  atlas := complexChart '' atlas (ℝ × ℝ) MoebiusStrip
  chartAt x := complexChart (chartAt (ℝ × ℝ) x)
  mem_chart_source x := ⟨mem_chart_source _ x, mem_univ _⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

/-- The coordinate changes of the strip are near every point affine, with determinants of the signs
`PL.moebiusSign`. -/
theorem exists_affine_complexChart {c c' : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ)}
    (hc : c ∈ atlas (ℝ × ℝ) MoebiusStrip) (hc' : c' ∈ atlas (ℝ × ℝ) MoebiusStrip)
    {x : MoebiusStrip} (hx : x ∈ c.source ∩ c'.source) :
    ∃ T : ℂ →ᵃ[ℝ] ℂ,
      (∀ᶠ q in 𝓝 (complexChart c x), ((complexChart c).symm ≫ₕ complexChart c') q = T q) ∧
      0 < (((PL.moebiusSign c x * PL.moebiusSign c' x : ℤˣ) : ℤ) : ℝ) * LinearMap.det T.linear := by
  obtain ⟨T, hT, hdet⟩ := PL.exists_affine_eventually_eq_symm_trans hc hc' hx
  let L : (ℝ × ℝ) ≃ₗ[ℝ] ℂ := Complex.equivRealProdCLM.symm.toLinearEquiv
  refine ⟨(L : ℝ × ℝ →ₗ[ℝ] ℂ).toAffineMap.comp (T.comp (L.symm : ℂ →ₗ[ℝ] ℝ × ℝ).toAffineMap),
    ?_, ?_⟩
  · have h := (Complex.equivRealProdCLM.continuous.tendsto (complexChart c x)).eventually
      (p := fun q => (c.symm ≫ₕ c') q = T q) hT
    exact h.mono fun q hq => congrArg L hq
  · exact (LinearMap.det_conj T.linear L).symm ▸ hdet

local instance : HasGroupoid MoebiusStrip (PL.plGroupoid 𝓘(ℝ, ℂ)) := by
  refine PL.hasGroupoid_plGroupoid_of_forall 𝓘(ℝ, ℂ) ?_
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ p hp
  rw [OpenPartialHomeomorph.trans_source] at hp
  obtain ⟨T, hT, -⟩ := exists_affine_complexChart hc hc'
    ⟨((complexChart c).map_target hp.1).1, hp.2.1⟩
  rw [(complexChart c).right_inv hp.1] at hT
  exact PL.isAffineSelectionAt_of_eventually_eq_affine T hT

/-- The Möbius strip has no orientation. -/
theorem isEmpty_moebiusStrip : IsEmpty (SurfaceOrientation MoebiusStrip) := by
  refine ⟨fun σ => ?_⟩
  have := σ.t2Space
  obtain ⟨s, h1, h2⟩ := nonempty_iff_isOrientable.1 ⟨σ⟩
  have hat : ∀ c ∈ atlas (ℝ × ℝ) MoebiusStrip,
      complexChart c ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas MoebiusStrip := fun c hc =>
    (PL.plGroupoid 𝓘(ℝ, ℂ)).subset_maximalAtlas (mem_image_of_mem _ hc)
  have hA : chartA ∈ atlas (ℝ × ℝ) MoebiusStrip := mem_insert _ _
  have hB : chartB ∈ atlas (ℝ × ℝ) MoebiusStrip := mem_insert_of_mem _ rfl
  -- the sign of a chart is the same at all points of its connected domain
  have hconst : ∀ c ∈ atlas (ℝ × ℝ) MoebiusStrip, ∀ x ∈ c.source, ∀ y ∈ c.source,
      s (complexChart c) x = s (complexChart c) y := by
    intro c hc x hx y hy
    have hconn : IsPreconnected c.source := by
      rw [← c.symm_image_target_eq_source]
      refine IsPreconnected.image ?_ _ c.continuousOn_symm
      rcases hc with rfl | rfl
      · exact ((convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
      · exact ((convex_Ioo (-(1 / 2) : ℝ) (1 / 2)).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
    exact hconn.constant (fun z hz => (continuousAt_const.congr
      ((h1 _ (hat c hc) z ⟨hz, mem_univ _⟩).mono fun _ h => h.symm)).continuousWithinAt) hx hy
  have key : ∀ x ∈ chartA.source ∩ chartB.source,
      s (complexChart chartA) x * s (complexChart chartB) x = PL.moebiusSign chartB x := by
    intro x hx
    obtain ⟨T, hT, hdet⟩ := exists_affine_complexChart hA hB hx
    rw [PL.moebiusSign_chartA, one_mul] at hdet
    exact PL.sign_unique_of_selection 𝓘(ℝ, ℂ)
      (h2 _ (hat _ hA) _ (hat _ hB) x ⟨⟨hx.1, mem_univ _⟩, hx.2, mem_univ _⟩)
      ⟨_, hT, {T}, by simpa using hdet, fun y hy => ⟨T, Finset.mem_singleton_self T, hy⟩⟩
  let p : MoebiusStrip := ⟨(1 / 4, 0), by norm_num, by norm_num⟩
  let q : MoebiusStrip := ⟨(3 / 4, 0), by norm_num, by norm_num⟩
  have hp : p ∈ chartA.source ∩ chartB.source :=
    ⟨show (0 : ℝ) < 1 / 4 by norm_num, show (1 / 4 : ℝ) ≠ 1 / 2 by norm_num⟩
  have hq : q ∈ chartA.source ∩ chartB.source :=
    ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) ≠ 1 / 2 by norm_num⟩
  have h := key p hp
  rw [hconst _ hA p hp.1 q hq.1, hconst _ hB p hp.2 q hq.2, key q hq,
    PL.moebiusSign_chartB_of_gt (x := q) (show (1 / 2 : ℝ) < 3 / 4 by norm_num),
    PL.moebiusSign_chartB_of_lt (x := p) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] at h
  exact absurd h (by decide)

end Moebius

end BordismPresentation.StringNet.OrientationSanity
