import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting

open Set Topology Manifold ContDiff

namespace Aliases.SpaceB

/-- The source's `C^r`-manifolds (atlases whose transition maps are local `C^r` diffeomorphisms of
`ℝⁿ`) are exactly Mathlib's `IsManifold` for the model `𝓘(ℝ, ℝⁿ)`.
Catalogue: qt-def-differentiable-manifold. -/
theorem isManifold_iff_contDiffOn_transition (n : ℕ) (r : ℕ∞ω) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r M ↔
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
        ContDiffOn ℝ r (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  constructor
  · intro h e he e' he'
    have hc : e.symm ≫ₕ e' ∈ contDiffGroupoid r 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :=
      HasGroupoid.compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
    simpa [contDiffPregroupoid] using hc.1
  · intro h
    exact isManifold_of_contDiffOn _ _ _ fun e e' he he' => by simpa using h e he e' he'

/-- Mathlib's `LocallyPathConnectedSpace` is the source's condition: every neighbourhood of every
point contains an open path-connected neighbourhood of it.
Catalogue: ht-def-locally-path-connected-space. -/
theorem locallyPathConnectedSpace_iff_source (Y : Type*) [TopologicalSpace Y] :
    LocallyPathConnectedSpace Y ↔
      ∀ y : Y, ∀ U ∈ 𝓝 y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsPathConnected V ∧ V ⊆ U := by
  constructor
  · intro _ y U hU
    obtain ⟨V, ⟨hVo, hyV, hVpc⟩, hVU⟩ := (isOpen_isPathConnected_basis y).mem_iff.mp hU
    exact ⟨V, hVo, hyV, hVpc, hVU⟩
  · intro h
    refine ⟨fun y => ⟨fun U => ⟨fun hU => ?_,
      fun ⟨V, ⟨hV, _⟩, hVU⟩ => Filter.mem_of_superset hV hVU⟩⟩⟩
    obtain ⟨V, hVo, hyV, hVpc, hVU⟩ := h y U hU
    exact ⟨V, ⟨hVo.mem_nhds hyV, hVpc⟩, hVU⟩

/-- `{0}` is not open in `ℚ`. -/
lemma rat_not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set ℚ) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h 0 rfl
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have : q ∈ ({0} : Set ℚ) := hball (by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqε)
  exact (ne_of_gt (by exact_mod_cast hq0 : (0 : ℚ) < q)) this

/-- Value: `ℝ` is locally path-connected and `ℚ` is not (its path components are points, which
are not open), so the notion is neither vacuous nor trivial.
Catalogue: ht-def-locally-path-connected-space. -/
theorem locallyPathConnectedSpace_value :
    LocallyPathConnectedSpace ℝ ∧ ¬ LocallyPathConnectedSpace ℚ := by
  refine ⟨inferInstance, fun _ => ?_⟩
  have h : IsOpen (connectedComponent (0 : ℚ)) := isOpen_connectedComponent
  rw [connectedComponent_eq_singleton] at h
  exact rat_not_isOpen_singleton_zero h

/-- Two paths have the same class in Mathlib's `Path.Homotopic.Quotient` iff there is a
continuous `H : I × I → X` from `f` to `g` fixing both endpoints at every time.
This is the definition of a homotopy class of paths.
Catalogue: ht-def-homotopy-class. -/
theorem homotopyClass_mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (f g : Path x₀ x₁) :
    (Path.Homotopic.Quotient.mk f : Path.Homotopic.Quotient x₀ x₁) =
      Path.Homotopic.Quotient.mk g ↔
      ∃ H : unitInterval × unitInterval → X, Continuous H ∧ (∀ t, H (0, t) = f t) ∧
        (∀ t, H (1, t) = g t) ∧ (∀ s, H (s, 0) = x₀) ∧ ∀ s, H (s, 1) = x₁ := by
  rw [Path.Homotopic.Quotient.eq]
  constructor
  · rintro ⟨F⟩
    exact ⟨F, F.continuous, F.apply_zero, F.apply_one, F.source, F.target⟩
  · rintro ⟨H, hH, h0, h1, hs0, hs1⟩
    refine ⟨{ toFun := H
              continuous_toFun := hH
              map_zero_left := h0
              map_one_left := h1
              prop' := fun s t ht => ?_ }⟩
    rcases ht with rfl | rfl
    · simp [hs0]
    · simp [hs1]

/-- Value: in the circle `ℝ/ℤ` the loop winding once and the constant loop at `0` have different
classes in `Path.Homotopic.Quotient`, although they are freely homotopic as maps `I → ℝ/ℤ`; so the
relation is homotopy rel endpoints, not free homotopy.
Catalogue: ht-def-homotopy-class. -/
theorem homotopyClass_value :
    ∃ γ : Path (0 : AddCircle (1 : ℝ)) 0, (∀ t, γ t = ((t : ℝ) : AddCircle (1 : ℝ))) ∧
      (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient (0 : AddCircle (1 : ℝ)) 0) ≠
        Path.Homotopic.Quotient.mk (Path.refl 0) ∧
      ContinuousMap.Homotopic γ.toContinuousMap (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap
    := by
  let γ : Path (0 : AddCircle (1 : ℝ)) 0 :=
    { toFun := fun t => ((t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
      source' := by simp
      target' := by simp }
  refine ⟨γ, fun _ => rfl, fun h => ?_, ?_⟩
  · have hrel := Path.Homotopic.Quotient.eq.1 h
    have cov := AddCircle.isCoveringMap_coe (𝕜 := ℝ) (p := 1)
    have hγ0 : γ.toContinuousMap 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      change (((0 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
      simp
    have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 hγ0 (by simp)
    have h1 : (⟨fun t => (t : ℝ), continuous_subtype_val⟩ : C(unitInterval, ℝ)) =
        cov.liftPath γ.toContinuousMap 0 hγ0 :=
      (cov.eq_liftPath_iff' ..).2 ⟨funext fun _ => rfl, rfl⟩
    have h0 : ContinuousMap.const unitInterval (0 : ℝ) =
        cov.liftPath (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap 0 (by simp) :=
      (cov.eq_liftPath_iff' ..).2 ⟨funext fun _ => by simp, rfl⟩
    rw [← h1, ← h0] at key
    simp at key
  · exact ⟨{ toFun := fun p => (((1 - (p.1 : ℝ)) * p.2 : ℝ) : AddCircle (1 : ℝ))
             continuous_toFun := (AddCircle.continuous_mk' 1).comp (by fun_prop)
             map_zero_left := fun t => by
               change (((1 - ((0 : unitInterval) : ℝ)) * t : ℝ) : AddCircle (1 : ℝ)) =
                 ((t : ℝ) : AddCircle (1 : ℝ))
               simp
             map_one_left := fun t => by simp }⟩

/-- With Mathlib's product topology `Pi.topologicalSpace` on `A → ℝ` and the subspace topology
`instTopologicalSpaceSubtype` on `M ⊆ ℝ^A`, a map into `M` is continuous iff every coordinate is.
Catalogue: ht-con-product-space-r-a-with-the-product-topology. -/
theorem continuous_into_coordinateSpace_iff (A : Type*) (M : Set (A → ℝ)) {Y : Type*}
    [TopologicalSpace Y] (f : Y → M) :
    @Continuous Y M _ (@instTopologicalSpaceSubtype (A → ℝ) (· ∈ M) Pi.topologicalSpace) f ↔
      ∀ a : A, Continuous fun y => (f y : A → ℝ) a :=
  continuous_induced_rng.trans continuous_pi_iff

/-- Value: the diagonal `ℝ → ℝ^ℕ` is continuous for `Pi.topologicalSpace` (it is not for the box
topology), and `ℝ^0` is a single point.
Catalogue: ht-con-product-space-r-a-with-the-product-topology. -/
theorem coordinateSpace_value :
    @Continuous ℝ (ℕ → ℝ) _ Pi.topologicalSpace (fun x _ => x) ∧
      Subsingleton (Fin 0 → ℝ) ∧ Nonempty (Fin 0 → ℝ) :=
  ⟨continuous_pi fun _ => continuous_id, inferInstance, inferInstance⟩

/-- The inclusion `Hⁿ → ℝⁿ` has bijective derivative at every point. -/
lemma mfderiv_halfSpace_val_isInvertible (n : ℕ) [NeZero n] (x : EuclideanHalfSpace n) :
    (mfderiv (M := EuclideanHalfSpace n) (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) x).IsInvertible := by
  have h : (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) =
      extChartAt (𝓡∂ n) x := by
    rw [extChartAt_coe, chartAt_self_eq]; rfl
  rw [h]
  exact isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)

/-- At every point `p` of a manifold with corners modelled on the quadrant `ℝ₊ⁿ`, Mathlib's
`TangentSpace` is `ℝⁿ`, identified with `T_{φ(p)} ℝⁿ` by the derivative of the extended chart
`φ`, which is the identity at `p` and invertible on the chart domain. This matches the
definition of the tangent space via the chart isomorphism `dφ_p⁻¹`.
Catalogue: qt-def-tangent-space. -/
theorem tangentSpace_quadrant_mfderiv_extChartAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) 1 M] (p : M) :
    TangentSpace (modelWithCornersEuclideanQuadrant n) p = EuclideanSpace ℝ (Fin n) ∧
      mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (extChartAt (modelWithCornersEuclideanQuadrant n) p) p =
        ContinuousLinearMap.id ℝ _ ∧
      ∀ y ∈ (extChartAt (modelWithCornersEuclideanQuadrant n) p).source,
        (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (extChartAt (modelWithCornersEuclideanQuadrant n) p) y).IsInvertible :=
  ⟨rfl, mfderiv_extChartAt_self, fun _ hy => isInvertible_mfderiv_extChartAt hy⟩

/-- Forward half of `isCoveringMap_iff_sheets`: a Mathlib covering map has Hatcher's sheets. -/
lemma sheets_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ S : Set (Set E), (∀ V ∈ S, IsOpen V) ∧
      S.PairwiseDisjoint id ∧ p ⁻¹' U = ⋃₀ S ∧ ∀ V ∈ S, ∃ h : V ≃ₜ U, ∀ y : V, (h y : X) = p y := by
  obtain ⟨hd, U, hxU, hU, hfU, H, hH⟩ := hp x
  let T : p ⁻¹' {x} → Set (p ⁻¹' U) := fun i => H ⁻¹' (univ ×ˢ {i})
  let W : p ⁻¹' {x} → Set E := fun i => Subtype.val '' T i
  have hWd : Pairwise (Function.onFun Disjoint W) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : b = a := Subtype.ext hab
    subst hab'
    exact hij (ha.2.symm.trans hb.2)
  refine ⟨U, hU, hxU, range W, ?_, hWd.range_pairwise, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hfU.isOpenMap_subtype_val _
      ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
  · ext e
    simp only [mem_preimage, mem_sUnion, mem_range, exists_exists_eq_and]
    constructor
    · intro he
      exact ⟨(H ⟨e, he⟩).2, ⟨e, he⟩, ⟨trivial, rfl⟩, rfl⟩
    · rintro ⟨i, a, -, rfl⟩
      exact a.2
  · rintro _ ⟨i, rfl⟩
    have hWU : ∀ y ∈ W i, p y ∈ U := by
      rintro _ ⟨a, -, rfl⟩
      exact a.2
    refine ⟨{ toFun := fun y => ⟨p y, hWU y y.2⟩
              invFun := fun u => ⟨(H.symm (u, i)).val, H.symm (u, i), by simp [T], rfl⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun :=
                (hp.continuous.comp continuous_subtype_val).subtype_mk fun y => hWU y y.2
              continuous_invFun := by fun_prop }, fun _ => rfl⟩
    · rintro ⟨_, a, ha, rfl⟩
      apply Subtype.ext
      change (H.symm (⟨p a, a.2⟩, i)).val = a.val
      congr 1
      rw [H.symm_apply_eq]
      exact Prod.ext (Subtype.ext (hH a).symm) ha.2.symm
    · intro u
      apply Subtype.ext
      change p (H.symm (u, i)).val = u.val
      rw [← hH, H.apply_symm_apply]

/-- Mathlib's `IsCoveringMap p` is Hatcher's covering condition: every point has an open
neighbourhood `U` whose preimage is a union of disjoint open sheets, each mapped homeomorphically
onto `U` by `p`.
Catalogue: ht-def-covering-space. -/
theorem isCoveringMap_iff_sheets {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) :
    IsCoveringMap p ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ S : Set (Set E),
      (∀ V ∈ S, IsOpen V) ∧ S.PairwiseDisjoint id ∧ p ⁻¹' U = ⋃₀ S ∧
      ∀ V ∈ S, ∃ h : V ≃ₜ U, ∀ y : V, (h y : X) = p y := by
  refine ⟨sheets_of_isCoveringMap, fun hS => ?_⟩
  rcases isEmpty_or_nonempty E with hE | hE
  · exact IsCoveringMap.of_isEmpty (f := p)
  intro x
  obtain ⟨U, hU, hxU, S, hSo, hSd, hpre, hh⟩ := hS x
  rcases S.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · exact (IsEvenlyCovered.of_preimage_eq_empty (f := p) Empty (hU.mem_nhds hxU)
      (by simpa using hpre)).to_isEvenlyCovered_preimage
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have : Nonempty S := ⟨⟨V₀, hV₀⟩⟩
  let t := IsOpen.trivializationDiscrete (f := p) (U := fun V : S => (V : Set E)) (V := U)
    (open_V := hU)
    (open_iff := fun V W hWU => by
      obtain ⟨h, hh⟩ := hh V V.2
      have hpre' : h ⁻¹' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' (p ⁻¹' W) := by
        ext y; simp [hh]
      rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen
          (by rwa [Subtype.range_coe]), ← h.isOpen_preimage, hpre',
        (hSo V V.2).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
        Subtype.image_preimage_coe, inter_comm])
    (inj := fun V y₁ hy₁ y₂ hy₂ he => by
      obtain ⟨h, hh⟩ := hh V V.2
      have : h ⟨y₁, hy₁⟩ = h ⟨y₂, hy₂⟩ := Subtype.ext (by rw [hh, hh]; exact he)
      exact congrArg Subtype.val (h.injective this))
    (surj := fun V u hu => by
      obtain ⟨h, hh⟩ := hh V V.2
      exact ⟨h.symm ⟨u, hu⟩, (h.symm ⟨u, hu⟩).2, by rw [← hh, h.apply_symm_apply]⟩)
    (disjoint := fun V V' hne => hSd V.2 V'.2 fun h => hne (Subtype.ext h))
    (exhaustive := by rw [hpre, sUnion_eq_iUnion])
  have hxt : x ∈ t.baseSet := by
    simp only [t]; exact hxU
  exact (IsEvenlyCovered.of_trivialization hxt).to_isEvenlyCovered_preimage

/-- Value: the projection `ℝ → ℝ/ℤ` is a covering map in Mathlib's sense, and the constant map
`ℝ → Unit` is not, since it is not locally injective.
Catalogue: ht-def-covering-space. -/
theorem isCoveringMap_value :
    IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) ∧ ¬ IsCoveringMap (fun _ : ℝ => ()) := by
  refine ⟨AddCircle.isCoveringMap_coe 1, fun h => ?_⟩
  obtain ⟨U, hU, h0, hinj⟩ := h.isLocalHomeomorph.isLocallyInjective 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hmem : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  exact (half_pos hε).ne' (hinj hmem h0 rfl)

end Aliases.SpaceB
