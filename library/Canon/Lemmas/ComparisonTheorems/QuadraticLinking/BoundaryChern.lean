/-
The first Chern class of a filling on the boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.EndChern
import Canon.Lemmas.SingularCohomology.One

/-!
# The first Chern class of a filling on the boundary

Let the oriented 3-manifold `M` bound two 4-manifolds, with complex spin structures that have one
restriction to `M`.  Then their first Chern classes have one restriction to `M`: in a positive frame
of `M` they are the pull-backs of one class of the 2-sphere by the directions of two fields, which
are homotopic off a point, and no class of degree two vanishes off a point.

## Main results

* `ComparisonTheorems.QuadraticLinking.eq_zero_of_map_compl_singleton_eq_zero`
* `ComparisonTheorems.QuadraticLinking.map_chernClass_eq_of_restrictsTo`
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-space without a point has no first cohomology. -/
private theorem subsingleton_cohomology_one_compl_zero :
    Subsingleton (singularCohomologyB ℤ ↥({0}ᶜ : Set E3) ℤ 1) := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi 0).contractibleSpace ⟨1, (one_pos : (0 : ℝ) < 1)⟩
  obtain ⟨k⟩ := ContractibleSpace.hequiv_unit (X := Ioi (0 : ℝ))
  have := subsingleton_singularCohomology_one_sphere (R := ℤ) (A := ℤ) (n := 2) le_rfl
  exact (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 1
    (((homeomorphUnitSphereProd E3).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr k)).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv)).symm.toEquiv.subsingleton

/-- **A class of degree two of a 3-manifold that vanishes off a point vanishes.** -/
theorem eq_zero_of_map_compl_singleton_eq_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] (x : M) {a : singularCohomologyB ℤ M ℤ 2}
    (ha : singularCohomologyB.map ℤ ℤ 2 (subsetInclusion ({x}ᶜ : Set M)) a = 0) : a = 0 := by
  obtain ⟨V, hV, hx, ⟨e₀⟩⟩ := Manifold.exists_homeomorph_euclideanSpace_of_isInteriorPoint
    (I := 𝓡 3) (n := 3) (by simp) (x := x) BoundarylessManifold.isInteriorPoint
  let e : V ≃ₜ E3 := e₀.trans (Homeomorph.subRight (e₀ ⟨x, hx⟩))
  have he : ∀ y : V, e y = 0 ↔ (y : M) = x := fun y => by
    refine sub_eq_zero.trans (e₀.injective.eq_iff.trans Subtype.ext_iff)
  let ε : ↥({x}ᶜ ∩ V : Set M) ≃ₜ ↥({0}ᶜ : Set E3) :=
    { toFun := fun y => ⟨e ⟨y, y.2.2⟩, fun h => y.2.1 ((he _).1 h)⟩
      invFun := fun v => ⟨e.symm v, fun h => v.2 (by
        have := (he (e.symm v)).2 h
        rwa [e.apply_symm_apply] at this), (e.symm v).2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      continuous_toFun := (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }
  have := subsingleton_cohomology_one_compl_zero
  have : Subsingleton (singularCohomologyB ℤ ↥({x}ᶜ ∩ V : Set M) ℤ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 1 ε.toHomotopyEquiv).symm.toEquiv.subsingleton
  have : ContractibleSpace V := e.contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ V ℤ (n := 2) two_ne_zero
  exact singularCohomologyB.eq_zero_of_openCover isOpen_compl_singleton hV
    (eq_univ_of_forall fun y => (eq_or_ne y x).elim (fun h => Or.inr (h ▸ hx)) Or.inl)
    (fun g => ⟨0, 0, Subsingleton.elim _ _⟩) _ ha (Subsingleton.elim _ _)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : ∀ y : M, E3 →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {j : M → X}

/-- The direction of a pair along the boundary. -/
private theorem exists_direction {A : ∀ y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
    (h : IsEndFrame oX o j e A) (hj : IsBoundaryPiece j) (S : AlmostComplexPair oX) :
    ∃ f : C(M, Metric.sphere (0 : E3) 1),
      ∀ y, (f y : E3) = direction (tubeRead (A y) (S.J (j y))) := by
  have hP : ∀ y, j y ∉ S.punctures := IsEndFrame.notMem_punctures hj S
  let R := S.readStructure (j := ⟨j, hj.1.continuous⟩) h.reading hP
  have hw : Continuous fun y => upright (tubeRead (A y) (S.J (j y))) :=
    (((continuous_subtype_val.comp R.continuous).clm_apply continuous_const).fst).neg
  have h0 : ∀ y, upright (tubeRead (A y) (S.J (j y))) ≠ 0 := fun y => upright_ne_zero (R y).sq
  exact ⟨⟨fun y => ⟨direction (tubeRead (A y) (S.J (j y))),
    mem_sphere_zero_iff_norm.2 (norm_direction (R y).sq)⟩,
    ((hw.norm.inv₀ fun y => norm_ne_zero_iff.2 (h0 y)).smul hw).subtype_mk _⟩, fun y => rfl⟩

/-- Off a point the directions of homologous fields are homotopic. -/
private theorem homotopic_direction [ConnectedSpace M]
    {A : ∀ y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)} (h : IsEndFrame oX o j e A)
    (hj : IsBoundaryPiece j) {u v : M → E3}
    (huv : SmoothEulerStructure.Homologous (𝓡 3) (fun y => e y (u y)) fun y => e y (v y))
    {f g : C(M, Metric.sphere (0 : E3) 1)} (hf : ∀ y, (f y : E3) = ‖u y‖⁻¹ • u y)
    (hg : ∀ y, (g y : E3) = ‖v y‖⁻¹ • v y) (x : M) :
    (f.comp (subsetInclusion ({x}ᶜ : Set M))).Homotopic
      (g.comp (subsetInclusion ({x}ᶜ : Set M))) := by
  obtain ⟨F, hF, hF0, hF1⟩ := huv x
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at hF hF0 hF1
  let w : ℝ × M → E3 := fun p => ((A p.2).inverse (mfderiv (𝓡 3) (𝓡∂ 4) j p.2 (F p.1 p.2))).1
  have hwe : ∀ t y a, F t y = e y a → w (t, y) = a := fun t y a ha => by
    show ((A y).inverse (mfderiv (𝓡 3) (𝓡∂ 4) j y (F t y))).1 = a
    rw [ha, ← h.tangent, h.reading.inverse_apply]
  have hw : ContinuousOn w (Icc 0 1 ×ˢ {x}ᶜ) := fun p hp =>
    ((h.reading.comp continuous_snd).continuousWithinAt_inverse
      (u := fun p : ℝ × M => mfderiv (𝓡 3) (𝓡∂ 4) j p.2 (F p.1 p.2))
      ((hj.1.continuous_tangentMap (by simp)).continuousAt.comp_continuousWithinAt
        (hF p hp))).fst
  have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({x}ᶜ : Set M), w (t, y) ≠ 0 := fun t ht y hy h0 => by
    obtain ⟨a, ha⟩ := (h.bijective y).2 (F t y)
    rw [hwe t y a ha.symm] at h0
    refine (hF0 t ht y hy).1 ?_
    rw [← ha, h0, map_zero]
  have hc : Continuous fun p : unitInterval × ({x}ᶜ : Set M) => w (p.1, p.2) :=
    hw.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  refine ⟨⟨⟨fun p => ⟨‖w (p.1, p.2)‖⁻¹ • w (p.1, p.2), ?_⟩, ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · simpa using norm_smul_inv_norm (𝕜 := ℝ) (hw0 _ p.1.2 _ p.2.2)
  · exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hw0 _ p.1.2 _ p.2.2)).smul hc).subtype_mk _
  · refine Subtype.ext (Eq.trans ?_ (hf y).symm)
    rw [← hwe 0 y _ (hF1 y y.2).1]
    rfl
  · refine Subtype.ext (Eq.trans ?_ (hg y).symm)
    rw [← hwe 1 y _ (hF1 y y.2).2]
    rfl

variable [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]

/-- A positive frame of the boundary is a slice of a frame along the boundary. -/
theorem exists_isEndFrame (he : IsPositiveFrame o e) (hj : o.IsBoundary j oX)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) : ∃ A, IsEndFrame oX o j e A := by
  obtain ⟨γ, hγ, hγi, hγ0, hrev⟩ := hj.exists_collar_reverses hjs
  let K : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 3) K :=
    Manifold.bordismOfCollar hγ hγi hγ0 hj.2.2.1 hrev
  obtain rfl : (fun y => γ (Manifold.halfLineMk 0, y)) = j := funext hγ0
  exact ⟨_, isEndFrame_outEnd W (Manifold.halfLineMk 0) he⟩

/-- **The first Chern class on the boundary** is determined by the restriction of the complex spin
structure. -/
theorem map_chernClass_eq_of_restrictsTo [ConnectedSpace M] {X' : Type} [TopologicalSpace X']
    [T2Space X'] [CompactSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
    [IsManifold (𝓡∂ 4) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 4) X'} {j : C(M, X)} {j' : C(M, X')}
    (he : IsPositiveFrame o e) (hj : o.IsBoundary j oX) (hj' : o.IsBoundary j' oX')
    {S : AlmostComplexPair oX} {S' : AlmostComplexPair oX'} {τ : SmoothEulerStructure (𝓡 3) M}
    (hS : RestrictsTo o j S.spinC τ) (hS' : RestrictsTo o j' S'.spinC τ)
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} {c' : relativeCohomology ℤ X' ℤ (∅ : Set X') 2}
    (hc : S.IsChernClass c) (hc' : S'.IsChernClass c') :
    singularCohomologyB.map ℤ ℤ 2 j (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
      singularCohomologyB.map ℤ ℤ 2 j' (relativeCohomology.forget ℤ X' ℤ ∅ 2 c') := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  have : SecondCountableTopology X' :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X'
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  obtain ⟨m, ι', hι', -, hinj'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X')
  obtain ⟨A, h⟩ := exists_isEndFrame he hj hS.1.1
  obtain ⟨A', h'⟩ := exists_isEndFrame he hj' hS'.1.1
  have hP := IsEndFrame.notMem_punctures hS.1 S
  have hP' := IsEndFrame.notMem_punctures hS'.1 S'
  obtain ⟨f, hf⟩ := exists_direction h hS.1 S
  obtain ⟨f', hf'⟩ := exists_direction h' hS'.1 S'
  have hR : (S.readStructure h.reading hP).Homotopic (sphereStructure.comp f) :=
    homotopic_standardStructure_direction (M := S.readStructure h.reading hP)
      (fun y => (h.reading.isPositiveTubeMap_iff y (S.J_J (hP y))).2
        (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) (hP y)).2) hf
  have hR' : (S'.readStructure h'.reading hP').Homotopic (sphereStructure.comp f') :=
    homotopic_standardStructure_direction (M := S'.readStructure h'.reading hP')
      (fun y => (h'.reading.isPositiveTubeMap_iff y (S'.J_J (hP' y))).2
        (S'.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j' y) (hP' y)).2) hf'
  obtain ⟨κ, hκ⟩ := h.reading.exists_chernClass_planes_eq hι hinj
  rw [S.map_isChernClass_eq_planes h.reading hP hι hinj hc,
    S'.map_isChernClass_eq_planes h'.reading hP' hι' hinj' hc',
    ← h.reading.chernClass_planes_eq h'.reading _ hι hinj hι' hinj', hκ, hκ,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 hR,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 hR', ← sub_eq_zero]
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine eq_zero_of_map_compl_singleton_eq_zero x ?_
  have hff := homotopic_direction h hS.1 (Quotient.exact
    (((h.restrictsTo_iff hS.1 S τ).1 hS).symm.trans ((h'.restrictsTo_iff hS'.1 S' τ).1 hS')))
    hf hf' x
  rw [map_sub, singularCohomologyB.map_map, singularCohomologyB.map_map, sub_eq_zero]
  exact singularCohomologyB.map_apply_eq_of_homotopic 2 (.comp (.refl sphereStructure) hff) κ

end ComparisonTheorems.QuadraticLinking
