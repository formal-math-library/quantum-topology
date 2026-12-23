import Canon.Geometry.Manifold.Bordism.FramedThreeManifold
import Canon.Geometry.Manifold.Bordism.FramingIsotopy
import Canon.Lemmas.Manifold.FramingConstructions
import Canon.Manifold.Models.ClosedBallFrame

/-!
# Tests for framed 3-manifolds

* The equivalence of `D`-framings: it is an equivalence relation, equivalent framings coincide
  over the boundary and are isotopic, and on a manifold without boundary the relation is isotopy.
  A framing and its double are isotopic, and not equivalent if the manifold has a boundary point.
* Orientation: a framing preserves exactly one orientation of each tangent space, these form an
  orientation of the manifold, and isotopic framings preserve the same one.  The identity
  framing of a model space preserves the standard orientation; a framing followed by a
  reflection preserves the opposite orientation and is not equivalent to it.
* Framed 3-manifolds: they are compact, their orientation is determined by the class, and there
  are none for `D < 3`.  Examples: the closed ball with its constant framing, with its standard
  orientation; the same ball with the reflected framing, with the opposite orientation, and with
  the doubled framing, in another class; the sphere `S³` with its `4`-framing and with the
  framing reflected in the added line.
-/

namespace Manifold.DFramedThreeManifold.Sanity

open Bundle Module Set

open scoped Manifold ContDiff Topology

attribute [local instance] DFramedThreeManifold.topologicalSpace
  DFramedThreeManifold.topologicalSpaceModel DFramedThreeManifold.chartedSpace
  DFramedThreeManifold.isManifold DFramedThreeManifold.t2Space DFramedThreeManifold.compactSpace

section Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- A framing is equivalent to itself. -/
theorem isotopicRelBoundary_refl (φ : DFraming I M D) : IsotopicRelBoundary φ φ :=
  ⟨fun _ => φ, rfl, rfl, φ.toFraming.continuous_toTrivialization.comp continuous_snd,
    fun _ _ _ => rfl⟩

/-- The equivalence of framings is symmetric. -/
theorem isotopicRelBoundary_symm {φ ψ : DFraming I M D} (h : IsotopicRelBoundary φ ψ) :
    IsotopicRelBoundary ψ φ := by
  obtain ⟨K, h0, h1, hK, hb⟩ := h
  refine ⟨fun t => K (unitInterval.symm t), by simpa only [unitInterval.symm_zero] using h1,
    by simpa only [unitInterval.symm_one] using h0,
    hK.comp (unitInterval.continuous_symm.prodMap continuous_id), fun t p hp => ?_⟩
  rw [hb _ p hp, ← h1, hb 1 p hp]

/-- The equivalence of framings is transitive: the two families are run one after the other, each
at double speed. -/
theorem isotopicRelBoundary_trans {φ ψ χ : DFraming I M D} (h : IsotopicRelBoundary φ ψ)
    (h' : IsotopicRelBoundary ψ χ) : IsotopicRelBoundary φ χ := by
  obtain ⟨K, h0, h1, hK, hb⟩ := h
  obtain ⟨L, l0, l1, hL, hb'⟩ := h'
  let d₁ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * t)
  let d₂ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * t - 1)
  have hd₁ : Continuous d₁ :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hd₂ : Continuous d₂ :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then K (d₁ t) else L (d₂ t), ?_, ?_, ?_, fun t p hp => ?_⟩
  · have : d₁ 0 = 0 := by
      simp only [Set.Icc.coe_zero, mul_zero, Set.projIcc_left, Set.Icc.mk_zero, d₁]
    simp only [Set.Icc.coe_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte, this, h0]
  · have : d₂ 1 = 1 := by norm_num [d₂]
    simp only [this, l1]
    exact if_neg (by norm_num)
  · have e : (fun q : unitInterval ×
          TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
            (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
        (if (q.1 : ℝ) ≤ 1 / 2 then K (d₁ q.1) else L (d₂ q.1)).toFraming.toTrivialization q.2) =
        fun q => if (q.1 : ℝ) ≤ 1 / 2 then (K (d₁ q.1)).toFraming.toTrivialization q.2
          else (L (d₂ q.1)).toFraming.toTrivialization q.2 := by
      funext q
      split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le (hK.comp (hd₁.prodMap continuous_id))
      (hL.comp (hd₂.prodMap continuous_id)) (continuous_subtype_val.comp continuous_fst)
      continuous_const fun q hq => ?_
    have a : d₁ q.1 = 1 := by
      simp only [d₁, hq]
      norm_num
    have b : d₂ q.1 = 0 := by
      simp only [d₂, hq]
      norm_num
    simp only [a, b, h1, l0]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [ht, ↓reduceIte]
      exact hb _ p hp
    · simp only [ht, ↓reduceIte]
      rw [hb' _ p hp, ← h1, hb 1 p hp]

/-- Coinciding over the boundary and being homotopic relative to it is an equivalence relation on
the `D`-framings of a manifold. -/
theorem equivalence_isotopicRelBoundary :
    Equivalence (IsotopicRelBoundary (I := I) (M := M) (D := D)) :=
  ⟨isotopicRelBoundary_refl, isotopicRelBoundary_symm, isotopicRelBoundary_trans⟩

/-- Two framings have the same class exactly when they are equivalent. -/
theorem quot_mk_eq_iff (φ ψ : DFraming I M D) :
    Quot.mk IsotopicRelBoundary φ = Quot.mk IsotopicRelBoundary ψ ↔
      IsotopicRelBoundary φ ψ :=
  equivalence_isotopicRelBoundary.quot_mk_eq_iff φ ψ

/-- Equivalent framings are isotopic. -/
theorem isotopic_of_isotopicRelBoundary {φ ψ : DFraming I M D} (h : IsotopicRelBoundary φ ψ) :
    φ.Isotopic ψ := by
  obtain ⟨K, h0, h1, hK, -⟩ := h
  exact ⟨K, h0, h1, hK⟩

/-- Equivalent framings coincide over the boundary. -/
theorem eq_of_isotopicRelBoundary {φ ψ : DFraming I M D} (h : IsotopicRelBoundary φ ψ)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I))
    (hp : p.proj ∈ I.boundary M) :
    φ.toFraming.toTrivialization p = ψ.toFraming.toTrivialization p := by
  obtain ⟨K, -, h1, -, hb⟩ := h
  rw [← h1, hb 1 p hp]

/-- On a manifold without boundary the equivalence of framings is isotopy. -/
theorem isotopicRelBoundary_iff_isotopic (h : I.boundary M = ∅) (φ ψ : DFraming I M D) :
    IsotopicRelBoundary φ ψ ↔ φ.Isotopic ψ := by
  refine ⟨isotopic_of_isotopicRelBoundary, fun ⟨K, h0, h1, hK⟩ => ⟨K, h0, h1, hK, fun t p hp => ?_⟩⟩
  rw [h] at hp
  exact absurd hp (notMem_empty _)

/-- A framing is isotopic to its double. -/
theorem isotopic_postcomp_homothety (φ : DFraming I M D) :
    φ.Isotopic (φ.postcomp (DFraming.homothety _ 1)) := by
  obtain ⟨K, h0, h1, hK, -⟩ := φ.exists_family_postcomp (DFraming.homothety _)
    (DFraming.continuous_homothety _) (fun w => by simp [DFraming.homothety_apply])
  exact ⟨K, h0, h1, hK⟩

/-- Over a boundary point a framing and its double differ, so they are not equivalent. -/
theorem not_isotopicRelBoundary_postcomp_homothety (φ : DFraming I M D) {x : M}
    (hx : x ∈ I.boundary M) {w : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E} (hw : w ≠ 0) :
    ¬ IsotopicRelBoundary φ (φ.postcomp (DFraming.homothety _ 1)) := by
  intro h
  have h1 := eq_of_isotopicRelBoundary h (φ.toHomeomorph.symm (x, w)) (by
    rw [φ.toHomeomorph_symm_apply]
    exact hx)
  rw [DFraming.postcomp_apply, ← DFraming.toHomeomorph_apply, Homeomorph.apply_symm_apply,
    DFraming.homothety_apply] at h1
  have h2 : w = (1 + ((1 : unitInterval) : ℝ)) • w := congrArg Prod.snd h1
  have h3 : (1 : ℝ) • w = (1 + ((1 : unitInterval) : ℝ)) • w := by rw [one_smul]; exact h2
  have h4 := smul_left_injective ℝ hw h3
  norm_num at h4

end Relation

section Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- A framing preserves the orientation `o` at `x` exactly when `o` is the standard orientation
of `ℝⁿ`, read in the preferred chart at `x`, if the determinant of the framing at `x` is positive,
and the opposite orientation if it is negative. -/
theorem preservesOrientationAt_iff (φ : DFraming I M D) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    PreservesOrientationAt φ x o ↔
      o = if 0 < φ.fiberDet x then (Orientation.euclidean n).toFun 0
        else -(Orientation.euclidean n).toFun 0 :=
  φ.map_fiberEquiv_prod_eq_iff x _ _ o

/-- A framing preserves at most one orientation of each tangent space. -/
theorem preservesOrientationAt_unique (φ : DFraming I M D) (x : M)
    {o o' : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (h : PreservesOrientationAt φ x o) (h' : PreservesOrientationAt φ x o') : o = o' :=
  φ.eq_of_map_fiberEquiv_prod_eq x _ _ h h'

/-- A framing does not preserve both an orientation and its opposite. -/
theorem not_preservesOrientationAt_neg (φ : DFraming I M D) (x : M)
    {o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (h : PreservesOrientationAt φ x o) : ¬ PreservesOrientationAt φ x (-o) := fun h' =>
  Module.Ray.ne_neg_self o (preservesOrientationAt_unique φ x h h')

/-- The orientations of the tangent spaces that a framing preserves form an orientation of the
manifold. -/
theorem exists_orientation (φ : DFraming I M D) :
    ∃ o : Orientation I M, ∀ x, PreservesOrientationAt φ x (o.toFun x) :=
  φ.exists_orientation _ _

/-- Isotopic framings preserve the same orientations. -/
theorem preservesOrientationAt_congr_of_isotopic {φ ψ : DFraming I M D} (h : φ.Isotopic ψ) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    PreservesOrientationAt φ x o ↔ PreservesOrientationAt ψ x o := by
  obtain ⟨K, rfl, rfl, hK⟩ := h
  exact DFraming.map_fiberEquiv_prod_eq_iff_of_continuous K hK x 0 1 _ _ o

/-- Equivalent framings preserve the same orientations: the orientation of a framed manifold
does not depend on the framing chosen in the class. -/
theorem preservesOrientationAt_congr {φ ψ : DFraming I M D} (h : IsotopicRelBoundary φ ψ) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    PreservesOrientationAt φ x o ↔ PreservesOrientationAt ψ x o :=
  preservesOrientationAt_congr_of_isotopic (isotopic_of_isotopicRelBoundary h) x o

/-- A framing followed by a linear automorphism of positive determinant preserves the same
orientations. -/
theorem preservesOrientationAt_postcomp_of_det_pos (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n))
    (hT : 0 < LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    PreservesOrientationAt (φ.postcomp T) x o ↔ PreservesOrientationAt φ x o :=
  φ.map_fiberEquiv_postcomp_prod_eq_iff_of_det_pos T hT x _ _ o

/-- A framing followed by a linear automorphism of negative determinant, such as a reflection,
preserves the opposite orientations. -/
theorem preservesOrientationAt_postcomp_of_det_neg (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    PreservesOrientationAt (φ.postcomp T) x o ↔ PreservesOrientationAt φ x (-o) :=
  φ.map_fiberEquiv_postcomp_prod_eq_iff_of_det_neg T hT x _ _ o

/-- If a framing preserves an orientation, its composite with a linear automorphism of negative
determinant preserves the opposite one. -/
theorem preservesOrientationAt_neg_postcomp_of_det_neg (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (h : PreservesOrientationAt φ x o) : PreservesOrientationAt (φ.postcomp T) x (-o) :=
  (preservesOrientationAt_postcomp_of_det_neg φ T hT x (-o)).2
    ((congrArg (PreservesOrientationAt φ x) (neg_neg o)).mpr h)

/-- A framing is not equivalent to its composite with a linear automorphism of negative
determinant: the two preserve opposite orientations. -/
theorem not_isotopicRelBoundary_postcomp_of_det_neg [Nonempty M] (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0) :
    ¬ IsotopicRelBoundary φ (φ.postcomp T) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨o, ho⟩ := exists_orientation φ
  have h1 := (preservesOrientationAt_congr h x (o.toFun x)).1 (ho x)
  rw [preservesOrientationAt_postcomp_of_det_neg φ T hT] at h1
  exact not_preservesOrientationAt_neg φ x (ho x) h1

/-- The identity framing of a model space over `ℝⁿ` preserves the standard orientation of `ℝⁿ`
at every point. -/
theorem preservesOrientationAt_ofModel (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (hD : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ D) (x : H) :
    PreservesOrientationAt (DFraming.ofModel I hD) x ((Orientation.euclidean n).toFun 0) :=
  (preservesOrientationAt_iff (DFraming.ofModel I hD) x _).2
    (by rw [DFraming.fiberDet_ofModel, if_pos one_pos])

end Orientation

section Structure

variable {D : ℕ}

/-- The underlying space of a framed 3-manifold is compact. -/
theorem compactSpace_carrier (X : DFramedThreeManifold D) : CompactSpace X.carrier :=
  X.compactSpace

/-- A continuous real function on a framed 3-manifold is bounded above. -/
theorem bddAbove_range_of_continuous (X : DFramedThreeManifold D) (f : X.carrier → ℝ)
    (hf : Continuous f) : BddAbove (range f) :=
  (isCompact_range hf).bddAbove

/-- The class of a framed 3-manifold is the class of a `D`-framing. -/
theorem exists_framing (X : DFramedThreeManifold D) :
    ∃ τ : DFraming X.modelWithCorners X.carrier D, Quot.mk _ τ = X.framing :=
  Quot.exists_rep X.framing

/-- There are framed 3-manifolds only for `D ≥ 3`. -/
theorem isEmpty_of_lt (h : D < 3) : IsEmpty (DFramedThreeManifold D) := by
  refine ⟨fun X => ?_⟩
  obtain ⟨τ, -⟩ := exists_framing X
  have h3 := τ.finrank_le
  rw [finrank_euclideanSpace_fin] at h3
  omega

/-- The orientation of a framed 3-manifold is determined by its class of framings: it is the
only orientation of the manifold that a framing of the class preserves at every point. -/
theorem orientation_eq_of_preserves (X : DFramedThreeManifold D)
    (τ : DFraming X.modelWithCorners X.carrier D) (hτ : Quot.mk _ τ = X.framing)
    (o : Orientation X.modelWithCorners X.carrier)
    (ho : ∀ x, PreservesOrientationAt τ x (o.toFun x)) : o = X.orientation :=
  Orientation.ext fun x =>
    preservesOrientationAt_unique τ x (ho x) (X.preservesOrientationAt τ hτ x)

/-- The framed 3-manifold given by a `D`-framing of a compact 3-manifold: the class of the
framing, with the orientation that the framing preserves. -/
noncomputable def ofFraming {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (φ : DFraming I M D) :
    DFramedThreeManifold D where
  carrier := M
  model := H
  modelWithCorners := I
  framing := Quot.mk _ φ
  orientation := Classical.choose (exists_orientation φ)
  preservesOrientationAt _ hτ x :=
    (preservesOrientationAt_congr ((quot_mk_eq_iff _ _).1 hτ) x _).2
      (Classical.choose_spec (exists_orientation φ) x)

/-- Two framings of a compact 3-manifold give the same class exactly when they are
equivalent. -/
theorem ofFraming_framing_eq_iff {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (φ ψ : DFraming I M D) :
    (ofFraming I M φ).framing = (ofFraming I M ψ).framing ↔ IsotopicRelBoundary φ ψ :=
  quot_mk_eq_iff φ ψ

/-- On a closed 3-manifold two framings give the same class exactly when they are isotopic. -/
theorem ofFraming_framing_eq_iff_isotopic {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) [I.Boundaryless] (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (φ ψ : DFraming I M D) :
    (ofFraming I M φ).framing = (ofFraming I M ψ).framing ↔ φ.Isotopic ψ :=
  (ofFraming_framing_eq_iff I M φ ψ).trans
    (isotopicRelBoundary_iff_isotopic ModelWithCorners.Boundaryless.boundary_eq_empty φ ψ)

/-- The orientation of the framed 3-manifold of a framing is the orientation that the framing
preserves. -/
theorem ofFraming_orientation_eq_iff {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (φ : DFraming I M D)
    (o : Orientation I M) :
    (ofFraming I M φ).orientation = o ↔ ∀ x, PreservesOrientationAt φ x (o.toFun x) :=
  ⟨fun h x => h ▸ (ofFraming I M φ).preservesOrientationAt φ rfl x,
    fun h => (orientation_eq_of_preserves (ofFraming I M φ) φ rfl o h).symm⟩

/-- Following the framing by a linear automorphism of negative determinant reverses the
orientation of the framed 3-manifold. -/
theorem ofFraming_postcomp_orientation_of_det_neg {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
        EuclideanSpace ℝ (Fin 3)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
        EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) < 0) :
    (ofFraming I M (φ.postcomp T)).orientation = -(ofFraming I M φ).orientation :=
  (ofFraming_orientation_eq_iff I M (φ.postcomp T) (-(ofFraming I M φ).orientation)).2 fun x =>
    preservesOrientationAt_neg_postcomp_of_det_neg φ T hT x _
      ((ofFraming I M φ).preservesOrientationAt φ rfl x)

end Structure

section Examples

variable {D : ℕ}

/-- The constant `D`-framing of the closed unit ball of `ℝ³`, for `D ≥ 3`: on the fibre over `x`
it is the identity of `ℝ^(D - 3)` together with the differential at `x` of the inclusion of the
ball into `ℝ³`. -/
noncomputable def ballFraming (hD : 3 ≤ D) : DFraming (𝓡∂ 3) (ClosedBall 3) D :=
  DFraming.ofFamily (by simpa using hD)
    (fun x => (ContinuousLinearEquiv.prodComm ℝ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ClosedBall.derivEquiv x)))
    (continuous_snd.prodMk
      (continuous_snd.comp ((ClosedBall.tangentHomeomorph 3).continuous.comp continuous_fst)))

/-- The constant framing of the ball sends a vector `a` of `ℝ^(D - 3)` and a tangent vector `v`
at `x` to `a` and the image of `v` in `ℝ³`. -/
theorem ballFraming_apply (hD : 3 ≤ D) (x : ClosedBall 3)
    (a : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
    (v : TangentSpace (𝓡∂ 3) x) :
    (ballFraming hD).toFraming.toTrivialization ⟨x, (a, v)⟩ =
      (x, (a, mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) x v)) :=
  rfl

/-- The constant framing of the ball preserves the standard orientation of the ball, the one
that the inclusion into `ℝ³` carries to the standard orientation of `ℝ³`. -/
theorem preservesOrientationAt_ballFraming (hD : 3 ≤ D) (x : ClosedBall 3) :
    PreservesOrientationAt (ballFraming hD) x ((ClosedBall.orientation 3).toFun x) := by
  obtain ⟨A, hA, hAo⟩ := ClosedBall.preserves_val (n := 3) x
  have h := DFraming.map_fiberEquiv_ofFamily_prod (I := 𝓡∂ 3) (M := ClosedBall 3) (D := D)
    (by simpa using hD)
    (fun x => (ContinuousLinearEquiv.prodComm ℝ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ClosedBall.derivEquiv x)))
    (continuous_snd.prodMk
      (continuous_snd.comp ((ClosedBall.tangentHomeomorph 3).continuous.comp continuous_fst)))
    x A (fun v a => Prod.ext rfl (hA v).symm)
    ((Orientation.euclidean (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))).toFun 0)
    ((ClosedBall.orientation 3).toFun x)
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      ((ClosedBall.orientation 3).toFun x) = (Orientation.euclidean 3).toFun x.val :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  exact h.trans (congrArg (_root_.Orientation.prod
    ((Orientation.euclidean (D - finrank ℝ (EuclideanSpace ℝ (Fin 3)))).toFun 0)) hAo')

/-- The closed unit ball of `ℝ³` with its constant framing, as a framed 3-manifold. -/
noncomputable def closedBall (hD : 3 ≤ D) : DFramedThreeManifold D :=
  ofFraming (𝓡∂ 3) (ClosedBall 3) (ballFraming hD)

/-- The orientation of the framed closed ball is the standard orientation of the ball. -/
theorem closedBall_orientation (hD : 3 ≤ D) :
    (closedBall hD).orientation = ClosedBall.orientation 3 :=
  (orientation_eq_of_preserves (closedBall hD) (ballFraming hD) rfl _
    (preservesOrientationAt_ballFraming hD)).symm

/-- The closed unit ball of `ℝ³` with the constant framing followed by the point reflection
`w ↦ -w` of `ℝ³`, as a framed 3-manifold for `D = 3`. -/
noncomputable def closedBallReflected : DFramedThreeManifold 3 :=
  ofFraming (𝓡∂ 3) (ClosedBall 3) ((ballFraming le_rfl).postcomp (ContinuousLinearEquiv.neg ℝ))

/-- The point reflection of `ℝ^(3 - 3) × ℝ³` has negative determinant. -/
theorem det_neg_lt_zero :
    LinearMap.det ((ContinuousLinearEquiv.neg ℝ :
      (EuclideanSpace ℝ (Fin (3 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
        EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin (3 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) < 0 :=
  ContinuousLinearEquiv.det_neg_lt_zero_of_odd_finrank (by
    simp only [finrank_prod, finrank_euclideanSpace_fin, Nat.sub_self, zero_add]
    decide)

/-- The reflected framing of the ball preserves the opposite of the standard orientation. -/
theorem preservesOrientationAt_postcomp_neg_ballFraming (x : ClosedBall 3) :
    PreservesOrientationAt ((ballFraming le_rfl).postcomp (ContinuousLinearEquiv.neg ℝ)) x
      (-(ClosedBall.orientation 3).toFun x) :=
  preservesOrientationAt_neg_postcomp_of_det_neg _ _ det_neg_lt_zero x _
    (preservesOrientationAt_ballFraming le_rfl x)

/-- The ball with the reflected framing has the opposite of the standard orientation. -/
theorem closedBallReflected_orientation :
    closedBallReflected.orientation = -ClosedBall.orientation 3 :=
  (orientation_eq_of_preserves closedBallReflected
    ((ballFraming le_rfl).postcomp (ContinuousLinearEquiv.neg ℝ)) rfl
    (-ClosedBall.orientation 3) preservesOrientationAt_postcomp_neg_ballFraming).symm

/-- The reflected framing of the ball is not equivalent to the constant framing. -/
theorem closedBallReflected_framing_ne :
    closedBallReflected.framing ≠ (closedBall le_rfl).framing := by
  intro h
  have h1 : IsotopicRelBoundary ((ballFraming le_rfl).postcomp (ContinuousLinearEquiv.neg ℝ))
      (ballFraming le_rfl) := (quot_mk_eq_iff _ _).1 h
  have : Nonempty (ClosedBall 3) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact not_isotopicRelBoundary_postcomp_of_det_neg _ _ det_neg_lt_zero
    (isotopicRelBoundary_symm h1)

/-- The closed unit ball of `ℝ³` with twice the constant framing, as a framed 3-manifold. -/
noncomputable def closedBallDoubled (hD : 3 ≤ D) : DFramedThreeManifold D :=
  ofFraming (𝓡∂ 3) (ClosedBall 3) ((ballFraming hD).postcomp (DFraming.homothety _ 1))

/-- The ball with the doubled framing has the standard orientation: the doubled framing is
isotopic to the constant one. -/
theorem closedBallDoubled_orientation (hD : 3 ≤ D) :
    (closedBallDoubled hD).orientation = ClosedBall.orientation 3 :=
  (orientation_eq_of_preserves (closedBallDoubled hD)
    ((ballFraming hD).postcomp (DFraming.homothety _ 1)) rfl _ fun x =>
      (preservesOrientationAt_congr_of_isotopic (isotopic_postcomp_homothety (ballFraming hD)) x
        _).1 (preservesOrientationAt_ballFraming hD x)).symm

/-- The doubled framing of the ball is not equivalent to the constant framing, although the two
are isotopic: they differ over the boundary sphere. -/
theorem closedBallDoubled_framing_ne (hD : 3 ≤ D) :
    (closedBallDoubled hD).framing ≠ (closedBall hD).framing := by
  intro h
  have h1 : IsotopicRelBoundary ((ballFraming hD).postcomp (DFraming.homothety _ 1))
      (ballFraming hD) := (quot_mk_eq_iff _ _).1 h
  have hx : (⟨EuclideanSpace.single 0 1, by simp⟩ : ClosedBall 3) ∈
      (𝓡∂ 3).boundary (ClosedBall 3) := by
    rw [ClosedBall.boundary_eq]
    show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1
    simp
  have hw : ((0 : EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin 3))))),
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun w => w.2 0) h0
    simp at h2
  exact not_isotopicRelBoundary_postcomp_homothety (ballFraming hD) hx hw
    (isotopicRelBoundary_symm h1)

/-- The unit sphere `S³` of `ℝ⁴` with its `4`-framing, from the position vector and the
differential of the inclusion, as a framed 3-manifold for `D = 4`. -/
noncomputable def sphere : DFramedThreeManifold 4 :=
  ofFraming (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) DFraming.sphere

/-- The reflection of the added line of `ℝ^(4 - 3) × ℝ³`, the identity on `ℝ³`. -/
noncomputable def lineReflection :
    (EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
      EuclideanSpace ℝ (Fin 3)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
      EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)

/-- The reflection of the added line has negative determinant. -/
theorem det_lineReflection_lt_zero :
    LinearMap.det (lineReflection :
      EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) < 0 := by
  have h := ContinuousLinearEquiv.det_neg_lt_zero_of_odd_finrank
    (V := EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3))))) (by
      simp only [finrank_euclideanSpace_fin]
      decide)
  have e : (lineReflection : EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ×
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ
        (Fin 3)))) × EuclideanSpace ℝ (Fin 3)) =
      LinearMap.prodMap ((ContinuousLinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
        EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (4 - finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
        (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ext fun _ => rfl
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact h

/-- On the sphere `S³` the class of a framing is its isotopy class. -/
theorem sphere_framing_eq_iff (ψ : DFraming (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) 4) :
    sphere.framing = (ofFraming (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
      ψ).framing ↔ DFraming.sphere.Isotopic ψ :=
  ofFraming_framing_eq_iff_isotopic (𝓡 3) _ DFraming.sphere ψ

/-- The `4`-framing of the sphere `S³` and its composite with the reflection of the added line
are not isotopic: they give two framed 3-manifolds. -/
theorem sphere_framing_ne :
    sphere.framing ≠ (ofFraming (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
      (DFraming.sphere.postcomp lineReflection)).framing := by
  intro h
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h1 : IsotopicRelBoundary DFraming.sphere (DFraming.sphere.postcomp lineReflection) :=
    (quot_mk_eq_iff _ _).1 h
  exact not_isotopicRelBoundary_postcomp_of_det_neg _ _ det_lineReflection_lt_zero h1

/-- The two framed spheres have opposite orientations. -/
theorem sphere_orientation_neg :
    (ofFraming (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
      (DFraming.sphere.postcomp lineReflection)).orientation = -sphere.orientation :=
  ofFraming_postcomp_orientation_of_det_neg (𝓡 3) _ DFraming.sphere lineReflection
    det_lineReflection_lt_zero

end Examples

end Manifold.DFramedThreeManifold.Sanity
