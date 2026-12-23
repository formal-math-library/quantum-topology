/-
Tests for the geometric nearness of hyperbolic manifolds of finite volume.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.ClosedSurface
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.GeometricNearness.CircleNearness
import Canon.Lemmas.Hyperbolic.GeometricNearness.ClosedSurfaceThick
import Canon.Lemmas.Hyperbolic.GeometricNearness.CompactNeighbour
import Canon.Lemmas.Hyperbolic.GeometricNearness.CuspQuotient
import Canon.Lemmas.Hyperbolic.GeometricNearness.DilationQuotient
import Canon.Lemmas.Hyperbolic.GeometricNearness.FiniteVolumeThree
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.GeometricNearness.Line
import Canon.Lemmas.Hyperbolic.GeometricNearness.Loops
import Canon.Lemmas.Hyperbolic.GeometricNearness.RayRegion
import Canon.Lemmas.Hyperbolic.GeometricNearness.Systole
import Canon.Lemmas.Hyperbolic.HausdorffVolumeStructure
import Canon.Lemmas.Hyperbolic.LineInterval
import Canon.Lemmas.Hyperbolic.ThricePuncturedSphereStructures
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Complement
import Canon.Lemmas.FurtherTheorems.GraphKnot.HyperbolicExterior

/-!
# Tests for geometric nearness

The examples are the closed hyperbolic manifolds of dimension 1, the circles, a closed
hyperbolic surface, a cusp in each dimension and the complement of the figure-eight knot, which is
complete of finite volume and not compact. Hyperbolic space of no dimension is of finite volume,
and an interval of the line is of finite volume and not complete.

* The thick and thin parts of a circle of length `L`, of a quotient of hyperbolic space and of a
  cusp; an annulus and the closed surface have thick parts neither empty nor everything.
* On the closed surface: the exact bound up to which all is thick, and what nearness then gives.
* The sets `U(M; ε₀, K)`: they contain the class of `M`, are empty for `ε₀ ≤ 0`, depend on the
  class only and are computed exactly on circles; below the systole of a closed manifold they
  hold only manifolds homeomorphic to it.
* The topology: the classes of the circles depend continuously on the length, no such class is
  an open point, and an open set separates two lengths. A bound on `ε₀` changes no open set, and
  the topological type of a closed surface is locally constant.
-/

namespace Hyperbolic.GeometricNearnessTests

open Set Topology Filter
open scoped ENNReal
open GeodesicCircle CompleteFiniteVolumeManifold FiniteVolumeHyperbolicManifold

variable {n : ℕ}

/-! ### Thick and thin parts -/

/-- The `ε`-thick part of the circle of length `L` is everything exactly when `ε ≤ L`. -/
theorem thickPart_circle_eq_univ_iff {L : ℝ} (hL : 0 < L) {ε : ℝ} :
    (hypStructure hL).thickPart ε = univ ↔ ε ≤ L := by
  refine ⟨fun h => not_lt.1 fun hlt => ?_, thickPart_eq_univ hL⟩
  rw [thickPart_eq_empty hL hlt] at h
  have h0 : proj L 0 ∈ (∅ : Set (QuotientManifold (group L))) := h ▸ mem_univ _
  exact h0

/-- The `ε`-thick part of the circle of length `L` is empty for `ε > L`. -/
theorem thickPart_circle_eq_empty {L : ℝ} (hL : 0 < L) {ε : ℝ} (h : L < ε) :
    (hypStructure hL).thickPart ε = ∅ :=
  thickPart_eq_empty hL h

/-- The circle of length `L` is all thin for `ε > L`. -/
theorem thinPart_circle_eq_univ {L : ℝ} (hL : 0 < L) {ε : ℝ} (h : L < ε) :
    (hypStructure hL).thinPart ε = univ := by
  have h1 := (hypStructure hL).thinPart_union_thickPart ε
  rwa [thickPart_eq_empty hL h, union_empty] at h1

/-- The two parts make up the manifold. -/
theorem thinPart_union_thickPart {M : Type*} [TopologicalSpace M] {d : ℕ}
    (S : ManifoldStructure d M) (ε : ℝ) : S.thinPart ε ∪ S.thickPart ε = univ :=
  S.thinPart_union_thickPart ε

/-- Every point is thick for some positive `ε`. -/
theorem exists_mem_thickPart {M : Type} [TopologicalSpace M] (S : ManifoldStructure (n + 1) M)
    (x : M) : ∃ ε > 0, x ∈ S.thickPart ε :=
  S.exists_mem_thickPart x

/-- In a quotient of hyperbolic space the point below `p` is thick exactly when the group moves
`p` by at least `ε`. -/
theorem mk_mem_thickPart_iff {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
    (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ), {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      γ ∈ Γ ∧ (γ '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (p : HalfSpaceModel n) (ε : ℝ) :
    QuotientManifold.mk Γ p ∈ (QuotientManifold.manifoldStructure hfree hpd).thickPart ε ↔
      ∀ g ∈ Γ, g ≠ 1 → ε ≤ dist p (g p) :=
  QuotientManifold.mk_mem_thickPart_iff hfree hpd

/-- On the annulus which is the quotient of the hyperbolic plane by a dilation some points are
thick and some are not, for one positive `ε`: the loops through the point decide, not the
shortest loop of the whole manifold. -/
theorem exists_thickPart_proper :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 2 M) (ε : ℝ),
      0 < ε ∧ (S.thickPart ε).Nonempty ∧ S.thickPart ε ≠ univ :=
  QuotientManifold.exists_thickPart_proper

/-- A cusp: in the quotient of hyperbolic space by a horizontal unit translation the point below
`p` is `ε`-thick exactly when `cosh ε ≤ 1 + 1 / (2 h²)`, `h` the height of `p`. So for every
positive `ε` the high part of the cusp is thin. -/
theorem exists_cusp_thickPart (n : ℕ) :
    ∃ (τ : HalfSpaceModel (n + 1) ≃ᵢ HalfSpaceModel (n + 1))
      (S : ManifoldStructure (n + 2) (QuotientManifold (Subgroup.zpowers τ))),
      ∀ (p : HalfSpaceModel (n + 1)) (ε : ℝ), 0 ≤ ε →
        (QuotientManifold.mk _ p ∈ S.thickPart ε ↔
          Real.cosh ε ≤ 1 + 1 / (2 * p.height ^ 2)) :=
  QuotientManifold.exists_cusp_thickPart n

/-! ### Manifolds of finite volume -/

/-- The hyperbolic line is not complete of finite volume. -/
theorem not_isCompleteOfFiniteVolume_line :
    ¬ ManifoldStructure.IsCompleteOfFiniteVolume (n := 0) (Space.selfStructure 1) :=
  fun h => ManifoldStructure.not_hasFiniteVolume_selfStructure_one h.2

/-- The hyperbolic line is not of finite volume. -/
theorem not_hasFiniteVolume_line :
    ¬ ManifoldStructure.HasFiniteVolume (n := 0) (Space.selfStructure 1) :=
  ManifoldStructure.not_hasFiniteVolume_selfStructure_one

/-- An open interval of the hyperbolic line is of finite volume. -/
theorem hasFiniteVolume_interval :
    ManifoldStructure.HasFiniteVolume (n := 0) LineInterval.hypStructure :=
  LineInterval.exists_finite_cover

/-- An open interval of the hyperbolic line is not complete of finite volume, as it is not
complete. -/
theorem not_isCompleteOfFiniteVolume_interval :
    ¬ ManifoldStructure.IsCompleteOfFiniteVolume (n := 0) LineInterval.hypStructure :=
  fun h => LineInterval.not_completeSpace h.1

/-- An open subset of the line of infinite length, as it stands, is not of finite volume. -/
theorem not_hasFiniteVolume_openStructure {U : Set (Space 1)} (hU : IsOpen U)
    (hlen : MeasureTheory.volume (logHeight '' U) = ⊤) :
    ¬ ManifoldStructure.HasFiniteVolume (n := 0) (Space.openStructure hU) :=
  ManifoldStructure.not_hasFiniteVolume_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
    ((congrArg (fun B : Set (Space 1) => MeasureTheory.volume (logHeight '' B))
      Subtype.range_coe).trans hlen)

/-- The ray of the line of heights above 1 is not of finite volume: `∫ dx / x` diverges at `∞`. -/
theorem not_hasFiniteVolume_upperRay :
    ¬ ManifoldStructure.HasFiniteVolume (n := 0)
      (Space.openStructure (d := 1) (U := {p : HalfSpaceModel 0 | 1 < p.height})
        (isOpen_lt continuous_const HalfSpaceModel.continuous_height)) := by
  refine not_hasFiniteVolume_openStructure _ (top_le_iff.1 ?_)
  rw [← Real.volume_Ioi (a := 0)]
  refine MeasureTheory.measure_mono fun u hu => ⟨linePoint u, ?_, logHeight_linePoint u⟩
  change 1 < (linePoint u).height
  refine (Real.log_pos_iff (linePoint u).2.le).1 ?_
  exact hu.trans_eq (logHeight_linePoint u).symm

/-- The ray of the line of heights below 1 is not of finite volume: `∫ dx / x` diverges at 0. -/
theorem not_hasFiniteVolume_lowerRay :
    ¬ ManifoldStructure.HasFiniteVolume (n := 0)
      (Space.openStructure (d := 1) (U := {p : HalfSpaceModel 0 | p.height < 1})
        (isOpen_lt HalfSpaceModel.continuous_height continuous_const)) := by
  refine not_hasFiniteVolume_openStructure _ (top_le_iff.1 ?_)
  rw [← Real.volume_Iio (a := 0)]
  refine MeasureTheory.measure_mono fun u hu => ⟨linePoint u, ?_, logHeight_linePoint u⟩
  change (linePoint u).height < 1
  refine (Real.log_neg_iff (linePoint u).2).1 ?_
  exact (logHeight_linePoint u).trans_lt hu

/-- In every dimension a hyperbolic manifold is of finite volume exactly when the Hausdorff measure
of this dimension, for the distance given by the lengths of its paths, is finite. -/
theorem hasFiniteVolume_iff_hausdorffVolume_lt_top {M : Type*} [EMetricSpace M]
    (S : ManifoldStructure (n + 1) M) (hS : ∀ x y : M, edist x y = S.pathEDist x y) :
    S.HasFiniteVolume ↔ hausdorffVolume (n + 1) M < ⊤ :=
  S.hasFiniteVolume_iff_hausdorffVolume_lt_top hS

/-- Hyperbolic space of every dimension is not of finite volume. -/
theorem not_hasFiniteVolume_space (n : ℕ) :
    ¬ (Space.selfStructure (n + 1)).HasFiniteVolume :=
  RefAgreement.Mostow.not_hasFiniteTotalVolume_selfStructure n

/-- A cusp in dimension at least 2: the part above height 1 over an open set `A`, as it stands, is
of finite volume exactly when `A` has finite area. -/
theorem hasFiniteVolume_cusp_iff (hn : 0 < n) {A : Set (Fin n → ℝ)} (hA : IsOpen A) :
    ∃ hU : IsOpen {p : HalfSpaceModel n | (fun i => p.1 (Fin.castSucc i)) ∈ A ∧ 1 < p.height},
      (Space.openStructure (d := n + 1) hU).HasFiniteVolume ↔ MeasureTheory.volume A < ⊤ := by
  refine ⟨RefAgreement.Mostow.isOpen_cusp hA,
    (RefAgreement.Mostow.hasFiniteTotalVolume_openStructure_iff _).trans ?_⟩
  have himg : Space.coord '' (Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
      (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)}) =
      {z | (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)} :=
    image_preimage_eq_of_subset fun z hz =>
      ⟨(⟨z, one_pos.trans (And.right hz)⟩ : HalfSpaceModel n), rfl⟩
  have h := RefAgreement.Mostow.volume_cusp hn hA.measurableSet
  rw [← himg] at h
  refine (Iff.of_eq (congrArg (· < ⊤) h)).trans
    ⟨fun h => lt_top_iff_ne_top.2 fun htop => h.ne ?_,
      fun h => ENNReal.div_lt_top h.ne (Nat.cast_ne_zero.2 hn.ne')⟩
  rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

/-- The volume of this part is the area of `A` over `n`: in dimension 3 half the area. -/
theorem volume_cusp {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    (MeasureTheory.volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((z (Fin.last 2)) ^ 3)⁻¹)
        {z | (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last 2)} =
      MeasureTheory.volume A / 2 :=
  RefAgreement.Mostow.volume_cusp two_pos hA

/-- In every dimension the points near the lower end of a vertical geodesic, at heights below 1,
form an open set that, as it stands, is not of finite volume, though it is bounded in `ℝⁿ⁺¹`. -/
theorem not_hasFiniteVolume_ray (n : ℕ) :
    ∃ hU : IsOpen {p : HalfSpaceModel n | p.height < 1 ∧
        ∀ i : Fin n, 1 < p.1 i.castSucc ∧ p.1 i.castSucc < 1 + p.height},
      ¬ (Space.openStructure (d := n + 1) hU).HasFiniteVolume :=
  Space.exists_isOpen_rayRegion_not_hasFiniteVolume n

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]

/-- A quotient of hyperbolic 3-space has finite volume exactly when the volume of a fundamental
domain is finite. -/
theorem hasFiniteVolume_iff_volume_lt_top (S : CompleteStructure X) :
    (ManifoldStructure.ofCovering S.isIsometricCovering_proj).HasFiniteVolume ↔ S.volume < ⊤ :=
  S.hasFiniteVolume_ofCovering_iff

/-- It is then complete of finite volume. -/
theorem isCompleteOfFiniteVolume_iff_volume_lt_top (S : CompleteStructure X) :
    (ManifoldStructure.ofCovering S.isIsometricCovering_proj).IsCompleteOfFiniteVolume ↔
      S.volume < ⊤ :=
  ⟨fun h => S.hasFiniteVolume_ofCovering_iff.1 h.2,
    S.isCompleteOfFiniteVolume_of_volume_lt_top⟩

end

/-- The sphere with three punctures, the plane without `0` and `1` with the structure of the level
two covering, is complete of finite volume, and it is not compact. -/
theorem isCompleteOfFiniteVolume_thricePuncturedSphere :
    (ManifoldStructure.ofCovering
      ThricePuncturedSphere.isIsometricCovering_proj).IsCompleteOfFiniteVolume (n := 1) ∧
      ¬ CompactSpace Surface.PointPush.twicePuncturedPlane :=
  ⟨ThricePuncturedSphere.isCompleteOfFiniteVolume,
    ThricePuncturedSphere.not_compactSpace_twicePuncturedPlane⟩

/-- The complement of the figure-eight knot, which is not compact, is a complete hyperbolic
3-manifold of finite volume. -/
theorem exists_isCompleteOfFiniteVolume_figureEight :
    (∃ S : ManifoldStructure 3 ↥Knot.figureEight.toSphere.complement,
      S.IsCompleteOfFiniteVolume) ∧
      ¬ CompactSpace ↥Knot.figureEight.toSphere.complement := by
  obtain ⟨S, -, hv⟩ := FurtherTheorems.FigureEight.exists_completeStructure
    (K := Knot.figureEight.toSphere) (.refl _)
  have := S.manifoldStructure.t2Space
  have := S.manifoldStructure.secondCountableTopology
  exact ⟨⟨_, S.isCompleteOfFiniteVolume_of_volume_lt_top (hv ▸ ENNReal.ofReal_lt_top)⟩,
    FurtherTheorems.GraphKnot.not_compactSpace_complement _⟩

/-- A connected hyperbolic 3-manifold that is complete and of finite volume: a quotient by a
congruence subgroup of the Picard group. -/
theorem exists_isCompleteOfFiniteVolume_three :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume :=
  let ⟨M, t, S, h, h', _⟩ := Hyperbolic.exists_isCompleteOfFiniteVolume
  ⟨M, t, S, h, h'⟩

/-- A closed hyperbolic surface is a member of the set of finite-volume manifolds of dimension
2. -/
noncomputable def closedSurface : CompleteFiniteVolumeManifold 1 :=
  ⟨⟨QuotientManifold ClosedSurface.group, inferInstance, ClosedSurface.manifoldStructure⟩,
    inferInstance, ManifoldStructure.isCompleteOfFiniteVolume_of_compactSpace _⟩

/-! ### A closed surface -/

/-- Every point of the closed surface is `ε`-thick exactly when `cosh ε ≤ 199`: the shortest
closed geodesic has the length `arcosh 199`. -/
theorem thickPart_closedSurface_eq_univ_iff {ε : ℝ} (hε : 0 ≤ ε) :
    closedSurface.hyperbolicStructure.thickPart ε = univ ↔ Real.cosh ε ≤ 199 :=
  ClosedSurface.thickPart_eq_univ_iff hε

/-- For one `ε > 0` the thick part of the closed surface, a manifold of finite volume, is neither
empty nor everything. -/
theorem exists_thickPart_closedSurface_proper :
    ∃ ε > 0, (closedSurface.hyperbolicStructure.thickPart ε).Nonempty ∧
      closedSurface.hyperbolicStructure.thickPart ε ≠ univ :=
  ClosedSurface.exists_thickPart_proper

/-- For large `ε` the closed surface is thin everywhere. -/
theorem exists_thickPart_closedSurface_eq_empty :
    ∃ c : ℝ, ∀ ε, c < ε → closedSurface.hyperbolicStructure.thickPart ε = ∅ :=
  ClosedSurface.exists_thickPart_eq_empty

/-- For `cosh ε > 199` a compact manifold all of which is `ε`-thick is not `(ε, K)`-near the
closed surface, whatever `K`: the thin points of the surface have to be matched. -/
theorem not_isNear_closedSurface (N : CompleteFiniteVolumeManifold 1) [CompactSpace N.Carrier]
    {ε K : ℝ} (hε : 0 ≤ ε) (h199 : 199 < Real.cosh ε)
    (hN : N.hyperbolicStructure.thickPart ε = univ) :
    ¬ ManifoldStructure.IsNear ε K N.hyperbolicStructure closedSurface.hyperbolicStructure := by
  intro H
  have : ConnectedSpace N.Carrier := N.2.1
  have : ConnectedSpace closedSurface.Carrier := closedSurface.2.1
  exact not_le.2 h199 ((thickPart_closedSurface_eq_univ_iff hε).1 (H.thickPart_eq_univ hN))

/-- Two circles are isometric exactly when they have the same length. -/
theorem isometric_circle_iff {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') :
    ClassUpToIsometry.mk (manifold L hL) = ClassUpToIsometry.mk (manifold L' hL') ↔ L = L' := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  obtain ⟨f, hf⟩ := ClassUpToIsometry.mk_eq_mk.1 h
  have key : ∀ ε, ε ≤ L → ε ≤ L' := fun ε hε => by
    refine (thickPart_circle_eq_univ_iff hL').1 ?_
    have := ManifoldStructure.image_thickPart hf ε
    rw [show (manifold L hL).hyperbolicStructure.thickPart ε = univ from thickPart_eq_univ hL hε,
      image_univ, f.surjective.range_eq] at this
    exact this.symm
  refine le_antisymm (key L le_rfl) (not_lt.1 fun hlt => ?_)
  have := ManifoldStructure.image_thickPart hf L'
  rw [show (manifold L hL).hyperbolicStructure.thickPart L' = ∅ from thickPart_eq_empty hL hlt,
    image_empty, show (manifold L' hL').hyperbolicStructure.thickPart L' = univ from
      thickPart_eq_univ hL' le_rfl] at this
  have h0 : proj L' 0 ∈ (∅ : Set (QuotientManifold (group L'))) := this.symm ▸ mem_univ _
  exact h0

/-! ### The sets `U(M; ε₀, K)` -/

/-- The class of `M` is in `U(M; ε₀, K)` for `ε₀ > 0` and `K ≥ 1`. -/
theorem mk_mem_geometricNhd_self (M : CompleteFiniteVolumeManifold n) {ε₀ K : ℝ} (hε₀ : 0 < ε₀)
    (hK : 1 ≤ K) : ClassUpToIsometry.mk M ∈ geometricNhd M ε₀ K := by
  have : ConnectedSpace M.Carrier := M.2.1
  obtain ⟨x⟩ := (inferInstance : ConnectedSpace M.Carrier).toNonempty
  obtain ⟨r, hr, hx⟩ := M.hyperbolicStructure.exists_mem_thickPart x
  exact mk_mem_geometricNhd.2 ⟨min r ε₀, lt_min hr hε₀, min_le_right _ _,
    ⟨x, ManifoldStructure.thickPart_anti _ (min_le_left _ _) hx⟩,
    ManifoldStructure.IsNear.refl _ _ hK⟩

/-- Below the systole of a closed manifold only manifolds of its topological type are near it: no
manifold with a cusp is. -/
theorem nonempty_homeomorph_of_mem_geometricNhd {M N : CompleteFiniteVolumeManifold n}
    [CompactSpace M.Carrier] {c ε₀ K : ℝ}
    (hM : M.hyperbolicStructure.thickPart c = univ) (hc : ε₀ ≤ c)
    (h : ClassUpToIsometry.mk N ∈ geometricNhd M ε₀ K) : Nonempty (N.Carrier ≃ₜ M.Carrier) := by
  have : ConnectedSpace M.Carrier := M.2.1
  have : ConnectedSpace N.Carrier := N.2.1
  obtain ⟨ε, -, hle, -, H⟩ := mk_mem_geometricNhd.1 h
  exact H.nonempty_homeomorph (univ_subset_iff.1
    (hM.symm.subset.trans (ManifoldStructure.thickPart_anti _ (hle.trans hc))))

/-- For `ε₀ ≤ 0` the set is empty. -/
theorem geometricNhd_of_nonpos (M : CompleteFiniteVolumeManifold n) {ε₀ : ℝ} (h : ε₀ ≤ 0)
    (K : ℝ) : geometricNhd M ε₀ K = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, hε, hle, _⟩ => (hε.trans_le (hle.trans h)).false

/-- The set depends on the isometry class only. -/
theorem geometricNhd_eq_of_mk_eq {M M' : CompleteFiniteVolumeManifold n}
    (h : ClassUpToIsometry.mk M = ClassUpToIsometry.mk M') (ε₀ K : ℝ) :
    geometricNhd M ε₀ K = geometricNhd M' ε₀ K :=
  geometricNhd_congr (ClassUpToIsometry.mk_eq_mk.1 h) ε₀ K

/-- On a closed surface, with `ε₀` small enough that the thick part is not empty, `K` below 1 is
too small: the class of the surface is not in its own set. -/
theorem exists_mk_closedSurface_notMem :
    ∃ ε₀ > 0, ∀ K, 0 < K → K < 1 →
      ClassUpToIsometry.mk closedSurface ∉ geometricNhd closedSurface ε₀ K := by
  obtain ⟨x⟩ := (inferInstance : ConnectedSpace (QuotientManifold ClosedSurface.group)).toNonempty
  obtain ⟨r, hr, hx⟩ := ClosedSurface.manifoldStructure.exists_mem_thickPart (n := 1) x
  refine ⟨r, hr, fun K hK0 hK1 h => ?_⟩
  obtain ⟨ε, -, hle, -, e, -, -, -, -, hbl⟩ := mk_mem_geometricNhd.1 h
  obtain ⟨φ, -, ψ, -, -, -, -, hv⟩ := hbl x (ManifoldStructure.thickPart_anti _ hle hx)
  obtain ⟨h1, h2⟩ := hv (EuclideanSpace.single (Fin.last 1) 1)
  have hpos : 0 < Space.tangentNorm (φ x) (EuclideanSpace.single (Fin.last 1) 1) := by
    rw [Space.tangentNorm_eq, PiLp.norm_single, norm_one]
    exact one_div_pos.2 (Space.toHalfSpaceModel (φ x)).2
  have := le_of_mul_le_mul_right (h1.trans h2) hpos
  rw [inv_le_iff_one_le_mul₀ hK0] at this
  nlinarith

/-- Geometric nearness of circles, exactly: the circle of length `L'` is in `U` of the circle of
length `L` when the quotients of the lengths are at most `K`. Circles that are thin everywhere
are not near for that reason. -/
theorem mk_circle_mem_geometricNhd_iff {L L' ε₀ K : ℝ} (hL : 0 < L) (hL' : 0 < L') (hε₀ : 0 < ε₀)
    (hK : 0 < K) :
    ClassUpToIsometry.mk (manifold L' hL') ∈ geometricNhd (manifold L hL) ε₀ K ↔
      L ≤ K * L' ∧ L' ≤ K * L := by
  rw [mk_mem_geometricNhd]
  constructor
  · rintro ⟨ε, hε, hle, hne, H⟩
    change ManifoldStructure.IsNear ε K (hypStructure hL') (hypStructure hL) at H
    rcases (isNear_iff hL' hL hK).1 H with ⟨-, h2⟩ | ⟨-, -, h1, h2⟩
    · rw [show (manifold L hL).hyperbolicStructure.thickPart ε = ∅ from
        thickPart_eq_empty hL h2] at hne
      exact absurd hne not_nonempty_empty
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨min ε₀ (min L L'), lt_min hε₀ (lt_min hL hL'), min_le_left _ _,
      ⟨proj L 0, ?_⟩, (isNear_iff hL' hL hK).2 (Or.inr ⟨?_, ?_, h2, h1⟩)⟩
    · rw [show (manifold L hL).hyperbolicStructure.thickPart (min ε₀ (min L L')) = univ from
        thickPart_eq_univ hL ((min_le_right _ _).trans (min_le_left _ _))]
      exact mem_univ _
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)

/-- The upper bound on the differential matters: a circle five times as long is not near. -/
theorem mk_long_circle_notMem :
    ClassUpToIsometry.mk (manifold 5 (by norm_num)) ∉
      geometricNhd (manifold 1 one_pos) 1 2 := by
  rw [mk_circle_mem_geometricNhd_iff _ _ one_pos two_pos]
  norm_num

/-- The lower bound on the differential matters: a circle five times as short is not near. -/
theorem mk_short_circle_notMem :
    ClassUpToIsometry.mk (manifold 1 one_pos) ∉
      geometricNhd (manifold 5 (by norm_num)) 1 2 := by
  rw [mk_circle_mem_geometricNhd_iff _ _ one_pos two_pos]
  norm_num

/-- The thick part must be carried onto the thick part: with `ε₀ = 3` a circle of length 1,
whose thick part is empty for `1 < ε`, is not near one of length 5. -/
theorem mk_thin_circle_notMem :
    ClassUpToIsometry.mk (manifold 1 one_pos) ∉
      geometricNhd (manifold 5 (by norm_num)) 3 2 := by
  rw [mk_circle_mem_geometricNhd_iff _ _ three_pos two_pos]
  norm_num

/-- Thin everywhere, two circles are not near for that reason alone: with `ε₀ = 6`, above both
lengths, the quotient 5 of the lengths still counts. -/
theorem mk_short_circles_notMem :
    ClassUpToIsometry.mk (manifold 1 one_pos) ∉
      geometricNhd (manifold 5 (by norm_num)) 6 2 := by
  rw [mk_circle_mem_geometricNhd_iff _ _ (by norm_num) two_pos]
  norm_num

/-- With `ε₀` at most the length of the circle no thick part in question is empty, as the whole
circle is `ε`-thick for every `ε ≤ L`: the set is then given by nearness alone. -/
theorem mk_mem_geometricNhd_circle_iff_isNear {L : ℝ} (hL : 0 < L) {ε₀ K : ℝ} (hε₀ : ε₀ ≤ L)
    (N : CompleteFiniteVolumeManifold 0) :
    ClassUpToIsometry.mk N ∈ geometricNhd (manifold L hL) ε₀ K ↔
      ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧
        ManifoldStructure.IsNear ε K N.hyperbolicStructure (hypStructure hL) := by
  rw [mk_mem_geometricNhd]
  refine exists_congr fun ε => and_congr_right fun _ => and_congr_right fun hle =>
    ⟨fun h => h.2, fun h => ⟨⟨proj L 0, ?_⟩, h⟩⟩
  exact (thickPart_eq_univ hL (hle.trans hε₀)).symm.subset (mem_univ _)

/-- The same on the closed surface, for `ε₀` up to the systole `arcosh 199`. -/
theorem mk_mem_geometricNhd_closedSurface_iff_isNear {ε₀ K : ℝ}
    (hε₀ : Real.cosh ε₀ ≤ 199) (N : CompleteFiniteVolumeManifold 1) :
    ClassUpToIsometry.mk N ∈ geometricNhd closedSurface ε₀ K ↔
      ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧
        ManifoldStructure.IsNear ε K N.hyperbolicStructure closedSurface.hyperbolicStructure := by
  rw [mk_mem_geometricNhd]
  refine exists_congr fun ε => and_congr_right fun hε => and_congr_right fun hle =>
    ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : ConnectedSpace closedSurface.Carrier := closedSurface.2.1
  rw [(thickPart_closedSurface_eq_univ_iff hε.le).2
    ((Real.cosh_le_cosh.2 (by rw [abs_of_pos hε, abs_of_pos (hε.trans_le hle)]; exact hle)).trans
      hε₀)]
  exact univ_nonempty

/-- For one `ε` the surface is near itself with a thick part that is neither empty nor
everything. -/
theorem exists_mk_closedSurface_mem_proper :
    ∃ ε > 0, closedSurface.hyperbolicStructure.thickPart ε ≠ univ ∧
      ClassUpToIsometry.mk closedSurface ∈ geometricNhd closedSurface ε 1 := by
  obtain ⟨ε, hε, hne, hproper⟩ := exists_thickPart_closedSurface_proper
  exact ⟨ε, hε, hproper, mk_mem_geometricNhd.2
    ⟨ε, hε, le_rfl, hne, ManifoldStructure.IsNear.refl _ _ le_rfl⟩⟩

/-- For circles, nearness to within `K = 1` is isometry. -/
theorem mk_circle_mem_geometricNhd_one_iff {L L' ε₀ : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hε₀ : 0 < ε₀) :
    ClassUpToIsometry.mk (manifold L' hL') ∈ geometricNhd (manifold L hL) ε₀ 1 ↔
      ClassUpToIsometry.mk (manifold L' hL') = ClassUpToIsometry.mk (manifold L hL) := by
  rw [mk_circle_mem_geometricNhd_iff hL hL' hε₀ one_pos, isometric_circle_iff hL' hL, one_mul,
    one_mul]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-! ### The topology -/

/-- A bound `μ > 0` on `ε₀`, such as the Margulis constant, gives the same open sets. -/
theorem isOpen_iff_of_bound {μ : ℝ} (hμ : 0 < μ) (O : Set (ClassUpToIsometry n)) :
    IsOpen O ↔ ∀ M, ClassUpToIsometry.mk M ∈ O →
      ∃ ε₀ K : ℝ, 0 < ε₀ ∧ ε₀ < μ ∧ 1 < K ∧ geometricNhd M ε₀ K ⊆ O := by
  refine ⟨fun hO M hM => ?_, fun h M hM => ?_⟩
  · obtain ⟨ε₀, K, hε₀, hK, hsub⟩ := hO M hM
    exact ⟨min ε₀ (μ / 2), K, lt_min hε₀ (half_pos hμ),
      (min_le_right _ _).trans_lt (half_lt_self hμ), hK,
      (geometricNhd_mono_left M (min_le_left _ _) K).trans hsub⟩
  · obtain ⟨ε₀, K, hε₀, -, hK, hsub⟩ := h M hM
    exact ⟨ε₀, K, hε₀, hK, hsub⟩

/-- In dimension 2 the topological type of a closed surface is locally constant: for
`cosh ε₀ ≤ 199` the set `U(M; ε₀, K)` of the closed surface holds only surfaces homeomorphic to
it. -/
theorem nonempty_homeomorph_of_mem_closedSurface {N : CompleteFiniteVolumeManifold 1} {ε₀ K : ℝ}
    (hε₀ : 0 ≤ ε₀) (h199 : Real.cosh ε₀ ≤ 199)
    (h : ClassUpToIsometry.mk N ∈ geometricNhd closedSurface ε₀ K) :
    Nonempty (N.Carrier ≃ₜ closedSurface.Carrier) := by
  have : CompactSpace closedSurface.Carrier :=
    inferInstanceAs (CompactSpace (QuotientManifold ClosedSurface.group))
  exact nonempty_homeomorph_of_mem_geometricNhd
    ((thickPart_closedSurface_eq_univ_iff hε₀).2 h199) le_rfl h

/-- The classes of the surfaces homeomorphic to the closed surface form a neighbourhood of its
class. -/
theorem isOpen_setOf_homeomorph_closedSurface :
    IsOpen {x : ClassUpToIsometry 1 | ∃ N, ClassUpToIsometry.mk N = x ∧
      Nonempty (N.Carrier ≃ₜ QuotientManifold ClosedSurface.group)} :=
  isOpen_setOf_homeomorph 1 _

/-- The class of the circle depends continuously on its length. -/
theorem tendsto_mk_circle {L : ℝ} (hL : 0 < L) :
    Tendsto (fun t => ClassUpToIsometry.mk
        (manifold (L * Real.exp t) (mul_pos hL (Real.exp_pos t))))
      (𝓝 0) (𝓝 (ClassUpToIsometry.mk (manifold L hL))) := by
  refine tendsto_nhds.2 fun O hO hmem => ?_
  obtain ⟨ε₀, K, hε₀, hK, hsub⟩ := hO _ hmem
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t < K ∧ Real.exp (-t) < K := by
    refine Eventually.and ?_ ?_
    · exact (Real.continuous_exp.tendsto 0).eventually (gt_mem_nhds (by rwa [Real.exp_zero]))
    · exact ((Real.continuous_exp.comp continuous_neg).tendsto 0).eventually
        (gt_mem_nhds (by simpa using hK))
  filter_upwards [h1] with t ⟨ht1, ht2⟩
  refine hsub ((mk_circle_mem_geometricNhd_iff hL _ hε₀ (by linarith)).2 ⟨?_, ?_⟩)
  · have h3 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_pos hL (Real.exp_pos t), mul_le_mul_of_nonneg_left ht2.le
      (mul_pos hL (Real.exp_pos t)).le]
  · rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left ht1.le hL.le

/-- The class of a circle is not an open point. -/
theorem not_isOpen_singleton_circle {L : ℝ} (hL : 0 < L) :
    ¬ IsOpen ({ClassUpToIsometry.mk (manifold L hL)} : Set (ClassUpToIsometry 0)) := by
  intro hO
  have h := ((tendsto_mk_circle hL).eventually (hO.mem_nhds rfl)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, ht, htpos⟩ := (h.and self_mem_nhdsWithin).exists
  have heq := (isometric_circle_iff _ hL).1 ht
  have : Real.exp t = 1 := by
    have := heq
    rwa [mul_eq_left₀ hL.ne'] at this
  rw [Real.exp_eq_one_iff] at this
  exact absurd this (ne_of_gt htpos)

/-- An open set of classes holds the circle of length 5 and not that of length 1. -/
theorem exists_isOpen_separating :
    ∃ O : Set (ClassUpToIsometry 0), IsOpen O ∧
      ClassUpToIsometry.mk (manifold 5 (by norm_num)) ∈ O ∧
      ClassUpToIsometry.mk (manifold 1 one_pos) ∉ O := by
  refine ⟨_, isOpen_setOf_no_short_loop (c := 2) two_pos,
    ⟨_, rfl, compactSpace (by norm_num), 5, by norm_num,
      thickPart_eq_univ (by norm_num : (0 : ℝ) < 5) le_rfl⟩, ?_⟩
  rintro ⟨M, hM, -, c', hc', hthick⟩
  obtain ⟨f, hf⟩ := ClassUpToIsometry.mk_eq_mk.1 hM
  have := ManifoldStructure.image_thickPart hf c'
  rw [hthick, image_univ, f.surjective.range_eq] at this
  have h1 := (thickPart_circle_eq_univ_iff one_pos).1 this.symm
  linarith

end Hyperbolic.GeometricNearnessTests
