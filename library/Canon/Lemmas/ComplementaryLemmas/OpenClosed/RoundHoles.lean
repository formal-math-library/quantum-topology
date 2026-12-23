/-
Discs with round holes as open-closed surfaces.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.Links2.Manifold.DomainInterior
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.PlanarDomain.Region
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Discs with round holes

The closed unit disc less the interiors of finitely many disjoint round discs is a smooth surface
with boundary.  With the orientation of the plane, with the circles about the holes as incoming
and the unit circle as outgoing closed string boundary, it is an open-closed surface.

## Main definitions and results

* `ComplementaryLemmas.DiscHoles m`: the positions of `m` disjoint round holes.
* `ComplementaryLemmas.DiscHoles.surface`: the open-closed surface.
* `ComplementaryLemmas.DiscHoles.isEnumeration_surface`: its string boundaries.
-/

open Set Module Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The positions of `m` disjoint round holes in the unit disc. -/
structure DiscHoles (m : ℕ) where
  /-- The centres of the holes. -/
  centre : Fin m → ℂ
  /-- The radii of the holes. -/
  radius : Fin m → ℝ
  radius_pos : ∀ i, 0 < radius i
  norm_add_lt : ∀ i, ‖centre i‖ + radius i < 1
  add_lt_norm_sub : ∀ i j, i ≠ j → radius i + radius j < ‖centre i - centre j‖

namespace DiscHoles

variable {m : ℕ} (D : DiscHoles m)

/-- The closed unit disc without the open holes. -/
def region : Set ℂ := PlanarDomain.region D.centre D.radius

/-- Membership in the disc with holes. -/
theorem mem_region {z : ℂ} : z ∈ D.region ↔ ‖z‖ ≤ 1 ∧ ∀ i, D.radius i ≤ ‖z - D.centre i‖ :=
  Iff.rfl

/-- The inner points of the disc with holes. -/
theorem mem_interior_region {z : ℂ} :
    z ∈ interior D.region ↔ ‖z‖ < 1 ∧ ∀ i, D.radius i < ‖z - D.centre i‖ := by
  rw [region, PlanarDomain.interior_region D.radius_pos]
  rfl

/-- A point on the unit circle is off the closed holes. -/
theorem radius_lt_of_norm_eq {z : ℂ} (hz : ‖z‖ = 1) (i : Fin m) :
    D.radius i < ‖z - D.centre i‖ := by
  have h := norm_sub_norm_le z (D.centre i)
  have := D.norm_add_lt i
  linarith

/-- A point on the circle about a hole is inside the unit disc. -/
theorem norm_lt_of_norm_sub_eq {z : ℂ} {i : Fin m} (hz : ‖z - D.centre i‖ = D.radius i) :
    ‖z‖ < 1 := by
  have h := norm_le_norm_sub_add z (D.centre i)
  have := D.norm_add_lt i
  linarith

/-- A point on the circle about a hole is off the other closed holes. -/
theorem radius_lt_of_norm_sub_eq {z : ℂ} {i j : Fin m} (hz : ‖z - D.centre i‖ = D.radius i)
    (hij : i ≠ j) : D.radius j < ‖z - D.centre j‖ := by
  have h := D.add_lt_norm_sub i j hij
  have h1 := norm_sub_le_norm_sub_add_norm_sub (D.centre i) z (D.centre j)
  rw [norm_sub_rev (D.centre i) z] at h1
  linarith

/-- The squared distance to a point has nonzero differential at the other points. -/
theorem fderiv_ne_zero {a b : ℝ} (hb : b ≠ 0) {c x : ℂ} (hx : x ≠ c) :
    fderiv ℝ (fun z : ℂ => a + b * ‖z - c‖ ^ 2) x ≠ 0 := by
  have h1 := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq).const_mul b).const_add a
  intro h
  have h2 : b * (2 * inner ℝ (x - c) (x - c)) = 0 := by
    have h0 := DFunLike.congr_fun (h1.fderiv.symm.trans h) (x - c)
    simpa only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      zero_apply, Nat.cast_ofNat, id_eq] using h0
  rw [real_inner_self_eq_norm_sq] at h2
  have h3 : 0 < ‖x - c‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) 2
  exact mul_ne_zero hb (mul_pos two_pos h3).ne' h2

/-- The squared distance to a point is smooth. -/
theorem contDiff_sq (a b : ℝ) (c : ℂ) : ContDiff ℝ ∞ fun z : ℂ => a + b * ‖z - c‖ ^ 2 :=
  contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

/-- Every point of the disc with holes has a smooth chart. -/
theorem exists_chart (x : D.region) : ∃ c : DomainChart (𝓡∂ 2) D.region, (x : ℂ) ∈ c.source := by
  obtain ⟨h1, h2⟩ := D.mem_region.1 x.2
  rcases h1.eq_or_lt with hn | hn
  · -- the unit circle
    refine DomainChart.exists_of_regular Complex.finrank_real_complex
      (O := ⋂ i, {z : ℂ | D.radius i < ‖z - D.centre i‖})
      (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      (mem_iInter.2 (D.radius_lt_of_norm_eq hn)) (contDiff_sq 1 (-1) 0).contDiffOn
      (fderiv_ne_zero (by norm_num) fun h => by simp [h] at hn) fun y hy => ?_
    rw [D.mem_region, sub_zero, and_iff_left fun i => le_of_lt (mem_iInter.1 hy i),
      neg_one_mul, ← sub_eq_add_neg, sub_nonneg, sq_le_one_iff₀ (norm_nonneg y)]
  · by_cases hi : ∃ i, ‖(x : ℂ) - D.centre i‖ = D.radius i
    · -- the circle about a hole
      obtain ⟨i, hi⟩ := hi
      refine DomainChart.exists_of_regular Complex.finrank_real_complex
        (O := {z : ℂ | ‖z‖ < 1} ∩ ⋂ j : {j // j ≠ i}, {z : ℂ | D.radius j < ‖z - D.centre j‖})
        ((isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
        ⟨hn, mem_iInter.2 fun j => D.radius_lt_of_norm_sub_eq hi j.2.symm⟩
        (contDiff_sq (-D.radius i ^ 2) 1 (D.centre i)).contDiffOn
        (fderiv_ne_zero one_ne_zero fun h => ?_) fun y hy => ?_
      · rw [h, sub_self, norm_zero] at hi
        exact (D.radius_pos i).ne hi
      · rw [one_mul, neg_add_eq_sub, sub_nonneg, sq_le_sq₀ (D.radius_pos i).le (norm_nonneg _)]
        refine ⟨fun h => h.2 i, fun h => ⟨le_of_lt hy.1, fun j => ?_⟩⟩
        rcases eq_or_ne j i with rfl | hj
        · exact h
        · exact le_of_lt (mem_iInter.1 hy.2 ⟨j, hj⟩)
    · push Not at hi
      exact DomainChart.exists_of_mem_interior Complex.finrank_real_complex
        (D.mem_interior_region.2 ⟨hn, fun i => lt_of_le_of_ne (h2 i) (hi i).symm⟩)

/-- The atlas of the disc with holes. -/
instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) D.region :=
  DomainChart.chartedSpace D.exists_chart

/-- The disc with holes is a smooth surface with boundary. -/
instance isManifold : IsManifold (𝓡∂ 2) ∞ D.region := DomainChart.isManifold D.exists_chart

/-- The disc with holes is a surface of class `C¹`. -/
instance isManifold_one : IsManifold (𝓡∂ 2) 1 D.region := IsManifold.of_le (n := ∞) (by simp)

/-- The disc with holes is compact. -/
instance compactSpace : CompactSpace D.region :=
  isCompact_iff_compactSpace.1 (PlanarDomain.isCompact_region _ _)

/-- The disc with holes is a smooth domain of the plane. -/
theorem isSmoothDomain_val : IsSmoothDomain (𝓡∂ 2) (Subtype.val : D.region → ℂ) :=
  DomainChart.isSmoothDomain D.exists_chart

/-- The dimension of the model of a surface is that of the plane. -/
theorem finrank_eq : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℂ :=
  finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm

/-- The orientation of the disc with holes as a part of the plane. -/
def orientation : Manifold.Orientation (𝓡∂ 2) D.region :=
  PlanarDomain.planeOrientation.comap Subtype.val
    (D.isSmoothDomain_val.contMDiff.of_le (by simp))
    (DomainChart.bijective_mfderiv_val D.exists_chart finrank_eq)

/-- The inclusion into the plane preserves the orientation. -/
theorem preserves_val : D.orientation.Preserves PlanarDomain.planeOrientation Subtype.val :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-! ### The boundary circles -/

/-- The boundary circles: the unit circle for `0`, the circle about the hole `i` for `i + 1`. -/
def circle : Fin (m + 1) → Set D.region :=
  Fin.cons {z | ‖(z : ℂ)‖ = 1} fun i => {z | ‖(z : ℂ) - D.centre i‖ = D.radius i}

/-- The boundary is made of these circles. -/
theorem boundary_eq : (𝓡∂ 2).boundary D.region = ⋃ k, D.circle k := by
  ext z
  have h1 : z ∈ (𝓡∂ 2).boundary D.region ↔ (z : ℂ) ∉ interior D.region := by
    rw [← Published2.DomainInterior.isInteriorPoint_iff_mem_interior D.exists_chart finrank_eq z,
      ← ModelWithCorners.compl_interior]
    rfl
  obtain ⟨hn, hi⟩ := D.mem_region.1 z.2
  rw [h1, mem_interior_region, mem_iUnion, Fin.exists_fin_succ]
  change _ ↔ ‖(z : ℂ)‖ = 1 ∨ ∃ i, ‖(z : ℂ) - D.centre i‖ = D.radius i
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨lt_of_le_of_ne hn hc.1, fun i => lt_of_le_of_ne (hi i) (hc.2 i).symm⟩
  · rintro (h | ⟨i, h⟩) ⟨h3, h4⟩
    · exact h3.ne h
    · exact (h4 i).ne' h

/-- A round circle in the disc with holes, as a map of the unit circle. -/
theorem isConnected_of_iff {S : Set D.region} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ z : D.region, z ∈ S ↔ ‖(z : ℂ) - c‖ = r)
    (hsub : ∀ z : ℂ, ‖z - c‖ = r → z ∈ D.region) : IsConnected S := by
  have hnorm : ∀ w : Circle, ‖c + r * (w : ℂ) - c‖ = r := fun w => by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have h : S = range fun w : Circle => (⟨c + r * (w : ℂ), hsub _ (hnorm w)⟩ : D.region) := by
    ext z
    rw [hS]
    constructor
    · intro hz'
      have hw : ‖((z : ℂ) - c) / r‖ = 1 := by simp [hz', abs_of_pos hr, hr.ne']
      refine ⟨⟨((z : ℂ) - c) / r, mem_sphere_zero_iff_norm.2 hw⟩, Subtype.ext ?_⟩
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      change c + r * (((z : ℂ) - c) / r) = z
      field_simp
      ring
    · rintro ⟨w, rfl⟩
      exact hnorm w
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hc : Continuous fun w : Circle => c + r * (w : ℂ) := by fun_prop
  rw [h]
  exact isConnected_range (hc.subtype_mk fun w => hsub _ (hnorm w))

/-- The boundary circles are connected. -/
theorem isConnected_circle (k : Fin (m + 1)) : IsConnected (D.circle k) := by
  induction k using Fin.cases with
  | zero =>
    refine D.isConnected_of_iff one_pos (c := 0) (fun z => by rw [sub_zero]; rfl) fun z hz => ?_
    · rw [sub_zero] at hz
      exact ⟨hz.le, fun i => (D.radius_lt_of_norm_eq hz i).le⟩
  | succ i =>
    exact D.isConnected_of_iff (D.radius_pos i) (c := D.centre i) (fun _ => Iff.rfl) fun z hz =>
      ⟨(D.norm_lt_of_norm_sub_eq hz).le, fun j => by
        rcases eq_or_ne i j with rfl | hj
        · exact hz.ge
        · exact (D.radius_lt_of_norm_sub_eq hz hj).le⟩

/-- The boundary circles are closed. -/
theorem isClosed_circle (k : Fin (m + 1)) : IsClosed (D.circle k) := by
  induction k using Fin.cases with
  | zero => exact isClosed_eq continuous_subtype_val.norm continuous_const
  | succ i =>
    exact isClosed_eq (continuous_subtype_val.sub continuous_const).norm continuous_const

/-- The boundary circles are disjoint. -/
theorem disjoint_circle {k l : Fin (m + 1)} (h : k ≠ l) : Disjoint (D.circle k) (D.circle l) := by
  have h0 : ∀ i : Fin m, Disjoint (D.circle 0) (D.circle i.succ) := fun i =>
    Set.disjoint_left.2 fun z hz hz' => (D.norm_lt_of_norm_sub_eq (i := i) hz').ne hz
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl h
    | succ j => exact h0 j
  | succ i =>
    induction l using Fin.cases with
    | zero => exact (h0 i).symm
    | succ j =>
      exact Set.disjoint_left.2 fun z hz hz' => (D.radius_lt_of_norm_sub_eq (i := i) hz
        fun e => h (congrArg Fin.succ e)).ne' hz'

/-- The component, in the boundary, of a point of a boundary circle is this circle. -/
theorem connectedComponentIn_boundary {k : Fin (m + 1)} {z : D.region} (hz : z ∈ D.circle k) :
    connectedComponentIn ((𝓡∂ 2).boundary D.region) z = D.circle k := by
  rw [D.boundary_eq]
  exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint D.isConnected_circle
    D.isClosed_circle (fun _ _ h => D.disjoint_circle h) hz

/-! ### The open-closed surface -/

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

universe w

variable (L : Type w)

/-- The disc with holes as an open-closed surface: the circles about the holes are incoming closed
string boundaries, the unit circle is an outgoing one. -/
def surface : OpenClosedBorderedSurface.{0} L where
  W := D.region
  orientation := D.orientation
  n := m + 1
  piece k := (D.circle k, Sum.inl (decide (k ≠ 0)))
  label _ := none
  isPieceOf k := by
    obtain ⟨z, hz⟩ := (D.isConnected_circle k).nonempty
    exact ⟨z, D.boundary_eq ▸ mem_iUnion.2 ⟨k, hz⟩, D.connectedComponentIn_boundary hz⟩
  boundary_subset := D.boundary_eq.subset
  meet _ _ h _ hz := (Set.disjoint_left.1 (D.disjoint_circle h) hz.1 hz.2).elim
  ends_subset _ _ hz := absurd hz (Set.notMem_empty _)

/-- A boundary circle is a closed string, incoming exactly when it runs about a hole. -/
theorem isString_surface_iff (e : Bool) (s : Option (L × L)) (k : Fin (m + 1)) :
    IsString (D.surface L) e s k ↔ decide (k ≠ 0) = e ∧ s = none := by
  constructor
  · rintro ⟨-, hd, hs⟩
    refine ⟨hd, ?_⟩
    cases s with
    | none => rfl
    | some ab =>
      obtain ⟨-, I, x, y, hp, -⟩ := hs
      exact absurd (congrArg Prod.snd hp) Sum.inl_ne_inr
  · rintro ⟨hd, rfl⟩
    exact ⟨rfl, hd, rfl⟩

/-- The circles about the holes, in their order. -/
def inc : Fin m → Fin (D.surface L).n := (Fin.succ : Fin m → Fin (m + 1))

/-- The unit circle. -/
def out : Fin 1 → Fin (D.surface L).n := fun _ => (0 : Fin (m + 1))

/-- The circles about the holes are the incoming string boundaries, and the unit circle is the
outgoing one. -/
theorem isEnumeration_surface : IsEnumeration (D.surface L) (fun _ : Fin m => none)
    (fun _ : Fin 1 => none) (D.inc L) (D.out L) := by
  refine ⟨Fin.succ_injective m, Function.injective_of_subsingleton _,
    fun i => (D.isString_surface_iff L true none i.succ).2
      ⟨decide_eq_true (Fin.succ_ne_zero i), rfl⟩,
    fun _ => (D.isString_surface_iff L false none 0).2 ⟨decide_eq_false fun h => h rfl, rfl⟩,
    fun k s hk => ?_, fun k s hk => ?_⟩
  · have h := ((D.isString_surface_iff L _ _ k).1 hk).1
    exact ⟨Fin.pred k (by simpa using h), Fin.succ_pred _ _⟩
  · have h := ((D.isString_surface_iff L _ _ k).1 hk).1
    have h0 : ∀ l : Fin (m + 1), decide (l ≠ 0) = false → 0 = l := fun l hl =>
      (not_not.1 (of_decide_eq_false hl)).symm
    exact ⟨0, h0 k h⟩

end DiscHoles

end ComplementaryLemmas

end
