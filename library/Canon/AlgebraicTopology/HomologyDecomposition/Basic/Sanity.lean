import Canon.AlgebraicTopology.HomologyDecomposition.Basic
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Spheres
import Canon.Lemmas.Topology.HomotopyEquivPathConnected
import Canon.Topology.MooreSpace.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for homology decompositions

* The Moore spaces `M(G, n)` with `n > 1` of a tower are simply connected:
  `Topology.HomologyDecompositionSanity.simplyConnectedSpace_moore`.
* The construction with constant attaching maps works for every choice of Moore spaces:
  `Topology.HomologyDecompositionSanity.constantTower`.
* The spheres of dimension at least two have a homology decomposition, in which one Moore space is a
  sphere and all others are points. So does every CW complex that is a Moore space `M(G, 1)`, for
  example the circle and the six-vertex projective plane.
* The point has a homology decomposition on the ray `[0, ∞)`.
* The empty space and the two-point space have no homology decomposition.
-/

namespace Topology.HomologyDecompositionSanity

open ComplementaryLemmas ComplementaryLemmas.ConeSequence CategoryTheory Metric Set unitInterval

noncomputable section

section Tower

variable {G : ℕ → AddCommGrpCat.{0}} (T : HomologyDecompositionTower G)

/-- The Moore spaces `M(G, n)` with `n > 1` are simply connected. -/
theorem simplyConnectedSpace_moore {k : ℕ} (hk : k ≠ 0) : SimplyConnectedSpace (T.moore k) :=
  (T.isMooreSpace_moore k).2.2.2.2.2 (Nat.succ_lt_succ (Nat.pos_of_ne_zero hk))

/-- The first stage has `H₁(X₁) ≅ G₁`. -/
theorem nonempty_homology_stage_zero :
    Nonempty ((TopCat.singularHomology ℤ 1).obj (TopCat.of (T.stage 0)) ≃+ G 1) :=
  ((isMooreSpace_succ_iff _ _ _).1 T.isMooreSpace_stage_zero).2.2.2.1

/-- The total space is never a single point: `X₂` is a cone on the nonempty space `M(G₂, 1)`. -/
theorem not_subsingleton_carrier : ¬ Subsingleton T.carrier := fun _ => by
  obtain ⟨m⟩ := (T.isMooreSpace_moore 0).1
  have h := (T.coneEquiv 0).injective (Subtype.ext (Subsingleton.elim _ _) :
    T.coneEquiv 0 (AdjunctionSpace.inr (UnreducedCone.vertex _)) =
      T.coneEquiv 0 (ContinuousMap.AttachingMappingCone.incl _ (T.attach 0 m)))
  exact MappingCone.incl_ne_vertex _ _ h.symm

/-- All stages are path-connected. -/
theorem pathConnectedSpace_stage (k : ℕ) : PathConnectedSpace (T.stage k) := by
  induction k with
  | zero => exact T.isMooreSpace_stage_zero.pathConnectedSpace one_ne_zero
  | succ k ih =>
    have := (T.isMooreSpace_moore k).1
    have : PathConnectedSpace (T.attach k).AttachingMappingCone := by
      refine ⟨⟨ContinuousMap.AttachingMappingCone.incl _ (Classical.arbitrary _)⟩, fun p q => ?_⟩
      obtain ⟨y, hy⟩ := MappingCone.exists_joined p
      obtain ⟨z, hz⟩ := MappingCone.exists_joined q
      exact (hy.trans ((PathConnectedSpace.joined y z).map (map_continuous _))).trans hz.symm
    exact (T.coneEquiv k).surjective.pathConnectedSpace (T.coneEquiv k).continuous

/-- The total space is path-connected. -/
theorem pathConnectedSpace_carrier : PathConnectedSpace T.carrier := by
  have := pathConnectedSpace_stage T
  have h (x : T.carrier) : ∃ k, x ∈ T.stage k :=
    mem_iUnion.1 (eq_univ_iff_forall.1 T.iUnion_stage x)
  refine ⟨⟨(Classical.arbitrary (T.stage 0) : T.stage 0)⟩, fun x y => ?_⟩
  obtain ⟨i, hi⟩ := h x
  obtain ⟨j, hj⟩ := h y
  exact (PathConnectedSpace.joined
    (⟨x, T.monotone_stage (le_max_left i j) hi⟩ : T.stage (max i j))
    ⟨y, T.monotone_stage (le_max_right i j) hj⟩).map continuous_subtype_val

end Tower

section Constant

variable {G : ℕ → AddCommGrpCat.{0}} {B : Type} [TopologicalSpace B] [CWSpace B] (b : B)
  [IsVertex b] (hB : IsMooreSpace (G 1) 1 B) (M : ℕ → Type) [∀ k, TopologicalSpace (M k)]
  [∀ k, CWSpace (M k)] [∀ k, Nonempty (M k)]
  (hM : ∀ k, IsMooreSpace (G (k + 2)) (k + 1) (M k))

/-- Hatcher's construction with constant attaching maps, for any choice of Moore spaces. -/
def constantTower : HomologyDecompositionTower G where
  carrier := TopCat.of (Total b M)
  cwSpace := cwSpace
  stage := stage b M
  monotone_stage := monotone_stage
  iUnion_stage := iUnion_stage
  isMooreSpace_stage_zero := hB.of_homeomorph (stageZeroEquiv b M)
  moore k := TopCat.of (M k)
  isMooreSpace_moore := hM
  attach := attach b M
  isCellular_attach := isCellular_attach b M
  homology_attach := singularHomology_map_attach b M
  coneEquiv := coneEquiv b M
  coneEquiv_incl := coneEquiv_incl b M

end Constant

section Spheres

/-- The point is a CW complex. -/
instance : CWSpace PUnit.{1} := {}

instance : IsVertex PUnit.unit.{1} := ⟨⟨PUnit.unit, mem_univ _⟩, rfl⟩

variable (d : ℕ)

/-- The sphere is a CW complex. -/
instance : CWSpace (Sphere d) where
  toCWComplex := (EuclideanSpace.nonempty_cwComplex_sphere d).some

theorem subsingleton_homology {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (_ : Subsingleton (TopCat.reducedSingularHomology ℤ (TopCat.of Y) (k + 1))) :
    Subsingleton ((TopCat.singularHomology ℤ (k + 1)).obj (TopCat.of Y)) :=
  (TopCat.reducedSingularHomologySuccLinearEquiv ℤ Y k).symm.toEquiv.subsingleton

theorem subsingleton_homology_sphere {k : ℕ} (h : k + 1 ≠ d) :
    Subsingleton ((TopCat.singularHomology ℤ (k + 1)).obj (TopCat.of (Sphere d))) :=
  subsingleton_homology (TopCat.subsingleton_reducedSingularHomology_sphere ℤ h)

/-- The links of the whiskered sphere are the Moore spaces of the construction. -/
theorem isMooreSpace_sphereLink (k : ℕ) : IsMooreSpace
    ((TopCat.singularHomology ℤ (k + 2)).obj (TopCat.of (Sphere (d + 2)))) (k + 1)
      (SphereLink d k) := by
  by_cases h : k = d
  · subst h
    exact ((isMooreSpace_sphere (k + 1)).of_homeomorph (linkEquiv rfl).symm).of_addEquiv
      ((TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv ℤ (k + 2)).some.symm.trans
        (TopCat.reducedSingularHomologySuccLinearEquiv ℤ _ (k + 1))).toAddEquiv
  · have := subsingleton_link (p := pole (d + 1)) h
    have := uniqueOfSubsingleton (Classical.arbitrary (SphereLink d k))
    have := subsingleton_homology_sphere (d + 2) (k := k + 1) (by omega)
    exact isMooreSpace_of_unique _ _ _

/-- The sphere of dimension `d + 2` has a homology decomposition: its Moore space `M(ℤ, d + 1)` is a
sphere, and the others are points. -/
def sphereDecomposition : HomologyDecomposition (Sphere (d + 2)) where
  tower :=
    have := subsingleton_homology_sphere (d + 2) (k := 0) (by omega)
    constantTower PUnit.unit (isMooreSpace_of_unique _ _ _) (SphereLink d)
      (isMooreSpace_sphereLink d)
  homotopyEquiv := sphereEquiv d

end Spheres

section Decomposition

variable {Y : Type} [TopologicalSpace Y]

/-- A space with a homology decomposition is path-connected. -/
theorem pathConnectedSpace_of_decomposition (D : HomologyDecomposition Y) :
    PathConnectedSpace Y := by
  have := pathConnectedSpace_carrier D.tower
  exact D.homotopyEquiv.symm.pathConnectedSpace

/-- The empty space has no homology decomposition. -/
theorem isEmpty_homologyDecomposition_empty : IsEmpty (HomologyDecomposition Empty) :=
  ⟨fun D => (pathConnectedSpace_of_decomposition D).nonempty.elim Empty.elim⟩

/-- The two-point space has no homology decomposition. -/
theorem isEmpty_homologyDecomposition_bool : IsEmpty (HomologyDecomposition Bool) :=
  ⟨fun D => by
    have := pathConnectedSpace_of_decomposition D
    exact Bool.false_ne_true ((isPreconnected_univ (α := Bool)).subsingleton ⟨⟩ ⟨⟩)⟩

/-- A Moore space `M(G, 1)` is its own homology decomposition: all other Moore spaces are points. -/
theorem nonempty_homologyDecomposition_of_isMooreSpace {G : Type*} [AddCommGroup G]
    (h : IsMooreSpace G 1 Y) : Nonempty (HomologyDecomposition Y) := by
  obtain ⟨_, _, ⟨c⟩, ⟨e⟩, hz, -⟩ := id h
  let : CWSpace Y := { toCWComplex := c }
  obtain ⟨b, hb⟩ := exists_isVertex (B := Y)
  refine ⟨⟨constantTower b (h.of_addEquiv (e.symm.trans
    (TopCat.reducedSingularHomologySuccLinearEquiv ℤ Y 0).toAddEquiv)) (fun _ => PUnit)
    fun k => ?_, (homotopyEquiv (S := ∅) fun _ _ => inferInstance).trans
      ((Homeomorph.setCongr ?_).trans (stageZeroEquiv b fun _ => PUnit).symm).toHomotopyEquiv⟩⟩
  · have := subsingleton_homology (hz (k + 2) (by omega))
    exact isMooreSpace_of_unique ((TopCat.singularHomology ℤ (k + 2)).obj (TopCat.of Y)) _ _
  · ext z
    exact ⟨fun hz k _ => hz k (notMem_empty k), fun hz k _ => hz k k.zero_le⟩

/-- Every sphere of positive dimension has a homology decomposition. -/
theorem nonempty_homologyDecomposition_sphere (d : ℕ) :
    Nonempty (HomologyDecomposition (Sphere (d + 1))) := by
  cases d with
  | zero => exact nonempty_homologyDecomposition_of_isMooreSpace (isMooreSpace_sphere 1)
  | succ d => exact ⟨sphereDecomposition d⟩

/-- The six-vertex projective plane has a homology decomposition, with `G₁ = ℤ / 2`. -/
theorem nonempty_homologyDecomposition_sixVertexProjectivePlane :
    Nonempty (HomologyDecomposition SixVertexProjectivePlane) :=
  nonempty_homologyDecomposition_of_isMooreSpace isMooreSpace_sixVertexProjectivePlane

end Decomposition

section Ray

theorem mem_ball_fin0 (x : Fin 0 → ℝ) : x ∈ ball (0 : Fin 0 → ℝ) 1 := by
  simp [Subsingleton.elim x 0]

theorem not_mem_sphere_fin0 (x : Fin 0 → ℝ) : x ∉ sphere (0 : Fin 0 → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero]
  exact zero_ne_one

theorem norm_fin1 (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0

/-- The ray `[0, ∞)`. -/
abbrev Ray : Type := Ici (0 : ℝ)

/-- The point `max 0 t` of the ray. -/
def toRay (t : ℝ) : Ray := ⟨max 0 t, mem_Ici.2 (le_max_left _ _)⟩

theorem val_toRay_of_nonneg {t : ℝ} (h : 0 ≤ t) : (toRay t).1 = t := by
  show max 0 t = t
  exact max_eq_right h

theorem continuous_toRay : Continuous toRay :=
  continuous_induced_rng.2 (continuous_const.max continuous_id)

/-- The characteristic map of the vertex `2k`. -/
def vertexMap (k : ℕ) : PartialEquiv (Fin 0 → ℝ) Ray where
  toFun _ := toRay (2 * k)
  invFun _ := 0
  source := univ
  target := {toRay (2 * k)}
  map_source' _ _ := rfl
  map_target' _ _ := mem_univ _
  left_inv' x _ := Subsingleton.elim _ x
  right_inv' _ h := h.symm

/-- The characteristic map of the edge `[2k, 2k + 2]`: `x ↦ 2k + 1 + x`. -/
def edgeMap (k : ℕ) : PartialEquiv (Fin 1 → ℝ) Ray where
  toFun x := toRay (2 * k + 1 + x 0)
  invFun y := fun _ => y.1 - (2 * k + 1)
  source := ball 0 1
  target := {y | 2 * k < y.1 ∧ y.1 < 2 * k + 2}
  map_source' x hx := by
    rw [mem_ball_zero_iff, norm_fin1, abs_lt] at hx
    have : (0 : ℝ) ≤ 2 * k := by positivity
    simp only [mem_ofPred_eq, val_toRay_of_nonneg (by linarith : 0 ≤ 2 * (k : ℝ) + 1 + x 0)]
    constructor <;> linarith
  map_target' y hy := by
    obtain ⟨h1, h2⟩ := hy
    rw [mem_ball_zero_iff, norm_fin1, abs_lt]
    constructor <;> linarith
  left_inv' x hx := by
    rw [mem_ball_zero_iff, norm_fin1, abs_lt] at hx
    have : (0 : ℝ) ≤ 2 * k := by positivity
    funext i
    rw [Subsingleton.elim i 0, val_toRay_of_nonneg (by linarith)]
    ring
  right_inv' y _ := by
    apply Subtype.ext
    rw [val_toRay_of_nonneg (by linarith [y.2.out])]
    ring

theorem mem_vertexMap_image {k : ℕ} {s : Set (Fin 0 → ℝ)} (hs : s.Nonempty) {y : Ray} :
    y ∈ vertexMap k '' s ↔ y.1 = 2 * k := by
  have h0 : (0 : ℝ) ≤ 2 * k := by positivity
  obtain ⟨x, hx⟩ := hs
  constructor
  · rintro ⟨_, _, rfl⟩
    exact val_toRay_of_nonneg h0
  · intro h
    exact ⟨x, hx, Subtype.ext (by rw [h]; exact val_toRay_of_nonneg h0)⟩

theorem mem_edgeMap_ball {k : ℕ} {y : Ray} :
    y ∈ edgeMap k '' ball 0 1 ↔ 2 * k < y.1 ∧ y.1 < 2 * k + 2 := by
  have h0 : (0 : ℝ) ≤ 2 * k := by positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (edgeMap k).map_source hx
  · intro h
    exact ⟨_, (edgeMap k).map_target h, (edgeMap k).right_inv h⟩

theorem mem_edgeMap_closedBall {k : ℕ} {y : Ray} :
    y ∈ edgeMap k '' closedBall 0 1 ↔ 2 * k ≤ y.1 ∧ y.1 ≤ 2 * k + 2 := by
  have h0 : (0 : ℝ) ≤ 2 * k := by positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_fin1, abs_le] at hx
    change 2 * (k : ℝ) ≤ (toRay _).1 ∧ (toRay _).1 ≤ _
    rw [val_toRay_of_nonneg (by linarith)]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => y.1 - (2 * k + 1), ?_, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, norm_fin1, abs_le]
      constructor <;> linarith
    · change (toRay _).1 = _
      rw [val_toRay_of_nonneg (by linarith)]
      ring

theorem edgeMap_sphere {k : ℕ} {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    edgeMap k x = vertexMap k 0 ∨ edgeMap k x = vertexMap (k + 1) 0 := by
  rw [mem_sphere_zero_iff_norm, norm_fin1] at hx
  have h0 : (0 : ℝ) ≤ 2 * k := by positivity
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h
  · right
    apply Subtype.ext
    change (toRay _).1 = (toRay _).1
    rw [val_toRay_of_nonneg (by linarith), val_toRay_of_nonneg (by positivity), h]
    push_cast
    ring
  · left
    apply Subtype.ext
    change (toRay _).1 = (toRay _).1
    rw [val_toRay_of_nonneg (by linarith), val_toRay_of_nonneg h0, h]
    ring

/-- Every point of the ray lies on the edge `[2k, 2k + 2]` with `k = ⌊y / 2⌋`. -/
theorem floor_bounds (y : Ray) :
    2 * (⌊y.1 / 2⌋₊ : ℝ) ≤ y.1 ∧ y.1 < 2 * (⌊y.1 / 2⌋₊ : ℝ) + 2 := by
  have h := y.2.out
  have h1 := Nat.floor_le (div_nonneg h zero_le_two)
  have h2 := Nat.lt_floor_add_one (y.1 / 2)
  constructor <;> linarith

/-- The cells of the ray: vertices and edges, both indexed by `ℕ`. -/
def RayCell : ℕ → Type
  | 0 => ℕ
  | 1 => ℕ
  | _ + 2 => PEmpty

/-- The characteristic maps of the ray. -/
def rayMap : (n : ℕ) → RayCell n → PartialEquiv (Fin n → ℝ) Ray
  | 0, k => vertexMap k
  | 1, k => edgeMap k
  | _ + 2, e => PEmpty.elim e

theorem iUnion_edge_eq_univ : ⋃ k : ℕ, edgeMap k '' closedBall 0 1 = univ :=
  eq_univ_of_forall fun y => mem_iUnion.2
    ⟨⌊y.1 / 2⌋₊, mem_edgeMap_closedBall.2 ⟨(floor_bounds y).1, (floor_bounds y).2.le⟩⟩

theorem locallyFinite_edge : LocallyFinite fun k : ℕ => edgeMap k '' closedBall 0 1 := by
  intro x
  refine ⟨{y : Ray | y.1 < x.1 + 1},
    (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by simp), ?_⟩
  refine (finite_Iio (⌈x.1⌉₊ + 1)).subset fun k ⟨y, hy, hy'⟩ => ?_
  rw [mem_edgeMap_closedBall] at hy
  have h1 := Nat.le_ceil x.1
  have h2 : (k : ℝ) < ⌈x.1⌉₊ + 1 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [mem_ofPred_eq] at hy'
    linarith [hy.1]
  exact_mod_cast h2

/-- The vertices `k` and `k + 1` bounding the edge `k`. -/
def edgeBoundary (k : ℕ) : (m : ℕ) → Finset (RayCell m)
  | 0 => ({k, k + 1} : Finset ℕ)
  | _ + 1 => ∅

theorem mem_edgeBoundary {k j : ℕ} (h : j = k ∨ j = k + 1) :
    j ∈ (edgeBoundary k 0 : Finset ℕ) := by
  change j ∈ ({k, k + 1} : Finset ℕ)
  rcases h with rfl | rfl <;> simp

/-- The CW structure of the ray: vertices `2k` and edges `[2k, 2k + 2]`. -/
@[instance_reducible]
def rayCWComplex : CWComplex (univ : Set Ray) where
  cell := RayCell
  map := rayMap
  source_eq n i := match n, i with
    | 0, _ => eq_univ_of_forall mem_ball_fin0 |>.symm
    | 1, _ => rfl
    | _ + 2, e => PEmpty.elim e
  continuousOn n i := match n, i with
    | 0, _ => continuousOn_const
    | 1, _ => (continuous_toRay.comp (continuous_const.add (continuous_apply 0))).continuousOn
    | _ + 2, e => PEmpty.elim e
  continuousOn_symm n i := match n, i with
    | 0, _ => continuousOn_const
    | 1, _ => (continuous_pi fun _ =>
        continuous_subtype_val.sub continuous_const).continuousOn
    | _ + 2, e => PEmpty.elim e
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    match n, i, m, j with
    | 0, (i : ℕ), 0, (j : ℕ) =>
      change y ∈ vertexMap i '' _ at hy
      change y ∈ vertexMap j '' _ at hy'
      rw [mem_vertexMap_image ⟨0, mem_ball_fin0 0⟩] at hy hy'
      have : (i : ℝ) = j := by linarith
      rw [Nat.cast_inj.1 this]
    | 0, (i : ℕ), 1, (j : ℕ) =>
      change y ∈ vertexMap i '' _ at hy
      change y ∈ edgeMap j '' _ at hy'
      rw [mem_vertexMap_image ⟨0, mem_ball_fin0 0⟩] at hy
      rw [mem_edgeMap_ball] at hy'
      have h1 : (j : ℝ) < i := by linarith [hy'.1]
      have h2 : (i : ℝ) < j + 1 := by linarith [hy'.2]
      have h1' : j < i := by exact_mod_cast h1
      have h2' : i < j + 1 := by exact_mod_cast h2
      omega
    | 1, (i : ℕ), 0, (j : ℕ) =>
      change y ∈ edgeMap i '' _ at hy
      change y ∈ vertexMap j '' _ at hy'
      rw [mem_vertexMap_image ⟨0, mem_ball_fin0 0⟩] at hy'
      rw [mem_edgeMap_ball] at hy
      have h1 : (i : ℝ) < j := by linarith [hy.1]
      have h2 : (j : ℝ) < i + 1 := by linarith [hy.2]
      have h1' : i < j := by exact_mod_cast h1
      have h2' : j < i + 1 := by exact_mod_cast h2
      omega
    | 1, (i : ℕ), 1, (j : ℕ) =>
      change y ∈ edgeMap i '' _ at hy
      change y ∈ edgeMap j '' _ at hy'
      rw [mem_edgeMap_ball] at hy hy'
      have h1 : (i : ℝ) < j + 1 := by linarith [hy.1, hy'.2]
      have h2 : (j : ℝ) < i + 1 := by linarith [hy.2, hy'.1]
      have h1' : i < j + 1 := by exact_mod_cast h1
      have h2' : j < i + 1 := by exact_mod_cast h2
      have : i = j := by omega
      rw [this]
    | _ + 2, e, _, _ => exact PEmpty.elim e
    | _, _, _ + 2, e => exact PEmpty.elim e
  mapsTo' n i := match n, i with
    | 0, _ => ⟨fun _ => ∅, fun x hx => (not_mem_sphere_fin0 x hx).elim⟩
    | 1, (k : ℕ) => by
      refine ⟨edgeBoundary k, fun x hx => ?_⟩
      have hv : ∀ j : ℕ, j = k ∨ j = k + 1 → vertexMap j 0 ∈
          ⋃ (m : ℕ) (_ : m < 1) (j ∈ edgeBoundary k m), rayMap m j '' closedBall 0 1 :=
        fun j hj =>
        mem_iUnion₂.2 ⟨0, Nat.one_pos, mem_iUnion₂.2
          ⟨j, mem_edgeBoundary hj, ⟨0, by simp, rfl⟩⟩⟩
      rcases edgeMap_sphere (k := k) hx with h | h
      · exact h ▸ hv k (.inl rfl)
      · exact h ▸ hv (k + 1) (.inr rfl)
    | _ + 2, e => PEmpty.elim e
  closed' A _ hA := by
    have hA' : A = ⋃ k : ℕ, A ∩ edgeMap k '' closedBall 0 1 := by
      rw [← inter_iUnion, iUnion_edge_eq_univ, inter_univ]
    rw [hA']
    exact (locallyFinite_edge.subset fun _ => inter_subset_right).isClosed_iUnion
      fun k => hA 1 k
  union' := eq_univ_of_forall fun y => mem_iUnion.2 ⟨1, iUnion_edge_eq_univ ▸ mem_univ y⟩

attribute [local instance] rayCWComplex

/-- The ray is a CW complex. -/
@[instance_reducible]
def rayCWSpace : CWSpace Ray := {}

attribute [local instance] rayCWSpace

/-- The cells of the stage `[0, 2k]`: the vertices `j ≤ k` and the edges `j < k`. -/
def stageCells (k : ℕ) : (n : ℕ) → Set (RayCell n)
  | 0 => ({j | j ≤ k} : Set ℕ)
  | 1 => ({j | j < k} : Set ℕ)
  | _ + 2 => ∅

theorem stage_union (k : ℕ) :
    (∅ : Set Ray) ∪ ⋃ (n : ℕ) (j : stageCells k n), RelCWComplex.openCell (C := univ) n j.1 =
      {y : Ray | y.1 ≤ 2 * k} := by
    rw [empty_union]
    ext y
    simp only [mem_iUnion]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor
    · rintro ⟨n, ⟨j, hj⟩, hy⟩
      change y.1 ≤ 2 * (k : ℝ)
      match n, j, hj, hy with
      | 0, (j : ℕ), hj, hy =>
        have hj' : j ≤ k := hj
        change y ∈ vertexMap j '' _ at hy
        rw [mem_vertexMap_image ⟨0, mem_ball_fin0 0⟩] at hy
        have : (j : ℝ) ≤ k := by exact_mod_cast hj'
        linarith
      | 1, (j : ℕ), hj, hy =>
        have hj' : j + 1 ≤ k := hj
        change y ∈ edgeMap j '' _ at hy
        rw [mem_edgeMap_ball] at hy
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj'
        linarith [hy.2]
      | _ + 2, e, _, _ => exact PEmpty.elim e
    · intro hy
      change y.1 ≤ 2 * (k : ℝ) at hy
      obtain ⟨h1, h2⟩ := floor_bounds y
      rcases h1.eq_or_lt with h | h
      · have hj : ⌊y.1 / 2⌋₊ ≤ k := by
          have : (⌊y.1 / 2⌋₊ : ℝ) ≤ k := by linarith
          exact_mod_cast this
        refine ⟨0, ⟨(⌊y.1 / 2⌋₊ : ℕ), hj⟩, ?_⟩
        change y ∈ vertexMap _ '' _
        rw [mem_vertexMap_image ⟨0, mem_ball_fin0 0⟩]
        exact h.symm
      · have hj : ⌊y.1 / 2⌋₊ < k := by
          have : (⌊y.1 / 2⌋₊ : ℝ) < k := by linarith
          exact_mod_cast this
        refine ⟨1, ⟨(⌊y.1 / 2⌋₊ : ℕ), hj⟩, ?_⟩
        change y ∈ edgeMap _ '' _
        rw [mem_edgeMap_ball]
        exact ⟨h, h2⟩

/-- The stage `X_{k+1} = [0, 2k]` of the ray, a subcomplex. -/
def rayStage (k : ℕ) : RelCWComplex.Subcomplex (univ : Set Ray) :=
  ⟨{y | y.1 ≤ 2 * k}, stageCells k, isClosed_le continuous_subtype_val continuous_const,
    stage_union k⟩

theorem mem_rayStage {k : ℕ} {y : Ray} : y ∈ rayStage k ↔ y.1 ≤ 2 * k := Iff.rfl

theorem isCompact_rayStage (k : ℕ) : IsCompact (rayStage k : Set Ray) := by
  rw [Subtype.isCompact_iff]
  convert isCompact_Icc (a := (0 : ℝ)) (b := 2 * k) using 1
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨t, h1⟩, h2, rfl⟩

instance (k : ℕ) : CompactSpace (rayStage k) :=
  isCompact_iff_compactSpace.mp (isCompact_rayStage k)

instance : Subsingleton (rayStage 0) :=
  ⟨fun a b => by
    have ha : a.1.1 ≤ 2 * ((0 : ℕ) : ℝ) := a.2
    have hb : b.1.1 ≤ 2 * ((0 : ℕ) : ℝ) := b.2
    have ha' : 0 ≤ a.1.1 := a.1.2
    have hb' : 0 ≤ b.1.1 := b.1.2
    simp only [Nat.cast_zero, mul_zero] at ha hb
    exact Subtype.ext (Subtype.ext (by linarith))⟩

/-- The vertex `2k`, the top of the stage `[0, 2k]`. -/
def stageVertex (k : ℕ) : rayStage k :=
  ⟨toRay (2 * k), (val_toRay_of_nonneg (by positivity)).le⟩

instance (k : ℕ) : Nonempty (rayStage k) := ⟨stageVertex k⟩

/-- The attaching map `h_{k+1} : M(0, k + 1) = ∗ → [0, 2k]`, onto the vertex `2k`. -/
def rayAttach (k : ℕ) : C(PUnit.{1}, rayStage k) := .const _ (stageVertex k)

/-- The inclusion of `[0, 2k]` in `[0, 2k + 2]`. -/
def rayIncl (k : ℕ) : C(rayStage k, rayStage (k + 1)) where
  toFun b := ⟨b.1, by
    have hb : b.1.1 ≤ 2 * k := b.2
    change _ ≤ 2 * ((k + 1 : ℕ) : ℝ)
    push_cast
    linarith⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The map `∗ × I → [0, 2k + 2]`, `(∗, t) ↦ 2k + 2 - 2t`. -/
def rayCyl (k : ℕ) : C(PUnit.{1} × I, rayStage (k + 1)) where
  toFun p := ⟨⟨2 * k + 2 - 2 * p.2.1, by
      have := p.2.2.2
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      change (0 : ℝ) ≤ _
      linarith⟩, by
    have := p.2.2.1
    change _ ≤ 2 * ((k + 1 : ℕ) : ℝ)
    push_cast
    linarith⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

theorem ray_cover (k : ℕ) (y : rayStage (k + 1)) :
    (∃ b, rayIncl k b = y) ∨ ∃ p, rayCyl k p = y := by
  have hy : y.1.1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := y.2
  push_cast at hy
  by_cases h : y.1.1 ≤ 2 * k
  · exact .inl ⟨⟨y.1, h⟩, rfl⟩
  · rw [not_le] at h
    refine .inr ⟨(PUnit.unit, ⟨(2 * k + 2 - y.1.1) / 2, by linarith, by linarith⟩), ?_⟩
    refine Subtype.ext (Subtype.ext ?_)
    change 2 * (k : ℝ) + 2 - 2 * ((2 * k + 2 - y.1.1) / 2) = y.1.1
    ring

theorem isCone_ray (k : ℕ) :
    MappingCone.IsCone (rayAttach k) (rayIncl k) (rayCyl k) (rayCyl k (PUnit.unit, 0)) where
  one _ := Subtype.ext (Subtype.ext (by
    change 2 * (k : ℝ) + 2 - 2 * ((1 : I) : ℝ) = (toRay (2 * k)).1
    rw [val_toRay_of_nonneg (by positivity), Set.Icc.coe_one]
    ring))
  zero _ := rfl
  injective a b h := Subtype.ext (congrArg (fun y : rayStage (k + 1) => y.1) h)
  ne_point b h := by
    have hb : b.1.1 ≤ 2 * k := b.2
    have h' : b.1.1 = 2 * (k : ℝ) + 2 - 2 * ((0 : I) : ℝ) := congrArg (fun y => y.1.1) h
    rw [Set.Icc.coe_zero] at h'
    linarith
  ne_base _ t ht b h := by
    have hb : b.1.1 ≤ 2 * k := b.2
    have h' : 2 * (k : ℝ) + 2 - 2 * (t : ℝ) = b.1.1 := congrArg (fun y => y.1.1) h
    have h1 : (1 : ℝ) ≤ t := by linarith
    exact ht (Subtype.ext (le_antisymm t.2.2 h1))
  eq_zero {_ t} h := by
    have h' : 2 * (k : ℝ) + 2 - 2 * (t : ℝ) = 2 * (k : ℝ) + 2 - 2 * ((0 : I) : ℝ) :=
      congrArg (fun y => y.1.1) h
    exact Subtype.ext (by linarith)
  eq {_ _ t t'} _ _ h := by
    have h' : 2 * (k : ℝ) + 2 - 2 * (t : ℝ) = 2 * (k : ℝ) + 2 - 2 * (t' : ℝ) :=
      congrArg (fun y => y.1.1) h
    exact Prod.ext rfl (Subtype.ext (by linarith))
  cover y := (ray_cover k y).imp_right .inr
  isClosed {A} hj hg := by
    convert ((hj.isCompact.image (rayIncl k).continuous).union
      (hg.isCompact.image (rayCyl k).continuous)).isClosed using 1
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
      eq_comm, inter_eq_left]
    exact fun y _ => ray_cover k y

/-- Hatcher's construction with points as Moore spaces: `X` is the ray `[0, ∞)` with the stages
`X_{k+1} = [0, 2k]`. -/
def rayTower (G : ℕ → AddCommGrpCat.{0}) (hG : ∀ n, Subsingleton (G (n + 1))) :
    HomologyDecompositionTower G where
  carrier := TopCat.of Ray
  cwSpace := rayCWSpace
  stage := rayStage
  monotone_stage i j hij y hy := by
    have hy' : y.1 ≤ 2 * (i : ℝ) := hy
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    change y.1 ≤ 2 * (j : ℝ)
    linarith
  iUnion_stage := eq_univ_of_forall fun y => mem_iUnion.2 ⟨⌈y.1⌉₊, by
    change y.1 ≤ 2 * (⌈y.1⌉₊ : ℝ)
    linarith [Nat.le_ceil y.1, y.2.out]⟩
  isMooreSpace_stage_zero :=
    have := hG 0
    have := uniqueOfSubsingleton (stageVertex 0)
    isMooreSpace_of_unique _ _ _
  moore _ := TopCat.of PUnit.{1}
  isMooreSpace_moore k :=
    have := hG (k + 1)
    isMooreSpace_of_unique _ _ PUnit
  attach := rayAttach
  isCellular_attach k m := by
    cases m with
    | zero =>
      intro x hx
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hx
      exact hx.elim
    | succ m =>
      intro x _
      apply RelCWComplex.skeletonLT_mono
        (show ((0 : ℕ) : ℕ∞) + 1 ≤ ((m + 1 : ℕ) : ℕ∞) by exact_mod_cast (by omega : 0 + 1 ≤ m + 1))
      apply RelCWComplex.closedCell_subset_skeletonLT (C := (univ : Set Ray)) 0 (k : RayCell 0)
      exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  homology_attach k := ModuleCat.hom_ext (LinearMap.ext fun c =>
    AlgebraicTopology.singularHomologyFunctor_map_eq_zero_of_const _ k.succ_ne_zero _
      ⟨_, fun _ => rfl⟩ c)
  coneEquiv k := (isCone_ray k).homeomorph
  coneEquiv_incl _ _ := rfl

/-- Hatcher's construction for trivial groups, on the ray `[0, ∞)`. -/
def rayTower_trivial : HomologyDecompositionTower fun _ => AddCommGrpCat.of PUnit.{1} :=
  rayTower _ fun _ => inferInstanceAs (Subsingleton PUnit)

/-- The ray `[0, ∞)` is a homology decomposition of the point. -/
def homologyDecomposition_punit : HomologyDecomposition PUnit.{1} where
  tower := rayTower _ fun _ =>
    subsingleton_homology (TopCat.subsingleton_reducedSingularHomology_of_unique ℤ _ _)
  homotopyEquiv :=
    have := (convex_Ici (0 : ℝ)).contractibleSpace nonempty_Ici
    (ContractibleSpace.hequiv Ray PUnit.{1}).some

end Ray

end

end Topology.HomologyDecompositionSanity
