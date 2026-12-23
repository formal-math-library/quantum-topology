import Canon.GarsideBaxter.DecoratedSurface
import Canon.Lemmas.Surface.HexagonTorus
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner

/-!
# Tests of decorated surfaces and admissibility

Small spheres, tori, discs and annuli on both sides of each condition, and a closed surface of
genus two with a single puncture.
-/

noncomputable section

open Metric Set Surface
open scoped Classical

namespace GarsideBaxter.DecoratedSurfaceSanity

variable {M : Type*} [TopologicalSpace M] {g b : ℕ} {P : Finset M}

/-- The unit sphere of space. -/
abbrev Ball₂ : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-! ### General properties -/

/-- A decorated surface has no special point exactly when it has no boundary circle. -/
theorem no_special_iff (h : IsDecoratedSurface M g b P) :
    (∀ p ∈ P, p ∉ TopManifold.boundary 2 M) ↔ b = 0 := by
  rw [← h.1.topManifold_boundary_eq_empty_iff]
  refine ⟨fun hp => eq_empty_iff_forall_notMem.2 fun x hx => ?_, fun he p _ => he ▸ notMem_empty p⟩
  obtain ⟨p, hpP, hpx⟩ := h.2.2 x hx
  exact hp p hpP (connectedComponentIn_subset _ _ hpx)

/-- Removing the special points leaves no boundary circle whole: there are at least as many
special points as boundary circles. -/
theorem card_special_ge (h : IsDecoratedSurface M g b P) :
    b ≤ {p ∈ P | p ∈ TopManifold.boundary 2 M}.card := by
  have hb : Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 M)) = b := by
    obtain ⟨D, Q, hD, hdisj, hDQ, -, ⟨e⟩⟩ := h.1
    rw [h.1.topManifold_boundary_eq_setOf_not_isPlanarAt]
    exact card_connectedComponents_not_isPlanarAt_of_homeomorph D (Q : Set (standard g))
      (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
      (fun j => (hD j).injective) hdisj Q.finite_toSet hDQ e
  have hsurj : Function.Surjective fun p : {p ∈ P | p ∈ TopManifold.boundary 2 M} =>
      ConnectedComponents.mk (⟨p.1, (Finset.mem_filter.1 p.2).2⟩ : ↥(TopManifold.boundary 2 M)) := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hp, hpx⟩ := h.2.2 x hx
    have hpb := connectedComponentIn_subset _ _ hpx
    refine ⟨⟨p, Finset.mem_filter.2 ⟨hp, hpb⟩⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    rw [connectedComponentIn_eq_image hx] at hpx
    obtain ⟨y, hy, hyp⟩ := hpx
    obtain rfl : y = ⟨p, hpb⟩ := Subtype.ext hyp
    exact hy
  rw [← hb]
  exact (Nat.card_le_card_of_surjective _ hsurj).trans (Nat.card_eq_finsetCard _).le

/-- The marked points are not all missing. -/
theorem not_empty_marks : ¬ IsDecoratedSurface M g b ∅ :=
  fun h => h.2.1.ne_empty rfl

/-- On a closed surface any non-empty finite set of points decorates. -/
theorem decorated_closed (h : IsOfType M g 0 0) (hP : P.Nonempty) :
    IsDecoratedSurface M g 0 P :=
  ⟨h, hP, fun x hx => absurd hx (h.topManifold_boundary_eq_empty_iff.2 rfl ▸ notMem_empty x)⟩

/-- On a closed surface admissibility says that there are two punctures, three on the sphere. -/
theorem admissible_closed_iff (h : IsOfType M g 0 0) :
    IsAdmissibleDecoratedSurface M g 0 P ↔ 2 ≤ P.card ∧ 3 ≤ g + P.card := by
  refine ⟨fun hM => ⟨hM.2.2 rfl, hM.2.1.resolve_right fun h' => by simp at h'⟩,
    fun hP => ⟨decorated_closed h (Finset.card_pos.1 (by omega)), Or.inl hP.2, fun _ => hP.1⟩⟩

/-! ### Spheres -/

theorem isOfType_ball₂ : IsOfType Ball₂ 0 0 0 :=
  isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm)

/-- The three coordinate vectors on the sphere. -/
def axis (i : Fin 3) : Ball₂ := ⟨EuclideanSpace.single i 1, by simp⟩

theorem axis_injective : Function.Injective axis := fun i j h => by
  have h' := congrArg (fun q : Ball₂ => (q : EuclideanSpace ℝ (Fin 3)) i) h
  simp only [axis, PiLp.single_apply] at h'
  simp only [if_true] at h'
  by_contra hij
  simp [hij] at h'

theorem sphere_three :
    IsAdmissibleDecoratedSurface Ball₂ 0 0 (Finset.univ.map ⟨axis, axis_injective⟩) :=
  (admissible_closed_iff isOfType_ball₂).2 ⟨by simp, by simp⟩

theorem sphere_two :
    IsDecoratedSurface Ball₂ 0 0 {axis 0, axis 1} ∧
      ¬ IsAdmissibleDecoratedSurface Ball₂ 0 0 {axis 0, axis 1} := by
  refine ⟨decorated_closed isOfType_ball₂ ⟨axis 0, by simp⟩, fun h => ?_⟩
  have := ((admissible_closed_iff isOfType_ball₂).1 h).2
  rw [Finset.card_pair (axis_injective.ne (by decide))] at this
  omega

/-- A sphere without marked points is no decorated surface. -/
theorem sphere_none : ¬ IsDecoratedSurface Ball₂ 0 0 ∅ :=
  not_empty_marks

/-- The genus is that of the surface: the sphere does not count as of genus one. -/
theorem sphere_not_genus_one : ¬ IsDecoratedSurface Ball₂ 1 0 {axis 0} := fun h =>
  absurd (isOfType_ball₂.genus_unique h.1) (by decide)

/-! ### Closed surfaces of higher genus -/

theorem torus_two :
    IsAdmissibleDecoratedSurface (Circle × Circle) 1 0
      {((1 : Circle), (1 : Circle)), (Circle.exp Real.pi, 1)} := by
  have hne : ((1 : Circle), (1 : Circle)) ≠ (Circle.exp Real.pi, 1) := fun h => by
    have := congrArg (fun q : Circle × Circle => (q.1 : ℂ)) h
    simp [Circle.coe_exp] at this
    norm_num at this
  refine (admissible_closed_iff isOfType_torus).2 ?_
  rw [Finset.card_pair hne]
  omega

theorem torus_one : ¬ IsAdmissibleDecoratedSurface (Circle × Circle) 1 0 {(1, 1)} := fun h => by
  simpa using ((admissible_closed_iff isOfType_torus).1 h).1

/-- A point of the standard surface of genus two. -/
def rim : standard 2 := ⟨EuclideanSpace.single 0 1, by simp [standard]⟩

/-- One puncture is not enough, in any genus. -/
theorem genus_two_one :
    IsDecoratedSurface (standard 2) 2 0 {rim} ∧
      ¬ IsAdmissibleDecoratedSurface (standard 2) 2 0 {rim} := by
  have h := isOfType_of_homeomorph_standard (Homeomorph.refl (standard 2))
  exact ⟨decorated_closed h ⟨rim, by simp⟩, fun h' => by
    simpa using ((admissible_closed_iff h).1 h').1⟩

/-! ### A torus with boundary -/

/-- The torus with one hole. -/
abbrev HoledTorus : Type :=
  ↥(((⋃ _ : Fin 1, hexDisc '' ball 0 1) ∪ (∅ : Set (Circle × Circle)))ᶜ)

theorem isOfType_holedTorus : IsOfType HoledTorus 1 1 0 :=
  isOfType_hexHole_compl.of_homeomorph (Homeomorph.setCongr (by
    rw [iUnion_const, union_empty, image_hexDisc_ball]))

/-- The torus with one hole and one special point is decorated and not admissible. -/
theorem one_mark :
    ∃ P : Finset HoledTorus, P.card = 1 ∧ IsDecoratedSurface HoledTorus 1 1 P ∧
      ¬ IsAdmissibleDecoratedSurface HoledTorus 1 1 P := by
  have hD : ∀ _ : Fin 1, Topology.IsOpenEmbedding hexDisc := fun _ => isOpenEmbedding_hexDisc
  have hd : Pairwise (fun i j : Fin 1 => Disjoint (hexDisc '' closedBall 0 1)
      (hexDisc '' closedBall 0 1)) := fun i j h => absurd (Subsingleton.elim i j) h
  have hb : ∀ x : HoledTorus, x ∈ TopManifold.boundary 2 HoledTorus ↔
      (x : Circle × Circle) ∈ hexDisc '' sphere 0 1 := fun x => by
    refine (mem_boundary_compl_discs_iff (fun _ : Fin 1 => hexDisc) ∅
      isPlanarAt_circle_prod_circle hD hd finite_empty (fun _ => disjoint_empty _) x).trans ?_
    rw [iUnion_const]
  have hc : IsPreconnected (TopManifold.boundary 2 HoledTorus) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : (Subtype.val '' TopManifold.boundary 2 HoledTorus) = hexDisc '' sphere 0 1 := by
      ext y
      refine ⟨fun ⟨x, hx, e⟩ => e ▸ (hb x).1 hx, fun hy => ⟨⟨y, ?_⟩, (hb _).2 hy, rfl⟩⟩
      obtain ⟨v, hv, rfl⟩ := hy
      rw [iUnion_const, union_empty, mem_compl_iff, isOpenEmbedding_hexDisc.injective.mem_set_image]
      intro h
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at h
      exact lt_irrefl _ h
    rw [this]
    exact ((isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one).image _
      isOpenEmbedding_hexDisc.continuous.continuousOn).isPreconnected
  obtain ⟨p, hp⟩ : (TopManifold.boundary 2 HoledTorus).Nonempty :=
    nonempty_iff_ne_empty.2 fun h => by
      simpa using isOfType_holedTorus.topManifold_boundary_eq_empty_iff.1 h
  refine ⟨{p}, rfl, ⟨isOfType_holedTorus, ⟨p, by simp⟩,
    fun x hx => ⟨p, by simp, hc.subset_connectedComponentIn hx subset_rfl hp⟩⟩, fun h => ?_⟩
  rcases h.2.1 with h1 | ⟨h1, -⟩
  · simp at h1
  · omega

/-! ### One special point in genus two, and a plane -/

/-- Condition (ii) concerns closed surfaces alone: with a hole, one special point is enough in
genus two. -/
theorem genus_two_one_special :
    ∃ (M : Type) (_ : TopologicalSpace M) (P : Finset M),
      P.card = 1 ∧ IsAdmissibleDecoratedSurface M 2 1 P := by
  have hplanar : ∀ x : standard 2, IsPlanarAt x := StandardModel.exists_chart 2
  obtain ⟨e, he, -⟩ := (hplanar rim).exists_isOpenEmbedding
  let D : Fin 1 → EuclideanSpace ℝ (Fin 2) → standard 2 := fun _ => e
  let M : Type := ↥((⋃ j, D j '' ball 0 1) ∪ (∅ : Set (standard 2)))ᶜ
  have hpair : Pairwise (fun i j : Fin 1 => Disjoint (D i '' closedBall 0 1)
      (D j '' closedBall 0 1)) := fun i j h => absurd (Subsingleton.elim i j) h
  have htype : IsOfType M 2 1 0 :=
    ⟨D, ∅, fun _ => he, hpair, fun _ => by simp, rfl, ⟨Homeomorph.setCongr (by simp)⟩⟩
  have hmem : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e v ∈ ((⋃ j, D j '' ball 0 1) ∪ (∅ : Set (standard 2)))ᶜ := fun v => by
    simp [D, he.injective.mem_set_image, mem_sphere_zero_iff_norm.1 v.2]
  let rimMap : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M := fun v => ⟨e v, hmem v⟩
  have hrange : TopManifold.boundary 2 M = range rimMap := by
    ext x
    rw [mem_boundary_compl_discs_iff D ∅ hplanar (fun _ => he) hpair finite_empty
      (fun _ => disjoint_empty _) x]
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨_, v, hv, hvx⟩ := mem_iUnion.1 hx
      exact ⟨⟨v, hv⟩, Subtype.ext hvx⟩
    · rintro ⟨v, rfl⟩
      exact mem_iUnion.2 ⟨0, v, v.2, rfl⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  have hconn : IsPreconnected (TopManifold.boundary 2 M) :=
    hrange ▸ isPreconnected_range ((he.continuous.comp continuous_subtype_val).subtype_mk hmem)
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨M, inferInstance, {rimMap v₀}, rfl, ⟨htype, ⟨rimMap v₀, by simp⟩, fun x hx =>
    ⟨rimMap v₀, by simp, hconn.subset_connectedComponentIn hx subset_rfl (hrange ▸ mem_range_self v₀)⟩⟩,
    Or.inl (by simp), fun h => by omega⟩

/-- Punctures are points of the compact surface: the plane is no decorated surface. -/
theorem plane_not_decorated : ¬ IsDecoratedSurface ℂ 0 0 {0} := fun h =>
  haveI := h.1.compactSpace
  noncompact_univ ℂ isCompact_univ

/-! ### Discs -/

/-- The point of the disc with real part `s` on the diameter. -/
def real (s : ℝ) (hs : |s| ≤ 1) : Disc := ⟨(s : ℂ), by simpa using hs⟩

/-- The boundary circle is connected: it is one component. -/
theorem disc_component {x p : Disc} (hx : x ∈ TopManifold.boundary 2 Disc)
    (hp : p ∈ TopManifold.boundary 2 Disc) :
    p ∈ connectedComponentIn (TopManifold.boundary 2 Disc) x := by
  have hc : IsPreconnected (TopManifold.boundary 2 Disc) := by
    rw [TopManifold.boundary_complexClosedBall]
    have h : {z : Disc | ‖(z : ℂ)‖ = 1} =
        range fun u : Circle => (⟨u, by simp [Circle.norm_coe]⟩ : Disc) := by
      ext z
      refine ⟨fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩, ?_⟩
      rintro ⟨u, rfl⟩
      simp [Circle.norm_coe]
    rw [h]
    exact isPreconnected_range (by fun_prop)
  exact hc.subset_connectedComponentIn hx subset_rfl hp

/-- The point `1` of the boundary of the disc. -/
def east : Disc := real 1 (by simp)

/-- The point `-1` of the boundary of the disc. -/
def west : Disc := real (-1) (by simp)

/-- The centre of the disc. -/
def centre : Disc := real 0 (by simp)

theorem east_mem : east ∈ TopManifold.boundary 2 Disc := by
  simp [TopManifold.boundary_complexClosedBall, east, real]

theorem west_mem : west ∈ TopManifold.boundary 2 Disc := by
  simp [TopManifold.boundary_complexClosedBall, west, real]

theorem centre_notMem : centre ∉ TopManifold.boundary 2 Disc := by
  simp [TopManifold.boundary_complexClosedBall, centre, real]

theorem real_injective {s t : ℝ} {hs ht} (h : real s hs = real t ht) : s = t :=
  Complex.ofReal_injective (congrArg Subtype.val h)

/-- A disc with two special points and a puncture is admissible. -/
theorem disc_three : IsAdmissibleDecoratedSurface Disc 0 1 {east, west, centre} := by
  have hc : ({east, west, centre} : Finset Disc).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => absurd (real_injective h) (by norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => absurd (real_injective h) (by norm_num),
        fun h => absurd (real_injective h) (by norm_num)⟩
  exact ⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, Or.inl (by omega), fun h => by omega⟩

/-- The point `I` of the boundary of the disc. -/
def north : Disc := ⟨Complex.I, by simp⟩

/-- The point `1 / 2` inside the disc. -/
def half : Disc := real (1 / 2) (by norm_num)

open Classical in
/-- A disc with three special points and two punctures is admissible: of its five marked points
three are on the boundary. -/
theorem disc_three_special_two_punctures :
    IsAdmissibleDecoratedSurface Disc 0 1 {east, west, north, centre, half} ∧
      ({east, west, north, centre, half} : Finset Disc).card = 5 ∧
      ({east, west, north, centre, half} : Finset Disc).filter
        (· ∈ TopManifold.boundary 2 Disc) = {east, west, north} := by
  have hc : ({east, west, north, centre, half} : Finset Disc).card = 5 := by
    simp only [east, west, north, centre, half, real]
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [Subtype.ext_iff, Complex.ext_iff]
    all_goals norm_num
  refine ⟨⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, Or.inl (by omega), fun h => by omega⟩,
    hc, ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    all_goals simp [TopManifold.boundary_complexClosedBall, centre, half, real] at h
  · rintro (rfl | rfl | rfl) <;>
      simp [TopManifold.boundary_complexClosedBall, east, west, north, real]

/-- The point `-I` of the boundary of the disc. -/
def south : Disc := ⟨-Complex.I, by simp⟩

theorem north_mem : north ∈ TopManifold.boundary 2 Disc := by
  simp [TopManifold.boundary_complexClosedBall, north]

theorem south_mem : south ∈ TopManifold.boundary 2 Disc := by
  simp [TopManifold.boundary_complexClosedBall, south]

open Classical in
/-- The triangle: a disc with three special points and no puncture is admissible. -/
theorem triangle :
    IsAdmissibleDecoratedSurface Disc 0 1 {east, west, north} ∧
      ({east, west, north} : Finset Disc).card = 3 ∧
      ∀ p ∈ ({east, west, north} : Finset Disc), p ∈ TopManifold.boundary 2 Disc := by
  have hc : ({east, west, north} : Finset Disc).card = 3 := by
    simp only [east, west, north, real]
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [Subtype.ext_iff, Complex.ext_iff]
    all_goals norm_num
  refine ⟨⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, Or.inl (by omega), fun h => by omega⟩,
    hc, fun p hp => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  exacts [east_mem, west_mem, north_mem]

open Classical in
/-- The quadrilateral: a disc with four special points and no puncture is admissible. -/
theorem quadrilateral :
    IsAdmissibleDecoratedSurface Disc 0 1 {east, west, north, south} ∧
      ({east, west, north, south} : Finset Disc).card = 4 ∧
      ∀ p ∈ ({east, west, north, south} : Finset Disc), p ∈ TopManifold.boundary 2 Disc := by
  have hc : ({east, west, north, south} : Finset Disc).card = 4 := by
    simp only [east, west, north, south, real]
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [Subtype.ext_iff, Complex.ext_iff]
    all_goals norm_num
  refine ⟨⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, Or.inl (by omega), fun h => by omega⟩,
    hc, fun p hp => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [east_mem, west_mem, north_mem, south_mem]

/-- The disc with two special points is decorated and not admissible. -/
theorem disc_two :
    IsDecoratedSurface Disc 0 1 {east, west} ∧
      ¬ IsAdmissibleDecoratedSurface Disc 0 1 {east, west} := by
  refine ⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, fun h => ?_⟩
  have := Finset.card_le_two (a := east) (b := west)
  rcases h.2.1 with h1 | ⟨-, h2, -⟩ <;> omega

/-- The disc with one special point is decorated and not admissible. -/
theorem disc_one :
    IsDecoratedSurface Disc 0 1 {east} ∧ ¬ IsAdmissibleDecoratedSurface Disc 0 1 {east} := by
  refine ⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, fun h => ?_⟩
  rcases h.2.1 with h1 | ⟨-, h2, -⟩ <;> simp at *

/-- The disc with one special point and one puncture is decorated and not admissible. -/
theorem disc_one_puncture :
    IsDecoratedSurface Disc 0 1 {east, centre} ∧
      ¬ IsAdmissibleDecoratedSurface Disc 0 1 {east, centre} := by
  refine ⟨⟨isOfType_closedBall_complex, ⟨east, by simp⟩,
    fun x hx => ⟨east, by simp, disc_component hx east_mem⟩⟩, fun h => ?_⟩
  have := Finset.card_le_two (a := east) (b := centre)
  rcases h.2.1 with h1 | ⟨-, h2, -⟩ <;> omega

/-- A boundary circle without special points is not allowed, however many punctures there are. -/
theorem disc_punctures_only :
    ¬ IsDecoratedSurface Disc 0 1
      {centre, real (1 / 2) (by norm_num), real (-1 / 2) (by norm_num)} := by
  intro h
  have := (no_special_iff h).1 fun p hp => ?_
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [TopManifold.boundary_complexClosedBall, centre, real]

/-! ### Annuli -/

/-- The circle of the annulus over an end. -/
theorem annulus_component {x : Circle × unitInterval}
    (hx : x ∈ TopManifold.boundary 2 (Circle × unitInterval)) :
    ((1 : Circle), x.2) ∈
      connectedComponentIn (TopManifold.boundary 2 (Circle × unitInterval)) x := by
  refine (isPreconnected_range (f := fun u : Circle => (u, x.2)) (by fun_prop))
    |>.subset_connectedComponentIn ⟨x.1, rfl⟩ ?_ ⟨1, rfl⟩
  rintro _ ⟨u, rfl⟩
  rw [TopManifold.boundary_circle_prod_unitInterval] at hx ⊢
  exact hx

theorem annulus_two :
    IsAdmissibleDecoratedSurface (Circle × unitInterval) 0 2
      {((1 : Circle), (0 : unitInterval)), (1, 1)} := by
  have hne : ((1 : Circle), (0 : unitInterval)) ≠ (1, 1) := by simp
  refine ⟨⟨isOfType_cylinder, ⟨_, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩,
    Or.inr ⟨rfl, rfl, Finset.card_pair hne, ?_⟩, fun h => by omega⟩
  · have hx' := hx
    rw [TopManifold.boundary_circle_prod_unitInterval] at hx'
    refine ⟨_, ?_, annulus_component hx⟩
    rcases hx' with h | h <;> simp [h]
  · rw [TopManifold.boundary_circle_prod_unitInterval]
    intro q hq
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> simp

/-- Two special points on one circle of the annulus do not decorate it. -/
theorem annulus_one_circle :
    ¬ IsDecoratedSurface (Circle × unitInterval) 0 2
      {((1 : Circle), (0 : unitInterval)), (Circle.exp Real.pi, 0)} := by
  intro h
  set A := TopManifold.boundary 2 (Circle × unitInterval) with hA
  have h1 : ((1 : Circle), (1 : unitInterval)) ∈ A := by
    simp [hA, TopManifold.boundary_circle_prod_unitInterval]
  obtain ⟨p, hp, hpc⟩ := h.2.2 _ h1
  have hp0 : p.2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> rfl
  have hI := ((isPreconnected_connectedComponentIn (F := A)
    (x := ((1 : Circle), (1 : unitInterval)))).image _ continuous_snd.continuousOn).Icc_subset
    ⟨p, hpc, hp0⟩ ⟨_, mem_connectedComponentIn h1, rfl⟩
  obtain ⟨q, hq, hq2⟩ := hI (show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Icc 0 1 from
    ⟨by simp, by rw [← Subtype.coe_le_coe]; norm_num⟩)
  have hq' := connectedComponentIn_subset _ _ hq
  rw [hA, TopManifold.boundary_circle_prod_unitInterval] at hq'
  rcases hq' with h' | h' <;>
    · rw [hq2] at h'
      exact absurd (congrArg Subtype.val h') (by norm_num)

end GarsideBaxter.DecoratedSurfaceSanity

end
