/-
Tests for the chart of an ideal triangulation on framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.FockGoncharov.HigherTeichmuller.Flag.Sanity
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem.Sanity
import Canon.Lemmas.FockGoncharov.CoordinateReversal
import Canon.Lemmas.FockGoncharov.TetrahedralSystem
import Canon.Lemmas.FockGoncharov.TetrahedralSystemThree
import Mathlib.Tactic

/-!
# Tests for the chart of an ideal triangulation

The real example is the sphere with four punctures, cut into the faces of a tetrahedron, with
trivial transport and the four lines `∞, -1, 0, x` at the punctures; orientations by sides off
their edges give no coordinates.  The system is given by scalar matrices and the lines' frames,
not by a shear or by the transposed frames.
-/

namespace FockGoncharov.ChartSanity

open Surface Filter Topology Matrix HigherTeichmuller FramedLocalSystemSanity TetrahedralSystem
open scoped MatrixGroups

universe u v

/-! ### The index set -/

/-- For `m = 2` a triangle has no coordinate and an edge has one. -/
theorem card_chartIndex_two :
    Nat.card (ChartIndex Unit Empty 2) = 0 ∧ Nat.card (ChartIndex Empty Unit 2) = 1 := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- For `m = 3` a triangle has one coordinate and an edge has two. -/
theorem card_chartIndex_three :
    Nat.card (ChartIndex Unit Empty 3) = 1 ∧ Nat.card (ChartIndex Empty Unit 3) = 2 := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- For `m = 4` a triangle has three coordinates and an edge has three. -/
theorem card_chartIndex_four :
    Nat.card (ChartIndex Unit Empty 4) = 3 ∧ Nat.card (ChartIndex Empty Unit 4) = 3 := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- The entries of a triple are positive and add up to `m`. -/
theorem triple_spec {m : ℕ}
    (a : {a // a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0}) :
    a.1 0 + a.1 1 + a.1 2 = m ∧ ∀ i, 0 < a.1 i := by
  obtain ⟨a, ha⟩ := a
  rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ha
  exact ⟨ha.1, fun i => Nat.pos_of_ne_zero (ha.2 i)⟩

/-! ### Corners -/

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*}

/-- There is at most one flag at a corner. -/
theorem isCornerFlag_unique [T2Space M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {L : FramedLocalSystem K m P} {f : F} {i : Fin 3} {y : idealTriangle} {G G' : Flag K m}
    (h : IsCornerFlag T L f i y G) (h' : IsCornerFlag T L f i y G') : G = G' := by
  have := neBot_corner i
  obtain ⟨p, hp, hG⟩ := h
  obtain ⟨p', hp', hG'⟩ := h'
  obtain rfl : p = p' := Subtype.ext (tendsto_nhds_unique hp hp')
  obtain ⟨z, hz, hz'⟩ := (hG.and hG').exists
  exact hz.trans hz'.symm

/-- The corner flags of a trivial local system are the flags at the punctures of the corners. -/
theorem isCornerFlag_constant_iff [T2Space M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {Φ : P → Flag K m} {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m} {p : P}
    (hp : Tendsto (fun z => (T.faceMap f z : M))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : M))) :
    IsCornerFlag T (constantSystem Φ) f i y G ↔ G = Φ p := by
  have h : IsCornerFlag T (constantSystem Φ) f i y (Φ p) :=
    ⟨p, hp, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  exact ⟨fun h' => isCornerFlag_unique h' h, fun e => e ▸ h⟩

/-- An isomorphism moves the flag at a corner by its value at the point of view. -/
theorem isCornerFlag_iso {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {L L' : FramedLocalSystem K m P} {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    (h : L.IsIsomorphism L' η) {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m}
    (hG : IsCornerFlag T L f i y G) : IsCornerFlag T L' f i y (η (T.faceMap f y) • G) := by
  obtain ⟨p, hp, hG⟩ := hG
  refine ⟨p, hp, ?_⟩
  have hlim : Tendsto (T.faceMap f) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (p : M))) := tendsto_comap_iff.2 hp
  filter_upwards [hG, hlim.eventually (h.2 p)] with z hz hflag
  rw [hflag, h.1, hz]
  show _ = (η (T.faceMap f y) * _ * (η (T.faceMap f z))⁻¹) • _
  simp only [smul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- The midpoints of the two sides of an edge are one point. -/
theorem faceMap_triangleMid (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) {f g : F} {k l : Fin 3}
    (hs : T.side f k = T.side g l) (hne : (f, k) ≠ (g, l)) :
    T.faceMap f (triangleMid k) = T.faceMap g (triangleMid l) := by
  refine T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, hs, sideAt_add_two k _,
    sideAt_add_two l _, ?_, ?_⟩)
  · show sideAt l (1 / 2) l = sideAt k (1 / 2) (k + 1)
    rw [sideAt_self, sideAt_add_one]
    norm_num
  · show sideAt l (1 / 2) (l + 1) = sideAt k (1 / 2) k
    rw [sideAt_self, sideAt_add_one]
    norm_num

/-- Coordinates are unique. -/
theorem hasCoordinates_unique [T2Space M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {σ : E → F × Fin 3} {L : FramedLocalSystem K m P}
    {x x' : ChartIndex F E m → K} (h : HasCoordinates T σ L x) (h' : HasCoordinates T σ L x') :
    x = x' := by
  funext i
  rcases i with ⟨f, a⟩ | ⟨e, a⟩
  · obtain ⟨G, hG, -, hx⟩ := h.1 f
    obtain ⟨G', hG', -, hx'⟩ := h'.1 f
    rw [hx, hx', funext fun i => isCornerFlag_unique (hG i) (hG' i)]
  · obtain ⟨hσ, g, l, hs, hne, G, h0, h1, h2, h3, hx⟩ := h.2 e
    obtain ⟨-, g', l', hs', hne', G', h0', h1', h2', h3', hx'⟩ := h'.2 e
    obtain ⟨rfl, rfl⟩ : g = g' ∧ l = l' := by
      rcases T.side_le_two (g, l) (σ e) (g', l') (hs.trans hσ.symm) (hσ.trans hs'.symm)
        with h | h | h
      · exact absurd h hne
      · exact absurd h.symm hne'
      · exact Prod.ext_iff.1 h
    rw [hx, hx', show G = G' from funext fun i => by
      fin_cases i
      exacts [isCornerFlag_unique h0 h0', isCornerFlag_unique h1 h1',
        isCornerFlag_unique h2 h2', isCornerFlag_unique h3 h3']]

/-- Isomorphic systems have the same coordinates. -/
theorem hasCoordinates_iso {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
    {L L' : FramedLocalSystem K m P}
    (h : L.IsIsomorphic L') {x : ChartIndex F E m → K} (hx : HasCoordinates T σ L x) :
    HasCoordinates T σ L' x := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun f => ?_, fun e => ?_⟩
  · obtain ⟨G, hG, hgen, hval⟩ := hx.1 f
    obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (η (T.faceMap f triangleCentre))
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
    exact ⟨fun i => η (T.faceMap f triangleCentre) • (g i : Flag K m),
      fun i => isCornerFlag_iso hη (hG i), hA ▸ (FlagSanity.isGenericTriple_smul A g).2 hgen,
      fun a => hA ▸ (hval a).trans (FlagSanity.vertexCoordinate_smul A g _).symm⟩
  · obtain ⟨hσ, f, l, hs, hne, G, h0, h1, h2, h3, hval⟩ := hx.2 e
    obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective
      (η (T.faceMap (σ e).1 (triangleMid (σ e).2)))
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
    have hm : T.faceMap (σ e).1 (triangleMid (σ e).2) = T.faceMap f (triangleMid l) :=
      faceMap_triangleMid T (hσ.trans hs.symm) fun e' => hne e'.symm
    refine ⟨hσ, f, l, hs, hne, fun i => η (T.faceMap (σ e).1 (triangleMid (σ e).2)) • (g i : Flag K m),
      isCornerFlag_iso hη h0, ?_, isCornerFlag_iso hη h2, isCornerFlag_iso hη h3,
      fun a => hA ▸ (hval a).trans (FlagSanity.edgeCoordinate_smul A g _).symm⟩
    simp only [hm]
    exact isCornerFlag_iso hη h1

/-- A non-example: with trivial transport and one flag at all punctures there are no
coordinates. -/
theorem not_hasCoordinates_equalFlags [T2Space M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    [Nonempty F] {σ : E → F × Fin 3} (g : GL (Fin 2) K) (x : ChartIndex F E 2 → K) :
    ¬ HasCoordinates T σ (constantSystem fun _ : P => (g : Flag K 2)) x := by
  intro h
  obtain ⟨f⟩ := (inferInstance : Nonempty F)
  obtain ⟨G, hG, hgen, -⟩ := h.1 f
  have hall : G = fun _ => (g : Flag K 2) := funext fun i => by
    obtain ⟨p, hp, -⟩ := hG i
    exact (isCornerFlag_constant_iff hp).1 (hG i)
  exact FlagSanity.not_isGenericTriple_of_eq (fun _ => g) rfl (hall ▸ hgen)

/-! ### Images of triangulations -/

/-- The image triangulation has the face maps followed by the homeomorphism, and the same sides. -/
theorem mappedTriangulation_spec (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    (mappedTriangulation h hP T).side = T.side ∧ ∀ f z,
      ((mappedTriangulation h hP T).faceMap f z : M) = h (T.faceMap f z) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Transport along equal paths with equal ends is equal. -/
theorem transport_congr {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (ρ : CategoryTheory.Functor (FundamentalGroupoid X) (CategoryTheory.SingleObj G))
    {x y x' y' : X} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    transport ρ γ = transport ρ γ' := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  rw [Path.ext (funext h)]

/-- The transported system has at the corners of the image triangulation the same flags. -/
theorem isCornerFlag_mapped {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {L : FramedLocalSystem K m P} (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P)
    {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m} (hG : IsCornerFlag T L f i y G) :
    IsCornerFlag (mappedTriangulation h hP T) (L.pushforward h hP) f i y G := by
  obtain ⟨p, hp, hG⟩ := hG
  refine ⟨⟨h p, (hP _).2 p.2⟩, (h.continuous.tendsto _).comp hp, hG.mono fun z hz => ?_⟩
  rw [hz, transport_pushforward]
  congr 1
  · exact transport_congr _ _ _ fun t => Subtype.ext (h.symm_apply_apply _).symm
  · show L.flag p (T.faceMap f z) = L.flag ⟨h.symm (h p), _⟩ _
    congr 1
    · exact Subtype.ext (h.symm_apply_apply _).symm
    · exact Subtype.ext (h.symm_apply_apply _).symm

/-- Equivariance: transport keeps the coordinates in the image chart. -/
theorem hasCoordinates_mapped {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
    {L : FramedLocalSystem K m P} (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P)
    {x : ChartIndex F E m → K} (hx : HasCoordinates T σ L x) :
    HasCoordinates (mappedTriangulation h hP T) σ (L.pushforward h hP) x := by
  refine ⟨fun f => ?_, fun e => ?_⟩
  · obtain ⟨G, hG, hgen, hval⟩ := hx.1 f
    exact ⟨G, fun i => isCornerFlag_mapped h hP (hG i), hgen, hval⟩
  · obtain ⟨hσ, g, l, hs, hne, G, h0, h1, h2, h3, hval⟩ := hx.2 e
    exact ⟨hσ, g, l, hs, hne, G, isCornerFlag_mapped h hP h0, isCornerFlag_mapped h hP h1,
      isCornerFlag_mapped h hP h2, isCornerFlag_mapped h hP h3, hval⟩

/-! ### Other orientations of the edges -/

open Classical in
/-- The choice of the orientations is harmless: reversing the edge `e` exchanges `a` and `m - a`
there and changes nothing else. -/
theorem hasCoordinates_reorient [T2Space M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {L : FramedLocalSystem K m P} {σ σ' : E → F × Fin 3} {x : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) (hσ' : ∀ e, T.side (σ' e).1 (σ' e).2 = e) :
    ∃ x', HasCoordinates T σ' L x' ∧ (∀ p, x' (.inl p) = x (.inl p)) ∧
      ∀ e (a b : Finset.Ioo 0 m), (b : ℕ) = (if σ' e = σ e then (a : ℕ) else m - a) →
        x' (.inr (e, a)) = x (.inr (e, b)) := by
  refine ⟨_, h.reorient hσ', fun p => rfl, fun e a b hb => ?_⟩
  show x (.inr (e, if σ' e = σ e then a else reversedIndex a)) = _
  congr 3
  apply Subtype.ext
  rw [hb]
  split_ifs <;> rfl

/-! ### The action on triangulations -/

/-- The identity keeps a triangulation. -/
theorem mappedTriangulation_refl (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    mappedTriangulation (Homeomorph.refl M) (fun _ => Iff.rfl) T = T := by
  obtain ⟨side, h1, h2, h3, φ⟩ := T
  simp only [mappedTriangulation, IdealTriangulation.congr]
  congr 1

/-- Images of images are images by the composite: the homeomorphisms act. -/
theorem mappedTriangulation_trans (h k : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P)
    (kP : ∀ x, k x ∈ P ↔ x ∈ P) (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    mappedTriangulation k kP (mappedTriangulation h hP T) =
      mappedTriangulation (h.trans k) (fun x => (kP (h x)).trans (hP x)) T := by
  obtain ⟨side, h1, h2, h3, φ⟩ := T
  simp only [mappedTriangulation, IdealTriangulation.congr]
  congr 1

/-! ### The sphere with four punctures -/

section Tetrahedron

open TetrahedralSphere

/-- Permuting the coordinates keeps the surface of the tetrahedron. -/
theorem comp_mem (σ : Equiv.Perm (Fin 4)) (p : Space) : (p.1 ∘ σ) ∈ stdSimplex ℝ (Fin 4) ∧
    (p.1 ∘ σ) 0 * (p.1 ∘ σ) 1 * (p.1 ∘ σ) 2 * (p.1 ∘ σ) 3 = 0 := by
  refine ⟨⟨fun j => p.2.1.1 _, (Equiv.sum_comp σ p.1).trans p.2.1.2⟩, ?_⟩
  have e := Equiv.prod_comp σ p.1
  simp only [Fin.prod_univ_four] at e
  exact e.trans p.2.2

/-- The cycle of the corners `0, 1, 2`. -/
def cornerCycle : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

/-- The rotation of the tetrahedron about the corner `3`. -/
def rotation : Space ≃ₜ Space where
  toFun p := ⟨p.1 ∘ cornerCycle, comp_mem cornerCycle p⟩
  invFun p := ⟨p.1 ∘ cornerCycle.symm, comp_mem cornerCycle.symm p⟩
  left_inv p := Subtype.ext (funext fun j => by simp)
  right_inv p := Subtype.ext (funext fun j => by simp)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j =>
    (continuous_apply (cornerCycle j)).comp (continuous_subtype_val (p := fun q : Fin 4 → ℝ =>
      q ∈ stdSimplex ℝ (Fin 4) ∧ q 0 * q 1 * q 2 * q 3 = 0))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun j =>
    (continuous_apply (cornerCycle.symm j)).comp (continuous_subtype_val (p := fun q : Fin 4 → ℝ =>
      q ∈ stdSimplex ℝ (Fin 4) ∧ q 0 * q 1 * q 2 * q 3 = 0))) _

theorem rotation_corner (i : Fin 4) : rotation (corner i) = corner (cornerCycle.symm i) :=
  Subtype.ext (funext fun j => by
    simp [rotation, corner, Pi.single_apply, Equiv.eq_symm_apply])

theorem rotation_mem_iff (x : Space) : rotation x ∈ corners ↔ x ∈ corners := by
  simp only [corners, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ => ⟨cornerCycle i, rotation.injective ?_⟩,
    fun ⟨i, hi⟩ => ⟨cornerCycle.symm i, ?_⟩⟩
  · rw [rotation_corner, Equiv.symm_apply_apply]; exact hi
  · rw [← rotation_corner, hi]

/-- A concrete image: the rotation of the tetrahedron about the corner `3` carries the point
`(1/2, 1/3, 1/6)` of the face `012` to the point `(1/3, 1/6, 1/2)` of that face. -/
theorem mappedTriangulation_rotation (z : idealTriangle)
    (hz : (z : Fin 3 → ℝ) = ![1 / 2, 1 / 3, 1 / 6]) :
    ((mappedTriangulation rotation rotation_mem_iff triangulation).faceMap 0 z : Space).1 =
      ![1 / 3, 1 / 6, 1 / 2, 0] := by
  change coords 0 (z : Fin 3 → ℝ) ∘ cornerCycle = _
  rw [hz]
  funext j
  fin_cases j <;> rfl

theorem isCornerFlag_fourLines (x : ℚ) (f : Fin 4) (i : Fin 3) (y : idealTriangle) :
    IsCornerFlag triangulation (fourLineSystem x) f i y (fourLines x (vertex f i) : Flag ℚ 2) := by
  refine (isCornerFlag_constant_iff
    (p := ⟨corner (vertex f i), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)
    (tendsto_corner f i)).2 ?_
  exact (congrArg (fun k => (fourLines x k : Flag ℚ 2)) (cornerIndex_corner _ _)).symm

/-- Three lines, pairwise different, are generic. -/
theorem isGenericTriple_two {k : Type*} [Field k] (g : Fin 3 → GL (Fin 2) k)
    (h : ∀ i j, i < j → (g i : Matrix (Fin 2) (Fin 2) k) 0 0 * (g j : Matrix (Fin 2) (Fin 2) k) 1 0 -
      (g i : Matrix (Fin 2) (Fin 2) k) 1 0 * (g j : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0) :
    IsGenericTriple fun i => (g i : Flag k 2) := by
  rw [isGenericTriple_mk_iff]
  intro a ha
  rw [Fin.sum_univ_three] at ha
  have : a = ![2, 0, 0] ∨ a = ![0, 2, 0] ∨ a = ![0, 0, 2] ∨ a = ![1, 1, 0] ∨ a = ![1, 0, 1] ∨
      a = ![0, 1, 1] := by
    simp only [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero_pi, IsEmpty.forall_iff]
    simp
    omega
  have hd : ∀ i, (g i : Matrix (Fin 2) (Fin 2) k) 0 0 * (g i : Matrix (Fin 2) (Fin 2) k) 1 1 -
      (g i : Matrix (Fin 2) (Fin 2) k) 1 0 * (g i : Matrix (Fin 2) (Fin 2) k) 0 1 ≠ 0 := fun i => by
    have := ((Matrix.isUnit_iff_isUnit_det _).1 (g i).isUnit).ne_zero
    rw [det_fin_two] at this
    rwa [mul_comm ((g i : Matrix (Fin 2) (Fin 2) k) 1 0)]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [wedgeMinor, dif_pos (by simp [Fin.sum_univ_three]), det_fin_two]
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 1 2 (by decide)

/-- A real example, with its value: for `x ≠ 0, -1` the four lines have coordinates, and that of
the edge from `∞` to `0`, with `-1` and `x` on its two sides, is `1 / x`. -/
theorem hasCoordinates_fourLines (x : ℚ) (h0 : x ≠ 0) (h1 : x ≠ -1) :
    ∃ c, HasCoordinates triangulation edgeOrientation (fourLineSystem x) c ∧
      c (.inr (1, ⟨1, by simp⟩)) = x⁻¹ := by
  let G : Fin 6 → Fin 4 → GL (Fin 2) ℚ := fun e =>
    ![fourLines x (vertex (edgeOrientation e).1 (edgeOrientation e).2),
      fourLines x (vertex (otherSide e).1 ((otherSide e).2 + 2)),
      fourLines x (vertex (edgeOrientation e).1 ((edgeOrientation e).2 + 1)),
      fourLines x (vertex (edgeOrientation e).1 ((edgeOrientation e).2 + 2))]
  refine ⟨Sum.elim
    (fun p => vertexCoordinate (fun i => (fourLines x (vertex p.1 i) : Flag ℚ 2)) p.2.1)
    (fun p => edgeCoordinate (fun i => (G p.1 i : Flag ℚ 2)) p.2.1),
    ⟨fun f => ⟨_, fun i => isCornerFlag_fourLines x f i _, isGenericTriple_two _ ?_,
      fun a => rfl⟩,
     fun e => ⟨?_, (otherSide e).1, (otherSide e).2, ?_, ?_, fun i => (G e i : Flag ℚ 2),
      isCornerFlag_fourLines x _ _ _, isCornerFlag_fourLines x _ _ _,
      isCornerFlag_fourLines x _ _ _, isCornerFlag_fourLines x _ _ _, fun a => rfl⟩⟩, ?_⟩
  · have ha : ∀ a b : Fin 4, a ≠ b →
        (fourLines x a : Matrix (Fin 2) (Fin 2) ℚ) 0 0 *
            (fourLines x b : Matrix (Fin 2) (Fin 2) ℚ) 1 0 -
          (fourLines x a : Matrix (Fin 2) (Fin 2) ℚ) 1 0 *
            (fourLines x b : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ≠ 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd rfl hab
          | (simp [fourLines, lineMatrix, GeneralLinearGroup.mkOfDetNeZero, h0]
             try (intro e; exact h1 (by linarith)))
    exact fun i j hij => ha _ _ (by
      fin_cases f <;> fin_cases i <;> fin_cases j <;> simp_all [vertex])
  · rw [triangulation_side]; fin_cases e <;> rfl
  · rw [triangulation_side]; fin_cases e <;> rfl
  · fin_cases e <;> decide
  · show edgeCoordinate (fun i => (G 1 i : Flag ℚ 2)) 1 = x⁻¹
    rw [← FlagSanity.edgeCoordinate_lines x]
    exact congrArg (fun G => edgeCoordinate G 1) (funext fun i => by fin_cases i <;> rfl)

/-- With one line at all four punctures the tetrahedron has no coordinates. -/
theorem not_hasCoordinates_tetrahedron (c : ChartIndex (Fin 4) (Fin 6) 2 → ℚ) :
    ¬ HasCoordinates triangulation edgeOrientation
      (constantSystem fun _ : corners => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)) c :=
  not_hasCoordinates_equalFlags 1 c

/-- The lines `∞, -1, 0, 2` give the edge from `∞` to `0` the coordinate `1 / 2`. -/
theorem hasCoordinates_fourLines_two :
    ∃ c, HasCoordinates triangulation edgeOrientation (fourLineSystem 2) c ∧
      c (.inr (1, ⟨1, by simp⟩)) = 2⁻¹ :=
  hasCoordinates_fourLines 2 (by norm_num) (by norm_num)

/-- A non-example: orientations whose sides are not on their edges give no coordinates, here
all six edges of the tetrahedron oriented by sides of the edge `0`. -/
theorem not_hasCoordinates_sideElsewhere (c : ChartIndex (Fin 4) (Fin 6) 3 → ZMod 7) :
    ¬ HasCoordinates triangulation (fun _ => edgeOrientation 0) TetrahedralSystemThree.fourFlagSystem
      c := fun h => by
  have h1 := (h.2 1).1
  rw [triangulation_side] at h1
  revert h1
  decide

/-- Link with the definition of a framed local system, a pair of transport and framing: each is
given by some matrices, and two given by the same matrices have equal transports and flags. -/
theorem exists_isGivenByMatrices {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M]
    {P : Finset M} (L : FramedLocalSystem K m P) :
    (∃ A B, L.IsGivenByMatrices A B) ∧ ∀ L' : FramedLocalSystem K m P, ∀ A B,
      L.IsGivenByMatrices A B → L'.IsGivenByMatrices A B →
        (∀ ⦃a b : ↥((P : Set M)ᶜ)⦄ (γ : Path a b),
          transport L.localSystem γ = transport L'.localSystem γ) ∧
        ∀ p z, L.flag p z = L'.flag p z := by
  refine ⟨?_, fun L' A B h h' => ⟨fun a b γ => ?_, fun p z => ?_⟩⟩
  · choose u hu using fun (a b : ↥((P : Set M)ᶜ)) (γ : Path a b) =>
      QuotientGroup.mk_surjective (transport L.localSystem γ)
    choose v hv using fun p z => QuotientGroup.mk_surjective (L.flag p z)
    exact ⟨fun a b γ => (u a b γ).1, fun p z => (v p z).1,
      fun a b γ => ⟨u a b γ, rfl, (hu a b γ).symm⟩, fun p z => ⟨v p z, rfl, (hv p z).symm⟩⟩
  · obtain ⟨u, hu, e⟩ := h.1 γ
    obtain ⟨u', hu', e'⟩ := h'.1 γ
    rw [e, e', Units.ext (hu.trans hu'.symm)]
  · obtain ⟨u, hu, e⟩ := h.2 p z
    obtain ⟨u', hu', e'⟩ := h'.2 p z
    rw [e, e', Units.ext (hu.trans hu'.symm)]

/-- Changing the trivialisations by `g` amounts to the action `A γ ↦ g_b A γ g_a⁻¹` on the
matrices of the paths from `a` to `b` and to left multiplication of those of the flags (p. 190,
(12.27), and the left action of p. 8). -/
theorem isGivenByMatrices_changeOfTrivialisation {K : Type v} [Field K] {m : ℕ} {M : Type u}
    [TopologicalSpace M] {P : Finset M} {L L' : FramedLocalSystem K m P}
    {A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K}
    {B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K} (hL : L.IsGivenByMatrices A B)
    (g : ↥((P : Set M)ᶜ) → GL (Fin m) K)
    (hg : L.IsIsomorphism L' fun z => ProjGenLinGroup.mk (g z))
    (hflag : ∀ p z, L'.flag p z = g z • L.flag p z) :
    L'.IsGivenByMatrices (fun a b γ => (g b).1 * A γ * ((g a)⁻¹).1)
      fun p z => (g z).1 * B p z := by
  refine ⟨fun a b γ => ?_, fun p z => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := hL.1 γ
    refine ⟨g b * u * (g a)⁻¹, by rw [Units.val_mul, Units.val_mul, hu], ?_⟩
    rw [hg.1 a b γ, hu', map_mul, map_mul, map_inv]
  · obtain ⟨u, hu, hu'⟩ := hL.2 p z
    exact ⟨g z * u, by rw [Units.val_mul, hu], by rw [hflag p z, hu']; rfl⟩

/-- A real example: in the standard trivialisation the system of four lines is given by nonzero
scalar matrices and by the matrices of the lines. -/
theorem isGivenByMatrices_fourLines :
    (fourLineSystem 2).IsGivenByMatrices (fun _ _ _ => Matrix.diagonal fun _ => (3 : ℚ))
      fun p _ => fourLines 2 (cornerIndex p) := by
  refine ⟨fun a b γ => ?_, fun p z => ⟨_, rfl, rfl⟩⟩
  refine ⟨GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (3 : ℚ) (by norm_num)), ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [ProjGenLinGroup.mk_scalar]; rfl

/-- A non-example: trivial transport is not given by a matrix that is not scalar. -/
theorem not_isGivenByMatrices_shear (B : corners → ↥((corners : Set Space)ᶜ) →
    Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ (fourLineSystem 2).IsGivenByMatrices (fun _ _ _ => !![1, 1; 0, 1]) B := by
  rintro ⟨h, -⟩
  obtain ⟨u, hu, hu'⟩ := h (Path.refl (triangulation.faceMap 0 triangleCentre))
  have hu' : ProjGenLinGroup.mk u = 1 := hu'.symm
  obtain ⟨c, hc⟩ :=
    GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ℚ) ▸ ProjGenLinGroup.mk_eq_one.1 hu'
  have h01 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hc
  simp [hu] at h01

/-- A non-example: the lines are spanned by the first columns of their matrices, not by the first
rows. -/
theorem not_isGivenByMatrices_transpose (A : ∀ ⦃a b : ↥((corners : Set Space)ᶜ)⦄,
    Path a b → Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ (fourLineSystem 2).IsGivenByMatrices A
      fun p _ => (fourLines 2 (cornerIndex p) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ := by
  rintro ⟨-, h⟩
  obtain ⟨u, hu, hu'⟩ := h ⟨corner 1, Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩
    (triangulation.faceMap 0 triangleCentre)
  have hu : (u : Matrix (Fin 2) (Fin 2) ℚ) = (fourLines 2 1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ :=
    hu.trans (congrArg (fun k => (fourLines 2 k : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) (cornerIndex_corner _ _))
  have hu' : (fourLines 2 1 : Flag ℚ 2) = (u : Flag ℚ 2) :=
    (congrArg (fun k => (fourLines 2 k : Flag ℚ 2)) (cornerIndex_corner _ _)).symm.trans hu'
  have h10 : ((fourLines 2 1)⁻¹ * u : GL (Fin 2) ℚ).1 1 0 = 0 :=
    QuotientGroup.eq.1 hu' (show (0 : Fin 2) < 1 by decide)
  rw [Units.val_mul, hu, coe_units_inv] at h10
  simp [fourLines, lineMatrix, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two] at h10

open TetrahedralSystemThree in
theorem isCornerFlag_fourFlags (f : Fin 4) (i : Fin 3) (y : idealTriangle) :
    IsCornerFlag triangulation fourFlagSystem f i y
      (fourFlags (vertex f i) : Flag (ZMod 7) 3) := by
  refine (isCornerFlag_constant_iff
    (p := ⟨corner (vertex f i), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)
    (tendsto_corner f i)).2 ?_
  exact (congrArg (fun k => (fourFlags k : Flag (ZMod 7) 3)) (cornerIndex_corner _ _)).symm

open TetrahedralSystemThree in
/-- For `m = 3` a face has its triple ratio and an edge two different values, the first at its
tail: with four flags over the field with seven elements the face `023` has `4` and the edge from
`0` to `2` has `2` and then `3`. -/
theorem hasCoordinates_fourFlags :
    ∃ c, HasCoordinates triangulation edgeOrientation fourFlagSystem c ∧
      c (.inl (2, ⟨![1, 1, 1], by decide⟩)) = 4 ∧
      c (.inr (1, ⟨1, by decide⟩)) = 2 ∧ c (.inr (1, ⟨2, by decide⟩)) = 3 := by
  let G : Fin 6 → Fin 4 → GL (Fin 3) (ZMod 7) := fun e =>
    ![fourFlags (vertex (edgeOrientation e).1 (edgeOrientation e).2),
      fourFlags (vertex (otherSide e).1 ((otherSide e).2 + 2)),
      fourFlags (vertex (edgeOrientation e).1 ((edgeOrientation e).2 + 1)),
      fourFlags (vertex (edgeOrientation e).1 ((edgeOrientation e).2 + 2))]
  refine ⟨Sum.elim
    (fun p => vertexCoordinate (fun i => (fourFlags (vertex p.1 i) : Flag (ZMod 7) 3)) p.2.1)
    (fun p => edgeCoordinate (fun i => (G p.1 i : Flag (ZMod 7) 3)) p.2.1),
    ⟨fun f => ⟨_, fun i => isCornerFlag_fourFlags f i _,
      (isGenericTriple_mk_iff _).2 (wedgeMinor_ne_zero f), fun a => rfl⟩,
     fun e => ⟨?_, (otherSide e).1, (otherSide e).2, ?_, ?_, fun i => (G e i : Flag (ZMod 7) 3),
      isCornerFlag_fourFlags _ _ _, isCornerFlag_fourFlags _ _ _,
      isCornerFlag_fourFlags _ _ _, isCornerFlag_fourFlags _ _ _, fun a => rfl⟩⟩,
    vertexCoordinate_face, ?_, ?_⟩
  · rw [triangulation_side]; fin_cases e <;> rfl
  · rw [triangulation_side]; fin_cases e <;> rfl
  · fin_cases e <;> decide
  · refine Eq.trans ?_ edgeCoordinate_edge.1
    exact congrArg (fun G => edgeCoordinate G 1) (funext fun i => by fin_cases i <;> rfl)
  · refine Eq.trans ?_ edgeCoordinate_edge.2
    exact congrArg (fun G => edgeCoordinate G 2) (funext fun i => by fin_cases i <;> rfl)

end Tetrahedron

end FockGoncharov.ChartSanity
