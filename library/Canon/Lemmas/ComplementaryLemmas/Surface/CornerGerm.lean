/-
The germs of the faces of an ideal triangulation at their corners, in the square of two faces.
-/
import Canon.Surface.IdealTriangulation.DecoratedFlip.CornerGerm
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Lemmas.Surface.IdealRealization.FaceStep
import Canon.Lemmas.Surface.NormalCurvePieces.Lift

/-!
# The corners of the faces of a square, before and after a diagonal exchange

Two faces `f₁ ≠ f₂` of an ideal triangulation `T`, glued along the side `k₁` of `f₁` and the side
`k₂` of `f₂`, form a square, which `Surface.SquareChart.chart` parametrises by the plane square
`[-1, 1] × [-1, 1]` without its corners.  This file describes the germs of the two faces at their
corners (`ComplementaryLemmas.cornerGerm`) in this parametrisation, and uses it to compare the corners of
the triangles before and after the diagonal exchange in the square.

The edges of the new triangulation leave four places for its two triangles in general: the new
parametrisation of the square is the old one turned by a quarter, one way or the other, or
reflected.  Two conditions on the corners single out one of the four places, and then the new
triangulation is determined up to isotopy together with all its triangles and their corners.

## Main statements

* `cornerGerm_le_sup_iff`, `cornerGerm_le_cornerGerm_iff`: the corners of a triangulation are told
  apart by their germs.
* `cornerGerm_of_turn`: where the corners of the new triangles are.
* `exists_isotopic_faces`: the isotopy between two results.
* `faceSet_eq_of_cornerGerm_eq`: the triangles outside the square.
* `cornerGerm_diagonalExchange`: the corners of the straight diagonal exchange.
* `cornerGerm_mirrored`: the corners of the mirror image of a triangulation.
* `not_cornerGerm_le_fst`, `not_cornerGerm_le_snd`: places where a corner of a new triangle cannot
  be.
-/

open Topology Metric Set Filter

namespace ComplementaryLemmas

namespace CornerGerm

open Surface SquareChart IdealTriangulation DiagonalExchange

/-! ### Two triangles in the plane square -/

/-- The image of a filter under a map onto a set with a continuous inverse there. -/
theorem map_eq_inf_principal {X Y : Type*} {φ : X → Y} {ψ : Y → X} {D : Set Y} {l : Filter X}
    {m : Filter Y} (h₁ : Tendsto φ l m) (h₂ : ∀ x, φ x ∈ D) (h₃ : Tendsto ψ m l)
    (h₄ : ∀ y ∈ D, φ (ψ y) = y) : map φ l = m ⊓ 𝓟 D := by
  refine le_antisymm (le_inf h₁ (tendsto_principal.2 (Eventually.of_forall h₂))) fun s hs => ?_
  rw [mem_inf_principal]
  filter_upwards [h₃ hs] with y hy hyD
  exact h₄ y hyD ▸ hy

/-- The filter of the points of the plane square without corners which approach the point `c`. -/
abbrev near (c : Square) : Filter Punctured := comap Subtype.val (𝓝 c)

/-- The points of the ideal triangle which approach its missing vertex `j`. -/
abbrev vertexNear (j : Fin 3) : Filter idealTriangle := comap Subtype.val (𝓝 (Pi.single j 1))

/-- The points of the triangle `x ≤ y` of the plane square. -/
def above : Set Punctured := {z | px z ≤ py z}

/-- The points of the triangle `y ≤ x` of the plane square. -/
def below : Set Punctured := {z | py z ≤ px z}

/-- The affine parametrisation of a triangle of the plane square and its inverse are continuous
at the corners. -/
theorem map_upper {k j : Fin 3} {c : Square}
    (h₁ : ((2 * (Pi.single j 1 : Fin 3 → ℝ) (k + 1) - 1, 1 - 2 * (Pi.single j 1 : Fin 3 → ℝ) k) :
      ℝ × ℝ) = c)
    (h₂ : tri k ((1 - max (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2)
      ((1 + min (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2)
      ((max (c : ℝ × ℝ).1 (c : ℝ × ℝ).2 - min (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2) =
        Pi.single j 1) : map (upper k) (vertexNear j) = near c ⊓ 𝓟 above := by
  refine map_eq_inf_principal (ψ := upperCoord k) ?_ (px_upper_le k) ?_ fun z hz =>
    upper_upperCoord k hz
  · rw [near, tendsto_comap_iff, tendsto_subtype_rng, ← h₁]
    have hc : Continuous fun u : Fin 3 → ℝ => ((2 * u (k + 1) - 1, 1 - 2 * u k) : ℝ × ℝ) := by
      fun_prop
    exact (hc.tendsto _).comp tendsto_comap
  · rw [vertexNear, tendsto_comap_iff, ← h₂]
    have hc : Continuous fun p : ℝ × ℝ => tri k ((1 - max p.1 p.2) / 2) ((1 + min p.1 p.2) / 2)
        ((max p.1 p.2 - min p.1 p.2) / 2) :=
      continuous_tri k (by fun_prop) (by fun_prop) (by fun_prop)
    exact (hc.tendsto _).comp ((continuous_subtype_val.tendsto c).comp tendsto_comap)

theorem map_lower {l j : Fin 3} {c : Square}
    (h₁ : ((1 - 2 * (Pi.single j 1 : Fin 3 → ℝ) (l + 1), 2 * (Pi.single j 1 : Fin 3 → ℝ) l - 1) :
      ℝ × ℝ) = c)
    (h₂ : tri l ((1 + min (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2)
      ((1 - max (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2)
      ((max (c : ℝ × ℝ).1 (c : ℝ × ℝ).2 - min (c : ℝ × ℝ).1 (c : ℝ × ℝ).2) / 2) =
        Pi.single j 1) : map (lower l) (vertexNear j) = near c ⊓ 𝓟 below := by
  refine map_eq_inf_principal (ψ := lowerCoord l) ?_ (py_lower_le l) ?_ fun z hz =>
    lower_lowerCoord l hz
  · rw [near, tendsto_comap_iff, tendsto_subtype_rng, ← h₁]
    have hc : Continuous fun u : Fin 3 → ℝ => ((1 - 2 * u (l + 1), 2 * u l - 1) : ℝ × ℝ) := by
      fun_prop
    exact (hc.tendsto _).comp tendsto_comap
  · rw [vertexNear, tendsto_comap_iff, ← h₂]
    have hc : Continuous fun p : ℝ × ℝ => tri l ((1 + min p.1 p.2) / 2) ((1 - max p.1 p.2) / 2)
        ((max p.1 p.2 - min p.1 p.2) / 2) :=
      continuous_tri l (by fun_prop) (by fun_prop) (by fun_prop)
    exact (hc.tendsto _).comp ((continuous_subtype_val.tendsto c).comp tendsto_comap)

/-- The coordinates of the vertices of the standard triangle. -/
theorem single_coords (k : Fin 3) :
    ((Pi.single k 1 : Fin 3 → ℝ) k = 1 ∧ (Pi.single k 1 : Fin 3 → ℝ) (k + 1) = 0 ∧
      (Pi.single k 1 : Fin 3 → ℝ) (k + 2) = 0) ∧
    ((Pi.single (k + 1) 1 : Fin 3 → ℝ) k = 0 ∧ (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 1) = 1 ∧
      (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2) = 0) ∧
    (Pi.single (k + 2) 1 : Fin 3 → ℝ) k = 0 ∧ (Pi.single (k + 2) 1 : Fin 3 → ℝ) (k + 1) = 0 ∧
      (Pi.single (k + 2) 1 : Fin 3 → ℝ) (k + 2) = 1 := by
  have h1 : k + 1 ≠ k := by fin_cases k <;> decide
  have h2 : k + 2 ≠ k := by fin_cases k <;> decide
  have h3 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- A vector is determined by its coordinates. -/
theorem tri_eq (k : Fin 3) {a b c : ℝ} {v : Fin 3 → ℝ} (h₀ : a = v k) (h₁ : b = v (k + 1))
    (h₂ : c = v (k + 2)) : tri k a b c = v := by
  funext i
  rcases fin_three_cases k i with rfl | rfl | rfl
  · rw [tri_self, h₀]
  · rw [tri_add_one, h₁]
  · rw [tri_add_two, h₂]

theorem map_upper_self (k : Fin 3) : map (upper k) (vertexNear k) = near cornerP ⊓ 𝓟 above := by
  obtain ⟨⟨a, b, c⟩, -, -⟩ := single_coords k
  refine map_upper ?_ (tri_eq k ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerP]
  · rw [a]; norm_num [cornerP]
  · rw [b]; norm_num [cornerP]
  · rw [c]; norm_num [cornerP]

theorem map_upper_one (k : Fin 3) :
    map (upper k) (vertexNear (k + 1)) = near cornerR ⊓ 𝓟 above := by
  obtain ⟨-, ⟨a, b, c⟩, -⟩ := single_coords k
  refine map_upper ?_ (tri_eq k ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerR]
  all_goals norm_num [cornerR, a, b, c]

theorem map_upper_two (k : Fin 3) :
    map (upper k) (vertexNear (k + 2)) = near cornerA ⊓ 𝓟 above := by
  obtain ⟨-, -, a, b, c⟩ := single_coords k
  refine map_upper ?_ (tri_eq k ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerA]
  all_goals norm_num [cornerA, a, b, c]

theorem map_lower_self (l : Fin 3) : map (lower l) (vertexNear l) = near cornerR ⊓ 𝓟 below := by
  obtain ⟨⟨a, b, c⟩, -, -⟩ := single_coords l
  refine map_lower ?_ (tri_eq l ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerR]
  all_goals norm_num [cornerR, a, b, c]

theorem map_lower_one (l : Fin 3) :
    map (lower l) (vertexNear (l + 1)) = near cornerP ⊓ 𝓟 below := by
  obtain ⟨-, ⟨a, b, c⟩, -⟩ := single_coords l
  refine map_lower ?_ (tri_eq l ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerP]
  all_goals norm_num [cornerP, a, b, c]

theorem map_lower_two (l : Fin 3) :
    map (lower l) (vertexNear (l + 2)) = near cornerB ⊓ 𝓟 below := by
  obtain ⟨-, -, a, b, c⟩ := single_coords l
  refine map_lower ?_ (tri_eq l ?_ ?_ ?_)
  · rw [a, b]; norm_num [cornerB]
  all_goals norm_num [cornerB, a, b, c]

/-- There are points of the open triangle as close to a vertex as one wishes. -/
theorem frequently_pos (j : Fin 3) :
    ∃ᶠ u : idealTriangle in vertexNear j, ∀ i, 0 < (u : Fin 3 → ℝ) i := by
  have ht : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) ≤ 1 / 3 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])⟩
  let p : ℕ → idealTriangle := fun n =>
    ⟨tri j (1 - 2 * (1 / ((n : ℝ) + 3))) (1 / ((n : ℝ) + 3)) (1 / ((n : ℝ) + 3)),
      tri_mem j (by linarith [(ht n).2]) (ht n).1.le (ht n).1.le (by ring)
        (by linarith [(ht n).1]) (by linarith [(ht n).2]) (by linarith [(ht n).2])⟩
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 3)
    refine h.congr fun n => ?_
    simp
  have hp : Tendsto p atTop (vertexNear j) := by
    obtain ⟨⟨a, b, c⟩, -, -⟩ := single_coords j
    have hc : Continuous fun t : ℝ => tri j (1 - 2 * t) t t :=
      continuous_tri j (by fun_prop) (by fun_prop) (by fun_prop)
    have h1 : tri j (1 - 2 * 0) 0 0 = (Pi.single j 1 : Fin 3 → ℝ) :=
      tri_eq j (by rw [a]; norm_num) b.symm c.symm
    rw [vertexNear, tendsto_comap_iff, ← h1]
    exact (hc.tendsto 0).comp h0
  refine hp.frequently (Eventually.frequently (Eventually.of_forall fun n i => ?_))
  rcases fin_three_cases j i with rfl | rfl | rfl
  · show 0 < tri _ _ _ _ _
    rw [tri_self]
    linarith [(ht n).2]
  · show 0 < tri _ _ _ _ _
    rw [tri_add_one]
    exact (ht n).1
  · show 0 < tri _ _ _ _ _
    rw [tri_add_two]
    exact (ht n).1

/-- Near the corner `(-1, 1)` the plane square is the triangle `x ≤ y`. -/
theorem near_cornerA : near cornerA ⊓ 𝓟 above = near cornerA := by
  refine inf_eq_left.2 (le_principal_iff.2 ?_)
  have h : {w : Square | (w : ℝ × ℝ).1 < (w : ℝ × ℝ).2} ∈ 𝓝 cornerA :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by norm_num [cornerA])
  exact mem_of_superset (preimage_mem_comap h) fun z (hz : px z < py z) => hz.le

/-- Near the corner `(1, -1)` the plane square is the triangle `y ≤ x`. -/
theorem near_cornerB : near cornerB ⊓ 𝓟 below = near cornerB := by
  refine inf_eq_left.2 (le_principal_iff.2 ?_)
  have h : {w : Square | (w : ℝ × ℝ).2 < (w : ℝ × ℝ).1} ∈ 𝓝 cornerB :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by norm_num [cornerB])
  exact mem_of_superset (preimage_mem_comap h) fun z (hz : py z < px z) => hz.le

/-- The two triangles fill the plane square. -/
theorem inf_above_sup_inf_below (l : Filter Punctured) : l ⊓ 𝓟 above ⊔ l ⊓ 𝓟 below = l := by
  rw [← inf_sup_left, sup_principal, inf_eq_left, le_principal_iff]
  exact univ_mem' fun z => le_total (px z) (py z)

/-! ### The germs of two faces glued along an edge -/

section Chart

variable {F E : Type*} {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
  {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}

variable (f₂ k₂) in
/-- The germs of the first face, in the parametrisation of the square. -/
theorem cornerGerm_fst :
    cornerGerm T f₁ k₁ = map (chart T f₁ k₁ f₂ k₂) (near cornerP ⊓ 𝓟 above) ∧
      cornerGerm T f₁ (k₁ + 1) = map (chart T f₁ k₁ f₂ k₂) (near cornerR ⊓ 𝓟 above) ∧
      cornerGerm T f₁ (k₁ + 2) = map (chart T f₁ k₁ f₂ k₂) (near cornerA) := by
  have h : T.faceMap f₁ = chart T f₁ k₁ f₂ k₂ ∘ upper k₁ := funext fun u => (chart_upper u).symm
  rw [← near_cornerA, ← map_upper_self k₁, ← map_upper_one k₁, ← map_upper_two k₁, map_map,
    map_map, map_map, ← h]
  exact ⟨rfl, rfl, rfl⟩

/-- The germs of the second face, in the parametrisation of the square. -/
theorem cornerGerm_snd (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    cornerGerm T f₂ k₂ = map (chart T f₁ k₁ f₂ k₂) (near cornerR ⊓ 𝓟 below) ∧
      cornerGerm T f₂ (k₂ + 1) = map (chart T f₁ k₁ f₂ k₂) (near cornerP ⊓ 𝓟 below) ∧
      cornerGerm T f₂ (k₂ + 2) = map (chart T f₁ k₁ f₂ k₂) (near cornerB) := by
  have h : T.faceMap f₂ = chart T f₁ k₁ f₂ k₂ ∘ lower k₂ :=
    funext fun u => (chart_lower hf hd u).symm
  rw [← near_cornerB, ← map_lower_self k₂, ← map_lower_one k₂, ← map_lower_two k₂, map_map,
    map_map, map_map, ← h]
  exact ⟨rfl, rfl, rfl⟩

variable (f₂ k₂) in
/-- The first face is the image of the triangle `x ≤ y` of the plane square. -/
theorem faceSet_fst : T.faceSet f₁ = chart T f₁ k₁ f₂ k₂ '' above := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨upper k₁ u, px_upper_le k₁ u, chart_upper u⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (chart_of_le hz).symm⟩

/-- The second face is the image of the triangle `y ≤ x` of the plane square. -/
theorem faceSet_snd (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    T.faceSet f₂ = chart T f₁ k₁ f₂ k₂ '' below := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨lower k₂ u, py_lower_le k₂ u, chart_lower hf hd u⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (chart_of_ge hf hd hz).symm⟩

/-- A corner of a face which lies in two corners together is one of them. -/
theorem cornerGerm_le_sup_iff {f g g' : F} {i j j' : Fin 3} :
    cornerGerm T f i ≤ cornerGerm T g j ⊔ cornerGerm T g' j' ↔
      (f = g ∧ i = j) ∨ (f = g' ∧ i = j') := by
  refine ⟨fun h => ?_, ?_⟩
  · have half : ∀ m : Fin 3, ∀ᶠ u : idealTriangle in vertexNear m,
        1 / 2 < (u : Fin 3 → ℝ) m := by
      intro m
      have h1 : {v : Fin 3 → ℝ | 1 / 2 < v m} ∈ 𝓝 (Pi.single m 1 : Fin 3 → ℝ) :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by
          rw [mem_ofPred_eq, Pi.single_eq_same]
          norm_num)
      exact preimage_mem_comap h1
    have h1 : T.faceMap g '' {u | 1 / 2 < (u : Fin 3 → ℝ) j} ∪
        T.faceMap g' '' {u | 1 / 2 < (u : Fin 3 → ℝ) j'} ∈ cornerGerm T f i :=
      h (union_mem_sup (image_mem_map (half j)) (image_mem_map (half j')))
    obtain ⟨u, hu, hui, hu'⟩ := ((frequently_pos i).and_eventually ((half i).and h1)).exists
    have key : ∀ m : Fin 3, 1 / 2 < (u : Fin 3 → ℝ) m → i = m := by
      intro m hm
      have hs := idealTriangle_sum_three u.2
      have h0 := hu 0
      have h1 := hu 1
      have h2 := hu 2
      fin_cases i <;> fin_cases m <;> first | rfl | (simp at hui hm; linarith)
    rcases hu' with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
    · obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hu hvu.symm
      exact Or.inl ⟨rfl, key j hv⟩
    · obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hu hvu.symm
      exact Or.inr ⟨rfl, key j' hv⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_sup_left
    · exact le_sup_right

/-- The corners of the faces of a triangulation are told apart by their germs. -/
theorem cornerGerm_le_cornerGerm_iff {f g : F} {i j : Fin 3} :
    cornerGerm T f i ≤ cornerGerm T g j ↔ f = g ∧ i = j := by
  rw [← sup_idem (cornerGerm T g j), cornerGerm_le_sup_iff, or_self_iff]

/-- Two points of the plane square near which the parametrisation has the same values are
equal, as soon as the first is approached by points of the open square. -/
theorem eq_of_map_chart_le (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {c d : Square}
    {l : Filter Punctured} (hl : l ≤ near c) (hi : ∃ᶠ z in l, z ∈ SquareChart.inner)
    (h : map (chart T f₁ k₁ f₂ k₂) l ≤ map (chart T f₁ k₁ f₂ k₂) (near d)) : c = d := by
  by_contra hcd
  obtain ⟨U, V, hU, hV, hcU, hdV, hUV⟩ := t2_separation hcd
  have h1 : chart T f₁ k₁ f₂ k₂ '' (Subtype.val ⁻¹' V) ∈ map (chart T f₁ k₁ f₂ k₂) l :=
    h (image_mem_map (preimage_mem_comap (hV.mem_nhds hdV)))
  have h2 : Subtype.val ⁻¹' U ∈ l := hl (preimage_mem_comap (hU.mem_nhds hcU))
  obtain ⟨z, hz, ⟨v, hv, hvz⟩, hzU⟩ := (hi.and_eventually (inter_mem h1 h2)).exists
  obtain rfl := eq_of_chart_eq hf hd hz hvz.symm
  exact Set.disjoint_left.1 hUV hzU hv

/-- The corners `0` and `1` of every face of the mirror image of a triangulation are exchanged. -/
theorem cornerGerm_mirrored (T : IdealTriangulation S F E) (f : F) (j : Fin 3) :
    cornerGerm T.mirrored f j = cornerGerm T f (Equiv.swap 0 1 j) := by
  have h1 : ∀ i : Fin 3, Tendsto mirror (vertexNear i) (vertexNear (Equiv.swap 0 1 i)) := by
    intro i
    have hc : Continuous fun v : Fin 3 → ℝ => fun m => v (Equiv.swap 0 1 m) := by fun_prop
    have h2 : (fun m => (Pi.single i 1 : Fin 3 → ℝ) (Equiv.swap 0 1 m)) =
        Pi.single (Equiv.swap 0 1 i) 1 := by
      funext m
      simp only [Pi.single_apply, Equiv.swap_apply_eq_iff]
    rw [vertexNear, vertexNear, tendsto_comap_iff, ← h2]
    exact (hc.tendsto _).comp tendsto_comap
  have h3 : map mirror (vertexNear j) = vertexNear (Equiv.swap 0 1 j) := by
    refine le_antisymm (h1 j) ?_
    have h4 := map_mono (m := mirror) (h1 (Equiv.swap 0 1 j))
    rw [Equiv.swap_apply_self, map_map,
      show (mirror ∘ mirror : idealTriangle → idealTriangle) = id from funext mirror_mirror,
      map_id] at h4
    exact h4
  show map (T.faceMap f ∘ mirror) (vertexNear j) = map (T.faceMap f) (vertexNear _)
  rw [← map_map, h3]

end Chart

/-! ### The corners of the square after a diagonal exchange -/

section Exchange

variable {F E : Type*} [DecidableEq F] {S : Type*} [TopologicalSpace S]
  {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- After a diagonal exchange the new parametrisation of the square is the old one composed with
a homeomorphism of the plane square, which carries the ends of the new diagonal to the corners
off the old diagonal. -/
theorem exists_square (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) :
    ∃ (G : Square ≃ₜ Square) (g : Punctured ≃ₜ Punctured), (∀ z, (g z : Square) = G z) ∧
      (∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1) ∧
      (∀ z, chart T f₁ k₁ f₂ k₂ (g z) = chart T' f₁ k₁ f₂ k₂ z) ∧
      ((G cornerP = cornerA ∧ G cornerR = cornerB) ∨
        (G cornerP = cornerB ∧ G cornerR = cornerA)) := by
  have hd := h.2.1
  obtain ⟨G, hGc, hG, hGchart⟩ := (h.inSquare hf).exists_homeomorph_square hf hd
  have hsub : ∀ w : Square, w ∈ (cornersᶜ : Set Square) ↔ G w ∈ (cornersᶜ : Set Square) :=
    fun w => ⟨map_notMem_corners hGc, fun hw hwc => hw (hGc ▸ mem_image_of_mem G hwc)⟩
  refine ⟨G, G.subtype hsub, fun z => rfl, hG, fun z => hGchart z _ rfl, ?_⟩
  have eA := (h.inSquare hf).eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerA_mem
    (h.accumulates_cornerA hf)
  have eB := (h.inSquare hf).eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerB_mem
    (h.accumulates_cornerB hf)
  rcases eA with eA | eA <;> rcases eB with eB | eB
  · exact absurd (eA.trans eB.symm) cornerA_ne_cornerB
  · exact Or.inl ⟨eA.symm, eB.symm⟩
  · exact Or.inr ⟨eB.symm, eA.symm⟩
  · exact absurd (eA.trans eB.symm) cornerA_ne_cornerB

omit [DecidableEq F] in
/-- A homeomorphism of the plane square carries the points near a point to the points near its
image. -/
theorem map_near {G : Square ≃ₜ Square} {g : Punctured ≃ₜ Punctured}
    (hg : ∀ z, (g z : Square) = G z) (c : Square) : map g (near c) = near (G c) := by
  have h1 : Tendsto g (near c) (near (G c)) := by
    rw [near, near, tendsto_comap_iff]
    exact ((G.continuous.tendsto c).comp tendsto_comap).congr fun z => (hg z).symm
  have h2 : Tendsto g.symm (near (G c)) (near c) := by
    rw [near, near, tendsto_comap_iff]
    have h3 : Tendsto (fun z : Punctured => G.symm z) (near (G c)) (𝓝 (G.symm (G c))) :=
      (G.symm.continuous.tendsto _).comp tendsto_comap
    rw [G.symm_apply_apply] at h3
    refine h3.congr fun z => ?_
    rw [Homeomorph.symm_apply_eq, Function.comp_apply, ← hg, g.apply_symm_apply]
  refine le_antisymm h1 ?_
  have h4 := map_mono (m := g) h2
  rwa [map_map, show (g ∘ g.symm : Punctured → Punctured) = id from funext g.apply_symm_apply,
    map_id] at h4

omit [DecidableEq F] in
/-- There are points of the open square, in each of the two triangles, as close as one wishes to
the corners of that triangle. -/
theorem frequently_inner (k : Fin 3) (j : Fin 3) :
    (∃ᶠ z in map (upper k) (vertexNear j), z ∈ SquareChart.inner) ∧
      ∃ᶠ z in map (lower k) (vertexNear j), z ∈ SquareChart.inner :=
  ⟨frequently_map.2 ((frequently_pos j).mono fun _ h => upper_mem_inner.2 ⟨h _, h _⟩),
    frequently_map.2 ((frequently_pos j).mono fun _ h => lower_mem_inner.2 ⟨h _, h _⟩)⟩

/-- If the first face of a diagonal exchange has its vertex `k₁ + 1` at the vertex `k₁ + 2` of the
old first face, and the second face its vertex `k₂ + 2` at the vertex `k₁ + 1` of the old first
face, then the new parametrisation of the square is the old one turned by a quarter. -/
theorem exists_turn (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hA : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T' f₂ (k₂ + 2))
    (hB : cornerGerm T' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2)) :
    ∃ (G : Square ≃ₜ Square) (g : Punctured ≃ₜ Punctured), (∀ z, (g z : Square) = G z) ∧
      (∀ w : Square, ‖((G w : Square) : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1) ∧
      (∀ z, chart T f₁ k₁ f₂ k₂ (g z) = chart T' f₁ k₁ f₂ k₂ z) ∧
      G cornerP = cornerB ∧ G cornerR = cornerA ∧ G cornerA = cornerP ∧ G cornerB = cornerR := by
  obtain ⟨G, g, hg, hG, hχ, hends⟩ := exists_square h hf
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hmap : ∀ l : Filter Punctured, map (chart T' f₁ k₁ f₂ k₂) l =
      map (chart T f₁ k₁ f₂ k₂) (map g l) := fun l => by
    rw [map_map]
    exact congrArg (map · l) (funext fun z => (hχ z).symm)
  have hRA : G cornerR = cornerA := by
    rw [(cornerGerm_fst f₂ k₂).2.1, hmap, (cornerGerm_fst f₂ k₂).2.2] at hB
    refine eq_of_map_chart_le hf hd ((map_mono inf_le_left).trans (map_near hg _).le) ?_ hB
    rw [← map_upper_one k₁, frequently_map]
    refine (frequently_inner k₁ _).1.mono fun z hz => ?_
    rw [mem_inner_iff_norm_lt, hg, hG, ← mem_inner_iff_norm_lt]
    exact hz
  have hPB : G cornerP = cornerB := by
    rcases hends with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd (hRA.symm.trans h2) cornerA_ne_cornerB
    · exact h1
  have hBR : G cornerB = cornerR := by
    rw [(cornerGerm_fst f₂ k₂).2.1, (cornerGerm_snd hf hd').2.2, hmap, map_near hg] at hA
    refine (eq_of_map_chart_le hf hd inf_le_left ?_ hA).symm
    rw [← map_upper_one k₁]
    exact (frequently_inner k₁ _).1
  refine ⟨G, g, hg, hG, hχ, hPB, hRA, ?_, hBR⟩
  have hc : G cornerA ∈ corners := by
    by_contra hc
    have h1 : (g (g.symm ⟨G cornerA, hc⟩) : Square) = G cornerA := by rw [g.apply_symm_apply]
    rw [hg] at h1
    have h2 := (g.symm ⟨G cornerA, hc⟩).2
    rw [G.injective h1] at h2
    exact h2 cornerA_mem
  rcases eq_corner_of_mem hc with e | e | e | e
  · exact e
  · exact absurd (G.injective (e.trans hBR.symm)) cornerA_ne_cornerB
  · exact absurd (G.injective (e.trans hRA.symm)) cornerA_ne_cornerR
  · exact absurd (G.injective (e.trans hPB.symm)) cornerA_ne_cornerP

/-- The corners of the two new triangles of a diagonal exchange, in terms of the corners of the
two old ones. -/
theorem cornerGerm_of_turn (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hA : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T' f₂ (k₂ + 2))
    (hB : cornerGerm T' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2)) :
    cornerGerm T' f₂ (k₂ + 2) = cornerGerm T f₁ (k₁ + 1) ⊔ cornerGerm T f₂ k₂ ∧
      cornerGerm T' f₁ (k₁ + 2) = cornerGerm T f₁ k₁ ⊔ cornerGerm T f₂ (k₂ + 1) ∧
      cornerGerm T' f₁ (k₁ + 1) ⊔ cornerGerm T' f₂ k₂ = cornerGerm T f₁ (k₁ + 2) ∧
      cornerGerm T' f₁ k₁ ⊔ cornerGerm T' f₂ (k₂ + 1) = cornerGerm T f₂ (k₂ + 2) := by
  obtain ⟨G, g, hg, hG, hχ, hP, hR, hA', hB'⟩ := exists_turn h hf hA hB
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hmap : ∀ c : Square, map (chart T' f₁ k₁ f₂ k₂) (near c) =
      map (chart T f₁ k₁ f₂ k₂) (near (G c)) := fun c => by
    rw [← map_near hg, map_map]
    exact congrArg (map · _) (funext fun z => (hχ z).symm)
  obtain ⟨a₀, a₁, a₂⟩ := cornerGerm_fst (T := T) (f₁ := f₁) (k₁ := k₁) f₂ k₂
  obtain ⟨b₀, b₁, b₂⟩ := cornerGerm_snd hf hd
  obtain ⟨a₀', a₁', a₂'⟩ := cornerGerm_fst (T := T') (f₁ := f₁) (k₁ := k₁) f₂ k₂
  obtain ⟨b₀', b₁', b₂'⟩ := cornerGerm_snd hf hd'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b₂', hmap, hB', a₁, b₀, ← map_sup, inf_above_sup_inf_below]
  · rw [a₂', hmap, hA', a₀, b₁, ← map_sup, inf_above_sup_inf_below]
  · rw [a₁', b₀', ← map_sup, inf_above_sup_inf_below, hmap, hR, a₂]
  · rw [a₀', b₁', ← map_sup, inf_above_sup_inf_below, hmap, hP, b₂]

omit [DecidableEq F] in
/-- A homeomorphism of the plane square which preserves the diagonal and fixes the corner
`(-1, 1)` preserves the open triangle `x < y`. -/
theorem image_lt_subset (K : Square ≃ₜ Square) (hK : K '' closedDiag = closedDiag)
    (hA : K cornerA = cornerA) {w : Square} (hw : (w : ℝ × ℝ).1 < (w : ℝ × ℝ).2) :
    ((K w : Square) : ℝ × ℝ).1 < ((K w : Square) : ℝ × ℝ).2 := by
  have hconn : IsPreconnected {w : Square | (w : ℝ × ℝ).1 < (w : ℝ × ℝ).2} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have h : (Subtype.val : Square → ℝ × ℝ) '' {w : Square | (w : ℝ × ℝ).1 < (w : ℝ × ℝ).2} =
        closedBall 0 1 ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.2, ?_⟩
        rw [mem_ofPred_eq, sub_neg]
        exact hw
      · rintro ⟨hp, hp'⟩
        rw [mem_ofPred_eq, sub_neg] at hp'
        exact ⟨⟨p, hp⟩, hp', rfl⟩
    rw [h]
    have hlin : IsLinearMap ℝ fun p : ℝ × ℝ => p.1 - p.2 :=
      ⟨fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
    exact ((convex_closedBall _ _).inter (convex_halfSpace_lt hlin 0)).isPreconnected
  have hsub := IsPreconnected.subset_left_of_subset_union
    (u := {w : Square | (w : ℝ × ℝ).1 < (w : ℝ × ℝ).2})
    (v := {w : Square | (w : ℝ × ℝ).2 < (w : ℝ × ℝ).1})
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    (Set.disjoint_left.2 fun w h1 h2 => by
      rw [mem_ofPred_eq] at h1 h2
      exact lt_asymm h1 h2) ?_ ?_
    (hconn.image K K.continuous.continuousOn)
  · exact hsub (mem_image_of_mem K hw)
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_trichotomy ((K v : Square) : ℝ × ℝ).1 ((K v : Square) : ℝ × ℝ).2 with h | h | h
    · exact Or.inl h
    · have h1 : K v ∈ K '' closedDiag := by rw [hK]; exact h
      obtain ⟨u, hu, huv⟩ := h1
      rw [K.injective huv] at hu
      exact absurd hu hv.ne
    · exact Or.inr h
  · refine ⟨cornerA, ⟨cornerA, ?_, hA⟩, ?_⟩ <;> norm_num [cornerA]

/-- Two results of the same diagonal exchange whose new triangles have their vertices at the same
corners of the square differ by an isotopy which carries each edge, and each of the two new
triangles with its corners, onto the one with the same name, and moves nothing outside the open
square. -/
theorem exists_isotopic {T'' : IdealTriangulation S F E} (h' : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h'' : T.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hA' : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T' f₂ (k₂ + 2))
    (hB' : cornerGerm T' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2))
    (hA'' : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T'' f₂ (k₂ + 2))
    (hB'' : cornerGerm T'' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2)) :
    ∃ η : S ≃ₜ S, (Homeomorph.refl S).IsotopicB η ∧
      (∀ e, η '' T'.edgeSet e = T''.edgeSet e) ∧
      (∀ f, f = f₁ ∨ f = f₂ → η '' T'.faceSet f = T''.faceSet f ∧
        ∀ j, map η (cornerGerm T' f j) = cornerGerm T'' f j) ∧
      ∀ s, s ∉ chart T f₁ k₁ f₂ k₂ '' SquareChart.inner → η s = s := by
  have hd := h'.2.1
  have hd' := (h'.inSquare hf).2.1
  have hd'' := (h''.inSquare hf).2.1
  obtain ⟨G₁, g₁, hg₁, hG₁, hχ₁, hP₁, hR₁, hA₁, hB₁⟩ := exists_turn h' hf hA' hB'
  obtain ⟨G₂, g₂, hg₂, hG₂, hχ₂, hP₂, hR₂, hA₂, hB₂⟩ := exists_turn h'' hf hA'' hB''
  obtain ⟨H, hH, hHdiag⟩ := exists_fix_boundary G₁ G₂ hG₁ hG₂
    (Or.inl ⟨hP₁.trans hP₂.symm, hR₁.trans hR₂.symm⟩)
  obtain ⟨η, hiso, hη, hfix⟩ := exists_isotopic_push hf hd H hH
  -- the isotopy, seen in the two new parametrisations of the square
  let K : Square ≃ₜ Square := (G₁.trans H).trans G₂.symm
  let κ : Punctured ≃ₜ Punctured := (g₁.trans (fixRestrict H hH)).trans g₂.symm
  have hκ : ∀ z, (κ z : Square) = K z := by
    intro z
    show ((g₂.symm (fixRestrict H hH (g₁ z)) : Punctured) : Square) = G₂.symm (H (G₁ z))
    rw [eq_comm, Homeomorph.symm_apply_eq, ← hg₂, g₂.apply_symm_apply, ← hg₁]
    rfl
  have hχ : ∀ z, η (chart T' f₁ k₁ f₂ k₂ z) = chart T'' f₁ k₁ f₂ k₂ (κ z) := by
    intro z
    rw [← hχ₁, hη (g₁ z) (fixRestrict H hH (g₁ z)) rfl, ← hχ₂]
    congr 1
    exact (g₂.apply_symm_apply _).symm
  have hcorner : ∀ c, ‖(G₁ c : ℝ × ℝ)‖ = 1 → G₁ c = G₂ c → K c = c := by
    intro c hc h12
    show G₂.symm (H (G₁ c)) = c
    rw [hH _ hc, h12, G₂.symm_apply_apply]
  have hKP : K cornerP = cornerP :=
    hcorner _ (by rw [hP₁]; exact norm_of_mem_corners cornerB_mem) (hP₁.trans hP₂.symm)
  have hKR : K cornerR = cornerR :=
    hcorner _ (by rw [hR₁]; exact norm_of_mem_corners cornerA_mem) (hR₁.trans hR₂.symm)
  have hKA : K cornerA = cornerA :=
    hcorner _ (by rw [hA₁]; exact norm_of_mem_corners cornerP_mem) (hA₁.trans hA₂.symm)
  have hKB : K cornerB = cornerB :=
    hcorner _ (by rw [hB₁]; exact norm_of_mem_corners cornerR_mem) (hB₁.trans hB₂.symm)
  have hKdiag : K '' closedDiag = closedDiag := by
    have h1 : (K : Square → Square) = G₂.symm ∘ (H ∘ G₁) := rfl
    rw [h1, image_comp, image_comp, hHdiag, ← image_comp,
      show (G₂.symm ∘ G₂ : Square → Square) = id from funext G₂.symm_apply_apply, image_id]
  have hKdiag' : K.symm '' closedDiag = closedDiag := by
    conv_lhs => rw [← hKdiag]
    rw [← image_comp, show (K.symm ∘ K : Square → Square) = id from funext K.symm_apply_apply,
      image_id]
  have hlt : ∀ z : Punctured, px (κ z) < py (κ z) ↔ px z < py z := by
    intro z
    have e : ∀ w : Punctured, px w < py w ↔ ((w : Square) : ℝ × ℝ).1 < ((w : Square) : ℝ × ℝ).2 :=
      fun w => Iff.rfl
    rw [e, e, hκ]
    refine ⟨fun h => ?_, image_lt_subset K hKdiag hKA⟩
    have h2 := image_lt_subset K.symm hKdiag' (by rw [Homeomorph.symm_apply_eq, hKA]) h
    rwa [K.symm_apply_apply] at h2
  have heq : ∀ z : Punctured, px (κ z) = py (κ z) ↔ px z = py z := by
    intro z
    have e : ∀ w : Punctured, px w = py w ↔ (w : Square) ∈ closedDiag := fun w => Iff.rfl
    rw [e, e, hκ]
    constructor
    · intro h
      rw [← hKdiag] at h
      obtain ⟨v, hv, hvz⟩ := h
      exact K.injective hvz ▸ hv
    · intro h
      rw [← hKdiag]
      exact mem_image_of_mem K h
  have himage : ∀ D : Set Punctured, (∀ z, κ z ∈ D ↔ z ∈ D) → κ '' D = D := by
    intro D hD
    ext z
    refine ⟨?_, fun hz => ⟨κ.symm z, ?_, κ.apply_symm_apply z⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact (hD v).2 hv
    · rw [← hD, κ.apply_symm_apply]
      exact hz
  have habove : κ '' above = above := himage _ fun z => by
    show px (κ z) ≤ py (κ z) ↔ px z ≤ py z
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, heq]
  have hbelow : κ '' below = below := himage _ fun z => by
    show py (κ z) ≤ px (κ z) ↔ py z ≤ px z
    rw [← not_lt, ← not_lt, hlt]
  have hdiag : κ '' {z | z ∈ SquareChart.inner ∧ px z = py z} =
      {z | z ∈ SquareChart.inner ∧ px z = py z} := himage _ fun z =>
    ⟨fun h => ⟨mem_inner_of_px_eq_py ((heq z).1 h.2), (heq z).1 h.2⟩,
      fun h => ⟨mem_inner_of_px_eq_py ((heq z).2 h.2), (heq z).2 h.2⟩⟩
  -- the isotopy on sets and on filters given in the parametrisation of the square
  have hset : ∀ D : Set Punctured, κ '' D = D →
      η '' (chart T' f₁ k₁ f₂ k₂ '' D) = chart T'' f₁ k₁ f₂ k₂ '' D := by
    intro D hD
    conv_rhs => rw [← hD]
    rw [image_image, image_image]
    exact image_congr fun z _ => hχ z
  have hfilter : ∀ l : Filter Punctured, map κ l = l →
      map η (map (chart T' f₁ k₁ f₂ k₂) l) = map (chart T'' f₁ k₁ f₂ k₂) l := by
    intro l hl
    conv_rhs => rw [← hl]
    rw [map_map, map_map]
    exact congrArg (map · l) (funext hχ)
  have hnear : ∀ c : Square, K c = c → map κ (near c) = near c := fun c hc => by
    rw [map_near hκ, hc]
  have hinf : ∀ (c : Square) (D : Set Punctured), K c = c → κ '' D = D →
      map κ (near c ⊓ 𝓟 D) = near c ⊓ 𝓟 D := fun c D hc hD => by
    rw [map_inf κ.injective, map_principal, hD, hnear c hc]
  refine ⟨η, hiso, fun e => ?_, ?_, hfix⟩
  · by_cases he : e = T.side f₁ k₁
    · have e' := edgeSet_eq_image hf hd'
      have e'' := edgeSet_eq_image hf hd''
      rw [(h'.inSquare hf).2.2.1] at e'
      rw [(h''.inSquare hf).2.2.1] at e''
      rw [he, e', e'', hset _ hdiag]
    · rw [h'.2.2.2.1 e he, h''.2.2.2.1 e he]
      have h1 : ∀ s ∈ T.edgeSet e, η s = s := fun s hs =>
        hfix s fun hs' => Set.disjoint_left.1 (disjoint_image_inner_edgeSet hf hd he) hs' hs
      rw [image_congr h1, image_id']
  · obtain ⟨a₀', a₁', a₂'⟩ := cornerGerm_fst (T := T') (f₁ := f₁) (k₁ := k₁) f₂ k₂
    obtain ⟨b₀', b₁', b₂'⟩ := cornerGerm_snd hf hd'
    obtain ⟨a₀, a₁, a₂⟩ := cornerGerm_fst (T := T'') (f₁ := f₁) (k₁ := k₁) f₂ k₂
    obtain ⟨b₀, b₁, b₂⟩ := cornerGerm_snd hf hd''
    rintro f (rfl | rfl)
    · refine ⟨?_, fun j => ?_⟩
      · rw [faceSet_fst f₂ k₂, hset _ habove, faceSet_fst f₂ k₂]
      · rcases fin_three_cases k₁ j with rfl | rfl | rfl
        · rw [a₀', a₀, hfilter _ (hinf _ _ hKP habove)]
        · rw [a₁', a₁, hfilter _ (hinf _ _ hKR habove)]
        · rw [a₂', a₂, hfilter _ (hnear _ hKA)]
    · refine ⟨?_, fun j => ?_⟩
      · rw [faceSet_snd hf hd', hset _ hbelow, faceSet_snd hf hd'']
      · rcases fin_three_cases k₂ j with rfl | rfl | rfl
        · rw [b₀', b₀, hfilter _ (hinf _ _ hKR hbelow)]
        · rw [b₁', b₁, hfilter _ (hinf _ _ hKP hbelow)]
        · rw [b₂', b₂, hfilter _ (hnear _ hKB)]

omit [DecidableEq F] in
/-- A face other than the two faces of a square does not meet the open square. -/
theorem faceMap_notMem_image_inner (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {f : F}
    (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (u : idealTriangle) :
    T.faceMap f u ∉ chart T f₁ k₁ f₂ k₂ '' SquareChart.inner := by
  rintro ⟨z, hz, hzu⟩
  rcases exists_eq_upper_or_lower (k₁ := k₁) (k₂ := k₂) z with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [chart_upper] at hzu
    obtain ⟨h0, h1⟩ := upper_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf hd hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
    · exact h₁ h'
    · exact h₂ h'
  · rw [chart_lower hf hd] at hzu
    obtain ⟨h0, h1⟩ := lower_mem_inner.1 hz
    rcases eq_or_glued_of_faceMap_eq hf.symm hd.symm hzu h0 h1 with ⟨h', -⟩ | ⟨h', -⟩
    · exact h₂ h'
    · exact h₁ h'

omit [DecidableEq F] in
/-- An open face of one triangulation which meets no edge of another one and meets one of its
open faces lies in that open face. -/
theorem image_pos_subset {T₁ T₂ : IdealTriangulation S F E} {f g : F}
    (h : ∀ u : idealTriangle, (∀ i, 0 < (u : Fin 3 → ℝ) i) → ∀ e, T₁.faceMap f u ∉ T₂.edgeSet e)
    {u₀ : idealTriangle} (hu₀ : ∀ i, 0 < (u₀ : Fin 3 → ℝ) i)
    (hmem : T₁.faceMap f u₀ ∈ T₂.faceSet g) :
    T₁.faceMap f '' {u | ∀ i, 0 < (u : Fin 3 → ℝ) i} ⊆
      T₂.faceMap g '' {u | ∀ i, 0 < (u : Fin 3 → ℝ) i} := by
  have key : ∀ u : idealTriangle, (∀ i, 0 < (u : Fin 3 → ℝ) i) → T₁.faceMap f u ∈ T₂.faceSet g →
      T₁.faceMap f u ∈ T₂.faceMap g '' {u | ∀ i, 0 < (u : Fin 3 → ℝ) i} := by
    rintro u hu ⟨v, hv⟩
    refine ⟨v, fun i => lt_of_le_of_ne (idealTriangle_nonneg v.2 i) fun h0 => ?_, hv⟩
    obtain ⟨m, hm⟩ := exists_side_of_eq_zero h0.symm
    exact h u hu _ (hv ▸ T₂.faceMap_mem_edgeSet hm)
  have hsub := IsPreconnected.subset_left_of_subset_union
    (T₂.isOpen_image_faceMap_setOf_forall_pos g) (v := (T₂.faceSet g)ᶜ)
    (by
      have h1 := T₂.isClosedMap_faceMap g _ isClosed_univ
      rw [image_univ] at h1
      exact h1.isOpen_compl)
    (Set.disjoint_left.2 fun s hs hs' => hs' (image_subset_range _ _ hs)) ?_ ?_
    (isPreconnected_setOf_forall_pos.image _ (T₁.continuous_faceMap f).continuousOn)
  · exact hsub
  · rintro _ ⟨u, hu, rfl⟩
    by_cases hug : T₁.faceMap f u ∈ T₂.faceSet g
    · exact Or.inl (key u hu hug)
    · exact Or.inr hug
  · exact ⟨_, ⟨u₀, hu₀, rfl⟩, key u₀ hu₀ hmem⟩

/-- After a diagonal exchange a face outside the square which has one of its corners where it had
it before is the old face. -/
theorem faceSet_eq_of_cornerGerm_eq (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) {f : F}
    (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂) {j : Fin 3} (hj : cornerGerm T' f j = cornerGerm T f j) :
    T'.faceSet f = T.faceSet f := by
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hi : T'.side f₁ k₁ = T.side f₁ k₁ := (h.inSquare hf).2.2.1
  have hinner := (h.inSquare hf).image_inner_eq hf hd
  -- the open faces outside the square meet the edges of neither triangulation
  have h₁ : ∀ u : idealTriangle, (∀ i, 0 < (u : Fin 3 → ℝ) i) → ∀ e,
      T'.faceMap f u ∉ T.edgeSet e := by
    intro u hu e he
    by_cases hei : e = T.side f₁ k₁
    · rw [hei, edgeSet_eq_image hf hd] at he
      refine faceMap_notMem_image_inner hf hd' hf₁ hf₂ u ?_
      rw [hinner]
      exact image_mono (fun z hz => hz.1) he
    · rw [← h.2.2.2.1 e hei] at he
      exact T'.faceMap_notMem_edgeSet_of_pos hu e he
  have h₂ : ∀ u : idealTriangle, (∀ i, 0 < (u : Fin 3 → ℝ) i) → ∀ e,
      T.faceMap f u ∉ T'.edgeSet e := by
    intro u hu e he
    by_cases hei : e = T.side f₁ k₁
    · rw [hei, ← hi, edgeSet_eq_image hf hd'] at he
      refine faceMap_notMem_image_inner hf hd hf₁ hf₂ u ?_
      rw [← hinner]
      exact image_mono (fun z hz => hz.1) he
    · rw [h.2.2.2.1 e hei] at he
      exact T.faceMap_notMem_edgeSet_of_pos hu e he
  have hm : T.faceSet f ∈ cornerGerm T' f j := by
    rw [hj]
    exact Filter.mem_map.2 (univ_mem' fun u => ⟨u, rfl⟩)
  have hm' : T'.faceSet f ∈ cornerGerm T f j := by
    rw [← hj]
    exact Filter.mem_map.2 (univ_mem' fun u => ⟨u, rfl⟩)
  obtain ⟨u, hu, hum⟩ := ((frequently_pos j).and_eventually hm).exists
  obtain ⟨v, hv, hvm⟩ := ((frequently_pos j).and_eventually hm').exists
  rw [← T'.closure_image_setOf_forall_pos, ← T.closure_image_setOf_forall_pos]
  exact congrArg closure (Subset.antisymm (image_pos_subset h₁ hu hum) (image_pos_subset h₂ hv hvm))

/-- Two results of the same diagonal exchange whose triangles have their corners at the same
places differ by an isotopy which carries each edge, and each triangle with its corners, onto the
one with the same name. -/
theorem exists_isotopic_faces {T'' : IdealTriangulation S F E}
    (h' : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (h'' : T.IsDiagonalExchange T'' f₁ k₁ f₂ k₂)
    (hf : f₁ ≠ f₂) (hA' : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T' f₂ (k₂ + 2))
    (hB' : cornerGerm T' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2))
    (hA'' : cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T'' f₂ (k₂ + 2))
    (hB'' : cornerGerm T'' f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2))
    (hC' : ∀ f, f ≠ f₁ → f ≠ f₂ → ∀ j, cornerGerm T' f j = cornerGerm T f j)
    (hC'' : ∀ f, f ≠ f₁ → f ≠ f₂ → ∀ j, cornerGerm T'' f j = cornerGerm T f j) :
    ∃ η : S ≃ₜ S, (Homeomorph.refl S).IsotopicB η ∧
      (∀ e, η '' T'.edgeSet e = T''.edgeSet e) ∧
      ∀ f, η '' T'.faceSet f = T''.faceSet f ∧
        ∀ j, map η (cornerGerm T' f j) = cornerGerm T'' f j := by
  obtain ⟨η, hη, he, hfaces, hfix⟩ := exists_isotopic h' h'' hf hA' hB' hA'' hB''
  refine ⟨η, hη, he, fun f => ?_⟩
  by_cases hf₁ : f = f₁
  · exact hfaces f (Or.inl hf₁)
  by_cases hf₂ : f = f₂
  · exact hfaces f (Or.inr hf₂)
  have h1 : ∀ u, η (T.faceMap f u) = T.faceMap f u := fun u =>
    hfix _ (faceMap_notMem_image_inner hf h'.2.1 hf₁ hf₂ u)
  refine ⟨?_, fun j => ?_⟩
  · rw [faceSet_eq_of_cornerGerm_eq h' hf hf₁ hf₂ (hC' f hf₁ hf₂ 0),
      faceSet_eq_of_cornerGerm_eq h'' hf hf₁ hf₂ (hC'' f hf₁ hf₂ 0)]
    have h2 : ∀ s ∈ T.faceSet f, η s = s := by
      rintro _ ⟨u, rfl⟩
      exact h1 u
    rw [image_congr h2, image_id']
  · rw [hC' f hf₁ hf₂, hC'' f hf₁ hf₂]
    show map η (map (T.faceMap f) (vertexNear j)) = _
    rw [map_map]
    exact congrArg (map · _) (funext h1)

/-! ### Places where a corner of a new triangle cannot be -/

/-- The corner of the second new triangle off the new diagonal does not lie in a corner of the
first old triangle: it takes up a whole corner of the square. -/
theorem not_cornerGerm_le_fst (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) :
    ¬ cornerGerm T' f₂ (k₂ + 2) ≤ cornerGerm T f₁ (k₁ + 1) := by
  intro hle
  obtain ⟨G, g, hg, hG, hχ, -⟩ := exists_square h hf
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have h1 : cornerGerm T' f₂ (k₂ + 2) = map (chart T f₁ k₁ f₂ k₂) (near (G cornerB)) := by
    rw [(cornerGerm_snd hf hd').2.2, ← map_near hg, map_map]
    exact congrArg (map · _) (funext fun z => (hχ z).symm)
  rw [h1, (cornerGerm_fst f₂ k₂).2.1] at hle
  have h2 : G cornerB = cornerR := by
    refine eq_of_map_chart_le hf hd le_rfl ?_ (hle.trans (map_mono inf_le_left))
    rw [← map_near hg, frequently_map, ← near_cornerB, ← map_lower_two k₂, frequently_map]
    refine (frequently_pos _).mono fun u hu => ?_
    rw [mem_inner_iff_norm_lt, hg, hG, ← mem_inner_iff_norm_lt]
    exact lower_mem_inner.2 ⟨hu _, hu _⟩
  rw [h2] at hle
  have h3 : chart T f₁ k₁ f₂ k₂ '' above ∈ map (chart T f₁ k₁ f₂ k₂) (near cornerR) :=
    hle (image_mem_map (mem_inf_of_right (mem_principal_self _)))
  have h4 : map (lower k₂) (vertexNear k₂) ≤ near cornerR := by
    rw [map_lower_self]
    exact inf_le_left
  obtain ⟨u, hu, v, hv, hvu⟩ := ((frequently_pos k₂).and_eventually (h4 h3)).exists
  have h5 := eq_of_chart_eq hf hd (lower_mem_inner.2 ⟨hu _, hu _⟩) hvu.symm
  have h6 : px v ≤ py v := hv
  have hs := idealTriangle_sum u.2 k₂
  have hc := hu (k₂ + 2)
  rw [← h5, px_lower, py_lower] at h6
  linarith

/-- No corner of the first old triangle on the old diagonal lies in a corner of the second new
triangle on the new diagonal. -/
theorem not_cornerGerm_le_snd (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) :
    ¬ cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm T' f₂ k₂ := by
  intro hle
  obtain ⟨G, g, hg, hG, hχ, hends⟩ := exists_square h hf
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have h1 : cornerGerm T' f₂ k₂ ≤ map (chart T f₁ k₁ f₂ k₂) (near (G cornerR)) := by
    rw [(cornerGerm_snd hf hd').1, ← map_near hg, map_map,
      show chart T f₁ k₁ f₂ k₂ ∘ g = chart T' f₁ k₁ f₂ k₂ from funext hχ]
    exact map_mono inf_le_left
  rw [(cornerGerm_fst f₂ k₂).2.1] at hle
  have h2 : cornerR = G cornerR := by
    refine eq_of_map_chart_le hf hd inf_le_left ?_ (hle.trans h1)
    rw [← map_upper_one k₁]
    exact (frequently_inner k₁ _).1
  rcases hends with ⟨-, e⟩ | ⟨-, e⟩
  · exact cornerB_ne_cornerR (e.symm.trans h2.symm)
  · exact cornerA_ne_cornerR (e.symm.trans h2.symm)

/-! ### The straight diagonal exchange -/

omit [DecidableEq F] in
/-- The half of a triangle at its vertex `k + 1`, put into another triangle, approaches the vertex
`l + 2` of that triangle. -/
theorem tendsto_pieceA (k l : Fin 3) :
    Tendsto (pieceA k l) (vertexNear (k + 1)) (vertexNear (l + 2)) := by
  obtain ⟨-, ⟨a, b, c⟩, -⟩ := single_coords k
  obtain ⟨-, -, a', b', c'⟩ := single_coords l
  have hc : Continuous fun x : Fin 3 → ℝ => tri l (min (x k) ((1 - x (k + 2)) / 2) + x (k + 2))
      (min (x k) ((1 - x (k + 2)) / 2))
      (1 - x (k + 2) - 2 * min (x k) ((1 - x (k + 2)) / 2)) :=
    continuous_tri l (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : tri l (min ((Pi.single (k + 1) 1 : Fin 3 → ℝ) k)
      ((1 - (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2)) / 2) +
        (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2))
      (min ((Pi.single (k + 1) 1 : Fin 3 → ℝ) k)
        ((1 - (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2)) / 2))
      (1 - (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2) -
        2 * min ((Pi.single (k + 1) 1 : Fin 3 → ℝ) k)
          ((1 - (Pi.single (k + 1) 1 : Fin 3 → ℝ) (k + 2)) / 2)) =
        (Pi.single (l + 2) 1 : Fin 3 → ℝ) := by
    rw [a, c]
    exact tri_eq l (by rw [a']; norm_num) (by rw [b']; norm_num) (by rw [c']; norm_num)
  rw [vertexNear, vertexNear, tendsto_comap_iff, ← h1]
  exact (hc.tendsto _).comp tendsto_comap

omit [DecidableEq F] in
/-- The corner `k + 1` of a face lies in the corner `l + 2` of a face of another triangulation when
the points of the first face with the coordinates `a ≤ b` and `c` at `k, k + 1, k + 2` are the
points of the second with the coordinates `a + c, a, b - a` at `l, l + 1, l + 2`. -/
theorem cornerGerm_le_of_pieceA {T₁ T₂ : IdealTriangulation S F E} {f g : F} {k l : Fin 3}
    (h : ∀ u : idealTriangle, (u : Fin 3 → ℝ) k ≤ (u : Fin 3 → ℝ) (k + 1) →
      T₁.faceMap f u = T₂.faceMap g (pieceA k l u)) :
    cornerGerm T₁ f (k + 1) ≤ cornerGerm T₂ g (l + 2) := by
  have h1 : T₁.faceMap f =ᶠ[vertexNear (k + 1)] T₂.faceMap g ∘ pieceA k l := by
    obtain ⟨-, ⟨a, b, -⟩, -⟩ := single_coords k
    have h1 : {v : Fin 3 → ℝ | v k < v (k + 1)} ∈ 𝓝 (Pi.single (k + 1) 1 : Fin 3 → ℝ) :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by
        rw [mem_ofPred_eq, a, b]
        exact one_pos)
    filter_upwards [preimage_mem_comap h1] with u hu
    have hu' : (u : Fin 3 → ℝ) k < (u : Fin 3 → ℝ) (k + 1) := hu
    exact h u hu'.le
  show map (T₁.faceMap f) (vertexNear (k + 1)) ≤ _
  rw [Filter.map_congr h1, ← map_map]
  exact map_mono (tendsto_pieceA k l)

/-- The corners of the new triangles of the straight diagonal exchange, and of the other
triangles. -/
theorem cornerGerm_diagonalExchange (T : IdealTriangulation S F E) (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    cornerGerm T f₁ (k₁ + 1) ≤ cornerGerm (T.diagonalExchange hf hd) f₂ (k₂ + 2) ∧
      cornerGerm (T.diagonalExchange hf hd) f₁ (k₁ + 1) ≤ cornerGerm T f₁ (k₁ + 2) ∧
      ∀ f, f ≠ f₁ → f ≠ f₂ → ∀ j,
        cornerGerm (T.diagonalExchange hf hd) f j = cornerGerm T f j := by
  refine ⟨cornerGerm_le_of_pieceA fun u hu => ?_, cornerGerm_le_of_pieceA fun u hu => ?_,
    fun f h₁ h₂ j => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₂ hu
    have c0 := idealTriangle_nonneg u.2 (k₁ + 2)
    have hu' : (pieceA k₁ k₂ u : Fin 3 → ℝ) (k₂ + 1) ≤ (pieceA k₁ k₂ u : Fin 3 → ℝ) k₂ := by
      rw [a1, a2]
      linarith
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hu'
    have h2 : pieceB k₂ k₁ (pieceA k₁ k₂ u) = u :=
      ext_at k₁ (by rw [b1, a2]) (by rw [b2, a2, a3]; ring) (by rw [b3, a1, a2]; ring)
    rw [diagonalExchange_faceMap, face_snd hf, if_pos hu', h2]
    rfl
  · rw [diagonalExchange_faceMap, face_fst, if_pos hu]
    rfl
  · have h1 : (T.diagonalExchange hf hd).faceMap f = T.faceMap f := by
      funext u
      rw [diagonalExchange_faceMap, face_of_ne h₁ h₂]
      rfl
    rw [cornerGerm, h1]
    rfl

end Exchange

end CornerGerm

end ComplementaryLemmas
