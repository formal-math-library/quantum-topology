import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Canon.AlgebraicGeometry.FundamentalGroup.Etale

open CategoryTheory

noncomputable section

namespace CircleDoublingCover

/-- The circle `S¹ = ℝ/ℤ` as an object of `TopCat`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`); Achinger, Fundamental groups in algebraic geometry.

Catalogue: nt-con-category-of-covering-spaces. -/
abbrev circle : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))

/-- The point `1/2` of the circle `ℝ/ℤ`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the covering `S¹ → S¹, z ↦ zⁿ`).

Catalogue: nt-con-category-of-covering-spaces. -/
abbrev half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

/-- The point `1/2` of the circle is not `0`: `1/2` is not an integer.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the covering `S¹ → S¹, z ↦ zⁿ`).

Catalogue: nt-con-category-of-covering-spaces. -/
theorem half_ne_zero : half ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by
    rw [Int.cast_mul, hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Twice the point `1/2` of the circle is `0`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the covering `S¹ → S¹, z ↦ zⁿ`).

Catalogue: nt-con-category-of-covering-spaces. -/
theorem two_nsmul_half : 2 • half = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num

/-- Adding `1/2` does not change the double of a point of the circle: `2(u + 1/2) = 2u`.
See more: Friedl, Algebraic Topology I–VI, §34.1, Example (1), p. 911 (deck transformations of `z ↦
zⁿ`).

Catalogue: nt-con-category-of-covering-spaces. -/
theorem two_nsmul_add_half (u : AddCircle (1 : ℝ)) : 2 • (u + half) = 2 • u := by
  rw [nsmul_add, two_nsmul_half, add_zero]

/-- The double of the class of `t/2` is the class of `t`: `2 (t/2) = t` in `ℝ/ℤ`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the coverings `ℝ → S¹` and `z ↦ zⁿ`).

Catalogue: nt-con-category-of-covering-spaces. -/
theorem two_nsmul_coe_div_two (t : ℝ) :
    2 • ((t / 2 : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- The doubling map `u ↦ 2u` of the circle `ℝ/ℤ` is a covering map (the map `z ↦ z²` of the
unit circle).
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`); Achinger, Fundamental groups in algebraic geometry.

Catalogue: nt-con-category-of-covering-spaces. -/
theorem isCoveringMap_two_nsmul : IsCoveringMap (fun u : AddCircle (1 : ℝ) => 2 • u) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul (1 : ℝ) (n := 2)
    (isUnit_iff_ne_zero.mpr (by norm_num))).isCoveringMap

/-- The double cover `S¹ → S¹, u ↦ 2u` of the circle, as an object of the category `Covers_X` of
covers of `X = S¹`: a connected, two-sheeted cover that is not trivial.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).
Catalogue: nt-con-category-of-covering-spaces. -/
def doubling : circle.Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨fun u : AddCircle (1 : ℝ) => 2 • u, continuous_nsmul 2⟩),
    isCoveringMap_two_nsmul⟩

/-- The fibre of the double cover over `0` is the set `{0, 1/2}`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).
Catalogue: nt-con-fiber-functor. -/
theorem fiber_doubling_eq :
    (doubling.obj.hom ⁻¹' {(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) = {0, half} := by
  ext u
  change 2 • u = 0 ↔ u = 0 ∨ u = half
  rw [AddCircle.nsmul_eq_zero_iff two_pos]
  constructor
  · rintro ⟨m, hm, rfl⟩
    interval_cases m
    · left
      norm_num
    · right
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, two_pos, by norm_num⟩
    · exact ⟨1, one_lt_two, by norm_num⟩

/-- The fibre functor `F_0` takes the value of cardinality `2` at the double cover of the circle:
the fibre of `u ↦ 2u` over `0` has exactly two points.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).
Catalogue: nt-con-fiber-functor. -/
theorem card_fiber_doubling :
    Nat.card ((TopCat.Cover.fiberFunctor (0 : circle)).obj doubling) = 2 := by
  change Nat.card ↥(doubling.obj.hom ⁻¹' {(0 : AddCircle (1 : ℝ))}) = 2
  rw [Nat.card_coe_set_eq]
  exact (congrArg Set.ncard fiber_doubling_eq).trans (Set.ncard_pair half_ne_zero.symm)

/-- The deck transformation `u ↦ u + 1/2` of the double cover, a morphism of covers over `S¹`:
`2(u + 1/2) = 2u`.
See more: Friedl, Algebraic Topology I–VI, §34.1, Example (1), p. 911 (deck transformations of `z ↦
zⁿ`).
Catalogue: nt-con-category-of-covering-spaces. -/
def deck : doubling ⟶ doubling :=
  ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun u : AddCircle (1 : ℝ) => u + half, continuous_id.add continuous_const⟩)
    (by
      ext u
      exact two_nsmul_add_half u))

/-- The point `0` of the fibre of the double cover over `0`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).

Catalogue: nt-con-fiber-functor. -/
def fiberZero : (TopCat.Cover.fiberFunctor (0 : circle)).obj doubling :=
  ⟨(0 : AddCircle (1 : ℝ)), nsmul_zero 2⟩

/-- The point `1/2` of the fibre of the double cover over `0`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).

Catalogue: nt-con-fiber-functor. -/
def fiberHalf : (TopCat.Cover.fiberFunctor (0 : circle)).obj doubling :=
  ⟨half, two_nsmul_half⟩

/-- The fibre functor sends the deck transformation to the map of `{0, 1/2}` that takes `0` to
`1/2`: its value at this morphism is not the identity.
See more: May, A Concise Course in Algebraic Topology; Friedl, Algebraic Topology I–VI, §34.1, Example
(1), p. 911 (deck transformations of `z ↦ zⁿ`).
Catalogue: nt-con-fiber-functor. -/
theorem fiberFunctor_map_deck_zero :
    (TopCat.Cover.fiberFunctor (0 : circle)).map deck fiberZero = fiberHalf :=
  Subtype.ext (zero_add half)

/-- The fibre functor sends the deck transformation to the map of `{0, 1/2}` that takes `1/2`
to `0`: together with the last statement, it exchanges the two points of the fibre.
See more: May, A Concise Course in Algebraic Topology; Friedl, Algebraic Topology I–VI, §34.1, Example
(1), p. 911 (deck transformations of `z ↦ zⁿ`).
Catalogue: nt-con-fiber-functor. -/
theorem fiberFunctor_map_deck_half :
    (TopCat.Cover.fiberFunctor (0 : circle)).map deck fiberHalf = fiberZero := by
  apply Subtype.ext
  change half + half = 0
  rw [← two_nsmul, two_nsmul_half]

/-- The two points `0` and `1/2` of the fibre of the double cover over `0` are distinct.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).
Catalogue: nt-con-fiber-functor. -/
theorem fiberZero_ne_fiberHalf : fiberZero ≠ fiberHalf := fun h =>
  half_ne_zero (congrArg Subtype.val h).symm

/-- The fibre functor's value at the deck transformation is not the identity of the fibre.
See more: May, A Concise Course in Algebraic Topology; Friedl, Algebraic Topology I–VI, §34.1, Example
(1), p. 911 (deck transformations of `z ↦ zⁿ`).
Catalogue: nt-con-fiber-functor. -/
theorem fiberFunctor_map_deck_ne_id :
    (TopCat.Cover.fiberFunctor (0 : circle)).map deck ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg (fun g => g fiberZero) h
  simp only [types_id_apply] at h1
  rw [fiberFunctor_map_deck_zero] at h1
  exact fiberZero_ne_fiberHalf h1.symm

/-- The deck transformation is not the identity morphism of the double cover: the endomorphisms
of this object of `Covers_{S¹}` are not all equal.
See more: Friedl, Algebraic Topology I–VI, §34.1, Example (1), p. 911 (deck transformations of `z ↦
zⁿ`).
Catalogue: nt-con-category-of-covering-spaces. -/
theorem deck_ne_id : deck ≠ 𝟙 doubling := by
  intro h
  apply fiberFunctor_map_deck_ne_id
  rw [h, CategoryTheory.Functor.map_id]

/-- The total space `S¹` of the double cover is connected: the cover is not a disjoint union of
copies of the base.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `S¹ → S¹, z ↦ zⁿ`, `n = 2`).
Catalogue: nt-con-category-of-covering-spaces. -/
theorem connectedSpace_doubling : ConnectedSpace doubling.obj.left :=
  inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ)))

/-- The universal cover `ℝ → S¹ = ℝ/ℤ`, `t ↦ t mod 1`, as an object of `Covers_{S¹}`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `ℝ → S¹`).
Catalogue: nt-con-category-of-covering-spaces. -/
def line : circle.Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨((↑) : ℝ → AddCircle (1 : ℝ)), continuous_quotient_mk'⟩),
    AddCircle.isCoveringMap_coe (1 : ℝ)⟩

/-- The point of the fibre of the universal cover `ℝ → S¹` over `0` given by an integer `n`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `ℝ → S¹`).

Catalogue: nt-con-fiber-functor. -/
def lineFiberPoint (n : ℤ) : (TopCat.Cover.fiberFunctor (0 : circle)).obj line :=
  ⟨((n : ℝ) : ℝ), (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩⟩

/-- The fibre of the universal cover `ℝ → S¹` over `0` is infinite: it holds every integer.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Example 2.4 (the
covering `ℝ → S¹`).
Catalogue: nt-con-fiber-functor. -/
theorem infinite_fiber_line :
    Infinite ((TopCat.Cover.fiberFunctor (0 : circle)).obj line) := by
  refine Infinite.of_injective lineFiberPoint ?_
  intro m n h
  have h1 : ((m : ℝ) : ℝ) = ((n : ℝ) : ℝ) := congrArg Subtype.val h
  exact_mod_cast h1

/-- The map `t ↦ t/2` from the universal cover `ℝ → S¹` to the double cover, a morphism of covers
over `S¹` between two different covers: `2 (t/2) = t`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the coverings `ℝ → S¹` and `z ↦ zⁿ`).
Catalogue: nt-con-category-of-covering-spaces. -/
def lineToDoubling : line ⟶ doubling :=
  ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun t : ℝ => ((t / 2 : ℝ) : AddCircle (1 : ℝ)),
      continuous_quotient_mk'.comp (continuous_id.div_const 2)⟩) (by
      ext t
      exact two_nsmul_coe_div_two t))

/-- The fibre functor sends `t ↦ t/2` to the map `ℤ → {0, 1/2}` that takes `1` to `1/2` and `2`
to `0`: on the fibres it is the reduction of an integer mod `2`.
Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Wikipedia, Circle group (the coverings `ℝ → S¹` and `z ↦ zⁿ`).
Catalogue: nt-con-fiber-functor. -/
theorem fiberFunctor_map_lineToDoubling :
    (TopCat.Cover.fiberFunctor (0 : circle)).map lineToDoubling (lineFiberPoint 1) = fiberHalf ∧
      (TopCat.Cover.fiberFunctor (0 : circle)).map lineToDoubling (lineFiberPoint 2) =
        fiberZero := by
  constructor
  · apply Subtype.ext
    change ((((1 : ℤ) : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = half
    norm_num
  · apply Subtype.ext
    change ((((2 : ℤ) : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    norm_num

/-- The trivial double cover `Fin 2 → pt` of the one-point space, as an object of `Covers_pt`: a
cover with a fibre of two points over a connected base.
See more: Miller, Lectures on Algebraic Topology, Example 31.2; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2 (a disjoint union of copies of the base).
Catalogue: nt-con-category-of-covering-spaces. -/
def trivialDouble : (TopCat.of PUnit.{1}).Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨fun _ : Fin 2 => PUnit.unit, continuous_const⟩),
    IsCoveringMap.of_discreteTopology (E := Fin 2) (X := PUnit.{1}) _⟩

/-- The fibre functor takes the value of cardinality `2` at the trivial double cover `Fin 2 → pt`.
See more: Miller, Lectures on Algebraic Topology, Example 31.2; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2 (a disjoint union of copies of the base).
Catalogue: nt-con-fiber-functor. -/
theorem card_fiber_trivialDouble :
    Nat.card ((TopCat.Cover.fiberFunctor PUnit.unit).obj trivialDouble) = 2 := by
  change Nat.card ↥(trivialDouble.obj.hom ⁻¹' {PUnit.unit}) = 2
  have hu : (trivialDouble.obj.hom ⁻¹' {PUnit.unit} : Set (Fin 2)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => rfl
  rw [Nat.card_coe_set_eq]
  refine (congrArg Set.ncard hu).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end CircleDoublingCover
