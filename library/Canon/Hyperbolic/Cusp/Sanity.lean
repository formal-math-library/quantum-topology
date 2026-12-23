/-
Tests for `Canon.Hyperbolic.Cusp`: cusp neighbourhoods and lengths of slopes.
-/
import Canon.Hyperbolic.Cusp
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Hyperbolic.CurveLength
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.LatticeArea
import Canon.Lemmas.Hyperbolic.TruncatedCusp

/-!
# Tests for cusp neighbourhoods and lengths of slopes

The tests are stated for complete hyperbolic structures whose group is described explicitly.

* The model of a rank two cusp: the group consists of the translations
  `(z, t) ↦ (z + m w₁ + n w₂, t)` for two complex numbers `w₁`, `w₂` that are linearly independent
  over `ℝ` (`Hyperbolic.CuspSanity.IsTranslationLattice`). Such structures exist, their cusp
  neighbourhoods are exactly the images of the closed horoballs `{(z, t) | a ≤ t}`, `a > 0`, and
  the lengths of the closed curves on the boundary of the image of `{(z, t) | a ≤ t}` are the
  numbers `|m w₁ + n w₂| / a` with `(m, n) ≠ (0, 0)`: the lengths of the closed geodesics of the
  torus `ℂ / (ℤ w₁ + ℤ w₂)` in the metric `|dz| / a` of the horosphere of height `a`.
* A manifold of finite volume: the group is the congruence subgroup of level `2 + i` of the Picard
  group (`Hyperbolic.CuspSanity.IsPicardCongruence`). The image of the closed horoball of height
  one about the point at infinity is a cusp neighbourhood, and the closed curves on its boundary
  have the lengths `|b|` for the nonzero multiples `b` of `2 + i`, for instance `√5`.
* The shape of a cusp neighbourhood: it lifts to closed horoballs of `H³`, half-spaces
  `{(z, t) | a ≤ t}` or closed Euclidean balls touching the boundary plane, whose translates under
  the group are equal or disjoint; it is the orbit space of a closed horoball by a lattice of
  translations, homeomorphic to the product of a torus and a ray, closed and not compact.
* The group of a structure with a cusp neighbourhood contains a free abelian group of rank two;
  so a structure with cyclic group, such as a rank one cusp or `H³` itself, has no cusp
  neighbourhood, and neither has a structure on a compact space.
* The length of a slope is well defined: a closed curve of `X`, seen as a manifold with empty
  boundary (`Hyperbolic.CompleteStructure.Boundaryless`), has at most one length; it does not
  depend on the coordinate of the horoball, on the translation or on the homotopy, and it is the
  same for freely homotopic curves. The same holds in every manifold with boundary that deforms
  into its interior `X`. A constant curve has no length, and no curve has one in a closed
  manifold.
* Slopes on a boundary torus: the model of a rank two cusp cut off along the torus of height one
  (`Hyperbolic.TruncatedCusp`) is a manifold with boundary this torus, whose interior is the
  model. The closed curve `e^{2πis} ↦ (z₀ + s (p w₁ + q w₂), 1)` of the boundary torus, a slope
  when `p` and `q` are coprime, has the slope length `|p w₁ + q w₂|` with respect to the cusp
  neighbourhood of height one, with the values `1` and `√2` for the Gaussian integers.
* The map into the manifold must be the inclusion of the interior: through a covering map, which
  is onto but no embedding, or through an embedding of `X` into itself that is not onto, no curve
  has a slope length.
* The volume of a cusp neighbourhood is half the area of its boundary torus: it is the bijective
  image of a measurable region of `H³` of volume `|Im (conj w₁ * w₂)| / 2`, where `w₁`, `w₂` span
  the lattice of the cusp in the coordinate of the horoball, and the volume of the structure is
  at least this. In the model the horoball of height `a` gives `|Im (conj w₁ * w₂)| / (2 a²)`,
  and for the congruence subgroup the horoball of height one gives `5 / 2`. If all closed curves
  on the boundary have length at least `L`, the volume of the structure is at least `π L² / 8`.
* The same examples in structures that are built, with nothing assumed: in the orbit space of
  `H³` by the translations by `m w₁ + n w₂` (`Hyperbolic.cuspModel`) the closed curve through the
  points `(z₀ + s (m w₁ + n w₂), a)` has length `|m w₁ + n w₂| / a`, with the values `1` and `√2`
  for the Gaussian integers; in the orbit space of the congruence subgroup
  (`Hyperbolic.picardModel`), which has finite volume, a closed curve has length `√5`.
* Finiteness of the slopes of bounded length: only finitely many elements of the group of a cusp
  are translations along its horoball whose closed geodesics have length at most `L` on the
  boundary of the cusp neighbourhood, for instance at most `6`. In the model only finitely many
  lengths are at most `L`; for the Gaussian integers the lengths at most `3 / 2` are `1`, `√2`.
-/

namespace Hyperbolic

namespace CuspSanity

open UpperHalfSpace Matrix CompleteStructure
open scoped ComplexConjugate Manifold

/-! ### Horoballs -/

/-- The closed horoball is the closure of the open horoball with the same coordinate. -/
theorem closure_horoball (g : SpecialLinearGroup (Fin 2) ℂ) :
    closure (horoball g) = closedHoroball g :=
  closure_image_smul_setOf_one_lt_t g

/-- The closed horoball with the identity as coordinate is the closed horoball of height one about
the point at infinity. -/
theorem closedHoroball_one : closedHoroball 1 = {p : UpperHalfSpace | 1 ≤ p.t} := by
  simp [closedHoroball]

/-- Every closed horoball is nonempty. -/
theorem closedHoroball_nonempty (g : SpecialLinearGroup (Fin 2) ℂ) :
    (closedHoroball g).Nonempty :=
  ⟨g • UpperHalfSpace.mk 0 2 two_pos, UpperHalfSpace.mk 0 2 two_pos, by
    change (1 : ℝ) ≤ 2
    norm_num, rfl⟩

/-! ### Properties of cusp neighbourhoods -/

section General

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A cusp neighbourhood is not empty. -/
theorem nonempty_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    C.Nonempty := by
  obtain ⟨g, -, rfl⟩ := hC
  exact (closedHoroball_nonempty g).image _

/-- The empty set is not a cusp neighbourhood. -/
theorem not_isCuspNeighbourhood_empty : ¬ S.IsCuspNeighbourhood ∅ := fun hC =>
  Set.not_nonempty_empty (nonempty_of_isCuspNeighbourhood S hC)

/-- A cusp neighbourhood is the image of the closure of an open horoball. -/
theorem isCuspNeighbourhood_iff_closure_horoball (C : Set X) :
    S.IsCuspNeighbourhood C ↔
      ∃ g : SpecialLinearGroup (Fin 2) ℂ,
        S.IsCuspHoroball g ∧ C = S.proj '' closure (horoball g) := by
  simp only [closure_horoball]
  rfl

/-- A cusp neighbourhood lifts to closed horoballs of `H³`: it is the image of a set `B` that is
a closed half-space `{(z, t) | a ≤ t}` or a closed Euclidean ball touching the boundary plane,
the translates of `B` under the group are equal to `B` or disjoint from `B`, and they fill out
the preimage of the cusp neighbourhood. -/
theorem exists_horoball_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃ B : Set UpperHalfSpace, C = S.proj '' B ∧
      ((∃ a : ℝ, 0 < a ∧ B = {p | a ≤ p.t}) ∨
        ∃ (ζ : ℂ) (r : ℝ), 0 < r ∧ B = {p | ‖p.z - ζ‖ ^ 2 + (p.t - r) ^ 2 ≤ r ^ 2}) ∧
      (∀ γ ∈ S.Γ, γ '' B = B ∨ Disjoint (γ '' B) B) ∧
      S.proj ⁻¹' C = ⋃ γ ∈ S.Γ, γ '' B := by
  obtain ⟨g, ⟨hinv, -⟩, rfl⟩ := hC
  refine ⟨closedHoroball g, rfl, ?_, hinv, ?_⟩
  · by_cases hc : g 1 0 = 0
    · refine Or.inl ⟨Complex.normSq (g 0 0), Complex.normSq_pos.2 fun h0 => ?_,
        image_smul_setOf_one_le_t g hc⟩
      have hd := diag_mul_eq_one_of_lower_left_eq_zero g hc
      rw [h0, zero_mul] at hd
      exact zero_ne_one hd
    · refine Or.inr ⟨g 0 0 / g 1 0, 1 / (2 * Complex.normSq (g 1 0)),
        by have := Complex.normSq_pos.2 hc; positivity, ?_⟩
      simp only [← Complex.normSq_eq_norm_sq]
      exact image_smul_setOf_one_le_t_of_lower_left_ne_zero g hc
  · ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp
      exact ⟨γ, hγ, q, hq, rfl⟩
    · rintro ⟨γ, hγ, q, hq, rfl⟩
      exact ⟨q, hq, (S.proj_apply_of_mem hγ q).symm⟩

/-- Two points of a precisely invariant horoball whose stabiliser is generated by two
translations of its coordinate have the same image exactly when they differ by a translation by
an integer combination of the two translation vectors. -/
theorem proj_smul_eq_iff_of_closure {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w₁ w₂ : ℂ}
    (hinv : ∀ γ ∈ S.Γ, γ '' closedHoroball g = closedHoroball g ∨
      Disjoint (γ '' closedHoroball g) (closedHoroball g))
    (h₁ : ∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p)
    (h₂ : ∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p)
    (hstab : ∀ γ, γ ∈ S.Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
      γ ∈ Subgroup.closure {γ₁, γ₂})
    {p q : UpperHalfSpace} (hp : 1 ≤ p.t) (hq : 1 ≤ q.t) :
    S.proj (g • p) = S.proj (g • q) ↔
      ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t := by
  have hγ₁ : γ₁ ∈ S.Γ := ((hstab γ₁).2 (Subgroup.subset_closure (Set.mem_insert _ _))).1
  have hγ₂ : γ₂ ∈ S.Γ :=
    ((hstab γ₂).2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))).1
  constructor
  · intro hpq
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
    have hfix : γ '' closedHoroball g = closedHoroball g := by
      rcases hinv γ hγ with h | h
      · exact h
      · exact absurd (hγp ▸ ⟨q, hq, rfl⟩ : γ (g • p) ∈ closedHoroball g)
          (Set.disjoint_left.1 h ⟨g • p, ⟨p, hp, rfl⟩, rfl⟩)
    obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab γ).1 ⟨hγ, hfix⟩)
    have e : q = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos :=
      (MulAction.injective g) (hγp.symm.trans (hmn p))
    exact ⟨m, n, by rw [e, mk_z], by rw [e, mk_t]⟩
  · rintro ⟨m, n, hz, ht⟩
    have e : q = UpperHalfSpace.shift (m * w₁ + n * w₂) p :=
      UpperHalfSpace.ext (by rw [hz]; rfl) (by rw [ht]; rfl)
    have hγ : γ₁ ^ m * γ₂ ^ n ∈ S.Γ := S.Γ.mul_mem (S.Γ.zpow_mem hγ₁ m) (S.Γ.zpow_mem hγ₂ n)
    rw [e, ← zpow_mul_zpow_apply_smul h₁ h₂, S.proj_apply_of_mem hγ]

/-- The horoball of a cusp is embedded in the quotient up to a lattice of translations: two
elements of the group are the translations by `w₁`, `w₂` in the coordinate `g`, with `w₁`, `w₂`
linearly independent over `ℝ`, and the points `g p`, `g q` of the horoball have the same image
exactly when `q` is the translate of `p` by some `m w₁ + n w₂`. -/
theorem exists_lattice_of_isCuspHoroball {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) :
    ∃ (γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w₁ w₂ : ℂ), γ₁ ∈ S.Γ ∧ γ₂ ∈ S.Γ ∧
      (∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p) ∧
      (∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p) ∧ LinearIndependent ℝ ![w₁, w₂] ∧
      ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
        (S.proj (g • p) = S.proj (g • q) ↔
          ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t) := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
  exact ⟨γ₁, γ₂, w₁, w₂, ((hstab γ₁).2 (Subgroup.subset_closure (Set.mem_insert _ _))).1,
    ((hstab γ₂).2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))).1, h₁, h₂, hli,
    fun _ _ hp hq => proj_smul_eq_iff_of_closure S hinv h₁ h₂ hstab hp hq⟩

/-- A cusp neighbourhood is the orbit space of a closed horoball by a lattice of translations:
in a suitable coordinate `g` it is the image of the closed horoball `{(z, t) | 1 ≤ t}`, and two
points of this horoball have the same image exactly when they differ by a translation by
`m w₁ + n w₂`, with `m`, `n` integers, for two complex numbers `w₁`, `w₂` that are linearly
independent over `ℝ`. -/
theorem exists_lattice_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (w₁ w₂ : ℂ), LinearIndependent ℝ ![w₁, w₂] ∧
      C = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ∧
      ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
        (S.proj (g • p) = S.proj (g • q) ↔
          ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t) := by
  obtain ⟨g, hg, rfl⟩ := hC
  obtain ⟨γ₁, γ₂, w₁, w₂, -, -, -, -, hli, h⟩ := exists_lattice_of_isCuspHoroball S hg
  exact ⟨g, w₁, w₂, hli, rfl, h⟩

/-- A cusp neighbourhood is the product of a torus and a ray, embedded as a closed subset: there
is a closed embedding of `S¹ × S¹ × [1, ∞)` into `X` with image the cusp neighbourhood. -/
theorem exists_isClosedEmbedding_of_isCuspNeighbourhood {C : Set X}
    (hC : S.IsCuspNeighbourhood C) :
    ∃ G : Circle × Circle × Set.Ici (1 : ℝ) → X, Topology.IsClosedEmbedding G ∧
      Set.range G = C := by
  have := S.t2Space
  obtain ⟨g, hg, rfl⟩ := hC
  obtain ⟨γ₁, γ₂, w₁, w₂, hγ₁, hγ₂, h₁, h₂, hli, h⟩ := exists_lattice_of_isCuspHoroball S hg
  obtain ⟨G, hG, hrange, -⟩ := exists_isClosedEmbedding_torus_prod_Ici hγ₁ hγ₂ h₁ h₂ hli
    fun p q hp hq hpq => (h p q hp hq).1 hpq
  exact ⟨G, hG, hrange⟩

/-- A cusp neighbourhood is homeomorphic to the product of a torus and a ray. -/
theorem nonempty_homeomorph_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    Nonempty (C ≃ₜ Circle × Circle × Set.Ici (1 : ℝ)) := by
  obtain ⟨G, hG, rfl⟩ := exists_isClosedEmbedding_of_isCuspNeighbourhood S hC
  exact ⟨hG.toIsEmbedding.toHomeomorph.symm⟩

/-- A cusp neighbourhood is a closed subset. -/
theorem isClosed_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    IsClosed C := by
  obtain ⟨G, hG, rfl⟩ := exists_isClosedEmbedding_of_isCuspNeighbourhood S hC
  exact hG.isClosed_range

/-- A cusp neighbourhood is not compact: it is a neighbourhood of an end. -/
theorem not_isCompact_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ¬ IsCompact C := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isCuspNeighbourhood S hC
  intro hcomp
  have h1 : CompactSpace C := isCompact_iff_compactSpace.1 hcomp
  have h2 : CompactSpace (Circle × Circle × Set.Ici (1 : ℝ)) := e.compactSpace
  have h3 : IsCompact (Set.range fun x : Circle × Circle × Set.Ici (1 : ℝ) => (x.2.2 : ℝ)) :=
    isCompact_range (by fun_prop)
  obtain ⟨b, hb⟩ := h3.bddAbove
  have h4 := hb ⟨((1 : Circle), (1 : Circle), (⟨max b 1 + 1, by
    have := le_max_right b 1
    exact Set.mem_Ici.2 (by linarith)⟩ : Set.Ici (1 : ℝ))), rfl⟩
  have h5 := le_max_left b 1
  simp only at h4
  linarith

/-- A compact space has no cusp: a structure on a compact space has no cusp neighbourhood. -/
theorem not_isCuspNeighbourhood_of_compactSpace [CompactSpace X] (C : Set X) :
    ¬ S.IsCuspNeighbourhood C := fun hC =>
  not_isCompact_of_isCuspNeighbourhood S hC (isClosed_of_isCuspNeighbourhood S hC).isCompact

/-- The group of a structure with a cusp neighbourhood contains a free abelian group of rank
two: two commuting elements whose products of powers are trivial only for zero exponents. -/
theorem exists_commute_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃ γ₁ ∈ S.Γ, ∃ γ₂ ∈ S.Γ, Commute γ₁ γ₂ ∧
      ∀ m n : ℤ, γ₁ ^ m * γ₂ ^ n = 1 → m = 0 ∧ n = 0 := by
  obtain ⟨g, ⟨-, γ₁, γ₂, v₁, v₂, h₁, h₂, hli, hstab⟩, -⟩ := hC
  have e₁ := eq_conj_translation h₁
  have e₂ := eq_conj_translation h₂
  refine ⟨γ₁, ((hstab γ₁).2 (Subgroup.subset_closure (by simp))).1, γ₂,
    ((hstab γ₂).2 (Subgroup.subset_closure (by simp))).1, ?_, fun m n hmn => ?_⟩
  · rw [e₁, e₂]
    exact commute_conj_translation _ _ _
  · rw [e₁, e₂] at hmn
    exact zpow_mul_zpow_conj_translation_eq_one hli _ m n hmn

/-- A structure whose group is cyclic has no cusp neighbourhood: a rank one cusp is not a rank
two cusp. -/
theorem not_isCuspNeighbourhood_of_le_zpowers (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hS : S.Γ ≤ Subgroup.zpowers γ₀) (C : Set X) : ¬ S.IsCuspNeighbourhood C := by
  intro hC
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, -, hfree⟩ := exists_commute_of_isCuspNeighbourhood S hC
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hS hγ₁)
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hS hγ₂)
  have h1 := hfree b (-a) (by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add]
    have : a * b + b * -a = 0 := by ring
    rw [this, zpow_zero])
  have ha : a = 0 := by omega
  have h2 := hfree 1 0 (by rw [ha]; simp)
  omega

/-- Hyperbolic 3-space has no cusp: a structure with trivial group has no cusp neighbourhood. -/
theorem not_isCuspNeighbourhood_of_Γ_eq_bot (hS : S.Γ = ⊥) (C : Set X) :
    ¬ S.IsCuspNeighbourhood C :=
  not_isCuspNeighbourhood_of_le_zpowers S 1 (hS ▸ bot_le) C

end General

/-- The rank one cusp: there is a complete hyperbolic structure whose group consists of the
translations `(z, t) ↦ (z + n, t)`, `n` an integer, and it has no cusp neighbourhood. -/
theorem exists_forall_not_isCuspNeighbourhood :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : CompleteStructure Y),
      (∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ T.Γ ↔
        ∃ n : ℤ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + n) p.t p.t_pos) ∧
      ∀ C : Set Y, ¬ T.IsCuspNeighbourhood C :=
  ⟨_, _, rankOneModel, fun γ => by
    change γ ∈ Subgroup.zpowers (translation 1) ↔ _
    rw [mem_zpowers_translation_iff]
    simp only [mul_one],
    fun C => not_isCuspNeighbourhood_of_le_zpowers rankOneModel (translation 1) le_rfl C⟩

/-! ### The model of a rank two cusp -/

section Lattice

variable {X : Type*} [TopologicalSpace X]

/-- The group of the structure `S` consists of the translations `(z, t) ↦ (z + m w₁ + n w₂, t)`
with `m`, `n` integers. -/
def IsTranslationLattice (S : CompleteStructure X) (w₁ w₂ : ℂ) : Prop :=
  ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ S.Γ ↔
    ∃ m n : ℤ, ∀ p : UpperHalfSpace,
      γ p = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos

variable {S : CompleteStructure X} {w₁ w₂ : ℂ}

/-- The group of a structure whose group consists of the translations by a lattice is generated
by the two translations. -/
theorem IsTranslationLattice.Γ_eq (hS : IsTranslationLattice S w₁ w₂) :
    S.Γ = Subgroup.closure {translation w₁, translation w₂} :=
  Subgroup.ext fun γ => (hS γ).trans mem_closure_pair_translation_iff.symm

/-- The elements of a group of translations preserve heights. -/
theorem IsTranslationLattice.apply_t (hS : IsTranslationLattice S w₁ w₂)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (p : UpperHalfSpace) :
    (γ p).t = p.t := by
  obtain ⟨m, n, h⟩ := (hS γ).1 hγ
  rw [h p, mk_t]

/-- The translations by the lattice belong to the group. -/
theorem IsTranslationLattice.translation_mem (hS : IsTranslationLattice S w₁ w₂) (m n : ℤ) :
    translation (m * w₁ + n * w₂) ∈ S.Γ :=
  (hS _).2 ⟨m, n, fun _ => rfl⟩

/-- The model of a rank two cusp exists: for `w₁`, `w₂` linearly independent over `ℝ` the orbit
space of `H³` by the translations by `m w₁ + n w₂` carries such a structure. -/
theorem exists_isTranslationLattice (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : CompleteStructure Y),
      IsTranslationLattice T w₁ w₂ :=
  ⟨_, _, cuspModel w₁ w₂ h, fun _ => mem_closure_pair_translation_iff⟩

/-- In the model of a rank two cusp, the closed horoball of height `a` about the point at infinity
covers a rank two cusp. -/
theorem isCuspHoroball_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) :
    S.IsCuspHoroball (dilationMatrix a ha) := by
  have hhor : closedHoroball (dilationMatrix a ha) = {p : UpperHalfSpace | a ≤ p.t} :=
    image_dilationMatrix_smul a ha
  have himg : ∀ γ ∈ S.Γ,
      γ '' closedHoroball (dilationMatrix a ha) = closedHoroball (dilationMatrix a ha) := by
    intro γ hγ
    rw [hhor]
    exact image_setOf_le_t_of_forall_t_eq γ (fun p => hS.apply_t hγ p) a
  refine ⟨fun γ hγ => Or.inl (himg γ hγ), translation w₁, translation w₂, w₁ / a, w₂ / a,
    fun p => translation_dilationMatrix_smul a ha w₁ p,
    fun p => translation_dilationMatrix_smul a ha w₂ p,
    linearIndependent_pair_div h ha.ne', fun γ => ?_⟩
  rw [← hS.Γ_eq]
  exact ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, himg γ hγ⟩⟩

/-- In the model of a rank two cusp, the image of the closed horoball `{(z, t) | a ≤ t}` is a
cusp neighbourhood, for every `a > 0`. -/
theorem isCuspNeighbourhood_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) :
    S.IsCuspNeighbourhood (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) :=
  ⟨dilationMatrix a ha, isCuspHoroball_of_isTranslationLattice hS h a ha, by
    rw [show closedHoroball (dilationMatrix a ha) = {p : UpperHalfSpace | a ≤ p.t} from
      image_dilationMatrix_smul a ha]⟩

/-- A real example: for `w₁`, `w₂` linearly independent over `ℝ` there is a complete hyperbolic
structure whose group consists of the translations `(z, t) ↦ (z + m w₁ + n w₂, t)`, and in it the
image of the closed horoball `{(z, t) | a ≤ t}` is a cusp neighbourhood, for every `a > 0`. -/
theorem exists_isCuspNeighbourhood (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : CompleteStructure Y),
      IsTranslationLattice T w₁ w₂ ∧
        ∀ a : ℝ, 0 < a → T.IsCuspNeighbourhood (T.proj '' {p : UpperHalfSpace | a ≤ p.t}) :=
  ⟨_, _, cuspModel w₁ w₂ h, fun _ => mem_closure_pair_translation_iff, fun a ha =>
    isCuspNeighbourhood_of_isTranslationLattice (fun _ => mem_closure_pair_translation_iff) h a ha⟩

/-- In the model of a rank two cusp the cusp neighbourhoods are exactly the images of the closed
horoballs `{(z, t) | a ≤ t}` with `a > 0`: a horoball about another point is not one. -/
theorem isCuspNeighbourhood_iff_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (C : Set X) :
    S.IsCuspNeighbourhood C ↔
      ∃ a : ℝ, 0 < a ∧ C = S.proj '' {p : UpperHalfSpace | a ≤ p.t} := by
  constructor
  · rintro ⟨g, ⟨-, γ₁, γ₂, v₁, v₂, h₁, -, hli, hstab⟩, rfl⟩
    have hγ₁ : γ₁ ∈ S.Γ := ((hstab γ₁).2 (Subgroup.subset_closure (Set.mem_insert _ _))).1
    rw [hS.Γ_eq] at hγ₁
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ₁
    have hv₁ : v₁ ≠ 0 := by simpa using hli.ne_zero 0
    have hc : g 1 0 = 0 := lower_left_eq_zero_of_translation_smul hv₁ h₁
    refine ⟨Complex.normSq (g 0 0), Complex.normSq_pos.2 fun h0 => ?_, ?_⟩
    · have hd := diag_mul_eq_one_of_lower_left_eq_zero g hc
      rw [h0, zero_mul] at hd
      exact zero_ne_one hd
    · rw [← image_smul_setOf_one_le_t g hc]
      rfl
  · rintro ⟨a, ha, rfl⟩
    exact isCuspNeighbourhood_of_isTranslationLattice hS h a ha

/-- In the model of a rank two cusp the whole space is not a cusp neighbourhood. -/
theorem not_isCuspNeighbourhood_univ (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) : ¬ S.IsCuspNeighbourhood Set.univ := by
  intro hC
  obtain ⟨a, ha, hC⟩ := (isCuspNeighbourhood_iff_of_isTranslationLattice hS h _).1 hC
  have h1 : S.proj (UpperHalfSpace.mk 0 (a / 2) (half_pos ha)) ∈
      S.proj '' {p : UpperHalfSpace | a ≤ p.t} := by
    rw [← hC]
    exact Set.mem_univ _
  rw [S.proj_mem_image_setOf_le_t_iff fun _ hγ p => hS.apply_t hγ p, mk_t] at h1
  linarith

/-- A cusp neighbourhood contains its boundary torus: in the model of a rank two cusp the image of
the open horoball `{(z, t) | a < t}` is not a cusp neighbourhood. -/
theorem not_isCuspNeighbourhood_image_setOf_lt (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) :
    ¬ S.IsCuspNeighbourhood (S.proj '' {p : UpperHalfSpace | a < p.t}) := by
  intro hC
  obtain ⟨b, hb, hC⟩ := (isCuspNeighbourhood_iff_of_isTranslationLattice hS h _).1 hC
  have hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t := fun _ hγ p => hS.apply_t hγ p
  rcases le_or_gt b a with hba | hab
  · have h1 : S.proj (UpperHalfSpace.mk 0 b hb) ∈ S.proj '' {p : UpperHalfSpace | b ≤ p.t} :=
      (S.proj_mem_image_setOf_le_t_iff hΓ b _).2 le_rfl
    rw [← hC, S.proj_mem_image_setOf_lt_t_iff hΓ, mk_t] at h1
    linarith
  · have h1 : S.proj (UpperHalfSpace.mk 0 ((a + b) / 2) (by linarith)) ∈
        S.proj '' {p : UpperHalfSpace | a < p.t} :=
      (S.proj_mem_image_setOf_lt_t_iff hΓ a _).2 (by rw [mk_t]; linarith)
    rw [hC, S.proj_mem_image_setOf_le_t_iff hΓ, mk_t] at h1
    linarith

/-- In the model of a rank two cusp, a cusp neighbourhood is the image of the closed horoball
`{(z, t) | a ≤ t}` for exactly one height `a > 0`: the images of closed horoballs of different
heights are different cusp neighbourhoods. -/
theorem existsUnique_height_of_isCuspNeighbourhood (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃! a : ℝ, 0 < a ∧ C = S.proj '' {p : UpperHalfSpace | a ≤ p.t} := by
  obtain ⟨a, ha, rfl⟩ := (isCuspNeighbourhood_iff_of_isTranslationLattice hS h C).1 hC
  refine ⟨a, ⟨ha, rfl⟩, fun a' ha' => ?_⟩
  exact ((S.proj_image_setOf_le_t_eq_iff (fun _ hγ p => hS.apply_t hγ p) ha ha'.1).1 ha'.2).symm

end Lattice

/-! ### Lengths of slopes -/

section Slope

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The length of a slope is positive. -/
theorem pos_of_isSlopeLength {C : Set X} {ι : X → M} {c : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsSlopeLength C ι c ℓ) : 0 < ℓ :=
  pos_of_isCurveLength S hℓ.2.2.2

/-- The length of a slope depends only on the free homotopy class of the curve: a closed curve
of `M` that is freely homotopic in `M` to a curve of length `ℓ` has length `ℓ`. In particular
the curves isotopic to a slope all have its length. -/
theorem isSlopeLength_of_homotopy {C : Set X} {ι : X → M} {c c' : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsSlopeLength C ι c ℓ) (F : C(Circle × unitInterval, M))
    (hF0 : ∀ u, F (u, 0) = c u) (hF1 : ∀ u, F (u, 1) = c' u) : S.IsSlopeLength C ι c' ℓ :=
  ⟨hℓ.1, hℓ.2.1, hℓ.2.2.1, isCurveLength_of_homotopy S hℓ.2.2.2 F hF0 hF1⟩

/-- A complete hyperbolic manifold with no boundary: `X` itself, as the manifold with empty
boundary `S.Boundaryless`, is its own interior, and a closed curve `c` of `X` has slope length
`ℓ` there exactly when it is freely homotopic in `X` to a closed geodesic of Euclidean length `ℓ`
of the boundary of the cusp neighbourhood. -/
theorem isSlopeLength_boundaryless_iff {C : Set X} {c : Circle → S.Boundaryless} {ℓ : ℝ} :
    S.IsSlopeLength (M := S.Boundaryless) C id c ℓ ↔ S.IsCurveLength C id c ℓ :=
  ⟨fun h => h.2.2.2, fun h => ⟨Topology.IsEmbedding.id,
    Set.range_id.trans S.interior_boundaryless.symm, isCuspNeighbourhood_of_isCurveLength S h, h⟩⟩

/-- The length of a slope is well defined: a closed curve of `X` has at most one length on the
boundary of a cusp neighbourhood, whatever the coordinate of the horoball, the translation and
the homotopy that are chosen. -/
theorem isSlopeLength_unique {C : Set X} {c : Circle → S.Boundaryless} {ℓ ℓ' : ℝ}
    (hℓ : S.IsSlopeLength (M := S.Boundaryless) C id c ℓ)
    (hℓ' : S.IsSlopeLength (M := S.Boundaryless) C id c ℓ') : ℓ = ℓ' :=
  isCurveLength_unique S hℓ.2.2.2 hℓ'.2.2.2

/-- The length of a slope is well defined in every manifold that deforms into its interior, as a
compact manifold with boundary does: if `r : M → X` is continuous and `r ∘ ι` is homotopic to the
identity of `X`, then a closed curve of `M` has at most one length on the boundary of a cusp
neighbourhood. -/
theorem isSlopeLength_unique_of_homotopy_leftInverse {C : Set X} {ι : X → M} {c : Circle → M}
    {ℓ ℓ' : ℝ} (hℓ : S.IsSlopeLength C ι c ℓ) (hℓ' : S.IsSlopeLength C ι c ℓ') (r : C(M, X))
    (K : C(X × unitInterval, X)) (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    ℓ = ℓ' :=
  isCurveLength_unique_of_homotopy_leftInverse S hℓ.2.2.2 hℓ'.2.2.2 r K hK0 hK1

/-- The length of a slope is the Euclidean length of the closed geodesic of the boundary torus in
its free homotopy class: let an element of the group be the translation by `w ≠ 0` in the
coordinate `g` of the horoball of a cusp. A closed curve of `X` that is freely homotopic to the
closed geodesic `e^{2πis} ↦ g (z₀ + s w, 1)` of the boundary of the cusp neighbourhood has the
length `|w|` there, and no other. -/
theorem isSlopeLength_iff_of_homotopy_geodesic {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {w : ℂ}
    (hγw : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (hw : w ≠ 0) (z₀ : ℂ)
    (c : Circle → S.Boundaryless) (F : C(Circle × unitInterval, S.Boundaryless))
    (hF0 : ∀ u, F (u, 0) = c u)
    (hF1 : ∀ s : ℝ, F (Circle.exp (2 * Real.pi * s), 1) =
      S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) (ℓ : ℝ) :
    S.IsSlopeLength (M := S.Boundaryless) (S.proj '' closedHoroball g) id c ℓ ↔ ℓ = ‖w‖ := by
  have key : S.IsCurveLength (S.proj '' closedHoroball g) id c ‖w‖ :=
    ⟨g, γ, z₀, w, F, hg, rfl, hγ, hγw, hw, hF0, hF1, rfl⟩
  refine (isSlopeLength_boundaryless_iff S).trans ?_
  exact ⟨fun hℓ => isCurveLength_unique S hℓ key, fun hℓ => hℓ ▸ key⟩

/-- A constant curve is no slope: it is freely homotopic to no closed geodesic of the boundary of
a cusp neighbourhood, and has no length. -/
theorem not_isSlopeLength_const {C : Set X} (x : S.Boundaryless) (ℓ : ℝ) :
    ¬ S.IsSlopeLength (M := S.Boundaryless) C id (fun _ => x) ℓ := by
  rintro ⟨-, -, -, g, γ, z₀, w, H, hg, hC, hγ, hγw, hw, hH0, hH1, rfl⟩
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨δ, hδ, hconj⟩ := S.exists_mem_mul_eq_mul_of_homotopy
    ((continuous_const_smul g).comp (continuous_horizontalLine z₀ w))
    (continuous_const (y := p)) hγ S.Γ.one_mem (smul_horizontalLine_add_one hγw z₀)
    (fun s => rfl) H ⟨fun _ => S.proj p, continuous_const⟩ (fun u => hH0 u) hH1 (fun s => rfl)
  have h1 : γ = 1 := by
    rw [mul_one] at hconj
    exact mul_eq_right.1 hconj
  have h2 := hγw (UpperHalfSpace.mk 0 1 one_pos)
  rw [h1] at h2
  have h3 := congrArg UpperHalfSpace.z (MulAction.injective g h2)
  apply hw
  simpa [UpperHalfSpace.shift] using h3.symm

/-- Through the inclusion of the interior: if the complete hyperbolic structure `T` lives on the
interior of a 3-manifold with boundary `M`, a closed curve `c` of `M` has slope length `ℓ` through
the inclusion of the interior exactly when `C` is a cusp neighbourhood and `c` is freely
homotopic in `M` to a closed geodesic of Euclidean length `ℓ` of the boundary of `C`. -/
theorem isSlopeLength_subtypeVal_iff (T : CompleteStructure ((𝓡∂ 3).interior M))
    {C : Set ((𝓡∂ 3).interior M)} {c : Circle → M} {ℓ : ℝ} :
    T.IsSlopeLength C Subtype.val c ℓ ↔ T.IsCurveLength C Subtype.val c ℓ :=
  ⟨fun h => h.2.2.2, fun h => ⟨Topology.IsEmbedding.subtypeVal, Subtype.range_coe,
    isCuspNeighbourhood_of_isCurveLength T h, h⟩⟩

/-- No slope has a length in a closed manifold: a structure on a compact space has no cusp
neighbourhood, so no closed curve has a slope length. -/
theorem not_isSlopeLength_of_compactSpace [CompactSpace X] {C : Set X} {ι : X → M}
    {c : Circle → M} {ℓ : ℝ} : ¬ S.IsSlopeLength C ι c ℓ :=
  fun hℓ => not_isCuspNeighbourhood_of_compactSpace S C hℓ.2.2.1

end Slope

/-! ### Lengths of slopes in the model of a rank two cusp -/

section LatticeSlope

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {w₁ w₂ : ℂ}

/-- In the model of a rank two cusp, a closed curve that passes through the point
`(z₀ + s (m w₁ + n w₂), a)` at `e^{2πis}`, for every `s`, has the length `|m w₁ + n w₂| / a` on
the boundary of the image of the closed horoball `{(z, t) | a ≤ t}`, its length in the metric
`|dz| / a` of the horosphere of height `a`, and no other length. -/
theorem isSlopeLength_iff_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      S.proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) (ℓ : ℝ) :
    S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) id c ℓ ↔
      ℓ = ‖(m : ℂ) * w₁ + n * w₂‖ / a := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hline : ∀ s : ℝ, dilationMatrix a ha •
      UpperHalfSpace.mk (z₀ / a + s * ((m * w₁ + n * w₂) / a)) 1 one_pos =
        UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha := by
    intro s
    apply UpperHalfSpace.ext
    · rw [dilationMatrix_smul_z, mk_z, mk_z]
      field_simp
    · rw [dilationMatrix_smul_t, mk_t, mk_t, mul_one]
  have key := isCurveLength_of_translation S (isCuspHoroball_of_isTranslationLattice hS h a ha)
    (hS.translation_mem m n) (w := (m * w₁ + n * w₂) / a)
    (fun p => translation_dilationMatrix_smul a ha _ p)
    (div_ne_zero (int_combination_ne_zero h hmn) ha') (z₀ / a) c
    (fun s => by rw [hc, hline])
  rw [show closedHoroball (dilationMatrix a ha) = {p : UpperHalfSpace | a ≤ p.t} from
    image_dilationMatrix_smul a ha, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le] at key
  refine (isSlopeLength_boundaryless_iff S).trans ?_
  exact ⟨fun hℓ => isCurveLength_unique S hℓ key, fun hℓ => hℓ ▸ key⟩

/-- A real example: in the model of a rank two cusp there is a closed curve that passes through
the point `(z₀ + s (m w₁ + n w₂), a)` at `e^{2πis}`, for every `s`, and it has the length
`|m w₁ + n w₂| / a` on the boundary of the image of the closed horoball `{(z, t) | a ≤ t}`. -/
theorem exists_isSlopeLength_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (z₀ : ℂ) :
    ∃ c : Circle → X,
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        S.proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) ∧
      S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) id c
        (‖(m : ℂ) * w₁ + n * w₂‖ / a) := by
  have hper : Function.Periodic (fun s : ℝ =>
      S.proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) 1 := by
    intro s
    symm
    refine S.proj_eq_iff_exists_mem.2 ⟨_, hS.translation_mem m n, ?_⟩
    apply UpperHalfSpace.ext
    · rw [translation_apply_z, mk_z, mk_z]
      push_cast
      ring
    · rw [translation_apply_t, mk_t, mk_t]
  exact ⟨_, circleLoop_exp hper, (isSlopeLength_iff_of_isTranslationLattice hS h a ha m n hmn z₀ _
    (circleLoop_exp hper) _).2 rfl⟩

/-- The lengths of the closed curves on the boundary of a cusp neighbourhood of the model of a
rank two cusp: a number is the length of some closed curve on the boundary of the image of the
closed horoball `{(z, t) | a ≤ t}` exactly when it is `|m w₁ + n w₂| / a` for integers `m`, `n`
not both zero. -/
theorem exists_isSlopeLength_iff_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) (ℓ : ℝ) :
    (∃ c, S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) id c ℓ) ↔
      ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ℓ = ‖(m : ℂ) * w₁ + n * w₂‖ / a := by
  constructor
  · rintro ⟨c, -, -, -, g, γ, z₀, w, H, -, hC, hγ, hγw, hw, -, -, rfl⟩
    rw [hS.Γ_eq] at hγ
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    have hc : g 1 0 = 0 := lower_left_eq_zero_of_translation_smul hw hγw
    have hb : (m : ℂ) * w₁ + n * w₂ = g 0 0 ^ 2 * w := translation_vector_eq hc hγw
    have hg0 : g 0 0 ≠ 0 := fun h0 => by
      have hd := diag_mul_eq_one_of_lower_left_eq_zero g hc
      rw [h0, zero_mul] at hd
      exact zero_ne_one hd
    have hN : 0 < Complex.normSq (g 0 0) := Complex.normSq_pos.2 hg0
    have haN : a = Complex.normSq (g 0 0) := by
      rw [← S.proj_image_setOf_le_t_eq_iff (fun _ hγ p => hS.apply_t hγ p) ha hN, hC,
        ← image_smul_setOf_one_le_t g hc]
      rfl
    refine ⟨m, n, ?_, ?_⟩
    · by_contra hmn
      rw [not_or, not_not, not_not] at hmn
      rw [hmn.1, hmn.2] at hb
      simp only [Int.cast_zero, zero_mul, add_zero] at hb
      exact hw ((mul_eq_zero.1 hb.symm).resolve_left (pow_ne_zero 2 hg0))
    · rw [hb, norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, ← haN]
      field_simp
  · rintro ⟨m, n, hmn, rfl⟩
    obtain ⟨c, -, hc⟩ := exists_isSlopeLength_of_isTranslationLattice hS h a ha m n hmn 0
    exact ⟨c, hc⟩

end LatticeSlope

/-! ### A cusp of a manifold of finite volume -/

section Picard

variable {X : Type*} [TopologicalSpace X]

/-- The group of the structure `S` is the congruence subgroup of level `2 + i` of the Picard
group: it consists of the Möbius transformations of the matrices of determinant one with Gaussian
integer entries that are congruent to the identity modulo `2 + i`. -/
def IsPicardCongruence (S : CompleteStructure X) : Prop :=
  ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ S.Γ ↔
    ∃ A : SpecialLinearGroup (Fin 2) GaussianInt,
      ((⟨2, 1⟩ : GaussianInt) ∣ A 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 0 1 ∧
        (⟨2, 1⟩ : GaussianInt) ∣ A 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 1 1 - 1) ∧
      γ = moebius (SpecialLinearGroup.map GaussianInt.toComplex A)

variable {S : CompleteStructure X}

/-- The group of such a structure is the congruence subgroup. -/
theorem IsPicardCongruence.Γ_eq (hS : IsPicardCongruence S) : S.Γ = Picard.isomGamma :=
  Subgroup.ext fun γ => (hS γ).trans (Picard.mem_isomGamma_iff γ).symm

/-- In a structure whose group is the congruence subgroup of level `2 + i` of the Picard group,
the closed horoball of height one about the point at infinity covers a rank two cusp, whose group
consists of the translations by the multiples of `2 + i`. -/
theorem isCuspHoroball_of_isPicardCongruence (hS : IsPicardCongruence S) :
    S.IsCuspHoroball 1 := by
  refine ⟨fun γ hγ => ?_, translation (2 + Complex.I), translation (-1 + 2 * Complex.I),
    2 + Complex.I, -1 + 2 * Complex.I, fun p => ?_, fun p => ?_, linearIndependent_two_add_I,
    fun γ => ?_⟩
  · rw [closedHoroball_one]
    rw [hS.Γ_eq] at hγ
    exact picard_image_eq_or_disjoint hγ
  · rw [one_smul, one_smul]
    rfl
  · rw [one_smul, one_smul]
    rfl
  · rw [closedHoroball_one, hS.Γ_eq]
    exact picard_mem_and_image_eq_iff γ

/-- In a structure whose group is the congruence subgroup of level `2 + i` of the Picard group,
the image of the closed horoball of height one about the point at infinity is a cusp
neighbourhood. -/
theorem isCuspNeighbourhood_of_isPicardCongruence (hS : IsPicardCongruence S) :
    S.IsCuspNeighbourhood (S.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) :=
  ⟨1, isCuspHoroball_of_isPicardCongruence hS, by rw [closedHoroball_one]⟩

/-- A real example in a manifold of finite volume: there is a complete hyperbolic structure of
finite volume whose group is the congruence subgroup of level `2 + i` of the Picard group, and in
it the image of the closed horoball of height one about the point at infinity is a cusp
neighbourhood. -/
theorem exists_isCuspNeighbourhood_of_volume_lt_top :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : CompleteStructure Y),
      IsPicardCongruence T ∧ T.volume < ⊤ ∧
        T.IsCuspNeighbourhood (T.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) :=
  ⟨_, _, picardModel, fun γ => Picard.mem_isomGamma_iff γ,
    lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top,
    isCuspNeighbourhood_of_isPicardCongruence fun γ => Picard.mem_isomGamma_iff γ⟩

/-- In a structure whose group is the congruence subgroup of level `2 + i` of the Picard group,
a closed curve that passes through the point `(z₀ + s (m (2 + i) + n (-1 + 2 i)), 1)` at
`e^{2πis}`, for every `s`, has the length `|m (2 + i) + n (-1 + 2 i)|` on the boundary of the
image of the closed horoball of height one, and no other length. -/
theorem isSlopeLength_iff_of_isPicardCongruence (hS : IsPicardCongruence S) (m n : ℤ)
    (hmn : m ≠ 0 ∨ n ≠ 0) (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = S.proj (UpperHalfSpace.mk
      (z₀ + s * (m * (2 + Complex.I) + n * (-1 + 2 * Complex.I))) 1 one_pos)) (ℓ : ℝ) :
    S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) id c ℓ ↔
      ℓ = ‖(m : ℂ) * (2 + Complex.I) + n * (-1 + 2 * Complex.I)‖ := by
  have hγ : translation ((m : ℂ) * (2 + Complex.I) + n * (-1 + 2 * Complex.I)) ∈ S.Γ := by
    rw [hS.Γ_eq]
    exact ((picard_mem_and_image_eq_iff _).2 (mem_closure_pair_translation.2 ⟨m, n, rfl⟩)).1
  have key := isCurveLength_of_translation S (isCuspHoroball_of_isPicardCongruence hS) hγ
    (w := (m : ℂ) * (2 + Complex.I) + n * (-1 + 2 * Complex.I))
    (fun p => by rw [one_smul, one_smul]; rfl)
    (int_combination_ne_zero linearIndependent_two_add_I hmn) z₀ c
    (fun s => by rw [hc, one_smul])
  rw [closedHoroball_one] at key
  refine (isSlopeLength_boundaryless_iff S).trans ?_
  exact ⟨fun hℓ => isCurveLength_unique S hℓ key, fun hℓ => hℓ ▸ key⟩

/-- A value: in a structure whose group is the congruence subgroup of level `2 + i` of the Picard
group, a closed curve that passes through the point `(s (2 + i), 1)` at `e^{2πis}`, for every
`s`, has length `√5` on the boundary of the image of the closed horoball of height one. -/
theorem isSlopeLength_sqrt_five_of_isPicardCongruence (hS : IsPicardCongruence S)
    (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      S.proj (UpperHalfSpace.mk (s * (2 + Complex.I)) 1 one_pos)) :
    S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) id c
      (Real.sqrt 5) := by
  have e : ((1 : ℤ) : ℂ) * (2 + Complex.I) + ((0 : ℤ) : ℂ) * (-1 + 2 * Complex.I) =
      2 + Complex.I := by
    push_cast
    ring
  have hn : ‖(2 : ℂ) + Complex.I‖ = Real.sqrt 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    norm_num
  refine (isSlopeLength_iff_of_isPicardCongruence hS 1 0 (Or.inl one_ne_zero) 0 c
    (fun s => ?_) (Real.sqrt 5)).2 (by rw [e, hn])
  rw [hc, e, zero_add]

end Picard

/-! ### The volume of a cusp -/

section Volume

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The volume of a cusp: let `g` be the coordinate of the horoball of a cusp, and let `A` be a
measurable subset of the plane that is disjoint from its translates by the nonzero translation
vectors of the group in this coordinate. Then the volume of the structure is at least the volume
of the part of the cusp over `A`, which is half the area of `A`. -/
theorem half_area_le_volume_of_isCuspHoroball {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) {A : Set ℂ} (hA : MeasurableSet A)
    (hd : ∀ η ∈ S.Γ, ∀ b : ℂ, b ≠ 0 → (∀ p, η (g • p) = g • UpperHalfSpace.shift b p) →
      Disjoint ((fun z => z + b) '' A) A) :
    MeasureTheory.volume A / 2 ≤ S.volume := by
  have hm : MeasurableSet {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} := by
    have h : {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} =
        UpperHalfSpace.coords ⁻¹' (A ×ˢ Set.Ici 1) := by
      ext p
      simp [UpperHalfSpace.coords]
    rw [h]
    exact UpperHalfSpace.continuous_coords.measurable (hA.prod measurableSet_Ici)
  rw [← BasicSanity.hyperbolicVolume_cusp hA]
  refine le_of_eq_of_le
    (UpperHalfSpace.volume_image_isometryEquiv (moebius g) {p | p.z ∈ A ∧ 1 ≤ p.t}).symm
    (S.le_volume (UpperHalfSpace.measurableSet_image_isometryEquiv (moebius g) hm)
      fun η hη hη1 => ?_)
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨p₂, hp₂, h⟩
  rw [moebius_apply, moebius_apply] at h
  have hfix : η '' closedHoroball g = closedHoroball g := by
    rcases hg.1 η hη with h1 | h1
    · exact h1
    · exact absurd (h ▸ ⟨p₂, hp₂.2, rfl⟩ : η (g • p₁) ∈ closedHoroball g)
        (Set.disjoint_left.1 h1 ⟨g • p₁, ⟨p₁, hp₁.2, rfl⟩, rfl⟩)
  obtain ⟨-, γ₁, γ₂, w₁, w₂, h₁, h₂, -, hstab⟩ := hg
  obtain ⟨b, hb⟩ := exists_translation_of_mem_closure h₁ h₂ ((hstab η).1 ⟨hη, hfix⟩)
  by_cases hb0 : b = 0
  · apply hη1
    apply IsometryEquiv.ext
    intro q
    have hq := hb (g⁻¹ • q)
    rw [smul_inv_smul] at hq
    rw [hq]
    change g • _ = q
    rw [← smul_inv_smul g q]
    congr 1
    apply UpperHalfSpace.ext
    · rw [mk_z, hb0, add_zero, smul_inv_smul]
    · rw [mk_t, smul_inv_smul]
  · have e : p₂ = UpperHalfSpace.mk (p₁.z + b) p₁.t p₁.t_pos :=
      (MulAction.injective g) (h.trans (hb p₁))
    refine Set.disjoint_left.1 (hd η hη b hb0 hb) ⟨p₁.z, hp₁.1, ?_⟩ hp₂.1
    rw [e, mk_z]

/-- The volume of a cusp: a cusp neighbourhood is the image of the closed horoball of height one
of a coordinate `g`, and if the part of this horoball over a measurable subset `A` of the plane
is embedded in the quotient, then the volume of the structure is at least the volume of this
part, which is half the area of `A`. -/
theorem half_area_le_volume_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      C = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ∧
      ∀ A : Set ℂ, MeasurableSet A →
        (∀ p q : UpperHalfSpace, p.z ∈ A → q.z ∈ A → 1 ≤ p.t → 1 ≤ q.t →
          S.proj (g • p) = S.proj (g • q) → p = q) →
        MeasureTheory.volume A / 2 ≤ S.volume := by
  obtain ⟨g, hg, rfl⟩ := hC
  refine ⟨g, rfl, fun A hA hinj => half_area_le_volume_of_isCuspHoroball S hg hA
    fun η hη b hb hηb => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzb
  have e : g • UpperHalfSpace.mk (z + b) 1 one_pos =
      η (g • UpperHalfSpace.mk z 1 one_pos) := by
    rw [hηb]
    rfl
  have hproj : S.proj (g • UpperHalfSpace.mk z 1 one_pos) =
      S.proj (g • UpperHalfSpace.mk (z + b) 1 one_pos) := by
    rw [e, S.proj_apply_of_mem hη]
  have h := hinj (UpperHalfSpace.mk z 1 one_pos) (UpperHalfSpace.mk (z + b) 1 one_pos)
    (by rw [mk_z]; exact hz) (by rw [mk_z]; exact hzb) (by rw [mk_t]) (by rw [mk_t]) hproj
  have h' := congrArg UpperHalfSpace.z h
  rw [mk_z, mk_z] at h'
  exact hb (by linear_combination -h')

/-- The volume of a structure with a cusp whose closed curves are long: if every closed curve on
the boundary of a cusp neighbourhood has length at least `L`, then the disc of radius `L / 2`
embeds in the boundary torus, and the volume of the structure is at least `π L² / 8`. -/
theorem pi_mul_sq_div_eight_le_volume_of_isSlopeLength {C : Set X}
    (hC : S.IsCuspNeighbourhood C) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ (c : Circle → X) (ℓ : ℝ), S.IsSlopeLength (M := S.Boundaryless) C id c ℓ → L ≤ ℓ) :
    ENNReal.ofReal (Real.pi * L ^ 2 / 8) ≤ S.volume := by
  obtain ⟨g, hg, rfl⟩ := hC
  have hr : (0 : ℝ) ≤ L / 2 := by positivity
  have hvol : MeasureTheory.volume (Metric.ball (0 : ℂ) (L / 2)) / 2 =
      ENNReal.ofReal (Real.pi * L ^ 2 / 8) := by
    have e : (Real.pi * L ^ 2 / 8 : ℝ) = (L / 2) ^ 2 * Real.pi / 2 := by ring
    rw [Complex.volume_ball, e]
    conv_rhs =>
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi,
        ENNReal.ofReal_coe_nnreal]
  rw [← hvol]
  refine half_area_le_volume_of_isCuspHoroball S hg measurableSet_ball fun η hη b hb hηb => ?_
  have hper : Function.Periodic
      (fun s : ℝ => S.proj (g • UpperHalfSpace.mk (0 + s * b) 1 one_pos)) 1 := by
    intro s
    change S.proj (g • UpperHalfSpace.mk (0 + ((s + 1 : ℝ) : ℂ) * b) 1 one_pos) = _
    rw [smul_horizontalLine_add_one hηb 0 s, S.proj_apply_of_mem hη]
  have hLb : L ≤ ‖b‖ := h _ _ ((isSlopeLength_boundaryless_iff S).2
    (isCurveLength_of_translation S hg hη hηb hb 0 _ (circleLoop_exp hper)))
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hz'
  rw [mem_ball_zero_iff] at hz hz'
  have h1 : ‖b‖ ≤ ‖z + b‖ + ‖z‖ := by
    have := norm_sub_le (z + b) z
    rwa [add_sub_cancel_left] at this
  linarith

/-- A fundamental region of a cusp: if two points of the closed horoball of height one of the
coordinate `g` have the same image exactly when they differ by a translation by an integer
combination of `w₁` and `w₂`, linearly independent over `ℝ`, then the part of the horoball over
a fundamental parallelogram of the lattice is a measurable set that the projection maps
bijectively onto the image of the horoball, of volume half the area of the parallelogram. -/
theorem exists_measurableSet_of_proj_smul_eq_iff {g : SpecialLinearGroup (Fin 2) ℂ} {w₁ w₂ : ℂ}
    (hli : LinearIndependent ℝ ![w₁, w₂])
    (h : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
      (S.proj (g • p) = S.proj (g • q) ↔
        ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t)) :
    ∃ B : Set UpperHalfSpace, MeasurableSet B ∧ Set.InjOn S.proj B ∧
      S.proj '' B = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ∧
      hyperbolicVolume B = ENNReal.ofReal (|(conj w₁ * w₂).im| / 2) ∧
      hyperbolicVolume B ≤ S.volume := by
  obtain ⟨A, hA, hvol, hcov, huniq⟩ :=
    Complex.exists_measurableSet_volume_eq_of_linearIndependent hli
  have hm : MeasurableSet {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} := by
    have e : {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} =
        UpperHalfSpace.coords ⁻¹' (A ×ˢ Set.Ici 1) := by
      ext p
      simp [UpperHalfSpace.coords]
    rw [e]
    exact UpperHalfSpace.continuous_coords.measurable (hA.prod measurableSet_Ici)
  have hBm : MeasurableSet (moebius g '' {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t}) :=
    UpperHalfSpace.measurableSet_image_isometryEquiv (moebius g) hm
  have hinj : Set.InjOn S.proj (moebius g '' {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t}) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [moebius_apply, moebius_apply] at hpq ⊢
    obtain ⟨m, n, hz, ht⟩ := (h p q hp.2 hq.2).1 hpq
    obtain ⟨hm0, hn0⟩ := huniq p.z hp.1 m n (hz ▸ hq.1)
    rw [hm0, hn0] at hz
    congr 1
    exact (UpperHalfSpace.ext (by rw [hz]; simp) ht).symm
  refine ⟨_, hBm, hinj, ?_, ?_, S.le_volume hBm fun η hη hη1 => ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, ⟨p, hp.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨m, n, hmn⟩ := hcov p.z
      refine ⟨_, ⟨UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos, ⟨hmn, hp⟩, rfl⟩, ?_⟩
      rw [moebius_apply]
      exact ((h p (UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos) hp hp).2
        ⟨m, n, rfl, rfl⟩).symm
  · have e := UpperHalfSpace.volume_image_isometryEquiv (moebius g)
      {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t}
    have e' : hyperbolicVolume (moebius g '' {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t}) =
        hyperbolicVolume {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} := e
    rw [e', BasicSanity.hyperbolicVolume_cusp hA, hvol, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hηx
    exact hη1 (S.free η hη x (hinj hηx hx (S.proj_apply_of_mem hη x)))

/-- The volume of a cusp neighbourhood is half the area of its boundary torus: a cusp
neighbourhood is the orbit space of the closed horoball of height one of a coordinate `g` by the
lattice of the translations by `m w₁ + n w₂`; it is the bijective image of a measurable subset
of `H³` whose hyperbolic volume is half the area `|Im (conj w₁ * w₂)|` of the parallelogram
spanned by `w₁` and `w₂`, and this is at most the volume of the structure. -/
theorem exists_volume_eq_of_isCuspNeighbourhood {C : Set X} (hC : S.IsCuspNeighbourhood C) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (w₁ w₂ : ℂ) (B : Set UpperHalfSpace),
      LinearIndependent ℝ ![w₁, w₂] ∧
      C = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ∧
      (∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
        (S.proj (g • p) = S.proj (g • q) ↔
          ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t)) ∧
      MeasurableSet B ∧ Set.InjOn S.proj B ∧ S.proj '' B = C ∧
      hyperbolicVolume B = ENNReal.ofReal (|(conj w₁ * w₂).im| / 2) ∧
      hyperbolicVolume B ≤ S.volume := by
  obtain ⟨g, hg, rfl⟩ := hC
  obtain ⟨γ₁, γ₂, w₁, w₂, -, -, -, -, hli, h⟩ := exists_lattice_of_isCuspHoroball S hg
  obtain ⟨B, hBm, hinj, himg, hvol, hle⟩ := exists_measurableSet_of_proj_smul_eq_iff S hli h
  exact ⟨g, w₁, w₂, B, hli, rfl, h, hBm, hinj, himg, hvol, hle⟩

end Volume

section ModelVolume

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {w₁ w₂ : ℂ}

/-- A value: in the model of a rank two cusp, the image of the closed horoball
`{(z, t) | a ≤ t}` is a cusp neighbourhood of volume `|Im (conj w₁ * w₂)| / (2 a²)`, half the
area of the torus `ℂ / (ℤ w₁ + ℤ w₂)` in the metric `|dz| / a` of the horosphere of height `a`:
it is the bijective image of a measurable subset of `H³` of this hyperbolic volume. -/
theorem exists_volume_eq_of_isTranslationLattice (hS : IsTranslationLattice S w₁ w₂)
    (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a) :
    S.IsCuspNeighbourhood (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) ∧
      ∃ B : Set UpperHalfSpace, MeasurableSet B ∧ Set.InjOn S.proj B ∧
        S.proj '' B = S.proj '' {p : UpperHalfSpace | a ≤ p.t} ∧
        hyperbolicVolume B = ENNReal.ofReal (|(conj w₁ * w₂).im| / (2 * a ^ 2)) := by
  refine ⟨isCuspNeighbourhood_of_isTranslationLattice hS h a ha, ?_⟩
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have key : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
      (S.proj (dilationMatrix a ha • p) = S.proj (dilationMatrix a ha • q) ↔
        ∃ m n : ℤ, q.z = p.z + (m * (w₁ / a) + n * (w₂ / a)) ∧ q.t = p.t) := by
    intro p q _ _
    rw [S.proj_eq_iff_exists_mem]
    constructor
    · rintro ⟨γ, hγ, hγp⟩
      obtain ⟨m, n, hmn⟩ := (hS γ).1 hγ
      rw [hmn] at hγp
      have hz := congrArg UpperHalfSpace.z hγp
      have ht := congrArg UpperHalfSpace.t hγp
      rw [mk_z, dilationMatrix_smul_z, dilationMatrix_smul_z] at hz
      rw [mk_t, dilationMatrix_smul_t, dilationMatrix_smul_t] at ht
      refine ⟨m, n, ?_, ?_⟩
      · field_simp
        linear_combination -hz
      · exact (mul_left_cancel₀ ha.ne' ht).symm
    · rintro ⟨m, n, hz, ht⟩
      refine ⟨translation (m * w₁ + n * w₂), hS.translation_mem m n, ?_⟩
      apply UpperHalfSpace.ext
      · rw [translation_apply_z, dilationMatrix_smul_z, dilationMatrix_smul_z, hz]
        field_simp
      · rw [translation_apply_t, dilationMatrix_smul_t, dilationMatrix_smul_t, ht]
  obtain ⟨B, hBm, hinj, himg, hvol, -⟩ :=
    exists_measurableSet_of_proj_smul_eq_iff S (linearIndependent_pair_div h ha.ne') key
  refine ⟨B, hBm, hinj, ?_, ?_⟩
  · rw [himg, image_dilationMatrix_smul a ha]
  · rw [hvol]
    congr 1
    have e : (conj (w₁ / (a : ℂ)) * (w₂ / (a : ℂ))).im = (conj w₁ * w₂).im / a ^ 2 := by
      have e' : conj (w₁ / (a : ℂ)) * (w₂ / (a : ℂ)) = conj w₁ * w₂ / ((a ^ 2 : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal]
        push_cast
        field_simp
      rw [e', Complex.div_ofReal_im]
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < a ^ 2)]
    field_simp

/-- A value: in a structure whose group is the congruence subgroup of level `2 + i` of the Picard
group, the image of the closed horoball of height one about the point at infinity is a cusp
neighbourhood of volume `5 / 2`, half the area of the torus `ℂ / (2 + i) ℤ[i]`: it is the
bijective image of a measurable subset of `H³` of hyperbolic volume `5 / 2`, and so the volume
of the structure is at least `5 / 2`. -/
theorem exists_volume_eq_of_isPicardCongruence (hS : IsPicardCongruence S) :
    S.IsCuspNeighbourhood (S.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) ∧
      ∃ B : Set UpperHalfSpace, MeasurableSet B ∧ Set.InjOn S.proj B ∧
        S.proj '' B = S.proj '' {p : UpperHalfSpace | 1 ≤ p.t} ∧
        hyperbolicVolume B = ENNReal.ofReal (5 / 2) ∧ ENNReal.ofReal (5 / 2) ≤ S.volume := by
  refine ⟨isCuspNeighbourhood_of_isPicardCongruence hS, ?_⟩
  have key : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t →
      (S.proj ((1 : SpecialLinearGroup (Fin 2) ℂ) • p) =
          S.proj ((1 : SpecialLinearGroup (Fin 2) ℂ) • q) ↔
        ∃ m n : ℤ, q.z = p.z + (m * (2 + Complex.I) + n * (-1 + 2 * Complex.I)) ∧ q.t = p.t) :=
    fun p q hp hq => proj_smul_eq_iff_of_closure S
      (γ₁ := translation (2 + Complex.I)) (γ₂ := translation (-1 + 2 * Complex.I))
      (fun γ hγ => by
        rw [closedHoroball_one]
        rw [hS.Γ_eq] at hγ
        exact picard_image_eq_or_disjoint hγ)
      (fun p => by rw [one_smul, one_smul]; rfl) (fun p => by rw [one_smul, one_smul]; rfl)
      (fun γ => by
        rw [closedHoroball_one, hS.Γ_eq]
        exact picard_mem_and_image_eq_iff γ) hp hq
  obtain ⟨B, hBm, hinj, himg, hvol, hle⟩ :=
    exists_measurableSet_of_proj_smul_eq_iff S linearIndependent_two_add_I key
  have e : |(conj (2 + Complex.I) * (-1 + 2 * Complex.I)).im| / 2 = (5 : ℝ) / 2 := by
    have e' : (conj (2 + Complex.I) * (-1 + 2 * Complex.I)).im = 5 := by
      simp
      norm_num
    rw [e']
    norm_num
  rw [e] at hvol
  refine ⟨B, hBm, hinj, ?_, hvol, hvol ▸ hle⟩
  rw [himg]
  simp only [one_smul, Set.image_id']

end ModelVolume

/-! ### Lengths of slopes in structures that are built -/

section Built

variable {w₁ w₂ : ℂ}

/-- A real example, with nothing assumed: in the model of a rank two cusp, the orbit space of
`H³` by the translations by `m w₁ + n w₂`, a closed curve that passes through the point
`(z₀ + s (m w₁ + n w₂), a)` at `e^{2πis}`, for every `s`, has the length `|m w₁ + n w₂| / a` on
the boundary of the image of the closed horoball `{(z, t) | a ≤ t}`, and no other length. -/
theorem isSlopeLength_cuspModel_iff (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a)
    (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) (z₀ : ℂ)
    (c : Circle → MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) (ℓ : ℝ) :
    (cuspModel w₁ w₂ h).IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless)
        ((cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | a ≤ p.t}) id c ℓ ↔
      ℓ = ‖(m : ℂ) * w₁ + n * w₂‖ / a :=
  isSlopeLength_iff_of_isTranslationLattice (fun _ => mem_closure_pair_translation_iff) h a ha
    m n hmn z₀ c hc ℓ

/-- A real example, with nothing assumed: the model of a rank two cusp has a closed curve that
passes through the point `(z₀ + s (m w₁ + n w₂), a)` at `e^{2πis}`, for every `s`, and this curve
has the length `|m w₁ + n w₂| / a` on the boundary of the image of the closed horoball
`{(z, t) | a ≤ t}`. -/
theorem exists_isSlopeLength_cuspModel (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ) (ha : 0 < a)
    (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) (z₀ : ℂ) :
    ∃ c : Circle → MulAction.orbitRel.Quotient
        (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace,
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) ∧
      (cuspModel w₁ w₂ h).IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless)
        ((cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | a ≤ p.t}) id c
        (‖(m : ℂ) * w₁ + n * w₂‖ / a) :=
  exists_isSlopeLength_of_isTranslationLattice (fun _ => mem_closure_pair_translation_iff) h a ha
    m n hmn z₀

/-- The numbers `1` and `i` are linearly independent over `ℝ`. -/
theorem linearIndependent_one_I : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  simp at hre him
  exact ⟨hre, him⟩

/-- A value in a structure that is built: in the orbit space of `H³` by the translations by the
Gaussian integers, on the boundary of the image of the closed horoball of height one, the closed
curve `e^{2πis} ↦ (s, 1)` has length `1`. -/
theorem exists_isSlopeLength_one_cuspModel_one_I :
    ∃ c, (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        (cuspModel 1 Complex.I linearIndependent_one_I).proj
          (UpperHalfSpace.mk (s : ℂ) 1 one_pos)) ∧
      (cuspModel 1 Complex.I linearIndependent_one_I).IsSlopeLength
        (M := (cuspModel 1 Complex.I linearIndependent_one_I).Boundaryless)
        ((cuspModel 1 Complex.I linearIndependent_one_I).proj ''
          {p : UpperHalfSpace | 1 ≤ p.t}) id c 1 := by
  obtain ⟨c, hc, hℓ⟩ := exists_isSlopeLength_cuspModel linearIndependent_one_I 1 one_pos 1 0
    (Or.inl one_ne_zero) 0
  refine ⟨c, fun s => ?_, ?_⟩
  · rw [hc]
    congr 1
    apply UpperHalfSpace.ext <;> simp
  · simpa using hℓ

/-- A value in a structure that is built: in the orbit space of `H³` by the translations by the
Gaussian integers, on the boundary of the image of the closed horoball of height one, the closed
curve `e^{2πis} ↦ (s (1 + i), 1)` has length `√2`. -/
theorem exists_isSlopeLength_sqrt_two_cuspModel_one_I :
    ∃ c, (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        (cuspModel 1 Complex.I linearIndependent_one_I).proj
          (UpperHalfSpace.mk (s * (1 + Complex.I)) 1 one_pos)) ∧
      (cuspModel 1 Complex.I linearIndependent_one_I).IsSlopeLength
        (M := (cuspModel 1 Complex.I linearIndependent_one_I).Boundaryless)
        ((cuspModel 1 Complex.I linearIndependent_one_I).proj ''
          {p : UpperHalfSpace | 1 ≤ p.t}) id c (Real.sqrt 2) := by
  obtain ⟨c, hc, hℓ⟩ := exists_isSlopeLength_cuspModel linearIndependent_one_I 1 one_pos 1 1
    (Or.inl one_ne_zero) 0
  refine ⟨c, fun s => ?_, ?_⟩
  · rw [hc]
    congr 1
    apply UpperHalfSpace.ext <;> simp
  · have hn : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp
      norm_num
    simpa [hn] using hℓ

/-- A real example in a manifold of finite volume, with nothing assumed: the orbit space of `H³`
by the congruence subgroup of level `2 + i` of the Picard group has finite volume, and in it a
closed curve passes through the point `(s (2 + i), 1)` at `e^{2πis}`, for every `s`, and has
length `√5` on the boundary of the image of the closed horoball of height one. -/
theorem exists_isSlopeLength_sqrt_five_picardModel :
    picardModel.volume < ⊤ ∧
      ∃ c, (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
          picardModel.proj (UpperHalfSpace.mk (s * (2 + Complex.I)) 1 one_pos)) ∧
        picardModel.IsSlopeLength (M := picardModel.Boundaryless)
          (picardModel.proj '' {p : UpperHalfSpace | 1 ≤ p.t}) id c (Real.sqrt 5) := by
  have hS : IsPicardCongruence picardModel := fun γ => Picard.mem_isomGamma_iff γ
  refine ⟨lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
    Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top, ?_⟩
  have hγ : translation (2 + Complex.I) ∈ picardModel.Γ := by
    have e : ((1 : ℤ) : ℂ) * (2 + Complex.I) + ((0 : ℤ) : ℂ) * (-1 + 2 * Complex.I) =
        2 + Complex.I := by
      push_cast
      ring
    rw [hS.Γ_eq, ← e]
    exact ((picard_mem_and_image_eq_iff _).2 (mem_closure_pair_translation.2 ⟨1, 0, rfl⟩)).1
  have hper : Function.Periodic (fun s : ℝ =>
      picardModel.proj (UpperHalfSpace.mk (s * (2 + Complex.I)) 1 one_pos)) 1 := by
    intro s
    symm
    refine picardModel.proj_eq_iff_exists_mem.2 ⟨_, hγ, ?_⟩
    apply UpperHalfSpace.ext
    · rw [translation_apply_z, mk_z, mk_z]
      push_cast
      ring
    · rw [translation_apply_t, mk_t, mk_t]
  exact ⟨_, circleLoop_exp hper,
    isSlopeLength_sqrt_five_of_isPicardCongruence hS _ (circleLoop_exp hper)⟩

end Built

/-! ### Slopes on the boundary torus of a manifold with boundary -/

section Truncated

variable {w₁ w₂ : ℂ}

/-- A manifold with boundary, with nothing assumed: the model of a rank two cusp cut off along the
torus of height one is a 3-manifold whose boundary is this torus and whose interior is the whole
model, embedded by `TruncatedCusp.incl`. A closed curve of it has the slope length `ℓ` exactly
when, as a curve of the model, it has the slope length `ℓ`. -/
theorem isSlopeLength_truncatedCusp_iff (h : LinearIndependent ℝ ![w₁, w₂])
    (C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace))
    (c : Circle → TruncatedCusp w₁ w₂ h) (ℓ : ℝ) :
    (cuspModel w₁ w₂ h).IsSlopeLength C TruncatedCusp.incl c ℓ ↔
      (cuspModel w₁ w₂ h).IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless) C id
        (fun u => (c u).val) ℓ := by
  refine Iff.trans ?_ (isSlopeLength_boundaryless_iff _).symm
  constructor
  · intro hℓ
    exact isCurveLength_comp_of_homotopy_leftInverse _ hℓ.2.2.2
      ⟨TruncatedCusp.val, TruncatedCusp.continuous_val⟩ TruncatedCusp.deformation
      TruncatedCusp.deformation_zero TruncatedCusp.deformation_one
  · intro hℓ
    have hc : Continuous c := by
      obtain ⟨g, γ, z₀, w, H, -, -, -, -, -, hH0, -, -⟩ := hℓ
      rw [TruncatedCusp.continuous_iff]
      have e : (fun u => (c u).val) = fun u => H (u, 0) := funext fun u => (hH0 u).symm
      rw [e]
      exact H.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨TruncatedCusp.isEmbedding_incl, TruncatedCusp.range_incl,
      isCuspNeighbourhood_of_isCurveLength _ hℓ, ?_⟩
    exact isCurveLength_of_homotopy _
      (isCurveLength_comp _ hℓ ⟨TruncatedCusp.incl, TruncatedCusp.continuous_incl⟩)
      (TruncatedCusp.collapse.comp ⟨fun x => (c x.1, x.2),
        (hc.comp continuous_fst).prodMk continuous_snd⟩)
      (fun u => TruncatedCusp.collapse_zero _) (fun u => TruncatedCusp.collapse_one _)

/-- A closed curve on a boundary torus, with nothing assumed: in the model of a rank two cusp cut
off along the torus of height one, the closed curve `e^{2πis} ↦ (z₀ + s (p w₁ + q w₂), 1)` of the
boundary torus, of class `p m + q l` for the meridian and longitude given by `w₁` and `w₂` (a
slope when `p` and `q` are coprime), has the slope length `|p w₁ + q w₂|` with respect to the cusp
neighbourhood of height one, and no other. -/
theorem isSlopeLength_boundaryTorus_iff (h : LinearIndependent ℝ ![w₁, w₂]) (p q : ℤ)
    (hpq : p ≠ 0 ∨ q ≠ 0) (z₀ : ℂ) (ℓ : ℝ) :
    (cuspModel w₁ w₂ h).IsSlopeLength
        ((cuspModel w₁ w₂ h).proj '' {x : UpperHalfSpace | 1 ≤ x.t}) TruncatedCusp.incl
        (circleLoop fun s : ℝ => (TruncatedCusp.mk
          (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) 1 one_pos) le_rfl :
            TruncatedCusp w₁ w₂ h)) ℓ ↔
      ℓ = ‖(p : ℂ) * w₁ + q * w₂‖ := by
  have hper : Function.Periodic (fun s : ℝ => (cuspModel w₁ w₂ h).proj
      (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) 1 one_pos)) 1 := fun s => by
    symm
    refine (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.2
      ⟨_, mem_closure_pair_translation.2 ⟨p, q, rfl⟩, ?_⟩
    apply UpperHalfSpace.ext
    · rw [translation_apply_z, mk_z, mk_z]
      push_cast
      ring
    · rw [translation_apply_t, mk_t, mk_t]
  rw [isSlopeLength_truncatedCusp_iff]
  exact (isSlopeLength_cuspModel_iff h 1 one_pos p q hpq z₀ _
    (fun s => circleLoop_exp hper s) ℓ).trans (by rw [div_one])

/-- The constant curve at a point of the boundary torus is no slope: it has no slope length. -/
theorem not_isSlopeLength_const_boundaryTorus (h : LinearIndependent ℝ ![w₁, w₂]) (z₀ : ℂ)
    (ℓ : ℝ) :
    ¬ (cuspModel w₁ w₂ h).IsSlopeLength
        ((cuspModel w₁ w₂ h).proj '' {x : UpperHalfSpace | 1 ≤ x.t}) TruncatedCusp.incl
        (fun _ => (TruncatedCusp.mk (UpperHalfSpace.mk z₀ 1 one_pos) le_rfl :
          TruncatedCusp w₁ w₂ h)) ℓ := by
  rw [isSlopeLength_truncatedCusp_iff]
  exact not_isSlopeLength_const _ _ ℓ

/-- Values on a boundary torus: for the Gaussian integers, the meridian `e^{2πis} ↦ (s, 1)` of
the boundary torus of the truncated cusp has the slope length `1` with respect to the cusp
neighbourhood of height one, and no other. -/
theorem isSlopeLength_meridian_boundaryTorus_one_I (ℓ : ℝ) :
    (cuspModel 1 Complex.I linearIndependent_one_I).IsSlopeLength
        ((cuspModel 1 Complex.I linearIndependent_one_I).proj '' {x : UpperHalfSpace | 1 ≤ x.t})
        TruncatedCusp.incl
        (circleLoop fun s : ℝ => (TruncatedCusp.mk (UpperHalfSpace.mk (s : ℂ) 1 one_pos) le_rfl :
          TruncatedCusp 1 Complex.I linearIndependent_one_I)) ℓ ↔ ℓ = 1 := by
  have e : (fun s : ℝ => (TruncatedCusp.mk (UpperHalfSpace.mk (s : ℂ) 1 one_pos) le_rfl :
      TruncatedCusp 1 Complex.I linearIndependent_one_I)) = fun s : ℝ => TruncatedCusp.mk
        (UpperHalfSpace.mk (0 + s * (((1 : ℤ) : ℂ) * 1 + ((0 : ℤ) : ℂ) * Complex.I)) 1 one_pos)
        le_rfl := by
    funext s
    congr 1
    apply UpperHalfSpace.ext <;> simp
  rw [e, isSlopeLength_boundaryTorus_iff linearIndependent_one_I 1 0 (Or.inl one_ne_zero) 0 ℓ]
  simp

/-- Values on a boundary torus: for the Gaussian integers, the slope `e^{2πis} ↦ (s (1 + i), 1)`
of the boundary torus of the truncated cusp, meridian plus longitude, has the slope length `√2`
with respect to the cusp neighbourhood of height one, and no other. -/
theorem isSlopeLength_diagonal_boundaryTorus_one_I (ℓ : ℝ) :
    (cuspModel 1 Complex.I linearIndependent_one_I).IsSlopeLength
        ((cuspModel 1 Complex.I linearIndependent_one_I).proj '' {x : UpperHalfSpace | 1 ≤ x.t})
        TruncatedCusp.incl
        (circleLoop fun s : ℝ => (TruncatedCusp.mk
          (UpperHalfSpace.mk (s * (1 + Complex.I)) 1 one_pos) le_rfl :
            TruncatedCusp 1 Complex.I linearIndependent_one_I)) ℓ ↔ ℓ = Real.sqrt 2 := by
  have e : (fun s : ℝ => (TruncatedCusp.mk (UpperHalfSpace.mk (s * (1 + Complex.I)) 1 one_pos)
      le_rfl : TruncatedCusp 1 Complex.I linearIndependent_one_I)) = fun s : ℝ =>
        TruncatedCusp.mk (UpperHalfSpace.mk
          (0 + s * (((1 : ℤ) : ℂ) * 1 + ((1 : ℤ) : ℂ) * Complex.I)) 1 one_pos) le_rfl := by
    funext s
    congr 1
    apply UpperHalfSpace.ext <;> simp
  have hn : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    norm_num
  rw [e, isSlopeLength_boundaryTorus_iff linearIndependent_one_I 1 1 (Or.inl one_ne_zero) 0 ℓ]
  simp [hn]

/-- The map `ι` must be the inclusion of the interior, not a covering map: the cusp of the
lattice spanned by `2 w₁` and `w₂` covers the cusp of the lattice spanned by `w₁` and `w₂`
twice. The covering map is onto, but it is no embedding, and through it no closed curve has a
slope length. -/
theorem not_isSlopeLength_covering (h : LinearIndependent ℝ ![w₁, w₂])
    (h' : LinearIndependent ℝ ![2 * w₁, w₂])
    (C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation (2 * w₁), translation w₂}) UpperHalfSpace))
    (c : Circle → MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) (ℓ : ℝ) :
    ¬ (cuspModel (2 * w₁) w₂ h').IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless) C
        (fun x => (cuspModel w₁ w₂ h).proj ((cuspModel (2 * w₁) w₂ h').liftPoint x)) c ℓ := by
  intro hℓ
  have hle : ∀ γ ∈ (cuspModel (2 * w₁) w₂ h').Γ, γ ∈ (cuspModel w₁ w₂ h).Γ := by
    intro γ hγ
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    refine mem_closure_pair_translation.2 ⟨2 * m, n, ?_⟩
    congr 1
    push_cast
    ring
  have key : ∀ x : UpperHalfSpace, (cuspModel w₁ w₂ h).proj
      ((cuspModel (2 * w₁) w₂ h').liftPoint ((cuspModel (2 * w₁) w₂ h').proj x)) =
        (cuspModel w₁ w₂ h).proj x := by
    intro x
    obtain ⟨γ, hγ, hγx⟩ := (cuspModel (2 * w₁) w₂ h').proj_eq_iff_exists_mem.1
      ((cuspModel (2 * w₁) w₂ h').proj_liftPoint ((cuspModel (2 * w₁) w₂ h').proj x)).symm
    rw [← hγx]
    exact (cuspModel w₁ w₂ h).proj_apply_of_mem (hle γ hγ) x
  have heq : (cuspModel (2 * w₁) w₂ h').proj (UpperHalfSpace.mk 0 1 one_pos) =
      (cuspModel (2 * w₁) w₂ h').proj (translation w₁ (UpperHalfSpace.mk 0 1 one_pos)) := by
    apply hℓ.1.injective
    change (cuspModel w₁ w₂ h).proj _ = (cuspModel w₁ w₂ h).proj _
    rw [key, key]
    exact ((cuspModel w₁ w₂ h).proj_apply_of_mem
      (Subgroup.subset_closure (Set.mem_insert _ _)) _).symm
  obtain ⟨γ, hγ, hγx⟩ := (cuspModel (2 * w₁) w₂ h').proj_eq_iff_exists_mem.1 heq
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  have hz := congrArg UpperHalfSpace.z hγx
  rw [translation_apply_z, translation_apply_z, mk_z, zero_add, zero_add] at hz
  have h2 : ((2 * m - 1 : ℤ) : ℝ) • w₁ + ((n : ℤ) : ℝ) • w₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    linear_combination hz
  obtain ⟨h3, -⟩ := LinearIndependent.pair_iff.1 h _ _ h2
  have h4 : 2 * m - 1 = 0 := by exact_mod_cast h3
  omega

/-- The map `ι` must be onto the interior: the map that pushes the model of a rank two cusp into
itself, below the torus of height one, is an embedding, but not onto; through it no closed curve
has a slope length. -/
theorem not_isSlopeLength_compress (h : LinearIndependent ℝ ![w₁, w₂])
    (C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace))
    (c : Circle → MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) (ℓ : ℝ) :
    ¬ (cuspModel w₁ w₂ h).IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless) C
        (fun x => (TruncatedCusp.incl x : TruncatedCusp w₁ w₂ h).val) c ℓ := by
  intro hℓ
  have h0 := hℓ.2.1
  rw [(cuspModel w₁ w₂ h).interior_boundaryless] at h0
  obtain ⟨x, hx⟩ := (Set.ext_iff.1 h0 ((cuspModel w₁ w₂ h).proj
    (UpperHalfSpace.mk 0 2 two_pos))).2 (Set.mem_univ _)
  have h1 := (TruncatedCusp.incl x : TruncatedCusp w₁ w₂ h).2
  have h2 : (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk 0 2 two_pos) ∈
      (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t ≤ 1} := by
    rw [← hx]
    exact h1
  have h3 : (UpperHalfSpace.mk 0 2 two_pos).t ≤ 1 :=
    (TruncatedCusp.proj_mem_image_iff (Set.Iic 1) _).1 h2
  rw [mk_t] at h3
  norm_num at h3

end Truncated

/-! ### Finiteness of the slopes of bounded length -/

section Finiteness

/-- Only finitely many points `m w₁ + n w₂` of a lattice of the plane lie in a disc about the
origin. -/
theorem finite_setOf_norm_int_combination_le {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (L : ℝ) : {mn : ℤ × ℤ | ‖(mn.1 : ℂ) * w₁ + mn.2 * w₂‖ ≤ L}.Finite := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le_mul_norm h
  have hC0 : 0 ≤ C := by
    have h5 := (hC 1 0).1
    simp only [abs_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero] at h5
    by_contra hneg
    have : C * ‖w₁‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (norm_nonneg _)
    linarith
  set N : ℤ := ⌈C * L⌉ with hN
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨m, n⟩ hmn
  have hmn' : ‖(m : ℂ) * w₁ + n * w₂‖ ≤ L := hmn
  have h4 := hC m n
  simp only [Complex.ofReal_intCast] at h4
  have hm : |(m : ℝ)| ≤ C * L := h4.1.trans (mul_le_mul_of_nonneg_left hmn' hC0)
  have hn : |(n : ℝ)| ≤ C * L := h4.2.trans (mul_le_mul_of_nonneg_left hmn' hC0)
  have hm' : |m| ≤ N := by
    have : ((|m| : ℤ) : ℝ) ≤ C * L := by rwa [Int.cast_abs]
    exact_mod_cast this.trans (Int.le_ceil _)
  have hn' : |n| ≤ N := by
    have : ((|n| : ℤ) : ℝ) ≤ C * L := by rwa [Int.cast_abs]
    exact_mod_cast this.trans (Int.le_ceil _)
  exact ⟨abs_le.1 hm', abs_le.1 hn'⟩

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Only finitely many elements of the group of a cusp are short translations: for the horoball
of a cusp, with coordinate `g`, the elements of the group that are translations
`(z, t) ↦ (z + w, t)` of this coordinate with `|w| ≤ L` are finite in number. -/
theorem finite_setOf_translation_norm_le {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) (L : ℝ) :
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧
      ∃ w : ℂ, (∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) ∧ ‖w‖ ≤ L}.Finite := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
  refine ((finite_setOf_norm_int_combination_le hli L).image
    fun mn : ℤ × ℤ => γ₁ ^ mn.1 * γ₂ ^ mn.2).subset ?_
  rintro γ ⟨hγ, w, hγw, hw⟩
  have hfix : γ '' closedHoroball g = closedHoroball g := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨UpperHalfSpace.shift w p, hp, (hγw p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨g • UpperHalfSpace.shift (-w) p, ⟨UpperHalfSpace.shift (-w) p, hp, rfl⟩, ?_⟩
      rw [hγw]
      congr 1
      apply UpperHalfSpace.ext
      · simp [UpperHalfSpace.shift]
      · simp [UpperHalfSpace.shift]
  obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab γ).1 ⟨hγ, hfix⟩)
  have hwmn : w = m * w₁ + n * w₂ := by
    have e := (MulAction.injective g)
      ((hγw (UpperHalfSpace.mk 0 1 one_pos)).symm.trans (hmn (UpperHalfSpace.mk 0 1 one_pos)))
    have e' := congrArg UpperHalfSpace.z e
    simpa [UpperHalfSpace.shift] using e'
  refine ⟨(m, n), ?_, ?_⟩
  · change ‖(m : ℂ) * w₁ + n * w₂‖ ≤ L
    rw [← hwmn]
    exact hw
  · apply IsometryEquiv.ext
    intro q
    have hq : q = g • (g⁻¹ • q) := (smul_inv_smul g q).symm
    rw [hq]
    change (γ₁ ^ m * γ₂ ^ n) (g • (g⁻¹ • q)) = γ (g • (g⁻¹ • q))
    rw [zpow_mul_zpow_apply_smul h₁ h₂, hmn]
    rfl

/-- Finiteness of the slopes of bounded length, for instance of length at most `6` or `2π`: for
the horoball of a cusp, with coordinate `g`, only finitely many elements `γ` of the group are
translations `(z, t) ↦ (z + w, t)` of this coordinate, `w ≠ 0`, whose closed geodesics
`e^{2πis} ↦ g (z₀ + s w, 1)` have length at most `L` on the boundary of the cusp neighbourhood. -/
theorem finite_setOf_isSlopeLength_le {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) (L : ℝ) :
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧ ∃ (w z₀ : ℂ) (c : Circle → X) (ℓ : ℝ),
      w ≠ 0 ∧ (∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) ∧
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) ∧
      S.IsSlopeLength (M := S.Boundaryless) (S.proj '' closedHoroball g) id c ℓ ∧
      ℓ ≤ L}.Finite := by
  refine (finite_setOf_translation_norm_le S hg L).subset ?_
  rintro γ ⟨hγ, w, z₀, c, ℓ, hw, hγw, hc, hℓ, hL⟩
  refine ⟨hγ, w, hγw, ?_⟩
  rw [← isCurveLength_unique S hℓ.2.2.2 (isCurveLength_of_translation S hg hγ hγw hw z₀ c hc)]
  exact hL

variable {S} {w₁ w₂ : ℂ}

/-- In the model of a rank two cusp only finitely many numbers `ℓ ≤ L` are lengths of closed
curves on the boundary of the image of the closed horoball `{(z, t) | a ≤ t}`. -/
theorem finite_setOf_isSlopeLength_le_of_isTranslationLattice
    (hS : IsTranslationLattice S w₁ w₂) (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ)
    (ha : 0 < a) (L : ℝ) :
    {ℓ : ℝ | ℓ ≤ L ∧ ∃ c : Circle → X,
      S.IsSlopeLength (M := S.Boundaryless) (S.proj '' {p : UpperHalfSpace | a ≤ p.t}) id c
        ℓ}.Finite := by
  refine ((finite_setOf_norm_int_combination_le h (L * a)).image
    fun mn : ℤ × ℤ => ‖(mn.1 : ℂ) * w₁ + mn.2 * w₂‖ / a).subset ?_
  rintro ℓ ⟨hL, hc⟩
  obtain ⟨m, n, -, rfl⟩ := (exists_isSlopeLength_iff_of_isTranslationLattice hS h a ha ℓ).1 hc
  exact ⟨(m, n), (div_le_iff₀ ha).1 hL, rfl⟩

/-- With nothing assumed: in the orbit space of `H³` by the translations by `m w₁ + n w₂` only
finitely many numbers `ℓ ≤ L` are lengths of closed curves on the boundary of the image of the
closed horoball `{(z, t) | a ≤ t}`. -/
theorem finite_setOf_isSlopeLength_le_cuspModel (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ)
    (ha : 0 < a) (L : ℝ) :
    {ℓ : ℝ | ℓ ≤ L ∧ ∃ c, (cuspModel w₁ w₂ h).IsSlopeLength (M := (cuspModel w₁ w₂ h).Boundaryless)
      ((cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | a ≤ p.t}) id c ℓ}.Finite :=
  finite_setOf_isSlopeLength_le_of_isTranslationLattice
    (fun _ => mem_closure_pair_translation_iff) h a ha L

/-- The short slopes of a structure that is built: in the orbit space of `H³` by the translations
by the Gaussian integers, the numbers `ℓ ≤ 3 / 2` that are lengths of closed curves on the
boundary of the image of the closed horoball of height one are exactly `1` and `√2`. -/
theorem setOf_isSlopeLength_le_cuspModel_one_I :
    {ℓ : ℝ | ℓ ≤ 3 / 2 ∧ ∃ c, (cuspModel 1 Complex.I linearIndependent_one_I).IsSlopeLength
      (M := (cuspModel 1 Complex.I linearIndependent_one_I).Boundaryless)
      ((cuspModel 1 Complex.I linearIndependent_one_I).proj ''
        {p : UpperHalfSpace | 1 ≤ p.t}) id c ℓ} = {1, Real.sqrt 2} := by
  have hS : IsTranslationLattice (cuspModel 1 Complex.I linearIndependent_one_I) 1 Complex.I :=
    fun _ => mem_closure_pair_translation_iff
  have key := fun ℓ : ℝ =>
    exists_isSlopeLength_iff_of_isTranslationLattice hS linearIndependent_one_I 1 one_pos ℓ
  have hnorm : ∀ m n : ℤ,
      ‖(m : ℂ) * 1 + n * Complex.I‖ = Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    intro m n
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hL, hc⟩
    obtain ⟨m, n, hmn, rfl⟩ := (key ℓ).1 hc
    rw [div_one, hnorm] at hL ⊢
    have h0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ 9 / 4 := by
      have h2 := Real.sq_sqrt h0
      have h3 := Real.sqrt_nonneg ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
      nlinarith
    have h2 : m ^ 2 + n ^ 2 ≤ 2 := by
      have : ((m ^ 2 + n ^ 2 : ℤ) : ℝ) < 3 := by
        push_cast
        linarith
      have : m ^ 2 + n ^ 2 < 3 := by exact_mod_cast this
      omega
    have h3 : 0 < m ^ 2 + n ^ 2 := by
      rcases hmn with hm | hn
      · have := pow_pos (abs_pos.2 hm) 2
        rw [sq_abs] at this
        have := sq_nonneg n
        omega
      · have := pow_pos (abs_pos.2 hn) 2
        rw [sq_abs] at this
        have := sq_nonneg m
        omega
    have h4 : m ^ 2 + n ^ 2 = 1 ∨ m ^ 2 + n ^ 2 = 2 := by omega
    rcases h4 with h4 | h4
    · left
      rw [show (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = 1 by exact_mod_cast h4, Real.sqrt_one]
    · right
      rw [show (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = 2 by exact_mod_cast h4]
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, (key 1).2 ⟨1, 0, Or.inl one_ne_zero, ?_⟩⟩
      simp
    · refine ⟨?_, (key _).2 ⟨1, 1, Or.inl one_ne_zero, ?_⟩⟩
      · have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have h3 := Real.sqrt_nonneg 2
        nlinarith
      · rw [div_one, hnorm]
        norm_num

end Finiteness

end CuspSanity

end Hyperbolic
