/-
Tests for `Hyperbolic.CarriesFiniteVolumeStructure`.
-/
import Canon.Hyperbolic.FiniteVolume
import Canon.Hyperbolic.Volume.Sanity
import Canon.Knot.Hyperbolic.Sanity
import Canon.Lemmas.Hyperbolic.Borromean.Orientation
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.IsometryClassification

/-!
# Tests for complete hyperbolic structures of finite volume

* The conditions on the group: for the group of a complete hyperbolic structure that consists of
  Möbius transformations, discreteness and absence of torsion hold by themselves; and a discrete
  torsion-free group of Möbius transformations acts freely and properly discontinuously, so the
  notion is the source's, which asks only for such a group, for finite volume and for a
  homeomorphism onto the orbit space.
* The orientation-preserving isometries: they form a subgroup of index two of the group of all
  isometries of `H³`, which contains the translations and does not contain the reflection
  `(z, t) ↦ (conj z, t)` or the glide reflection `(z, t) ↦ (conj z + 1, t)`.
* Properties: invariance under homeomorphism; the hyperbolic volume of such a space is finite; a
  link whose complement is such a space is hyperbolic; such a space is connected, Hausdorff,
  second countable and not simply connected; in the group of each of its complete hyperbolic
  structures an element whose square commutes with `b` commutes with `b`, which a glide
  reflection and a translation across its axis do not satisfy.
* Examples: the complement of the Borromean rings in the 3-sphere; the orbit space of the
  congruence subgroup of level `2 + i` of the Picard group.
* Non-examples: hyperbolic 3-space itself and a cusp of rank one, which are complete hyperbolic
  manifolds of infinite volume; the complement of the unknot in the 3-sphere; the 3-sphere, a
  point, the empty space.
-/

namespace Hyperbolic

open Metric Set MeasureTheory
open scoped ENNReal ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y]

/-! ### The conditions on the group -/

/-- Property. The group of a complete hyperbolic structure acts freely and properly
discontinuously; when it consists of Möbius transformations it is therefore discrete and
torsion-free. So a space carries a complete hyperbolic structure of finite volume exactly when
it has a complete hyperbolic structure of finite volume whose group preserves orientation. -/
theorem carriesFiniteVolumeStructure_iff :
    CarriesFiniteVolumeStructure Y ↔
      ∃ S : CompleteStructure Y, S.Γ ≤ orientationPreserving ∧ S.volume < ⊤ := by
  constructor
  · rintro ⟨S, h1, -, -, h4⟩
    exact ⟨S, h1, h4⟩
  · rintro ⟨S, h1, h4⟩
    exact ⟨S, h1, (discreteTopology_comap_moebius_iff h1).2 S.properlyDiscontinuous,
      fun g hg hfin => eq_one_of_isOfFinOrder_of_forall_fixed_eq_one h1 S.free hg hfin, h4⟩

/-- Property. The source's form of the definition, with no mention of a free or properly
discontinuous action: a space `Y` carries a complete hyperbolic structure of finite volume
exactly when there is a discrete torsion-free group `Γ` of orientation-preserving isometries of
`H³` such that the orbit space `H³/Γ` has finite volume and is homeomorphic to `Y`. The volume is
written out: the supremum of the volumes of the measurable sets that are disjoint from their
translates under the elements of `Γ` other than the identity. -/
theorem carriesFiniteVolumeStructure_iff_exists_subgroup :
    CarriesFiniteVolumeStructure Y ↔ ∃ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Γ ≤ orientationPreserving ∧ DiscreteTopology (Γ.comap moebius) ∧
      (∀ g ∈ Γ, IsOfFinOrder g → g = 1) ∧
      (⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B},
        volume B) < ⊤ ∧
      Nonempty (Y ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace) := by
  constructor
  · rintro ⟨S, h1, h2, h3, h4⟩
    exact ⟨S.Γ, h1, h2, h3, h4, ⟨S.homeomorph⟩⟩
  · rintro ⟨Γ, h1, h2, h3, h4, ⟨e⟩⟩
    have hpd := (discreteTopology_comap_moebius_iff h1).1 h2
    exact ⟨⟨Γ, fun g hg p hp => h3 g hg (isOfFinOrder_of_apply_eq_self hpd hg hp), hpd, e⟩,
      h1, h2, h3, h4⟩

/-- Property. The same in terms of matrices: a discrete subgroup `G` of `SL(2, ℂ)` in which only
the matrices `1` and `-1` act on `H³` with a fixed point, and whose orbit space has finite
volume, gives a complete hyperbolic structure of finite volume on every space homeomorphic to
the orbit space of `H³` by its Möbius transformations. -/
theorem carriesFiniteVolumeStructure_of_discreteTopology
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) [DiscreteTopology G]
    (hfree : ∀ g ∈ G, ∀ p : UpperHalfSpace, g • p = p → g = 1 ∨ g = -1)
    (hvol : (⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧
      ∀ g ∈ G.map moebius, g ≠ 1 → Disjoint (g '' B) B}, volume B) < ⊤)
    (e : Y ≃ₜ MulAction.orbitRel.Quotient (G.map moebius) UpperHalfSpace) :
    CarriesFiniteVolumeStructure Y := by
  refine carriesFiniteVolumeStructure_iff.2 ⟨⟨G.map moebius, ?_,
    (discreteTopology_iff_finite_closedBall_inter G).1 inferInstance, e⟩,
    Subgroup.map_le_range _ _, hvol⟩
  rintro _ ⟨g, hg, rfl⟩ p hp
  exact (moebius_eq_one_iff g).2 (hfree g hg p hp)

/-! ### The orientation-preserving isometries -/

/-- Property. The orientation-preserving isometries are a subgroup of index two of the group of
all isometries of hyperbolic 3-space: an isometry is orientation-preserving exactly when its
composite with the reflection `(z, t) ↦ (conj z, t)` is not. -/
theorem mem_orientationPreserving_iff_mul_reflection_notMem
    (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    f ∈ orientationPreserving ↔ f * reflection ∉ orientationPreserving := by
  constructor
  · intro hf h
    refine reflection_notMem_orientationPreserving ?_
    have h2 := mul_mem (inv_mem hf) h
    rwa [inv_mul_cancel_left] at h2
  · intro h
    obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection f
    · exact hA ▸ ⟨A, rfl⟩
    · refine absurd ?_ h
      rw [hA, mul_assoc, Hyperbolic.reflection_mul_reflection, mul_one]
      exact ⟨A, rfl⟩

/-- Non-example. The reflection `(z, t) ↦ (conj z, t)` in a plane and the glide reflection
`(z, t) ↦ (conj z + 1, t)` are isometries of hyperbolic 3-space that are not
orientation-preserving, while every translation `(z, t) ↦ (z + b, t)` is. -/
theorem exists_notMem_orientationPreserving :
    (∃ f : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ p, (f p).z = conj p.z ∧ (f p).t = p.t) ∧
        f ∉ orientationPreserving) ∧
      (∃ f : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ p, (f p).z = conj p.z + 1 ∧ (f p).t = p.t) ∧
        f ∉ orientationPreserving) ∧
      ∀ b : ℂ, ∃ f : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        (∀ p, (f p).z = p.z + b ∧ (f p).t = p.t) ∧ f ∈ orientationPreserving :=
  ⟨⟨reflection, fun _ => ⟨rfl, rfl⟩, reflection_notMem_orientationPreserving⟩,
    ⟨glide, fun _ => ⟨rfl, rfl⟩, glide_notMem_orientationPreserving⟩,
    fun b => ⟨translation b, fun _ => ⟨rfl, rfl⟩, translation_mem_orientationPreserving b⟩⟩

/-- Non-example. Among isometries that reverse orientation the square of an element may commute
with an isometry with which the element does not commute: the square of the glide reflection
`(z, t) ↦ (conj z + 1, t)` is the translation by `2`, which commutes with the translation by
`i`, but the glide reflection does not. -/
theorem glide_sq_mul_translation :
    glide ^ 2 * translation Complex.I = translation Complex.I * glide ^ 2 ∧
      glide * translation Complex.I ≠ translation Complex.I * glide := by
  constructor
  · refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ rfl
    show conj (conj (p.z + Complex.I) + 1) + 1 = conj (conj p.z + 1) + 1 + Complex.I
    simp only [map_add, map_one, Complex.conj_conj]
    ring
  · intro h
    have h1 := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (f (UpperHalfSpace.mk 0 1 one_pos)).z.im) h
    have h2 : (conj ((0 : ℂ) + Complex.I) + 1).im = (conj (0 : ℂ) + 1 + Complex.I).im := h1
    simp at h2
    norm_num at h2

/-! ### Properties -/

/-- Property. A space homeomorphic to a space that carries a complete hyperbolic structure of
finite volume carries one. -/
theorem CarriesFiniteVolumeStructure.of_homeomorph {Z : Type*} [TopologicalSpace Z]
    (h : CarriesFiniteVolumeStructure Y) (e : Y ≃ₜ Z) : CarriesFiniteVolumeStructure Z := by
  obtain ⟨S, h1, h2, h3, h4⟩ := h
  exact ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, e.symm.trans S.homeomorph⟩, h1, h2, h3, h4⟩

/-- Property. The hyperbolic volume of a space that carries a complete hyperbolic structure of
finite volume is finite. -/
theorem CarriesFiniteVolumeStructure.volume_lt_top (h : CarriesFiniteVolumeStructure Y) :
    Hyperbolic.volume Y < ⊤ := by
  obtain ⟨S, -, -, -, h4⟩ := h
  exact lt_of_le_of_lt (volume_le S) h4

/-- Property. A link is hyperbolic exactly when its complement carries a complete hyperbolic
structure of finite volume. -/
theorem _root_.Knot.Link.isHyperbolic_iff_carriesFiniteVolumeStructure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {n : ℕ} (L : Knot.Link I M n) :
    L.IsHyperbolic ↔ CarriesFiniteVolumeStructure ↥L.complement :=
  carriesFiniteVolumeStructure_iff.symm

/-- Property. A link whose complement carries a complete hyperbolic structure of finite volume
is a hyperbolic link. -/
theorem CarriesFiniteVolumeStructure.isHyperbolic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ} {L : Knot.Link I M n}
    (h : CarriesFiniteVolumeStructure ↥L.complement) : L.IsHyperbolic :=
  L.isHyperbolic_iff_carriesFiniteVolumeStructure.2 h

/-- Property. A space that carries a complete hyperbolic structure of finite volume is path
connected, Hausdorff and second countable. -/
theorem CarriesFiniteVolumeStructure.pathConnectedSpace (h : CarriesFiniteVolumeStructure Y) :
    PathConnectedSpace Y ∧ T2Space Y ∧ SecondCountableTopology Y := by
  obtain ⟨S, -⟩ := h
  exact ⟨S.pathConnectedSpace, S.t2Space, S.secondCountableTopology⟩

/-- Property. A space that carries a complete hyperbolic structure of finite volume is not simply
connected: the group of a structure on a simply connected space is trivial, and the volume of
hyperbolic 3-space is infinite. -/
theorem CarriesFiniteVolumeStructure.not_simplyConnectedSpace
    (h : CarriesFiniteVolumeStructure Y) : ¬ SimplyConnectedSpace Y := fun _ => by
  obtain ⟨S, -, -, -, h4⟩ := h
  exact h4.ne (S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace)

/-- Property. Orientation is visible in the group: if a space carries a complete hyperbolic
structure of finite volume, then in the group of each of its complete hyperbolic structures an
element whose square commutes with `b` commutes with `b`. The groups of two structures on one
space are isomorphic, and in a torsion-free group of Möbius transformations a square that
commutes with `b` is the square of an element that commutes with `b`. -/
theorem CarriesFiniteVolumeStructure.mul_comm_of_sq_mul_comm (h : CarriesFiniteVolumeStructure Y)
    (S : CompleteStructure Y) {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ S.Γ)
    (hb : b ∈ S.Γ) (hab : a ^ 2 * b = b * a ^ 2) : a * b = b * a := by
  obtain ⟨S₀, h1, -, h3, -⟩ := h
  obtain ⟨e⟩ := S.nonempty_Γ_mulEquiv S₀
  have h4 : e (⟨a, ha⟩ ^ 2 * ⟨b, hb⟩) = e (⟨b, hb⟩ * ⟨a, ha⟩ ^ 2) :=
    congrArg e (Subtype.ext hab)
  rw [map_mul, map_mul, map_pow] at h4
  have h5 := Hyperbolic.mul_comm_of_sq_mul_comm h1 h3 (e ⟨a, ha⟩).2 (h1 (e ⟨b, hb⟩).2)
    (congrArg Subtype.val h4)
  have h6 : e (⟨a, ha⟩ * ⟨b, hb⟩) = e (⟨b, hb⟩ * ⟨a, ha⟩) := by
    rw [map_mul, map_mul]
    exact Subtype.ext h5
  exact congrArg Subtype.val (e.injective h6)

/-! ### Examples -/

/-- Example. The complement of the Borromean rings in the 3-sphere carries a complete hyperbolic
structure of finite volume: it is the orbit space of the group of the products, with an even
number of factors of each of three colours, of the reflections in the faces of a right-angled
polyhedron with three cusps, and these products are Möbius transformations. -/
theorem carriesFiniteVolumeStructure_complement_borromeanRings :
    CarriesFiniteVolumeStructure ↥Knot.borromeanRings.complement := by
  obtain ⟨S, hΓ, hvol⟩ := Knot.exists_completeStructure_complement_borromeanRings
  exact carriesFiniteVolumeStructure_iff.2
    ⟨S, hΓ ▸ Borromean.group_le_orientationPreserving, hvol⟩

/-- Example. The orbit space of hyperbolic 3-space by the Möbius transformations of the matrices
of `SL(2, ℤ[i])` that are congruent to the identity modulo `2 + i` carries a complete hyperbolic
structure of finite volume. -/
theorem carriesFiniteVolumeStructure_picard :
    CarriesFiniteVolumeStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) := by
  obtain ⟨S, hS, -⟩ := CompleteStructure.exists_Γ_eq Picard.isomGamma
    Picard.eq_one_of_mem_isomGamma_of_fixed Picard.finite_closedBall_inter
  refine carriesFiniteVolumeStructure_iff.2 ⟨S, ?_, ?_⟩
  · rw [hS]
    rintro _ ⟨A, -, rfl⟩
    exact ⟨Picard.toSL A, rfl⟩
  · refine lt_of_le_of_lt (S.volume_le_of_covers Picard.measurableSet_coverSet fun p => ?_)
      Picard.volume_coverSet_lt_top
    rw [hS]
    exact Picard.exists_mem_isomGamma_mem_coverSet p

/-! ### Non-examples -/

/-- Non-example. Hyperbolic 3-space is a complete hyperbolic manifold, the orbit space of the
trivial group, but its volume is infinite. -/
theorem not_carriesFiniteVolumeStructure_upperHalfSpace :
    ¬ CarriesFiniteVolumeStructure UpperHalfSpace := fun h =>
  h.not_simplyConnectedSpace inferInstance

/-- Non-example. A cusp of rank one: the orbit space of hyperbolic 3-space by the group generated
by the translation `(z, t) ↦ (z + 1, t)`, a discrete torsion-free group of Möbius
transformations, has a complete hyperbolic structure, but none of finite volume, since the
groups of all its structures are cyclic. -/
theorem not_carriesFiniteVolumeStructure_zpowers_translation :
    Nonempty (CompleteStructure
        (MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace)) ∧
      ¬ CarriesFiniteVolumeStructure
        (MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace) := by
  obtain ⟨S₀, hS₀, -⟩ := CompleteStructure.exists_Γ_eq (Subgroup.zpowers (translation 1))
    (eq_one_of_mem_zpowers_translation_of_fixed (by simp))
    (finite_zpowers_translation_closedBall_inter (by simp))
  refine ⟨⟨S₀⟩, ?_⟩
  rintro ⟨S, -, -, -, hvol⟩
  obtain ⟨e⟩ := S₀.nonempty_Γ_mulEquiv S
  have h0 : IsCyclic S₀.Γ := by
    rw [hS₀]
    infer_instance
  have : IsCyclic S.Γ := isCyclic_of_surjective e.toMonoidHom e.surjective
  rw [S.volume_eq_top_of_isCyclic] at hvol
  exact lt_irrefl _ hvol

/-- Non-example. The complement of the unknot in the 3-sphere, an open solid torus, carries no
complete hyperbolic structure of finite volume: its fundamental group is cyclic. -/
theorem not_carriesFiniteVolumeStructure_complement_unknot :
    ¬ CarriesFiniteVolumeStructure ↥Knot.unknot.toSphere.complement :=
  fun ⟨S, _, _, _, h4⟩ => h4.ne S.volume_complement_unknot_eq_top

/-- Non-example. The 3-sphere carries no complete hyperbolic structure at all. -/
theorem not_carriesFiniteVolumeStructure_sphere :
    ¬ CarriesFiniteVolumeStructure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  fun ⟨S, _⟩ => volume_sphere.1.false S

/-- Non-example. A point carries no complete hyperbolic structure. -/
theorem not_carriesFiniteVolumeStructure_unit : ¬ CarriesFiniteVolumeStructure Unit :=
  fun ⟨S, _⟩ => CompleteStructure.isEmpty_unit.false S

/-- Non-example. The empty space carries no complete hyperbolic structure. -/
theorem not_carriesFiniteVolumeStructure_of_isEmpty [IsEmpty Y] :
    ¬ CarriesFiniteVolumeStructure Y :=
  fun ⟨S, _⟩ => CompleteStructure.isEmpty_of_isEmpty.false S

end Hyperbolic
