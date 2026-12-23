import Canon.Geometry.Orbifold.Basic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The quotient of a space by a finite group, as an orbifold with one chart

A finite group `G` acts on a space `M`, and `q : M → X` is an open quotient map whose fibres are the
orbits.  When no element of `G` other than `1` fixes all points of a nonempty open set, `M` with the
group `G` is a chart of `X`, and `X` is an orbifold with this single chart.

Examples are the line with the trivial group, and the plane with a cone point of order two, the
quotient of the plane by the half-turn.
-/

open Set Topology TopologicalSpace

universe u w

namespace ComplementaryLemmas.GlobalQuotient

variable {G : Type*} [Group G] {M : Type w} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M] {X : Type u} [TopologicalSpace X] {q : M → X}

variable (G M) in
/-- The action of `G`, by homeomorphisms of the open set of all points. -/
def actionHom : G →* ((⊤ : Opens M) ≃ₜ (⊤ : Opens M)) where
  toFun g := ((Homeomorph.Set.univ M).trans (Homeomorph.smul g)).trans (Homeomorph.Set.univ M).symm
  map_one' := Homeomorph.ext fun x => Subtype.ext (one_smul G (x : M))
  map_mul' g h := Homeomorph.ext fun x => Subtype.ext (mul_smul g h (x : M))

/-- The chart of `X` on the open set of all points of `M`, with the local group `G`. -/
def quotientChart [Finite G] (hq : IsOpenQuotientMap q)
    (horbit : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (hfix : ∀ g : G, g ≠ 1 → interior {x : M | g • x = x} = ∅) :
    OrbifoldChart (continuousGroupoid M) X where
  source := ⊤
  group := (actionHom G M).range
  finite_group := Finite.of_surjective _ (actionHom G M).rangeRestrict_surjective
  group_mem := by
    rintro _ ⟨g, rfl⟩
    exact ⟨(Homeomorph.smul g).toOpenPartialHomeomorph,
      mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  interior_fixedPoints := by
    rintro _ ⟨g, rfl⟩ hne
    have h1 : Subtype.val '' interior {x : (⊤ : Opens M) | actionHom G M g x = x} ⊆
        interior {x : M | g • x = x} := by
      refine interior_maximal ?_ (isOpen_univ.isOpenMap_subtype_val _ isOpen_interior)
      rintro _ ⟨x, hx, rfl⟩
      have h2 : x ∈ {x : (⊤ : Opens M) | actionHom G M g x = x} := interior_subset hx
      exact congrArg Subtype.val h2
    rwa [hfix g fun h => hne (h ▸ map_one _), subset_empty_iff, image_eq_empty] at h1
  proj x := q x
  continuous_proj := hq.continuous.comp continuous_subtype_val
  isOpenMap_proj := hq.isOpenMap.comp isOpen_univ.isOpenMap_subtype_val
  proj_eq_proj_iff x y := by
    rw [horbit]
    constructor
    · rintro ⟨g, h⟩
      exact ⟨actionHom G M g, ⟨g, rfl⟩, Subtype.ext h⟩
    · rintro ⟨_, ⟨g, rfl⟩, h⟩
      exact ⟨g, congrArg Subtype.val h⟩

/-- The identity embedding of a chart in itself. -/
def idHom {P : StructureGroupoid M} (c : OrbifoldChart P X) : c.Hom id c where
  toFun := id
  mem := c.group_mem 1 c.group.one_mem
  hom := MonoidHom.id _
  map_apply _ _ := rfl
  proj_apply _ := rfl

section Atlas

variable [Finite G] [T2Space X] (hq : IsOpenQuotientMap q)
  (horbit : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
  (hfix : ∀ g : G, g ≠ 1 → interior {x : M | g • x = x} = ∅)

/-- The quotient `X` of `M` by `G`, as an orbifold with a single chart. -/
def quotientAtlas : OrbifoldAtlas (continuousGroupoid M) X where
  atlas := {quotientChart hq horbit hfix}
  t2Space := inferInstance
  covers x := by
    obtain ⟨y, rfl⟩ := hq.surjective x
    exact ⟨quotientChart hq horbit hfix, rfl, (⟨y, trivial⟩ : (⊤ : Opens M)), rfl⟩
  compatible := by
    rintro c rfl d rfl x hx
    exact ⟨_, rfl, hx.1, ⟨idHom _⟩, ⟨idHom _⟩⟩

/-- The single chart is a chart of the orbifold. -/
theorem isChart_quotientChart :
    (quotientAtlas hq horbit hfix).IsChart (quotientChart hq horbit hfix) := by
  rintro d rfl x hx
  exact ⟨_, trivial, hx.1, ⟨idHom _⟩, ⟨idHom _⟩⟩

end Atlas

/-- An open quotient map identifies the quotient by the relation of lying in one fibre with its
target. -/
theorem exists_homeomorph_quot {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r : A → A → Prop} {m : A → B} (hm : IsOpenQuotientMap m) (h : ∀ a b, m a = m b ↔ r a b) :
    ∃ e : Quot r ≃ₜ B, ∀ a, e (Quot.mk r a) = m a := by
  have hbij : Function.Bijective (Quot.lift m fun a b hab => (h a b).2 hab) := by
    refine ⟨?_, fun b => ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact Quot.sound ((h a b).1 hab)
    · obtain ⟨a, rfl⟩ := hm.surjective b
      exact ⟨Quot.mk r a, rfl⟩
  refine ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ hm.continuous) fun U hU => ?_, fun a => rfl⟩
  have h1 := hm.isOpenMap _ (hU.preimage continuous_quot_mk)
  convert h1 using 1
  ext b
  constructor
  · rintro ⟨⟨a⟩, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Quot.mk r a, ha, rfl⟩

/-- The fibres of the identity are the orbits of the trivial group. -/
theorem id_eq_id_iff (x y : ℝ) : id x = id y ↔ ∃ g : (⊥ : Subgroup ℤˣ), g • x = y :=
  ⟨fun h => ⟨1, (one_smul _ x).trans h⟩, fun ⟨g, h⟩ => by
    rw [← h, Subsingleton.elim g 1, one_smul]⟩

/-- The chart of the line given by the identity and the trivial group. -/
abbrev lineChart : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
  quotientChart .id id_eq_id_iff fun g hg => absurd (Subsingleton.elim g 1) hg

/-- The line, as an orbifold with a single chart. -/
abbrev lineOrbifold : OrbifoldAtlas (continuousGroupoid ℝ) ℝ :=
  quotientAtlas .id id_eq_id_iff fun g hg => absurd (Subsingleton.elim g 1) hg

/-- The map `(x, y) ↦ (x + iy)²`, the quotient map of the plane by the half-turn. -/
noncomputable def square (z : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm z ^ 2

theorem isOpenQuotientMap_square : IsOpenQuotientMap square :=
  (Complex.isOpenQuotientMap_pow 2).comp
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenQuotientMap

theorem square_eq_square_iff (x y : ℝ × ℝ) : square x = square y ↔ ∃ g : ℤˣ, g • x = y := by
  rw [square, square, sq_eq_sq_iff_eq_or_eq_neg, ← map_neg, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ x⟩
    · exact ⟨-1, by simp [Units.smul_def]⟩
  · rintro ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl (one_smul _ x).symm
    · exact Or.inr (by simp [Units.smul_def])

/-- The half-turn fixes only the origin. -/
theorem interior_fixedPoints_plane (g : ℤˣ) (hg : g ≠ 1) :
    interior {x : ℝ × ℝ | g • x = x} = ∅ := by
  have h : {x : ℝ × ℝ | g • x = x} = {0} := by
    ext x
    rw [(Int.units_eq_one_or g).resolve_left hg]
    simp [Units.smul_def, neg_eq_self]
  rw [h, interior_singleton]

/-- The plane with a cone point of order two at the origin. -/
noncomputable abbrev coneOrbifold : OrbifoldAtlas (continuousGroupoid (ℝ × ℝ)) ℂ :=
  quotientAtlas isOpenQuotientMap_square square_eq_square_iff interior_fixedPoints_plane

end ComplementaryLemmas.GlobalQuotient
