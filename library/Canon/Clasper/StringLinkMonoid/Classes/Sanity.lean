/-
Tests for string links that are vertical near the two faces of a thickened surface, and for their
classes.
-/
import Canon.Clasper.StringLinkMonoid.Classes
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Composition
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.SurfaceIsotopy
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.Shear
import Canon.Lemmas.Clasper.StringLinkClosure
import Canon.Lemmas.Clasper.VerticalStringLinkStack
import Canon.Published3.ProperLink.Isotopy.Sanity

/-!
# Tests for string links that are vertical near the two faces

* `IsVertical`: a string link is vertical exactly when it is the link of a string link in vertical
  position, which is then determined.  In the thickened plane the twist of two strands is
  vertical.  Not vertical are an arc that is bent all the way, though an ambient isotopy carries
  the vertical arc onto it, an arc that leaves its base point next to one of the two faces only,
  and an arc that stays over its base point and does not rise at unit speed.
* `CollaredIsotopic`: the links of two string links in vertical position are collared-isotopic
  exactly when the string links are isotopic.  A string link is collared-isotopic to itself exactly
  when it is vertical, and the relation is symmetric and transitive.  Over a surface, vertical
  string links are collared-isotopic exactly when an ambient isotopy relative to the end points
  carries the one onto the other.  The twist is collared-isotopic to its copy in the lower half of
  the thickened plane, which is another string link, and not to the trivial string link.
* `VerticalClass`: two string links in vertical position have the same class exactly when they are
  isotopic, and over a surface exactly when their links are equivalent.  In the thickened torus the
  strand that runs once around the first circle is not in the class of the vertical strand; in the
  thickened plane the twist is not in the class of the trivial string link.
* `IsClassOf`: every string link, vertical or not, has exactly one class, and string links with a
  common class are isotopic relative to their end points.  Over a surface, a class consists of all
  string links that are equivalent to one of them.  The classes form a monoid in exactly one way so
  that the class of a composition is the product of the classes of its factors, and the unit is the
  class of the trivial string link.
-/

namespace ComparisonTheorems.StringLinkMonoid

open Clasper Set StringLinkClosure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-! ### The strands that trace a string link -/

/-- A string link is traced by at most one string link in vertical position. -/
theorem eq_of_isTracedBy {γ : StringLink I fun i => (x i : S)} {v v' : VerticalStringLink I x}
    (h : IsTracedBy γ v) (h' : IsTracedBy γ v') : v = v' := by
  have key : ∀ i t, v.strand i t = v'.strand i t ∧ v.height i t = v'.height i t := fun i t => by
    rcases le_or_gt t 0 with h0 | h0
    · exact ⟨(v.strand_of_nonpos i h0).trans (v'.strand_of_nonpos i h0).symm,
        (v.height_of_nonpos i h0).trans (v'.height_of_nonpos i h0).symm⟩
    rcases le_or_gt 1 t with h1 | h1
    · exact ⟨(v.strand_of_one_le i h1).trans (v'.strand_of_one_le i h1).symm,
        (v.height_of_one_le i h1).trans (v'.height_of_one_le i h1).symm⟩
    · have ht := h i ⟨t, h0.le, h1.le⟩
      have ht' := h' i ⟨t, h0.le, h1.le⟩
      exact ⟨ht.1.symm.trans ht'.1, ht.2.symm.trans ht'.2⟩
  exact VerticalStringLink.ext (fun i t => (key i t).1) fun i t => (key i t).2

/-- The string link traced by `v` is the link `v.toStringLink` of the library. -/
theorem isTracedBy_iff_eq [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {γ : StringLink I fun i => (x i : S)} {v : VerticalStringLink I x} :
    IsTracedBy γ v ↔ γ = v.toStringLink := by
  constructor
  · intro h
    refine Link.ext (fun i t => Prod.ext (h i t).1 (Subtype.ext ?_)) fun j => j.elim0
    rw [VerticalStringLink.coe_toStringLink_arc_snd, (h i t).2]
  · rintro rfl i t
    exact ⟨rfl, VerticalStringLink.coe_toStringLink_arc_snd v i t⟩

/-- On the torus, an arc is not traced by a strand that is at another height at some time. -/
theorem not_isTracedBy_of_height_ne (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (γ : StringLink ((𝓡 1).prod (𝓡 1)) fun i => (x i : Circle × Circle))
    (v : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x) (t : unitInterval)
    (h : ((γ.arc 0 t).2 : ℝ) ≠ v.height 0 t) : ¬ IsTracedBy γ v := fun h' => h (h' 0 t).2

/-- A string link that is traced by a string link in vertical position is vertical. -/
theorem IsTracedBy.isVertical {γ : StringLink I fun i => (x i : S)} {v : VerticalStringLink I x}
    (h : IsTracedBy γ v) : IsVertical γ := by
  obtain ⟨ε, hε, -, hv⟩ := v.exists_collar
  exact ⟨ε, hε, fun i t ht => Prod.ext ((h i t).1.trans (hv i t ht).1)
    (Subtype.ext ((h i t).2.trans (hv i t ht).2))⟩

/-- A string link is vertical if and only if it is the link of a string link in vertical position,
which is then determined. -/
theorem isVertical_iff_existsUnique [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {γ : StringLink I fun i => (x i : S)} :
    IsVertical γ ↔ ∃! v : VerticalStringLink I x, v.toStringLink = γ := by
  refine ⟨fun ⟨ε, hε, h⟩ => existsUnique_toStringLink_eq γ hε h, ?_⟩
  rintro ⟨v, rfl, -⟩
  exact (isTracedBy_iff_eq.2 rfl).isVertical

/-! ### Families of vertical string links -/

/-- The links of two string links in vertical position are collared-isotopic if and only if the
string links are isotopic. -/
theorem collaredIsotopic_toStringLink_iff [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {v v' : VerticalStringLink I x} :
    CollaredIsotopic v.toStringLink v'.toStringLink ↔ v.Isotopic v' := by
  refine ⟨fun ⟨Γ, hΓ, h, h'⟩ => ⟨Γ, hΓ, eq_of_isTracedBy h (isTracedBy_iff_eq.2 rfl),
    eq_of_isTracedBy h' (isTracedBy_iff_eq.2 rfl)⟩, ?_⟩
  rintro ⟨Γ, hΓ, rfl, rfl⟩
  exact ⟨Γ, hΓ, isTracedBy_iff_eq.2 rfl, isTracedBy_iff_eq.2 rfl⟩

/-- A string link is collared-isotopic to itself if and only if it is vertical. -/
theorem collaredIsotopic_self_iff [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {γ : StringLink I fun i => (x i : S)} : CollaredIsotopic γ γ ↔ IsVertical γ := by
  refine ⟨fun ⟨_, _, h, _⟩ => h.isVertical, fun h => ?_⟩
  obtain ⟨v, rfl, -⟩ := isVertical_iff_existsUnique.1 h
  exact collaredIsotopic_toStringLink_iff.2 (VerticalStringLink.isotopic_equivalence.refl v)

/-- The relation of being collared-isotopic is symmetric. -/
theorem CollaredIsotopic.symm {γ γ' : StringLink I fun i => (x i : S)}
    (h : CollaredIsotopic γ γ') : CollaredIsotopic γ' γ := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := h
  obtain ⟨Δ, hΔ, e0, e1⟩ := VerticalStringLink.isotopic_equivalence.symm ⟨Γ, hΓ, rfl, rfl⟩
  exact ⟨Δ, hΔ, e0 ▸ h1, e1 ▸ h0⟩

/-- The relation of being collared-isotopic is transitive. -/
theorem CollaredIsotopic.trans {γ γ' γ'' : StringLink I fun i => (x i : S)}
    (h : CollaredIsotopic γ γ') (h' : CollaredIsotopic γ' γ'') : CollaredIsotopic γ γ'' := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := h
  obtain ⟨Γ', hΓ', h0', h1'⟩ := h'
  obtain ⟨Δ, hΔ, e0, e1⟩ := VerticalStringLink.isotopic_equivalence.trans ⟨Γ, hΓ, rfl, rfl⟩
    ⟨Γ', hΓ', eq_of_isTracedBy h0' h1, rfl⟩
  exact ⟨Δ, hΔ, e0 ▸ h0, e1 ▸ h1'⟩

/-- Collared-isotopic string links are isotopic relative to their end points. -/
theorem CollaredIsotopic.isotopic [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {γ γ' : StringLink I fun i => (x i : S)} (h : CollaredIsotopic γ γ') :
    Published3.ProperLink.Isotopic γ γ' := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := h
  exact ⟨_, Published3.ProperLink.Sanity.isIsotopy_toStringLink hΓ, (isTracedBy_iff_eq.1 h0).symm,
    (isTracedBy_iff_eq.1 h1).symm⟩

/-! ### The classes of vertical string links -/

/-- The classes of vertical string links are the elements of the monoid
`Clasper.StringLinkClass.monoid`. -/
theorem verticalClass_eq : VerticalClass I x = StringLinkClass I x := rfl

/-- Two string links in vertical position have the same class exactly when they are isotopic. -/
theorem VerticalClass.mk_eq_mk_iff {v v' : VerticalStringLink I x} :
    VerticalClass.mk v = VerticalClass.mk v' ↔ v.Isotopic v' := StringLinkClass.mk_eq_mk_iff

/-- On the torus the strand that turns once around the first circle, and the same strand squeezed
into the lower half, have the same class. -/
theorem mk_rescale_aroundTorus (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    VerticalClass.mk ((VerticalStringLink.aroundTorus x).rescale 0 (1 / 2) le_rfl (by norm_num)
      (by norm_num)) = VerticalClass.mk (VerticalStringLink.aroundTorus x) :=
  VerticalClass.mk_eq_mk_iff.2 (VerticalStringLink.isotopic_rescale _ _ _ _)

/-- On the torus the class of the strand that turns once around the first circle is not the class of
the vertical strand. -/
theorem mk_aroundTorus_ne (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    VerticalClass.mk (VerticalStringLink.aroundTorus x) ≠
      VerticalClass.mk (VerticalStringLink.trivial x) := fun h =>
  VerticalStringLink.not_isotopic_aroundTorus_trivial x (VerticalClass.mk_eq_mk_iff.1 h)

/-- In the plane the class of the full twist of two strands is not the class of the two vertical
strands, although every loop in the plane is homotopic to a constant one. -/
theorem mk_twist_ne :
    VerticalClass.mk twist ≠ VerticalClass.mk (VerticalStringLink.trivial twistPoints) := fun h =>
  not_isotopic_twist_trivial (VerticalClass.mk_eq_mk_iff.1 h)

/-- Without strands there is just one class. -/
theorem verticalClass_eq_of_isEmpty (x : Fin 0 ↪ I.interior S) (a b : VerticalClass I x) :
    a = b := by
  obtain ⟨v, rfl⟩ := Quot.exists_rep a
  obtain ⟨v', rfl⟩ := Quot.exists_rep b
  exact congrArg (Quot.mk _) (VerticalStringLink.ext (fun i => i.elim0) fun i => i.elim0)

/-! ### The class of a string link -/

/-- Equivalent string links have the same classes. -/
theorem IsClassOf.of_equivalent {c : VerticalClass I x} {γ γ' : StringLink I fun i => (x i : S)}
    (h : IsClassOf c γ) (h' : γ.Equivalent γ') : IsClassOf c γ' := by
  obtain ⟨v, η, hv, hη, he⟩ := h
  exact ⟨v, η, hv, hη, h'.symm.trans he⟩

/-- Collared-isotopic string links have a class in common. -/
theorem CollaredIsotopic.exists_isClassOf {γ γ' : StringLink I fun i => (x i : S)}
    (h : CollaredIsotopic γ γ') : ∃ c : VerticalClass I x, IsClassOf c γ ∧ IsClassOf c γ' := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := h
  exact ⟨VerticalClass.mk (Γ 0), ⟨_, _, rfl, h0, .refl _⟩, _, _,
    VerticalClass.mk_eq_mk_iff.2 (VerticalStringLink.isotopic_equivalence.symm ⟨Γ, hΓ, rfl, rfl⟩),
    h1, .refl _⟩

section Smooth

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- The class `c` is the class of `γ` exactly when `γ` is equivalent to the link of a string link in
vertical position whose class is `c`. -/
theorem isClassOf_iff {c : VerticalClass I x} {γ : StringLink I fun i => (x i : S)} :
    IsClassOf c γ ↔ ∃ v : VerticalStringLink I x,
      VerticalClass.mk v = c ∧ γ.Equivalent v.toStringLink := by
  constructor
  · rintro ⟨v, η, hv, hη, he⟩
    exact ⟨v, hv, isTracedBy_iff_eq.1 hη ▸ he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨v, _, hv, isTracedBy_iff_eq.2 rfl, he⟩

/-- The class of a string link in vertical position is the class of its link. -/
theorem isClassOf_mk (v : VerticalStringLink I x) :
    IsClassOf (VerticalClass.mk v) v.toStringLink := isClassOf_iff.2 ⟨v, rfl, .refl _⟩

/-- Every string link, vertical or not, has exactly one class. -/
theorem existsUnique_isClassOf (γ : StringLink I fun i => (x i : S)) :
    ∃! c : VerticalClass I x, IsClassOf c γ := by
  obtain ⟨v, hv⟩ := exists_equivalent_toStringLink γ
  refine ⟨VerticalClass.mk v, isClassOf_iff.2 ⟨v, rfl, hv⟩, fun c hc => ?_⟩
  obtain ⟨v', rfl, hv'⟩ := isClassOf_iff.1 hc
  exact VerticalClass.mk_eq_mk_iff.2 (isotopic_of_isotopic_toStringLink
    (Published3.ProperLink.isotopic_of_equivalent (hv'.symm.trans hv)))

/-- Every class is the class of a vertical string link. -/
theorem exists_isClassOf (c : VerticalClass I x) :
    ∃ γ : StringLink I fun i => (x i : S), IsVertical γ ∧ IsClassOf c γ := by
  obtain ⟨v, rfl⟩ := Quot.exists_rep c
  exact ⟨_, (isTracedBy_iff_eq.2 rfl).isVertical, isClassOf_mk v⟩

/-- String links with a common class are isotopic relative to their end points. -/
theorem IsClassOf.isotopic {c : VerticalClass I x} {γ γ' : StringLink I fun i => (x i : S)}
    (h : IsClassOf c γ) (h' : IsClassOf c γ') : Published3.ProperLink.Isotopic γ γ' := by
  obtain ⟨v, rfl, hv⟩ := isClassOf_iff.1 h
  obtain ⟨v', h1, hv'⟩ := isClassOf_iff.1 h'
  exact (Published3.ProperLink.isotopic_of_equivalent hv).trans
    ((collaredIsotopic_toStringLink_iff.2 (VerticalClass.mk_eq_mk_iff.1 h1.symm)).isotopic.trans
      (Published3.ProperLink.isotopic_of_equivalent hv'.symm))

/-- Any two string links are equivalent to two string links that have a composition. -/
theorem exists_isComposition (γ γ' : StringLink I fun i => (x i : S)) :
    ∃ η η' δ : StringLink I fun i => (x i : S),
      γ.Equivalent η ∧ γ'.Equivalent η' ∧ IsComposition η η' δ := by
  obtain ⟨v, hv⟩ := exists_equivalent_toStringLink γ
  obtain ⟨v', hv'⟩ := exists_equivalent_toStringLink γ'
  exact ⟨_, _, _, hv, hv', VerticalStringLink.isStacking_toStringLink_stack v v'⟩

/-- The classes form a monoid in exactly one way such that the class of a composition of two string
links is the product of their classes.  Its unit is the class of the trivial string link. -/
theorem existsUnique_monoid_isClassOf : ∃! _ : Monoid (VerticalClass I x),
    (∀ γ : StringLink I fun i => (x i : S), γ.IsTrivial → IsClassOf 1 γ) ∧
      ∀ (c c' : VerticalClass I x) (γ γ' δ : StringLink I fun i => (x i : S)), IsClassOf c γ →
        IsClassOf c' γ' → IsComposition γ γ' δ → IsClassOf (c * c') δ := by
  have key : ∀ (c c' : VerticalClass I x) (γ γ' δ : StringLink I fun i => (x i : S)),
      IsClassOf c γ → IsClassOf c' γ' → IsComposition γ γ' δ →
        IsClassOf (StringLinkClass.monoid.mul c c') δ := by
    intro c c' γ γ' δ hc hc' h
    obtain ⟨v, v', hv, hv', hδ⟩ := exists_equivalent_toStringLink_stack h
    obtain rfl := (existsUnique_isClassOf γ).unique hc (isClassOf_iff.2 ⟨v, rfl, hv⟩)
    obtain rfl := (existsUnique_isClassOf γ').unique hc' (isClassOf_iff.2 ⟨v', rfl, hv'⟩)
    exact isClassOf_iff.2 ⟨_, rfl, hδ⟩
  refine ⟨StringLinkClass.monoid, ⟨fun γ h => isClassOf_iff.2 ⟨_, rfl,
    Link.equivalent_of_range_arc_eq fun i =>
      (VerticalStringLink.isTrivial_toStringLink_trivial x i).trans (h i).symm⟩, key⟩, ?_⟩
  rintro m ⟨-, hm⟩
  refine Monoid.ext (funext fun c => funext fun c' => ?_)
  obtain ⟨γ, -, hγ⟩ := exists_isClassOf c
  obtain ⟨γ', -, hγ'⟩ := exists_isClassOf c'
  obtain ⟨η, η', δ, h, h', hδ⟩ := exists_isComposition γ γ'
  exact (existsUnique_isClassOf δ).unique
    (hm c c' η η' δ (hγ.of_equivalent h) (hγ'.of_equivalent h') hδ)
    (key c c' η η' δ (hγ.of_equivalent h) (hγ'.of_equivalent h') hδ)

end Smooth

/-! ### Surfaces -/

section Surface

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
  {γ γ' : StringLink I fun i => (x i : S)}

/-- Over a surface, two vertical string links are collared-isotopic exactly when they are
equivalent: an ambient isotopy relative to the end points carries the one onto the other. -/
theorem collaredIsotopic_iff_equivalent (hE : Module.finrank ℝ E = 2) (h : IsVertical γ)
    (h' : IsVertical γ') : CollaredIsotopic γ γ' ↔ γ.Equivalent γ' := by
  obtain ⟨v, rfl, -⟩ := isVertical_iff_existsUnique.1 h
  obtain ⟨v', rfl, -⟩ := isVertical_iff_existsUnique.1 h'
  exact collaredIsotopic_toStringLink_iff.trans (isotopic_iff_equivalent_toStringLink hE)

/-- Over a surface, two string links in vertical position have the same class exactly when their
links are equivalent. -/
theorem VerticalClass.mk_eq_mk_iff_equivalent (hE : Module.finrank ℝ E = 2)
    {v v' : VerticalStringLink I x} :
    VerticalClass.mk v = VerticalClass.mk v' ↔ v.toStringLink.Equivalent v'.toStringLink :=
  VerticalClass.mk_eq_mk_iff.trans (isotopic_iff_equivalent_toStringLink hE)

/-- Over a surface, a class consists of all string links that are equivalent to one of them. -/
theorem IsClassOf.isClassOf_iff_equivalent (hE : Module.finrank ℝ E = 2) {c : VerticalClass I x}
    (h : IsClassOf c γ) : IsClassOf c γ' ↔ γ.Equivalent γ' := by
  refine ⟨fun h' => ?_, h.of_equivalent⟩
  obtain ⟨v, rfl, hv⟩ := isClassOf_iff.1 h
  obtain ⟨v', hc, hv'⟩ := isClassOf_iff.1 h'
  exact hv.trans (((VerticalClass.mk_eq_mk_iff_equivalent hE).1 hc.symm).trans hv'.symm)

end Surface

/-! ### Examples of classes -/

/-- On the torus the class of the strand that turns once around the first circle is not the class of
the vertical strand. -/
theorem not_isClassOf_aroundTorus (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    ¬ IsClassOf (VerticalClass.mk (VerticalStringLink.aroundTorus x))
      (VerticalStringLink.trivial x).toStringLink := fun h =>
  mk_aroundTorus_ne x ((existsUnique_isClassOf _).unique h (isClassOf_mk _))

/-- In the plane the class of the full twist of two strands is not the class of the two vertical
strands. -/
theorem not_isClassOf_twist : ¬ IsClassOf (VerticalClass.mk twist)
    (VerticalStringLink.trivial twistPoints).toStringLink := fun h =>
  mk_twist_ne ((existsUnique_isClassOf _).unique h (isClassOf_mk _))

/-- In the thickened plane the class of the vertical arc over a point is the class also of the arc
`t ↦ (x + t (1 - t), t)`, which is not vertical near the two faces. -/
theorem isClassOf_of_arc_eq (x : Fin 1 ↪ 𝓘(ℝ, ℂ).interior ℂ)
    (γ : StringLink 𝓘(ℝ, ℂ) fun i => (x i : ℂ))
    (h : ∀ i t, γ.arc i t = ((x i : ℂ) + ((t : ℝ) * (1 - (t : ℝ)) : ℝ), t)) :
    IsClassOf (VerticalClass.mk (VerticalStringLink.trivial x)) γ := by
  refine isClassOf_iff.2 ⟨_, rfl, equivalent_of_shearMap (-1 : ℂ) fun i t => ?_⟩
  rw [VerticalStringLink.toStringLink_trivial_arc, h]
  simp [shearMap]

/-- There is a string link in the thickened plane with the arc `t ↦ (x + t (1 - t), t)`. -/
theorem exists_arc_eq (x : Fin 1 ↪ 𝓘(ℝ, ℂ).interior ℂ) :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) fun i => (x i : ℂ),
      ∀ i t, γ.arc i t = ((x i : ℂ) + ((t : ℝ) * (1 - (t : ℝ)) : ℝ), t) := by
  have hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℂ) ∞
      fun t : unitInterval => ((x 0 : ℂ) + ((t : ℝ) * (1 - (t : ℝ)) : ℝ)) :=
    contMDiff_const.add (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_bump)
  obtain ⟨γ, hγ⟩ := exists_stringLink_of_loop _ hp (y := (x 0 : ℂ)) (by simp) (by simp)
  obtain ⟨γ', hγ'⟩ := exists_link_arc_eq (P' := fun e : Fin 1 × Bool => ((x e.1 : ℂ),
    if e.2 then (1 : unitInterval) else 0)) (funext fun e => by rw [Subsingleton.elim e.1 0]) γ
  exact ⟨γ', fun i t => by rw [hγ', hγ, Subsingleton.elim i 0]⟩

/-! ### Arcs in the thickened plane -/

/-- A curve in the thickened plane whose height increases from `0` to `1`, and which begins and ends
over the origin, is the arc of a string link. -/
theorem exists_stringLink_of_curve {q : ℝ → ℂ} {u : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hu : ContDiff ℝ ∞ u) (q0 : q 0 = 0) (q1 : q 1 = 0) (u0 : u 0 = 0) (u1 : u 1 = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv u t) :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ),
      ∀ t : unitInterval, (γ.arc 0 t).1 = q t ∧ ((γ.arc 0 t).2 : ℝ) = u t := by
  have hm : StrictMonoOn u (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hu.continuous.continuousOn fun t ht =>
      hd t (interior_subset ht)
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨u0.ge.trans (hm.monotoneOn z ht ht.1), (hm.monotoneOn ht o ht.2).trans u1.le⟩
  have hP : (fun e : Fin 1 × Bool =>
      (q ((if e.2 then (1 : unitInterval) else 0 : unitInterval) : ℝ), projIcc (0 : ℝ) 1 zero_le_one
        (u ((if e.2 then (1 : unitInterval) else 0 : unitInterval) : ℝ)))) =
      fun e : Fin 1 × Bool => ((0 : ℂ), if e.2 then (1 : unitInterval) else 0) := by
    funext e
    obtain ⟨i, b⟩ := e
    cases b
    · simp [q0, u0]
    · simp [q1, u1]
  obtain ⟨γ, hγ⟩ := exists_link_arc_eq hP (ofCurves (fun _ : Fin 1 => q) (fun _ => u) (fun _ => hq)
    (fun _ => hu) (fun _ => hmem) (fun _ t ht => .inr (hd t ht).ne')
    (fun i j t ht t' ht' _ h => ⟨Subsingleton.elim i j, hm.injOn ht ht' h⟩)
    (fun _ t ht => ⟨fun h => h.imp (fun h => hm.injOn ht z (h.trans u0.symm))
      fun h => hm.injOn ht o (h.trans u1.symm), by rintro (rfl | rfl) <;> simp [u0, u1]⟩)
    (fun _ => (hd 0 z).ne') fun _ => (hd 1 o).ne')
  refine ⟨γ, fun t => ?_⟩
  rw [hγ 0 t]
  exact ⟨rfl, coe_projIcc_of_mem (hmem t t.2)⟩

/-- The arc of a vertical string link over the origin is vertical at the parameters `δ` and `1 - δ`,
for some `δ` between `0` and `1 / 4`. -/
theorem exists_arc_eq_of_isVertical {γ : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ)}
    (h : IsVertical γ) : ∃ δ ∈ Ioc (0 : ℝ) (1 / 4),
      ∀ t : unitInterval, (t : ℝ) = δ ∨ (t : ℝ) = 1 - δ → γ.arc 0 t = (0, t) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨min ε (1 / 4), ⟨lt_min hε (by norm_num), min_le_right _ _⟩, fun t ht => h 0 t ?_⟩
  rcases ht with ht | ht
  · exact .inl (ht.trans_le (min_le_left _ _))
  · exact .inr (by linarith [min_le_left ε (1 / 4)])

/-- Example.  An ambient isotopy can carry a vertical string link onto one that is not vertical: it
bends the vertical arc over the origin into the arc `t ↦ (t (1 - t), t)`. -/
theorem exists_equivalent_isVertical_not_isVertical :
    ∃ γ γ' : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ),
      γ.Equivalent γ' ∧ IsVertical γ ∧ ¬ IsVertical γ' := by
  obtain ⟨γ, h⟩ := exists_stringLink_of_curve (q := fun _ => 0) contDiff_const contDiff_id rfl rfl
    rfl rfl fun t _ => by simp
  obtain ⟨γ', h'⟩ := exists_stringLink_of_curve (q := fun t => (t * (1 - t) : ℝ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))) contDiff_id
    (by simp) (by simp) rfl rfl fun t _ => by simp
  refine ⟨γ, γ', equivalent_of_shearMap (1 : ℂ) fun i t => ?_, ⟨1, one_pos, fun i t _ => ?_⟩,
    fun hv => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Prod.ext ?_ (Subtype.ext ((h' t).2.trans (h t).2.symm))
    rw [(h' t).1, shearMap, (h t).1, show ((γ.arc 0 t).2 : ℝ) = t from (h t).2]
    simp
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Prod.ext (h t).1 (Subtype.ext (h t).2)
  · obtain ⟨δ, ⟨h0, h1⟩, hδ⟩ := exists_arc_eq_of_isVertical hv
    have h2 := congrArg Prod.fst (hδ ⟨δ, h0.le, by linarith⟩ (.inl rfl))
    rw [(h' _).1] at h2
    have h3 : δ * (1 - δ) = 0 := Complex.ofReal_eq_zero.1 h2
    exact (mul_pos h0 (by linarith)).ne' h3

/-- Example (the upper face).  An arc that runs over the origin up to the height `1 / 2`, and is not
over the origin right below the upper face, is not vertical. -/
theorem exists_eq_of_le_half_not_isVertical :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ),
      (∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → γ.arc 0 t = (0, t)) ∧ ¬ IsVertical γ := by
  obtain ⟨γ, h⟩ := exists_stringLink_of_curve
    (q := fun t => (Real.smoothTransition (2 * t - 1) * (1 - t) : ℝ))
    (Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id)))
    contDiff_id (by simp [Real.smoothTransition.zero_of_nonpos]) (by simp) rfl rfl
    fun t _ => by simp
  refine ⟨γ, fun t ht => Prod.ext ?_ (Subtype.ext (h t).2), fun hv => ?_⟩
  · rw [(h t).1, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · obtain ⟨δ, ⟨h0, h1⟩, hδ⟩ := exists_arc_eq_of_isVertical hv
    have h2 := congrArg Prod.fst (hδ ⟨1 - δ, by linarith, by linarith⟩ (.inr rfl))
    rw [(h _).1] at h2
    have h3 : Real.smoothTransition (2 * (1 - δ) - 1) * (1 - (1 - δ)) = 0 :=
      Complex.ofReal_eq_zero.1 h2
    exact (mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) (by linarith)).ne' h3

/-- Example (the lower face).  An arc that runs over the origin from the height `1 / 2` on, and is
not over the origin right above the lower face, is not vertical. -/
theorem exists_eq_of_half_le_not_isVertical :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ),
      (∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) → γ.arc 0 t = (0, t)) ∧ ¬ IsVertical γ := by
  obtain ⟨γ, h⟩ := exists_stringLink_of_curve
    (q := fun t => (Real.smoothTransition (1 - 2 * t) * t : ℝ))
    (Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul contDiff_id))
    contDiff_id (by simp) (by simp [Real.smoothTransition.zero_of_nonpos]) rfl rfl
    fun t _ => by simp
  refine ⟨γ, fun t ht => Prod.ext ?_ (Subtype.ext (h t).2), fun hv => ?_⟩
  · rw [(h t).1, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · obtain ⟨δ, ⟨h0, h1⟩, hδ⟩ := exists_arc_eq_of_isVertical hv
    have h2 := congrArg Prod.fst (hδ ⟨δ, h0.le, by linarith⟩ (.inl rfl))
    rw [(h _).1] at h2
    have h3 : Real.smoothTransition (1 - 2 * δ) * δ = 0 := Complex.ofReal_eq_zero.1 h2
    exact (mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) h0).ne' h3

/-- Example (the speed).  An arc that stays over the origin all the time is not vertical if it does
not rise at unit speed near the faces. -/
theorem exists_fst_eq_not_isVertical :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => (0 : ℂ),
      (∀ t, (γ.arc 0 t).1 = 0) ∧ ¬ IsVertical γ := by
  obtain ⟨γ, h⟩ := exists_stringLink_of_curve (q := fun _ => 0) (u := fun t => (t + t ^ 2) / 2)
    contDiff_const ((contDiff_id.add (contDiff_id.pow 2)).div_const 2) rfl rfl (by simp)
    (by norm_num) fun t ht => by
      have : HasDerivAt (fun t : ℝ => (t + t ^ 2) / 2) ((1 + 2 * t) / 2) t := by
        simpa using ((hasDerivAt_id' t).add (hasDerivAt_pow 2 t)).div_const 2
      rw [this.deriv]
      linarith [ht.1]
  refine ⟨γ, fun t => (h t).1, fun hv => ?_⟩
  obtain ⟨δ, ⟨h0, h1⟩, hδ⟩ := exists_arc_eq_of_isVertical hv
  have h2 := congrArg (fun p => ((p.2 : unitInterval) : ℝ)) (hδ ⟨δ, h0.le, by linarith⟩ (.inl rfl))
  simp only [(h _).2] at h2
  nlinarith

/-- Example.  The arc of the last example is not collared-isotopic to itself, although its image is
the vertical arc: only vertical string links are compared. -/
theorem exists_fst_eq_not_collaredIsotopic_self :
    ∃ (x : Fin 1 ↪ 𝓘(ℝ, ℂ).interior ℂ) (γ : StringLink 𝓘(ℝ, ℂ) fun i => (x i : ℂ)),
      (∀ t, (γ.arc 0 t).1 = x 0) ∧ ¬ CollaredIsotopic γ γ := by
  obtain ⟨γ, h, hv⟩ := exists_fst_eq_not_isVertical
  exact ⟨⟨fun _ => ⟨0, BoundarylessManifold.isInteriorPoint⟩, fun _ _ _ => Subsingleton.elim _ _⟩, γ,
    h, fun hc => hv (collaredIsotopic_self_iff.1 hc)⟩

/-! ### The twist -/

/-- Halfway up, the second strand of the twist is not over its base point. -/
theorem twist_strand_half_ne : twist.strand 1 (1 / 2) ≠ twistPoints 1 := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  rw [twist_strand_one, TorusStrand.ramp_half, twistPoints_one, twistLoop,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h0
  have h1 : Real.log (1 + 1 / 2 * -1) = Real.log (3 / 2) := h0
  have h2 := Real.log_injOn_pos (by norm_num) (by norm_num) h1
  norm_num at h2

/-- Example.  The twist, a string link with two strands in the thickened plane whose second strand
runs once around the first, is vertical. -/
theorem isVertical_twist : IsVertical twist.toStringLink := (isTracedBy_iff_eq.2 rfl).isVertical

/-- Example.  The twist, run through in the lower half of the thickened plane, is another string
link, and it is collared-isotopic to the twist. -/
theorem exists_ne_collaredIsotopic :
    ∃ γ γ' : StringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        fun i => (twistPoints i : EuclideanSpace ℝ (Fin 2)), γ ≠ γ' ∧ CollaredIsotopic γ γ' := by
  refine ⟨(twist.rescale 0 (1 / 2) le_rfl one_half_pos (by norm_num)).toStringLink,
    twist.toStringLink, fun h => twist_strand_half_ne ?_, collaredIsotopic_toStringLink_iff.2
      (VerticalStringLink.isotopic_rescale twist _ _ _)⟩
  have h1 := congrArg (fun γ => (Link.arc γ 1 ⟨1 / 2, by norm_num, by norm_num⟩).1) h
  refine h1.symm.trans ?_
  show twist.strand 1 ((1 / 2 - 0) / (1 / 2)) = _
  exact twist.strand_of_one_le 1 (by norm_num)

/-- Example.  The twist and the trivial string link are vertical, and they are not
collared-isotopic. -/
theorem exists_isVertical_not_collaredIsotopic :
    ∃ γ γ' : StringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        fun i => (twistPoints i : EuclideanSpace ℝ (Fin 2)),
      IsVertical γ ∧ IsVertical γ' ∧ ¬ CollaredIsotopic γ γ' :=
  ⟨twist.toStringLink, (VerticalStringLink.trivial twistPoints).toStringLink,
    (isTracedBy_iff_eq.2 rfl).isVertical, (isTracedBy_iff_eq.2 rfl).isVertical, fun h =>
      not_isotopic_twist_trivial (collaredIsotopic_toStringLink_iff.1 h)⟩

end ComparisonTheorems.StringLinkMonoid
