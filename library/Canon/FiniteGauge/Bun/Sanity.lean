/-
Tests for the groupoid of principal bundles over a space.
-/
import Canon.FiniteGauge.Bun
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Lemmas.FiniteGauge.ActionGroupoid

/-!
# Tests for `FiniteGauge.Bun`

* The objects of `Bun F X` are the principal `F`-bundles over `X` and its morphisms are the maps
  of bundles over `X`; they compose as maps, the identity is the identity map, and the inverse of
  a morphism is the inverse map.  Every morphism is a homeomorphism of total spaces.
* Examples: left translation by the generator on the trivial bundle over the circle with the
  group of two elements is an automorphism other than the identity, of order two; a bundle over
  a connected base has as many automorphisms as the group has elements commuting with its
  holonomy, and the trivial bundle over the circle with the group of two elements has two.
  Over a finite discrete base the trivial bundle has `|F| ^ |X|` automorphisms, a left
  translation over every point.
* The groupoid is not connected in general: the trivial bundle over the circle `ℝ/ℤ` and its
  connected double cover are not joined by a morphism, and over the circle there are exactly two
  isomorphism classes of bundles with the group of two elements.  Over a point there is one.
* Non-examples: exchanging the two points of a two-point base, and right translation by an
  element that is not central, are not morphisms.
* Over a connected manifold, the groupoid is equivalent to the action groupoid of the
  homomorphisms from the fundamental group to `F` under conjugation.
-/

namespace FiniteGauge

universe u v

open CategoryTheory MulOpposite _root_.FiniteGauge.PrincipalBundleB

section General

variable {F : Type v} [Group F] {X : Type u} [TopologicalSpace X]

/-- The principal bundle that an object of `Bun F X` is. -/
abbrev Bun.bundle (P : Bun F X) : PrincipalBundleB F X :=
  P

/-- A principal bundle, as an object of `Bun F X`. -/
abbrev Bun.of (P : PrincipalBundleB F X) : Bun F X :=
  P

/-- The map of total spaces that a morphism of `Bun F X` is. -/
abbrev Bun.map {P Q : Bun F X} (f : P ⟶ Q) :
    (Bun.bundle P).TotalSpace → (Bun.bundle Q).TotalSpace :=
  Hom.toFun f

variable {P Q R : Bun F X}

/-- The objects of `Bun F X` are the principal `F`-bundles over `X`. -/
theorem coe_bun : (Bun F X).α = PrincipalBundleB F X :=
  rfl

/-- The morphisms of `Bun F X` are the maps of bundles over `X`. -/
theorem bun_hom (P Q : Bun F X) : (P ⟶ Q) = PrincipalBundleB.Hom (Bun.bundle P) (Bun.bundle Q) :=
  rfl

/-- The identity of a bundle in `Bun F X` is the identity map of its total space. -/
theorem bun_id_toFun (P : Bun F X) : Bun.map (𝟙 P) = id :=
  rfl

/-- Morphisms of `Bun F X` compose as maps, the first applied first. -/
theorem bun_comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) :
    Bun.map (f ≫ g) = Bun.map g ∘ Bun.map f :=
  rfl

/-- The inverse of a morphism of `Bun F X` is a left inverse map. -/
theorem bun_inv_toFun_apply (f : P ⟶ Q) (p : (Bun.bundle P).TotalSpace) :
    Bun.map (Groupoid.inv f) (Bun.map f p) = p := by
  have h : Bun.map (f ≫ Groupoid.inv f) p = Bun.map (𝟙 P) p := by
    rw [Groupoid.comp_inv]
  exact h

/-- The inverse of a morphism of `Bun F X` is a right inverse map. -/
theorem bun_toFun_inv_apply (f : P ⟶ Q) (q : (Bun.bundle Q).TotalSpace) :
    Bun.map f (Bun.map (Groupoid.inv f) q) = q := by
  have h : Bun.map (Groupoid.inv f ≫ f) q = Bun.map (𝟙 Q) q := by
    rw [Groupoid.inv_comp]
  exact h

/-- Every morphism of `Bun F X` is a homeomorphism of total spaces which commutes with the group
and covers the identity of the base. -/
theorem bun_hom_isHomeomorph (f : P ⟶ Q) :
    IsHomeomorph (Bun.map f) ∧
      (∀ (g : Fᵐᵒᵖ) (p : (Bun.bundle P).TotalSpace), Bun.map f (g • p) = g • Bun.map f p) ∧
      ∀ p : (Bun.bundle P).TotalSpace, (Bun.bundle Q).proj (Bun.map f p) = (Bun.bundle P).proj p :=
  ⟨hom_isHomeomorph (P := Bun.bundle P) (Q := Bun.bundle Q) f, Hom.map_smul' f, Hom.proj_toFun f⟩

/-- Two bundles are isomorphic in `Bun F X` exactly when there is a morphism between them. -/
theorem bun_isIsomorphic_iff (P Q : Bun F X) : IsIsomorphic P Q ↔ Nonempty (P ⟶ Q) :=
  ⟨fun ⟨e⟩ => ⟨e.hom⟩, fun ⟨f⟩ => ⟨(Groupoid.isoEquivHom P Q).symm f⟩⟩

end General

section Examples

/-- The source's example: on the trivial bundle over the circle with the group of two elements,
left translation by the generator is an automorphism other than the identity, and its square is
the identity. -/
theorem exists_bun_aut_ne_id :
    ∃ (P : Bun (Multiplicative (ZMod 2)) Circle) (f : P ⟶ P), f ≠ 𝟙 P ∧ f ≫ f = 𝟙 P := by
  refine ⟨PrincipalBundleB.trivial (Multiplicative (ZMod 2)) Circle,
    trivialLeftMul (Multiplicative.ofAdd (1 : ZMod 2)), fun h => ?_, ?_⟩
  · have h1 := congrArg (fun f : PrincipalBundleB.trivial (Multiplicative (ZMod 2)) Circle ⟶
        PrincipalBundleB.trivial (Multiplicative (ZMod 2)) Circle =>
        (show Circle × Multiplicative (ZMod 2) from
          Hom.toFun f ((1, 1) : Circle × Multiplicative (ZMod 2))).2) h
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) * 1 = (1 : Multiplicative (ZMod 2)) := h1
    rw [mul_one] at h2
    exact absurd (Multiplicative.ofAdd.injective h2) (by decide)
  · apply Hom.ext
    funext p
    refine Prod.ext rfl ?_
    change Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd (1 : ZMod 2) *
      (show Circle × Multiplicative (ZMod 2) from p).2) = _
    rw [← mul_assoc, ← ofAdd_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, ofAdd_zero, one_mul]
    rfl

/-- Over a connected base, a morphism of `Bun F X` is determined by its value at one point. -/
theorem bun_hom_eq_of_apply_eq {F : Type v} [Group F] {X : Type u} [TopologicalSpace X]
    [PreconnectedSpace X] {P Q : Bun F X} (f g : P ⟶ Q) (p : (Bun.bundle P).TotalSpace)
    (h : Bun.map f p = Bun.map g p) : f = g :=
  hom_eq_of_apply_eq (P := (Bun.bundle P)) (Q := (Bun.bundle Q)) f g p h

/-- The automorphisms of the trivial bundle over a connected, non-empty base are the left
translations: there are as many as elements of the group. -/
theorem card_bun_aut_trivial (F : Type v) [Group F] (X : Type u) [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] :
    Nat.card (Bun.of (PrincipalBundleB.trivial F X) ⟶ Bun.of (PrincipalBundleB.trivial F X)) =
      Nat.card F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine Nat.card_congr (Equiv.ofBijective
    (fun f : PrincipalBundleB.trivial F X ⟶ PrincipalBundleB.trivial F X =>
      (show X × F from Hom.toFun f ((x, 1) : X × F)).2) ⟨fun f g h => ?_, fun γ => ?_⟩)
  · refine hom_eq_of_apply_eq f g ((x, 1) : X × F) (Prod.ext ?_ h)
    exact (Hom.proj_toFun f ((x, 1) : X × F)).trans (Hom.proj_toFun g ((x, 1) : X × F)).symm
  · exact ⟨trivialLeftMul γ, mul_one γ⟩

/-- Over a finite discrete base the automorphisms of the trivial bundle are the families of left
translations, one for every point of the base: there are `|F| ^ |X|` of them.  In particular
none of them moves a point of the base. -/
theorem card_bun_aut_trivial_of_discreteTopology (F : Type v) [Group F] (X : Type u)
    [TopologicalSpace X] [DiscreteTopology X] [Finite X] :
    Nat.card (Bun.of (PrincipalBundleB.trivial F X) ⟶ Bun.of (PrincipalBundleB.trivial F X)) =
      Nat.card F ^ Nat.card X := by
  rw [← Nat.card_fun]
  refine Nat.card_congr (Equiv.ofBijective
    (fun (f : PrincipalBundleB.trivial F X ⟶ PrincipalBundleB.trivial F X) (x : X) =>
      (show X × F from Hom.toFun f ((x, 1) : X × F)).2) ⟨fun f g h => ?_, fun φ => ?_⟩)
  · refine Hom.ext (funext fun p => ?_)
    obtain ⟨x, a⟩ : X × F := p
    have hx : Hom.toFun f ((x, 1) : X × F) = Hom.toFun g ((x, 1) : X × F) :=
      Prod.ext ((Hom.proj_toFun f ((x, 1) : X × F)).trans
        (Hom.proj_toFun g ((x, 1) : X × F)).symm) (congrFun h x)
    have ha : ((x, a) : X × F) = (op a • (show (PrincipalBundleB.trivial F X).TotalSpace from
        ((x, 1) : X × F)) : (PrincipalBundleB.trivial F X).TotalSpace) :=
      Prod.ext rfl (one_mul a).symm
    rw [ha, Hom.map_smul' f, Hom.map_smul' g, hx]
  · let _ : TopologicalSpace F := ⊥
    have : DiscreteTopology F := ⟨rfl⟩
    exact ⟨⟨fun p : X × F => ((p.1, φ p.1 * p.2) : X × F),
      continuous_of_discreteTopology (α := X × F) (β := X × F),
      fun a (p : X × F) => Prod.ext rfl (mul_assoc (φ p.1) p.2 a.unop).symm, fun _ => rfl⟩,
      funext fun x => mul_one (φ x)⟩

/-- The trivial bundle over the circle with the group of two elements has exactly two
automorphisms. -/
theorem exists_bun_card_aut_eq_two :
    ∃ P : Bun (Multiplicative (ZMod 2)) Circle, Nat.card (P ⟶ P) = 2 := by
  refine ⟨PrincipalBundleB.trivial (Multiplicative (ZMod 2)) Circle, ?_⟩
  exact (card_bun_aut_trivial (Multiplicative (ZMod 2)) Circle).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

/-- Over a connected, locally path-connected base, the automorphisms of a bundle in `Bun F X`
are as many as the elements of `F` that commute with its holonomy. -/
theorem card_bun_aut_eq_card_centralizer {F : Type v} [Group F] {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] (P : Bun F X)
    {x : X} (e : (Bun.bundle P).proj ⁻¹' {x}) :
    Nat.card (Aut P) = Nat.card (Subgroup.centralizer (Set.range ((Bun.bundle P).holonomy e))) :=
  card_aut_eq_card_centralizer (Bun.bundle P) e

end Examples

section Components

/-- The groupoid is not connected in general: no morphism joins the connected double cover of
the circle `ℝ/ℤ` and the trivial bundle. -/
theorem exists_bun_isEmpty_hom :
    ∃ P Q : Bun CircleTwoTorsion (AddCircle (1 : ℝ)), IsEmpty (P ⟶ Q) := by
  refine ⟨circleDoubleCover, PrincipalBundleB.trivial CircleTwoTorsion (AddCircle (1 : ℝ)),
    ⟨fun f => circleDoubleCover_not_trivial ?_⟩⟩
  have := hom_isIso f
  exact ⟨asIso f⟩

/-- Over the circle there are exactly two isomorphism classes of principal bundles with the
group of two elements. -/
theorem card_isoClasses_bun_circle_zmod_two :
    Nat.card (Quotient (isIsomorphicSetoid (Bun (Multiplicative (ZMod 2)) Circle))) = 2 :=
  card_isoClasses_circle_zmod_two

/-- Over the circle, the isomorphism classes of `Bun F X` are as many as the conjugacy classes
of `F`. -/
theorem card_isoClasses_bun_circle (F : Type v) [Group F] :
    Nat.card (Quotient (isIsomorphicSetoid (Bun F Circle))) = Nat.card (ConjClasses F) :=
  card_isoClasses_circle F

/-- Over a one-point space every bundle is isomorphic to the trivial one: `Bun F X` has one
isomorphism class. -/
theorem card_isoClasses_bun_punit (F : Type v) [Group F] :
    Nat.card (Quotient (isIsomorphicSetoid (Bun F PUnit.{u + 1}))) = 1 := by
  have hsub : Subsingleton (Quotient (isIsomorphicSetoid (Bun F PUnit.{u + 1}))) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ P => ?_
    induction b using Quotient.inductionOn with | _ Q => ?_
    have key : ∀ R : PrincipalBundleB F PUnit.{u + 1},
        Nonempty (R ≅ PrincipalBundleB.trivial F PUnit.{u + 1}) := fun R => by
      rw [nonempty_iso_trivial_iff]
      obtain ⟨e, he⟩ := R.isQuotientCoveringMap.surjective PUnit.unit
      exact ⟨fun _ => e, continuous_const, fun _ => rfl⟩
    obtain ⟨e₁⟩ := key P
    obtain ⟨e₂⟩ := key Q
    exact Quotient.sound ⟨e₁ ≪≫ e₂.symm⟩
  have : Nonempty (Quotient (isIsomorphicSetoid (Bun F PUnit.{u + 1}))) :=
    ⟨Quotient.mk _ (PrincipalBundleB.trivial F PUnit.{u + 1})⟩
  exact Nat.card_unique

end Components

section NonExamples

/-- Non-example: exchanging the two points of a two-point base is continuous and commutes with
the group, but it does not induce the identity on the base and is not a morphism of
`Bun F Bool`. -/
theorem not_exists_bun_hom_swap (F : Type v) [Group F] :
    ¬ ∃ f : Bun.of (PrincipalBundleB.trivial F Bool) ⟶ Bun.of (PrincipalBundleB.trivial F Bool),
      ∀ p : Bool × F, Hom.toFun f p = ((!p.1, p.2) : Bool × F) :=
  not_exists_hom_swap

/-- Non-example: right translation by an element `g` of the group on the trivial bundle over a
non-empty base induces the identity on the base, but it is a morphism of `Bun F X` only when `g`
is central. -/
theorem exists_bun_hom_eq_smul_iff {F : Type v} [Group F] {X : Type u} [TopologicalSpace X]
    [Nonempty X] (g : F) :
    (∃ f : Bun.of (PrincipalBundleB.trivial F X) ⟶ Bun.of (PrincipalBundleB.trivial F X),
      ∀ p, Hom.toFun f p = op g • p) ↔ g ∈ Subgroup.center F :=
  exists_hom_eq_smul_iff g

end NonExamples

section Classification

/-- Over a connected manifold `M` with base point `x`, the groupoid `Bun F M` is equivalent to
the action groupoid of the homomorphisms from the fundamental group of `M` at `x` to `F`, on
which `F` acts by conjugation. -/
theorem nonempty_bun_equivalence_homGroupoid {F : Type v} [Group F] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [ConnectedSpace M] (x : M) :
    Nonempty (Bun F M ≌ HomGroupoid (FundamentalGroup M x) F) :=
  nonempty_equivalence_homGroupoid_of_chartedSpace E x

end Classification

end FiniteGauge
