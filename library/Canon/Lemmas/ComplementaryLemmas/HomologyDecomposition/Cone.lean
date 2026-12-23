import Canon.Topology.Homotopy.MappingCone
import Mathlib.Topology.Connected.PathConnected

/-!
# Recognising a mapping cone

A space `Z` is the mapping cone of `f : X → Y` when it is covered by a copy of `Y` and by a cylinder
on `X` whose end is glued to `Y` by `f` and whose other end is a point, with the quotient topology.

## Main definitions

* `ComplementaryLemmas.MappingCone.homeomorph`: the homeomorphism with the mapping cone.
-/

open Set unitInterval

namespace ComplementaryLemmas.MappingCone

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The space `Z` is covered by a copy of `Y` and a cylinder on `X` in the way of a mapping cone. -/
structure IsCone (f : C(X, Y)) (j : C(Y, Z)) (g : C(X × I, Z)) (z : Z) : Prop where
  one (x : X) : g (x, 1) = j (f x)
  zero (x : X) : g (x, 0) = z
  injective : Function.Injective j
  ne_point (y : Y) : j y ≠ z
  ne_base (x : X) {t : I} (ht : t ≠ 1) (y : Y) : g (x, t) ≠ j y
  eq_zero {x : X} {t : I} (h : g (x, t) = z) : t = 0
  eq {x x' : X} {t t' : I} (ht : t ≠ 0) (ht' : t ≠ 1) (h : g (x, t) = g (x', t')) :
    (x, t) = (x', t')
  cover (p : Z) : (∃ y, j y = p) ∨ p = z ∨ ∃ q, g q = p
  isClosed {A : Set Z} (hj : IsClosed (j ⁻¹' A)) (hg : IsClosed (g ⁻¹' A)) : IsClosed A

variable {f : C(X, Y)} {j : C(Y, Z)} {g : C(X × I, Z)} {z : Z}

namespace IsCone

variable (h : IsCone f j g z)

/-- The map from the mapping cone. -/
def toMap : C(f.AttachingMappingCone, Z) :=
  AdjunctionSpace.desc j (AdjunctionSpace.desc (.const _ z) g h.zero) h.one

/-- A point of a mapping cone lies in the base, is the cone point, or comes from the cylinder. -/
theorem cases (p : f.AttachingMappingCone) :
    (∃ y, p = AdjunctionSpace.inl y) ∨ p = AdjunctionSpace.inr (UnreducedCone.vertex X) ∨
      ∃ q, p = AdjunctionSpace.inr (UnreducedCone.mk X q) := by
  obtain ⟨y | ⟨⟨v | q⟩⟩⟩ := p
  exacts [.inl ⟨y, rfl⟩, .inr (.inl rfl), .inr (.inr ⟨q, rfl⟩)]

theorem toMap_injective : Function.Injective h.toMap := by
  have hz (x : X) : UnreducedCone.mk X (x, 0) = UnreducedCone.vertex X := Quot.sound (.glue x)
  have ho (x : X) : (AdjunctionSpace.inr (UnreducedCone.mk X (x, 1)) : f.AttachingMappingCone) =
      AdjunctionSpace.inl (f x) := Quot.sound (.glue x)
  have hbase (y : Y) (x : X) (t : I) (e : j y = g (x, t)) :
      (AdjunctionSpace.inl y : f.AttachingMappingCone) =
        AdjunctionSpace.inr (UnreducedCone.mk X (x, t)) := by
    obtain rfl : t = 1 := by_contra fun ht => h.ne_base x ht y e.symm
    rw [ho, h.injective (e.trans (h.one x))]
  have hpoint (x : X) (t : I) (e : z = g (x, t)) :
      (AdjunctionSpace.inr (UnreducedCone.vertex X) : f.AttachingMappingCone) =
        AdjunctionSpace.inr (UnreducedCone.mk X (x, t)) := by
    rw [h.eq_zero e.symm, hz]
  intro p q e
  obtain ⟨y, rfl⟩ | rfl | ⟨⟨x, t⟩, rfl⟩ := cases p <;>
    obtain ⟨y', rfl⟩ | rfl | ⟨⟨x', t'⟩, rfl⟩ := cases q
  · rw [h.injective e]
  · exact absurd e (h.ne_point y)
  · exact hbase y x' t' e
  · exact absurd e.symm (h.ne_point y')
  · rfl
  · exact hpoint x' t' e
  · exact (hbase y' x t e.symm).symm
  · exact (hpoint x t e.symm).symm
  · by_cases h0 : t = 0
    · subst h0
      rw [hz]
      exact hpoint x' t' ((h.zero x).symm.trans e)
    by_cases h1 : t = 1
    · subst h1
      rw [ho]
      exact hbase _ x' t' ((h.one x).symm.trans e)
    rw [h.eq h0 h1 e]

theorem toMap_surjective : Function.Surjective h.toMap := fun p => by
  obtain ⟨y, rfl⟩ | rfl | ⟨q, rfl⟩ := h.cover p
  exacts [⟨AdjunctionSpace.inl y, rfl⟩, ⟨AdjunctionSpace.inr (UnreducedCone.vertex X), rfl⟩,
    ⟨AdjunctionSpace.inr (UnreducedCone.mk X q), rfl⟩]

theorem isClosedMap_toMap : IsClosedMap h.toMap := fun A hA => by
  have hA' : IsClosed (h.toMap ⁻¹' (h.toMap '' A)) := by
    rwa [h.toMap_injective.preimage_image]
  exact h.isClosed (hA'.preimage AdjunctionSpace.inl.continuous)
    (hA'.preimage (AdjunctionSpace.inr.comp (UnreducedCone.mk X)).continuous)

/-- The homeomorphism of the mapping cone with a space that is covered in the same way. -/
noncomputable def homeomorph : f.AttachingMappingCone ≃ₜ Z :=
  (Equiv.ofBijective h.toMap ⟨h.toMap_injective, h.toMap_surjective⟩).toHomeomorphOfContinuousClosed
    h.toMap.continuous h.isClosedMap_toMap

end IsCone

/-- The cone point does not lie in the base. -/
theorem incl_ne_vertex (f : C(X, Y)) (y : Y) : ContinuousMap.AttachingMappingCone.incl f y ≠
    AdjunctionSpace.inr (UnreducedCone.vertex X) := fun h => by
  let height : C(f.AttachingMappingCone, I) := AdjunctionSpace.desc (.const Y 1)
    (AdjunctionSpace.desc (.const _ 0) ⟨Prod.snd, continuous_snd⟩ fun _ => rfl) fun _ => rfl
  exact one_ne_zero (congrArg height h)

/-- In the mapping cone of a map on a nonempty space every point can be joined to the base. -/
theorem exists_joined [Nonempty X] (p : f.AttachingMappingCone) :
    ∃ y, Joined p (ContinuousMap.AttachingMappingCone.incl f y) := by
  have h (x : X) (t : I) : Joined (AdjunctionSpace.inr (UnreducedCone.mk X (x, t)) :
      f.AttachingMappingCone) (ContinuousMap.AttachingMappingCone.incl f (f x)) := ⟨{
    toFun s := AdjunctionSpace.inr (UnreducedCone.mk X (x, t ⊔ s))
    source' := by rw [max_eq_left (show 0 ≤ t from nonneg')]
    target' := by
      rw [max_eq_right (show t ≤ 1 from le_one')]
      exact Quot.sound (.glue x) }⟩
  obtain ⟨y, rfl⟩ | rfl | ⟨⟨x, t⟩, rfl⟩ := IsCone.cases p
  · exact ⟨y, .refl _⟩
  · have x : X := Classical.arbitrary X
    have e : UnreducedCone.mk X (x, 0) = UnreducedCone.vertex X := Quot.sound (.glue x)
    exact ⟨f x, e ▸ h x 0⟩
  · exact ⟨f x, h x t⟩

end ComplementaryLemmas.MappingCone
