/-
Injectivity off the axis, read on closed curves.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Setting
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Closed curves off the axis

A surface is injective off the axis exactly when each closed curve of it off the axis which is
null-homotopic off the axis in the space is null-homotopic in the surface.

## Main results

* `SmithConjecture.IsInjectiveOffAxis.nullhomotopic`: the curves of an injective surface.
* `SmithConjecture.isInjectiveOffAxis_of_forall_nullhomotopic`: the converse.
-/

open Set Function Topology

namespace SmithConjecture

variable {E : Type*} [NormedAddCommGroup E] {X S : Set E} {g : E → E}

/-- A closed curve of an injective surface off the axis that is null-homotopic off the axis is
null-homotopic in the surface. -/
theorem IsInjectiveOffAxis.nullhomotopic (h : IsInjectiveOffAxis X g S) (hSX : S ⊆ X)
    {γ : C(Circle, E)} (hγ : ∀ z, γ z ∈ S \ axis X g)
    (hnull : (⟨fun z ↦ ⟨γ z, hSX (hγ z).1, (hγ z).2⟩, γ.continuous.subtype_mk _⟩ :
      C(Circle, ↥(X \ axis X g))).Nullhomotopic) :
    (⟨fun z ↦ ⟨γ z, (hγ z).1⟩, γ.continuous.subtype_mk _⟩ : C(Circle, S)).Nullhomotopic := by
  have hS : S \ axis X g ⊆ X \ axis X g := fun x hx ↦ ⟨hSX hx.1, hx.2⟩
  let f : C(↥(S \ axis X g), ↥(X \ axis X g)) := ⟨Set.inclusion hS, continuous_inclusion hS⟩
  let i : C(↥(S \ axis X g), S) :=
    ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  let c : C(Circle, ↥(S \ axis X g)) := ⟨fun z ↦ ⟨γ z, hγ z⟩, γ.continuous.subtype_mk _⟩
  let q : Path (c 1) (c 1) := Canon.turnLoop.map c.continuous
  have h1 : (f.comp c).Nullhomotopic := hnull
  have h2 := h1.path_map_homotopic Canon.turnLoop (Path.refl 1)
  have hker : FundamentalGroup.map i (c 1)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1 := by
    have hmem : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
        (FundamentalGroup.map f (c 1)).ker :=
      MonoidHom.mem_ker.2 (Path.Homotopic.Quotient.eq.2 h2)
    have := h hS (c 1) hmem
    exact MonoidHom.mem_ker.1 this
  have h3 : (q.map i.continuous).Homotopic (Path.refl (i (c 1))) :=
    Path.Homotopic.Quotient.eq.1 hker
  refine ⟨i (c 1), ?_⟩
  convert Canon.homotopic_circleCurve h3 using 1 <;> refine ContinuousMap.ext fun z ↦ ?_ <;>
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z <;>
    simp [Path.circleCurve_exp, q, Canon.turnLoop, i, c]

/-- A surface whose closed curves off the axis are null-homotopic in it as soon as they are
null-homotopic off the axis is injective off the axis. -/
theorem isInjectiveOffAxis_of_forall_nullhomotopic (hSX : S ⊆ X)
    (h : ∀ (γ : C(Circle, E)) (hγ : ∀ z, γ z ∈ S \ axis X g),
      (⟨fun z ↦ ⟨γ z, hSX (hγ z).1, (hγ z).2⟩, γ.continuous.subtype_mk _⟩ :
        C(Circle, ↥(X \ axis X g))).Nullhomotopic →
      (⟨fun z ↦ ⟨γ z, (hγ z).1⟩, γ.continuous.subtype_mk _⟩ : C(Circle, S)).Nullhomotopic) :
    IsInjectiveOffAxis X g S := by
  intro hS x l hl
  induction l using Path.Homotopic.Quotient.ind with | mk q => ?_
  let f : C(↥(S \ axis X g), ↥(X \ axis X g)) := ⟨Set.inclusion hS, continuous_inclusion hS⟩
  let i : C(↥(S \ axis X g), S) :=
    ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  let c : C(Circle, E) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S \ axis X g), E)).comp q.circleCurve
  have h1 : (q.map f.continuous).Homotopic (Path.refl (f x)) :=
    Path.Homotopic.Quotient.eq.1 (MonoidHom.mem_ker.1 hl)
  have h2 := h c (fun z ↦ (q.circleCurve z).2) ⟨f x, by
    convert Canon.homotopic_circleCurve h1 using 1 <;> refine ContinuousMap.ext fun z ↦ ?_ <;>
      obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z <;>
      simp [Path.circleCurve_exp, c, f]⟩
  refine MonoidHom.mem_ker.2 (Path.Homotopic.Quotient.eq.2
    (Canon.homotopic_refl_of_nullhomotopic_circleCurve (p := q.map i.continuous) ?_))
  convert h2 using 1
  refine ContinuousMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
  simp [Path.circleCurve_exp, c, i]

end SmithConjecture
