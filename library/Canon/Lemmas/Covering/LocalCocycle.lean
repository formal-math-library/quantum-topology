/-
The monodromy of a cocycle that is given near each point of a space.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# The monodromy of a local cocycle

Let `G` be a group and `φ : X → X → G` a function with `φ x x = 1` such that, for every `x`, all
`y` near `x` and all `z` near `y`, `φ x z = φ x y * φ y z`. The pairs `(y, g)` then form a
covering space of `X`, in which the sheets near `(x, g)` are `y ↦ (y, g * φ x y)`, and its
monodromy is a homomorphism from the fundamental group to `G`. In this way homomorphisms out of
a fundamental group are built without a presentation of it.

* `IsLocalCocycle`: the condition on `φ`.
* `IsLocalCocycle.isCoveringMap`: the covering.
* `IsLocalCocycle.holonomy`: the homomorphism `FundamentalGroup X x →* G`.
* `IsLocalCocycle.holonomy_eq`: its value on a loop `γ` is `(h 1)⁻¹ * h 0` for every function `h`
  on the interval with `h s = h t * φ (γ t) (γ s)` for `s` near `t`.
-/

open Filter Topology Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- A function of two points of a space with values in a group that is `1` on the diagonal and
satisfies the cocycle identity for a point, one near it and one near the latter. -/
structure IsLocalCocycle (φ : X → X → G) : Prop where
  /-- The value on the diagonal is `1`. -/
  self : ∀ x, φ x x = 1
  /-- The cocycle identity for nearby points. -/
  trans : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z

namespace IsLocalCocycle

/-- The total space of a local cocycle: the pairs of a point and an element of the group. -/
@[ext]
structure Total (φ : X → X → G) where
  /-- The point below. -/
  point : X
  /-- The element of the group. -/
  value : G

variable {φ : X → X → G}

/-- The topology of the total space: a set is open if with each `(x, g)` it contains
`(y, g * φ x y)` for all `y` near `x`. -/
instance : TopologicalSpace (Total φ) where
  IsOpen O := ∀ e ∈ O, ∀ᶠ y in 𝓝 e.point, (⟨y, e.value * φ e.point y⟩ : Total φ) ∈ O
  isOpen_univ _ _ := Eventually.of_forall fun _ => mem_univ _
  isOpen_inter _ _ hs ht e he := (hs e he.1).and (ht e he.2)
  isOpen_sUnion _ hS e := fun ⟨t, ht, het⟩ => (hS t ht e het).mono fun _ hy => ⟨t, ht, hy⟩

/-- The projection of the total space is continuous. -/
theorem continuous_point (φ : X → X → G) : Continuous (Total.point : Total φ → X) :=
  continuous_def.2 fun _ hU _ he => hU.mem_nhds he

/-- Left multiplication on the total space is continuous. -/
theorem continuous_mul_left (g : G) :
    Continuous fun e : Total φ => (⟨e.point, g * e.value⟩ : Total φ) := by
  refine continuous_def.2 fun O hO e he => ?_
  filter_upwards [hO ⟨e.point, g * e.value⟩ he] with y hy
  show (⟨y, g * (e.value * φ e.point y)⟩ : Total φ) ∈ O
  rw [← mul_assoc]
  exact hy

variable (hφ : IsLocalCocycle φ)
include hφ

/-- The projection of the total space of a local cocycle is a covering map. -/
theorem isCoveringMap : IsCoveringMap (Total.point : Total φ → X) := fun x => by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.trans x)
  refine (IsEvenlyCovered.to_isEvenlyCovered_preimage : IsEvenlyCovered _ x G → _)
    ⟨inferInstance, U, hxU, hUo, (continuous_point φ).isOpen_preimage _ hUo, ?_⟩
  let H : (Total.point : Total φ → X) ⁻¹' U ≃ U × G :=
    { toFun := fun e => (⟨e.1.point, e.2⟩, e.1.value * (φ x e.1.point)⁻¹)
      invFun := fun p => ⟨⟨p.1.1, p.2 * φ x p.1.1⟩, p.1.2⟩
      left_inv := fun e => Subtype.ext (Total.ext rfl (inv_mul_cancel_right _ _))
      right_inv := fun p => Prod.ext rfl (mul_inv_cancel_right _ _) }
  refine ⟨⟨H, ?_, ?_⟩, fun _ => rfl⟩
  · refine (((continuous_point φ).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    refine continuous_discrete_rng.2 fun g =>
      ⟨{e : Total φ | e.point ∈ U ∧ e.value = g * φ x e.point}, ?_, ?_⟩
    · rintro ⟨y, h⟩ ⟨hy : y ∈ U, rfl : h = g * φ x y⟩
      filter_upwards [hUo.mem_nhds hy, hU y hy] with z hz hz'
      exact ⟨hz, by simp only [hz', mul_assoc]⟩
    · ext e
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, mul_inv_eq_iff_eq_mul]
      exact ⟨fun h => h.2, fun h => ⟨e.2, h⟩⟩
  · refine continuous_prod_of_discrete_right.2 fun g => Continuous.subtype_mk ?_ _
    refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun y hy => ?_
    have h := (hO _ hy).and (hU y.1 y.2)
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds h) ?_
    rintro z ⟨hz, hz'⟩
    show (⟨z.1, g * φ x z.1⟩ : Total φ) ∈ O
    rw [hz', ← mul_assoc]
    exact hz

/-- A function on the interval that follows the cocycle along a path gives a lift of the path,
so it computes the monodromy. -/
theorem monodromy_mk {x y : X} (γ : Path x y) (h : I → G)
    (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) :
    (hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨⟨x, h 0⟩, rfl⟩).1 =
      ⟨y, h 1⟩ := by
  have hc : Continuous fun t => (⟨γ t, h t⟩ : Total φ) := by
    refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun t ht => ?_
    filter_upwards [γ.continuous.continuousAt.eventually (hO _ ht), hh t] with s hs hs'
    show (⟨γ s, h s⟩ : Total φ) ∈ O
    rw [hs']
    exact hs
  have key := hφ.isCoveringMap.monodromy_eq_of_map_eq
    (γ := Path.Homotopic.Quotient.mk γ) (ex := ⟨⟨x, h 0⟩, rfl⟩) (ey := ⟨⟨y, h 1⟩, rfl⟩)
    (Path.Homotopic.Quotient.mk ⟨⟨fun t => ⟨γ t, h t⟩, hc⟩, by simp, by simp⟩) (by rfl)
  rw [key]

/-- Lifts are moved to lifts by left multiplication, so monodromy commutes with it. -/
theorem monodromy_mul_left {x y : X} (γ : Path.Homotopic.Quotient x y) (g : G) :
    (hφ.isCoveringMap.monodromy γ ⟨⟨x, g⟩, rfl⟩).1.value =
      g * (hφ.isCoveringMap.monodromy γ ⟨⟨x, 1⟩, rfl⟩).1.value := by
  obtain ⟨γ⟩ := γ
  let Γ := hφ.isCoveringMap.liftPath γ.toContinuousMap ⟨x, 1⟩ γ.source
  have hc : Continuous fun t => (⟨(Γ t).point, g * (Γ t).value⟩ : Total φ) :=
    (continuous_mul_left g).comp Γ.continuous
  have h0 : (⟨(Γ 0).point, g * (Γ 0).value⟩ : Total φ) = ⟨x, g⟩ := by
    rw [show Γ 0 = ⟨x, 1⟩ from hφ.isCoveringMap.liftPath_zero ..]
    simp
  have hl : (Total.point ∘ fun t => (⟨(Γ t).point, g * (Γ t).value⟩ : Total φ)) = γ :=
    hφ.isCoveringMap.liftPath_lifts γ.toContinuousMap ⟨x, 1⟩ γ.source
  have := (hφ.isCoveringMap.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := ⟨x, g⟩)
    (γ_0 := γ.source) (Γ := ⟨_, hc⟩)).2 ⟨hl, h0⟩
  exact (congrArg (fun F : C(I, Total φ) => (F 1).value) this).symm

/-- The holonomy of a local cocycle: a loop is sent to the inverse of the group element by which
its lift at `(x, 1)` ends. It is a homomorphism for the product of the fundamental group, in
which the right factor is run first. -/
noncomputable def holonomy (x : X) : FundamentalGroup X x →* G where
  toFun γ := (hφ.isCoveringMap.monodromy γ ⟨⟨x, 1⟩, rfl⟩).1.value⁻¹
  map_one' := by
    rw [inv_eq_one]
    exact congrArg (fun p : (Total.point : Total φ → X) ⁻¹' {x} => p.1.value)
      (congrFun hφ.isCoveringMap.monodromy_refl ⟨⟨x, 1⟩, rfl⟩)
  map_mul' a b := by
    rw [← mul_inv_rev, inv_inj, FundamentalGroup.mul_def, hφ.isCoveringMap.monodromy_trans_apply]
    generalize hp : hφ.isCoveringMap.monodromy b ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = x := hq
    exact hφ.monodromy_mul_left a g

/-- The value of the holonomy on a loop, from any function on the interval that follows the
cocycle along the loop. -/
theorem holonomy_eq {x : X} (γ : Path x x) (h : I → G)
    (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) :
    hφ.holonomy x (Path.Homotopic.Quotient.mk γ) = (h 1)⁻¹ * h 0 := by
  have h1 := hφ.monodromy_mk γ h hh
  have h2 := hφ.monodromy_mul_left (Path.Homotopic.Quotient.mk γ) (h 0)
  rw [h1] at h2
  show (hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value⁻¹ = _
  rw [show h 1 = h 0 * _ from h2, mul_inv_rev, inv_mul_cancel_right]

end IsLocalCocycle
