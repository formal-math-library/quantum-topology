/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Mathlib.Algebra.Module.Defs
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Pull-back of twistings

A twisting of the equivariant `K`-theory of a space `X` pulls back along an equivariant map
`f : Y → X`: the bundle of frames of the pull-back is the fibre product of `Y` with the frames
over `X`.  The product of a space with a space on which the group acts trivially gives the
twisted `K`-groups in other degrees.

## Main definitions

* `KTheory.EquivariantMap G Y X`: continuous equivariant maps.
* `KTheory.CompactOperatorBundle.pullback τ f`: the pull-back of a twisting.
* `KTheory.WithTrivialAction G X`: the space `X` with the trivial action of `G`.
* `KTheory.CompactOperatorBundle.TwistedKDegree τ d`: the twisted `K`-group in degree `-d`.
-/

noncomputable section

open scoped Topology

namespace KTheory

/-- A continuous map between spaces with actions of `G` that commutes with the actions. -/
abbrev EquivariantMap (G Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] [SMul G Y]
    [SMul G X] : Type _ :=
  {f : C(Y, X) // ∀ (g : G) (y : Y), f (g • y) = g • f y}

namespace EquivariantMap

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]

/-- The projection of a product of two spaces to the first one. -/
def fst : EquivariantMap G (X × Y) X :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩

end EquivariantMap

namespace CompactOperatorBundle

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

/-- The pairs `(y, p)` of a point of `Y` and a frame over its image, as a subset of `Y × P`
stable under the group. -/
def pullbackSet : SubMulAction G (Y × P) where
  carrier := {q | f.1 q.1 = τ.proj q.2}
  smul_mem' g q hq := by
    change f.1 (g • q.1) = τ.proj (g • q.2)
    rw [f.2, τ.proj_smul]
    exact congrArg (g • ·) hq

/-- The frames of the pull-back of `τ` along `f`: the fibre product of `Y` and `P` over `X`. -/
abbrev PullbackFrames : Type _ :=
  ↥(τ.pullbackSet f)

/-- The action on the frames of a pull-back, as a local instance for large spaces of parameters. -/
@[reducible]
def pullbackFramesAction : MulAction G (τ.PullbackFrames f) :=
  inferInstanceAs (MulAction G (τ.PullbackFrames f))

/-- The frames of the pull-back are trivial over the preimage of a trivialising open set. -/
theorem exists_pullback_trivialization {U : Set X} (φ : τ.proj ⁻¹' U ≃ₜ U × Frame H)
    (h : ∀ p, ((φ p).1 : X) = τ.proj p.1) :
    ∃ ψ : {q : τ.PullbackFrames f // q.1.1 ∈ f.1 ⁻¹' U} ≃ₜ ↥(f.1 ⁻¹' U) × Frame H,
      (∀ q, ((ψ q).1 : Y) = q.1.1.1) ∧
        ∀ q, ∃ hq : q.1.1.2 ∈ τ.proj ⁻¹' U, (ψ q).2 = (φ ⟨q.1.1.2, hq⟩).2 :=
  have hin : ∀ q : {q : τ.PullbackFrames f // q.1.1 ∈ f.1 ⁻¹' U}, τ.proj q.1.1.2 ∈ U := fun q =>
    (q.1.2 : f.1 q.1.1.1 = τ.proj q.1.1.2) ▸ q.2
  have hout : ∀ r : ↥(f.1 ⁻¹' U) × Frame H,
      (r.1.1, (φ.symm (⟨f.1 r.1.1, r.1.2⟩, r.2)).1) ∈ τ.pullbackSet f := fun r => by
    have h' := h (φ.symm (⟨f.1 r.1.1, r.1.2⟩, r.2))
    rw [φ.apply_symm_apply] at h'
    exact h'
  ⟨{  toFun := fun q => (⟨q.1.1.1, q.2⟩, (φ ⟨q.1.1.2, hin q⟩).2)
      invFun := fun r => ⟨⟨_, hout r⟩, r.1.2⟩
      left_inv := fun q => by
        have he : (⟨f.1 q.1.1.1, q.2⟩, (φ ⟨q.1.1.2, hin q⟩).2) = φ ⟨q.1.1.2, hin q⟩ :=
          Prod.ext (Subtype.ext ((q.1.2 : f.1 q.1.1.1 = τ.proj q.1.1.2).trans
            (h ⟨q.1.1.2, hin q⟩).symm)) rfl
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        change (φ.symm (⟨f.1 q.1.1.1, q.2⟩, (φ ⟨q.1.1.2, hin q⟩).2)).1 = q.1.1.2
        rw [he, φ.symm_apply_apply]
      right_inv := fun r => by
        refine Prod.ext rfl ?_
        change (φ ⟨(φ.symm (⟨f.1 r.1.1, r.1.2⟩, r.2)).1, _⟩).2 = r.2
        rw [Subtype.coe_eta, φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl, fun q => ⟨hin q, rfl⟩⟩

/-- The **pull-back** `f^*τ` of a twisting `τ` over `X` along an equivariant map `f : Y → X`, by the
pull-back of the bundle of frames: the frames over `y` are the frames of `τ` over `f y`, and the
groups act on them as on those. A map of twistings over `f` is the same thing as an isomorphism with
this pull-back: `KTheory.CompactOperatorBundle.isBundleMap_iff_exists_homeomorph_pullback`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.104.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Ch. 2 §2.1, Proposition 2.8
Convention: the pull-back of fibre bundles, for the principal bundle of frames that gives the bundle of algebras, with the action of the group on both factors. Maps are the equivariant maps of spaces with actions of one group, so a change of the group is not part of this construction. -/
def pullback [ContinuousSMul G Y] : CompactOperatorBundle G Y H (τ.PullbackFrames f) where
  proj q := q.1.1
  continuous_proj := continuous_fst.comp continuous_subtype_val
  act q u := ⟨(q.1.1, τ.act q.1.2 u), (q.2 : f.1 q.1.1 = τ.proj q.1.2).trans (τ.proj_act _ u).symm⟩
  act_one q := Subtype.ext (Prod.ext rfl (τ.act_one _))
  act_mul q u v := Subtype.ext (Prod.ext rfl (τ.act_mul _ u v))
  proj_act _ _ := rfl
  exists_trivialization y := by
    obtain ⟨U, hU, hy, φ, h₁, h₂⟩ := τ.exists_trivialization (f.1 y)
    obtain ⟨ψ, h₃, h₄⟩ := τ.exists_pullback_trivialization f φ h₁
    refine ⟨f.1 ⁻¹' U, hU.preimage f.1.continuous, hy, ψ, h₃, fun q u hq => ?_⟩
    rw [(h₄ q).2, (h₄ ⟨_, hq⟩).2]
    exact h₂ ⟨q.1.1.2, _⟩ u _
  proj_smul _ _ := rfl
  smul_act g q u := Subtype.ext (Prod.ext rfl (τ.smul_act g q.1.2 u))
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_fst.smul (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))).prodMk (τ.continuous_smul.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))

end CompactOperatorBundle

/-- The space `X` with the trivial action of `G`. -/
def WithTrivialAction (_G X : Type*) : Type _ :=
  X

namespace WithTrivialAction

variable {G X : Type*}

/-- The point of the space with trivial action given by a point of the space. -/
def mk (x : X) : WithTrivialAction G X :=
  x

/-- The point of the space given by a point of the space with trivial action. -/
def out (x : WithTrivialAction G X) : X :=
  x

instance [t : TopologicalSpace X] : TopologicalSpace (WithTrivialAction G X) :=
  t

instance [Monoid G] : MulAction G (WithTrivialAction G X) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance [Monoid G] [TopologicalSpace G] [TopologicalSpace X] :
    ContinuousSMul G (WithTrivialAction G X) :=
  ⟨continuous_snd⟩

instance instAddCommGroup [h : AddCommGroup X] : AddCommGroup (WithTrivialAction G X) :=
  h

instance instModule {R : Type*} [Semiring R] [AddCommGroup X] [h : Module R X] :
    Module R (WithTrivialAction G X) :=
  h

instance [TopologicalSpace X] [T2Space X] : T2Space (WithTrivialAction G X) :=
  ‹T2Space X›

instance [Unique X] : Unique (WithTrivialAction G X) :=
  ‹Unique X›

/-- The group fixes every point. -/
@[simp]
theorem smul_eq [Monoid G] (g : G) (x : WithTrivialAction G X) : g • x = x :=
  rfl

end WithTrivialAction

/-- The product of `X` with `ℝ^d`, on which the group acts trivially. -/
abbrev Suspended (G X : Type*) (d : ℕ) : Type _ :=
  X × WithTrivialAction G (EuclideanSpace ℝ (Fin d))

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The pull-back of a twisting of `X` to `X × ℝ^d`, the group fixing `ℝ^d`. -/
abbrev suspension (d : ℕ) : CompactOperatorBundle G (Suspended G X d) H
    (τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)) :=
  τ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The **twisted equivariant `K`-group in degree `-d`**, `K_G^{τ-d}(X)`: the twisted group with
compact supports of `X × ℝ^d` for the pull-back of the twisting, the group fixing `ℝ^d`.  For a
compact space `X` it is the kernel of the restriction from `X × S^d` to `X`, as in the source:
`Supplements.TwistedDegree.nonempty_equiv_ker_sphere`.  By Bott periodicity it depends on `d` only
through its parity, so it is also the group in degree `d`:
`KTheory.CompactOperatorBundle.twistedKDegreePeriodicity`.

For a closed invariant part `A` of a compact space `X` the group of `X ∖ A` is the relative group of
the pair (`Supplements.TwistedDegree.exists_exact_pair`), and if `A` is a fixed base point, the
reduced group of `X` (`Supplements.TwistedDegree.nonempty_equiv_ker_suspension`).

See more: teleman-five-lectures-tft p.11
Convention: degree `-d` is read as compact supports on the product with `ℝ^d`, the orientation that of the standard coordinates; Bott periodicity identifies it with degree `d`. The group is the unreduced one, and for a space that is not compact the one with compact supports. -/
def TwistedKDegree (d : ℕ) : Type _ :=
  ↥((τ.suspension d).twistedK)

instance (d : ℕ) : AddCommGroup (τ.TwistedKDegree d) :=
  inferInstanceAs (AddCommGroup ↥((τ.suspension d).twistedK))

/-- A class in degree `-d` as a class of the algebra of sections with a unit adjoined. -/
def TwistedKDegree.val {τ : CompactOperatorBundle G X H P} {d : ℕ} (x : τ.TwistedKDegree d) :
    equivariantK0 (τ.suspension d).action :=
  Subtype.val x

end CompactOperatorBundle

end KTheory
