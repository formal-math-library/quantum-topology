/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistingPower.Exterior
import Canon.Lemmas.KTheory.ProjectiveTwisting

/-!
# Exterior powers of a twisting

A twisting `τ` of the `G`-equivariant `K`-theory of a space `X` gives the twistings `τ ⊠ ⋯ ⊠ τ` of
the spaces `X^k` for the groups `G^k`.

## Main definitions

* `KTheory.Twisting.power`: the exterior powers of a twisting.
-/

noncomputable section

namespace KTheory

/-- Precomposition with `σ : ι → κ`, a continuous homomorphism from `G^κ` to `G^ι`. -/
def powerHom (G : Type*) [Group G] [TopologicalSpace G] {ι κ : Type*} (σ : ι → κ) :
    (κ → G) →ₜ* (ι → G) where
  toFun g i := g (σ i)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply (σ i)

/-- The projection of a power of `G` on the factor `i`. -/
def factorHom (G : Type*) [Group G] [TopologicalSpace G] {κ : Type*} (i : κ) : (κ → G) →ₜ* G where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

namespace Twisting

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

instance {k : ℕ} : ContinuousSMul (Fin k → G) (Fin k → X) :=
  ⟨continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)⟩

omit [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- The last factor of the group acts on the last point. -/
theorem snoc_smul {k : ℕ} (g : Fin (k + 1) → G) (x : Fin k → X) (y : X) :
    (Fin.snoc (fun i : Fin k => g i.castSucc • x i) (g (Fin.last k) • y) : Fin (k + 1) → X) =
      g • (Fin.snoc x y : Fin (k + 1) → X) := by
  funext i
  induction i using Fin.lastCases <;> simp

variable (G X) in
/-- The points of `X^(k+1)` as pairs of a point of `X^k` and a point of `X`. -/
def snocMap (k : ℕ) : EquivariantMap (Fin (k + 1) → G)
    (Along (powerHom G (Fin.castSucc (n := k))) (Fin k → X) × Along (factorHom G (Fin.last k)) X)
    (Fin (k + 1) → X) :=
  ⟨⟨fun q => Fin.snoc q.1.out q.2.out, Continuous.finSnoc continuous_fst continuous_snd⟩,
    fun g q => snoc_smul g q.1.out q.2.out⟩

omit [ContinuousSMul G X] in
/-- Adding a last point is a homeomorphism of `X^k × X` with `X^(k+1)`. -/
theorem isHomeomorph_snocMap (k : ℕ) : IsHomeomorph (snocMap G X k).1 := by
  refine Homeomorph.isHomeomorph
    { toFun := (snocMap G X k).1
      invFun x := (Along.mk _ (Fin.init x), Along.mk _ (x (Fin.last k)))
      left_inv q := Prod.ext (Fin.init_snoc (α := fun _ => X) _ _)
        (Fin.snoc_last (α := fun _ => X) _ _)
      right_inv x := Fin.snoc_init_self x
      continuous_toFun := (snocMap G X k).1.continuous
      continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
        (continuous_apply (Fin.last k)) }

/-- The twisting `t` for a group that acts through `φ`. -/
def along {G' : Type} [Group G'] [TopologicalSpace G'] (t : Twisting G X) (φ : G' →ₜ* G) :
    Twisting G' (Along φ X) :=
  ⟨t.Fibre, Along φ t.Frames, t.bundle.along φ⟩

/-- The **exterior powers** `τ ⊠ ⋯ ⊠ τ` of a twisting `τ` of `X`: the `k`-th one is a twisting of
`X^k` for the group `G^k`, which acts factorwise.  It is the untwisted line bundle on the point
`X^0` for `k = 0`; the next one is its exterior product with `τ`, where the last factor of the group
acts on the last factor of the space.

See more: fht-consistent-orientation-moduli p.21
See more: teleman-five-lectures-tft p.12 -/
def power (t : Twisting G X) : (k : ℕ) → Twisting (Fin k → G) (Fin k → X)
  | 0 => ⟨ℂ, _, trivialTwisting (Fin 0 → G) (Fin 0 → X) ℂ⟩
  | k + 1 => ((t.power k).along (powerHom G (Fin.castSucc (n := k)))).exterior
      (t.along (factorHom G (Fin.last k))) (snocMap G X k) (isHomeomorph_snocMap k)

end Twisting

end KTheory

end
