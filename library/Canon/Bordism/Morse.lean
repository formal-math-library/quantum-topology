import Canon.Bordism.Basic
import Canon.Frobenius.Basic
import Canon.Manifold.Morse
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Connected.Clopen

/-!
# Morse functions on cobordisms and the operator of a Morse decomposition

Let `Σ` be an oriented cobordism between closed oriented `1`-manifolds `S₀` and `S₁` and let `C`
be a commutative Frobenius algebra.  A Morse function `f : Σ → [0, 1]` adapted to the cobordism
cuts `Σ`, along regular levels, into slabs that contain one critical point each.  Every slab
gives a linear map between tensor powers of `C`, one tensor factor for each circle of a level,
and the composite of these maps is the operator `U_{Σ,f} : C^{⊗p} → C^{⊗q}` of Moore and Segal.

## Main definitions

* `BordismB.AdaptedMorseFunction W`: a Morse function adapted to the bordism `W`.
* `BordismB.AdaptedMorseFunction.Slicing f oin oout`: regular levels `0 = t₀ < t₁ < … < tₙ = 1`
  separating the critical values of `f`, with an enumeration of the circles of every level.
* `BordismB.morseOperator s k C`: the operator `U_{Σ,f}` of the slicing `s`.
* `BordismB.morseOperator.cospan k C inc out`: the operator of one slab, from the combinatorial
  pattern of the slab (which circles of its two ends lie in which of its components).
-/

open scoped Manifold ContDiff TensorProduct
open PiTensorProduct

noncomputable section

namespace BordismB

/-- A **Morse function adapted to the bordism** `W` from `M` to `N`: a smooth function
`f : W → [0, 1]` whose zero set is the incoming boundary (the points `W.inCollar (0, x)`), whose
level set at `1` is the outgoing boundary (the points `W.outCollar (0, y)`), all of whose
critical points are non-degenerate and lie in the interior of `W`, and which takes distinct
values at distinct critical points.

See more: moore-segal-dbranes-ktheory-2d-tft p.68 ; moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the bordism may have any dimension, the source's surfaces being the case of dimension two; its two ends are the images of the collars at parameter zero; the function is real-valued with all values between 0 and 1 inclusive. -/
structure AdaptedMorseFunction {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) where
  /-- The function on the points of the bordism. -/
  toFun : W.carrier → ℝ
  contMDiff_toFun : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ toFun
  preimage_zero : toFun ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0}
  preimage_one : toFun ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0}
  mem_Icc : ∀ x, toFun x ∈ Set.Icc (0 : ℝ) 1
  nondegenerate : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) toFun x →
    Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) toFun x
  isInteriorPoint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) toFun x →
    (𝓡∂ (m + 1)).IsInteriorPoint x
  injOn : Set.InjOn toFun {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) toFun x}

namespace morseOperator

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
variable {P : Type*} {m m' : ℕ}

/-- The product of the entries `x a` over the incoming circles `a` that lie in the component
`K`; it is `1` when there is none. -/
def fiberProd (inc : Fin m → P) (x : Fin m → C) (K : P) : C :=
  open Classical in ∏ a ∈ Finset.univ.filter (fun a => inc a = K), x a

/-- The outgoing circle `b` is the first of the outgoing circles of its component. -/
def IsFirst (out : Fin m' → P) (b : Fin m') : Prop :=
  ∀ b' : Fin m', b' < b → out b' ≠ out b

/-- The copairing `Δ 1 = ∑ φᵢ ⊗ φⁱ` of `C`, placed in the tensor factors `b'` and `b` of
`C^{⊗m'}` (the first tensor factor of `Δ 1` in position `b'`, the second in position `b`), all
other factors being `1`. -/
def copairAt (b' b : Fin m') : ⨂[k]^m' C :=
  Algebra.TensorProduct.productMap (singleAlgHom (R := k) (A := fun _ : Fin m' => C) b')
    (singleAlgHom (R := k) (A := fun _ : Fin m' => C) b) (Coalgebra.comul (R := k) (1 : C))

/-- The value of the operator of a slab on the pure tensor `x 0 ⊗ ⋯ ⊗ x (m - 1)`.  Here
`inc a` is the component of the slab that contains the incoming circle `a`, and `out b` the
component that contains the outgoing circle `b`.  For every component `K` let `z K` be the
product of the `x a` over the incoming circles of `K`.  The value is the product, in the
algebra `C^{⊗m'}`, of

* the scalars `ε (z K)` for the components `K` that meet an incoming but no outgoing circle;
* the pure tensor with `z K` at the first outgoing circle of each component `K` and `1` at all
  other positions;
* the copairing `Δ 1`, placed at `b'` and `b`, for every pair of outgoing circles `b' < b` of
  one component of which `b'` is the first. -/
def cospanFun (inc : Fin m → P) (out : Fin m' → P) (x : Fin m → C) : ⨂[k]^m' C :=
  open Classical in
  (∏ K ∈ (Finset.univ.image inc).filter (fun K => K ∉ Set.range out),
      Coalgebra.counit (R := k) (fiberProd C inc x K)) •
    (tprod k (fun b => if IsFirst out b then fiberProd C inc x (out b) else 1) *
      ∏ r ∈ (Finset.univ : Finset (Fin m' × Fin m')).filter
          (fun r => IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2),
        copairAt k C r.1 r.2)

variable {C}

omit [Algebra k C] [Coalgebra k C] in
/-- Changing the entry of an incoming circle outside the component `K` does not change the
product over the incoming circles of `K`. -/
theorem fiberProd_update_of_ne [DecidableEq (Fin m)] (inc : Fin m → P) (x : Fin m → C)
    (a : Fin m) (v : C) {K : P} (h : inc a ≠ K) :
    fiberProd C inc (Function.update x a v) K = fiberProd C inc x K := by
  classical
  unfold fiberProd
  refine Finset.prod_congr rfl fun a' ha' => ?_
  have : a' ≠ a := by
    rintro rfl
    exact h (Finset.mem_filter.1 ha').2
  simp [Function.update_of_ne this]

omit [Algebra k C] [Coalgebra k C] in
/-- The product over the incoming circles of the component of `a` is linear in the entry
at `a`. -/
theorem fiberProd_update_self [DecidableEq (Fin m)] (inc : Fin m → P) (x : Fin m → C)
    (a : Fin m) (v : C) :
    fiberProd C inc (Function.update x a v) (inc a) =
      v * (open Classical in
        ∏ a' ∈ (Finset.univ.filter (fun a' => inc a' = inc a)).erase a, x a') := by
  classical
  unfold fiberProd
  have ha : a ∈ Finset.univ.filter (fun a' => inc a' = inc a) := by simp
  rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
  congr 1
  refine Finset.prod_congr (by congr) fun a' ha' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')]

/-- As a function of one entry of the pure tensor, the other entries being fixed, the value
`cospanFun` is linear. -/
theorem cospanFun_update [DecidableEq (Fin m)] (inc : Fin m → P) (out : Fin m' → P)
    (x : Fin m → C) (a : Fin m) :
    ∃ Φ : C →ₗ[k] ⨂[k]^m' C, ∀ v : C, cospanFun k C inc out (Function.update x a v) = Φ v := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : C,
      R = ∏ a' ∈ (Finset.univ.filter (fun a' => inc a' = inc a)).erase a, x a' := ⟨_, rfl⟩
  -- the product `Γ` of the copairings and the set `A` of the components without outgoing circle
  obtain ⟨Γ, A, hA, hfun⟩ : ∃ (Γ : ⨂[k]^m' C) (A : Finset P),
      (∀ K, K ∈ A ↔ K ∈ Finset.univ.image inc ∧ K ∉ Set.range out) ∧
      ∀ y : Fin m → C, cospanFun k C inc out y =
        (∏ K ∈ A, Coalgebra.counit (R := k) (fiberProd C inc y K)) •
          (tprod k (fun b => if IsFirst out b then fiberProd C inc y (out b) else 1) * Γ) :=
    ⟨_, _, fun K => Finset.mem_filter, fun y => rfl⟩
  have hself : ∀ v : C, fiberProd C inc (Function.update x a v) (inc a) = v * R := fun v => by
    rw [hR]; exact fiberProd_update_self inc x a v
  by_cases hK : inc a ∈ Set.range out
  · -- the component of `a` has an outgoing circle, hence exactly one first outgoing circle
    obtain ⟨b₀, hb₀, hfirst⟩ : ∃ b₀, out b₀ = inc a ∧ IsFirst out b₀ := by
      obtain ⟨b, hb⟩ := hK
      have hne : (Finset.univ.filter (fun b => out b = inc a)).Nonempty := ⟨b, by simp [hb]⟩
      obtain ⟨b₁, hb₁, hmin⟩ := (Finset.univ.filter (fun b => out b = inc a)).exists_minimal hne
      have hb₁' : out b₁ = inc a := (Finset.mem_filter.1 hb₁).2
      refine ⟨b₁, hb₁', fun b' hb' h => ?_⟩
      have hmem : b' ∈ Finset.univ.filter (fun b => out b = inc a) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans hb₁'⟩
      exact absurd (hmin hmem hb'.le) (not_le.2 hb')
    have huniq : ∀ b, IsFirst out b → out b = inc a → b = b₀ := by
      intro b hf h
      rcases lt_trichotomy b b₀ with hlt | heq | hgt
      · exact absurd (h.trans hb₀.symm) (hfirst b hlt)
      · exact heq
      · exact absurd (hb₀.trans h.symm) (hf b₀ hgt)
    refine ⟨((∏ K ∈ A, Coalgebra.counit (R := k) (fiberProd C inc x K)) •
        (LinearMap.mulRight k Γ ∘ₗ
          (PiTensorProduct.tprod k).toLinearMap
            (fun b => if IsFirst out b then fiberProd C inc x (out b) else 1) b₀
          ∘ₗ LinearMap.mulRight k R)), fun v => ?_⟩
    have hS : ∀ K ∈ A, fiberProd C inc (Function.update x a v) K = fiberProd C inc x K := by
      intro K hK'
      refine fiberProd_update_of_ne inc x a v ?_
      rintro rfl
      exact ((hA _).1 hK').2 hK
    have hbody : (fun b => if IsFirst out b then fiberProd C inc (Function.update x a v) (out b)
        else 1) = Function.update
          (fun b => if IsFirst out b then fiberProd C inc x (out b) else 1) b₀ (v * R) := by
      funext b
      by_cases hb : b = b₀
      · subst hb
        rw [Function.update_self, if_pos hfirst, hb₀, hself]
      · rw [Function.update_of_ne hb]
        by_cases hf : IsFirst out b
        · rw [if_pos hf, if_pos hf]
          exact fiberProd_update_of_ne inc x a v fun h => hb (huniq b hf h.symm)
        · rw [if_neg hf, if_neg hf]
    rw [hfun, Finset.prod_congr rfl (fun K hK' => by rw [hS K hK']), hbody]
    simp [MultilinearMap.toLinearMap_apply]
  · -- the component of `a` has no outgoing circle
    have hmem : inc a ∈ A := (hA _).2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hK⟩
    refine ⟨LinearMap.smulRight (Coalgebra.counit (R := k) ∘ₗ LinearMap.mulRight k R)
      ((∏ K ∈ A.erase (inc a), Coalgebra.counit (R := k) (fiberProd C inc x K)) •
        (tprod k (fun b => if IsFirst out b then fiberProd C inc x (out b) else 1) * Γ)),
      fun v => ?_⟩
    have hbody : (fun b => if IsFirst out b then fiberProd C inc (Function.update x a v) (out b)
        else 1) = (fun b => if IsFirst out b then fiberProd C inc x (out b) else 1) := by
      funext b
      by_cases hf : IsFirst out b
      · rw [if_pos hf, if_pos hf]
        exact fiberProd_update_of_ne inc x a v fun h => hK ⟨b, h.symm⟩
      · rw [if_neg hf, if_neg hf]
    have hprod : ∏ K ∈ A, Coalgebra.counit (R := k) (fiberProd C inc (Function.update x a v) K) =
        Coalgebra.counit (R := k) (v * R) *
          ∏ K ∈ A.erase (inc a), Coalgebra.counit (R := k) (fiberProd C inc x K) := by
      rw [← Finset.mul_prod_erase _ _ hmem, hself]
      congr 1
      refine Finset.prod_congr rfl fun K hK' => ?_
      rw [fiberProd_update_of_ne inc x a v (Finset.ne_of_mem_erase hK').symm]
    rw [hfun, hbody, hprod]
    simp [mul_smul]

variable (C)

/-- The operator of a slab as a multilinear map in the entries of a pure tensor. -/
def cospanMultilinear (inc : Fin m → P) (out : Fin m' → P) :
    MultilinearMap k (fun _ : Fin m => C) (⨂[k]^m' C) where
  toFun := cospanFun k C inc out
  map_update_add' := by
    intro _ x a v w
    obtain ⟨Φ, hΦ⟩ := cospanFun_update k inc out x a
    rw [hΦ, hΦ, hΦ, map_add]
  map_update_smul' := by
    intro _ x a c v
    obtain ⟨Φ, hΦ⟩ := cospanFun_update k inc out x a
    rw [hΦ, hΦ, map_smul]

/-- The **operator of a slab** `C^{⊗m} → C^{⊗m'}`.  The slab has `m` incoming and `m'`
outgoing circles; `inc a` is the component of the slab that contains the incoming circle `a`
and `out b` the component that contains the outgoing circle `b`.  On a pure tensor the operator
is given by `cospanFun`: for each component, the entries of its incoming circles are multiplied
and the product is placed at its outgoing circles, through the counit `ε` when there is none,
as it is when there is one, and through the copairing `Δ 1` when there are several.  So it is
the identity on a cylinder, and the unit, the counit, the product and the coproduct
`φ ↦ ∑ φ φᵢ ⊗ φⁱ` on a disc with outgoing boundary, a disc with incoming boundary and the two
pairs of pants. -/
def cospan (inc : Fin m → P) (out : Fin m' → P) : ⨂[k]^m C →ₗ[k] ⨂[k]^m' C :=
  PiTensorProduct.lift (cospanMultilinear k C inc out)

/-- The union of the connected components of the subset `S` that meet the subset `A`; for a
connected subset `A` of `S` it is the connected component of `S` containing `A`. -/
def componentsMeeting {X : Type*} [TopologicalSpace X] (S A : Set X) : Set X :=
  ⋃ x ∈ A, connectedComponentIn S x

end morseOperator

namespace AdaptedMorseFunction

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- A **slicing** of the adapted Morse function `f` on a two-dimensional bordism `W` from `M` to
`N`, for given enumerations `oin`, `oout` of the components of `M` and of `N`: levels
`0 = t₀ < t₁ < ⋯ < tₙ = 1`, none of them a critical value, such that each slab
`f⁻¹ [tᵢ₋₁, tᵢ]` contains exactly one critical point (or `n = 1` and `f` has no critical
point), together with an enumeration `circle i : Fin (count i) → Set W` of the connected
components of each level set `f⁻¹ (tᵢ)`.  The components of the two end levels are enumerated as
`oin` and `oout` prescribe through the collars.

See more: moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the circles of a level are listed as subsets of the bordism, those of the levels 0 and 1 in the orders given for the two ends; when the function has no critical point there is one slab, the whole bordism, between the levels 0 and 1. -/
structure Slicing (f : AdaptedMorseFunction W) {p q : ℕ}
    (oin : Fin p ≃ ConnectedComponents M.carrier) (oout : Fin q ≃ ConnectedComponents N.carrier)
    where
  /-- The number `n` of slabs. -/
  slabs : ℕ
  /-- The levels `t₀, …, tₙ`. -/
  level : Fin (slabs + 1) → ℝ
  strictMono_level : StrictMono level
  level_zero : level 0 = 0
  level_last : level (Fin.last slabs) = 1
  regular : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x → ∀ i, f.toFun x ≠ level i
  existsUnique_critical : ∀ i : Fin slabs,
    (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      f.toFun x ∈ Set.Ioo (level i.castSucc) (level i.succ)) ∨
    (slabs = 1 ∧ ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
  /-- The number of circles of each level. -/
  count : Fin (slabs + 1) → ℕ
  /-- The circles of each level, as subsets of the bordism. -/
  circle : ∀ i, Fin (count i) → Set W.carrier
  injective_circle : ∀ i, Function.Injective (circle i)
  range_circle : ∀ i, Set.range (circle i) =
    {S | ∃ x, f.toFun x = level i ∧ S = connectedComponentIn (f.toFun ⁻¹' {level i}) x}
  count_zero : count 0 = p
  count_last : count (Fin.last slabs) = q
  circle_zero : ∀ a : Fin p, circle 0 (Fin.cast count_zero.symm a) =
    W.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a}
  circle_last : ∀ b : Fin q, circle (Fin.last slabs) (Fin.cast count_last.symm b) =
    W.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b}

namespace Slicing

variable {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- The `i`-th slab `f⁻¹ [tᵢ, tᵢ₊₁]` of a slicing. -/
def slab (i : Fin s.slabs) : Set W.carrier :=
  f.toFun ⁻¹' Set.Icc (s.level i.castSucc) (s.level i.succ)

/-- The connected component of the `i`-th slab that contains a circle of its lower level. -/
def incoming (i : Fin s.slabs) (a : Fin (s.count i.castSucc)) : Set W.carrier :=
  morseOperator.componentsMeeting (s.slab i) (s.circle i.castSucc a)

/-- The connected component of the `i`-th slab that contains a circle of its upper level. -/
def outgoing (i : Fin s.slabs) (b : Fin (s.count i.succ)) : Set W.carrier :=
  morseOperator.componentsMeeting (s.slab i) (s.circle i.succ b)

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]

/-- The operator of the first `j` slabs of a slicing, from the tensor power of `C` indexed by
the circles of the level `t₀` to the one indexed by the circles of the level `tⱼ`: the composite
of the operators of these slabs, the first slab acting first. -/
def partialOperator (j : Fin (s.slabs + 1)) : ⨂[k]^(s.count 0) C →ₗ[k] ⨂[k]^(s.count j) C :=
  Fin.induction (motive := fun j => ⨂[k]^(s.count 0) C →ₗ[k] ⨂[k]^(s.count j) C) LinearMap.id
    (fun i V => (morseOperator.cospan k C (s.incoming i) (s.outgoing i)).comp V) j

end Slicing

end AdaptedMorseFunction

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- The **operator of a Morse decomposition** `U_{Σ,f} : C^{⊗p} → C^{⊗q}` of Moore and Segal,
for a slicing `s` of an adapted Morse function `f` on the two-dimensional bordism `Σ` and a
commutative Frobenius algebra `C`.  The tensor factors of `C^{⊗p}` and of `C^{⊗q}` correspond
to the components of the incoming and of the outgoing boundary in the given order.  The
operator is the composite `U_{Σₙ} ∘ ⋯ ∘ U_{Σ₁}` of the operators of the slabs
`Σᵢ = f⁻¹ [tᵢ₋₁, tᵢ]`; the operator of a slab is `morseOperator.cospan`, for the pattern in
which the circles of its two levels lie in its connected components.

See more: moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the ground ring may be any commutative semiring, the source's field of complex numbers being a case; the outgoing circles of a component of a slab are taken in the order of their level, the first factor of the copairing going to the first. -/
def morseOperator (s : f.Slicing oin oout) (k : Type*) (C : Type*) [CommSemiring k]
    [CommSemiring C] [Algebra k C] [Coalgebra k C] [FrobeniusAlgebra k C] :
    ⨂[k]^p C →ₗ[k] ⨂[k]^q C :=
  (reindex k (fun _ => C) (finCongr s.count_last)).toLinearMap ∘ₗ
    s.partialOperator k C (Fin.last s.slabs) ∘ₗ
      (reindex k (fun _ => C) (finCongr s.count_zero)).symm.toLinearMap

end BordismB
