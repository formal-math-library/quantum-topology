/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Peel
import Canon.Bridge.Proofs.MullerBasisProof.Corners.PlusFamily
import Canon.Bridge.Proofs.MullerBasisProof.Corners.States
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Algebra

/-!
# Diagrams of Müller's basis as products

Let `C b ε` be the class of an arc around the cusp which the boundary side `b` leaves, with the
states `ε`, `ε`, and let `v b` be its totals.  The class of a diagram of Müller's basis is, up to
a unit, a product of some `C b (-1)` and of the class of a diagram with the states `+` and totals
`ν`, which has a vanishing corner number in the fan of each of these cusps; the diagram has the
totals `ν + v b₁ + ⋯ + v bₗ`, and with the list of the cusps they determine its class.

## Main definitions

* `Skein.IsCornerClasses`: the hypotheses on `v` and `C`.
* `Skein.HasCornerStates`: the totals and the cusps whose arcs have the states `-`.

## Main statements

* `Skein.IsCornerClasses.eq_of_isAroundCusp`: an arc is around one cusp only.
* `Skein.IsCornerClasses.exists_cornerProduct_of_straight`: the arcs around a set of cusps are
  factors.
* `Skein.IsCornerClasses.exists_decomposition`: the diagrams of Müller's basis.
* `Skein.HasCornerStates.reducedClass_eq`: totals and cusps determine the class.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern
  Skein.MullerSmoothing Skein.CornerFamily

noncomputable section

namespace Skein

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ f k, side f k = e} {R : Type*} [CommRing R] {r : Rˣ}

/-- The vectors `v b` and the elements `C b ε` are the totals and the classes of the arcs around
the cusp which the boundary side `b` leaves, with the states `ε`, `ε`: the excesses of `v b` are
`2` in the fan of the cusp and `0` elsewhere, every such arc has its class in the orbit of
`C b ε`, and the elements make a corner family with the classes of the diagrams with the
states `+`. -/
structure IsCornerClasses (hsurj : ∀ e, ∃ f k, side f k = e) (r : Rˣ)
    (v : BoundarySide side → E → ℤ)
    (C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r) : Prop where
  /-- The excesses in the fan of the cusp. -/
  excess_eq_two : ∀ b, ∀ d ∈ cuspCorners hs.out b, cornerExcess side (v b) d = 2
  /-- The excesses elsewhere. -/
  excess_eq_zero : ∀ b, ∀ d ∉ cuspCorners hs.out b, cornerExcess side (v b) d = 0
  /-- The classes of the arcs around the cusp. -/
  mem_orbit : ∀ (b : BoundarySide side) (ε : ℤˣ) (g : ℝ → IdealRealization side) (η : ℝ → ℝ)
    (ρ : ℝ), 0 < ρ → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) x ≠ 0) →
    (∀ x ∈ Icc (0 : ℝ) 1,
      (g x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ x = 0 ∨ x = 1)) →
    InjOn g (Icc 0 1) → ContDiffOn ℝ ∞ η (Icc 0 1) →
    ∀ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand g η ρ),
    (∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g) (0, d))) →
      reducedClass r (arcTangle h ε ε) ∈ orbit Rˣ (C b ε)
  /-- The corner family. -/
  isCornerFamily : IsCornerFamily R (fun b => C b 1) (fun b => C b (-1)) v (plusTypes hsurj r)
    (plusClass hsurj r)

/-- The diagram `T` has, in a straight position, the totals `μ`, and the ends with the state `-`
are those of the arcs around the cusps of `M`. -/
def HasCornerStates (hsurj : ∀ e, ∃ f k, side f k = e)
    (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) (μ : E → ℤ)
    (M : Set (BoundarySide side)) : Prop :=
  ∃ (num : BoundarySide side → ℕ) (hev : Even (Nat.card (Σ b, Fin (num b)))) (n m : ℕ)
    (c : Fin n → ℝ → IdealRealization side) (γ₀ γ : Fin m → ℝ → IdealRealization side)
    (ζ : Fin n → ℝ → ℝ) (η : Fin m → ℝ → ℝ) (ρ : ℝ) (σ : Fin m → Bool → ℤˣ)
    (e : Fin m × Bool ≃ (ClosurePattern.ofNum num hev).End) (tot : E → ℕ),
    IsStraightDiagram hsurj T (ClosurePattern.ofNum num hev) c γ₀ γ ζ η ρ σ e ∧
    HasTotals hsurj c γ e tot ∧ μ = (fun l => (tot l : ℤ)) ∧
    ∀ q : Fin m × Bool,
      σ q.1 q.2 = -1 ↔ ∃ b ∈ M, (ClosurePattern.ofNum num hev).IsCornerStrand tot b (e q)

/-- **The totals and the cusps determine the class.** -/
theorem HasCornerStates.reducedClass_eq
    {T T' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)} {μ : E → ℤ}
    {M : Set (BoundarySide side)} (h : HasCornerStates hsurj T μ M)
    (h' : HasCornerStates hsurj T' μ M) : reducedClass r T = reducedClass r T' := by
  classical
  obtain ⟨num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, ht, rfl, hσ⟩ := h
  obtain ⟨num', hev', n', m', c', γ₀', γ', ζ', η', ρ', σ', e', tot', hst', ht', htot, hσ'⟩ := h'
  obtain rfl : tot = tot' := funext fun l => Nat.cast_injective (congrFun htot l)
  obtain rfl : num = num' := funext fun b => (ht.num_eq b).trans (ht'.num_eq b).symm
  set s : (ClosurePattern.ofNum num hev).End → ℤˣ := fun z =>
    if ∃ b ∈ M, (ClosurePattern.ofNum num hev).IsCornerStrand tot b z then -1 else 1
  have key : ∀ {x : ℤˣ} {p : Prop} [Decidable p], (x = -1 ↔ p) → x = if p then -1 else 1 := by
    intro x p _ hx
    split_ifs with hp
    · exact hx.2 hp
    · exact (Int.units_eq_one_or x).resolve_right fun h => hp (hx.1 h)
  have e1 : σ = fun k d => s (e (k, d)) := funext₂ fun k d => key (hσ (k, d))
  have e2 : σ' = fun k d => s (e' (k, d)) := funext₂ fun k d => key (hσ' (k, d))
  have hmk : StatedSkein.mk (orientation (side := side)) R r T =
      StatedSkein.mk (orientation (side := side)) R r T' := by
    unfold StatedSkein.mk
    rw [hst.mk_eq, hst'.mk_eq]
    subst e1 e2
    exact ht.mk_eq_mk ht' R r s hst.pos hst.contDiff hst.periodic hst.contDiffOn hst.isTangleParam
      hst.lt_of_num_lt hst'.pos hst'.contDiff hst'.periodic hst'.contDiffOn hst'.isTangleParam
      hst'.lt_of_num_lt
  rw [reducedClass, reducedClass, hmk]

omit [Finite F] in
/-- The reduced class of a unit multiple is a unit multiple. -/
theorem ofStatedSkein_mem_orbit {x y : StatedSkein (orientation (side := side)) R r}
    (h : x ∈ orbit Rˣ y) :
    ReducedStatedSkein.ofStatedSkein orientation R r x ∈
      orbit Rˣ (ReducedStatedSkein.ofStatedSkein orientation R r y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, (map_smul (ReducedStatedSkein.ofStatedSkein orientation R r) (w : R) y).symm⟩

section Nontrivial

variable [Nontrivial R]

/-- Members of the family in one orbit have one type. -/
theorem eq_of_plusClass_mem_orbit {a b : E → ℤ} (ha : a ∈ plusTypes hsurj r)
    (hb : b ∈ plusTypes hsurj r) (h : plusClass hsurj r a ∈ orbit Rˣ (plusClass hsurj r b)) :
    a = b := by
  have := (hasPlusType_plusClass ha).eq_add_of_mul_mem_orbit hasPlusType_one
    (hasPlusType_plusClass hb) (by rwa [mul_one])
  rwa [add_zero, eq_comm] at this

omit [Nontrivial R] in
/-- Bands with the states `+` over an input with totals have the type of the totals. -/
theorem hasPlusType_of_hasTotals {P : ClosurePattern side} {n m : ℕ}
    {c : Fin n → ℝ → IdealRealization side} {γ : Fin m → ℝ → IdealRealization side}
    {e : Fin m × Bool ≃ P.End} {tot : E → ℕ} (h : HasTotals hsurj c γ e tot)
    {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hζp : ∀ i, Periodic (ζ i) 1) (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (hT : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ))
    (hord : ∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) :
    HasPlusType hsurj r (reducedClass r (StatedTangle.ofParam hT fun _ _ => (1 : ℤˣ)))
      (fun l => (tot l : ℤ)) := by
  obtain ⟨X, hν, hneg, ⟨hsim, hfib, hpos⟩, hmk⟩ := h.exists_isPlusNormal
    (IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out) hρ hζ hζp hη hT hord
  exact ⟨X, X, tot, ⟨hsim, hfib, hpos, hneg⟩,
    congrArg (ReducedStatedSkein.ofStatedSkein orientation R r) (hmk R r), rfl, hν, rfl⟩

/-- A diagram of the family has a straight position with its type as totals and the states
`+`. -/
theorem HasPlusType.exists_isStraightDiagram
    {z : ReducedStatedSkein (orientation (side := side)) R r} {μ : E → ℤ}
    (h : HasPlusType hsurj r z μ) :
    ∃ (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) (num : BoundarySide side → ℕ)
      (hev : Even (Nat.card (Σ b, Fin (num b)))) (n m : ℕ)
      (c : Fin n → ℝ → IdealRealization side) (γ₀ γ : Fin m → ℝ → IdealRealization side)
      (ζ : Fin n → ℝ → ℝ) (η : Fin m → ℝ → ℝ) (ρ : ℝ) (σ : Fin m → Bool → ℤˣ)
      (e : Fin m × Bool ≃ (ClosurePattern.ofNum num hev).End) (tot : E → ℕ)
      (hst : IsStraightDiagram hsurj T (ClosurePattern.ofNum num hev) c γ₀ γ ζ η ρ σ e),
      IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1) ∧ HasTotals hsurj c γ e tot ∧
      μ = (fun l => (tot l : ℤ)) ∧
      z = reducedClass r (StatedTangle.ofParam hst.isTangleParam fun _ _ => (1 : ℤˣ)) := by
  obtain ⟨T, X, tot₀, hT, rfl, rfl, hX, hmk⟩ := id h
  obtain ⟨n, m, c, γ₀, γ, ζ, η, ρ, σ, num, hev, e, hst⟩ :=
    MullerSmoothing.exists_isStraightDiagram hsurj T hT.1 hT.2.1 hT.2.2.1
  obtain ⟨tot, ht⟩ := hst.isFanInput.exists_hasTotals (hst.not_homotopic_sideSet hT.1)
    (hst.not_loopHomotopic_const hT.1)
  have hσ : σ = fun _ _ => (1 : ℤˣ) := funext₂ fun k d => by
    obtain ⟨p, hp, -⟩ := hst.exists_mem_ends (k, d)
    refine (Int.units_eq_one_or (σ k d)).resolve_right fun h1 => ?_
    rw [h1, hT.2.2.2] at hp
    exact hp
  have hcl : reducedClass r T =
      reducedClass r (StatedTangle.ofParam hst.isTangleParam fun _ _ => (1 : ℤˣ)) := by
    rw [reducedClass, reducedClass]
    unfold StatedSkein.mk
    rw [hst.mk_eq]
    subst hσ
    rfl
  refine ⟨T, num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, hT.1, ht, ?_, hcl⟩
  have h' := hasPlusType_of_hasTotals (r := r) ht hst.pos hst.contDiff hst.periodic hst.contDiffOn
    hst.isTangleParam hst.lt_of_num_lt
  rw [← hcl] at h'
  have := h.eq_add_of_mul_mem_orbit hasPlusType_one h' (by rw [mul_one]; exact mem_orbit_self _)
  rwa [add_zero, eq_comm] at this

/-- The types have non-negative excesses. -/
theorem cornerExcess_nonneg {μ : E → ℤ} (h : μ ∈ plusTypes hsurj r) (d : F × Fin 3) :
    0 ≤ cornerExcess side μ d := by
  obtain ⟨T, num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, -, ht, rfl, -⟩ :=
    (hasPlusType_plusClass h).exists_isStraightDiagram
  obtain ⟨x, hx⟩ := ht.exists_cornerExcess_eq d
  rw [hx]
  positivity

namespace IsCornerClasses

variable {v : BoundarySide side → E → ℤ}
  {C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r}
  (hC : IsCornerClasses hsurj r v C)
include hC

omit [Nontrivial R] in
/-- An arc with the states `+` has the class of the totals of the arcs around its cusp. -/
theorem cp_mem_orbit (b : BoundarySide side) :
    v b ∈ plusTypes hsurj r ∧ C b 1 ∈ orbit Rˣ (plusClass hsurj r (v b)) := by
  have h1 := hC.isCornerFamily.add_mem b 0 hC.isCornerFamily.zero_mem
  have h2 := hC.isCornerFamily.cp_mul b 0 hC.isCornerFamily.zero_mem
  simp only [hC.isCornerFamily.eq_one, mul_one, zero_add] at h1 h2
  exact ⟨h1, h2⟩

variable {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)} {P : ClosurePattern side}
  {n m : ℕ} {c : Fin n → ℝ → IdealRealization side} {γ₀ γ : Fin m → ℝ → IdealRealization side}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End} {tot : E → ℕ}

omit [Nontrivial R] in
/-- The class of an arc of a straight position around a cusp. -/
theorem arcTangle_mem_orbit (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) {k : Fin m}
    {b : BoundarySide side} (hb : ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd γ (k, d)))
    (ε : ℤˣ)
    (hk : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand (γ k) (η k) ρ) :
    reducedClass r (arcTangle hk ε ε) ∈ orbit Rˣ (C b ε) :=
  hC.mem_orbit b ε _ _ _ h.pos (h.isFanInput.contMDiffOn k) (h.isFanInput.mfderivWithin_ne_zero k)
    (h.isFanInput.mem_boundary_iff k)
    (fun x hx y hy e' => (h.isFanInput.eq_imp k k x hx y hy e').2) (h.contDiffOn k) hk hb

/-- **An arc is around one cusp only.** -/
theorem eq_of_isAroundCusp (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) {k : Fin m} {b b' : BoundarySide side}
    (hb : ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd γ (k, d)))
    (hb' : ∃ d, IsAroundCusp b' (IdealTriangulation.arcEnd γ (k, d))) : b = b' := by
  obtain ⟨L, hk, -⟩ := h.exists_mk_ofParam_eq_prod_mul hD ∅ R r
  have h1 := hC.arcTangle_mem_orbit h hb 1 (hk k)
  have h2 := hC.arcTangle_mem_orbit h hb' 1 (hk k)
  have h3 : plusClass hsurj r (v b) ∈ orbit Rˣ (plusClass hsurj r (v b')) :=
    mem_orbit_trans (mem_orbit_symm.1 (hC.cp_mem_orbit b).2)
      (mem_orbit_trans (mem_orbit_symm.1 h1) (mem_orbit_trans h2 (hC.cp_mem_orbit b').2))
  have hv := eq_of_plusClass_mem_orbit (hC.cp_mem_orbit b).1 (hC.cp_mem_orbit b').1 h3
  obtain ⟨d, hd⟩ := cuspCorners_nonempty hs.out b
  by_contra hne
  have hd' : d ∉ cuspCorners hs.out b' := fun hd' => hne (eq_of_mem_cuspCorners hd hd')
  have h4 := hC.excess_eq_two b d hd
  rw [hv, hC.excess_eq_zero b' d hd'] at h4
  exact absurd h4 (by norm_num)

/-- **The arcs around a set of cusps are factors.**  In a straight position of a simple diagram
with the totals `tot` give the state `ε` to the ends of the arcs around the cusps of `M`, and `+`
to the other ends. -/
theorem exists_cornerProduct_of_straight (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) (ht : HasTotals hsurj c γ e tot)
    (M : Set (BoundarySide side)) :
    ∃ (L : List (BoundarySide side)) (ν : E → ℤ), ν ∈ plusTypes hsurj r ∧ (∀ b ∈ L, b ∈ M) ∧
      (∀ b ∈ M, ∃ d ∈ cuspCorners hs.out b, cornerExcess side ν d ≤ 0) ∧
      (fun l => (tot l : ℤ)) = ν + (L.map v).sum ∧
      (∀ (k : Fin m) (d : Bool), (∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) →
        ∃ b ∈ L, P.IsCornerStrand tot b (e (k, d))) ∧
      ∀ (ε : ℤˣ) (σ' : Fin m → Bool → ℤˣ),
        (∀ k d, ((∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) → σ' k d = ε) ∧
          ((¬ ∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) → σ' k d = 1)) →
        reducedClass r (StatedTangle.ofParam h.isTangleParam σ') ∈
          orbit Rˣ ((L.map fun b => C b ε).prod * plusClass hsurj r ν) := by
  classical
  set K : Set (Fin m) :=
    {k | ∃ b ∈ M, ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd γ (k, d))} with hK
  have hKiff : ∀ k d, (∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) ↔ k ∈ K := fun k d => by
    simp only [ht.isCornerStrand_iff_exists]
    rfl
  obtain ⟨L₀, hk, m', f, num, hev, e', h', ⟨-, hL₀⟩, ⟨hf, hfr⟩, hfan, -, hord, hmk⟩ :=
    h.exists_mk_ofParam_eq_prod_mul hD K R r
  -- the cusps of the factors
  choose β hβM hβ using fun k : {k // k ∈ K} => k.2
  set L : List (BoundarySide side) := L₀.attach.map fun k => β ⟨k.1, (hL₀ k.1).1 k.2⟩ with hL
  have hprod : ∀ ε : ℤˣ, (L₀.map fun k => reducedClass r (arcTangle (hk k) ε ε)).prod ∈
      orbit Rˣ (L.map fun b => C b ε).prod := fun ε => by
    rw [hL, ← List.attach_map_val (l := L₀) (f := fun k => reducedClass r (arcTangle (hk k) ε ε)),
      List.map_map]
    generalize L₀.attach = l
    induction l with
    | nil => simp [mem_orbit_self]
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons, comp_apply]
      exact orbit_mul_orbit (hC.arcTangle_mem_orbit h (hβ _) ε _) ih
  -- the totals of the remaining curves and arcs
  obtain ⟨tot', ht'⟩ := hfan.exists_hasTotals
    (fun ⟨k, hk'⟩ => h.not_homotopic_sideSet hD ⟨f k, hk'⟩) (h.not_loopHomotopic_const hD)
  have hplus := hasPlusType_of_hasTotals (r := r) ht' h.pos h.contDiff h.periodic
    (fun l => h.contDiffOn (f l)) h' hord
  set ν : E → ℤ := fun l => (tot' l : ℤ) with hν
  have hνmem : ν ∈ plusTypes hsurj r := ⟨_, hplus⟩
  have hall : ∀ (ε : ℤˣ) (σ' : Fin m → Bool → ℤˣ),
      (∀ k d, ((∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) → σ' k d = ε) ∧
        ((¬ ∃ b ∈ M, P.IsCornerStrand tot b (e (k, d))) → σ' k d = 1)) →
      reducedClass r (StatedTangle.ofParam h.isTangleParam σ') ∈
        orbit Rˣ ((L.map fun b => C b ε).prod * plusClass hsurj r ν) := by
    intro ε σ' hσ'
    obtain rfl : σ' = fun k _ => if k ∈ K then ε else 1 := funext₂ fun k d => by
      split_ifs with hkK
      · exact (hσ' k d).1 ((hKiff k d).2 hkK)
      · exact (hσ' k d).2 fun h0 => hkK ((hKiff k d).1 h0)
    have h1 := ofStatedSkein_mem_orbit (hmk ε)
    rw [map_mul, map_list_prod, List.map_map] at h1
    refine mem_orbit_trans h1 ?_
    rw [← hplus.eq_plusClass]
    exact mul_right_mem_orbit _ (hprod ε)
  refine ⟨L, ν, hνmem, fun b hb => ?_, fun b hb => ?_, ?_, fun k d hkd => ?_, hall⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    exact hβM _
  · -- no remaining arc is around a cusp of `M`
    by_contra! hpos
    obtain ⟨c₀, n', a, kk, hfan', hab⟩ := exists_isBoundaryFan_first hs.out b
    have h0 := hpos (a 0, kk 0) ((hfan'.mem_cuspCorners_iff hab).2 ⟨0, hfan'.pos, rfl⟩)
    obtain ⟨x, hx⟩ := ht'.exists_cornerExcess_eq (a 0, kk 0 + 1)
    change (0 : ℤ) < (tot' (side (a 0) (kk 0)) : ℤ) + tot' (side (a 0) (kk 0 + 2)) -
      tot' (side (a 0) (kk 0 + 1)) at h0
    change (tot' (side (a 0) (kk 0 + 1)) : ℤ) + tot' (side (a 0) (kk 0 + 1 + 2)) -
      tot' (side (a 0) (kk 0 + 1 + 1)) = 2 * x at hx
    rw [add_assoc (kk 0) 1 2, add_assoc (kk 0) 1 1, show (1 + 2 : Fin 3) = 0 from rfl,
      show (1 + 1 : Fin 3) = 2 from rfl, add_zero] at hx
    have hnum : 0 < (ClosurePattern.ofNum num hev).num b := by
      rw [ht'.num_eq b, ← hab]
      dsimp only
      omega
    set q := e'.symm ⟨b, ⟨(ClosurePattern.ofNum num hev).num b - 1, by omega⟩⟩ with hq
    have heq : e' q = ⟨b, ⟨(ClosurePattern.ofNum num hev).num b - 1, by omega⟩⟩ :=
      e'.apply_symm_apply _
    have har : IsAroundCusp b (IdealTriangulation.arcEnd (fun l => γ (f l)) q) :=
      (ht'.isAroundCusp_iff b q).2 ⟨by rw [heq], fun d hd => by
        have := hpos d hd
        simp only [hν] at this
        rw [heq]
        simp only
        omega⟩
    exact (hfr (f q.1)).1 ⟨q.1, rfl⟩ ⟨b, hb, q.2, har⟩
  · -- the totals, from the diagram with all the states `+`
    have h1 := hall 1 (fun _ _ => 1) fun k d => ⟨fun _ => rfl, fun _ => rfl⟩
    have h2 := hasPlusType_of_hasTotals (r := r) ht h.pos h.contDiff h.periodic h.contDiffOn
      h.isTangleParam h.lt_of_num_lt
    rw [h2.eq_plusClass] at h1
    obtain ⟨hmem, h3⟩ := hC.isCornerFamily.prod_cp_mul L hνmem
    exact eq_of_plusClass_mem_orbit ⟨_, h2⟩ hmem (mem_orbit_trans h1 h3)
  · have hkK := (hKiff k d).1 hkd
    refine ⟨β ⟨k, hkK⟩, List.mem_map.2 ⟨⟨k, (hL₀ k).2 hkK⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    exact (ht.isCornerStrand_iff_exists _ k d).2 (hβ ⟨k, hkK⟩)

variable [Nonempty F]

/-- **The diagrams of Müller's basis are products.** -/
theorem exists_decomposition {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (hT : T.IsMullerDiagram (orientation (side := side))) :
    ∃ (L : List (BoundarySide side)) (ν : E → ℤ), ν ∈ plusTypes hsurj r ∧
      (∀ b ∈ L, ∃ d ∈ cuspCorners hs.out b, cornerExcess side ν d ≤ 0) ∧
      reducedClass r T ∈ orbit Rˣ ((L.map fun b => C b (-1)).prod * plusClass hsurj r ν) ∧
      HasCornerStates hsurj T (ν + (L.map v).sum) {b | b ∈ L} := by
  obtain ⟨n, m, c, γ₀, γ, ζ, η, ρ, σ, num, hev, e, hst⟩ :=
    MullerSmoothing.exists_isStraightDiagram hsurj T hT.1 hT.2.1 hT.2.2.1
  obtain ⟨tot, ht⟩ := hst.isFanInput.exists_hasTotals (hst.not_homotopic_sideSet hT.1)
    (hst.not_loopHomotopic_const hT.1)
  obtain ⟨M, -, hM⟩ := hst.exists_state_iff hT ht
  obtain ⟨L, ν, hν, hLM, hred, htot, hcov, hmk⟩ :=
    hC.exists_cornerProduct_of_straight hst hT.1 ht M
  refine ⟨L, ν, hν, fun b hb => hred b (hLM b hb), ?_,
    num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, ht, htot.symm, fun q => ?_⟩
  · have e1 : reducedClass r T = reducedClass r (StatedTangle.ofParam hst.isTangleParam σ) := by
      rw [reducedClass, reducedClass]
      unfold StatedSkein.mk
      rw [hst.mk_eq]
    rw [e1]
    exact hmk (-1) σ fun k d => ⟨(hM (k, d)).2,
      fun h0 => (Int.units_eq_one_or _).resolve_right fun h1 => h0 ((hM (k, d)).1 h1)⟩
  · exact (hM q).trans ⟨fun ⟨b, hb, hbq⟩ => hcov q.1 q.2 ⟨b, hb, hbq⟩,
      fun ⟨b, hb, hbq⟩ => ⟨b, hLM b hb, hbq⟩⟩

end IsCornerClasses

end Nontrivial

end Skein
