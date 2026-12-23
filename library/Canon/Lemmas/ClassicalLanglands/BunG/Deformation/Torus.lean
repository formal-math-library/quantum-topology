/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedDeformation

/-!
# Deformations of bundles induced from the torus

A point of a split reductive group that reduces to the unit modulo a square-zero ideal lies in the
big cell, and such points commute. So a point that reduces to a point `τ` of the torus is a product
of a point of the torus and of elements of the root subgroups. If the line bundles that the roots
give for `τ` have no first cohomology, these elements can be moved to the charts, and each
deformation of the bundle glued by `τ` is glued by a point of the torus.

## Main results

* `HopfAlgebra.mul_comm_of_pointsMap_eq_one`: points that reduce to the unit commute.
* `HopfAlgebra.CellDatum.exists_cellPt_eq_of_pointsMap_eq_one`: they lie in the big cell.
* `ClassicalLanglands.BunG.exists_tor_of_fst_eq`: **the deformations come from the torus**.
-/

noncomputable section

open TensorProduct Coalgebra WithConv
open Multiplicative (ofAdd)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra

variable {k H B B' : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {f : B →ₐ[k] B'}

/-- Points of an affine group that reduce to the unit modulo a square-zero ideal commute. -/
theorem mul_comm_of_pointsMap_eq_one (hf : RingHom.ker f.toRingHom ^ 2 = ⊥) {g h : Points k H B}
    (hg : pointsMap k H f g = 1) (hh : pointsMap k H f h = 1) : g * h = h * g := by
  have key : ∀ {g : Points k H B}, pointsMap k H f g = 1 → ∀ x,
      (g.toConvForm - 1).ofConv x ∈ RingHom.ker f.toRingHom := by
    intro g hg x
    have h := congrArg (fun p : Points k H B' ↦ p.toAlgHom x) hg
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, Points.toAlgHom_one_apply] at h
    show f (g.toAlgHom x - algebraMap k B (counit x)) = 0
    rw [map_sub, h, AlgHom.commutes, sub_self]
  have hmul : ∀ {g h : Points k H B}, pointsMap k H f g = 1 → pointsMap k H f h = 1 →
      (g.toConvForm - 1) * (h.toConvForm - 1) = 0 := fun {g h} hg hh ↦ by
    refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
    refine ((ℛ k x).convMul_apply _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    exact Ideal.mem_bot.1 (hf ▸ pow_two (RingHom.ker f.toRingHom) ▸
      Ideal.mul_mem_mul (key hg _) (key hh _))
  have e : ∀ {g h : Points k H B}, pointsMap k H f g = 1 → pointsMap k H f h = 1 →
      (g * h).toConvForm = g.toConvForm + h.toConvForm - 1 := fun {g h} hg hh ↦ by
    rw [Points.toConvForm_mul, ← sub_eq_zero, ← hmul hg hh]
    noncomm_ring
  exact Points.toConvForm_injective ((e hg hh).trans (by rw [e hh hg, add_comm]))

namespace CellDatum

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) {f : B →ₐ[k] B'}

/-- The points that reduce to the unit modulo a square-zero ideal lie in the big cell. -/
theorem exists_cellPt_eq_of_pointsMap_eq_one (hf : RingHom.ker f.toRingHom ^ 2 = ⊥)
    {g : Points k H B} (hg : pointsMap k H f g = 1) :
    ∃ t a, D.cellPt t a = g ∧ (f : B →* B').comp t = 1 ∧ ∀ i, f (a i) = 0 := by
  obtain ⟨φ, hφ, h⟩ := D.exists_cellFunction
  have h1 : f (g.toAlgHom φ - algebraMap k B (counit φ)) = 0 := by
    have h := congrArg (fun p : Points k H B' ↦ p.toAlgHom φ) hg
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, Points.toAlgHom_one_apply] at h
    rw [map_sub, h, AlgHom.commutes, sub_self]
  have h2 : IsNilpotent (g.toAlgHom φ - algebraMap k B (counit φ)) :=
    ⟨2, Ideal.mem_bot.1 (hf ▸ Ideal.pow_mem_pow (I := RingHom.ker f.toRingHom) h1 2)⟩
  obtain ⟨t, a, rfl⟩ := h g (by
    rw [← add_sub_cancel (algebraMap k B (counit φ)) (g.toAlgHom φ)]
    exact h2.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 hφ).map _) (Commute.all _ _))
  rw [D.map_cellPt, ← D.cellPt_one_zero] at hg
  obtain ⟨ht, ha⟩ := D.cellPoint_inj hg
  exact ⟨t, a, rfl, ht, fun i ↦ congrFun ha i⟩

/-- **Points near the torus.** Let `f : B → B'` have a square-zero kernel, and let each element of
the kernel be a sum of elements of `B₀` and `B₁` that reduce to zero, for the action of the torus
point `τ` on the root subgroups. Then a point of the group over `B` that reduces to `τ` is a point
of the torus, up to points over `B₀` and `B₁` that reduce to the unit. -/
theorem exists_tor_mul_eq {B₀ B₁ B₀' B₁' : Type u} [CommRing B₀] [Algebra k B₀] [CommRing B₁]
    [Algebra k B₁] [CommRing B₀'] [Algebra k B₀'] [CommRing B₁'] [Algebra k B₁'] {r₀ : B₀ →ₐ[k] B}
    {r₁ : B₁ →ₐ[k] B} {f₀ : B₀ →ₐ[k] B₀'} {f₁ : B₁ →ₐ[k] B₁'}
    (hf : RingHom.ker f.toRingHom ^ 2 = ⊥) (h₀ : ∀ b, f₀ b = 0 → f (r₀ b) = 0)
    (h₁ : ∀ b, f₁ b = 0 → f (r₁ b) = 0) {τ : Multiplicative X →* B}
    (hτ : ∀ i a, f a = 0 → ∃ b c, f₀ b = 0 ∧ f₁ c = 0 ∧
      a = r₀ b + τ (ofAdd (D.P.root i)) * r₁ c) {g : Points k H B}
    (hg : pointsMap k H f g = pointsMap k H f (D.tor τ)) :
    ∃ (τ' : Multiplicative X →* B) (u₀ : Points k H B₀) (u₁ : Points k H B₁),
      (f : B →* B').comp τ' = (f : B →* B').comp τ ∧ pointsMap k H f₀ u₀ = 1 ∧
        pointsMap k H f₁ u₁ = 1 ∧
          D.tor τ' * pointsMap k H r₁ u₁ = pointsMap k H r₀ u₀ * g := by
  -- points over the charts that reduce to the unit do so over the overlap
  have hk : ∀ {C C' : Type u} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
      {r : C →ₐ[k] B} {q : C →ₐ[k] C'} (_ : ∀ b, q b = 0 → f (r b) = 0) {u : Points k H C},
      pointsMap k H q u = 1 → pointsMap k H f (pointsMap k H r u) = 1 := by
    intro C C' _ _ _ _ r q hr u hu
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    have h := congrArg (fun p : Points k H C' ↦ p.toAlgHom x) hu
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, Points.toAlgHom_one_apply] at h ⊢
    have h2 := hr (u.toAlgHom x - algebraMap k C (counit x)) (by
      rw [map_sub, h, AlgHom.commutes, sub_self])
    rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h2
  have hcomm := fun {x y : Points k H B} ↦ mul_comm_of_pointsMap_eq_one (g := x) (h := y) hf
  -- the point has coordinates in the big cell
  obtain ⟨s, a, hsa, hs, ha⟩ := D.exists_cellPt_eq_of_pointsMap_eq_one hf
    (g := g * (D.tor τ)⁻¹) (by rw [map_mul, map_inv, hg, mul_inv_cancel])
  -- products of root elements
  let S : Points k H B → Prop := fun z ↦ ∃ (u : Points k H B₀) (v : Points k H B₁),
    pointsMap k H f₀ u = 1 ∧ pointsMap k H f₁ v = 1 ∧
      z = pointsMap k H r₀ u * (D.tor τ * pointsMap k H r₁ v * (D.tor τ)⁻¹)
  have hconj : ∀ {v : Points k H B₁}, pointsMap k H f₁ v = 1 →
      pointsMap k H f (D.tor τ * pointsMap k H r₁ v * (D.tor τ)⁻¹) = 1 := fun {v} hv ↦ by
    rw [map_mul, map_mul, hk h₁ hv, mul_one, map_inv, mul_inv_cancel]
  have hS : ∀ l : List ι, S (l.map fun i ↦ rootPoint (D.root i) (a i)).prod := by
    intro l
    induction l with
    | nil => exact ⟨1, 1, map_one _, map_one _, by simp⟩
    | cons i l ih =>
      obtain ⟨u, v, hu, hv, h⟩ := ih
      obtain ⟨b, c, hb, hc, habc⟩ := hτ i (a i) (ha i)
      have hx : ∀ {C C' : Type u} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
          {q : C →ₐ[k] C'} {b : C}, q b = 0 → pointsMap k H q (D.x i b) = 1 := by
        intro _ _ _ _ _ _ _ _ hb
        rw [D.map_x, hb, x, (D.isRootHom i).rootPoint_zero]
      refine ⟨D.x i b * u, D.x i c * v, by rw [map_mul, hx hb, hu, one_mul],
        by rw [map_mul, hx hc, hv, one_mul], ?_⟩
      have e : rootPoint (D.root i) (a i) = pointsMap k H r₀ (D.x i b) *
          (D.tor τ * pointsMap k H r₁ (D.x i c) * (D.tor τ)⁻¹) := by
        rw [D.map_x, D.map_x, D.tor_x, habc]
        exact (D.isRootHom i).rootPoint_add _ _
      rw [List.map_cons, List.prod_cons, h, e, map_mul, map_mul, mul_assoc,
        ← mul_assoc _ (pointsMap k H r₀ u), hcomm (hconj (hx hc)) (hk h₀ hu)]
      group
  obtain ⟨u, v, hu, hv, h⟩ := hS D.lneg
  obtain ⟨u', v', hu', hv', h'⟩ := hS D.lpos
  have hsk : pointsMap k H f (D.tor s) = 1 := by
    rw [D.map_tor, hs, tor, torusPoint_one]
  refine ⟨s * τ, (u * u')⁻¹, v * v', ?_, by rw [map_inv, map_mul, hu, hu', one_mul, inv_one],
    by rw [map_mul, hv, hv', one_mul], ?_⟩
  · rw [MonoidHom.comp_mul, hs, one_mul]
  · have hg' : g = D.cellPt s a * D.tor τ := by rw [hsa, inv_mul_cancel_right]
    have hst : D.tor (s * τ) = D.tor s * D.tor τ := torusPoint_mul _ _ _
    rw [hg', cellPt, cellPoint, h, h', hst, map_inv, map_mul, map_mul]
    have key : ∀ {U U' σ V V' : Points k H B}, pointsMap k H f U = 1 → pointsMap k H f U' = 1 →
        pointsMap k H f σ = 1 → pointsMap k H f V = 1 → pointsMap k H f V' = 1 →
          U * V * σ * (U' * V') = U * U' * (σ * (V * V')) := by
      intro U U' σ V V' hU hU' hσ hV hV'
      have h1 : pointsMap k H f (V * σ) = 1 := by rw [map_mul, hV, hσ, one_mul]
      rw [mul_assoc U, mul_assoc U, ← mul_assoc (V * σ), hcomm h1 hU', hcomm hV hσ]
      group
    change _ = _ * (_ * D.tor s * _ * _)
    rw [key (hk h₀ hu) (hk h₀ hu') hsk (hconj hv) (hconj hv')]
    group

end CellDatum

end HopfAlgebra

namespace ClassicalLanglands.BunG

open HopfAlgebra

section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The elements of an algebra over the dual numbers that reduce to zero. -/
theorem exists_inr_tmul_eq {z : TrivSqZeroExt k k ⊗[k] A}
    (hz : Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k A) z = 0) :
    ∃ a : A, z = TrivSqZeroExt.inr 1 ⊗ₜ a := by
  have h : ∀ z : TrivSqZeroExt k k ⊗[k] A, ∃ a b : A, z = 1 ⊗ₜ a + TrivSqZeroExt.inr 1 ⊗ₜ b := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul x a =>
      refine ⟨x.fst • a, x.snd • a, ?_⟩
      rw [← smul_tmul, ← smul_tmul, ← add_tmul]
      congr 1
      ext <;> simp
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by rw [tmul_add, tmul_add]; abel⟩
  obtain ⟨a, b, rfl⟩ := h z
  have h2 : (1 : k) ⊗ₜ[k] a = 0 := by simpa using hz
  have h3 : a = 0 := by simpa using congrArg (TensorProduct.lid k A) h2
  exact ⟨b, by rw [h3, tmul_zero, zero_add]⟩

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- **Points near the torus over the overlap of two charts.** A point of the group over `R'` that
reduces to a point of the torus over `R` is a point of the torus, up to points over the charts that
reduce to the unit, if the root line bundles have no first cohomology with values in the kernel. -/
theorem exists_tor_of_paramMap_eq {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {f : R' →ₐ[k] R} (hf : Function.Surjective f)
    (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) {τ : Multiplicative X →* R' ⊗[k] C.A}
    (hτ : ∀ i a, Algebra.TensorProduct.map f (AlgHom.id k C.A) a = 0 →
      ∃ b c, Algebra.TensorProduct.map f (AlgHom.id k C.A₀) b = 0 ∧
        Algebra.TensorProduct.map f (AlgHom.id k C.A₁) c = 0 ∧
          a = C.res₀ R' b + τ (ofAdd (D.P.root i)) * C.res₁ R' c)
    {g : Points k H (R' ⊗[k] C.A)} (hg : paramMap H C.A f g = paramMap H C.A f (D.tor τ)) :
    ∃ (τ' : Multiplicative X →* R' ⊗[k] C.A) (u₀ : Points k H (R' ⊗[k] C.A₀))
      (u₁ : Points k H (R' ⊗[k] C.A₁)),
      (∀ x, Algebra.TensorProduct.map f (AlgHom.id k C.A) (τ' x) =
        Algebra.TensorProduct.map f (AlgHom.id k C.A) (τ x)) ∧
      paramMap H C.A₀ f u₀ = 1 ∧ paramMap H C.A₁ f u₁ = 1 ∧
      D.tor τ' * pointsMap k H ((C.res₁ R').restrictScalars k) u₁ =
        pointsMap k H ((C.res₀ R').restrictScalars k) u₀ * g := by
  have h {A' : Type u} [CommRing A'] [Algebra k A'] (i : A' →ₐ[k] C.A) (b : R' ⊗[k] A')
      (hb : Algebra.TensorProduct.map f (AlgHom.id k A') b = 0) :
      Algebra.TensorProduct.map f (AlgHom.id k C.A)
        (Algebra.TensorProduct.map (AlgHom.id R' R') i b) = 0 := by
    rw [TwoChartTorsor.map_res, hb, map_zero]
  obtain ⟨τ', u₀, u₁, e, h₀, h₁, e'⟩ := D.exists_tor_mul_eq
    (f := Algebra.TensorProduct.map f (AlgHom.id k C.A))
    (f₀ := Algebra.TensorProduct.map f (AlgHom.id k C.A₀))
    (f₁ := Algebra.TensorProduct.map f (AlgHom.id k C.A₁))
    (r₀ := (C.res₀ R').restrictScalars k) (r₁ := (C.res₁ R').restrictScalars k)
    (TwoChartTorsor.ker_map_id_sq hf sq C.A) (h C.i₀) (h C.i₁) hτ hg
  exact ⟨τ', u₀, u₁, DFunLike.congr_fun e, h₀, h₁, e'⟩

/-- **The deformations come from the torus.** If the root line bundles of a torus bundle have no
first cohomology, then each deformation of the bundle of the group that it induces is glued by a
point of the torus. -/
theorem exists_tor_of_fst_eq {τ : Multiplicative X →* C.A}
    (hτ : ∀ i a, ∃ b c, a = C.i₀ b + τ (ofAdd (D.P.root i)) * C.i₁ c)
    {g : Points k H (TrivSqZeroExt k k ⊗[k] C.A)}
    (hg : paramMap H C.A (TrivSqZeroExt.fstHom k k k) g =
      pointsMap k H Algebra.TensorProduct.includeRight (D.tor τ)) :
    ∃ (τ' : Multiplicative X →* TrivSqZeroExt k k ⊗[k] C.A)
      (u₀ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₀))
      (u₁ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₁)),
      (∀ x, Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k C.A) (τ' x) =
        1 ⊗ₜ τ x) ∧
      paramMap H C.A₀ (TrivSqZeroExt.fstHom k k k) u₀ = 1 ∧
      paramMap H C.A₁ (TrivSqZeroExt.fstHom k k k) u₁ = 1 ∧
      D.tor τ' * pointsMap k H ((C.res₁ _).restrictScalars k) u₁ =
        pointsMap k H ((C.res₀ _).restrictScalars k) u₀ * g := by
  let i : C.A →ₐ[k] TrivSqZeroExt k k ⊗[k] C.A := Algebra.TensorProduct.includeRight
  have h₁ : paramMap H C.A (TrivSqZeroExt.fstHom k k k) (D.tor ((i : C.A →* _).comp τ)) =
      pointsMap k H Algebra.TensorProduct.includeRight (D.tor τ) := by
    rw [← D.map_tor, paramMap, pointsMap_pointsMap]
    exact congrArg (fun q ↦ pointsMap k H q (D.tor τ)) (AlgHom.ext fun a ↦ by simp [i])
  obtain ⟨τ', u₀, u₁, h, h₀, h₁, e⟩ := exists_tor_of_paramMap_eq D
    (f := TrivSqZeroExt.fstHom k k k) TrivSqZeroExt.fst_surjective
    (TwoChartTorsor.ker_fstHom_sq (k := k) k) (fun j a ha ↦ by
      obtain ⟨a, rfl⟩ := exists_inr_tmul_eq ha
      obtain ⟨b, c, rfl⟩ := hτ j a
      refine ⟨TrivSqZeroExt.inr 1 ⊗ₜ b, TrivSqZeroExt.inr 1 ⊗ₜ c, by simp, by simp, ?_⟩
      simp [i, tmul_add]) (hg.trans h₁.symm)
  exact ⟨τ', u₀, u₁, fun x ↦ (h x).trans (by simp [i]), h₀, h₁, e⟩

end ClassicalLanglands.BunG
