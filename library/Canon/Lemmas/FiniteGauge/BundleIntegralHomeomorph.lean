/-
The integral over flat bundles is carried along a homeomorphism.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# The integral over flat bundles along a homeomorphism

A homeomorphism `e : X ≃ₜ Y` carries the path transports on `X` to those on `Y`, by pull-back
along its inverse, and the gauge transformations of `X` to those of `Y`, by composition with
its inverse.  So the integral over the flat bundles on `Y` of a gauge invariant function is
the integral over the flat bundles on `X` of its pull-back.

## Main results

* `PathTransport.comap_symm_comap`, `PathTransport.comap_comap_symm`: pulling back along a
  homeomorphism and along its inverse are inverse to each other.
* `FiniteGauge.comapHomeomorphEquiv`: the bijection between the path transports on `X` whose
  pull-back lies in a set `C` and the elements of `C`.
* `FiniteGauge.stabilizerEquivComap`: the bijection between the gauge transformations that fix
  a path transport and those that fix its pull-back.
* `FiniteGauge.bundleIntegral_comap_homeomorph`: the integral over bundles along a
  homeomorphism.
-/

open Set

noncomputable section

namespace PathTransport

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v} [Group G]

/-- Pulling a path transport back along the inverse of a homeomorphism and then along the
homeomorphism gives it back. -/
theorem comap_symm_comap (e : X ≃ₜ Y) (ρ : PathTransport X G) :
    (ρ.comap (e.symm : C(Y, X))).comap (e : C(X, Y)) = ρ :=
  ext' fun γ => toFun_congr ρ _ γ fun t => e.symm_apply_apply (γ t)

/-- Pulling a path transport back along a homeomorphism and then along its inverse gives it
back. -/
theorem comap_comap_symm (e : X ≃ₜ Y) (τ : PathTransport Y G) :
    (τ.comap (e : C(X, Y))).comap (e.symm : C(Y, X)) = τ :=
  ext' fun γ => toFun_congr τ _ γ fun t => e.apply_symm_apply (γ t)

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a homeomorphism `e : X ≃ₜ Y` and a set `C` of path transports on `Y`, the path
transports on `X` whose pull-back along the inverse of `e` lies in `C` correspond to the
elements of `C`, by this pull-back. -/
def comapHomeomorphEquiv (e : X ≃ₜ Y) (C : Set (PathTransport Y G)) :
    {ρ : PathTransport X G | ρ.comap (e.symm : C(Y, X)) ∈ C} ≃ C where
  toFun ρ := ⟨ρ.1.comap (e.symm : C(Y, X)), ρ.2⟩
  invFun τ := ⟨τ.1.comap (e : C(X, Y)), by
    change (τ.1.comap (e : C(X, Y))).comap (e.symm : C(Y, X)) ∈ C
    rw [PathTransport.comap_comap_symm]
    exact τ.2⟩
  left_inv ρ := Subtype.ext (PathTransport.comap_symm_comap e ρ.1)
  right_inv τ := Subtype.ext (PathTransport.comap_comap_symm e τ.1)

/-- Two path transports on `X` are gauge equivalent relative to the preimage of `B` under a
homeomorphism `e : X ≃ₜ Y` exactly when their pull-backs along the inverse of `e` are gauge
equivalent relative to `B`. -/
theorem gaugeSetoid_comapHomeomorphEquiv (e : X ≃ₜ Y) (B : Set Y) (C : Set (PathTransport Y G))
    (ρ ρ' : {ρ : PathTransport X G | ρ.comap (e.symm : C(Y, X)) ∈ C}) :
    (gaugeSetoid (e ⁻¹' B) _).r ρ ρ' ↔
      (gaugeSetoid B C).r (comapHomeomorphEquiv e C ρ) (comapHomeomorphEquiv e C ρ') := by
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k ∘ e.symm, fun y hy => hk _ ?_, ?_⟩
    · rw [mem_preimage, e.apply_symm_apply]
      exact hy
    · change ρ'.1.comap (e.symm : C(Y, X)) = _
      rw [h]
      rfl
  · rintro ⟨k, hk, h⟩
    refine ⟨k ∘ e, fun x hx => hk _ hx, ?_⟩
    have h' : ρ'.1.comap (e.symm : C(Y, X)) = (ρ.1.comap (e.symm : C(Y, X))).gauge k := h
    rw [← PathTransport.comap_symm_comap e ρ'.1, h', PathTransport.comap_gauge,
      PathTransport.comap_symm_comap]
    rfl

/-- The gauge transformations of `X` that are `1` on the preimage of `B` under a homeomorphism
`e : X ≃ₜ Y` and leave a path transport unchanged correspond, by composition with the inverse
of `e`, to the gauge transformations of `Y` that are `1` on `B` and leave its pull-back along
the inverse of `e` unchanged. -/
def stabilizerEquivComap (e : X ≃ₜ Y) (B : Set Y) (ρ : PathTransport X G) :
    {k : X → G // (∀ x ∈ e ⁻¹' B, k x = 1) ∧ ρ.gauge k = ρ} ≃
      {k : Y → G // (∀ y ∈ B, k y = 1) ∧
        (ρ.comap (e.symm : C(Y, X))).gauge k = ρ.comap (e.symm : C(Y, X))} where
  toFun k := ⟨k.1 ∘ e.symm, fun y hy => k.2.1 _ (by
      rw [mem_preimage, e.apply_symm_apply]
      exact hy), by
    have h : (ρ.gauge k.1).comap (e.symm : C(Y, X)) = ρ.comap (e.symm : C(Y, X)) := by
      rw [k.2.2]
    exact h⟩
  invFun k := ⟨k.1 ∘ e, fun x hx => k.2.1 _ hx, by
    have h : ((ρ.comap (e.symm : C(Y, X))).gauge k.1).comap (e : C(X, Y)) = ρ := by
      rw [k.2.2, PathTransport.comap_symm_comap]
    rw [PathTransport.comap_gauge, PathTransport.comap_symm_comap] at h
    exact h⟩
  left_inv k := Subtype.ext (funext fun x => congrArg k.1 (e.symm_apply_apply x))
  right_inv k := Subtype.ext (funext fun y => congrArg k.1 (e.apply_symm_apply y))

/-- **The integral over flat bundles along a homeomorphism.**  Let `e : X ≃ₜ Y` be a
homeomorphism, `C` a set of path transports on `Y` and `F` a function on the path transports
on `Y` which takes the same value on two elements of `C` that differ by a gauge transformation
trivial on `B`.  Then the integral of `F` over the bundles in `C`, with the gauge fixed on `B`,
is the integral, over the bundles on `X` whose pull-back along the inverse of `e` lies in `C`
and with the gauge fixed on the preimage of `B`, of the function `F` of the pull-back. -/
theorem bundleIntegral_comap_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (B : Set Y) (C : Set (PathTransport Y G)) (F : PathTransport Y G → ℂ)
    (hF : ∀ (ρ : PathTransport Y G) (k : Y → G), ρ ∈ C → ρ.gauge k ∈ C →
      (∀ y ∈ B, k y = 1) → F (ρ.gauge k) = F ρ) :
    bundleIntegral (e ⁻¹' B) {ρ : PathTransport X G | ρ.comap (e.symm : C(Y, X)) ∈ C}
        (fun ρ => F (ρ.comap (e.symm : C(Y, X)))) = bundleIntegral B C F := by
  set φ : Quotient (gaugeSetoid (e ⁻¹' B)
      {ρ : PathTransport X G | ρ.comap (e.symm : C(Y, X)) ∈ C}) ≃ Quotient (gaugeSetoid B C) :=
    Quotient.congr (comapHomeomorphEquiv e C) (gaugeSetoid_comapHomeomorphEquiv e B C) with hφ
  rw [bundleIntegral_eq_finsum_of_rep B C F hF
    (fun c => comapHomeomorphEquiv e C (φ.symm c).out) fun c => ?_]
  · rw [← finsum_comp_equiv φ]
    unfold bundleIntegral
    refine finsum_congr fun c => ?_
    simp only [Equiv.symm_apply_apply]
    rw [Nat.card_congr (stabilizerEquivComap e B c.out.1)]
    rfl
  · have h : φ (Quotient.mk _ (φ.symm c).out) = c := by
      rw [Quotient.out_eq, Equiv.apply_symm_apply]
    exact h

end FiniteGauge
