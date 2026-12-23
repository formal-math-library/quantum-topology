/-
The weights of deformed functions.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram

/-!
# The weights of deformed functions

The coordinates of a chain at a word are homogeneous, with weights that do not see the
deformation, and they determine the maps out of the ring of an intersection of charts.  Hence a
function on `Y_n` without `ε` has the same weights among the deformed functions in every
direction.

## Main results

* `CautisKamnitzer.IsWeightCoaction.apply_coord`: the coordinates are homogeneous.
* `CautisKamnitzer.deformedCoaction_inl`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
  Submodule

namespace CautisKamnitzer

open Chain

variable {A : Type} [CommRing A] {N n : ℕ} {w : ℕ → Fin 2} {hn : n ≤ N}
  {L : ℕ → Submodule A (Fin 2 × Fin N → A)} {t : Fin n → A}

/-- A scaling carries coordinates to the scaled ones. -/
theorem HasStepCoords.scale (h : HasStepCoords w hn L t) (u : Fin 2 × Fin N → Aˣ) :
    HasStepCoords w hn (fun k => (L k).map (scaleEquiv u).toLinearMap) fun i =>
      ((u (top (isStack_stack w (i.2.trans_le hn)) (w i)))⁻¹ : Aˣ) *
        ((u (top (isStack_stack w (i.2.trans_le hn)) (1 - w i)) : A) * t i) := fun i => by
  obtain ⟨v, hv, h0, h1, ht⟩ := h i
  refine ⟨(((u (top (isStack_stack w (i.2.trans_le hn)) (w i)))⁻¹ : Aˣ) : A) • scaleEquiv u v,
    smul_mem _ _ (mem_map_of_mem hv), funext fun l => ?_, ?_, ?_⟩
  · have := congrFun h0 l
    simp only [Function.comp_apply, Pi.zero_apply] at this ⊢
    simp [scaleEquiv_apply, this]
  · simp [scaleEquiv_apply, h1]
  · simp [scaleEquiv_apply, ht]

/-- **The coordinates are homogeneous.** -/
theorem IsWeightCoaction.apply_coord [Algebra ℂ A] {e : Fin 2 × Fin N → ℤ} {d : ℤ} {η : A}
    {ρ : A →ₐ[ℂ] A[T;T⁻¹]} (hρ : IsWeightCoaction e d η L n ρ) (hL : IsStackFramed w hn L)
    (ht : HasStepCoords w hn L t) (i : Fin n) :
    ρ (t i) = C (t i) * T (e (top (isStack_stack w (i.2.trans_le hn)) (1 - w i)) -
      e (top (isStack_stack w (i.2.trans_le hn)) (w i))) := by
  let u : Fin 2 × Fin N → (A[T;T⁻¹])ˣ := fun p => unitT A ^ e p
  let K := fun k => coordMap ρ.toRingHom (L k)
  have hK : IsStackFramed w hn K := fun k hk => by
    obtain ⟨M, hM⟩ := hL k hk
    exact ⟨_, hM.coordMap ρ.toRingHom⟩
  have h1 : HasStepCoords w hn K _ := ht.map ρ.toRingHom
  have h2 := (ht.map (C : A →+* A[T;T⁻¹])).scale u
  have h3 : HasStepCoords w hn K _ := fun j => by
    obtain ⟨v, hv, hr⟩ := h2 j
    exact ⟨v, (hρ.2 ((j : ℕ) + 1) j.2).ge hv, hr⟩
  refine (congrFun (HasStepCoords.unique hK h1 h3) i).trans ?_
  simp only [u, Function.comp_apply, ← zpow_neg, coe_unitT_zpow]
  rw [← mul_assoc, mul_comm, ← T_add, neg_add_eq_sub]

variable (hn : n < N) (c : Fin n → ℂ)

/-- The coordinates at the word determine the maps out of the ring of an intersection. -/
theorem chartOverlap_algHom_ext {B : Type} [CommRing B] [Algebra ℂ B] {U : ChartSet n}
    {φ ψ : chartOverlap hn.le U →ₐ[ℂ] B}
    (h : ∀ i, φ (chartWordCoords hn U i) = ψ (chartWordCoords hn U i)) : φ = ψ := by
  refine (isUniversalFor_chartChain hn.le U).algHom_ext (Chain.ext (funext fun i => ?_))
  rw [← member_eq_space _ i.2, ← member_eq_space _ i.2, member_map, member_map]
  have hf (f : chartOverlap hn.le U →ₐ[ℂ] B) : IsStackFramed (chartWord U) hn.le
      fun k => coordMap f.toRingHom ((chartChain hn.le U).member k) := fun k hk => by
    obtain ⟨M, hM⟩ := isStackFramed_chartChain hn U k hk
    exact ⟨_, hM.coordMap f.toRingHom⟩
  have hd (f : chartOverlap hn.le U →ₐ[ℂ] B) : IsDeformedChain n (fun _ => (0 : B))
      fun k => coordMap f.toRingHom ((chartChain hn.le U).member k) := by
    have := (chartChain hn.le U).isDeformedChain_member.map f.toRingHom
    rwa [show (fun _ : ℕ => f.toRingHom (0 : chartOverlap hn.le U)) = fun _ => (0 : B) from
      funext fun _ => map_zero _] at this
  refine (hd φ).eq_of_hasStepCoords (hd ψ) (hf φ) (hf ψ)
    ((hasStepCoords_chartWordCoords hn U).map φ.toRingHom) ?_ (Nat.le_of_lt_succ i.2)
  rw [show φ.toRingHom ∘ chartWordCoords hn U = ψ.toRingHom ∘ chartWordCoords hn U from funext h]
  exact (hasStepCoords_chartWordCoords hn U).map ψ.toRingHom

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- **Without `ε` the torus acts as on `Y_n`.** -/
theorem deformedCoaction_inl (U : ChartSet n) (r : chartOverlap hn.le U) :
    deformedCoaction hn c d w U (inl r) =
      mapCoeff (inlAlgHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U))
        (chartCoaction hn.le d w U r) := by
  let ι := inlAlgHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)
  refine DFunLike.congr_fun (chartOverlap_algHom_ext hn
    (φ := (deformedCoaction hn c d w U).comp ι)
    (ψ := (mapCoeff ι).comp (chartCoaction hn.le d w U)) fun i => ?_) r
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    (isWeightCoaction_member (he := isWeight_neg_torusWeight d w)
      (chartCoaction_spec hn.le d w U).1).apply_coord (isStackFramed_chartChain hn U)
        (hasStepCoords_chartWordCoords hn U), mapCoeff_C_mul_T]
  exact (isWeightCoaction_deformedCoaction hn c d w U).apply_coord
    (chartDeformedChain_spec hn c U).2.1 (chartDeformedChain_spec hn c U).2.2 i

end CautisKamnitzer

end
