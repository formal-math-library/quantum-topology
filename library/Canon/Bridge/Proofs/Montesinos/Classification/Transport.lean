/-
Carrying a representation of one row group to another along an isomorphism.
-/
import Canon.Bridge.Proofs.Montesinos.Orientation.RowChain
import Canon.Bridge.Proofs.Montesinos.Orientation.RowValue

/-!
# Transport of a representation

An isomorphism of the groups of two closed rows that keeps parities and shadow sums carries a
representation over a chain to one over a second chain.  When the first group has no normal cyclic
subgroup outside its twist, the twist of the second goes to a power `a` of that of the first, the
turnings satisfy `a e' = e`, and the second sum of values is `-κ e'/a`.

## Main results

* `FibredBoundary.map_mem_involutions`, `FibredBoundary.exists_transported_chain`
-/

noncomputable section

open Diagram (RowGroup closedRow IsUniversalRowColouring)
open Diagram.RowGroup (top twist parity oddInvolutions)

namespace FibredBoundary

variable {κ : ℝ} {ξ : Line} {c : List (ℤ × ℤ)}

/-- The subgroup of the twist is normal. -/
theorem normal_zpowers_twist (c : List (ℤ × ℤ)) : (Subgroup.zpowers (twist c)).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff]
  refine Diagram.RowGroup.eq_top_of_mem (fun j => ?_) (Subgroup.le_normalizer
    (Subgroup.mem_zpowers _))
  set t := top j
  have ht : t * t = 1 := Diagram.RowGroup.top_mul_self j
  have hth : t * twist c * t⁻¹ = (twist c)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right ht]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc]
    exact Diagram.RowGroup.top_mul_twist_mul_self j
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    dsimp only
    rw [← conj_zpow, hth, inv_zpow']
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    dsimp only at hk ⊢
    have hy : y = t⁻¹ * twist c ^ k * t := by rw [hk]; group
    rw [hy, inv_eq_of_mul_eq_one_right ht, ← inv_zpow', ← hth, conj_zpow,
      inv_eq_of_mul_eq_one_right ht]

/-- A representation with the tops reversing involutions and the twist a translation sends odd
involutions into reversing involutions. -/
theorem map_mem_involutions (ρ : RowGroup c →* group κ ξ)
    (hρ : ∀ j, ρ (top j) ∈ (involutions κ ξ).carrier) {η : ℝ}
    (hη : ρ (twist c) = shift κ ξ η) :
    ∀ x ∈ (oddInvolutions c).carrier, ρ x ∈ (involutions κ ξ).carrier := by
  let S : Subgroup (RowGroup c) :=
    { carrier := {x | ∃ L, IsOver κ ξ (ρ x : Equiv.Perm (Line × ℝ)) L ∧
        ((parity c x = 1 ∧ 0 < areaFactor L) ∨
          (parity c x = Multiplicative.ofAdd 1 ∧ areaFactor L < 0))}
      one_mem' := ⟨1, by simpa using isOver_one κ ξ, Or.inl ⟨map_one _, by simp [areaFactor_one]⟩⟩
      mul_mem' := fun {x y} ⟨L, hL, hx⟩ ⟨L', hL', hy⟩ => by
        refine ⟨L * L', by simpa using hL.mul κ ξ hL', ?_⟩
        rw [areaFactor_mul, map_mul]
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hy with ⟨a', b'⟩ | ⟨a', b'⟩ <;> rw [a, a']
        · exact Or.inl ⟨one_mul _, mul_pos b b'⟩
        · exact Or.inr ⟨one_mul _, mul_neg_of_pos_of_neg b b'⟩
        · exact Or.inr ⟨mul_one _, mul_neg_of_neg_of_pos b b'⟩
        · exact Or.inl ⟨by decide, mul_pos_of_neg_of_neg b b'⟩
      inv_mem' := fun {x} ⟨L, hL, hx⟩ => by
        refine ⟨L⁻¹, by simpa using hL.inv κ ξ, ?_⟩
        have h : areaFactor L * areaFactor L⁻¹ = 1 := by
          rw [← areaFactor_mul, mul_inv_cancel, areaFactor_one]
        rw [map_inv]
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
        · exact Or.inl ⟨inv_one, pos_of_mul_pos_right (h ▸ one_pos) b.le⟩
        · refine Or.inr ⟨by decide, ?_⟩
          rcases lt_trichotomy (areaFactor L⁻¹) 0 with h' | h' | h'
          · exact h'
          · rw [h', mul_zero] at h; exact absurd h zero_ne_one
          · nlinarith }
  have hS : S = ⊤ := by
    refine Diagram.RowGroup.eq_top_of_mem (fun j => ?_) ?_
    · obtain ⟨L, hL, hd⟩ := (hρ j).2
      exact ⟨L, hL, Or.inr ⟨Diagram.RowGroup.parity_top j, hd⟩⟩
    · exact ⟨1, hη ▸ isOver_translation κ ξ η,
        Or.inl ⟨Diagram.RowGroup.parity_twist, by simp [areaFactor_one]⟩⟩
  rintro x ⟨hx, hodd⟩
  obtain ⟨L, hL, ⟨h1, -⟩ | ⟨-, hd⟩⟩ := (hS ▸ Subgroup.mem_top x : x ∈ S)
  · rw [hodd] at h1
    exact absurd h1 (by decide)
  · exact ⟨by rw [← map_mul, hx, map_one], L, hL, hd⟩

/-- **The transported chain.** -/
theorem exists_transported_chain {l l' : List (List ℤ)} {c' : List (ℤ × ℤ)} {hc : 0 < c.length}
    {hc' : 0 < c'.length} {C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions c)}
    {C₁ : (closedRow l').toUnoriented.Colouring (oddInvolutions c')}
    (h₀ : IsUniversalRowColouring l hc C₀) (h₁ : IsUniversalRowColouring l' hc' C₁)
    (hl : l.length = c.length) (hl' : l'.length = c'.length)
    (hq' : ∀ j : Fin c'.length, 1 ≤ c'[j].2)
    (f : RowGroup c' ≃* RowGroup c) (hf : ∀ x, parity c (f x) = parity c' x)
    (hvalue : ∀ (ρ : RowGroup c →* group κ ξ)
      (hρ : ∀ x ∈ (oddInvolutions c).carrier, ρ x ∈ (involutions κ ξ).carrier)
      (hρf : ∀ x ∈ (oddInvolutions c').carrier, ρ (f x) ∈ (involutions κ ξ).carrier),
      (shadow κ ξ).value (C₁.map (ρ.comp f.toMonoidHom) hρf) = (shadow κ ξ).value (C₀.map ρ hρ))
    (hnormal : ∀ x : RowGroup c, (Subgroup.zpowers x).Normal → x ∈ Subgroup.zpowers (twist c))
    {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line} {q : ℕ → ℕ}
    (h : IsReflectionChain c.length L P q) (ρ : RowGroup c →* group κ ξ)
    (hρ : ∀ j : Fin c.length,
      ρ (top j) ∈ (involutions κ ξ).carrier ∧ IsOver κ ξ (ρ (top j)) (L j))
    (hη : ρ (twist c) = fibre κ ξ) :
    ∃ (a : ℤ) (L' : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P' : ℕ → Line × Line) (q' : ℕ → ℕ),
      IsReflectionChain c'.length L' P' q' ∧ (∀ j : Fin c'.length, (q' j : ℤ) = c'[j].2) ∧
        (∀ j : Fin c'.length, IsOver κ ξ (ρ (f (top j))) (L' j)) ∧
        f (twist c') = twist c ^ a ∧
        (a : ℝ) * turningSum c'.length L' P' q' ξ = turningSum c.length L P q ξ ∧
        (a : ℝ) * ∑ j : Fin c'.length, (c'[j].1 : ℝ) / (c'[j].2 : ℝ) =
          -κ * turningSum c'.length L' P' q' ξ := by
  obtain ⟨a, ha⟩ : f (twist c') ∈ Subgroup.zpowers (twist c) := by
    refine hnormal _ ?_
    rw [show Subgroup.zpowers (f (twist c')) = (Subgroup.zpowers (twist c')).map f.toMonoidHom from
      (MonoidHom.map_zpowers f.toMonoidHom (twist c')).symm]
    exact (normal_zpowers_twist c').map f.toMonoidHom f.surjective
  dsimp only at ha
  have hM : ∀ x ∈ (oddInvolutions c).carrier, ρ x ∈ (involutions κ ξ).carrier :=
    map_mem_involutions ρ (fun j => (hρ j).1) hη
  have hMf : ∀ x ∈ (oddInvolutions c').carrier, ρ (f x) ∈ (involutions κ ξ).carrier := fun x hx =>
    hM _ ⟨by rw [← map_mul, hx.1, map_one], (hf x).trans hx.2⟩
  have hη' : (ρ.comp f.toMonoidHom) (twist c') = shift κ ξ a := by
    show ρ (f (twist c')) = _
    rw [← ha, map_zpow, hη, fibre, shift_zpow, mul_one]
  obtain ⟨L', P', q', h', hq'', hover⟩ := exists_chain_of_hom hc' hq' (ρ.comp f.toMonoidHom)
    (fun j => hMf _ (Diagram.RowGroup.top_mem j)) hη'
  refine ⟨a, L', P', q', h', hq'', hover, ha.symm, ?_, euler_eq_of_hom h' hq'' _ hover hη'⟩
  have e := hvalue ρ hM hMf
  rw [value_eq_turningSum h₁ hl' h' _ hMf hover hη',
    value_eq_turningSum h₀ hl h ρ hM (fun j => (hρ j).2) (hη.trans rfl)] at e
  linarith

end FibredBoundary

end
