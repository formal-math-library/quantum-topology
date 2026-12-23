/-
Planarity of the half turns of a tangle code with four end points.
-/
import Canon.Lemmas.Diagram.RationalTanglePlanar

/-!
# Half turns of a planar pairing with four end points

A tangle diagram with four ends is turned by a half turn about the axis perpendicular to its
plane, or about the horizontal axis in its plane.  Both half turns rename the darts of the
diagram: the first exchanges the end points NW, SE and NE, SW; the second exchanges NW, SW and
NE, SE and reverses the order of the four ends at every crossing.  This file proves that the
renamed pairing is again the pairing of a diagram drawn in the strip
(`TangleB.PD.isPlanar_turnZ`, `TangleB.PD.isPlanar_turnX`).  The first half turn commutes with
the turn about the vertices; the second carries it to its inverse, and a combinatorial map has
face potentials when its mirror image has (`CombinatorialMapB.HasFacePotentials.symm`).
-/

namespace CombinatorialMapB

variable {X : Type*} [Fintype X]

/-- **The mirror image of a map of genus zero has genus zero**: if every one-cycle of the map with
rotation `ρ` and pairing `e` has a face potential, so has every one-cycle of the map with the
inverse rotation. -/
theorem HasFacePotentials.symm {ρ : Equiv.Perm X} {e : X → X} (he : ∀ d, e (e d) = d)
    (h : HasFacePotentials ρ e) : HasFacePotentials ρ.symm e := by
  intro z hz
  obtain ⟨g, hg1, hg2⟩ := h z ⟨hz.1, fun u hu => hz.2 u fun d => by
    show u (ρ.symm d) = u d
    rw [← hu (ρ.symm d), Equiv.apply_symm_apply]⟩
  refine ⟨fun d => -g (e d), fun d => ?_, fun d => ?_⟩
  · show -g (e (ρ.symm (e d))) = -g (e d)
    have h1 := hg1 (e (ρ.symm (e d)))
    rw [he, Equiv.apply_symm_apply] at h1
    rw [← h1]
  · show z d = -g (e d) - -g (e (e d))
    rw [he, hg2 d]
    ring

end CombinatorialMapB

open CombinatorialMapB

namespace TangleB

namespace PD

variable {n : ℕ}

/-- The half turn about the axis perpendicular to the plane keeps the turn about the vertices. -/
private theorem rotPerm_turnZ : ∀ p : Fin 2 ⊕ Fin 2,
    (boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm (boundaryEquiv 2 2
      (Sum.elim (fun k => Sum.inr (1 - k)) (fun k => Sum.inl (1 - k)) p))) =
    Sum.elim (fun k => Sum.inr (1 - k)) (fun k => Sum.inl (1 - k))
      ((boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm (boundaryEquiv 2 2 p))) := by
  decide

/-- The half turn about the horizontal axis reverses the turn about the region outside the
strip. -/
private theorem rotPerm_turnX : ∀ p : Fin 2 ⊕ Fin 2,
    (boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm (boundaryEquiv 2 2
      (Sum.swap ((boundaryEquiv 2 2).symm ((finRotate (2 + 2)).symm (boundaryEquiv 2 2 p)))))) =
    Sum.swap p := by
  decide

/-- **The half turn about the axis perpendicular to the plane keeps a pairing planar.**  Let `σ`
pair the darts of `n` crossings and four end points as in a diagram drawn in the strip.  The
pairing with the end points NW, SE and NE, SW exchanged is that of a diagram drawn in the
strip. -/
theorem isPlanar_turnZ
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d) (h : IsPlanar σ) :
    IsPlanar fun d =>
      Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k))
        (σ (Sum.map id (Sum.elim (fun k => Sum.inr (1 - k)) fun k => Sum.inl (1 - k)) d)) := by
  have hρ : ∀ d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      Sum.map id (Sum.elim (fun k : Fin 2 => (Sum.inr (1 - k) : Fin 2 ⊕ Fin 2))
        fun k => Sum.inl (1 - k))
      (Sum.map id (Sum.elim (fun k : Fin 2 => (Sum.inr (1 - k) : Fin 2 ⊕ Fin 2))
        fun k => Sum.inl (1 - k)) d) = d := by
    rintro (d | k | k) <;> simp
  refine (isPlanar_iff_hasFacePotentials (fun d => by simp only [hρ, hσ])
    (fun d hd => hσ' _ (by rw [← hρ (σ _), hd]))).2
    (((isPlanar_iff_hasFacePotentials hσ hσ').1 h).of_equiv ⟨_, _, hρ, hρ⟩ (fun d => ?_)
      fun d => ?_)
  · rcases d with x | p
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, id_eq, rotPerm_apply_inl]
    · exact congrArg Sum.inr (rotPerm_turnZ p)
  · show Sum.map id _ (σ (Sum.map id _ (Sum.map id _ d))) = _
    rw [hρ]
    rfl

/-- **The half turn about the horizontal axis keeps a pairing planar.**  Let `σ` pair the darts
of `n` crossings and four end points as in a diagram drawn in the strip.  The pairing with the
end points NW, SW and NE, SE exchanged and with the four ends at every crossing in the opposite
order is that of a diagram drawn in the strip. -/
theorem isPlanar_turnX
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d) (h : IsPlanar σ) :
    IsPlanar fun d =>
      Sum.map (Prod.map id Neg.neg) Sum.swap (σ (Sum.map (Prod.map id Neg.neg) Sum.swap d)) := by
  have hρ : ∀ d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      Sum.map (Prod.map id Neg.neg) Sum.swap (Sum.map (Prod.map id Neg.neg) Sum.swap d) = d := by
    rintro (⟨c, i⟩ | k | k) <;> simp
  refine (isPlanar_iff_hasFacePotentials (fun d => by simp only [hρ, hσ])
    (fun d hd => hσ' _ (by rw [← hρ (σ _), hd]))).2
    ((((isPlanar_iff_hasFacePotentials hσ hσ').1 h).symm hσ).of_equiv ⟨_, _, hρ, hρ⟩
      (fun d => ?_) fun d => ?_)
  · obtain ⟨d', rfl⟩ : ∃ d', d = rotPerm n 2 2 d' := ⟨_, ((rotPerm n 2 2).apply_symm_apply d).symm⟩
    rw [Equiv.symm_apply_apply]
    rcases d' with ⟨c, i⟩ | p
    · rw [rotPerm_apply_inl]
      show rotPerm n 2 2 (Sum.inl (c, -(i + 1))) = Sum.inl (c, -i)
      rw [rotPerm_apply_inl]
      exact congrArg (fun j => Sum.inl (c, j)) (by ring)
    · exact congrArg Sum.inr (rotPerm_turnX p)
  · show Sum.map _ _ (σ (Sum.map _ _ (Sum.map _ _ d))) = _
    rw [hρ]
    rfl

end PD

end TangleB
