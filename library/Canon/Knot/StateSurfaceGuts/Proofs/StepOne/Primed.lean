/-
The planarity of fully compressed state systems.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Facial
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.PrimedSystem

/-!
# Fully compressed state systems are banded

A primed state system that cannot be compressed further is a system of clusters, and it is banded:
the polyhedra below the plane are planar.

Route: Futer–Kalfagianni–Purcell, §3 (prime polyhedra).  Departure: non-prime arcs are cuts of a
genus-zero map, and the forests are kept by counting.

## Main results

* `SkeinStructure.Guts.IsPrimed.isBanded`: the polyhedra below the plane are planar.
-/

open Equiv Equiv.Perm

namespace SkeinStructure.Guts.IsPrimed

variable {S γ N : Type*} {σ₀ σ τ : Perm S} {lo : S → γ} {node parent : S → N} {circ : N → γ}
  {nodeSide : N → Bool}

/-- **The polyhedra below the plane of a fully compressed system are planar.** -/
theorem isBanded [Finite S] (h : IsPrimed σ₀ σ τ lo)
    (hN : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b) (hτ : ∀ x, τ (τ x) = x) :
    (h.clusters hN hinj).IsBanded τ where
  lo_across g := by
    have := (h.vertices.le (⟨1, by simp⟩ : (σ * τ).SameCycle (τ g) ((σ * τ) (τ g)))).1
    rwa [mul_apply, hτ] at this
  next_across g := (h.vertices.le (⟨1, by simp⟩ : (σ * τ).SameCycle g ((σ * τ) g))).1.symm
  block_across g := Quotient.sound ((le_sup_right : _ ≤ pieces σ τ)
    (sameCycle_apply_left.2 SameCycle.rfl : τ.SameCycle (τ g) g))
  planar {a b a₁ b₁ a₂ b₂} hd hne hf h₁ h₂ := by
    classical
    by_contra h12
    have hab : σ.SameCycle a b := Quotient.exact hd
    have hv : ∀ {x y}, (h.clusters hN hinj).block y = (h.clusters hN hinj).block x →
        lo y = lo x → (σ * τ).SameCycle x y := fun hb hl =>
      h.vertices.ge ⟨hl.symm, Setoid.symm' _ (Quotient.exact hb)⟩
    have hl : ∀ {x y}, (σ * τ).SameCycle x y → lo x = lo y := fun e => (h.vertices.le e).1
    refine h.genusZero.false_of_crossing hab (Quotient.exact h₁.disc_eq)
      (Quotient.exact h₂.disc_eq) (fun e => h₁.disc_ne (Quotient.sound e).symm)
      (fun e => h₂.disc_ne (((h.clusters hN hinj).disc_succ a).trans (Quotient.sound e)).symm)
      (fun e => h12 (Quotient.sound e)) (hv h₁.block_eq h₁.lo_fst)
      (hv ((congrArg (h.clusters hN hinj).ball h₁.disc_eq.symm).trans
        (h₁.block_eq.trans (congrArg (h.clusters hN hinj).ball hd))) h₁.lo_snd)
      (hv h₂.block_eq h₂.lo_fst)
      (hv ((congrArg (h.clusters hN hinj).ball h₂.disc_eq.symm).trans (h₂.block_eq.trans
        (congrArg (h.clusters hN hinj).ball (((h.clusters hN hinj).disc_succ a).trans
          (hd.trans ((h.clusters hN hinj).disc_succ b).symm))))) h₂.lo_snd)
      (fun e => hne (hinj a b hab (hl e))) (fun e => ?_) (fun e => ?_) (fun e => ?_) fun e => ?_
    · exact (h.clusters hN hinj).lo_succ_ne a (hl e).symm
    · exact hf (Or.inl (hinj b (σ a) (hab.symm.trans (sameCycle_apply_right.2 SameCycle.rfl))
        (hl e)))
    · exact hf (Or.inr (hinj a (σ b) (hab.trans (sameCycle_apply_right.2 SameCycle.rfl)) (hl e)))
    · exact (h.clusters hN hinj).lo_succ_ne b (hl e).symm

/-- If every step of a relation joins two nodes in the upper ball, related slots lie on one upper
face. -/
theorem upRel_of_eqvGen [Finite S] (h : IsPrimed σ₀ σ τ lo)
    (hN : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b) {up : S → S → Prop}
    (hup : ∀ x y, up x y → (SimpleGraph.fromRel fun u v => ∃ a, u = node a ∧ v = parent a).Reachable
      (node x) (node y)) {x y : S} (hxy : Relation.EqvGen up x y) :
    (h.clusters hN hinj).UpRel x y := by
  induction hxy with
  | rel u v huv => simpa [Clusters.UpRel, Clusters.upper, clusters] using hup u v huv
  | refl u => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

end SkeinStructure.Guts.IsPrimed
