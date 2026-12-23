/-
Lemmas only: the homology at every vertex of the cube of the designed grid.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CircleVertex
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedCrossing
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedKernel
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedPoint

/-!
# The vertices of the cube of the designed grid

In a state the weighted grid of the designed grid plus the sum of the scalars of the boxes has
free homology over the preimage of the deformed circles
(`FarFloer.KhovanovRank.exists_hasFreeHomology_vertex`): with one more variable for the marked
circle it is a crossingless grid whose relations are the kernel of the circles.  The number of
generators is the same in every state (`FarFloer.KhovanovRank.exists_hasFreeHomology_states`).
-/

open Finset Function MvPolynomial Grid Grid.BraidGrid

namespace FarFloer.KhovanovRank

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

section Naturality

variable {R R' : Type} [CommRing R] [CommRing R'] (y : Fin m → ℕ → R) (T : R) (φ : R →+* R')
  (b : Fin w.length → Bool)

/-- The weights of a state commute with a change of the coefficients. -/
theorem map_stateWeight (q : Fin (size w) × Fin (size w)) :
    φ (stateWeight w y T b q) = stateWeight w (fun k t => φ (y k t)) (φ T) b q := by
  simp only [stateWeight]
  split_ifs <;> simp [map_rowVar]

/-- The scalars of the boxes commute with a change of the coefficients. -/
theorem map_boxSum (t : Fin w.length) :
    φ (boxSum w y T b t) = boxSum w (fun k i => φ (y k i)) (φ T) b t := by
  have hbox : ∀ k, φ (boxVar w y T t k) = boxVar w (fun k i => φ (y k i)) (φ T) t k := fun k => by
    fin_cases k <;> simp [boxVar, map_rowVar]
  simp only [boxSum, map_add, hbox]

end Naturality

variable (p : (Braid.closureDiagram (flipWord w)).Edge)
  (s : (Braid.closureDiagram (flipWord w)).State)

section Vertex

variable {σ C : Type} [Finite σ] [Finite C]
  (ψ : MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Option C) (ZMod 2))
  (circ : (Braid.closureDiagram (flipWord w)).Edge → Option C)
  (y : (Braid.closureDiagram (flipWord w)).Edge → MvPolynomial σ (ZMod 2))
  (T : MvPolynomial σ (ZMod 2))
  (hy : HeightRelations w fun k t => y (arcAtHeight w k t))
  (hψT : ψ T = X none)
  (hψy : ∀ e, ψ (y e) = (circ e).elim 0 (fun c => X (some c)) + arcParity w p e • X none)
  (hcirc : Function.Surjective circ)
  (hiff : ∀ e e', circ e = circ e' ↔ (Braid.closureDiagram (flipWord w)).circleOf s e =
    (Braid.closureDiagram (flipWord w)).circleOf s e')
  (hp : circ p = none) (hyp : y p = 0)
  (hgen : Algebra.adjoin (ZMod 2) (insert T (Set.range y)) = ⊤)
  (hyhom : ∀ e, (y e).IsHomogeneous 1) (hThom : T.IsHomogeneous 1)
  (hψ : ∀ a, (ψ (X a)).IsHomogeneous 1) (hsurj : Surjective ψ)

include hy hψT hψy hcirc hiff hp hyp hgen hyhom hThom hψ hsurj in
/-- **The homology at a vertex.** -/
theorem exists_hasFreeHomology_vertex (hn : 2 ≤ size w) (S : SignAssignment (size w)) :
    ∃ (M : ℕ) (g : Fin M → Equiv.Perm (Fin (size w)) → MvPolynomial σ (ZMod 2)),
      M * 2 ^ (Nat.card σ - 1) = 2 ^ (size w - 1) ∧
      HasFreeHomology (Matrix.vecMulLinear
        (weightedMatrix S (stateWeight w (fun k t => y (arcAtHeight w k t)) T (stateBits w s)) +
          (∑ t, boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s) t) • 1))
        ((deformedIdeal (ZMod 2) C).comap ψ) g := by
  have hyl := heightRelations_arcLift w y hy
  have hlift : ∀ e, (arcLift (y e)).IsHomogeneous 1 := fun e =>
    (hyhom e).rename_isHomogeneous.add (isHomogeneous_X _ _)
  have hTl : (rename some T : MvPolynomial (Option σ) (ZMod 2)).IsHomogeneous 1 :=
    hThom.rename_isHomogeneous
  have hrow := exists_rowVar_eq w fun e => arcLift (y e)
  have hrowhom : ∀ x, (rowVar w (fun k t => arcLift (y (arcAtHeight w k t))) x).IsHomogeneous 1 :=
    fun x => by
    obtain ⟨e, he⟩ := hrow x
    rw [he]
    exact hlift e
  have hmark : ∀ q, slotDegree w (stateBits w s) q = 1 → ∃ u : MvPolynomial σ (ZMod 2),
      u.IsHomogeneous 1 ∧ stateWeight w (fun k t => arcLift (y (arcAtHeight w k t)))
        (rename some T) (stateBits w s) q = rename some u + X none := fun q h => by
    obtain ⟨e, he⟩ := hrow ((rowIdx w).symm q.2)
    rcases stateWeight_of_slotDegree_eq_one w (fun k t => arcLift (y (arcAtHeight w k t)))
      (rename some T) (stateBits w s) h with h' | h'
    · exact ⟨y e, hyhom e, by rw [h', he, arcLift]⟩
    · exact ⟨y e + T, (hyhom e).add hThom, by rw [h', he, arcLift, map_add, add_right_comm]⟩
  obtain ⟨M, g, hM, hg⟩ := exists_hasFreeHomology_pinned ψ hψ hsurj hn
    (isCrossingless_slotDegree w (stateBits w s))
    (stateWeight w (fun k t => arcLift (y (arcAtHeight w k t))) (rename some T) (stateBits w s)) S
    (fun q => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (slotDegree_le_one w (stateBits w s) q) with h | h
      · rw [h, stateWeight_of_slotDegree_eq_zero w _ _ _ h]
        exact isHomogeneous_one _ _
      · obtain ⟨u, hu, he⟩ := hmark q h
        rw [h, he]
        exact hu.rename_isHomogeneous.add (isHomogeneous_X _ _))
    (fun q h => by
      rw [stateWeight_of_slotDegree_eq_zero w _ _ _ h]
      exact isUnit_one)
    (fun q h => by
      obtain ⟨u, hu, he⟩ := hmark q h
      rw [he]
      exact unpinnedMap_rename_add_X_none_ne_zero ψ (Dowlin.isHomogeneous_map ψ hψ hu))
    (L := ∑ t, boxSum w (fun k t => arcLift (y (arcAtHeight w k t))) (rename some T)
      (stateBits w s) t)
    (IsHomogeneous.sum _ _ _ fun t _ => by
      have hbox : ∀ k, (boxVar w (fun k t => arcLift (y (arcAtHeight w k t))) (rename some T) t
          k).IsHomogeneous 1 := fun k => by
        fin_cases k <;>
          first
            | exact hrowhom _
            | exact (hrowhom _).add hTl
      exact ((hbox _).add (hbox _)).add hTl)
    (potential_stateWeight w _ _ hyl)
    (by
      rw [relationIdeal_stateWeight w _ _ hyl]
      exact Ideal.mem_sup_left (Ideal.sum_mem _ fun t _ => Ideal.subset_span ⟨t, rfl⟩))
    (relationIdeal_stateWeight_arcLift w p s ψ circ y T hy hψT hψy hcirc hiff hp hyp hgen)
  refine ⟨M, g, hM, ?_⟩
  have hpin : ∀ u, pinMap (ZMod 2) σ (arcLift u) = u := fun u => by
    rw [arcLift, map_add, pinMap_rename, pinMap_eq_zero_iff.2 (dvd_refl (X none)), add_zero]
  have hW : pinMap (ZMod 2) σ ∘ stateWeight w (fun k t => arcLift (y (arcAtHeight w k t)))
      (rename some T) (stateBits w s) =
      stateWeight w (fun k t => y (arcAtHeight w k t)) T (stateBits w s) := by
    funext q
    rw [comp_apply]
    refine (map_stateWeight w _ _ (pinMap (ZMod 2) σ).toRingHom _ q).trans ?_
    simp [hpin]
  have hL : pinMap (ZMod 2) σ (∑ t, boxSum w (fun k t => arcLift (y (arcAtHeight w k t)))
      (rename some T) (stateBits w s) t) =
      ∑ t, boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s) t := by
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    refine (map_boxSum w _ _ (pinMap (ZMod 2) σ).toRingHom _ t).trans ?_
    simp [hpin]
  rwa [hW, hL] at hg

end Vertex

/-- The weight of an arc is a linear form. -/
theorem isHomogeneous_arcVar (e : (Braid.closureDiagram (flipWord w)).Edge) :
    (arcVar w p e).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => by
    rw [smul_eq_C_mul]
    exact isHomogeneous_C_mul_X _ _

omit s in
/-- **The homology at all vertices**: one number of generators for all states. -/
theorem exists_hasFreeHomology_states (hn : 2 ≤ size w) (S : SignAssignment (size w)) :
    ∃ M, M * 2 ^ arcRank w p = 2 ^ (size w - 1) ∧
      ∀ (s : (Braid.closureDiagram (flipWord w)).State)
        (ψ : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
            c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p}) (ZMod 2)),
        ψ (X none) = X none →
        (∀ e, ψ (arcVar w p e) = (stateCircle w p s e).elim 0 (fun c => X (some c)) +
          if parityBit w p e then X none else 0) →
        (∀ a, (ψ (X a)).IsHomogeneous 1) → Surjective ψ →
        ∃ g : Fin M → Equiv.Perm (Fin (size w)) →
            MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2),
          HasFreeHomology (Matrix.vecMulLinear
            (weightedMatrix S (stateWeight w (arcHeight w p) (X none) (stateBits w s)) +
              (∑ t, boxSum w (arcHeight w p) (X none) (stateBits w s) t) • 1))
            ((deformedIdeal (ZMod 2) _).comap ψ) g := by
  have hcard : Nat.card (Option (Fin (arcRank w p))) - 1 = arcRank w p := by
    simp
  have key : ∀ (s : (Braid.closureDiagram (flipWord w)).State)
      (ψ : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
          c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p}) (ZMod 2)),
      ψ (X none) = X none →
      (∀ e, ψ (arcVar w p e) = (stateCircle w p s e).elim 0 (fun c => X (some c)) +
        if parityBit w p e then X none else 0) →
      (∀ a, (ψ (X a)).IsHomogeneous 1) → Surjective ψ →
      ∃ (M : ℕ) (g : Fin M → Equiv.Perm (Fin (size w)) →
          MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2)),
        M * 2 ^ arcRank w p = 2 ^ (size w - 1) ∧
        HasFreeHomology (Matrix.vecMulLinear
          (weightedMatrix S (stateWeight w (arcHeight w p) (X none) (stateBits w s)) +
            (∑ t, boxSum w (arcHeight w p) (X none) (stateBits w s) t) • 1))
          ((deformedIdeal (ZMod 2) _).comap ψ) g := fun s ψ hψT hψy hψ hsurj => by
    obtain ⟨M, g, hM, hg⟩ := exists_hasFreeHomology_vertex w p s ψ (stateCircle w p s) (arcVar w p)
      (X none) (heightRelations_arcVar w p) hψT (fun e => by rw [hψy, arcParity_smul])
      (stateCircle_surjective w p s) (fun e e' => stateCircle_eq_iff w p s)
      (stateCircle_self w p s) (arcVar_self w p) (adjoin_arcVar w p) (isHomogeneous_arcVar w p)
      (isHomogeneous_X _ _) hψ hsurj hn S
    exact ⟨M, g, hcard ▸ hM, hg⟩
  obtain ⟨ψ₀, h₁, h₂, h₃, h₄⟩ := exists_stateMap w p fun _ => false
  obtain ⟨M, -, hM, -⟩ := key _ ψ₀ h₁ h₂ h₃ h₄
  refine ⟨M, hM, fun s ψ hψT hψy hψ hsurj => ?_⟩
  obtain ⟨M', g, hM', hg⟩ := key s ψ hψT hψy hψ hsurj
  obtain rfl : M' = M := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (hM'.trans hM.symm)
  exact ⟨g, hg⟩

end FarFloer.KhovanovRank
