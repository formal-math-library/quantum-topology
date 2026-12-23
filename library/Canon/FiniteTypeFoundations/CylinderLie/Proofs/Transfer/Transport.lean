/-
Surgeries along claspers carried by homeomorphisms of cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.AtlasUnique.Main
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.CubeCut
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeTurn
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Carrying surgeries along homeomorphisms

A compactly supported homeomorphism of a piece of a cobordism extends to the cobordism and fixes
its boundary, so surgery along a family of solid tori and along their image give the same results.
Hence the result of surgery on a clasper does not depend on the system of solid tori around it,
and surgeries of degree `k` pass to equivalent cobordisms.

## Main results

* `FiniteTypeFoundations.Cobordism.InteriorPiece.exists_homeomorph_extend`.
* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.of_isSurgeryTube`: any system of solid tori.
* `FiniteTypeFoundations.Cobordism.IsYkSurgery.of_equivalent`.
-/

open Set Metric Topology TopManifold Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cobordism

open FiniteTypeFoundations.LocalDegree

variable {g f : ℕ} {M : Cobordism g f}

/-- A compactly supported homeomorphism of a piece extends to the cobordism, fixing the
parametrised boundary. -/
theorem InteriorPiece.exists_homeomorph_extend (P : M.InteriorPiece)
    (r : P.space.carrier ≃ₜ P.space.carrier) {K : Set P.space.carrier} (hK : IsCompact K)
    (hr : ∀ x ∉ K, r x = x) :
    ∃ ψ : M.carrier ≃ₜ M.carrier, (∀ x, ψ (P.map x) = P.map (r x)) ∧
      (∀ y ∉ P.map '' K, ψ y = y) ∧ ∀ p, ψ (M.param p) = M.param p := by
  have := M.isTopologicalManifold.t2Space
  obtain ⟨ψ, h₁, h₂⟩ := Canon.exists_homeomorph_extend P.isOrientedPiece.1 r hK hr
  exact ⟨ψ, h₁, h₂, fun p => h₂ _ fun ⟨x, _, e⟩ => P.map_notMem_range x ⟨p, e.symm⟩⟩

variable {P : M.InteriorPiece} {N : Cobordism g f}

/-- Surgery along solid tori carried by a compactly supported homeomorphism of the piece. -/
theorem IsSurgeryAlong.comp_support {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier}
    (h : M.IsSurgeryAlong P κ N) (r : P.space.carrier ≃ₜ P.space.carrier)
    {K : Set P.space.carrier} (hK : IsCompact K) (hr : ∀ x ∉ K, r x = x) :
    M.IsSurgeryAlong P (fun i => r ∘ κ i) N := by
  obtain ⟨ψ, h₁, -, h₃⟩ := P.exists_homeomorph_extend r hK hr
  have h' := IsSurgeryRelBoundary.transport h ψ (Homeomorph.refl _)
    (n := M.param) (n' := N.param) fun z => ⟨z, (h₃ z).symm, rfl⟩
  exact h'.congr fun i q _ => (h₁ _).symm

/-- **The result of surgery along a clasper does not depend on the solid tori around it.** -/
theorem IsSurgeryAlong.of_isSurgeryTube {G : GraphClasper P.space.orientation
      (∅ : Set P.space.carrier)} {U U' : Set P.space.carrier}
    {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : G.IsSurgeryTube U κ) (hκ' : G.IsSurgeryTube U' κ') (h : M.IsSurgeryAlong P κ N) :
    M.IsSurgeryAlong P κ' N := by
  obtain ⟨Ψ, e, S, ⟨ψ, -, -, -, -, hψ1, C, hC, -, hfix⟩, hval⟩ := hκ.exists_push hκ'
  have h₁ := h.comp_support Ψ.toHomeomorph hC fun x hx => (hψ1 x).symm.trans (hfix 1 x hx)
  have h₂ : IsSurgeryRelBoundary (fun z => P.map ∘ κ' (e z)) M.param N.param := by
    refine ((IsSurgeryRelBoundary.turn h₁ S).congr fun z q hq => ?_)
    show P.map (κ' (e z) q) = P.map (Ψ (κ z (turn (S z) q)))
    have h1 : ‖(turn (S z) q).2‖ ≤ 1 := (mem_ball_zero_iff.1 (turn_mem_tube hq).2).le
    rw [← Prod.mk.eta (p := turn (S z) q), hval z _ _ h1, Prod.mk.eta, turn_turn]
  exact (h₂.reindex e.symm).congr fun z q _ => by simp

/-- **Surgeries of degree `k` pass to equivalent cobordisms.** -/
theorem IsYkSurgery.of_equivalent {k : ℕ} {M' : Cobordism g f} (h : M.IsYkSurgery k N)
    (e : M.Equivalent M') : M'.IsYkSurgery k N := by
  obtain ⟨F, hF, ho⟩ := e
  obtain ⟨P, G, hc, ha, hk, U, κ, hκ, hs⟩ := h
  have hM := M.isTopologicalManifold
  have hi := hM.isOpen_manifoldInterior
  have hemb : IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict F) :=
    F.isOpenEmbedding.comp hi.isOpenEmbedding_subtypeVal
  refine ⟨P.comp (N := M') hemb ((preservesOn_iff hM M'.isTopologicalManifold hi hemb).2
    fun x _ hx => (preservesOn_iff hM M'.isTopologicalManifold isOpen_univ
      (F.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 ho x trivial hx),
    G, hc, ha, hk, U, κ, hκ, ?_⟩
  exact IsSurgeryRelBoundary.transport hs F (Homeomorph.refl _) fun z => ⟨z, (hF z).symm, rfl⟩

end FiniteTypeFoundations.Cobordism

end
