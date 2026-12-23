/-
The manifold of a fundamental shadow link is glued from 3-spheres without four balls.
-/
import Canon.Lemmas.Checks.ShadowLink.Block
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres

/-!
# The manifold of a fundamental shadow link

The source cuts the manifold `N` of a fundamental shadow link into one block for each vertex of the
graph, glued along their boundary spheres.  A block is the 3-sphere without four open balls.  The
space of the library is proved to be such a union: the sphere at each end of an edge is glued to
the one at its other end, and no other points are identified.

## Main results

* `Checks.ShadowLinkBlocks.exists_gluing`: the decomposition.
-/

open Metric Set Topology
open FundamentalShadowLink (Block)

noncomputable section

namespace Checks.ShadowLinkBlocks

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- **The manifold is made of the source's blocks**: it is the union of `g` copies of the 3-sphere
without the interiors of four disjoint balls, where the boundary sphere at each end of an edge is
glued to the one at the other end, and nothing else is glued. -/
theorem exists_gluing : ∃ (β : Fin 4 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : Fin g × ↥(⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ → D.Space),
    (∀ i, IsEmbedding (β i)) ∧ (Pairwise fun i j => Disjoint (range (β i)) (range (β j))) ∧
    IsQuotientMap q ∧
    (∀ e, InjOn q {x | x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}} ∧
      q '' {x | x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}} =
        q '' {x | x.1 = (D.partner e).1 ∧ x.2.1 ∈ β (D.partner e).2 '' {z | ‖z.1‖ = 1}}) ∧
    ∀ x y, q x = q y → x = y ∨ ∃ i, x.2.1 ∈ β i '' {z | ‖z.1‖ = 1} ∧
      y.1 = (D.partner (x.1, i)).1 ∧ y.2.1 ∈ β (D.partner (x.1, i)).2 '' {z | ‖z.1‖ = 1} := by
  obtain ⟨β, hβ, hdisj, hrange, htri⟩ := exists_balls
  have hcl : IsClosed {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have : CompactSpace Block := isCompact_iff_compactSpace.1
    ((isCompact_univ_pi fun _ : Fin 4 =>
      isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset hcl fun p hp i _ => hp.1 i)
  let π : Fin g × Block × Bool → Fin g × ↥(⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ := fun x =>
    (x.1, ⟨toSphere x.2, hrange ▸ mem_range_self _⟩)
  have hcont : Continuous π := continuous_fst.prodMk
    ((continuous_toSphere.comp continuous_snd).subtype_mk _)
  have hsurj : Function.Surjective π := by
    rintro ⟨v, x, hx⟩
    obtain ⟨w, rfl⟩ := hrange ▸ hx
    exact ⟨(v, w), rfl⟩
  have hπ : IsQuotientMap π := hcont.isClosedMap.isQuotientMap hcont hsurj
  have hmk : ∀ x y, π x = π y → Quot.mk D.Glued x = Quot.mk D.Glued y := fun x y h => by
    obtain ⟨h1, h2⟩ := toSphere_eq_iff.1 (congrArg (fun z => z.2.1) h)
    exact (D.mk_eq_mk_iff).2 (Or.inl ⟨congrArg (fun z => z.1) h, h1, h2⟩)
  let q : Fin g × ↥(⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ → D.Space := fun x =>
    Quot.mk D.Glued (Function.surjInv hsurj x)
  have hq : ∀ x, q (π x) = Quot.mk D.Glued x := fun x => hmk _ _ (Function.surjInv_eq hsurj _)
  have hS : ∀ (e : Fin g × Fin 4) (x : Fin g × ↥(⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ),
      (x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}) ↔
        ∃ w : Block × Bool, w.1.1 e.2 = 2 / 3 ∧ π (e.1, w) = x := fun e x => by
    rw [← htri]
    constructor
    · rintro ⟨h1, w, hw, h2⟩
      exact ⟨w, hw, Prod.ext h1.symm (Subtype.ext h2)⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rfl, w, hw, rfl⟩
  have hacross : ∀ (e : Fin g × Fin 4), q '' {x | x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}} ⊆
      q '' {x | x.1 = (D.partner e).1 ∧ x.2.1 ∈ β (D.partner e).2 '' {z | ‖z.1‖ = 1}} := by
    rintro ⟨v, i⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hS _ _).1 hx
    refine ⟨π (D.acrossTriangle (v, w) i),
      (hS _ _).2 ⟨(D.acrossTriangle (v, w) i).2, ?_, rfl⟩, ?_⟩
    · rw [← D.gluing_apply]
      exact D.acrossTriangle_apply_gluing hw
    · rw [hq, hq]
      exact ((D.mk_eq_mk_iff).2 (Or.inr ⟨i, hw, rfl, rfl, Or.inl rfl⟩)).symm
  refine ⟨β, q, hβ, hdisj, ?_, fun e => ⟨?_, (hacross e).antisymm ?_⟩, fun x y h => ?_⟩
  · refine IsQuotientMap.of_comp hcont (hπ.continuous_iff.2 ?_) ?_
    · exact continuous_quot_mk.congr fun x => (hq x).symm
    · exact (funext hq : q ∘ π = Quot.mk D.Glued) ▸ isQuotientMap_quot_mk
  · obtain ⟨v, i⟩ := e
    intro x hx y hy h
    obtain ⟨w, hw, rfl⟩ := (hS _ _).1 hx
    obtain ⟨w', hw', rfl⟩ := (hS _ _).1 hy
    rcases (D.mk_eq_mk_iff).1 ((hq _).symm.trans (h.trans (hq _))) with
      ⟨-, h1, h2⟩ | ⟨j, hj, h1, h2, -⟩
    · exact Prod.ext rfl (Subtype.ext (toSphere_eq_iff.2 ⟨h1, h2⟩))
    · obtain rfl := FundamentalShadowLink.eq_of_eq_two_thirds w.1 hj hw
      have h3 := D.acrossTriangle_apply_gluing (x := (v, w)) hw
      rw [h2] at h3
      have h4 := FundamentalShadowLink.eq_of_eq_two_thirds w'.1 h3 hw'
      rw [D.gluing_apply (v, j)] at h4
      have h5 : (D.partner (v, j)).1 = v := h1
      exact absurd (Prod.ext h5 h4) (D.partner_ne (v, j))
  · have := hacross (D.partner e)
    rwa [D.partner_partner] at this
  · obtain ⟨⟨v, w⟩, rfl⟩ := hsurj x
    obtain ⟨⟨v', w'⟩, rfl⟩ := hsurj y
    rcases (D.mk_eq_mk_iff).1 ((hq _).symm.trans (h.trans (hq _))) with
      ⟨h0, h1, h2⟩ | ⟨i, hi, h1, h2, -⟩
    · exact Or.inl (Prod.ext h0 (Subtype.ext (toSphere_eq_iff.2 ⟨h1, h2⟩)))
    · refine Or.inr ⟨i, ((hS (v, i) _).2 ⟨w, hi, rfl⟩).2, h1.symm, ?_⟩
      have h3 := D.acrossTriangle_apply_gluing (x := (v, w)) hi
      rw [h2, D.gluing_apply (v, i)] at h3
      exact ((hS (v', (D.partner (v, i)).2) _).2 ⟨w', h3, rfl⟩).2

end Checks.ShadowLinkBlocks
