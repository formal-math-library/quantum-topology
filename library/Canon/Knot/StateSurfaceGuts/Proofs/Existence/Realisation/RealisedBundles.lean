/-
The components of the realisation round two edges are interval bundles.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.PieceFrame
import Canon.Lemmas.SkeinStructure.Guts.IntervalBlocks

/-!
# The bundles of the realisation

Round two edges a block is a prism on a disc and a slab piece is a square times the closed slab.
Their segments between the two edges agree on the sides up to reversal, so a component made of
them is an interval bundle piece.

## Main results

* `SkeinStructure.Guts.DiscSystem.isIntervalBundlePiece_component`: the component of a piece of
  two edges.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **A component round two edges is an interval bundle piece.** -/
theorem isIntervalBundlePiece_component (hX : IsPared P) (hD : D.IsPrime) {M : Mating D}
    {W : WallFamily M} (B : Blocks W) {a : D.Slabs ⊕ D.regions} (ha : D.pieceCard a = 2) {x : X}
    (hx : x ∈ D.piece B.block a) :
    Manifold3.IsIntervalBundlePiece P (connectedComponentIn (D.realisation B.block) x) := by
  have := hX.t2Space
  have := finite_pieceIndex (D := D)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  rw [← iUnion_piece B.block]
  set C := connectedComponentIn (⋃ a, D.piece B.block a) x
  obtain ⟨hC, -⟩ := exists_biUnion_eq_connectedComponentIn
    (fun a => (isClosed_piece hX B a).2) x (K := D.piece B.block)
  -- all its pieces have two edges
  have htwo : ∀ b, D.piece B.block b ⊆ C → (D.piece B.block b).Nonempty → D.pieceCard b = 2 := by
    intro b hb ⟨y, hy⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (connectedComponentIn_subset_biUnion_of_disjoint
      (fun a => (isClosed_piece hX B a).1) (J := {c | D.pieceCard c = 2})
      (fun i hi j hj => disjoint_left.2 fun z hzi hzj =>
        hj ((card_eq_of_meet hX hD B hzi hzj).symm.trans hi)) ha hx (hb hy))
    exact (card_eq_of_meet hX hD B hy hyc).trans hc
  let SB := {Φ : D.regions // D.piece B.block (Sum.inr Φ) ⊆ C ∧ Φ.1.ncard = 2}
  let SS := {v : D.Slabs // D.piece B.block (Sum.inl v) ⊆ C ∧ v.1.2.ncard = 2}
  choose H hH using fun Φ : SB => B.exists_prismChart Φ.1.2 Φ.2.2
  have := (finite_regions (D := D)).to_subtype
  let K := (Σ _ : SB, closedBall (0 : ℂ) 1) ⊕ (Σ _ : SS, I × Icc (-1 : ℝ) 1)
  let φ : K × I → X := fun p => Sum.elim (fun q u => H q.1 (q.2, u))
    (fun q u => D.slab q.1.1.1.1 (B.square q.1.1.1.2 (q.2.1, u), q.2.2)) p.1 p.2
  have hφ : Continuous φ := by
    let gB : (Σ _ : SB, closedBall (0 : ℂ) 1 × I) → X := fun q => H q.1 q.2
    let gS : (Σ _ : SS, (I × Icc (-1 : ℝ) 1) × I) → X := fun q =>
      D.slab q.1.1.1.1 (B.square q.1.1.1.2 (q.2.1.1, q.2.2), q.2.1.2)
    have hB : Continuous gB := continuous_sigma fun Φ => (hH Φ).1.continuous
    have hS : Continuous gS := continuous_sigma fun v =>
      (D.isOpenEmbedding_slab v.1.1.1).continuous.comp (((B.square v.1.1.2).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    refine ((hB.comp Homeomorph.sigmaProdDistrib.continuous).sumElim
      (hS.comp Homeomorph.sigmaProdDistrib.continuous)).comp
        Homeomorph.sumProdDistrib.continuous |>.congr ?_
    rintro ⟨q | q, u⟩ <;> rfl
  have hline : ∀ k, Function.Injective fun u => φ (k, u) := by
    rintro (⟨Φ, z⟩ | ⟨v, p⟩) u u' e
    · exact (Prod.mk.inj ((hH Φ).1.injective e)).2
    · exact (Prod.mk.inj ((B.square_spec v.1.2 v.2.2).1.injective
        (Prod.mk.inj ((D.isOpenEmbedding_slab _).injective e)).1)).2
  have hP : ∀ k u, φ (k, u) ∈ P ↔ u = 0 ∨ u = 1 := by
    rintro (⟨Φ, z⟩ | ⟨v, p⟩) u
    · exact (hH Φ).2.2.1 (z, u)
    · exact (D.slab_mem_iff _ _).trans ((B.square_spec v.1.2 v.2.2).2.2 (p.1, u))
  have hrange : range φ = C := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨⟨Φ, z⟩ | ⟨v, p⟩, u⟩, rfl⟩
      · exact Φ.2.1 ((hH Φ).2.1.subset (mem_range_self _))
      · refine v.2.1 ⟨_, ⟨?_, p.2.2⟩, rfl⟩
        exact (B.square_spec v.1.2 v.2.2).2.1.subset (mem_range_self _)
    · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (hC.ge hy)
      have hb2 := htwo b hb ⟨y, hyb⟩
      rcases b with v | Φ
      · obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hyb
        obtain ⟨⟨a₀, u⟩, he⟩ := (B.square_spec v.2 hb2).2.1.ge hz
        exact ⟨(Sum.inr ⟨⟨v, hb, hb2⟩, a₀, ⟨t, ht⟩⟩, u), by simp [φ, he]⟩
      · obtain ⟨⟨z, u⟩, he⟩ := (hH ⟨Φ, hb, hb2⟩).2.1.ge hyb
        exact ⟨(Sum.inl ⟨⟨Φ, hb, hb2⟩, z⟩, u), he⟩
  rw [← hrange]
  refine isIntervalBundlePiece_range φ hφ hline hP ?_
  -- segments that meet
  let R : K → K → I → I → Prop := fun k l s t =>
    (t = s ∧ ∀ u, φ (l, u) = φ (k, u)) ∨
      (t = unitInterval.symm s ∧ ∀ u, φ (l, u) = φ (k, unitInterval.symm u))
  have hcross : ∀ (Φ : SB) z (v : SS) p s t, φ (Sum.inl ⟨Φ, z⟩, s) = φ (Sum.inr ⟨v, p⟩, t) →
      R (Sum.inl ⟨Φ, z⟩) (Sum.inr ⟨v, p⟩) s t := by
    rintro Φ z ⟨⟨⟨i, V⟩, hV⟩, hvC, hv2⟩ ⟨a₀, t₀, ht₀⟩ s t e
    change H Φ (z, s) = D.slab i (B.square V (a₀, t), t₀) at e
    have hblock : D.slab i (B.square V (a₀, t), t₀) ∈ B.block Φ.1 :=
      e ▸ (hH Φ).2.1.subset (mem_range_self _)
    obtain ⟨b, rfl, hb⟩ := exists_height_of_mem_block hX hD B Φ.1.2 hV
      ((B.square_spec hV hv2).2.1.subset (mem_range_self _)) ht₀ hblock
    obtain ⟨a₁, r, hr⟩ := (hH Φ).2.2.2 (i, b) V z s hV hb ⟨_, e.symm⟩
    have h1 := (side_inj ((hr s).symm.trans e)).2
    obtain ⟨rfl, hs⟩ := Prod.mk.inj ((B.square_spec hV hv2).1.injective h1)
    cases r
    · refine Or.inl ⟨hs.symm, fun u => ?_⟩
      exact (hr u).symm
    · refine Or.inr ⟨hs.symm, fun u => ?_⟩
      show D.slab i (B.square V (a₁, u), height b) = H Φ (z, unitInterval.symm u)
      rw [hr]
      exact congrArg (fun w => D.side i b (B.square V (a₁, w))) (unitInterval.symm_symm u).symm
  rintro (⟨Φ, z⟩ | ⟨v, p⟩) (⟨Φ', z'⟩ | ⟨v', p'⟩) s t e
  · obtain rfl : Φ = Φ' := by
      refine Subtype.ext (Subtype.ext (by_contra fun h => disjoint_left.1
        (B.disjoint_block Φ.1.2 Φ'.1.2 h) ((hH Φ).2.1.subset (mem_range_self (z, s))) ?_))
      rw [show H Φ (z, s) = H Φ' (z', t) from e]
      exact (hH Φ').2.1.subset (mem_range_self _)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hH Φ).1.injective e)
    exact Or.inl ⟨rfl, fun _ => rfl⟩
  · exact hcross Φ z v' p' s t e
  · rcases hcross Φ' z' v p t s e.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, fun u => (h2 u).symm⟩
    · refine Or.inr ⟨by rw [h1, unitInterval.symm_symm], fun u => ?_⟩
      rw [h2 (unitInterval.symm u), unitInterval.symm_symm]
  · have hpp := (B.square_spec v.1.2 v.2.2).2.1.subset (mem_range_self (p.1, s))
    have hpp' := (B.square_spec v'.1.2 v'.2.2).2.1.subset (mem_range_self (p'.1, t))
    obtain ⟨⟨⟨i, V⟩, hV⟩, hv⟩ := v
    obtain rfl : i = v'.1.1.1 := by
      by_contra h
      exact disjoint_left.1 (D.disjoint_range h) ⟨_, e⟩ ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective e)
    obtain rfl : V = v'.1.1.2 :=
      eq_of_mem_cellSection hX hD hV v'.1.2 (by simp) (by simp) hpp (h1 ▸ hpp')
    obtain ⟨h3, rfl⟩ := Prod.mk.inj ((B.square_spec v'.1.2 v'.2.2).1.injective h1)
    obtain rfl : p = p' := Prod.ext h3 (Subtype.ext h2)
    exact Or.inl ⟨rfl, fun _ => rfl⟩

end SkeinStructure.Guts.DiscSystem

end
