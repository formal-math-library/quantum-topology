/-
Short cuts of two diagrams that differ inside a disc joined by moves there.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LastStage
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Stages
import Canon.Lemmas.FloerLinks.InnerMoves.Slides
import Canon.Lemmas.FloerLinks.SameLink.Track

/-!
# A straightening tracked inside a disc

A straightening motion that stands still off a compact set inside a disc gives a chain of moves
inside the disc between short cuts of the two diagrams, with a map that differs from the
homeomorphism by one that keeps the segments.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_cuts`: the chain.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {E₁ E₂ : DrawnDiagram} {U K : Set (ℝ × ℝ)} {m : ℕ}

/-- A homeomorphism that carries one diagram onto the other, crossings included, carries free
points to free points. -/
theorem mapsTo_freeSupport_of_image {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {σ : Fin E₁.numCrossings ≃ Fin E₂.numCrossings}
    (himage : g '' diagramSupport E₁ = diagramSupport E₂) (hσ : MatchesCrossings E₁ E₂ g σ) :
    MapsTo g (freeSupport E₁) (freeSupport E₂) := fun x hx => by
  refine ⟨himage ▸ mem_image_of_mem g hx.1, fun c' hc => ?_⟩
  obtain ⟨c, rfl⟩ := σ.surjective c'
  obtain ⟨hu, ho⟩ := hσ c _ _ (point_overParam c)
  have h : x = crossPt E₁ c :=
    g.injective ((eq_crossPt hc.1 hc.2).trans (eq_crossPt ho.self_of_nhds hu).symm)
  exact hx.2 c (h ▸ crossPt_mem c)

/-- **Tracking inside the disc.**  A straightening of a homeomorphism that rests, as it does, off
a compact set inside the disc gives a chain of moves there between short cuts, whose map is the
homeomorphism up to one that keeps the segments. -/
theorem exists_innerChain_cuts (hK : IsCompact K) (hKU : K ⊆ interior U) (H₁ : IsInner E₁ U m)
    (H₂ : IsInner E₂ U m) (hagree : AgreeOutside E₁ E₂ U m) {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {σ : Fin E₁.numCrossings ≃ Fin E₂.numCrossings} (hg : ∀ x ∉ K, g x = x)
    (himage : g '' diagramSupport E₁ = diagramSupport E₂) (hσ : MatchesCrossings E₁ E₂ g σ)
    (hfwd : CarriesForwards E₁ E₂ g) {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d)
    (hoff : ∀ j, ∀ x ∉ K, motion (l.take j) x = x)
    (hstr : ∀ j c s s', CrossesAt E₂ c s s' → IsStraightAt (motion (l.take j))
      (E₂.tail (E₂.overEdge c)) (E₂.head (E₂.overEdge c)) s)
    (hkeep : ∀ e, motion l (g (E₁.tail e)) = E₁.tail e ∧
      (motion l ∘ g) '' segment ℝ (E₁.tail e) (E₁.head e) =
        segment ℝ (E₁.tail e) (E₁.head e)) :
    ∃ S₁, ∃ hS₁ : IsShort E₁ S₁, ∃ S₂, ∃ hS₂ : IsShort E₂ S₂, ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      InnerChain U m (cutDiagram E₁ _ (isCuts_innerCuts (U := U) hS₁.toIsCuts))
        (cutDiagram E₂ _ (isCuts_innerCuts (U := U) hS₂.toIsCuts)) k ∧
      ∀ e, (g.trans k.symm) (E₁.tail e) = E₁.tail e ∧
        (g.trans k.symm) '' segment ℝ (E₁.tail e) (E₁.head e) =
          segment ℝ (E₁.tail e) (E₁.head e) := by
  obtain ⟨M, hMo, hMu, hM⟩ := exists_corner_params g hσ
  obtain ⟨ρ, η, r, R, S, v, p, q, hF, hin, hMS, hT, kn, hf, -, hback⟩ :=
    exists_innerChain_stages H₂ hK hKU hl hoff hstr M hMo hMu
  have H : IsFinalStage E₁ E₂ g σ S (motion l) r R ρ η v p q :=
    ⟨hF, fun e => (hkeep e).1, fun e => (hkeep e).2, himage, hσ,
      fun a e y hy h => hMS e y (hM a e y hy h) hy⟩
  obtain ⟨A, hA₁, hA₂, hcr⟩ := H.exists_parents
  have hG : ∀ e, (g.trans kn.symm) (E₁.tail e) = E₁.tail e ∧
      (g.trans kn.symm) '' segment ℝ (E₁.tail e) (E₁.head e) =
        segment ℝ (E₁.tail e) (E₁.head e) :=
    H.keeps_of_followed hA₁ hcr hA₂ hf
  obtain ⟨S₁, hS₁, P, hP⟩ := exists_subdivision_lastStage H₁ H₂ hagree
    (fun x hx => hg x fun h => hx (hKU h)) H hT hA₁ hcr
    fun i => exists_pos_smul_of_carriesForwards H hfwd hf hG i (hA₁ i)
  -- a short cut of the second diagram among the cuts
  have hρ := hF.ρ_pos
  have η0 := hF.radii.η_pos
  have ηρ := hF.radii.η_lt
  obtain ⟨S₂, hS₂, hS₂e⟩ := exists_isShort E₂ (a := fun c => overParam E₂ c - ρ)
    (b := fun c => overParam E₂ c + ρ) (a' := fun c => underParam E₂ c - η)
    (b' := fun c => underParam E₂ c + η)
    (fun c => ⟨by linarith [(hin c).1], by linarith, by linarith, (hin c).2.1⟩)
    (fun c => ⟨by linarith [(hin c).2.2.1], by linarith, by linarith,
      by linarith [(hin c).2.2.2]⟩)
  have hC := hF.cuts.toIsCuts
  have hmem : ∀ e, ∀ y ∈ S₂ e, y ∈ S e := fun e y hy => by
    by_cases hplain : E₂.IsPlain e
    · rw [hS₂.plain e hplain] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [hC.zero_mem e, hC.one_mem e]
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hplain
    obtain ⟨c, hc | hc⟩ := hplain <;> subst hc
    · rw [(hS₂e c).1] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hC.zero_mem _, (hF.cuts.over_marks c).1, (hF.cuts.over_marks c).2, hC.one_mem _]
    · rw [(hS₂e c).2] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hC.zero_mem _, (hF.cuts.under_inner c).1, (hF.cuts.under_inner c).2, hC.one_mem _]
  have hI := isCuts_innerCuts (U := U) hC
  have hI₂ := isCuts_innerCuts (U := U) hS₂.toIsCuts
  have hsub : ∀ e, innerCuts E₂ U S₂ e ⊆ innerCuts E₂ U S e := fun e => by
    by_cases he : InDisc E₂ U e
    · rw [innerCuts_of_inDisc he, innerCuts_of_inDisc he]
      exact hmem e
    · rw [innerCuts_of_not_inDisc he, innerCuts_of_not_inDisc he]
  have hpieces : ∀ c : Fin E₂.numCrossings,
      (start (hI.overPiece c) = start (hI₂.overPiece c) ∧
        stop (hI.overPiece c) = stop (hI₂.overPiece c)) ∧
      (start (hI.underPiece c) = start (hI₂.underPiece c) ∧
        stop (hI.underPiece c) = stop (hI₂.underPiece c)) := fun c => by
    rcases le_or_gt m (c : ℕ) with hc | hc
    · obtain ⟨⟨o₁, o₂⟩, u₁, u₂⟩ := crossing_innerCuts H₂ hC hc
      obtain ⟨⟨o₁', o₂'⟩, u₁', u₂'⟩ := crossing_innerCuts H₂ hS₂.toIsCuts hc
      obtain ⟨b₁, b₂⟩ := hS₂.toIsCuts.overPiece_of_eq (by linarith [(hin c).1]) (by linarith)
        (by linarith) (hin c).2.1.le (hS₂e c).1
      obtain ⟨b₃, b₄⟩ := hS₂.toIsCuts.underPiece_of_eq (by linarith [(hin c).2.2.1])
        (by linarith) (by linarith) (by linarith [(hin c).2.2.2]) (hS₂e c).2
      rw [o₁, o₂, u₁, u₂, o₁', o₂', u₁', u₂', b₁, b₂, b₃, b₄]
      exact ⟨hF.overPiece_eq c, hF.underPiece_eq c⟩
    · have key : ∀ {S' : Fin E₂.numEdges → Finset ℝ} (h : IsCuts E₂ S'),
          ¬InDisc E₂ U (parent ((isCuts_innerCuts (U := U) h).overPiece c)) ∧
          ¬InDisc E₂ U (parent ((isCuts_innerCuts (U := U) h).underPiece c)) := fun h => by
        rw [IsCuts.parent_overPiece, IsCuts.parent_underPiece]
        exact ⟨fun h' => by have := (H₂.inDisc_crossing c).1.1 h'; omega,
          fun h' => by have := (H₂.inDisc_crossing c).2.1 h'; omega⟩
      obtain ⟨o₁, o₂⟩ := innerCuts_ends hC (key hC).1
      obtain ⟨u₁, u₂⟩ := innerCuts_ends hC (key hC).2
      obtain ⟨o₁', o₂'⟩ := innerCuts_ends hS₂.toIsCuts (key hS₂.toIsCuts).1
      obtain ⟨u₁', u₂'⟩ := innerCuts_ends hS₂.toIsCuts (key hS₂.toIsCuts).2
      exact ⟨⟨o₁.trans o₁'.symm, o₂.trans o₂'.symm⟩, u₁.trans u₁'.symm, u₂.trans u₂'.symm⟩
  obtain ⟨P₂, hP₂⟩ := exists_isSegmentSubdivision_cuts hI₂ hI hsub (fun c => (hpieces c).1)
    fun c => (hpieces c).2
  refine ⟨S₁, hS₁, S₂, hS₂, kn, ?_, hG⟩
  have hstart := InnerChain.cut (U := U) (m := m)
    (((agreeOutside_innerCuts H₁ hS₁.toIsCuts).trans hagree).trans (hT.agreeOutside H₂).symm)
    (crossingsApart_cutDiagram H₁.apart)
    (crossingsApart_reposition (crossingsApart_cutDiagram H₂.apart)) hP
  have hend := InnerChain.uncut (U := U) (m := m)
    ((agreeOutside_innerCuts H₂ hC).trans (agreeOutside_innerCuts H₂ hS₂.toIsCuts).symm)
    (crossingsApart_cutDiagram H₂.apart) (crossingsApart_cutDiagram H₂.apart) hP₂
  exact (hstart.trans hback).trans hend

end FloerLinks.InnerMoves
