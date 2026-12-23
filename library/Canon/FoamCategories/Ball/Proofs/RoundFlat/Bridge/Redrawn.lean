/-
Flat pieces in drawings changed alike outside their disc.
-/
import Canon.FoamCategories.Ball.Proofs.OuterPassing
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Passing
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.Lemmas.FloerLinks.FlatMap.Maps
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence

/-!
# Flat maps redrawn outside

Two drawings of each of two links agree on a disc without crossings and are changed alike outside
it.  A flat piece in the disc, put between two products, is realised between the resolutions of
the new drawings, and its flat map commutes with the comparisons.

## Main results

* `FloerLinks.EventValues.thickness_eq_of_sameOuter`: thicknesses of segments leaving the disc.
* `FloerLinks.EventValues.exists_isFlatMap_redrawn`: **the flat map in the new drawings.**
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.TraceMatching

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- Where two diagrams agree outside a disc, a segment that leaves it has one thickness in the
resolutions of choices that agree outside. -/
theorem thickness_eq_of_sameOuter (hA : AgreeOutside D D' U m) {r : D.State} {r' : D'.State}
    (hs : SameOuter D D' m r r') (i : Fin (D.resolution r).numEdges)
    (i' : Fin (D'.resolution r').numEdges)
    (hi : (D.resolution r).tail i ∉ U ∨ (D.resolution r).head i ∉ U)
    (ht : (D'.resolution r').tail i' = (D.resolution r).tail i)
    (hh : (D'.resolution r').head i' = (D.resolution r).head i) :
    (D'.resolution r').thickness i' = (D.resolution r).thickness i := by
  obtain ⟨hU, -, -, hu, hu', hfit, hfit', -, hcross⟩ := id hA
  have hne := D.pieceThickness_pieceAt r i
  change D.pieceTail (D.pieceAt r i) ∉ U ∨ D.pieceHead (D.pieceAt r i) ∉ U at hi
  change _ = D.pieceTail (D.pieceAt r i) at ht
  change _ = D.pieceHead (D.pieceAt r i) at hh
  change _ = D.pieceThickness r (D.pieceAt r i)
  suffices hy : ∃ y, D'.pieceTail y = D.pieceTail (D.pieceAt r i) ∧
      D'.pieceHead y = D.pieceHead (D.pieceAt r i) ∧
      D'.pieceThickness r' y = D.pieceThickness r (D.pieceAt r i) by
    obtain ⟨y, yt, yh, yth⟩ := hy
    obtain ⟨j, jt, jh, jth⟩ := ResolutionPieces.exists_segment D' r' y (yth.trans_ne hne)
    obtain rfl : i' = j := (D'.resolution r').eq_of_ends
      (by rw [ht, hh, jt, jh, yt, yh])
    rw [jth, yth]
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · have hplain := D.isPlain_of_present r hne
    obtain ⟨e', hnot, et, eh⟩ := hA.exists_not_inDisc (e := e)
      fun hin => hi.elim (fun q => q hin.1) fun q => q hin.2
    refine ⟨.inl e', et.symm, eh.symm, ?_⟩
    have hplain' : D'.IsPlain e' := fun c' => by
      by_cases hc' : (c' : ℕ) < m
      · obtain ⟨q₁, -, q₃, -⟩ := hcross ⟨c', hc'.trans_le hfit.1⟩ c' rfl hc'
        exact ⟨fun q => (hplain _).1 (D.tail_injective (by rw [et, ← q, q₁])),
          fun q => (hplain _).2 (D.tail_injective (by rw [et, ← q, q₃]))⟩
      · obtain ⟨ho, hun⟩ := hfit'.2.2.2 c' (not_lt.1 hc')
        exact ⟨fun q => hnot (q ▸ ho), fun q => hnot (q ▸ hun)⟩
    simp [DrawnDiagram.pieceThickness, hplain, hplain', hu e, hu' e']
  · have hc : (c : ℕ) < m := by
      by_contra hge
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hfit.2.2.2 c (not_lt.1 hge)
      have hsub : convexHull ℝ (FoamCat.corners D c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
      exact hi.elim (fun q => q (hsub (D.node_mem_hull c _))) fun q =>
        q (hsub (D.node_mem_hull c _))
    obtain ⟨c', hcc⟩ : ∃ c' : Fin D'.numCrossings, (c : ℕ) = c' :=
      ⟨⟨c, hc.trans_le hfit'.1⟩, rfl⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c c' hcc hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    refine ⟨.inr (c', k), ?_, ?_, ?_⟩
    · show D'.node c' _ = D.node c _
      rw [hnode]
    · show D'.node c' _ = D.node c _
      rw [hnode]
    · rw [FoamCat.pieceThickness_ladder hu', FoamCat.pieceThickness_ladder hu, hs c c' hcc hc]

variable {N : ℕ}

open FloerLinks.LocalMaps in
/-- Drawings of one link with one chart on a disc without crossings have one resolved picture in
it. -/
theorem mem_webSupport_of_mem {L : Canon.Link} {A A₁ : Drawn L} (hU : Convex ℝ U)
    (hint : (interior U).Nonempty) (hfit : FitsDisc A.diagram U A.diagram.numCrossings)
    (hfit₁ : FitsDisc A₁.diagram U A₁.diagram.numCrossings) (hchart : EqOn A.chart A₁.chart U)
    (r : A.diagram.State) (r₁ : A₁.diagram.State) {p : ℝ × ℝ} (hp : p ∈ U)
    (hpr : p ∈ webSupport (A.diagram.resolution r)) :
    p ∈ webSupport (A₁.diagram.resolution r₁) := by
  have h₁ : p ∈ U ∩ diagramSupport A.diagram :=
    (inter_diagramSupport hU hint A.apart hfit).superset
      ((inter_webSupport_resolution hU hint A.apart hfit r).subset ⟨hp, hpr⟩)
  have h₂ : A₁.chart p ∈ A₁.chart '' diagramSupport A₁.diagram := by
    rw [Placement.image_support A₁.draws, ← Placement.image_support A.draws, ← hchart hp]
    exact mem_image_of_mem _ h₁.2
  exact ((inter_webSupport_resolution hU hint A₁.apart hfit₁ r₁).superset
    ((inter_diagramSupport hU hint A₁.apart hfit₁).subset
      ⟨hp, A₁.chart.injective.mem_set_image.1 h₂⟩)).2

open FloerLinks.LocalMaps in
/-- **The flat map in drawings changed alike outside**: its piece is the given one between two
products. -/
theorem exists_isFlatMap_redrawn {L L' : Canon.Link} (hL' : L'.IsGeneric) {A A₁ : Drawn L}
    {A' A₁' : Drawn L'} (h : OuterPassing.IsAlike A A₁ A' A₁' U m A₁.diagram.numCrossings)
    (hchart : EqOn A.chart A₁.chart U) {T : LocalTerm N} {d : ℤ}
    {F : GradedChainMap N A₁.diagram A₁'.diagram d} (hF : IsFlatMap U T F) :
    ∃ (r₀ : A₁.diagram.State) (r₀' : A₁'.diagram.State)
      (W : FoamBetween (A₁.diagram.resolution r₀) (A₁'.diagram.resolution r₀'))
      (F₁ : GradedChainMap N A.diagram A'.diagram d),
      SameOuter A₁.diagram A₁'.diagram A₁.diagram.numCrossings r₀ r₀' ∧ T.IsRealizedBy U W ∧
      IsFlatMap U (TangleMaps.sandwichTerm U (A₁.diagram.resolution r₀)
        (A₁'.diagram.resolution r₀') T) F₁ ∧
      ∀ {α : A.kom N ⟶ A₁.kom N} {β : A'.kom N ⟶ A₁'.kom N}, IsComparison A A₁ α →
        IsComparison A' A₁' β →
        CategoryTheory.CategoryStruct.comp
            (FoamKom.homMk (X := A.kom N) (Y := A'.kom N) F₁) β =
          CategoryTheory.CategoryStruct.comp α
            (FoamKom.homMk (X := A₁.kom N) (Y := A₁'.kom N) F) := by
  classical
  obtain ⟨m₁, hA₁, hm₁, hm₁', hc, hd, hone, hcomp⟩ := id hF
  subst hm₁
  obtain ⟨hU, hUc, hint, hu₁, hu₁', hfit₁, hfit₁', -, -⟩ := id hA₁
  obtain ⟨-, -, -, hu, hu', hfit, hfit', -, -⟩ := id h.agree
  have hnum : A.diagram.numCrossings = m := by have := h.inside.2.1; omega
  have hnum' : A'.diagram.numCrossings = m := by have := h.inside'.2.1; omega
  let r₀ : A₁.diagram.State := fun _ => 0
  let r₀' : A₁'.diagram.State := fun _ => 0
  set T₂ := TangleMaps.sandwichTerm U (A₁.diagram.resolution r₀) (A₁'.diagram.resolution r₀') T
  have h₀ : SameOuter A₁.diagram A₁'.diagram A₁.diagram.numCrossings r₀ r₀' := fun _ _ _ _ => rfl
  obtain ⟨W, hW, -⟩ := (hcomp r₀ r₀').2 h₀
  have hclear : ∀ {E : DrawnDiagram} {n : ℕ}, FitsDisc E U n → ∀ s,
      IsClearOutside U (E.resolution s) := fun hE s =>
    isClearOutside_resolution hU.convex hint hE (hasClearSegments_of_strictConvex hU hE) s
  have hf₁ := isLocalMapWith_sandwichTerm hF r₀ r₀'
  -- the piece in the new drawings
  have hreal : ∀ r r', SameOuter A.diagram A'.diagram m r r' →
      ∀ k : Fin [T₂].length, ∃ V : FoamBetween (A.diagram.resolution r) (A'.diagram.resolution r'),
        LocalTerm.IsRealizedBy ([T₂].get k) U V := by
    intro r r' hs k
    obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := k.isLt; simp at this ⊢)
    refine TangleMaps.exists_isRealizedBy_outside hU hUc.isClosed ?_ ?_
      (innerSegments_eq_of_sameInside hU.convex hint hu₁ hu (FoamCat.sameInside_symm h.inside)
        hfit₁ hfit rfl hnum r₀ r)
      (innerSegments_eq_of_sameInside hU.convex hint hu₁' hu' (FoamCat.sameInside_symm h.inside')
        hfit₁' hfit' hm₁' hnum' r₀' r')
      (outerSegments_resolution_congr hA₁ r₀ r₀' h₀)
      (outerSegments_resolution_congr h.agree r r' hs)
      (thickness_eq_of_sameOuter h.agree hs)
      (fun p hp hpr => mem_webSupport_of_mem hU.convex hint (by rwa [hnum]) hfit₁ hchart r r₀
        hp hpr)
      (.of_nil hd) hW
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨TangleMaps.isArcEnd_resolution hU hint hfit₁ r₀,
        TangleMaps.isArcEnd_resolution hU hint hfit₁' r₀',
        TangleMaps.isArcEnd_resolution hU hint hfit r,
        TangleMaps.isArcEnd_resolution hU hint hfit' r'⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨hclear hfit₁ r₀, hclear hfit₁' r₀', hclear hfit r, hclear hfit' r'⟩
  have hC := FloerLinks.TraceMatching.hasComparisons N
  obtain ⟨ω, σ, Fα, hFα, hω, -⟩ := exists_follower
    (exists_comparison_of_isJoined (SameLink.isJoined N (toDrawing A) (toDrawing A₁))).choose_spec
  obtain ⟨β₀, hβ₀⟩ := hC.exists_comparison hL' A' A₁'
  obtain ⟨γ₀, hγ₀⟩ := hC.exists_comparison hL' A₁' A'
  obtain ⟨ω', σ', Fβ, hFβ, hω', -⟩ := exists_follower hβ₀
  obtain ⟨χ, τ, Gβ, hGβ, hχ, -⟩ := exists_follower hγ₀
  obtain ⟨F₁, hF₁⟩ := (h.isRedrawn hFα hω hFβ hω').exists_isLocalMapWith hFα hFβ
    (compose_follower_eq_id hFβ hω' hGβ hχ) hf₁ hreal
  refine ⟨r₀, r₀', W, F₁, h₀, hW, isFlatMap_of_single h.agree hnum hnum'
    (by rw [TangleMaps.sandwichTerm_coeff, hc]) ?_ ?_ hF₁,
    fun hα hβ => h.homMk_comm hF₁ hf₁ hα hβ⟩
  · simp only [LocalTerm.dots] at hd
    simp [TangleMaps.sandwichTerm, stackTerm, TangleMaps.productTerm, LocalTerm.dots, hd]
  · have hprod : ∀ {E : DrawnDiagram}, E.IsUncoloured → FitsDisc E U E.numCrossings → ∀ s,
        ∀ p ∈ localPieces U (productFoam (E.resolution s)), p.2 = 1 := fun hE hf s =>
      thickness_localPieces_productFoam (hclear hf s)
        fun e => thickness_of_inner hU.convex hint hE hf s e
    rintro p (⟨q, hq, rfl⟩ | ⟨q, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩)
    · exact hprod hu₁ hfit₁ r₀ q hq
    · exact hone a ha
    · exact hprod hu₁' (by rw [hm₁']; exact hfit₁') r₀' a ha

end FloerLinks.EventValues

end
