import Canon.DGGPR.StateSpace.Proofs.GraphValue.Drawing
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.FamilyLabels
import Canon.DGGPR.StateSpace.Proofs.Words.CutLifts

/-!
# Cut words of bichrome graphs with labels on the red cycles

The colours of a bichrome graph with labels on the red cycles are families of the labels. A cut word
that closes up to a drawing of this graph is a word with a colour for every cycle, read as families.

## Main results

* `DGGPR.exists_cycleWord_of_isDrawing`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon Canon.SlicedTangle Lyubashenko.Bichrome
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace DGGPR

theorem exists_eq_ofFn_of_map {α β : Type*} {f : α → β} {n : ℕ} {g : Fin n → β} {l : List α}
    (h : l.map f = List.ofFn g) : ∃ ρ : Fin n → α, f ∘ ρ = g ∧ l = List.ofFn ρ := by
  obtain rfl : l.length = n := by simpa using congrArg List.length h
  exact ⟨l.get, List.ofFn_injective (by rw [← List.map_ofFn, List.ofFn_get, h]),
    (List.ofFn_get l).symm⟩

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {n : ℕ}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
  {Z : Fin n → Set (ℝ × ℝ × ℝ)} {l : ℝ × ℝ × ℝ → (Fin n → C) → C}
  {A B : Boundary (LabelColour (Fin n) C)}

/-- A normal form of a graph with labels on the red cycles serves the bichrome graph. -/
def IsBichrome.realisation (hG : IsBichrome i G) (hl : IsCycleLabel G l) {h h'}
    (R : (hG.lift (A' := A) (B' := B) hl h h').Realisation) : G.Realisation where
  g := R.g
  side := R.side
  isSquareShear := ⟨R.isSquareShear.contDiff, R.isSquareShear.side, R.isSquareShear.pos,
    R.isSquareShear.port, R.isSquareShear.slope⟩
  side_contDiff := R.side_contDiff
  side_periodic := R.side_periodic
  side_pos := R.side_pos
  side_leg := R.side_leg

/-- The edges of the graph with labels on the red cycles. -/
theorem AreCycles.ribbon_lift (hZ : AreCycles G.figure Z) (hG : IsBichrome i G)
    (hl : IsCycleLabel G l)
    (hlZ : ∀ j, ∀ p ∈ Z j, l p = fun x => x j) {h h'} (r : Fin G.graph.ribbons) :
    (hG.lift (A' := A) (B' := B) hl h h').colouring.ribbon r = cycleFamily C n (hZ.colour r) := by
  show (relabel (l (G.strand r 0))).obj (G.colouring.ribbon r) = _
  unfold AreCycles.colour
  split_ifs with hr
  · rw [hr, hlZ _ _ (hZ.redPiece_subset_iff.2 rfl
      (strand_mem_redPiece ⟨r, hr⟩ ⟨le_rfl, zero_le_one⟩))]
    rfl
  · obtain ⟨V, hV⟩ := (hG.ribbon r).resolve_left hr
    rw [hV]
    rfl

/-- The coupons of the graph with labels on the red cycles. -/
theorem AreCycles.mk_coupon_lift (hZ : AreCycles G.figure Z) (hG : IsBichrome i G)
    (hl : IsCycleLabel G l) (hlZ : ∀ j, ∀ p ∈ Z j, l p = fun x => x j) {h h'}
    (c : Fin G.graph.coupons) (x : Fin n → C) :
    Arrow.mk ((hZ.labelColouring x hG).coupon c) =
      Arrow.mk (((hG.lift (A' := A) (B' := B) hl h h').colouring.coupon c).app ⟨x⟩) := by
  obtain ⟨Y, hY, hK⟩ := hZ.exists_arrow_labelColouring x hG c
  refine (hK.trans ?_).trans
    (congrArg (fun f : Arrow (LabelColour (Fin n) C) => Arrow.mk (f.hom.app ⟨x⟩))
      ((hG.mixData hl h h').mk_colouring_coupon (fun x => isStrictOnObjects_relabel x) c)).symm
  change _ = Arrow.mk ((G.colouring.coupon c).app ⟨l (G.plaque c 0) x⟩)
  rcases hG.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
  · exact (hf _).trans (hf _).symm
  all_goals
    obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
    have hr : G.plaque c 0 ∈ Z (hZ.number ⟨b.1, congrArg Prod.fst h2⟩) :=
      hZ.redPiece_subset_iff.2 rfl (.inr (mem_iUnion.2
        ⟨⟨c, _, b.2, hb⟩, 0, zero_mem_unitSquare, rfl⟩))
    rw [hY ⟨b.1, congrArg Prod.fst h2⟩ _ b.2 hb, hlZ _ _ hr]

/-- **Cut words of bichrome graphs with labels on the red cycles**: a cut word that closes up to a
drawing of the graph is a word with a colour for every cycle, read as families. -/
theorem exists_cycleWord_of_isDrawing [Nontrivial C] [BraidedCategory C] [Canon.RibbonCategory C]
    (hG : IsBichrome i G) (hZ : AreCycles G.figure Z) (hl : IsCycleLabel G l)
    (hlZ : ∀ j, ∀ p ∈ Z j, l p = fun x => x j)
    {D : Diagram (Boundary.empty : Boundary (LabelColour (Fin n) C)) Boundary.empty}
    {h h'} (hD : D = hG.lift hl h h') {V : C}
    {W₀ : List (Slice (LabelColour (Fin n) C) (CouponColour (LabelColour (Fin n) C)))}
    (hW₀ : IsPath (redPairs (List.ofFn (red C)) ++ [(blue V, true)]) W₀ [(blue V, true)])
    (R : D.Realisation)
    {T : ClosedEmbeddedRibbonGraph (LabelColour (Fin n) C) (CouponColour (LabelColour (Fin n) C))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded
      ((idTransfer (LabelColour (Fin n) C)).labelling D.colouring) isEmbeddingOn_ofCoords3
        (subset_univ _) D.not_isFree_empty) T)
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
      ⟨pairCups (List.ofFn (red C)) [(blue V, true)] ++ W₀, (isPath_pairCups _ _).append hW₀⟩)) :
    ∃ W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)],
      IsCycleWord V W ∧ W.slices.map (Slice.mapColours (cycleFamily C n) (familyBox i)) = W₀ := by
  subst hD
  let e : RedEdge G ≃ Fin (Nat.card (RedEdge G)) := Finite.equivFin _
  let q := hZ.cycleOf e
  obtain ⟨Λ, hΛ, hlab⟩ := hZ.exists_edgeLabelling e hG
  let R' := hG.realisation hl R
  set S := R'.embedded Λ isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty
  obtain ⟨S', d, hiso, hdraw, -, -⟩ := Skein.RibbonTangle.exists_isIsotopic_isDrawing S
  let K : G.graph.Colouring (LabelColour (Fin n) C) := (hG.lift hl h h').colouring
  have hcol : ∀ r, K.ribbon r = cycleFamily C n (ribbonToCycle C q (Λ.col r)) := fun r => by
    rw [hΛ, hZ.ribbonToCycle_edgeColour e]
    exact hZ.ribbon_lift hG hl hlZ r
  let P : List (TangleEnd (C ⊕ Fin _)) → List (TangleEnd (LabelColour (Fin n) C)) := fun s =>
    (s.map (Prod.map (ribbonToCycle C q) _root_.id)).map (Prod.map (cycleFamily C n) _root_.id)
  have hends : ∀ c top, G.graph.baseEnds K.ribbon c top = P (G.graph.baseEnds Λ.col c top) :=
    fun c top => by
      simp only [P, baseEnds, List.map_map]
      exact List.map_congr_left fun b _ => Prod.ext (hcol b.1) rfl
  have hlift : ∀ c, ((idTransfer (LabelColour (Fin n) C)).labelling K).lab c =
      ((Λ.lab c).mapColours (ribbonToCycle C q) (Coupon' := CycleBox F n)
        (fun {_ _} f => f)).mapColours (cycleFamily C n) (familyBox i) := fun c =>
    labelling_lab_eq_mapColours ((hends c false).trans (congrArg P (Λ.bottom_eq c).symm))
      ((hends c true).trans (congrArg P (Λ.top_eq c).symm))
      fun x => ⟨hZ.labelColouring x hG, hlab c x, hZ.mk_coupon_lift hG hl hlZ c x⟩
  have h₀ : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded
      ((idTransfer (LabelColour (Fin n) C)).labelling (hG.lift hl h h').colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) (hG.lift hl h h').not_isFree_empty)
      ((S.substitute (ribbonToCycle C q) (Coupon' := CycleBox F n)
        (fun {_ _} f => f)).substitute (cycleFamily C n) (familyBox i)) :=
    ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
      fun _ => (hcol _).symm, fun _ => (hcol _).symm, fun c => (hlift c).symm,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have h₁ : ClosedEmbeddedRibbonGraph.IsIsotopic ((S'.substitute (ribbonToCycle C q)
      (Coupon' := CycleBox F n) (fun {_ _} f => f)).substitute (cycleFamily C n) (familyBox i)) T :=
    .trans _ _ _ (.symm _ _ (.trans _ _ _ h₀ (hiso.substitute (f := ribbonToCycle C q)
      (Coupon' := CycleBox F n) (g := fun {_ _} f => f)).substitute)) hT
  have hdraw₁ : Skein.IsDrawing (Skein.RibbonPicture.ofGraph ((S'.substitute (ribbonToCycle C q)
      (Coupon' := CycleBox F n) (fun {_ _} f => f)).substitute (cycleFamily C n) (familyBox i)).1)
      ((d.mapColours (ribbonToCycle C q) (Coupon' := CycleBox F n) (fun {_ _} f => f)).mapColours
        (cycleFamily C n) (familyBox i)) := by
    rw [Skein.RibbonPicture.ofGraph_substitute, Skein.RibbonPicture.ofGraph_substitute]
    exact (hdraw.mapColours (Coupon' := CycleBox F n)).mapColours
  obtain ⟨d₁, e₁, hd₁⟩ := exists_lift_of_equivalent
    (Skein.RibbonLevel.equivalent_of_isIsotopic_of_isDrawing h₁ hdraw₁ hd) (S₁ := []) (T₁ := [])
      rfl (v := d.mapColours (ribbonToCycle C q) (Coupon' := CycleBox F n) (fun {_ _} f => f)) rfl
  obtain ⟨d₂, e₂, hd₂⟩ := exists_lift_of_equivalent hd₁ (S₁ := []) (T₁ := []) rfl (v := d) rfl
  obtain ⟨c₁, cs₁, W₁, hW₁, hc₁, hcs₁, rfl, rfl⟩ := exists_closeUp_of_map hW₀ e₁
  obtain rfl : c₁ = .inl V := cycleFamily_injective hc₁
  obtain ⟨ρ₁, hρ₁, rfl⟩ := exists_eq_ofFn_of_map hcs₁
  obtain rfl : ρ₁ = Sum.inr := funext fun j => cycleFamily_injective (congrFun hρ₁ j)
  obtain ⟨c, cs, W, hW, hc, hcs, rfl, rfl⟩ := exists_closeUp_of_map hW₁ e₂
  obtain rfl : c = .inl V := by obtain _ | _ := c <;> simp_all
  obtain ⟨ρ₂, hρ₂, rfl⟩ := exists_eq_ofFn_of_map hcs
  have hρ : ∀ j, ∃ a, q a = j ∧ ρ₂ j = .inr a := fun j => by
    have h := congrFun hρ₂ j
    rcases hj : ρ₂ j with _ | a
    · simp [hj] at h
    · exact ⟨a, by simpa [hj] using h, rfl⟩
  choose ρ hρ hρ' using hρ
  obtain rfl : ρ₂ = fun j => .inr (ρ j) := funext hρ'
  refine ⟨toCycles hρ ⟨W, hW⟩, hZ.isCycleWord_of_equivalent e hΛ R' hiso hdraw hρ ⟨W, hW⟩
    (.symm _ _ hd₂), rfl⟩

end DGGPR

end
