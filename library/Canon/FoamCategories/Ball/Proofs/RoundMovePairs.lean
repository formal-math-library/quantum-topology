/-
The maps of round moves as tangle maps of adapted drawings.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoveRigidity
import Canon.FoamCategories.Ball.Proofs.FlatColumns
import Canon.FoamCategories.Ball.Proofs.MoveEquivs

/-!
# Round moves in adapted drawings

The two diagrams of a round move are redrawn outside the disc of the move until the drawings are
adapted to a column about its disc.  The pieces of the move make an equivalence in the new
drawings, the two comparisons pass it, and it is a tangle map in the round disc as well.

## Main definitions

* `FloerLinks.LocalMaps.HasOuterPassing`: maps of pieces in a disc pass redrawings outside it.
* `FloerLinks.LocalMaps.HasRoundMovePowers`: the maps of round moves have the power of degree
  zero.
* `FloerLinks.LocalMaps.HasRoundMoveDrawings`: the drawings exist.

## Main results

* `FloerLinks.LocalMaps.hasRoundMovePowers`: the powers from two colours on.
* `FloerLinks.LocalMaps.exists_pair_of_isTangleMap`: tangle maps over the disc of a round move
  have pairs.
* `FloerLinks.LocalMaps.hasRoundMovePairs`: **round moves have pairs.**
* `FloerLinks.LocalMaps.hasRoundMoveEquivs`: round moves have equivalences.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Chain maps made of the same pieces in a disc commute with the comparisons of two pairs of
drawings of two links that differ only outside the disc, both in the same way. -/
def HasOuterPassing (N : ℕ) : Prop :=
  ∀ {L L' : Canon.Link}, L.IsGeneric → L'.IsGeneric →
    ∀ {A A₁ : Drawn L} {A' A₁' : Drawn L'} {U : Set (ℝ × ℝ)} {m m₁ : ℕ} {d : ℤ},
    AgreeOutside A.diagram A'.diagram U m → AgreeOutside A₁.diagram A₁'.diagram U m₁ →
    SameInside A.diagram A₁.diagram U m m₁ → SameInside A'.diagram A₁'.diagram U m m₁ →
    EqOn A.chart A₁.chart U → EqOn A'.chart A₁'.chart U →
    EqOn A.chart A'.chart (interior U)ᶜ → EqOn A₁.chart A₁'.chart (interior U)ᶜ →
    ∀ {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
      {f : GradedChainMap N A.diagram A'.diagram d}
      {f₁ : GradedChainMap N A₁.diagram A₁'.diagram d},
      TangleMaps.IsTangleTerms A.diagram A'.diagram U m tf d →
      IsLocalMapWith U m tf f → IsLocalMapWith U m₁ tf f₁ →
      ∀ {α : A.kom N ⟶ A₁.kom N} {α' : A'.kom N ⟶ A₁'.kom N},
        IsComparison A A₁ α → IsComparison A' A₁' α' →
        FoamKom.homMk (X := A.kom N) (Y := A'.kom N) f ≫ α' =
          α ≫ FoamKom.homMk (X := A₁.kom N) (Y := A₁'.kom N) f₁

/-- The maps of round moves have the power of degree zero. -/
def HasRoundMovePowers (N : ℕ) : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    EventValues.IsRoundMove X Y E U F c r₀ r₁ → IsPowerNormal 0 F

/-- A column about the disc of a round move has adapted drawings that keep the diagrams and the
placements in the disc of the move, with the same crossings outside it and outside the round
disc. -/
def HasRoundMoveDrawings (N : ℕ) : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    EventValues.IsRoundMove X Y E U F c r₀ r₁ →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      r ∈ Ioo r₀ r₁ → G.IsColumn c r a b → E.toSlab.IsPart G a b →
      ∀ {m : ℕ}, AgreeOutside X.diagram Y.diagram U m →
        ∃ (A : Drawn (MovieUnique.placed X).link) (B : Drawn (MovieUnique.placed Y).link)
          (o : ℝ × ℝ) (ρ : ℝ) (m₁ : ℕ),
          SectionsAdapted K a b A B o ρ m₁ ∧ U ⊆ Canon.roundDisc o ρ ∧
          AgreeOutside A.diagram B.diagram U m₁ ∧ SameInside X.diagram A.diagram U m m₁ ∧
          SameInside Y.diagram B.diagram U m m₁ ∧ EqOn X.chart A.chart U ∧
          EqOn Y.chart B.chart U ∧ EqOn A.chart B.chart (interior U)ᶜ

variable {N : ℕ}

/-- From two colours on the maps of round moves have the power of degree zero. -/
theorem hasRoundMovePowers (hN : 2 ≤ N) : HasRoundMovePowers N :=
  fun _ _ _ _ _ _ _ _ hmove => isPowerNormal_of_isReidemeisterMap hN hmove.isMap

/-- A map homotopic to one with the power of a degree has it too. -/
theorem IsPowerNormal.of_isHomotopic {D D' : GlFoam.DrawnDiagram} {d e : ℤ}
    (hD' : D'.IsUncoloured) {f g : GradedChainMap N D D' e} (h : FoamKom.IsHomotopic f g)
    (hg : IsPowerNormal d g) : IsPowerNormal d f := by
  obtain ⟨p, hp, hn, hb⟩ := hg
  exact ⟨p, hp, hn.of_isHomotopic hD' h, fun hd => (hb hd).of_isHomotopic h⟩

section Equivalence

variable (hC : HasComparisons N) (hQ : HasComparisonPowers N) (hT : HasTangleAlgebra N)
  (hO : HasOuterPassing N) (hp : HasRoundMovePowers N) (hG : HasRoundMoveDrawings N)
  {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
  {F : GradedChainMap N X.diagram Y.diagram 0} {c : ℝ × ℝ} {r₀ r₁ : ℝ}

include hC hQ hO in
/-- A map of pieces with the power of degree zero passes redrawings outside the disc: the same
pieces have this power in the new drawings and commute with two comparisons. -/
theorem exists_comparisons_of_redrawn {A : Drawn (MovieUnique.placed X).link}
    {B : Drawn (MovieUnique.placed Y).link} {m m₁ : ℕ}
    (hag : AgreeOutside X.diagram Y.diagram U m) (hagAB : AgreeOutside A.diagram B.diagram U m₁)
    (hXA : SameInside X.diagram A.diagram U m m₁) (hYB : SameInside Y.diagram B.diagram U m m₁)
    (hchX : EqOn X.chart A.chart U) (hchY : EqOn Y.chart B.chart U)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (hchAB : EqOn A.chart B.chart (interior U)ᶜ)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (htf : TangleMaps.IsTangleTerms X.diagram Y.diagram U m tf 0) (hF : IsLocalMapWith U m tf F)
    (hFp : IsPowerNormal 0 F) {f : GradedChainMap N A.diagram B.diagram 0}
    (hf : IsLocalMapWith U m₁ tf f) :
    IsPowerNormal 0 f ∧ ∃ (α : (ofDrawnLink X).kom N ⟶ A.kom N)
      (β : (ofDrawnLink Y).kom N ⟶ B.kom N), IsComparison (ofDrawnLink X) A α ∧
        IsComparison (ofDrawnLink Y) B β ∧
        FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) F ≫ β = α ≫ FoamKom.homMk f := by
  have gX := (MovieUnique.placed X).drawing.generic
  have gY := (MovieUnique.placed Y).drawing.generic
  obtain ⟨α, hα⟩ := hC.exists_comparison gX (ofDrawnLink X) A
  obtain ⟨α', hα'⟩ := hC.exists_comparison gX A (ofDrawnLink X)
  obtain ⟨β, hβ⟩ := hC.exists_comparison gY (ofDrawnLink Y) B
  have e : FoamKom.homMk (X := (ofDrawnLink X).kom N) (Y := (ofDrawnLink Y).kom N) F ≫ β =
      α ≫ FoamKom.homMk (X := A.kom N) (Y := B.kom N) f :=
    hO (A := ofDrawnLink X) (A₁ := A) (A' := ofDrawnLink Y) (A₁' := B) gX gY hag hagAB hXA hYB
      hchX hchY hch hchAB htf hF hf hα hβ
  -- the map in the new drawings is homotopic to the old one between two comparisons
  have e' : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f =
      α' ≫ FoamKom.homMk (X := (ofDrawnLink X).kom N) (Y := (ofDrawnLink Y).kom N) F ≫ β := by
    rw [e, ← Category.assoc, hC.unique gX (hα'.trans hα) (.refl A), Category.id_comp]
  obtain ⟨u, rfl, hup⟩ := hQ gX hα'
  obtain ⟨v, rfl, hvp⟩ := hQ gY hβ
  let F' : GradedChainMap N (ofDrawnLink X).diagram (ofDrawnLink Y).diagram 0 := F
  have hcomp : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f =
      FoamKom.homMk (X := A.kom N) (Y := B.kom N) (FoamKom.compose u (FoamKom.compose F' v)) := by
    rw [FoamKom.homMk_compose (X := A.kom N) (Y := (ofDrawnLink X).kom N) (Z := B.kom N),
      FoamKom.homMk_compose (X := (ofDrawnLink X).kom N) (Y := (ofDrawnLink Y).kom N)
        (Z := B.kom N)]
    exact e'
  refine ⟨IsPowerNormal.of_isHomotopic B.uncoloured (FoamKom.homMk_eq_iff.1 hcomp) ?_, α,
    FoamKom.homMk v, hα, hβ, e⟩
  exact hup.compose (D' := X.diagram) X.uncoloured B.uncoloured (.inl rfl)
    (hFp.compose Y.uncoloured B.uncoloured (.inl rfl) hvp)

include hC hQ hT hO hG in
/-- **Over the disc of a round move every tangle map with the power of degree zero has a pair**:
in adapted drawings of a column about the disc it is, through comparisons, such a map too. -/
theorem exists_pair_of_isTangleMap (hmove : EventValues.IsRoundMove X Y E U F c r₀ r₁)
    {H : GradedChainMap N X.diagram Y.diagram 0} {m₀ : ℕ} (hH : TangleMaps.IsTangleMap U m₀ H)
    (hHp : IsPowerNormal 0 H) {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
    (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing)
    (hr : r ∈ Ioo r₀ r₁) (hcol : G.IsColumn c r a b) (hpart : E.toSlab.IsPart G a b) :
    ∃ (A : Drawn (MovieUnique.placed X).link) (B : Drawn (MovieUnique.placed Y).link)
      (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ), SectionsAdapted K a b A B o ρ m ∧
      ∃ (f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0))
        (α : (ofDrawnLink X).kom N ⟶ A.kom N) (β : (ofDrawnLink Y).kom N ⟶ B.kom N),
        TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal 0 f ∧
          IsComparison (ofDrawnLink X) A α ∧ IsComparison (ofDrawnLink Y) B β ∧
          FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) H ≫ β = α ≫ FoamKom.homMk f := by
  obtain ⟨hag, tf, hlf, htf⟩ := hH
  obtain ⟨A, B, o, ρ, m, h, hsub, hagAB, hXA, hYB, hchX, hchY, hchAB⟩ :=
    hG X Y E U F c r₀ r₁ hmove G K hr hcol hpart hag
  obtain ⟨f, hf⟩ := htf A.diagram B.diagram m hagAB hXA hYB
  obtain ⟨hfp, α, β, hα, hβ, e⟩ := exists_comparisons_of_redrawn hC hQ hO hag hagAB hXA hYB hchX
    hchY hmove.chart_eq hchAB htf hlf hHp hf
  obtain ⟨f', hf', hfp', e'⟩ := exists_recast (mul_zero (1 - (N : ℤ))).symm rfl
    (hT.enlarge hsub le_rfl h.agree (.of_sameInside hagAB hXA hYB htf hf)) hfp
  exact ⟨A, B, o, ρ, m, h, f', α, β, hf', hfp', hα, hβ, by rw [e', e]⟩

include hC hQ hT hO hp hG

/-- **Round moves have pairs.** -/
theorem hasRoundMovePairs : HasRoundMovePairs N := by
  intro X Y E U F c r₀ r₁ hmove L₀ L₁ G r a b K hr hcol hpart
  obtain ⟨m, hF⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hmove.isMap
  exact exists_pair_of_isTangleMap hC hQ hT hO hG hmove hF (hp X Y E U F c r₀ r₁ hmove) G K hr
    hcol hpart

/-- **Round moves have equivalences.** -/
theorem hasRoundMoveEquivs : HasRoundMoveEquivs N := by
  intro X Y E U F c r₀ r₁ hmove L₀ L₁ G r a b K hr hcol hpart
  obtain ⟨m₀, _, tf, tg, hag, hF, -, -, ht, -⟩ := hmove.isMap.exists_matrix
  obtain ⟨A, B, o, ρ, m, h, hsub, hagAB, hXA, hYB, hchX, hchY, hchAB⟩ :=
    hG X Y E U F c r₀ r₁ hmove G K hr hcol hpart hag
  obtain ⟨f, g, hf, hg, hfg⟩ := ht A.diagram B.diagram m hagAB hXA hYB
  have htf : TangleMaps.IsTangleTerms X.diagram Y.diagram U m₀ tf 0 := fun D D' n hA hs hs' =>
    let ⟨u, _, hu, _⟩ := ht D D' n hA hs hs'
    ⟨u, hu⟩
  have htg : TangleMaps.IsTangleTerms Y.diagram X.diagram U m₀ tg 0 := fun D D' n hA hs hs' =>
    let ⟨_, v, _, hv, _⟩ := ht D' D n hA.symm hs' hs
    ⟨v, hv⟩
  obtain ⟨hfp, -⟩ := exists_comparisons_of_redrawn hC hQ hO hag hagAB hXA hYB hchX hchY
    hmove.chart_eq hchAB htf hF (hp X Y E U F c r₀ r₁ hmove) hf
  obtain ⟨q, -, -, hb⟩ := hfp.inverse A.uncoloured hfg
  exact ⟨A, B, o, ρ, m, h, f, g, q,
    hT.enlarge hsub le_rfl h.agree (.of_sameInside hagAB hXA hYB htf hf),
    hT.enlarge hsub le_rfl h.agree.symm (.of_sameInside hagAB.symm hYB hXA htg hg), hfg, hb rfl⟩

end Equivalence

end FloerLinks.LocalMaps

end
