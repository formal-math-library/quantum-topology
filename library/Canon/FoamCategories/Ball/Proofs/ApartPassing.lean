/-
Local morphisms of columns apart are passed by the tangle maps of twins.
-/
import Canon.FoamCategories.Ball.Proofs.OuterRedrawings
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Passing columns apart from a window

Twins at the first time are redrawn outside their disc, the insides and the charts on them kept,
so that a second round disc apart is that of the column, and both are carried over the column with
their insides.  The tangle maps of the first disc pass the redrawing and the tangle map of the
second, the crossings being renumbered, and the pieces of that map give the local morphism of the
other surface.

## Main definitions

* `FloerLinks.LocalMaps.Drawn.renumber`: a drawing with the crossings renumbered.
* `FloerLinks.LocalMaps.HasApartInterchange`: tangle maps in disjoint discs pass each other.
* `FloerLinks.LocalMaps.HasApartTwinDrawings`: the drawings exist.

## Main results

* `FloerLinks.LocalMaps.PassesDisc.trans`: passing composes.
* `FloerLinks.LocalMaps.hasApartPassing`: **columns apart are passed.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A drawing with its crossings numbered in another order. -/
def Drawn.renumber {L : Canon.Link} (A : Drawn L)
    (σ : Equiv.Perm (Fin A.diagram.numCrossings)) : Drawn L where
  diagram := FoamCat.renumber A.diagram σ
  uncoloured e := A.uncoloured e
  apart := MoveStep.crossingsApart_renumber A.apart σ
  chart := A.chart
  draws := MoveStep.draws_renumber A.draws σ

/-- A tangle map in a second disc, between two renumberings, is passed by the tangle maps of the
first disc, in front by one morphism for two pairs of diagrams that differ inside the first. -/
def HasApartInterchange (N : ℕ) : Prop :=
  ∀ {A A' B B' E : GlFoam.DrawnDiagram} {o o' : ℝ × ℝ} {ρ ρ' : ℝ} {m₁ m₂ n n' : ℕ} {d : ℤ}
    (σ : Equiv.Perm (Fin A.numCrossings)) (σ' : Equiv.Perm (Fin A'.numCrossings))
    (τ : Equiv.Perm (Fin B.numCrossings)) (τ' : Equiv.Perm (Fin B'.numCrossings)),
    Disjoint (Canon.roundDisc o ρ) (Canon.roundDisc o' ρ') →
    AgreeOutside E A (Canon.roundDisc o ρ) m₁ → AgreeOutside A A' (Canon.roundDisc o ρ) m₁ →
    AgreeOutside B B' (Canon.roundDisc o ρ) m₂ →
    SameInside A B (Canon.roundDisc o ρ) m₁ m₂ → SameInside A' B' (Canon.roundDisc o ρ) m₁ m₂ →
    TouchesRimAtEnds E (Canon.roundDisc o ρ) → TouchesRimAtEnds A (Canon.roundDisc o ρ) →
    TouchesRimAtEnds A' (Canon.roundDisc o ρ) → TouchesRimAtEnds B (Canon.roundDisc o ρ) →
    TouchesRimAtEnds B' (Canon.roundDisc o ρ) →
    AgreeOutside (renumber A σ) (renumber B τ) (Canon.roundDisc o' ρ') n →
    AgreeOutside (renumber A' σ') (renumber B' τ') (Canon.roundDisc o' ρ') n' →
    SameInside (renumber A σ) (renumber A' σ') (Canon.roundDisc o' ρ') n n' →
    SameInside (renumber B τ) (renumber B' τ') (Canon.roundDisc o' ρ') n n' →
    TouchesRimAtEnds (renumber A σ) (Canon.roundDisc o' ρ') →
    TouchesRimAtEnds (renumber B τ) (Canon.roundDisc o' ρ') →
    TouchesRimAtEnds (renumber A' σ') (Canon.roundDisc o' ρ') →
    TouchesRimAtEnds (renumber B' τ') (Canon.roundDisc o' ρ') →
    ∀ {tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
      {g : GradedChainMap N (renumber A σ) (renumber B τ) d}
      {g' : GradedChainMap N (renumber A' σ') (renumber B' τ') d},
      TangleMaps.IsTangleTerms (renumber A σ) (renumber B τ) (Canon.roundDisc o' ρ') n tg d →
      IsLocalMapWith (Canon.roundDisc o' ρ') n tg g →
      IsLocalMapWith (Canon.roundDisc o' ρ') n' tg g' →
      ∀ {u : GradedChainMap N A (renumber A σ) 0} {u' : GradedChainMap N A' (renumber A' σ') 0}
        {w : GradedChainMap N B (renumber B τ) 0} {w' : GradedChainMap N B' (renumber B' τ') 0},
        IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u →
        IsTracingMap (D := A') (D' := renumber A' σ') PlaneIsotopy.refl σ' u' →
        IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w →
        IsTracingMap (D := B') (D' := renumber B' τ') PlaneIsotopy.refl τ' w' →
        ∀ {χ : (⟨A⟩ : FoamKom N) ⟶ ⟨B⟩} {χ' : (⟨A'⟩ : FoamKom N) ⟶ ⟨B'⟩},
          χ ≫ FoamKom.homMk w = FoamKom.homMk u ≫ FoamKom.homMk g →
          χ' ≫ FoamKom.homMk w' = FoamKom.homMk u' ≫ FoamKom.homMk g' →
          ∃ (E₂ : GlFoam.DrawnDiagram) (ε : (⟨E⟩ : FoamKom N) ⟶ ⟨E₂⟩),
            SameInside E E₂ (Canon.roundDisc o ρ) m₁ m₂ ∧
            AgreeOutside E₂ B (Canon.roundDisc o ρ) m₂ ∧
            TouchesRimAtEnds E₂ (Canon.roundDisc o ρ) ∧
            PassesDisc N (Canon.roundDisc o ρ) m₁ m₂ (A := A) (B := B) ε χ ∧
            PassesDisc N (Canon.roundDisc o ρ) m₁ m₂ (A := A') (B := B') ε χ'

/-- Over a column apart from the disc of a window, twins are redrawn outside their disc and go on
to twins with the same insides, the ends on the rim following the surface; with the crossings
renumbered both pairs are adapted to the column and have one tangle pair in its disc. -/
def HasApartTwinDrawings : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ},
    G.IsWindow c r a b → G'.IsWindow c r a b → AgreeOff G G' c r (Icc a b) →
    ∀ {s t : ℝ} {x : ℝ × ℝ} {r' : ℝ}, a ≤ s → t ≤ b →
    Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) → G.IsColumn x r' s t →
    G'.IsColumn x r' s t →
    (∀ τ ∈ Icc s t, G.IsGenericOver τ (Canon.roundDisc c r) ∧
      G'.IsGenericOver τ (Canon.roundDisc c r)) →
    ∀ {X X' Y Y' : Canon.DrawnDiagram} {A : Drawn X.link} {A' : Drawn X'.link} {o : ℝ × ℝ}
      {ρ : ℝ} {m : ℕ}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link → G.IsSliceAt t Y.link →
      G'.IsSliceAt t Y'.link → IsTwin c r A A' o ρ m →
      ∀ (K : G.ColumnCut x r' s t X.drawing Y.drawing)
        (K' : G'.ColumnCut x r' s t X'.drawing Y'.drawing),
        ∃ (A₁ : Drawn X.link) (A₁' : Drawn X'.link) (B : Drawn Y.link) (B' : Drawn Y'.link)
          (σ : Equiv.Perm (Fin A₁.diagram.numCrossings))
          (σ' : Equiv.Perm (Fin A₁'.diagram.numCrossings))
          (τ : Equiv.Perm (Fin B.diagram.numCrossings))
          (τ' : Equiv.Perm (Fin B'.diagram.numCrossings))
          (o' : ℝ × ℝ) (ρ' : ℝ) (m₁ m₂ n n' : ℕ),
          IsTwin c r A₁ A₁' o ρ m₁ ∧ IsTwin c r B B' o ρ m₂ ∧
          EqOn A.chart A₁.chart (Canon.roundDisc o ρ) ∧
          EqOn A'.chart A₁'.chart (Canon.roundDisc o ρ) ∧
          SameInside A.diagram A₁.diagram (Canon.roundDisc o ρ) m m₁ ∧
          SameInside A'.diagram A₁'.diagram (Canon.roundDisc o ρ) m m₁ ∧
          SameInside A₁.diagram B.diagram (Canon.roundDisc o ρ) m₁ m₂ ∧
          SameInside A₁'.diagram B'.diagram (Canon.roundDisc o ρ) m₁ m₂ ∧
          (∀ (j : ℕ) (l : Fin j → Canon.PictureEnd), X.link.IsRimList c r l →
            ∃ l' : Fin j → Canon.PictureEnd, Y.link.IsRimList c r l' ∧
              G.IsRimMotion c r s t l l' ∧
              ∀ i, B.chart (A.chart.symm (planeProj (l i).1)) = planeProj (l' i).1) ∧
          Disjoint (Canon.roundDisc o ρ) (Canon.roundDisc o' ρ') ∧
          SectionsAdapted K s t (A₁.renumber σ) (B.renumber τ) o' ρ' n ∧
          SectionsAdapted K' s t (A₁'.renumber σ') (B'.renumber τ') o' ρ' n' ∧
          SameInside (A₁.renumber σ).diagram (A₁'.renumber σ').diagram
            (Canon.roundDisc o' ρ') n n' ∧
          SameInside (B.renumber τ).diagram (B'.renumber τ').diagram (Canon.roundDisc o' ρ') n n'

variable {N : ℕ}

/-- Passing composes. -/
theorem PassesDisc.trans {U : Set (ℝ × ℝ)} {m m₁ m₂ : ℕ}
    {E A E₁ A₁ E₂ B : GlFoam.DrawnDiagram} {ε : (⟨E⟩ : FoamKom N) ⟶ ⟨E₁⟩}
    {χ : (⟨A⟩ : FoamKom N) ⟶ ⟨A₁⟩} {ε' : (⟨E₁⟩ : FoamKom N) ⟶ ⟨E₂⟩}
    {χ' : (⟨A₁⟩ : FoamKom N) ⟶ ⟨B⟩} (h : PassesDisc N U m m₁ ε χ)
    (h' : PassesDisc N U m₁ m₂ ε' χ') (hE : SameInside E E₁ U m m₁)
    (hA : SameInside A A₁ U m m₁) : PassesDisc N U m m₂ (ε ≫ ε') (χ ≫ χ') := by
  intro d f tf hf ht
  obtain ⟨g, hg, e⟩ := h d f tf hf ht
  obtain ⟨g', hg', e'⟩ := h' d g tf hg fun F F' n hag hF hF' =>
    ht F F' n hag (TangleMaps.sameInside_trans hE hF) (TangleMaps.sameInside_trans hA hF')
  exact ⟨g', hg', by rw [← Category.assoc, e, Category.assoc, e', Category.assoc]⟩

/-- The map of renumbering compares a drawing with the renumbered one. -/
theorem isComparison_renumber {L : Canon.Link} (A : Drawn L)
    {σ : Equiv.Perm (Fin A.diagram.numCrossings)}
    {u : GradedChainMap N A.diagram (renumber A.diagram σ) 0}
    (hu : IsTracingMap (D := A.diagram) (D' := renumber A.diagram σ) PlaneIsotopy.refl σ u) :
    IsComparison A (A.renumber σ) (FoamKom.homMk u) :=
  IsComparison.step (B := A.renumber σ) (fun _ => A.chart) hu
    (A.chart.continuous.comp continuous_snd) (fun _ _ => A.draws) (fun _ _ => rfl) fun _ _ => rfl

/-- Five morphisms in a row, bracketed in two ways. -/
theorem comp_regroup {C : Type*} [Category C] {P Q R S T V : C} (p : P ⟶ Q) (q : Q ⟶ R)
    (r : R ⟶ S) (s : S ⟶ T) (t : T ⟶ V) :
    (((p ≫ q) ≫ r) ≫ s) ≫ t = p ≫ q ≫ (r ≫ s) ≫ t := by
  simp only [Category.assoc]

/-- **Local morphisms of columns apart are passed.** -/
theorem hasApartPassing (hC : HasComparisons N) (hT : HasTransport N) (hP : HasPowerLocality N)
    (hO : HasOuterPassing N) (hI : HasApartInterchange N) (hD : HasApartTwinDrawings) :
    HasApartPassing N := by
  intro L₀ L₁ G G' _ _ c r a b hwin hwin' hoff
  refine ⟨1, one_pos, fun {s t x r' k} has htb hdisj hel hel' _ _ hgen {X X' Y Y' A A' M E o ρ m}
    hs hs' ht ht' htw hagE hplE hM hMX hdiscE heqE K K' {ψ} hψ => ?_⟩
  have hcol := hel.toIsColumn
  have hcol' := hel'.toIsColumn
  have gX := X.drawing.generic
  have gX' := X'.drawing.generic
  have gY := Y.drawing.generic
  have gY' := Y'.drawing.generic
  obtain ⟨A₁, A₁', B, B', σ, σ', τ, τ', o', ρ', m₁, m₂, n, n', htw₁, htwB, hch, hch', hAA₁, hAA₁',
    hA₁B, hA₁B', hfollow, hUW, hPQ, hPQ', hPP', hQQ'⟩ :=
    hD hwin hwin' hoff has htb hdisj hcol hcol' hgen hs hs' ht ht' htw K K'
  -- the map of the column in both pairs
  obtain ⟨g, αP, βQ, hgT, hgp, hαP, hβQ, eg⟩ :=
    (locS_ends hcol hs ht).2 hψ (A₁.renumber σ) (B.renumber τ) o' ρ' n hPQ
  obtain ⟨hagPQ, tg, hg, hgt⟩ := hgT
  obtain ⟨g', hg'⟩ := hgt _ _ n' hPQ'.agree hPP' hQQ'
  have hg'T : TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') n' g' :=
    .of_sameInside hPQ'.agree hPP' hQQ' hgt hg'
  have hg'p := hP hPQ.rim hPQ.rim' hPQ'.rim hPQ'.rim' hagPQ hPQ'.agree hPP' hQQ' hg hg' hgp
  -- the comparisons
  obtain ⟨u, hu⟩ := exists_isTracingMap_renumber σ A₁.uncoloured N
  obtain ⟨u', hu'⟩ := exists_isTracingMap_renumber σ' A₁'.uncoloured N
  obtain ⟨w, hw⟩ := exists_isTracingMap_renumber τ B.uncoloured N
  obtain ⟨w', hw'⟩ := exists_isTracingMap_renumber τ' B'.uncoloured N
  obtain ⟨α, hα⟩ := hC.exists_comparison gX (drawn X) A
  obtain ⟨α', hα'⟩ := hC.exists_comparison gX' (drawn X') A'
  obtain ⟨i, hi⟩ := hC.exists_comparison gX A A₁
  obtain ⟨i', hi'⟩ := hC.exists_comparison gX' A' A₁'
  obtain ⟨v, hv⟩ := hC.exists_comparison gY (B.renumber τ) B
  obtain ⟨v', hv'⟩ := hC.exists_comparison gY' (B'.renumber τ') B'
  have hvw : v ≫ FoamKom.homMk w = 𝟙 _ :=
    hC.unique gY (hv.trans (isComparison_renumber B hw)) (.refl _)
  have hvw' : v' ≫ FoamKom.homMk w' = 𝟙 _ :=
    hC.unique gY' (hv'.trans (isComparison_renumber B' hw')) (.refl _)
  have hαP₁ : IsComparison (drawn X) (A₁.renumber σ) ((α ≫ i) ≫ FoamKom.homMk u) :=
    (hα.trans hi).trans (isComparison_renumber A₁ hu)
  obtain rfl := hC.unique gX hαP hαP₁
  -- the two discs pass each other
  have hcr := Adapted.crossesRim_of_rim hwin.radius_pos hwin.rim_transverse hwin.rim_injective
    ⟨has, hcol.lt.le.trans htb⟩ hs
  obtain ⟨E₁, ε₁, hEE₁, hagE₁, hrimE₁, hpass₁⟩ := exists_passesDisc_redrawn hC hO gX gX' hM hMX
    hcr htw htw₁ hAA₁ hAA₁' hch hch' hagE hplE hdiscE heqE
  obtain ⟨hp₁, hp₁'⟩ := hpass₁ hi hi'
  obtain ⟨E₂, ε₂, hE₁E₂, hagE₂, hrimE₂, hp₂, hp₂'⟩ :=
    hI σ σ' τ τ' hUW hagE₁ htw₁.agree htwB.agree hA₁B hA₁B' hrimE₁ htw₁.rim htw₁.rim' htwB.rim
      htwB.rim' hagPQ hPQ'.agree hPP' hQQ' hPQ.rim hPQ.rim' hPQ'.rim hPQ'.rim' hgt hg hg' hu hu'
      hw hw' (χ := (FoamKom.homMk u ≫ FoamKom.homMk g) ≫ v)
      (χ' := (FoamKom.homMk u' ≫ FoamKom.homMk g') ≫ v')
      ((Category.assoc _ _ _).trans ((congrArg _ hvw).trans (Category.comp_id _)))
      ((Category.assoc _ _ _).trans ((congrArg _ hvw').trans (Category.comp_id _)))
  -- the morphism of the other surface
  let j := comparisonIso hC gY' (drawn Y') (B'.renumber τ')
  have hj := isComparison_comparisonIso hC gY' (drawn Y') (B'.renumber τ')
  let αP' := (α' ≫ i') ≫ FoamKom.homMk (X := A₁'.kom N) (Y := (A₁'.renumber σ').kom N) u'
  let γ := FoamKom.homMk (X := (A₁'.renumber σ').kom N) (Y := (B'.renumber τ').kom N) g'
  have hloc : loc N K' k ((αP' ≫ γ) ≫ j.inv) :=
    (locS_ends hcol' hs' ht').1 (hT (K'.start hcol' hs') (K'.finish hcol' ht') hcol' hs' hPQ' hg'T
      hg'p ((hα'.trans hi').trans (isComparison_renumber A₁' hu')) hj
      (by rw [Category.assoc, j.inv_hom_id, Category.comp_id]))
  refine ⟨B, B', E₂, m₂, ε₁ ≫ ε₂, i ≫ (FoamKom.homMk u ≫ FoamKom.homMk g) ≫ v,
    i' ≫ (FoamKom.homMk u' ≫ FoamKom.homMk g') ≫ v', (αP' ≫ γ) ≫ j.inv, α, α', βQ ≫ v,
    j.hom ≫ v', htwB, hfollow, TangleMaps.sameInside_trans hEE₁ hE₁E₂,
    TangleMaps.sameInside_trans hAA₁ hA₁B, TangleMaps.sameInside_trans hAA₁' hA₁B', hagE₂, hrimE₂,
    hloc, hα, hα', hβQ.trans hv, hj.trans hv', ?_, ?_, hp₁.trans hp₂ hEE₁ hAA₁,
    hp₁'.trans hp₂' hEE₁ hAA₁'⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ v) eg).trans (comp_regroup _ _ _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id_assoc j v')).trans
      (comp_regroup _ _ _ _ _))

end FloerLinks.LocalMaps

end
