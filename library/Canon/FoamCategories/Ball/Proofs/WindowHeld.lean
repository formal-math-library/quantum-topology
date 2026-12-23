/-
Morphisms held outside the disc of a window, and what the comparison in a window asks.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Lemmas.FloerLinks.TangleMaps.Carried
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindPairMap

/-!
# Morphisms held outside a disc

Two morphisms out of the complex of one link are held outside a disc when, in drawings of their
targets that are alike outside it, both factor through one diagram, the first link inside and the
targets outside, by tangle maps in the disc with given properties: the powers of their degrees, or
powers carried from one side.  Such pairs are to go on over columns of the disc and
apart from it, and tangle maps of the degree of a window between its two times are to be rigid.

## Main definitions

* `FloerLinks.LocalMaps.IsTwin`: drawings alike outside a disc.
* `FloerLinks.LocalMaps.RimFollows`: the ends on the rim follow the surface.
* `FloerLinks.LocalMaps.MapProperty`, `powerNormal`, `IsLocalBy`: properties of maps over a
  disc and morphisms that are tangle maps with them in all adapted drawings.
* `FloerLinks.LocalMaps.IsHeldBy`, `IsHeld`: morphisms held outside a disc, by tangle maps
  with given properties or with the powers of their degrees.
* `FloerLinks.LocalMaps.HasTwinExtensions`: twins go on over a column of the disc.
* `FloerLinks.LocalMaps.HasApartHeld`: held pairs go on over small columns apart.
* `FloerLinks.LocalMaps.HasHeldRigidity`: rigidity over isotopy and layered Morse windows.
* `FloerLinks.LocalMaps.HasFlatEquality`: flat windows have one value.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

/-- Two drawings are alike outside the round disc at `o` of radius `ρ`: the charts take it onto the
disc at `c` of radius `r` and are equal outside its interior, and the diagrams agree there. -/
structure IsTwin {L L' : Canon.Link} (c : ℝ × ℝ) (r : ℝ) (A : Drawn L) (A' : Drawn L')
    (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ) : Prop where
  radius_pos : 0 < ρ
  agree : AgreeOutside A.diagram A'.diagram (Canon.roundDisc o ρ) m
  rim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ)
  rim' : TouchesRimAtEnds A'.diagram (Canon.roundDisc o ρ)
  chart_disc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  chart_disc' : A'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  eqOn : EqOn A.chart A'.chart (Canon.openRoundDisc o ρ)ᶜ

/-- The chart of the second drawing takes the ends on the rim of the first to where the surface
carries them from the time `a` to `τ`. -/
def RimFollows {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a τ : ℝ)
    {L L' : Canon.Link} (A₀ : Drawn L) (A : Drawn L') : Prop :=
  ∃ (n : ℕ) (e e' : Fin n → Canon.PictureEnd), L.IsRimList c r e ∧ L'.IsRimList c r e' ∧
    G.IsRimMotion c r a τ e e' ∧
    ∀ j, A.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e' j).1

/-- A property of chain maps over a disc, read with the number of crossings outside it and a
degree. -/
abbrev MapProperty (N : ℕ) : Type _ :=
  ∀ ⦃D D' : GlFoam.DrawnDiagram⦄ ⦃d : ℤ⦄, ℕ → ℤ → GradedChainMap N D D' d → Prop

/-- The degree of a tangle map with a property may be rewritten. -/
theorem exists_recastBy {N : ℕ} (P : MapProperty N) {D D' : GlFoam.DrawnDiagram}
    {U : Set (ℝ × ℝ)} {m : ℕ} {d₀ d e₀ e : ℤ} (hd : d₀ = d) (he : e₀ = e)
    {f : GradedChainMap N D D' d₀} (hT : TangleMaps.IsTangleMap U m f) (hP : P m e₀ f) :
    ∃ f' : GradedChainMap N D D' d, TangleMaps.IsTangleMap U m f' ∧ P m e f' ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f' =
        FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f := by
  subst hd he
  exact ⟨f, hT, hP, rfl⟩

/-- In every pair of drawings adapted to two times of a pair of cuts the morphism is, read through
comparisons, the class of a tangle map of the degree `e` with the property. -/
def IsLocalBy {N : ℕ} (Q : MapProperty N) {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}
    {c : ℝ × ℝ} {r a b : ℝ} {X Y W W' : Canon.DrawnDiagram}
    (K : T.ColumnCut c r a b X.drawing Y.drawing) (s t : ℝ) (e : ℤ)
    (φ : obj N W ⟶ obj N W') : Prop :=
  ∀ (A : Drawn W.link) (B : Drawn W'.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
    SectionsAdapted K s t A B o ρ m →
    ∃ (f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * e))
      (α : (drawn W).kom N ⟶ A.kom N) (β : (drawn W').kom N ⟶ B.kom N),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ Q m e f ∧
      IsComparison (drawn W) A α ∧ IsComparison (drawn W') B β ∧
      φ ≫ β = α ≫ FoamKom.homMk f

variable (N : ℕ)

/-- The power of the root value that the degree fixes, as a property. -/
def powerNormal : MapProperty N := fun _ _ _ _ e f => IsPowerNormal e f

/-- The morphisms `φ` and `φ'` from `U` at the time `a` to `X` and `X'` at the time `τ` are held
outside the disc: in twin drawings of `X` and `X'` they are one morphism to a diagram that is the
drawing `A₀` of `U` inside and theirs outside, followed by tangle maps in the disc of the degrees
`e` and `e'` with the properties `P` and `P'`. -/
def IsHeldBy (P P' : MapProperty N) {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁)
    (c : ℝ × ℝ) (r a τ : ℝ)
    {U : Canon.DrawnDiagram} (A₀ : Drawn U.link) (o : ℝ × ℝ) (ρ : ℝ) (m₀ : ℕ) (e e' : ℤ)
    {X X' : Canon.DrawnDiagram} (φ : obj N U ⟶ obj N X) (φ' : obj N U ⟶ obj N X') : Prop :=
  ∃ (A : Drawn X.link) (A' : Drawn X'.link) (E : GlFoam.DrawnDiagram) (m : ℕ)
    (μ : obj N U ⟶ (⟨E⟩ : FoamKom N))
    (f : GradedChainMap N E A.diagram ((1 - (N : ℤ)) * e))
    (f' : GradedChainMap N E A'.diagram ((1 - (N : ℤ)) * e'))
    (α : (drawn X).kom N ⟶ A.kom N) (α' : (drawn X').kom N ⟶ A'.kom N),
    IsTwin c r A A' o ρ m ∧ RimFollows G c r a τ A₀ A ∧
    SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m ∧
    AgreeOutside E A.diagram (Canon.roundDisc o ρ) m ∧
    TouchesRimAtEnds E (Canon.roundDisc o ρ) ∧
    TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ P m e f ∧
    TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f' ∧ P' m e' f' ∧
    IsComparison (drawn X) A α ∧ IsComparison (drawn X') A' α' ∧
    φ ≫ α = μ ≫ FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := A.kom N) f ∧
    φ' ≫ α' = μ ≫ FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := A'.kom N) f'

/-- The morphisms are held outside the disc by tangle maps with the powers of their degrees. -/
def IsHeld {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a τ : ℝ)
    {U : Canon.DrawnDiagram} (A₀ : Drawn U.link) (o : ℝ × ℝ) (ρ : ℝ) (m₀ : ℕ) (e e' : ℤ)
    {X X' : Canon.DrawnDiagram} (φ : obj N U ⟶ obj N X) (φ' : obj N U ⟶ obj N X') : Prop :=
  IsHeldBy N (powerNormal N) (powerNormal N) G c r a τ A₀ o ρ m₀ e e' φ φ'

/-- Over a column of two surfaces that agree outside its disc, twins have twin drawings at the
last time that are adapted to them. -/
def HasTwinExtensions : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ}
    {X X' Y Y' : Canon.DrawnDiagram}, G.IsColumn c r s t → G'.IsColumn c r s t →
    AgreeOff G G' c r (Icc s t) → G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
    G.IsSliceAt t Y.link → G'.IsSliceAt t Y'.link →
    ∀ (K : G.ColumnCut c r s t X.drawing Y.drawing)
      (K' : G'.ColumnCut c r s t X'.drawing Y'.drawing)
      {A : Drawn X.link} {A' : Drawn X'.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
      IsTwin c r A A' o ρ m → ∃ (B : Drawn Y.link) (B' : Drawn Y'.link),
        SectionsAdapted K s t A B o ρ m ∧ SectionsAdapted K' s t A' B' o ρ m ∧
          IsTwin c r B B' o ρ m

/-- Over small elementary columns apart from the disc of a window pairs held with the properties,
from a drawing of the first slice that fits the disc, have values that keep them held. -/
def HasApartHeldBy (P P' : MapProperty N) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁}, G.IsFine → G'.IsFine →
    ∀ {c : ℝ × ℝ} {r a b : ℝ}, IsWindowPair G G' c r a b →
    ∃ δ > 0, ∀ {s t : ℝ} {x : ℝ × ℝ} {r' : ℝ} {k : ℤ}, a ≤ s → t ≤ b →
      Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSmallColumn δ 0 x r' s t → G'.IsSmallColumn δ 0 x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (Canon.roundDisc c r) ∧
        G'.IsGenericOver τ (Canon.roundDisc c r)) →
      ∀ {U X X' : Canon.DrawnDiagram} {A₀ : Drawn U.link} {o : ℝ × ℝ} {ρ : ℝ} {m₀ : ℕ} {e e' : ℤ}
        {φ : obj N U ⟶ obj N X} {φ' : obj N U ⟶ obj N X'},
        G.IsSliceAt a U.link → A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ →
        (∀ i : Fin A₀.diagram.numCrossings, m₀ ≤ (i : ℕ) →
          FoamCat.corners A₀.diagram i ⊆ interior (Canon.roundDisc o ρ)) →
        G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        IsHeldBy N P P' G c r a s A₀ o ρ m₀ e e' φ φ' →
          ∃ (Y Y' : Canon.DrawnDiagram) (ψ : obj N X ⟶ obj N Y) (ψ' : obj N X' ⟶ obj N Y'),
            (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G s X t Y ψ ∧
            (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G' s X' t Y' ψ' ∧
            IsHeldBy N P P' G c r a t A₀ o ρ m₀ e e' (φ ≫ ψ) (φ' ≫ ψ')

/-- Over small elementary columns apart from the disc of a window held pairs have values that
keep them held. -/
def HasApartHeld : Prop := HasApartHeldBy N (powerNormal N) (powerNormal N)

/-- Over an isotopy or layered Morse window, the inside at the first time, its crossings having
their corners in the open disc, and that at the last, the ends on the rim following the surface,
are rigid in the degree that is passed. -/
def HasHeldRigidity : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d e : ℤ},
    G.IsFine → G.IsGenericOver a univ → G.IsGenericOver b univ →
    (G.IsIsotopyWindow c r a b ∨ G.IsLayeredWindow c r a b) →
    (∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) →
    G.HasLocalDegree d c r a b e →
    ∀ {U V : Canon.DrawnDiagram}, G.IsSliceAt a U.link → G.IsSliceAt b V.link →
    ∀ {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}
      {m₀ m : ℕ}, 0 < ρ → A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      RimFollows G c r a b A₀ A →
      FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ →
      (∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
        FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ)) →
      TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ) →
      TouchesRimAtEnds E (Canon.roundDisc o ρ) →
      TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
      AgreeOutside E A.diagram (Canon.roundDisc o ρ) m →
      SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m →
        TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * e)

/-- Two fine surfaces have one value over the time of a pair of flat windows. -/
def HasFlatEquality : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁}, G.IsFine → G'.IsFine →
    ∀ {c : ℝ × ℝ} {r a b : ℝ}, IsWindowPair G G' c r a b → G.IsFlatWindow c r a b →
    G'.IsFlatWindow c r a b → ∀ {U V : Canon.DrawnDiagram}, G.IsSliceAt a U.link →
      G'.IsSliceAt a U.link → G.IsSliceAt b V.link → G'.IsSliceAt b V.link →
      ∀ {φ φ' : obj N U ⟶ obj N V},
        (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G a U b V φ →
        (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G' a U b V φ' → φ = φ'

end FloerLinks.LocalMaps

end
