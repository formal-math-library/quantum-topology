/-
What the laws of the local maps of columns ask of drawings and tangle maps.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMaps

/-!
# Inputs of the laws of local maps

The laws of `FloerLinks.LocalMaps.loc` follow from a few statements: tangle maps compose and
may enlarge their disc; adapted drawings exist, also between two given ones and inside a smaller
disc; drawings of one slice that are adapted to it are compared by a tangle map; while the picture
stays in general position a homeomorphism of the plane carries it along; and over a missed column
tangle maps are rigid.

## Main definitions

* `FloerLinks.LocalMaps.HasTangleAlgebra`: composites and larger discs.
* `FloerLinks.LocalMaps.SectionsAdapted`: drawings adapted to two sections.
* `FloerLinks.LocalMaps.HasAdaptedDrawings`: the drawings exist.
* `FloerLinks.LocalMaps.HasLocalComparisons`: comparisons inside the disc are tangle maps.
* `FloerLinks.LocalMaps.IsCarryingPath`, `FloerLinks.LocalMaps.HasCarriers`: the motion of a
  picture in general position.
* `FloerLinks.LocalMaps.HasMissedRigidity`: rigidity over missed columns.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Tangle maps in one disc compose when the middle diagram reaches the rim only where it leaves
the disc, and are tangle maps in a larger disc. -/
structure HasTangleAlgebra (N : ℕ) : Prop where
  compose : ∀ {D D' D'' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d d' : ℤ}
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'},
    TouchesRimAtEnds D' U → TangleMaps.IsTangleMap U m f → TangleMaps.IsTangleMap U m g →
      TangleMaps.IsTangleMap U m (FoamKom.compose f g)
  enlarge : ∀ {D D' : GlFoam.DrawnDiagram} {U U' : Set (ℝ × ℝ)} {m m' : ℕ} {d : ℤ}
    {f : GradedChainMap N D D' d}, U' ⊆ U → m ≤ m' → AgreeOutside D D' U m →
      TangleMaps.IsTangleMap U' m' f → TangleMaps.IsTangleMap U m f

section Sections

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- The drawings are adapted to the marks of the column at two times. -/
def SectionsAdapted (K : T.ColumnCut c r a b X.drawing Y.drawing) (s t : ℝ) {L L' : Canon.Link}
    (A : Drawn L) (B : Drawn L') (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ) : Prop :=
  IsAdapted c r (fun x : Σ i, Fin (K.numEnds i) => (K.holeAt s x.1 x.2).1)
    (fun x => (K.holeAt t x.1 x.2).1) (K.circleAt s) (K.circleAt t) A B o ρ m

/-- The homeomorphism takes the drawings of the one link to those of the other and back. -/
def Carries (L L' : Canon.Link) (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  ∀ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
    Draws D (Knot.Link.ofPeriodOne L (Equiv.refl _)) h ↔
      Draws D (Knot.Link.ofPeriodOne L' (Equiv.refl _)) (h.trans G)

variable (T) in
/-- Homeomorphisms of the plane that start at the identity and carry the picture of the slice `L`
at time `s` to those of the later slices. -/
structure IsCarryingPath (s t : ℝ) (L : Canon.Link) (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  continuous : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2
  apply_start : ∀ x, G s x = x
  exists_slice : ∀ τ ∈ Icc s t, ∃ L', T.IsSliceAt τ L' ∧ L'.IsGeneric
  carries : ∀ τ ∈ Icc s t, ∀ L', T.IsSliceAt τ L' → L'.IsGeneric → Carries L L' (G τ)

end Sections

/-- Adapted drawings exist: for every pair of cuts, at a time between two adapted drawings, and for
a column inside the disc next to given adapted drawings. -/
structure HasAdaptedDrawings : Prop where
  exists_pair : ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → ∀ K : T.ColumnCut c r a b X.drawing Y.drawing,
        ∃ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
          SectionsAdapted K a b A B o ρ m
  exists_middle : ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y W W' W'' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}
    {s t u : ℝ}, K.Section s W → K.Section t W' → K.Section u W'' →
      T.IsColumn c r a b → T.IsSliceAt a X.link → s ≤ t → t ≤ u →
      ∀ {A : Drawn W.link} {C : Drawn W''.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
        SectionsAdapted K s u A C o ρ m → ∃ B : Drawn W'.link,
          SectionsAdapted K s t A B o ρ m ∧ SectionsAdapted K t u B C o ρ m
  exists_inner : ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c c' : ℝ × ℝ}
    {r r' a b s t : ℝ} {X Y W W' : Canon.DrawnDiagram}
    {K : T.ColumnCut c r a b X.drawing Y.drawing}, K.Section s W → K.Section t W' →
      T.IsColumn c r a b → T.IsSliceAt a X.link → T.IsColumn c' r' s t →
      Canon.roundDisc c' r' ⊆ Canon.openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {A : Drawn W.link} {B : Drawn W'.link}
        {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}, SectionsAdapted K s t A B o ρ m →
        ∃ (A₁ : Drawn W.link) (B₁ : Drawn W'.link) (o' : ℝ × ℝ) (ρ' : ℝ) (m' : ℕ),
          Canon.roundDisc o' ρ' ⊆ Canon.roundDisc o ρ ∧ m ≤ m' ∧
          SectionsAdapted K' s t A₁ B₁ o' ρ' m' ∧ SectionsAdapted K s s A A₁ o ρ m ∧
          SectionsAdapted K s t A₁ B₁ o ρ m ∧ SectionsAdapted K t t B₁ B o ρ m

/-- Two drawings of one slice adapted to the column with the same marks are compared by a tangle
map in the disc. -/
def HasLocalComparisons (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y W : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {t : ℝ},
    K.Section t W → ∀ {A B : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
      SectionsAdapted K t t A B o ρ m →
      ∃ f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0),
        TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal 0 f ∧
          IsComparison A B (FoamKom.homMk f)

/-- While the picture is in general position a path of homeomorphisms carries it along, fixing the
disc of a column and moving its marks as the column does. -/
def HasCarriers : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ},
    T.IsColumn c r a b → T.IsSliceAt a X.link → K.Section s W → K.Section t W' → s ≤ t →
    (∀ τ ∈ Icc s t, T.IsGenericOver τ univ) →
    ∃ G, IsCarryingPath T s t W.link G ∧ G t '' Canon.roundDisc c r = Canon.roundDisc c r ∧
      (∀ i j, G t (planeProj (K.holeAt s i j).1) = planeProj (K.holeAt t i j).1) ∧
      ∀ q, G t '' (planeProj '' K.circleAt s q) = planeProj '' K.circleAt t q

/-- Over a missed column in general position adapted drawings are rigid in degree zero. -/
def HasMissedRigidity (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : Canon.DrawnDiagram}, T.IsColumn c r a b → T.IsSliceAt a X.link →
    T.IsSliceAt b Y.link →
    (∀ p ∈ T.carrier, p.2 ∈ Icc a b → Canon.shadowPoint p ∉ Canon.roundDisc c r) →
    (∀ τ ∈ Icc a b, T.IsGenericOver τ univ) →
    ∀ {K : T.ColumnCut c r a b X.drawing Y.drawing} {A : Drawn X.link} {B : Drawn Y.link}
      {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}, SectionsAdapted K a b A B o ρ m →
      TangleMaps.IsRigid N A.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0)

end FloerLinks.LocalMaps

end
