/-
The maps of columns: tangle maps between drawings adapted to the cuts.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.FoamCategories.Ball.Proofs.ColumnRule
import Canon.FoamCategories.Ball.Proofs.MovieUnique
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FloerLinks.TangleMaps.Basic
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Local maps of columns

A drawing of a link of the other part of the library is a diagram of segments placed on it by a chart.  Two
drawings of one link are compared by the maps of isotopies of the plane along which the link rests,
and their composites.  A pair of drawings is adapted to two slices of a column when the charts take
a round disc onto the disc of the column, the diagrams agree outside it, and the chart of the
second takes the places of the ends and circles outside to where they are carried.  A morphism is
local between the slices when in every adapted pair it is, read through comparisons, the class of
a tangle map of the degree of the column with the power of the root value that this degree fixes.

## Main definitions

* `FloerLinks.LocalMaps.Drawn`: a drawing of a link.
* `FloerLinks.LocalMaps.IsComparison`: the maps that compare two drawings of one link.
* `FloerLinks.LocalMaps.IsAdapted`: drawings adapted to two slices of a column.
* `FloerLinks.LocalMaps.obj`, `loc`, `locS`, `rel`: the data of `FloerLinks.ColumnRule`.
* `FloerLinks.LocalMaps.HasComparisons`: comparisons exist and are unique.
* `FloerLinks.LocalMaps.read`: the object at a drawn link is the complex of its diagram.
-/

noncomputable section

open CategoryTheory FoamCat Set
open scoped Manifold ContDiff

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A drawing of a link: a diagram of segments with crossings apart and the chart that places it
on the projection. -/
structure Drawn (L : Canon.Link) where
  /-- The diagram. -/
  diagram : GlFoam.DrawnDiagram
  /-- All colours are one. -/
  uncoloured : diagram.IsUncoloured
  /-- A plain segment lies between any two crossings. -/
  apart : CrossingsApart diagram
  /-- The homeomorphism of the plane that places the diagram. -/
  chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  /-- The diagram is drawn on the link, read with period `2π`. -/
  draws : Draws diagram (Knot.Link.ofPeriodOne L (Equiv.refl _)) chart

/-- A link in general position has a drawing. -/
theorem nonempty_drawn {L : Canon.Link} (hL : L.IsGeneric) : Nonempty (Drawn L) := by
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne L (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL)
  obtain ⟨D, h, hD, hA, hdraw⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  exact ⟨⟨D, hD, hA, h, hdraw⟩⟩

/-- The same curves with changed parameters and numbering. -/
def SameCurves (L L' : Canon.Link) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (g : Fin L.numComponents → Canon.CircleReparam),
    ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u)

/-- Curves with changed parameters have the same drawings. -/
theorem SameCurves.draws {L L' : Canon.Link} (h : SameCurves L L') (hL' : L'.IsGeneric)
    {D : GlFoam.DrawnDiagram} {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hD : Draws D (Knot.Link.ofPeriodOne L (Equiv.refl _)) H) :
    Draws D (Knot.Link.ofPeriodOne L' (Equiv.refl _)) H := by
  obtain ⟨e, g, hg⟩ := h
  obtain ⟨hψ, -, comp, u, hu, hnext, hcov, hover⟩ := hD
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let w : Fin L.numComponents → ℝ → ℝ := fun i t =>
    2 * Real.pi * (g i).toFun ((2 * Real.pi)⁻¹ * t)
  have hw : ∀ i t, Knot.Link.ofPeriodOne L' (Equiv.refl _) (e i) (w i t) =
      Knot.Link.ofPeriodOne L (Equiv.refl _) i t := fun i t => by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, w]
    rw [inv_mul_cancel_left₀ hπ, hg]
  refine ⟨hψ, Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL'),
    fun x => e (comp x), fun x s => w (comp x) (u x s), fun x => ⟨?_, ?_, fun s hs => ?_⟩,
    fun x x' hx => ?_, fun i θ => ?_, fun c s hs s' hs' heq => ?_⟩
  · exact continuousOn_const.mul (((g (comp x)).differentiable.continuous).comp_continuousOn
      (continuousOn_const.mul (hu x).1))
  · intro s hs s' hs' hss'
    exact mul_lt_mul_of_pos_left ((g (comp x)).strictMono
      (mul_lt_mul_of_pos_left ((hu x).2.1 hs hs' hss') (by positivity))) (by positivity)
  · rw [hw]
    exact (hu x).2.2 s hs
  · simp only [hw]
    exact hnext x x' hx
  · obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨t, ht⟩ := (g j).surjective ((2 * Real.pi)⁻¹ * θ)
    obtain ⟨x, s, hs, hx⟩ := hcov j (2 * Real.pi * t)
    refine ⟨x, s, hs, ?_⟩
    rw [hw, ← hx]
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply]
    rw [inv_mul_cancel_left₀ hπ, hg, ht]
  · simp only [hw]
    exact hover c s hs s' hs' heq

/-- A drawing read on the same curves with changed parameters. -/
def Drawn.congr {L L' : Canon.Link} (A : Drawn L) (h : SameCurves L L') (hL' : L'.IsGeneric) :
    Drawn L' :=
  { A with draws := h.draws hL' A.draws }

/-- The chosen drawing of a drawn diagram of the other part of the library. -/
def drawn (X : Canon.DrawnDiagram) : Drawn X.link :=
  (nonempty_drawn X.drawing.generic).some

/-- The drawing of a drawn link, on the link read with period one. -/
def ofDrawnLink (X : DrawnLink) : Drawn (MovieUnique.placed X).link where
  diagram := X.diagram
  uncoloured := X.uncoloured
  apart := X.apart
  chart := X.chart
  draws := (Knot.Link.ofPeriodOne_toPeriodOne X.link).symm ▸ X.draws

variable (N : ℕ)

/-- The complex of a drawing. -/
abbrev Drawn.kom {L : Canon.Link} (A : Drawn L) : FoamKom N := ⟨A.diagram⟩

/-- The object at a drawn diagram of the other part of the library: the complex of its chosen drawing. -/
abbrev obj (X : Canon.DrawnDiagram) : FoamKom N := (drawn X).kom N

variable {N}

/-- The morphisms between two drawings of one link given by the maps of isotopies of the plane
along which the link rests, and their composites. -/
inductive IsComparison {L : Canon.Link} :
    (A B : Drawn L) → (A.kom N ⟶ B.kom N) → Prop
  | step {A B : Drawn L} {ψ : PlaneIsotopy}
      {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
      {F : GradedChainMap N A.diagram B.diagram 0} (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
      IsTracingMap ψ σ F → Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        Draws A.diagram (Knot.Link.ofPeriodOne L (Equiv.refl _)) (H t)) →
      EqOn (H 0) A.chart (diagramSupport A.diagram) →
      EqOn (H 1) (fun x => B.chart (ψ.toFun 1 x)) (markedSupport A.diagram) →
      IsComparison A B (FoamKom.homMk F)
  | refl (A : Drawn L) : IsComparison A A (𝟙 _)
  | trans {A B C : Drawn L} {φ : A.kom N ⟶ B.kom N} {χ : B.kom N ⟶ C.kom N} :
      IsComparison A B φ → IsComparison B C χ → IsComparison A C (φ ≫ χ)

variable (N) in
/-- Two drawings of a link in general position have one comparison. -/
structure HasComparisons : Prop where
  exists_comparison : ∀ {L : Canon.Link}, L.IsGeneric → ∀ A B : Drawn L,
    ∃ φ : A.kom N ⟶ B.kom N, IsComparison A B φ
  unique : ∀ {L : Canon.Link}, L.IsGeneric → ∀ {A B : Drawn L} {φ ψ : A.kom N ⟶ B.kom N},
    IsComparison A B φ → IsComparison A B ψ → φ = ψ

open Classical in
/-- The number of circles of the oriented resolution and the writhe, added. -/
def rootLevel (D : GlFoam.DrawnDiagram) : ℤ :=
  ((D.resolution (RootValue.orientedState D)).circlesOf Finset.univ : ℤ) +
    ∑ c, if D.IsPositive c then 1 else -1

/-- The root value is multiplied by the power that the degree of the column fixes: twice the power
is that degree with the growths of the circles of the oriented resolution and of the writhe.  In
degree zero the map is balanced. -/
def IsPowerNormal {D D' : GlFoam.DrawnDiagram} {e : ℤ} (d : ℤ)
    (f : GradedChainMap N D D' e) : Prop :=
  ∃ p, 2 * p = d + (rootLevel D' - rootLevel D) ∧ TangleMaps.IsRootNormal p f ∧
    (d = 0 → TangleMaps.IsRootBalanced p f)

section Adapted

variable {L L' : Canon.Link} {ι κ : Type} (c : ℝ × ℝ) (r : ℝ)
  (p p' : ι → EuclideanSpace ℝ (Fin 3)) (q q' : κ → Set (EuclideanSpace ℝ (Fin 3)))

/-- Drawings adapted to two slices with ends `p`, `p'` and circles `q`, `q'` outside the disc at
`c` of radius `r`: they agree outside a round disc that the charts take onto it, and the ends and
circles of the first are at the places of those of the second, and both reach the rim of the disc
only where they leave it. -/
structure IsAdapted (A : Drawn L) (B : Drawn L') (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ) : Prop where
  radius_pos : 0 < ρ
  agree : AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m
  rim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ)
  rim' : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ)
  chart_disc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  chart_disc' : B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  end_eq : ∀ i, B.chart (A.chart.symm (planeProj (p i))) = planeProj (p' i)
  circle_eq : ∀ i, B.chart '' (A.chart.symm '' (planeProj '' q i)) = planeProj '' q' i

end Adapted

/-- The morphism is local between two slices: in every pair of adapted drawings it is, read
through comparisons, the class of a tangle map of quantum degree `(1 - N) d` with the power of the
root value fixed by `d`. -/
def IsLocalBetween (X Y : Canon.DrawnDiagram) {ι κ : Type} (c : ℝ × ℝ) (r : ℝ)
    (p p' : ι → EuclideanSpace ℝ (Fin 3)) (q q' : κ → Set (EuclideanSpace ℝ (Fin 3)))
    (d : ℤ) (φ : obj N X ⟶ obj N Y) : Prop :=
  ∀ (A : Drawn X.link) (B : Drawn Y.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
    IsAdapted c r p p' q q' A B o ρ m →
    ∃ (f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * d))
      (α : (drawn X).kom N ⟶ A.kom N) (β : (drawn Y).kom N ⟶ B.kom N),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧ IsPowerNormal d f ∧
      IsComparison (drawn X) A α ∧ IsComparison (drawn Y) B β ∧
      φ ≫ β = α ≫ FoamKom.homMk f

variable (N)

/-- The local morphisms of pairs of cuts. -/
def loc : ColumnRule.CutMaps (obj N) :=
  fun {_ _ _ centre radius _ _ X Y} K d φ =>
    IsLocalBetween X Y centre radius (fun x : Σ i, Fin (K.numEnds i) => (K.hole x.1 x.2).1)
      (fun x => K.motion.spaceMap (K.hole x.1 x.2).1) K.circle
      (fun j => K.motion.spaceMap '' K.circle j) d φ

/-- The local morphisms between sections. -/
def locS : ColumnRule.SectionMaps (obj N) :=
  fun {_ _ _ c r _ _ _ _ K s t W W'} _ _ d φ =>
    IsLocalBetween W W' c r (fun x : Σ i, Fin (K.numEnds i) => (K.holeAt s x.1 x.2).1)
      (fun x => (K.holeAt t x.1 x.2).1) (K.circleAt s) (K.circleAt t) d φ

/-- The zero chain map. -/
def zeroMap (D D' : GlFoam.DrawnDiagram) : GradedChainMap N D D' 0 where
  toFun _ := 0
  comm _ _ := by rw [LinearMap.comp_zero, LinearMap.zero_comp]
  shifts _ _ _ _ := zero_mem _

/-- Relabellings that redraw are the comparisons of the two chosen drawings; the others are sent
to zero. -/
def rel : ColumnRule.RelabelMaps (obj N) :=
  fun {X Y} M φ =>
    (∃ h : Canon.LinkCobordism.IsRedrawing X Y M,
      IsComparison ((drawn X).congr h.exists_reparam Y.drawing.generic) (drawn Y) φ) ∨
    (¬ Canon.LinkCobordism.IsRedrawing X Y M ∧ φ = FoamKom.homMk (zeroMap N _ _))

variable {N}

/-- Comparisons there and back are inverse. -/
def comparisonIso (h : HasComparisons N) {L : Canon.Link} (hL : L.IsGeneric) (A B : Drawn L) :
    A.kom N ≅ B.kom N where
  hom := (h.exists_comparison hL A B).choose
  inv := (h.exists_comparison hL B A).choose
  hom_inv_id := h.unique hL
    ((h.exists_comparison hL A B).choose_spec.trans (h.exists_comparison hL B A).choose_spec)
    (.refl A)
  inv_hom_id := h.unique hL
    ((h.exists_comparison hL B A).choose_spec.trans (h.exists_comparison hL A B).choose_spec)
    (.refl B)

/-- The isomorphism is the comparison. -/
theorem isComparison_comparisonIso (h : HasComparisons N) {L : Canon.Link} (hL : L.IsGeneric)
    (A B : Drawn L) : IsComparison A B (comparisonIso h hL A B).hom :=
  (h.exists_comparison hL A B).choose_spec

/-- The object at a drawn link is the complex of its own diagram. -/
def read (h : HasComparisons N) (X : DrawnLink) :
    obj N (MovieUnique.placed X) ≅ (⟨X.diagram⟩ : FoamKom N) :=
  comparisonIso h (MovieUnique.placed X).drawing.generic (drawn _) (ofDrawnLink X)

/-- Local morphisms of a pair of cuts do not depend on the motion but through the ends and circles
it carries. -/
theorem loc_withMotion {L₀ L₁ K₀ K₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}
    {S : Canon.LinkCobordism K₀ K₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : Canon.DrawnDiagram} {K : T.ColumnCut centre radius a b X.drawing Y.drawing} {d : ℤ}
    {φ : obj N X ⟶ obj N Y} (M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
    (hplane : ∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, M.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ j, M.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j) :
    loc N (K.withMotion M hplane hspace hcircle) d φ ↔ loc N K d φ := by
  show IsLocalBetween X Y centre radius (fun x : Σ i, Fin (K.numEnds i) => (K.hole x.1 x.2).1)
      (fun x => M.spaceMap (K.hole x.1 x.2).1) K.circle (fun j => M.spaceMap '' K.circle j) d φ ↔
    IsLocalBetween X Y centre radius (fun x : Σ i, Fin (K.numEnds i) => (K.hole x.1 x.2).1)
      (fun x => K.motion.spaceMap (K.hole x.1 x.2).1) K.circle
      (fun j => K.motion.spaceMap '' K.circle j) d φ
  simp only [hspace, hcircle]

open Canon.LinkCobordism in
/-- Between the two ends the local morphisms are those of the pair of cuts. -/
theorem locS_ends {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {d : ℤ}
    {g : obj N X ⟶ obj N Y} :
    locS N (K.start hcol hX) (K.finish hcol hY) d g ↔ loc N K d g := by
  have hq : K.circleAt b = fun j => K.motion.spaceMap '' K.circle j :=
    funext fun j => congrArg (· '' K.circle j) K.motion.spaceAt_end
  simp only [locS, loc, ColumnCut.circleAt_start, hq, ColumnCut.holeAt, Prod.map_fst,
    ColumnMotion.spaceAt_start, id_eq, ColumnMotion.spaceAt_end]

end FloerLinks.LocalMaps

end
