/-
The comparison of the empty link diagram.
-/
import Canon.BarNatan.Movie
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.FormalComparison

/-!
# The comparison of the empty diagram

The empty link diagram has one state, whose smoothings have no circles, and the empty surface
compares them.

## Main results

* `Export.EmptyComparison.comparison`: the comparison of the empty diagram.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export.EmptyComparison

/-- A smoothing without circles and marks. -/
structure Bare (S : DisorientedSmoothing) : Prop where
  /-- No circle. -/
  circle : IsEmpty S.Circle
  /-- No source. -/
  source : IsEmpty S.Source
  /-- No sink. -/
  sink : IsEmpty S.Sink

variable {S T : DisorientedSmoothing}

/-- Bare smoothings have no marks. -/
theorem Bare.isEmpty_endMark (hS : Bare S) (hT : Bare T) : IsEmpty (EndMark S T) :=
  ⟨fun m => by
    rcases m with (m | m) | (m | m)
    exacts [hS.source.false m, hS.sink.false m, hT.source.false m, hT.sink.false m]⟩

/-- Bare smoothings have no boundary but seams. -/
theorem Bare.isEmpty_piece (hS : Bare S) (hT : Bare T) (Z : Type) [IsEmpty Z] :
    IsEmpty (BoundaryPiece S T Z) :=
  ⟨fun p => by
    rcases p with c | c | z
    exacts [hS.circle.false c, hT.circle.false c, isEmptyElim z.1]⟩

/-- The empty surface between bare smoothings. -/
def surface (hS : Bare S) (hT : Bare T) : DisorientedSurface S T where
  Seam := PEmpty
  Region := PEmpty
  seamOf m := ((hS.isEmpty_endMark hT).false m).elim
  regionOf p := ((hS.isEmpty_piece hT PEmpty).false p).elim
  regionOf_step p := ((hS.isEmpty_piece hT PEmpty).false p).elim
  euler r := r.elim
  dots r := r.elim
  seam_ends z := z.elim
  exists_genus r := r.elim

/-- The empty surface has degree zero. -/
theorem degree_surface (hS : Bare S) (hT : Bare T) : (surface hS hT).degree = 0 := by
  have := hS.isEmpty_endMark hT
  have : IsEmpty (surface hS hT).Region := inferInstanceAs (IsEmpty PEmpty)
  simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, finsum_of_isEmpty]

/-- Surfaces without seams and regions are homeomorphic. -/
theorem isHomeomorphic_of_isEmpty (hS : Bare S) (hT : Bare T) (Y Y' : DisorientedSurface S T)
    [IsEmpty Y.Seam] [IsEmpty Y.Region] [IsEmpty Y'.Seam] [IsEmpty Y'.Region] :
    Y.IsHomeomorphic Y' :=
  ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
    fun m => ((hS.isEmpty_endMark hT).false m).elim,
    fun p => ((hS.isEmpty_piece hT Y.Seam).false p).elim, fun r => isEmptyElim r,
    fun r => isEmptyElim r⟩

/-- Back and forth is the identity. -/
theorem surface_comp (R : Type) [CommRing R] (ω : Rˣ) (hS : Bare S) (hT : Bare T) :
    (DisCob.ofSurface (surface hS hT) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ≫
      DisCob.ofSurface (surface hT hS) = 𝟙 _ := by
  refine (DisCob.ofCobordism_comp _ _).trans
    ((congrArg DisCob.ofCobordism (Quotient.sound ?_)).trans DisCob.ofSurface_product)
  have : IsEmpty ((surface hS hT).comp (surface hT hS)).Seam :=
    ⟨Quot.ind fun z => by rcases z with z | z <;> exact z.elim⟩
  have : IsEmpty ((surface hS hT).comp (surface hT hS)).Region :=
    ⟨Quot.ind fun z => by rcases z with z | z <;> exact z.elim⟩
  have := hS.isEmpty_endMark hS
  have : IsEmpty (DisorientedSurface.product S).Seam :=
    ⟨fun m => Sum.elim hS.source.false hS.sink.false m⟩
  have : IsEmpty (DisorientedSurface.product S).Region :=
    ⟨fun r => Sum.elim hS.circle.false (fun x => hS.source.false x.1) r⟩
  exact isHomeomorphic_of_isEmpty hS hS _ _

/-- The empty link diagram. -/
abbrev diagram : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 0 Fin.elim0

/-- The empty diagram has no points. -/
theorem isEmpty_point : IsEmpty (CodePoint diagram.toCode) :=
  ⟨fun p => p.elim (fun d => d.1.elim0) fun l => l.elim0⟩

/-- The smoothing of the empty diagram has no circles. -/
theorem bare_source (s : diagram.State) :
    Bare (DisorientedSmoothing.ofCircles (diagram.smoothing s).Loop) :=
  ⟨⟨fun l => by
      rcases l with l | p | ⟨l, -⟩
      · exact l.elim0
      · exact p.1.elim0
      · induction l using Quot.ind with
        | _ x =>
          rcases x with x | y
          · rcases x with q | y
            exacts [q.elim0, y.1.elim0]
          · exact y.1.elim0⟩,
    ⟨fun x : PEmpty => x.elim⟩, ⟨fun x : PEmpty => x.elim⟩⟩

/-- The disoriented smoothing of the empty diagram is bare. -/
theorem bare_target (s : diagram.State) :
    Bare (diagram.toCode.1.disorientedSmoothing diagram.toCode.2 s) := by
  refine ⟨⟨fun C => ?_⟩, ⟨fun c => c.1.elim0⟩, ⟨fun c => c.1.elim0⟩⟩
  exact isEmpty_point.false (diagram.toCode.1.pieceRep diagram.toCode.2 s (inl C))

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The comparison of the empty diagram by empty surfaces. -/
def comparison : FormalComparison R ω diagram where
  iso s :=
    { hom := DisCob.ofSurface (surface (bare_source s) (bare_target s))
      inv := DisCob.ofSurface (surface (bare_target s) (bare_source s))
      hom_inv_id := surface_comp R ω (bare_source s) (bare_target s)
      inv_hom_id := surface_comp R ω (bare_target s) (bare_source s) }
  hom_mem s := Submodule.subset_span
    ⟨DisorientedCobordism.mk (surface (bare_source s) (bare_target s)),
      degree_surface (bare_source s) (bare_target s), rfl⟩
  inv_mem s := Submodule.subset_span
    ⟨DisorientedCobordism.mk (surface (bare_target s) (bare_source s)),
      degree_surface (bare_target s) (bare_source s), rfl⟩
  comm s t h := by
    obtain rfl : s = t := funext fun c => c.elim0
    have h' := h.2
    omega

/-- The comparison of the empty diagram is made of annuli coloured by any colour of its points,
there being none. -/
theorem isColouredBy_comparison (k : CodePoint diagram.toCode → Bool) :
    (comparison R ω).IsColouredBy k :=
  FormalComparison.isColouredBy_of_surfaces (fun _ _ p _ => (isEmpty_point.false p).elim)
    fun s => by
  have hS := bare_source s
  have hT := bare_target s
  have := hS.circle
  refine ⟨⟨1, surface hS hT, ((Units.val_one (α := R)).symm ▸ (one_smul R _).symm), fun r => r.elim,
      degree_surface hS hT, ⟨⟨fun r => r.elim, fun z => z.elim⟩,
        ⟨fun c => (hS.circle.false c).elim, fun m => m.elim PEmpty.elim PEmpty.elim⟩,
        fun c => (hT.circle.false c).elim, fun m => (m.elim hT.source.false hT.sink.false).elim⟩,
      ⟨fun l => isEmptyElim l, Quot.ind fun r => r.elim⟩, fun a => ?_⟩,
    1, surface hT hS, ((Units.val_one (α := R)).symm ▸ (one_smul R _).symm), fun r => r.elim,
      degree_surface hT hS, ⟨⟨fun r => r.elim, fun z => z.elim⟩,
        ⟨fun c => (hT.circle.false c).elim, fun m => (m.elim hT.source.false hT.sink.false).elim⟩,
        fun c => (hS.circle.false c).elim, fun m => m.elim PEmpty.elim PEmpty.elim⟩,
      ⟨fun l => isEmptyElim l, Quot.ind fun r => r.elim⟩, fun a => ?_⟩
  all_goals
    rcases a with C | ⟨m, -⟩
    · exact (hT.circle.false C).elim
    · exact (m.elim hT.source.false hT.sink.false).elim

end Export.EmptyComparison

end
