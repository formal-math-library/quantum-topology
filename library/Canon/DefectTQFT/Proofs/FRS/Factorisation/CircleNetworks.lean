/-
Networks of a sheet and of sheets cut from it along a circle from one band layout.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.SplicedNetwork
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CarriedFillings
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandParts

/-!
# Networks at a circle to cut along

A band layout spliced across the outside of its band, on the sheet and on finitely many sheets
cut along the circle, gives networks of the prescription which are drawn by one family at the old
places, carried through the rests.  They are carried by fillings with matched collars.

## Main results

* `DefectTQFT.FRS.exists_networks_family`: the networks and their fillings.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB DGGPR Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
theorem chart_mapsTo_outsidePart (p : X.Bulk) :
    MapsTo (B.chart p) (B.domain p) B.outsidePart.toPart.source := fun q hq => by
  show B.chart p q ∈ univ ∩ B.outside
  exact ⟨mem_univ _, B.mem_outside_of_notMem fun h =>
    disjoint_left.1 (B.chart_free p) (mem_image_of_mem _ hq) h⟩

omit [RightRigidCategory C] in
theorem chart_mapsTo_cutPart (Y : CircleCut X f ε i j i' j' φ φ') (p : X.Bulk) :
    MapsTo (B.chart p) (B.domain p) (B.cutPart Y).toPart.source := fun q hq => by
  have h : B.chart p q ∈ B.outside := B.mem_outside_of_notMem fun h =>
    disjoint_left.1 (B.chart_free p) (mem_image_of_mem _ hq) h
  refine ⟨?_, h⟩
  show B.chart p q ∈ (Y.restPart hf).source
  rw [Y.restPart_source]
  exact fun he => h (IsCircleCollar.equator_subset_bandSet (f := f) (r := B.width)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) he)

omit [RightRigidCategory C] in
/-- The layout of a band layout has a drawing. -/
theorem exists_drawing : ∃ (g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ)
    (ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ), ∀ s,
    (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s) := by
  choose g ν h using fun s => (B.layout.piece s).part.exists_isDrawn
    (fun p d hd => B.columns s p ((B.layout.piece s).bulk_at p d (Or.inl hd))) (B.twists s)
  exact ⟨g, ν, h⟩

end BandLayout

/-- **The networks of one band layout and their fillings.**  The splices of a band layout on the
sheet and on finitely many cut sheets, drawn by one family at the old places, are networks of the
prescription.  They are the figures of fillings, one of the sheet, with collars which stand
vertically over the caps and over `K` and correspond through the rests. -/
theorem exists_networks_family {J : Type} [Finite J] {i j i' j' : J → C}
    {φ : ∀ m, bulkFields k A (i m) (j m)} {φ' : ∀ m, bulkFields k A (i' m) (j' m)}
    (Y : ∀ m, CircleCut X f ε (i m) (j m) (i' m) (j' m) (φ m) (φ' m))
    (B : BandLayout hf D) {D' : ∀ m, Double (Y m).sheet}
    (hP : ∀ m, ((Y m).sheetPart hf).toSheetPatch.Matches D (D' m))
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source}
    (S : Layout.Splice B.layout B.outsidePart.toSheetPatch (B.outsidePart.mapCollar B.collar hc))
    (T : S.NewDrawing D)
    {hc' : ∀ m, range B.collar.map ⊆ (B.cutPart (Y m)).toPart.source}
    (S' : ∀ m, Layout.Splice B.layout (B.cutPart (Y m)).toSheetPatch
      ((B.cutPart (Y m)).mapCollar B.collar (hc' m)))
    (T' : ∀ m, (S' m).NewDrawing (D' m))
    {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
    {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
    {K : Set X.carrier} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X.carrier) :
    let N := S.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart
      B.chart_mapsTo_outsidePart (fun s _ => h s) T
    let N' := fun m => (S' m).splicedNetwork
      (((Y m).sheetPart hf).matches_restrict _ _ _ _ (hP m)) B.chart_apart
      B.isFieldChart (B.chart_mapsTo_cutPart (Y m)) (fun s _ => h s) (T' m)
    N.IsFRS D ∧ (∀ m, (N' m).IsFRS (D' m)) ∧
    ∃ (M : DecoratedCobordism DecoratedSurface.empty D.surface)
      (e : M.toBordismB.carrier → X.carrier × ℝ)
      (M' : ∀ m, DecoratedCobordism DecoratedSurface.empty (D' m).surface)
      (e' : ∀ m, (M' m).toBordismB.carrier → (Y m).sheet.carrier × ℝ) (ρ δ : ℝ),
      (M.weight = 0 ∧ D.IsConnectingManifold M.toBordismB e ∧ HasFigureOf M e N ∧
        (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = N.couponFigure) ∧
      IsAdaptedTo D M.toBordismB e B.collar ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ z, (D.incl z).1 ∈ K →
        e (M.toBordismB.outCollar (halfLineMk σ, z)) =
          ((D.incl z).1, (1 - σ) * (D.incl z).2)) ∧
      ∀ m, ((M' m).weight = 0 ∧ (D' m).IsConnectingManifold (M' m).toBordismB (e' m) ∧
        HasFigureOf (M' m) (e' m) (N' m) ∧
        (fun w => (e' m ∘ w.1, w.2)) '' (M' m).graph.figure.2 = (N' m).couponFigure) ∧
      IsAdaptedTo (D' m) (M' m).toBordismB (e' m)
        ((B.cutPart (Y m)).mapCollar B.collar (hc' m)) ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ y,
        ((∃ b, ∃ p ∈ hemisphere b, ((D' m).incl y).1 = (Y m).cap b p) ∨
          ∃ x ∈ K, x ∉ f '' equator ∧ ((D' m).incl y).1 = (Y m).rest x) →
        e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
          (((D' m).incl y).1, (1 - σ) * ((D' m).incl y).2)) ∧
      ∀ σ ∈ Icc 0 δ, ∀ y z, (D.incl z).1 ∉ f '' equator →
        ((D' m).incl y).1 = (Y m).rest (D.incl z).1 → ((D' m).incl y).2 = (D.incl z).2 →
        (e (M.toBordismB.outCollar (halfLineMk σ, z))).1 ∉ f '' equator ∧
          e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
            ((Y m).rest (e (M.toBordismB.outCollar (halfLineMk σ, z))).1,
              (e (M.toBordismB.outCollar (halfLineMk σ, z))).2) := by
  intro N N'
  obtain ⟨h1, hfit⟩ := S.isFRS_splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart
    B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T
  have h' := fun m => (S' m).isFRS_splicedNetwork
    (((Y m).sheetPart hf).matches_restrict _ _ _ _ (hP m))
    B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart (Y m)) (fun s _ => h s) (T' m)
  refine ⟨h1, fun m => (h' m).1, ?_⟩
  exact exists_carried_family hf D Y D' B.collar (fun m => (hc' m).trans inter_subset_left) hK hKi
    N N' (fun W e ρ δ _ hW => hfit W e ρ δ hW) fun m W e ρ δ _ hW => (h' m).2 W e ρ δ hW

end DefectTQFT.FRS

end
