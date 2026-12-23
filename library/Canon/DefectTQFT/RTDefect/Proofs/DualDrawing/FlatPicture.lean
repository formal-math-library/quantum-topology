/-
Flat graphs with the kinds of a prescription as pictures of a model with closed sheets.
-/
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetNetwork

/-!
# Flat graphs as pictures

A network of the prescription on a sheet without insertions is carried by a filling.  So flat graphs
on closed surfaces whose networks on the sheets of a model without circles follow the prescription
are, thickened by the bicollars, a picture of the model.

## Main results

* `FieldTheoryResults.RTDefect.exists_isCarried_of_isEmpty`: the filling.
* `FieldTheoryResults.RTDefect.FlatGraph.isPicture`: the picture.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory DGGPR DefectTQFT
  DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Networks on sheets without insertions are carried.** -/
theorem exists_isCarried_of_isEmpty {A : C} [FrobeniusObj A] {X : WorldSheet k A}
    [IsEmpty X.Bulk] [IsEmpty X.Bdry] {D : Double X} {N : Network X} (hN : N.IsFRS D) :
    ∃ G, IsCarried D N G := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding X.orientation (K := (∅ : Set X.carrier))
    isClosed_empty (empty_subset _)
  obtain ⟨W, e, -, -, he, -⟩ := exists_isAdaptedTo (C := C) D c
  obtain ⟨G, hG⟩ := IsFitted.exists_isCarried he (show IsFitted D W e N from
    ⟨fun r => exists_smoothFraming_of_local fun s _ => HasSmoothFramingAt.of_vertical univ_mem
        fun t ht => framing_eq_vertical hN (fun b => isEmptyElim b) r ht.2,
      fun r s hs => (hN.mem_region r hs).1, fun r s hs => (hN.mem_region r hs).2,
      fun b hb => ((hN.1.2.2.2.2.2 b.1 b.2).1 hb).2.elim (fun ⟨p, _⟩ => isEmptyElim p)
        fun ⟨i, _⟩ => isEmptyElim i,
      fun m hm => (D.marks_over m hm).elim (fun ⟨p, _⟩ => isEmptyElim p)
        fun ⟨i, _⟩ => isEmptyElim i⟩)
  exact ⟨_, hG⟩

variable {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S}
  {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}

/-- **Flat graphs following the prescription are a picture** of a model with closed sheets,
thickened by its bicollars. -/
theorem FlatGraph.isPicture (M : WallModel k P P' V) (hP : P.count = 0) (hP' : P'.count = 0)
    {F : Fin M.count → BordismB.ClosedOrientedManifold 2}
    (e : ∀ i, (F i).carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ (M.sheet i).carrier)
    (he : ∀ i x, (F i).orientation.PreservesAt (M.sheet i).orientation (e i) x)
    (g : ∀ i, FlatGraph (F i) C) (kind : ∀ i, Fin (g i).graph.coupons → CouponKind (M.sheet i))
    {D : ∀ i, Double (M.sheet i)}
    (hN : ∀ i, ((g i).toNetwork (e i) (he i) (kind i)).IsFRS (D i))
    {G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V}
    (hG : G.figure = ⨆ i, (g i).thickenedFigure fun p => M.band i (e i p.1, p.2)) :
    M.IsPicture G := by
  have : IsEmpty (Fin P.count ⊕ Fin P'.count) := by rw [hP, hP']; infer_instance
  refine ⟨D, fun i => (g i).toNetwork (e i) (he i) (kind i), fun i => ?_,
    hG.trans (iSup_congr fun i => ?_)⟩
  · have := (M.isWallSheet i).isEmpty_bulk
    have : IsEmpty (M.sheet i).Bdry := ⟨fun b => isEmptyElim (M.exists_port i b).choose⟩
    exact ⟨hN i, exists_isCarried_of_isEmpty (hN i)⟩
  · refine (FlatGraph.placedFigure_toNetwork (g i) (he i) (kind i) (fun x => ?_)
      (M.isLocalDiffeomorph_band i)).symm
    refine ((D i).isBoundaryDefining.nonneg x).lt_of_ne' fun h => ?_
    have hx := ((D i).isBoundaryDefining.eq_zero_iff x).1 h
    rw [← (e i).apply_symm_apply x] at hx
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (FlatGraph.apply_mem_interior (e i) _) hx

end FieldTheoryResults.RTDefect

end
