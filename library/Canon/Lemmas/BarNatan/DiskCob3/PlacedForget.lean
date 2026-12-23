/-
Forgetting how cobordisms lie in the cylinder, for cobordisms placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingType
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.PlacedUnderlying
import Canon.Lemmas.BarNatan.PlanarFunctor

/-!
# Forgetting the embedding is compatible with planar diagrams

Cobordisms in the cylinder over the disc can be placed into the cylinders over the holes of a
picture, and abstract cobordisms can be composed as the wiring diagram of the picture prescribes.
The functor that forgets how a cobordism lies in the cylinder takes the first operation to the
second.

## Main results

* `BarNatan.PlanarArcDiagram.Drawing.nonempty_cobOp_comp_forget_iso`: the functor is compatible with
  the operations.
* `BarNatan.TangleDiagram.Drawing.exists_forget_iso`: it takes the cube of a drawn tangle diagram to
  the cube of the tangle diagram.
-/

open CategoryTheory Set Jordan

noncomputable section

namespace BarNatan

open DiskCob3 (forget typeIso isReading_type underlying isUnderlying_underlying)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

namespace ArcPicture

variable {P : ArcPicture ι ks k} (hP : P.IsCollared) {D : ArcDiagram ι ks k}
  {L : Fin D.loops → Set ℂ} (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (D.pair x)))
  (hL : BijOn L univ {A ∈ P.arcs | IsJordanCurve A}) (hD : D.IsDrawable)
  {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} {O O' : ∀ i, Smoothing (ks i)}
  {c : ∀ i, (O i).Loop → Set ℂ} {c' : ∀ i, (O' i).Loop → Set ℂ}

/-- The type of placed smoothings is isomorphic to the composite of their types, and placed
cobordisms go to the composite of the underlying cobordisms. -/
theorem forget_map_placeMap_comp (hS : ∀ i, (S i).IsReading (O i) (c i))
    (hS' : ∀ i, (S' i).IsReading (O' i) (c' i)) {C : ι → Set (ℂ × ℝ)}
    (hC : ∀ i, DiskCob3.IsCobordism (S i) (S' i) (C i)) :
    (forget k).map (placeMap hP fun i => DiskCob3.homMk (C i) (hC i)) ≫
        (typeIso (isReading_type _) (isReading_place hP hG hS' hL hD)).hom =
      (typeIso (isReading_type _) (isReading_place hP hG hS hL hD)).hom ≫
        Cob3.homMk (D.map fun i => underlying (hS i) (hS' i) (hC i)) := by
  have h : underlying (isReading_place hP hG hS hL hD) (isReading_place hP hG hS' hL hD)
      (isCobordism_actSurface hP hC) = D.map fun i => underlying (hS i) (hS' i) (hC i) :=
    (isUnderlying_underlying _ _ _).unique (isUnderlying_actSurface hP hL hS hS' hC
      (fun i => isUnderlying_underlying _ _ (hC i)) hG hD)
  rw [placeMap_homMk, ← h]
  exact (DiskCob3.typeIso_hom_comp _ _ _ _ _).symm

end ArcPicture

/-- **Forgetting the embedding is compatible with planar arc diagrams.** -/
theorem PlanarArcDiagram.Drawing.nonempty_cobOp_comp_forget_iso {c : PlanarArcCode ι ks k}
    (P : (PlanarArcDiagram.mk c).Drawing) : Nonempty (P.cobOp ⋙ forget k ≅
      Functor.pi (fun i => forget (ks i)) ⋙ c.toArcDiagram.cob c.isRegions.1) := by
  obtain ⟨c', hc, h⟩ := P.exists_isRecord
  obtain ⟨L, R, h⟩ := h.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hc)
  refine ⟨NatIso.ofComponents (fun S => typeIso (isReading_type _) (ArcPicture.isReading_place
    P.isCollared h.pair (fun i => isReading_type (S i)) h.closed_arcs c.isRegions.1)) ?_⟩
  intro S S' f
  choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
  obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
  exact ArcPicture.forget_map_placeMap_comp P.isCollared h.pair h.closed_arcs c.isRegions.1
    (fun i => isReading_type (S i)) (fun i => isReading_type (S' i)) hC

/-- **The cube of a drawn tangle diagram** goes to the cube of the tangle diagram when the embedding
of the cobordisms is forgotten. -/
theorem TangleDiagram.Drawing.exists_forget_iso {T : TangleDiagram k} (P : T.Drawing) :
    ∃ θ : ∀ s, (forget k).obj (P.smoothing s) ≅ Cob3.of (T.smoothing s), ∀ s s',
      (forget k).map (P.cubeCob s s') ≫ (θ s').hom = (θ s).hom ≫ Cob3.homMk (T.cubeCob s s') := by
  obtain ⟨L, R, h⟩ := P.isRecord
  have hS (s : T.State) (c : T.Crossing) := DiskCob3.isReading_crossing (T.oddOver c) (s c)
  refine ⟨fun s => typeIso (isReading_type _) (ArcPicture.isReading_place P.isCollared h.pair
    (hS s) h.closed_arcs T.outside.isRegions.1), fun s s' => ?_⟩
  refine (ArcPicture.forget_map_placeMap_comp P.isCollared h.pair h.closed_arcs
    T.outside.isRegions.1 (hS s) (hS s') fun c =>
      DiskCob3.isCobordism_crossing (T.oddOver c) (s c) (s' c)).trans ?_
  simp only [DiskCob3.underlying_crossing]
  rfl

end BarNatan
