/-
Surfaces of genus zero in the two parts of the library, compared piece by piece of boundary.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Surface
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations

/-!
# Surfaces of genus zero in both forms

A surface whose regions have Euler characteristic at least zero and boundary has genus zero, so it
is settled by its seams and by the region of each piece of boundary.  This is how the pictures of
the relations are compared in the two forms.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_of_pieces`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open Sum
open Canon.BarNatan (ComponentData)
open Canon.ClarkMorrisonWalker (Relabelling SurfaceAtom sideAtom boundaryCurve regionSides)

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Seam :=
  Fintype.ofFinite _

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Region :=
  Fintype.ofFinite _

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}

/-- The renaming of the pieces of boundary by relabellings of the ends and of the seams. -/
def renamePieces (α : Relabelling S.toOther S') (β : Relabelling T.toOther T') {Z Z' : Type}
    (e : Z → Z') : BoundaryPiece S T Z → SurfaceAtom S' T' Z' :=
  Sum.map α.circle (Sum.map β.circle (Prod.map e id))

/-- A surface whose regions have boundary and Euler characteristic at least zero is, relabelled,
the surface of the other form of genus zero with the same seams and pieces of boundary. -/
theorem isHomeomorphic_relabel_of_pieces (Y : DisorientedSurface S T) (α : Relabelling S.toOther S')
    (β : Relabelling T.toOther T') (W : Canon.ClarkMorrisonWalker.DisorientedSurface S' T')
    (e : Y.Seam ≃ W.Seam) (hm : ∀ m, W.seamOf (Sum.map α.mark β.mark m) = e (Y.seamOf m))
    {Q : Type} [DecidableEq Q] (piece : SurfaceAtom S' T' W.Seam → Q) (ρ : Y.Region → Q)
    (hρ : Function.Injective ρ) (hsurj : Function.Surjective Y.regionOf)
    (hp : ∀ a, piece (renamePieces α β e a) = ρ (Y.regionOf a)) (hχ : ∀ r, 0 ≤ Y.euler r)
    (d : Q → ℕ) (hd : ∀ r, d (ρ r) = Y.dots r)
    (hW : W.regions = (Finset.univ.image piece).val.map fun q =>
      { boundary := {a | piece a = q}
        degree := 4 * (2 - (((Finset.univ.filter fun a => piece a = q).image
          (boundaryCurve W.seamOf)).card : ℤ)) -
            (Finset.univ.filter fun x => piece (sideAtom W.seamOf x) = q).card
        dots := d q }) :
    (Y.toOther.relabel α β).IsHomeomorphic W := by
  have hψi : Function.Injective (renamePieces α β e : BoundaryPiece S T Y.Seam → _) :=
    α.circle.injective.sumMap
      (β.circle.injective.sumMap (e.injective.prodMap Function.injective_id))
  have hψs : Function.Surjective (renamePieces α β e : BoundaryPiece S T Y.Seam → _) :=
    α.circle.surjective.sumMap
      (β.circle.surjective.sumMap (e.surjective.prodMap Function.surjective_id))
  refine ⟨e, fun m => ?_, ?_⟩
  · refine ((hm (Sum.map α.mark.symm β.mark.symm m)).symm).trans (congrArg W.seamOf ?_)
    rcases m with m | m <;> simp
  have himage : (Finset.univ.image piece).val = Finset.univ.val.map ρ := by
    refine (congrArg Finset.val (?_ : _ = Finset.univ.image ρ)).trans
      (Finset.image_val_of_injOn hρ.injOn)
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := hψs b
      exact ⟨_, (hp a).symm⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj r
      exact ⟨_, hp a⟩
  rw [hW, himage]
  refine ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).trans
    (Eq.trans (Multiset.map_congr rfl fun r _ => ?_) (Multiset.map_map _ _ _).symm)
  show ComponentData.map _ (ComponentData.map _ (Y.otherRegion r)) = _
  refine (ComponentData.map_map _ _ _).trans ((congrArg (fun k => ComponentData.map k
    (Y.otherRegion r)) (funext fun a => (?_ : _ = renamePieces α β e a))).trans ?_)
  · rcases a with a | a | a <;> rfl
  have hb : ((Y.otherRegion r).boundary.image (renamePieces α β e)) =
      Finset.univ.filter fun a => piece a = ρ r := by
    ext b
    obtain ⟨a, rfl⟩ := hψs b
    simp only [Finset.mem_image, hψi.eq_iff, exists_eq_right, Finset.mem_filter, Finset.mem_univ,
      true_and, hp, hρ.eq_iff]
    exact Y.mem_otherRegion
  have hside : ∀ x : Canon.ClarkMorrisonWalker.BoundarySide S.toOther T.toOther,
      renamePieces α β e (sideAtom Y.seamOf x) =
        sideAtom W.seamOf (Prod.map (Sum.map α.mark β.mark) id x) := fun x => by
    show inr (inr (e (Y.seamOf x.1), x.2)) = inr (inr (W.seamOf (Sum.map α.mark β.mark x.1), x.2))
    rw [hm]
  have hk : Function.Bijective (Prod.map (Sum.map α.mark β.mark) (id : Bool → Bool)) :=
    (α.mark.bijective.sumMap β.mark.bijective).prodMap Function.bijective_id
  obtain ⟨g, hg⟩ := ((Y.toOther.isRegion (Y.otherRegion r)
    (Multiset.mem_map_of_mem _ (Finset.mem_univ r))).map (o' := W.seamOf) hψi hk.injective hside
      (fun x => by
        rcases x with ⟨m | m, b⟩
        · simp [Canon.ClarkMorrisonWalker.boundaryInterval, α.interval_mark (m, b)]
        · simp [Canon.ClarkMorrisonWalker.boundaryInterval, β.interval_mark (m, b)])
      fun y _ _ => hk.surjective y).2
  have hcard : (Y.markSides r).card =
      (Finset.univ.filter fun x => piece (sideAtom W.seamOf x) = ρ r).card :=
    Finset.card_bij (fun x _ => Prod.map (Sum.map α.mark β.mark) id x)
      (fun x hx => by
        simp only [DisorientedSurface.markSides, Finset.mem_filter, Finset.mem_univ, true_and]
          at hx ⊢
        rw [← hside, hp]
        exact congrArg ρ hx)
      (fun x _ y _ h => hk.injective h)
      fun y hy => by
        obtain ⟨x, rfl⟩ := hk.surjective y
        simp only [DisorientedSurface.markSides, Finset.mem_filter, Finset.mem_univ, true_and]
          at hy ⊢
        rw [← hside, hp] at hy
        exact ⟨x, hρ hy, rfl⟩
  have hsides : regionSides W.seamOf ((Y.otherRegion r).map (renamePieces α β e)) =
      Finset.univ.filter fun x => piece (sideAtom W.seamOf x) = ρ r := by
    ext x
    simp [regionSides, ComponentData.map_boundary, hb]
  have hpos : 1 ≤ (((Finset.univ.filter fun a => piece a = ρ r).image
      (boundaryCurve W.seamOf)).card) := by
    obtain ⟨a, rfl⟩ := hsurj r
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hp a⟩)⟩
  refine ComponentData.ext hb ?_ (hd r).symm
  show 4 * Y.euler r - ((Y.markSides r).card : ℤ) = 4 * _ - _
  rw [hsides, ComponentData.map_boundary, hb, ← hcard] at hg
  simp only [ComponentData.map_degree, DisorientedSurface.otherRegion] at hg
  have := hχ r
  omega

end DisorientedSurface

end ClarkMorrisonWalker

end
