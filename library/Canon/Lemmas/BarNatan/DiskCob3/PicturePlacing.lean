/-
The operation of a picture that is made by placing pictures into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Collared
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.DiskCob3.Picture
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# The operation of a picture made of pictures

## Main results

* `BarNatan.ArcPicture.IsPlacing.actIso`: the operation of a picture made by placing pictures into
  the holes of a picture is the composite of their operations.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

theorem inHole_eq_coord {i : ι} (hE : (E i).start none = 1) (z : ℂ) :
    D.inHole i (E i).toHoledDisc z = D.coord i z := by
  rw [HoledDisc.inHole, HoledDisc.coord, hE, div_one, mul_assoc]

namespace IsPlacing

variable (h : D.IsPlacing E τ F) (hE : ∀ i, (E i).IsCollared)

include h hE

theorem coord_eq_coord (c : ι') (w : ℂ) :
    F.coord c w = D.coord (τ.symm c).1 ((E (τ.symm c).1).coord (τ.symm c).2 w) := by
  rw [h.coord_eq, inHole_eq_coord (hE _).start_none]

theorem sUnion_arcs_eq : ⋃₀ F.arcs = ⋃₀ D.arcs ∪ ⋃ i, D.coord i '' ⋃₀ (E i).arcs := by
  rw [h.sUnion_arcs]
  congr 1
  exact iUnion_congr fun i => image_congr fun z _ => inHole_eq_coord (hE i).start_none z

/-- Curves placed in two steps are placed in one step. -/
theorem actCurve_eq (S : (Σ i, κ i) → Set ℂ) :
    (D.actCurve fun i => (E i).actCurve fun j => S ⟨i, j⟩) = F.actCurve fun c => S (τ.symm c) := by
  have key : ⋃ c, F.coord c '' S (τ.symm c) =
      ⋃ x : Σ i, κ i, D.coord x.1 '' ((E x.1).coord x.2 '' S x) := by
    rw [← τ.symm.surjective.iUnion_comp]
    exact iUnion_congr fun c => by
      rw [image_image]
      exact image_congr fun w _ => h.coord_eq_coord hE c w
  rw [actCurve, actCurve, h.sUnion_arcs_eq hE, union_assoc, key, iUnion_sigma,
    ← iUnion_union_distrib]
  congr 1
  exact iUnion_congr fun i => by rw [actCurve, image_union, image_iUnion]

/-- Surfaces placed in two steps are placed in one step. -/
theorem actSurface_eq (C : (Σ i, κ i) → Set (ℂ × ℝ)) :
    (D.actSurface fun i => (E i).actSurface fun j => C ⟨i, j⟩) =
      F.actSurface fun c => C (τ.symm c) := by
  have key : ⋃ c, Prod.map (F.coord c) id '' C (τ.symm c) =
      ⋃ x : Σ i, κ i, Prod.map (D.coord x.1) id '' (Prod.map ((E x.1).coord x.2) id '' C x) := by
    rw [← τ.symm.surjective.iUnion_comp]
    exact iUnion_congr fun c => by
      rw [image_image]
      exact image_congr fun p _ => Prod.ext (h.coord_eq_coord hE c p.1) rfl
  rw [actSurface, actSurface, h.sUnion_arcs_eq hE, union_prod, union_assoc, key, iUnion_sigma,
    iUnion_prod_const, ← iUnion_union_distrib]
  congr 1
  exact iUnion_congr fun i => by
    rw [actSurface, image_union, image_iUnion, prodMap_image_prod, image_id]

end IsPlacing

variable [Finite ι] [∀ i, Finite (κ i)]

namespace IsPlacing

variable [Finite ι'] (h : D.IsPlacing E τ F) (hD : D.IsCollared) (hE : ∀ i, (E i).IsCollared)
  (hF : F.IsCollared)

include h in
theorem carries_refl (S : ∀ x : Σ i, κ i, DiskCob3 (circlePoints (ls x.1 x.2))) :
    DiskCob3.Carries (Homeomorph.refl ℂ) (place hD fun i => place (hE i) fun j => S ⟨i, j⟩)
      (place hF fun c => S (τ.symm c)) :=
  ⟨DiskCob3.IsInner.refl, (image_id _).trans (h.actCurve_eq hE fun x => (S x).curve)⟩

include h in
theorem move_placeMap {S S' : ∀ x : Σ i, κ i, DiskCob3 (circlePoints (ls x.1 x.2))}
    (f : ∀ x, S x ⟶ S' x) :
    DiskCob3.move (h.carries_refl hD hE hF S) (h.carries_refl hD hE hF S')
      (placeMap hD fun i => placeMap (hE i) fun j => f ⟨i, j⟩) =
        placeMap hF fun c => f (τ.symm c) := by
  choose C hC hCf using fun x => DiskCob3.exists_eq_homMk (f x)
  obtain rfl : f = fun x => DiskCob3.homMk (C x) (hC x) := funext hCf
  simp only [placeMap_homMk]
  rw [DiskCob3.IsTrack.refl.move_homMk]
  exact homMk_congr ((image_id _).trans (h.actSurface_eq hE C)) _ _

/-- **The operation of a picture made of pictures** is the composite of their operations. -/
def actIso : slotComp (C := fun x : Σ i, κ i => DiskCob3 (circlePoints (ls x.1 x.2))) τ.symm
      (act hF) ≅
    sigmaComp (C := fun x : Σ i, κ i => DiskCob3 (circlePoints (ls x.1 x.2))) (Equiv.refl _)
      (fun i => act (hE i)) (act hD) :=
  (NatIso.ofComponents (fun S => DiskCob3.traceIso (h.carries_refl hD hE hF S)) fun {S S'} f =>
    (DiskCob3.traceIso_hom_comp_move (h.carries_refl hD hE hF S)
        (h.carries_refl hD hE hF S') _).symm
      |>.trans (congrArg ((DiskCob3.traceIso (h.carries_refl hD hE hF S)).hom ≫ ·)
        (h.move_placeMap hD hE hF f))).symm

end IsPlacing

end BarNatan.ArcPicture
