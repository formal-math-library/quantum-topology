/-
Values of the extension at surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SurfaceDiscs
import Canon.Lemmas.FactorizationHomology.SurfaceSmall

/-!
# Values at surfaces

The surfaces whose set of points is not small receive the zero category: no morphism goes from
them to a small surface.  At the disjoint unions of disks the values are those of the functor
on disks, at the other small surfaces those of universal cocones.

* `exists_pick_of_universal`: values at all surfaces, prescribed at the small surfaces that are
  no unions of disks.
* `exists_pick`: values at all surfaces.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

open Surface

/-- The set of points of a surface is not small. -/
abbrev IsLargeSurface (M : Surface.{u} false) : Prop :=
  ¬ Small.{w} M

theorem isLargeSurface_of_hom {M N : Surface.{u} false} (f : M ⟶ N)
    (h : IsLargeSurface.{u, w} M) : IsLargeSurface.{u, w} N :=
  fun _ => h (Surface.small_of_hom f)

theorem not_isLargeSurface_of_isDiskUnion {M : Surface.{u} false} {b : Bool}
    (h : M.IsDiskUnion b) : ¬ IsLargeSurface.{u, w} M :=
  not_not.2 h.small

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (C := Surface.{u} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} (L : F.LinearStructure k)

open DiskFunctor LinearStructure

/-- Values at all surfaces, with prescribed universal cocones at the small surfaces that are no
unions of disks. -/
theorem exists_pick_of_universal
    (D : ∀ M : Surface.{u} false, ¬ M.IsDiskUnion false → Small.{w} M →
      Canon.PresentableLinearCategory.{w, w, w + 1} k)
    (G : ∀ M hM hs, F.PathCocone M (D M hM hs).carrier)
    (hG : ∀ M hM hs, L.IsUniversal (G M hM hs)) :
    ∃ pick : ∀ M, L.Pick IsLargeSurface.{u, w} M,
      (∀ (M : {M : Surface.{u} false // M.IsDiskUnion false}),
        pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2)) ∧
      ∀ M hM hs, pick M = Pick.ofUniversal (Large := IsLargeSurface.{u, w})
        (not_not.2 hs) (G M hM hs) (hG M hM hs) := by
  classical
  refine ⟨fun M => if hP : M.IsDiskUnion false then
      Pick.taut ⟨M, hP⟩ (not_isLargeSurface_of_isDiskUnion hP)
    else if hs : Small.{w} M then Pick.ofUniversal (Large := IsLargeSurface.{u, w})
      (not_not.2 hs) (G M hP hs) (hG M hP hs)
    else Pick.zero hs, fun M => dif_pos M.2, fun M hM hs => (dif_neg hM).trans (dif_pos hs)⟩

/-- Universal cocones exist at all the small surfaces. -/
theorem exists_universal_values :
    ∃ (D : ∀ M : Surface.{u} false, ¬ M.IsDiskUnion false → Small.{w} M →
        Canon.PresentableLinearCategory.{w, w, w + 1} k)
      (G : ∀ M hM hs, F.PathCocone M (D M hM hs).carrier),
      ∀ M hM hs, L.IsUniversal (G M hM hs) :=
  ⟨fun M _ _hs => (exists_universal_of_small L M).choose,
    fun M _ _hs => (exists_universal_of_small L M).choose_spec.choose,
    fun M _ _hs => (exists_universal_of_small L M).choose_spec.choose_spec⟩

/-- Values at all surfaces that are those of the functor on disks at the unions of disks. -/
theorem exists_pick :
    ∃ pick : ∀ M, L.Pick IsLargeSurface.{u, w} M,
      ∀ (M : {M : Surface.{u} false // M.IsDiskUnion false}),
        pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2) := by
  obtain ⟨D, G, hG⟩ := exists_universal_values L
  obtain ⟨pick, h, -⟩ := exists_pick_of_universal L D G hG
  exact ⟨pick, h⟩

end FactorizationHomology.Bridge

end
