import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.Slice

/-!
# The point is a derived stack with affine diagonal

Maps into the point over the animated algebras are unique, so it satisfies descent along every
map, and its diagonal is an isomorphism.

## Main results

* `DerivedGeometry.Prestack.point.isDerivedStack`, `DerivedGeometry.Prestack.point.hasAffineDiagonal`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack.point

variable (k : Type u) [CommRing k]

/-- Restriction of points of the point is an equivalence along every map. -/
theorem isLocalAlong {T T' : Over (animatedAlgebras k)} (g : T ⟶ T') :
    IsLocalAlong g (point k).obj := by
  have : Mono (point k).obj.hom := inferInstanceAs (Mono (𝟙 (animatedAlgebras k)))
  exact isLocalAlong_of_mono g (point k).property fun _ =>
    ⟨Over.homMk T'.hom (Category.comp_id _)⟩

/-- The point is a derived stack. -/
theorem isDerivedStack : IsDerivedStack (point k).obj :=
  ⟨(point k).property, fun _ _ _ => isLocalAlong k _, fun _ _ _ _ _ _ _ => isLocalAlong k _⟩

/-- The diagonal of the point is an isomorphism, so it is affine. -/
theorem hasAffineDiagonal : HasAffineDiagonal (point k).proj := by
  let q : animatedAlgebras k ⟶ animatedAlgebras k := 𝟙 _
  intro y
  let D := diagonal q
  have hD : ∀ n, Function.Bijective (D.app n) := fun n =>
    ⟨fun a b h => congrArg (fun p => p.1.1) h,
      fun p => ⟨p.1.1, Subtype.ext (Prod.ext rfl p.2)⟩⟩
  have : ∀ n, IsIso (D.app n) := fun n => (isIso_iff_bijective _).2 (hD n)
  have : IsIso D := NatIso.isIso_of_isIso_app _
  have : Quasicategory (animatedAlgebras k) := by
    have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
    unfold animatedAlgebras
    infer_instance
  have : Quasicategory (fibreProduct (point k).proj (point k).proj : SSet.{u + 1}) :=
    quasicategory_of_iso (Y := (fibreProduct q q : SSet.{u + 1})) (asIso D)
  let pr := (pointFibreProduct D y).ι ≫ snd _ _
  have : ∀ n, IsIso (pr.app n) := fun n => by
    have hDn := hD n
    refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun s => ?_⟩
    · change a.1.2 = b.1.2 at h
      exact Subtype.ext (Prod.ext (hDn.1 (a.2.trans ((congrArg _ h).trans b.2.symm))) h)
    · obtain ⟨x, hx⟩ := hDn.2 ((altSlice.forget _).app n s)
      exact ⟨⟨(x, s), hx⟩, rfl⟩
  have : IsIso pr := NatIso.isIso_of_isIso_app _
  obtain ⟨c, hc⟩ := ((isIso_iff_bijective (pr.app (op ⦋0⦌))).1 inferInstance).2
    (altSlice.coconeVertexOf
      (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ (fibreProduct q q : SSet.{u + 1})))
      (SSet.const y) y (comp_const _ _) (comp_const _ _))
  refine ⟨c, (isStronglyInitial_app_iff_of_isIso pr c).1 ?_⟩
  rw [hc]
  exact HomInitial.isStronglyInitial_identity y

end DerivedGeometry.Prestack.point

end
