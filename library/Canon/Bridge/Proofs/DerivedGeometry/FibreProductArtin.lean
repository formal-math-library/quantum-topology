import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Atlas
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack

/-!
# Fibre products of Artin stacks

The fibre product of Artin stacks with affine diagonal over such a stack is one: it is a derived
stack with affine diagonal, as animated algebras have pushouts, and the affines of pairs of atlas
members and paths between them form a smooth atlas, as they have coproducts.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_isStronglyInitial_slices`
* `DerivedGeometry.Prestack.hasAffineDiagonal_fibreProduct`
* `DerivedGeometry.Prestack.exists_isSmoothAtlas_fibreProduct`
* `DerivedGeometry.Prestack.isArtinStack_fibreProduct`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Limits

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- Animated algebras have pushouts. -/
theorem animatedAlgebras.hasPushouts :
    InfinityCat.HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1})
      (animatedAlgebras k) :=
  animatedAlgebras.hasColimitsOfShape k fun n => by
    have h := (IsPushout.of_hasPushout intervalZero.{u + 1} intervalZero.{u + 1}).map
      ((CategoryTheory.evaluation _ _).obj n)
    refine small_of_surjective (f := Sum.elim
      ((pushout.inl intervalZero.{u + 1} intervalZero.{u + 1}).app n)
      ((pushout.inr intervalZero.{u + 1} intervalZero.{u + 1}).app n)) fun y => ?_
    obtain ⟨(_ | _ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit h.isColimit y
    · exact ⟨Sum.inl (intervalZero.{u + 1}.app n t), ht⟩
    · exact ⟨Sum.inl t, ht⟩
    · exact ⟨Sum.inr t, ht⟩

variable (k) in
/-- Animated algebras have an initial object. -/
theorem animatedAlgebras.exists_isStronglyInitial :
    ∃ o : (animatedAlgebras k) _⦋0⦌, IsStronglyInitial o := by
  let K : SSet.{u + 1} := ⊥_ _
  have hK : ∀ n, IsEmpty (K.obj n) := fun n =>
    (Types.initial_iff_empty _).1 ⟨IsInitial.isInitialObj ((CategoryTheory.evaluation _ _).obj n) _
      initialIsInitial⟩
  obtain ⟨h, x, -, hh⟩ := animatedAlgebras.hasColimitsOfShape k (K := K)
    (fun n => have := hK n; inferInstance) (initial.to _)
  have := animatedAlgebras.quasicategory k
  have := hK (Opposite.op ⦋0⦌)
  exact ⟨x, (isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).1 hh⟩

/-- Animated algebras have coproducts, as fibre products of slices. -/
theorem animatedAlgebras.exists_isStronglyInitial_slices (s a : (animatedAlgebras k) _⦋0⦌) :
    ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ animatedAlgebras k))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k))) _⦋0⦌, IsStronglyInitial w := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨o, ho⟩ := animatedAlgebras.exists_isStronglyInitial k
  have ha := altSlice.leftFibrations_forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k)
  have h := isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k)
    (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k)) (q := 𝟙 _)
    (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
    (by rwa [Category.comp_id]) ⟨_, HomInitial.isStronglyInitial_identity a⟩ ⟨o, ho⟩
  exact h.exists_isStronglyInitial_pullback (altSlice.leftFibrations_forget _)
    (HomInitial.isStronglyInitial_identity s)

namespace Prestack

/-- **Fibre products of prestacks with affine diagonal** have affine diagonal. -/
theorem hasAffineDiagonal_fibreProduct {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V) (hX : HasAffineDiagonal X.proj)
    (hU : HasAffineDiagonal U.proj) (hV : HasAffineDiagonal V.proj) :
    HasAffineDiagonal (fibreProduct f g).proj :=
  have := animatedAlgebras.quasicategory k
  hasAffineDiagonal_pathFibreProduct (animatedAlgebras.hasPushouts k) f.hom g.hom X.property
    U.property V.property hX hU hV

/-- **Smooth atlases of the factors** of a fibre product over a stack with affine diagonal give
one of the fibre product. -/
theorem exists_isSmoothAtlas_fibreProduct {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V) {ι κ : Type (u + 1)} {u : ι → X.points _⦋0⦌}
    {v : κ → U.points _⦋0⦌} (hu : IsSmoothAtlas X u) (hv : IsSmoothAtlas U v)
    (hV : HasAffineDiagonal V.proj) :
    ∃ w : ι × κ → (fibreProduct f g).points _⦋0⦌, IsSmoothAtlas (fibreProduct f g) w :=
  have := animatedAlgebras.quasicategory k
  exists_isAffineAtlas_pathFibreProduct _ (S := {e | animatedAlgebras.IsSmooth e})
    (fun t h₀ h₁ => by
      obtain ⟨_, _, _, _, _, _, s, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
      rw [Set.mem_ofPred_eq, s.d₂] at h₀
      rw [Set.mem_ofPred_eq, s.d₀] at h₁
      rw [Set.mem_ofPred_eq, s.d₁]
      exact animatedAlgebras.IsSmooth.comp s h₀ h₁)
    (fun e he => animatedAlgebras.isSmooth_of_isInvertibleEdge e he)
    animatedAlgebras.exists_isStronglyInitial_slices f.hom g.hom X.property U.property
    V.property hV hu hv

/-- **Fibre products of Artin stacks** are Artin stacks. -/
theorem isArtinStack_fibreProduct {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V) (hX : IsArtinStack X) (hU : IsArtinStack U)
    (hV : IsArtinStack V) : IsArtinStack (fibreProduct f g) := by
  obtain ⟨hXs, hXd, ι, hι, u, hu⟩ := hX
  obtain ⟨hUs, hUd, κ, hκ, v, hv⟩ := hU
  obtain ⟨w, hw⟩ := exists_isSmoothAtlas_fibreProduct f g hu hv hV.2.1
  exact ⟨isDerivedStack_fibreProduct f g hXs hUs hV.1,
    hasAffineDiagonal_fibreProduct f g hXd hUd hV.2.1, ι × κ, inferInstance, w, hw⟩

end Prestack

end DerivedGeometry
