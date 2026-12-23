import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial

/-!
# The objects under the trivial torsor

The objects under the trivial torsor in a classifying stack form a model of the point: their map
to animated algebras is a trivial fibration, and a point that is the trivial torsor lifts to them.

## Main results

* `DerivedGeometry.trivialFibrations_altSlice_trivialTorsor`
* `DerivedGeometry.IsTrivialTorsorPoint.exists_lift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

variable (η) in
/-- The objects under the trivial torsor are one point over every algebra. -/
theorem trivialFibrations_altSlice_trivialTorsor :
    trivialFibrations (altSlice.forget (SSet.const (η.left.app _ (trivialTorsor k H)) :
      Δ[0] ⟶ BG.obj.left) ≫ BG.obj.hom) := by
  let b := η.left.app _ (trivialTorsor k H)
  let K := animatedAlgebras.ofAlgebraFunctor k
  have hb : SSet.const b ≫ BG.obj.hom =
      (SSet.const (K.app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k k))) :
        Δ[0] ⟶ animatedAlgebras k) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg (K.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))))
  rw [← altSlice.postcomp_forget BG.obj.hom hb]
  exact trivialFibrations_comp (altSlice.trivialFibrations_postcomp_vertex BG.property b hb)
    (HomInitial.trivialFibrations_forget
      (isStronglyInitial_ofAlgebraFunctor_ground k).isHomInitial)

/-- A map from the point that is the trivial torsor lifts to the objects under it. -/
theorem IsTrivialTorsorPoint.exists_lift [Algebra ℚ k] {π : Prestack.point k ⟶ BG}
    (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ s : animatedAlgebras k ⟶ altSlice (SSet.const (η.left.app _ (trivialTorsor k H)) :
      Δ[0] ⟶ BG.obj.left), s ≫ altSlice.forget _ = π.hom.left := by
  have := animatedAlgebras.quasicategory k
  have := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨a⟩ := hπ
  obtain ⟨s, hs, -⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (q := altSlice.forget (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left))
    (altSlice.leftFibrations_forget _) π.hom.left (isStronglyInitial_toAnimated_ground k)
    (altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm a.edge) _
      (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, a.src_eq])
      (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, a.tgt_eq])) (SSet.yonedaEquiv_const _)
  exact ⟨s, hs⟩

end DerivedGeometry
