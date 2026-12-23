import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZero
import Canon.Lemmas.InfinityCat.CoCartesianSliceInitial

/-!
# Algebras over an animated algebra, seen under its `π₀`

The map from all algebras over `A` to the algebras under `π₀ A`, and the objects that are initial
over it: those whose edge out of `A` is coCartesian for `π₀`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.underPiZero`: `π₀` into the algebras under `π₀ A`.

## Main results

* `DerivedGeometry.animatedAlgebras.isInitialOver_underPiZero`: objects with coCartesian edge.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- `π₀` of the algebras over `A`, as algebras under `π₀ A`. -/
def underPiZero : algebrasUnder A ⟶ nerve (Under ((piZeroChain A).obj (0 : Fin 1))) :=
  nerveLift (underObj A) (underMap A) (underMap_id A) (underMap_comp A)

/-- The structure maps of the algebras under `R`. -/
def underForgetHom (R : CommAlgCat.{u} k) :
    (Functor.const (Under R)).obj R ⟶ Under.forget R where
  app X := X.hom
  naturality _ _ m := (Category.id_comp _).trans (Under.w m).symm

/-- `π₀` of the cylinder of the slice is the structure map of the algebras under `π₀ A`. -/
theorem underPiZero_cylinder :
    (underPiZero A ▷ Δ[1]) ≫ InfinityCat.nerveHomotopy (underForgetHom _) =
      altSlice.pointCylinder A ≫ piZero k := by
  rw [← underCylinder_eq]
  refine cylinder_hom_ext ?_ ?_ fun s => ?_
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_underCylinder, SSet.const_comp,
      ι₀_nerveHomotopy, nerveMap_const]
    refine (SSet.comp_const _ _).trans (congrArg SSet.const ?_)
    exact ComposableArrows.ext₀ rfl
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_underCylinder, ι₁_nerveHomotopy,
      ← nerveLift_comp_forget]
    rfl
  · obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective ((underPiZero A).app _ s)
    have h := component_nerveHomotopy (underForgetHom ((piZeroChain A).obj (0 : Fin 1))) j
    replace h := (component_eq_app_σ _ _).symm.trans h
    rw [hj] at h
    have hR : (underCylinder A ≫ piZero k).app _
        ((algebrasUnder A).σ 0 s, yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
        ComposableArrows.mk₁ (underStructure A s) :=
      ((nerve.mk₁_homEquiv_apply (componentEdge (underCylinder A ≫ piZero k)
        (q₀ := SSet.const ((piZero k).app _ A)) (q₁ := altSlice.forget _ ≫ piZero k)
        (by rw [← Category.assoc, ι₀_underCylinder, SSet.const_comp])
        (by rw [← Category.assoc, ι₁_underCylinder]) s)).trans (ComposableArrows.mk₁_hom _)).symm
    refine Eq.trans ?_ (h.trans (Eq.trans ?_ hR.symm))
    · show (InfinityCat.nerveHomotopy (underForgetHom _)).app _
        ((underPiZero A).app _ ((algebrasUnder A).σ 0 s), _) = _
      rw [σ_naturality_apply]
      rfl
    · obtain rfl : j = nerveEquiv ((underPiZero A).app _ s) := by
        rw [← hj, Equiv.apply_symm_apply]
      have hv : vertexOf s (0 : Fin 1) = s := vertexOf_zero_self s
      exact congrArg (fun t => ComposableArrows.mk₁ (underStructure A t)) hv

/-- An algebra over `A` with coCartesian edge out of `A` is initial over `underPiZero A`. -/
theorem isInitialOver_underPiZero {s : (algebrasUnder A) _⦋0⦌}
    (hs : IsCoCartesianEdge (piZero k) (structureEdge A s)) :
    IsInitialOver (underPiZero A) s :=
  have := animatedAlgebras.quasicategory k
  altSlice.isInitialOver_of_isCoCartesianEdge _ _ _ (underPiZero_cylinder A) hs

end DerivedGeometry.animatedAlgebras

end
