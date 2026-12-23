/-
Bounded above complexes of modules that are flat on every open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.ProjectiveReduction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact
import Canon.Lemmas.Homology.LeftDerivedMinus

/-!
# Bounded above complexes of modules that are flat on every open

Free covers are projective, so there are enough projective modules, and a projective module is a
direct summand of its free cover, hence flat on every open.  So an object with bounded cohomology
is given by a complex, zero above some degree, of modules flat on every open.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isOpenwiseFlat_freeCover`, `isOpenwiseFlat_of_projective`
* `AlgebraicGeometry.GradedRingDiagram.exists_openwiseFlat_complex`
-/

open CategoryTheory Limits CategoryTheory.Linear CategoryTheory.Linear.RightModule TensorProduct

noncomputable section

namespace CategoryTheory.Linear.RightModule

universe v

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

/-- The free cover is a cover. -/
theorem epi_freeCounit (M : RightModule k C) : Epi ((freeCounit k C).app M) where
  left_cancellation φ ψ h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => by
      have h' := ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) h)
        (incl (corep k) M B B (x ⊗ₜ 𝟙 B))
      have e : ((freeCounit k C).app M).hom.app B (incl (corep k) M B B (x ⊗ₜ 𝟙 B)) = x :=
        (freeCounit_app_incl M B B x (𝟙 B)).trans (ConcreteCategory.congr_hom (M.obj.map_id B) x)
      exact (congrArg (φ.hom.app B) e).symm.trans (h'.trans (congrArg (ψ.hom.app B) e))

instance : EnoughProjectives (RightModule k C) where
  presentation M := ⟨{
    p := (freeCover k C).obj M
    projective := projective_freeCover M
    f := (freeCounit k C).app M
    epi := epi_freeCounit M }⟩

end CategoryTheory.Linear.RightModule

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Free covers are flat on every open. -/
theorem isOpenwiseFlat_freeCover (M : X.Modules) :
    IsOpenwiseFlat ((freeCover ℂ X.Site).obj M) := fun U =>
  haveI : Module.Free (X.ring U) (Tot ((freeCover ℂ X.Site).obj M) U) := free_tot_freeCover M U
  Module.Flat.of_free

/-- **Projective modules are flat on every open.** -/
theorem isOpenwiseFlat_of_projective (M : X.Modules) [Projective M] : IsOpenwiseFlat M :=
  fun U => by
  have := isOpenwiseFlat_freeCover M U
  have := epi_freeCounit (k := ℂ) M
  let s := Projective.factorThru (𝟙 M) ((freeCounit ℂ X.Site).app M)
  have h : (totFunctor U).map s ≫ (totFunctor U).map ((freeCounit ℂ X.Site).app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Projective.factorThru_comp, CategoryTheory.Functor.map_id]
  exact Module.Flat.of_retract (R := X.ring U) (M := Tot ((freeCover ℂ X.Site).obj M) U)
    (N := Tot M U) ((totFunctor U).map s).hom
    ((totFunctor U).map ((freeCounit ℂ X.Site).app M)).hom (congrArg ModuleCat.Hom.hom h)

/-- **An object with bounded above cohomology is a bounded above complex of modules that are flat
on every open.** -/
theorem exists_openwiseFlat_complex_of_isLE (A : DerivedCategory X.Modules) (n : ℤ) [A.IsLE n] :
    ∃ N : CochainComplex X.Modules ℤ, N.IsStrictlyLE n ∧ (∀ i, Projective (N.X i)) ∧
      (∀ i, IsOpenwiseFlat (N.X i)) ∧ Nonempty (DerivedCategory.Q.obj N ≅ A) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := A.exists_iso_Q_obj_of_isLE n
  obtain ⟨L, p, hp, hL, hn⟩ := K.exists_quasiIso_projective n
  exact ⟨L, hn, hL, fun i => have := hL i; isOpenwiseFlat_of_projective _,
    ⟨asIso (DerivedCategory.Q.map p) ≪≫ e.symm⟩⟩

/-- **A bounded coherent object is a bounded above complex of modules that are flat on every
open.** -/
theorem exists_openwiseFlat_complex {A : DerivedCategory X.Modules}
    (hA : isBoundedCoherent X A) :
    ∃ (N : CochainComplex X.Modules ℤ) (n : ℤ), N.IsStrictlyLE n ∧ (∀ i, Projective (N.X i)) ∧
      (∀ i, IsOpenwiseFlat (N.X i)) ∧ Nonempty (DerivedCategory.Q.obj N ≅ A) := by
  obtain ⟨⟨a, b, hab⟩, -⟩ := hA
  have : A.IsLE b := (DerivedCategory.isLE_iff A b).2 fun i hi => hab i (Or.inr hi)
  obtain ⟨N, hN⟩ := exists_openwiseFlat_complex_of_isLE A b
  exact ⟨N, b, hN⟩

end AlgebraicGeometry.GradedRingDiagram

end
