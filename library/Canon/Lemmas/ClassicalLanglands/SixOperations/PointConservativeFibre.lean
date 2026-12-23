import Canon.ClassicalLanglands.DerivedExtendScalars
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointConservativeComplex
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The derived fibre at an ideal and the top cohomology

Let `X` be a complex of modules over a commutative ring `B` with cohomology in degrees `≤ c` and
with zero derived fibre `X ⊗^L B/m`. Then the cohomology `H` in degree `c` has `m H = H`: the
projection of `X` to `H/mH` placed in degree `c` is adjoint to a map out of the fibre, so it is
zero.  So the objects with zero derived fibre at `m` are a class to which
`DerivedCategory.not_prop_of_coregular` applies, and a complex of holonomic modules which is not
acyclic has a nonzero derived fibre at some point.

## Main results

* `ModuleCat.smul_top_eq_top_of_isZero_derivedExtendScalars`.
* `ModuleCat.not_isZero_derivedExtendScalars_of_coregular`.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w w' u

namespace DerivedCategory

variable {B : Type u} [CommRing B] [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- An object with cohomology in degrees `≤ c` maps to that cohomology placed in degree `c`, by a
map which is invertible on it. -/
theorem exists_to_single_homology (X : DerivedCategory (ModuleCat.{u} B)) (c : ℤ) [hX : X.IsLE c] :
    ∃ (H : ModuleCat.{u} B) (e : X ⟶ (singleFunctor (ModuleCat.{u} B) c).obj H),
      IsIso ((homologyFunctor (ModuleCat.{u} B) c).map e) := by
  let T := (TStructure.t.triangleLTGE c).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished c X
  have h₁ : T.obj₁.IsLE (c - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT c).obj X) (c - 1))
  have hGE : T.obj₃.IsGE c :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE c).obj X) c)
  have hLE : T.obj₃.IsLE c := (isLE_iff _ c).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((((isLE_iff X c).1 hX) i hi).eq_of_src _ _)
      (((isLE_iff T.obj₁ (c - 1)).1 h₁ (i + 1) (by omega)).eq_of_tgt _ _)
  obtain ⟨e⟩ := nonempty_iso_single_homology T.obj₃ c
  refine ⟨_, T.mor₂ ≫ e.hom, ?_⟩
  have : Mono ((homologyFunctor (ModuleCat.{u} B) c).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT c).2
      (((isLE_iff T.obj₁ (c - 1)).1 h₁ c (by omega)).eq_of_src _ _)
  have : Epi ((homologyFunctor (ModuleCat.{u} B) c).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT c (c + 1) rfl).2
      (((isLE_iff T.obj₁ (c - 1)).1 h₁ (c + 1) (by omega)).eq_of_tgt _ _)
  have : IsIso ((homologyFunctor (ModuleCat.{u} B) c).map T.mor₂) := isIso_of_mono_of_epi _
  have : IsIso ((homologyFunctor (ModuleCat.{u} B) c).map T.mor₂ ≫
      (homologyFunctor (ModuleCat.{u} B) c).map e.hom) := inferInstance
  exact (Functor.map_comp (homologyFunctor (ModuleCat.{u} B) c) T.mor₂ e.hom).symm ▸ this

end DerivedCategory

namespace ModuleCat

variable {B B' : CommRingCat.{u}} (φ : B ⟶ B') [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} B')]

open DerivedCategory in
/-- An object whose derived extension of scalars along a surjection with kernel `m` is zero has
top cohomology `H` with `m H = H`. -/
theorem smul_top_eq_top_of_isZero_derivedExtendScalars (hφ : Function.Surjective φ.hom)
    (X : DerivedCategory (ModuleCat.{u} B)) (c : ℤ) (hF : IsZero ((derivedExtendScalars φ).obj X))
    (hX : X.IsLE c) :
    RingHom.ker φ.hom • (⊤ : Submodule B ((homologyFunctor (ModuleCat.{u} B) c).obj X)) = ⊤ := by
  obtain ⟨H, e, he⟩ := exists_to_single_homology X c
  let Q := H ⧸ RingHom.ker φ.hom • (⊤ : Submodule B H)
  -- the quotient is a module over `B'`
  have hker : ∀ b ∈ RingHom.ker φ.hom, ∀ q : Q, b • q = 0 := fun b hb q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hb trivial)
  let act : B' →+* AddMonoid.End Q :=
    φ.hom.liftOfSurjective hφ ⟨Module.toAddMonoidEnd B Q, fun b hb =>
      AddMonoidHom.ext (hker b hb)⟩
  let _ : Module B' Q := Module.compHom Q act
  let Q' : ModuleCat.{u} B' := ModuleCat.of B' Q
  let π : H ⟶ (restrictScalars.{u} φ.hom).obj Q' :=
    ModuleCat.ofHom (Y := (restrictScalars.{u} φ.hom).obj Q')
      { toFun := fun x => (Submodule.Quotient.mk x : Q)
        map_add' := fun _ _ => rfl
        map_smul' := fun b x =>
          (DFunLike.congr_fun (φ.hom.liftOfSurjective_comp_apply hφ
            ⟨Module.toAddMonoidEnd B Q, fun b hb => AddMonoidHom.ext (hker b hb)⟩ b)
              (Submodule.Quotient.mk x : Q)).symm }
  let s := singleFunctor (ModuleCat.{u} B) c
  let κ := ((restrictScalars.{u} φ.hom).mapDerivedCategorySingleFunctor c).app Q'
  have hu : e ≫ s.map π ≫ κ.inv = 0 :=
    ((derivedExtendScalarsAdj φ).homEquiv X _).symm.injective (hF.eq_of_src _ _)
  have h₁ : e ≫ s.map π = 0 := by
    rw [← cancel_mono κ.inv, Category.assoc, hu, zero_comp]
  have h₂ : (homologyFunctor (ModuleCat.{u} B) c).map (s.map π) = 0 := by
    have h := congrArg (homologyFunctor (ModuleCat.{u} B) c).map h₁
    rw [Functor.map_comp, Functor.map_zero] at h
    rw [← cancel_epi ((homologyFunctor (ModuleCat.{u} B) c).map e), comp_zero]
    exact h
  have hπ : π = 0 := by
    have := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) c) π
    rw [Functor.comp_map, h₂, zero_comp, comp_zero] at this
    exact this.symm
  let θ := (asIso ((homologyFunctor (ModuleCat.{u} B) c).map e) ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) c).app H).toLinearEquiv
  refine Submodule.map_injective_of_injective (f := θ.toLinearMap) θ.injective ?_
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  exact eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero _).1
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hπ) x)

open DerivedCategory in
/-- **A nonzero derived fibre.** A nonzero object, bounded above, on each cohomology module of
which each `y j` maps the common kernel of those before it onto itself, and the common kernel `K`
of all has `m K ≠ K` unless the module is zero, has a nonzero derived extension of scalars along
a surjection with kernel `m`. -/
theorem not_isZero_derivedExtendScalars_of_coregular (hφ : Function.Surjective φ.hom) {d : ℕ}
    (y : Fin d → B) (L : DerivedCategory (ModuleCat.{u} B)) (b : ℤ) (hb : L.IsLE b)
    (hy : ∀ (q : ℤ) (j : Fin d) (x : (homologyFunctor (ModuleCat.{u} B) q).obj L),
      (∀ i < j, y i • x = 0) → ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = x)
    (hK : ∀ q : ℤ, Nontrivial ((homologyFunctor (ModuleCat.{u} B) q).obj L) →
      RingHom.ker φ.hom •
          Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) q).obj L) (Set.range y) ≠
        Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) q).obj L) (Set.range y))
    (hne : ∃ q : ℤ, Nontrivial ((homologyFunctor (ModuleCat.{u} B) q).obj L)) :
    ¬ IsZero ((derivedExtendScalars φ).obj L) := fun h => by
  let _ : (derivedExtendScalars φ).CommShift ℤ :=
    (derivedExtendScalarsAdj φ).leftAdjointCommShift ℤ
  have : (derivedExtendScalarsAdj φ).CommShift ℤ :=
    (derivedExtendScalarsAdj φ).commShift_of_rightAdjoint ℤ
  have : (derivedExtendScalars φ).IsTriangulated :=
    (derivedExtendScalarsAdj φ).isTriangulated_leftAdjoint
  let Z : ObjectProperty (DerivedCategory (ModuleCat.{u} B')) := fun X => IsZero X
  have : Z.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e.symm⟩
  have : Z.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero _, isZero_zero _⟩
      isStableUnderShiftBy := fun n => ⟨fun X hX => (shiftFunctor _ n).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ObjectProperty.le_isoClosure _ _ ((Triangle.isZero₂_iff T hT).2
          ⟨h₁.eq_of_src _ _, h₃.eq_of_tgt _ _⟩) }
  exact not_prop_of_coregular _ (Z.inverseImage (derivedExtendScalars φ))
    (fun X c hX hc => smul_top_eq_top_of_isZero_derivedExtendScalars φ hφ X c hX hc) y L b hb
    hy hK hne h

end ModuleCat
