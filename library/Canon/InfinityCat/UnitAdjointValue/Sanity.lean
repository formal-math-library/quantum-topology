import Canon.InfinityCat.ProjectionMap
import Canon.InfinityCat.UnitAdjointValue
import Canon.Lemmas.FurtherTheory.RightAdjointValue.Laws
import Canon.Lemmas.InfinityCat.JoinFamiliesRightValues
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.RightAdjointValueBasic
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Models.FurtherTheorems.PerfectStacks.AffineDiagonal
import Mathlib.Order.GaloisConnection.Basic
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Models.FurtherTheorems.PerfectStacks.CompactModules
import Canon.Lemmas.InfinityCat.SumFamiliesRightValues

/-!
# Tests of values of right adjoints at the unit

If a symmetric monoidal functor has a right adjoint, the values are the objects equivalent to its
value at a unit.  For quasi-coherent sheaves and `Spec S` over `Spec k` the value is `S` as a
`k`-module, the global sections of the structure sheaf.

For join-semilattices, where the unit is the least element, the value at the unit of a right
adjoint of a monotone map is the greatest element that the map sends to the least one: the upper
adjoint of a Galois connection gives it, along the identity it is the least element alone, along
the collapse of `{0 < 1}` it is `1` alone, and along a map that misses the least element there is
none.  Along the identity of any inner fibration over pointed finite sets the values are the unit
objects.  For the lax monoidal map that halves natural numbers, rounded down, the value is one.
-/

namespace InfinityCat.UnitAdjointValueSanity

universe u

open CategoryTheory SSet Simplicial Opposite

section Adjunction

open SymmetricMonoidalInfinityCategory

/-- If the underlying functor of a symmetric monoidal functor has a right adjoint `G`, then the
values are the objects equivalent to `G` of a unit. -/
theorem isUnitAdjointValue_iff_of_adjunction {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) (h : f ≫ D.proj = C.proj)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) (s : (underlyingQCat C).obj _⦋0⦌) :
    IsUnitAdjointValue f h s ↔ ∃ O : (underlyingQCat D).obj _⦋0⦌, IsUnitVertex D.proj O.1 ∧
      ∃ e : Edge (G.hom.app _ O) s, IsInvertibleEdge e := by
  have := (underlyingQCat C).property
  have := (underlyingQCat D).property
  have value (O : (underlyingQCat D).obj _⦋0⦌) :
      IsRightAdjointValueAt (underlyingFunctor hf).hom O (G.hom.app _ O) := by
    have := quasicategory_overObjects (underlyingFunctor hf).hom O
    refine ⟨adj.counitObject O,
      (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject O), ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
        (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]))
  exact exists_congr fun O => and_congr_right fun _ =>
    ⟨fun hs => FurtherTheory.RightAdjointValue.exists_isInvertibleEdge (value O) hs,
      fun ⟨_, he⟩ => FurtherTheory.RightAdjointValue.of_isInvertibleEdge (value O) he⟩

end Adjunction

section Sheaves

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  DerivedGeometry.FurtherTheory FurtherTheory FurtherTheory.QCAffine FurtherTheorems.PerfectStacks

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- The pushforward of the structure sheaf from `Spec S` to `Spec k` exists, and it is the
`k`-module `S`, in degree zero. -/
theorem hasModule_of_isUnitAdjointValue_toPoint :
    ∃ (y : (simplicialPointsOf (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (hy : (simplicialPointsOf.algebra _).app _ y =
        nerveEquiv.symm ((constAlgebras k).obj (CommAlgCat.of k k))),
      let p := toPoint (Spec (animatedAlgebras.ofAlgebra (k := k) S))
      (∃ P, IsUnitAdjointValue (qcPullback p) (qcPullback_proj p) P) ∧
        ∀ P, IsUnitAdjointValue (qcPullback p) (qcPullback_proj p) P → HasModule y hy P
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of k S)) := by
  obtain ⟨x, hX, hx⟩ := exists_affinePoint (k := k) S
  obtain ⟨y, hy, hi⟩ := SimplicialQCohInitial.exists_initial_point k
  have hY := SimplicialQCohInitial.isEquivalence_qcEvaluation _ y hi
  let p := toPoint (Spec (animatedAlgebras.ofAlgebra (k := k) S))
  let f : CommAlgCat.of k k ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (Algebra.ofId k S)
  obtain ⟨ε, hε⟩ := exists_edge_point (R := CommAlgCat.of k k) hy
    (z := (simplicialPointsMap p).app _ x)
    (by rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hx]) f
  obtain ⟨O, hO, -⟩ := exists_isDualisable_structureSheaf
    (Spec (animatedAlgebras.ofAlgebra (k := k) S))
  obtain ⟨N, hN⟩ := exists_directImage hX hY p O
  refine ⟨y, hy, ⟨N, O, hO, hN⟩, fun P ⟨O', hO', hP⟩ => ?_⟩
  let M := (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of S S)
  let e : S ≃ₗ[k] M := { AddEquiv.refl S with map_smul' := fun c s => Algebra.smul_def c s }
  obtain ⟨i⟩ := HasModule.directImage (hx := hx) (hy := hy) p (isEquivalence_evalFibre hX hx)
    (isEquivalence_evalFibre hY hy) ε hε (hasModule_of_isUnitVertex hO') hP
  let j := (HomologicalComplex.singleMapHomologicalComplex
    (ModuleCat.restrictScalars f.hom.toRingHom) (ComplexShape.up ℤ) 0).app (ModuleCat.of S S)
  exact ⟨i ≪≫ (moduleHo _).mapIso (j ≪≫ (HomologicalComplex.single _ _ 0).mapIso
    e.toModuleIso.symm)⟩

end Sheaves

open JoinFam

variable {L L' : Type} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

omit [OrderBot L] in
/-- In join-semilattices the value is the greatest element sent to the least one. -/
theorem isUnitAdjointValue_iff_isGreatest (φ : L →o L')
    (h : nerveMap (mapMonotone φ) ≫ proj L' = proj L)
    (s : (underlying (proj L) : SSet.{0}) _⦋0⦌) :
    IsUnitAdjointValue (nerveMap (mapMonotone φ)) h s ↔ IsGreatest {x | φ x ≤ ⊥} (val s) := by
  constructor
  · rintro ⟨O, hO, hs⟩
    rw [← (isUnitVertex_iff_val_eq_bot O).1 hO]
    exact (isRightAdjointValueAt_fibreMap_iff φ h O s).1 hs
  · intro hs
    refine ⟨objectOf ⊥, (isUnitVertex_iff_val_eq_bot _).2 (val_objectOf _), ?_⟩
    rw [isRightAdjointValueAt_fibreMap_iff, val_objectOf]
    exact hs

omit [OrderBot L] in
/-- The upper adjoint of a Galois connection sends the least element to the value. -/
theorem isUnitAdjointValue_of_galoisConnection (φ : L →o L')
    (h : nerveMap (mapMonotone φ) ≫ proj L' = proj L) {ψ : L' → L} (gc : GaloisConnection φ ψ) :
    IsUnitAdjointValue (nerveMap (mapMonotone φ)) h (objectOf (ψ ⊥)) := by
  rw [isUnitAdjointValue_iff_isGreatest, val_objectOf]
  exact gc.isGreatest_u

/-- Along the identity of `{0 < 1}` the value is the unit alone. -/
theorem isUnitAdjointValue_id_iff (a : Fin 2) :
    IsUnitAdjointValue (nerveMap (mapMonotone (OrderHom.id (α := Fin 2))))
      (nerveMap_mapMonotone_comp_proj _) (objectOf a) ↔ a = 0 := by
  rw [isUnitAdjointValue_iff_isGreatest, val_objectOf]
  exact ⟨fun h => le_antisymm h.1 (Fin.zero_le a),
    by rintro rfl; exact ⟨le_refl (0 : Fin 2), fun _ hx => hx⟩⟩

/-- Along the identity of `{0 < 1}` the other element is no value. -/
theorem not_isUnitAdjointValue_id_one :
    ¬ IsUnitAdjointValue (nerveMap (mapMonotone (OrderHom.id (α := Fin 2))))
      (nerveMap_mapMonotone_comp_proj _) (objectOf (1 : Fin 2)) :=
  fun h => absurd ((isUnitAdjointValue_id_iff _).1 h) (by decide)

/-- Along the collapse of `{0 < 1}` the value is the greatest element, not the unit. -/
theorem isUnitAdjointValue_collapse_iff (a : Fin 2) :
    IsUnitAdjointValue (nerveMap (mapMonotone (OrderHom.const (Fin 2) (0 : Fin 1))))
      (nerveMap_mapMonotone_comp_proj _) (objectOf a) ↔ a = 1 := by
  rw [isUnitAdjointValue_iff_isGreatest, val_objectOf]
  exact ⟨fun h => le_antisymm (Fin.le_last a)
      (h.2 (show (1 : Fin 2) ∈ {x | _ ≤ (⊥ : Fin 1)} from le_refl (0 : Fin 1))),
    by rintro rfl; exact ⟨le_refl (0 : Fin 1), fun x _ => Fin.le_last x⟩⟩

/-- Along the collapse of `{0 < 1}` the unit is no value. -/
theorem not_isUnitAdjointValue_collapse_zero :
    ¬ IsUnitAdjointValue (nerveMap (mapMonotone (OrderHom.const (Fin 2) (0 : Fin 1))))
      (nerveMap_mapMonotone_comp_proj _) (objectOf (0 : Fin 2)) :=
  fun h => absurd ((isUnitAdjointValue_collapse_iff _).1 h) (by decide)

/-- A map that misses the least element has no value. -/
theorem not_exists_isUnitAdjointValue_const_one :
    ¬ ∃ s, IsUnitAdjointValue (nerveMap (mapMonotone (OrderHom.const (Fin 2) (1 : Fin 2))))
      (nerveMap_mapMonotone_comp_proj _) s := by
  rintro ⟨s, hs⟩
  have h : (1 : Fin 2) ≤ ⊥ := ((isUnitAdjointValue_iff_isGreatest _ _ s).1 hs).1
  exact absurd h (by decide)

/-- Along the identity the values are the unit objects. -/
theorem isUnitAdjointValue_id_iff_isUnitVertex {C : SSet.{u}} {p : C ⟶ NFin.{u}}
    [hp : InnerFibration p] (s : (underlying p : SSet.{u}) _⦋0⦌) :
    IsUnitAdjointValue (𝟙 C) (Category.id_comp p) s ↔ IsUnitVertex p s.1 := by
  constructor
  · rintro ⟨O, hO, hs⟩
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isRightAdjointValueAt_id hs
    exact hO.of_isInvertibleEdge hp he
  · exact fun h => ⟨s, h, isRightAdjointValueAt_id_self s⟩

/-- Half of a natural number, rounded down. -/
def half : ℕ →o ℕ := ⟨fun a => a / 2, fun _ _ h => Nat.div_le_div_right h⟩

/-- It is lax monoidal for the addition. -/
theorem half_add_half_le (a b : ℕ) : half a + half b ≤ half (a + b) :=
  show a / 2 + b / 2 ≤ (a + b) / 2 by omega

/-- **The right adjoint is that of the functor of underlying infinity-categories.**  The greatest
natural number whose half, rounded down, is zero is `1`; it is the value, although the halves of the
two members of the family `(1, 1)` are zero and their sum is not at most `1`. -/
theorem isUnitAdjointValue_half
    (h : nerveMap (SumFam.mapLax half le_rfl half_add_half_le) ≫ SumFam.proj ℕ = SumFam.proj ℕ) :
    IsUnitAdjointValue (nerveMap (SumFam.mapLax half le_rfl half_add_half_le)) h
      (SumFam.objectOf 1) :=
  ⟨SumFam.objectOf 0, SumFam.isUnitVertex_objectOf_zero,
    (SumFam.isRightAdjointValueAt_fibreMap_iff half _ _ h 0 1).2
      ⟨show 1 / 2 ≤ 0 by omega, fun x (hx : x / 2 ≤ 0) => by omega⟩⟩

end InfinityCat.UnitAdjointValueSanity
