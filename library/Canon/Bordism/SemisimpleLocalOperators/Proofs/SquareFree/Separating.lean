/-
A semisimple theory of a π-finite space tells gluings of one bordism apart.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SpherePants
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.LiftTheory
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Unitary
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple

/-!
# A semisimple theory which separates

In a unitary theory with positive forms the value of a double is the square of the norm of the
vector of the bordism.  If the value with one side turned by a diffeomorphism of the seam is the
same, positivity makes the two vectors equal.  In the theory of a π-finite space the vector is
positive exactly at the maps of the end which extend over the bordism, so the two bordisms have
the same extendable maps.

## Main results

* `BordismB.HandleCalculus.SquareFree.exists_semisimple_separating`: the theory.
-/

open CategoryTheory MonoidalCategory HomotopyFinite DeltaGeneratedQuillen Topology
open Functor.LaxMonoidal
open ContinuousMap (compRightContinuousMap)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

/-- In a positive unitary theory equal values of a double and of the double turned by a
diffeomorphism make the vectors of the two sides equal. -/
theorem TQFT.IsUnitary.map_eq_of_partitionFunction_eq {m : ℕ} {Z : TQFT m (ModuleCat.{0} ℂ)}
    {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ} (hu : Z.IsUnitary h)
    (hpos : ∀ (S : ClosedOrientedManifold m) (x : Z.obj S), x ≠ 0 → 0 < (h S x x).re)
    {S : ClosedOrientedManifold m} {τ : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S.carrier}
    {hτ : S.orientation.Preserves S.orientation τ}
    {V R : BordismB (ClosedOrientedManifold.empty m) S}
    {X X' : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
    (hR : Hom.mk R = (Hom.mk V).comp (Hom.ofDiffeo τ hτ))
    (hX : Hom.mk X = (Hom.mk V).comp (Hom.reverse (Hom.mk V)))
    (hX' : Hom.mk X' = (Hom.mk V).comp (Hom.reverse (Hom.mk R)))
    (he : Z.partitionFunction X = Z.partitionFunction X') :
    (Z.map (Hom.mk V : ClosedOrientedManifold.empty m ⟶ S)).hom ((ε Z.toFunctor).hom (1 : ℂ)) =
      (Z.map (Hom.mk R : ClosedOrientedManifold.empty m ⟶ S)).hom
        ((ε Z.toFunctor).hom (1 : ℂ)) := by
  set e := (ε Z.toFunctor).hom (1 : ℂ)
  set v := (Z.map (Hom.mk V : ClosedOrientedManifold.empty m ⟶ S)).hom e
  set w := (Z.map (Hom.mk R : ClosedOrientedManifold.empty m ⟶ S)).hom e with hw
  have hpf : ∀ (P : BordismB (ClosedOrientedManifold.empty m) S)
      (Y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)),
      Hom.mk Y = (Hom.mk V).comp (Hom.reverse (Hom.mk P)) →
      h S ((Z.map (Hom.mk P : ClosedOrientedManifold.empty m ⟶ S)).hom e) v =
        h _ e ((ε Z.toFunctor).hom (Z.partitionFunction Y)) := fun P Y hY => by
    rw [HandleCalculus.SquareFree.ε_partitionFunction, hu.map_reverse, hY]
    refine congrArg (h _ e) ?_
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Z.toFunctor.map_comp
      (Hom.mk V : ClosedOrientedManifold.empty m ⟶ S) (Hom.reverse (Hom.mk P)))) e).symm
  have hvw : h S w v = h S v v := by rw [hw, hpf R X' hX', hpf V X hX, he]
  have hww : h S w w = h S v v := by
    have hwv : w = (Z.map (Hom.ofDiffeo τ hτ : S ⟶ S)).hom v := by
      rw [hw, hR]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Z.toFunctor.map_comp
        (Hom.mk V : ClosedOrientedManifold.empty m ⟶ S) (Hom.ofDiffeo τ hτ))) e
    rw [hwv]
    exact hu.map_ofDiffeo τ hτ v v
  by_contra hne
  have := hpos S (v - w) (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply] at this
  rw [hvw, hww, hu.symm S w v, hvw] at this
  simp at this

namespace HandleCalculus.SquareFree

variable {T : Type} [TopologicalSpace T] (hM : MappingFinite T 3)

/-- The image of the unit under a bordism does not vanish at a map of the end exactly when the map
extends over the bordism. -/
theorem theoryMap_unit_ne_zero_iff {S : Unoriented.BordismB.ClosedManifold 3}
    (W : Unoriented.BordismB (Unoriented.BordismB.ClosedManifold.empty 3) S)
    (y : C(S.carrier, T)) :
    theoryMap hM W (unitMap T ℂ 3 1) (ZerothHomotopy.mk y) ≠ 0 ↔
      ∃ F : C(W.carrier, T), ∀ p, F (Unoriented.BordismB.outEnd W p) = y p := by
  set p := compRightContinuousMap T (Unoriented.BordismB.outEnd W)
  have hfib : HasFiniteTotalHomotopy (Fibre p y) := hasFiniteTotalHomotopy_fibre
    (isSerreFibration_restrict_outEnd T W) (hM.bordism _ _ W) (hM.closed S) y
  have := hfib.choose_spec.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy (Fibre p y))
  have hv : theoryMap hM W (unitMap T ℂ 3 1) (ZerothHomotopy.mk y) =
      ((∑ C : ZerothHomotopy (Fibre p y), homotopyWeight (Fibre p y) C.out : ℚ) : ℂ) := by
    rw [Rat.cast_sum, theoryMap_apply_mk, weightSum_eq_sum]
    exact Finset.sum_congr rfl fun C _ => mul_one _
  rw [hv]
  refine (Rat.cast_eq_zero.trans (Finset.sum_eq_zero_iff_of_nonneg
    fun C _ => (homotopyWeight_pos hfib _).le)).not.trans ?_
  refine ⟨fun h => ?_, fun ⟨F, hF⟩ h => ?_⟩
  · obtain ⟨C, -⟩ := not_forall.1 h
    exact ⟨C.out.1, fun q => DFunLike.congr_fun C.out.2 q⟩
  · exact (homotopyWeight_pos hfib _).ne'
      (h (ZerothHomotopy.mk (⟨F, ContinuousMap.ext hF⟩ : Fibre p y)) (Finset.mem_univ _))

/-- The vector of a bordism from the empty manifold is the image of the unit. -/
theorem map_ε_eq {S : ClosedOrientedManifold 3}
    (V : BordismB (ClosedOrientedManifold.empty 3) S) :
    ((quinnTQFT hM).map (Hom.mk V : ClosedOrientedManifold.empty 3 ⟶ S)).hom
        ((ε (quinnTQFT hM).toFunctor).hom (1 : ℂ)) =
      theoryMap hM V.forget (unitMap T ℂ 3 1) := by
  let _ := theoryBraided (m := 3) ℂ hM
  refine congrArg (theoryMap hM V.forget) ?_
  show ((ε (theoryFunctor (m := 3) ℂ hM)) ≫ (theoryFunctor ℂ hM).map
    (𝟙 (𝟙_ (Unoriented.BordismB.ClosedManifold 3)))).hom (1 : ℂ) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- **A semisimple theory which separates.**  For a π-finite space some semisimple theory over an
algebraically closed field of characteristic zero, with semisimple sphere algebra too, takes different values on a double and on the double turned by a
diffeomorphism of the seam, unless the same maps to the space extend over the bordism and the
turned bordism. -/
theorem exists_semisimple_separating (T : Type) [TopologicalSpace T]
    (hT : HasFiniteTotalHomotopy T) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (Z : TQFT 3 (ModuleCat.{u} k)), Z.IsSemisimple ∧ Z.HasSemisimpleSphereAlgebra ∧
      ∀ (S : ClosedOrientedManifold 3) (τ : S.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S.carrier)
        (hτ : S.orientation.Preserves S.orientation τ)
        (V R : BordismB (ClosedOrientedManifold.empty 3) S)
        (X X' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)),
        Hom.mk R = (Hom.mk V).comp (Hom.ofDiffeo τ hτ) →
        Hom.mk X = (Hom.mk V).comp (Hom.reverse (Hom.mk V)) →
        Hom.mk X' = (Hom.mk V).comp (Hom.reverse (Hom.mk R)) →
        Z.partitionFunction X = Z.partitionFunction X' →
        ∀ y : C(S.carrier, T),
          (∃ F : C(V.carrier, T), ∀ p, F (V.outEnd p) = y p) ↔
            ∃ F : C(R.carrier, T), ∀ p, F (R.outEnd p) = y p := by
  have hM := mappingFinite hT
  refine ⟨ULift.{u} ℂ, inferInstance, ⟨fun _ => .of_splits_map
      (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom (IsAlgClosed.splits _) fun a _ => ⟨⟨a⟩, rfl⟩⟩,
    ⟨fun _ _ h => Nat.cast_injective (R := ℂ) (congrArg ULift.down h)⟩,
    liftTQFT (quinnTQFT hM),
    isSemisimple_liftTQFT (TQFT.IsPositiveUnitary.isSemisimple ⟨(isUnitary_quinnTQFT hM).symm,
      form_self_re_pos hM, (isUnitary_quinnTQFT hM).map_reverse⟩),
    hasSemisimpleSphereAlgebra_liftTQFT
      (TQFT.IsPositiveUnitary.hasSemisimpleSphereAlgebra ⟨(isUnitary_quinnTQFT hM).symm,
        form_self_re_pos hM, (isUnitary_quinnTQFT hM).map_reverse⟩),
    fun S τ hτ V R X X' hR hX hX' he y => ?_⟩
  rw [partitionFunction_liftTQFT, partitionFunction_liftTQFT] at he
  have h := (isUnitary_quinnTQFT hM).map_eq_of_partitionFunction_eq (form_self_re_pos hM)
    hR hX hX' (congrArg ULift.down he)
  rw [map_ε_eq hM V, map_ε_eq hM R] at h
  refine (theoryMap_unit_ne_zero_iff hM V.forget y).symm.trans (Iff.trans ?_
    (theoryMap_unit_ne_zero_iff hM R.forget y))
  exact iff_of_eq (congrArg (fun g : StateSpace T ℂ S.forget =>
    g (ZerothHomotopy.mk (X := C(S.forget.carrier, T)) y) ≠ 0) h)

end HandleCalculus.SquareFree

end BordismB

end
