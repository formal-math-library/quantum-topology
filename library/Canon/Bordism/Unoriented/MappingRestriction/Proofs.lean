/-
Proof of the existence of Quinn's finite total homotopy theory.
-/
import Canon.Bordism.Unoriented.MappingRestriction.Statements
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.HomotopyFinite.RetractFinite
import Canon.Lemmas.HomotopyFinite.Theory

/-!
# Quinn's finite total homotopy theory: proof

The functor is `HomotopyFinite.theoryFunctor` with the structure `HomotopyFinite.theoryBraided`;
its hypothesis holds because compact manifolds, with or without boundary, are retracts of grid
complexes.
-/

open CategoryTheory Functor.LaxMonoidal
open scoped MonoidalCategory TensorProduct Topology

noncomputable section

namespace Unoriented.BordismB

open Topology HomotopyFinite

variable {X : Type} [TopologicalSpace X] (hX : HasFiniteTotalHomotopy X)
include hX

/-- The maps from a closed manifold into a π-finite space form a π-finite space. -/
theorem hasFiniteTotalHomotopy_maps_closed {m : ℕ} (M : ClosedManifold m) :
    HasFiniteTotalHomotopy C(M.carrier, X) := by
  obtain ⟨N, K, hK, e, r, hre⟩ := exists_retract_gridComplex_euclidean M.carrier m
  exact hasFiniteTotalHomotopy_of_retract hK e r hre hX

/-- The maps from closed manifolds and from bordisms into a π-finite space form π-finite
spaces. -/
theorem mappingFinite (m : ℕ) : MappingFinite X m where
  closed := hasFiniteTotalHomotopy_maps_closed hX
  bordism M N W := by
    obtain ⟨l, K, hK, e, r, hre⟩ := exists_retract_gridComplex_halfSpace W.carrier (m + 1)
    exact hasFiniteTotalHomotopy_of_retract hK e r hre hX

omit hX in
/-- **Existence of Quinn's finite total homotopy theory.**

Route: Teleman states the construction without proof.  Restrictions to ends are fibrations by a
collar (`HomotopyFinite.cofibred_range_endsMap`); mapping spaces are π-finite through retractions
of grid complexes (`HomotopyFinite.hasFiniteTotalHomotopy_of_retract`), not by the spectral
sequence that he mentions; functoriality is the master formula of a fibration
(`HomotopyFinite.weightSum_total`) in `HomotopyFinite.pushPull_fibreProduct`; cylinders and
disjoint unions are `HomotopyFinite.pushPull_cylinder` and `HomotopyFinite.pushPull_prod`.  The CW
structure of the target is not used. -/
theorem exists_finiteTotalHomotopyTQFT_proved (m : ℕ) (X : Type) [TopologicalSpace X] [CWSpace X]
    (hX : HasFiniteTotalHomotopy X) :
    (∀ (Y : Type) [TopologicalSpace Y] [Nonempty Y], HasFiniteTotalHomotopy Y →
        0 < homotopyCardinality Y) ∧
      (∀ (M N : ClosedManifold m) (W : BordismB M N),
        (W.inRestriction X).IsSerreFibration ∧ (W.outRestriction X).IsSerreFibration ∧
          ∀ y : C(N.carrier, X),
            HasFiniteTotalHomotopy {Φ : C(W.carrier, X) // W.outRestriction X Φ = y}) ∧
      (∀ P : ClosedManifold (m + 1), HasFiniteTotalHomotopy C(P.carrier, X)) ∧
      ∃ (Z : ClosedManifold m ⥤ ModuleCat.{0} ℂ) (_ : Z.Braided)
        (e : ∀ M : ClosedManifold m,
          Z.obj M ≅ ModuleCat.of ℂ (ZerothHomotopy C(M.carrier, X) → ℂ)),
        (∀ φ : C((𝟙_ (ClosedManifold m)).carrier, X),
          (e _).hom (ε Z 1) (ZerothHomotopy.mk φ) = 1) ∧
        (∀ (M N : ClosedManifold m) (f : ZerothHomotopy C(M.carrier, X) → ℂ)
          (g : ZerothHomotopy C(N.carrier, X) → ℂ) (φ : C(M.carrier ⊕ N.carrier, X)),
          (e (M ⊗ N)).hom (μ Z M N ((e M).inv f ⊗ₜ[ℂ] (e N).inv g)) (ZerothHomotopy.mk φ) =
            f (ZerothHomotopy.mk (φ.comp ⟨Sum.inl, continuous_inl⟩)) *
              g (ZerothHomotopy.mk (φ.comp ⟨Sum.inr, continuous_inr⟩))) ∧
        (∀ (M N : ClosedManifold m) (W : BordismB M N)
          (f : ZerothHomotopy C(M.carrier, X) → ℂ) (y : C(N.carrier, X)),
          (e N).hom (Z.map (Hom.mk W) ((e M).inv f)) (ZerothHomotopy.mk y) =
            ∑ᶠ C : ZerothHomotopy {Φ : C(W.carrier, X) // W.outRestriction X Φ = y},
              (homotopyWeight _ C.out : ℂ) *
                f (ZerothHomotopy.mk (W.inRestriction X C.out.1))) ∧
        ∀ W : BordismB (𝟙_ (ClosedManifold m)) (𝟙_ (ClosedManifold m)),
          Z.map (Hom.mk W) = (homotopyCardinality C(W.carrier, X) : ℂ) • 𝟙 (Z.obj _) := by
  have hT := mappingFinite hX m
  refine ⟨?_, fun M N W => ⟨isSerreFibration_restrict_inEnd X W,
      isSerreFibration_restrict_outEnd X W, fun y => hasFiniteTotalHomotopy_fibre
        (isSerreFibration_restrict_outEnd X W) (hT.bordism M N W) (hT.closed N) y⟩,
    hasFiniteTotalHomotopy_maps_closed hX, theoryFunctor ℂ hT, theoryBraided ℂ hT,
    fun _ => Iso.refl _, fun φ => rfl, fun M N f g φ => rfl, fun M N W f y => ?_, fun W => ?_⟩
  · intro Y _ _ hY
    obtain ⟨n, hn⟩ := hY
    have := hn.finite_zerothHomotopy
    have := Fintype.ofFinite (ZerothHomotopy Y)
    rw [homotopyCardinality, finsum_eq_sum_of_fintype]
    exact Finset.sum_pos (fun C _ => homotopyWeight_pos ⟨n, hn⟩ _) Finset.univ_nonempty
  · refine (theoryFunctor_map_mk_apply hT W f y).trans (finsum_congr fun C => ?_)
    refine congrArg (fun z => (homotopyWeight _ C.out : ℂ) * f z) ?_
    conv_lhs => rw [← Quotient.out_eq C]
    rfl
  · rw [theoryFunctor_map_mk]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => theoryMap_closed hT W f)

end Unoriented.BordismB
