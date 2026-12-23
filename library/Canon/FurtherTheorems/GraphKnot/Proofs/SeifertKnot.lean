/-
Knots with Seifert fibred complement.
-/
import Canon.Lemmas.Knot.UnknotGroup
import Canon.FurtherTheorems.GraphKnot.Proofs.AxisTube
import Canon.FurtherTheorems.GraphKnot.Proofs.TorusCurve

/-!
# Knots with Seifert fibred complement

A knot of the 3-sphere with Seifert fibred complement is, up to a homeomorphism of the sphere, an
orbit of a linear circle action.  So it is the unknot or a cable of it, and its slopes are under
control.

## Main results

* `FurtherTheorems.GraphKnot.hasIntegralJonesSlopes_of_nonempty_seifertFibration`
-/

noncomputable section

open Set Topology Metric Function
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Manifold

namespace FurtherTheorems.GraphKnot

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot of the 3-sphere is the core of an open solid torus. -/
theorem exists_tube_carrier (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ f : Circle × ℂ → SphereThree, IsOpenEmbedding f ∧ K.carrier = range fun z => f (z, 0) := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  refine ⟨T.circleTube 0, T.isOpenEmbedding_circleTube 0, ?_⟩
  rw [T.range_circleTube_core 0]
  exact (iUnion_subset fun i => by rw [Subsingleton.elim i 0]).antisymm
    (subset_iUnion (fun i => range (K i)) 0)

/-- The unknot is one of the coordinate circles. -/
theorem carrier_unknot_eq :
    Knot.unknot.toSphere.carrier = {y : SphereThree | secondCoord y = 0} := by
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  ext y
  rw [Knot.OpenBook.mem_axis_iff]
  exact (Complex.ext_iff (z := secondCoord y) (w := 0)).symm

/-- Knots with the complement of the coordinate circle `z₂ = 0` have integral Jones slopes. -/
theorem hasIntegralJonesSlopes_of_homeomorph_circle
    (e : ↥K.carrierᶜ ≃ₜ ↥{y : SphereThree | secondCoord y = 0}ᶜ) : HasIntegralJonesSlopes K :=
  (hasIntegralJonesSlopes_of_isotopicB_unknot (.refl _)).of_homeomorph_compl
    ((Homeomorph.setCongr (congrArg compl carrier_unknot_eq)).trans e.symm)

/-- **Knots with Seifert fibred complement.**  They have integral Jones slopes. -/
theorem hasIntegralJonesSlopes_of_nonempty_seifertFibration
    (hS : Nonempty (SeifertFibration ↥K.carrierᶜ)) : HasIntegralJonesSlopes K := by
  obtain ⟨f, hf, hK⟩ := exists_tube_carrier K
  have hun : ⋃ _ : Unit, (range fun z => f (z, 0)) = K.carrier := by rw [hK, iUnion_const]
  obtain ⟨h, hh⟩ := exists_linearOrbits_or_keyChain (fun _ : Unit => f) (fun _ => hf)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (by rwa [hun])
  rw [← hK] at hh
  -- a homeomorphism of the sphere shows the complement
  have hcompl (g : SphereThree ≃ₜ SphereThree) {A B : Set SphereThree} (h : g '' A = B) :
      Nonempty (↥Aᶜ ≃ₜ ↥Bᶜ) :=
    ⟨g.subtype fun x => by rw [← h, mem_compl_iff, mem_compl_iff, g.injective.mem_set_image]⟩
  have hring (h' : h '' K.carrier = {y | firstCoord y = 0}) : HasIntegralJonesSlopes K := by
    obtain ⟨e⟩ := hcompl (h.trans sphereSwap) (A := K.carrier) (B := {y | secondCoord y = 0}) (by
      rw [show ⇑(h.trans sphereSwap) = sphereSwap ∘ h from rfl, image_comp, h']
      exact sphereSwap.image_eq_preimage_symm _)
    exact hasIntegralJonesSlopes_of_homeomorph_circle e
  rcases hh with ⟨a, b, hab, ha, hb, hp⟩ | ⟨j, -, hj, -⟩
  · obtain ⟨p, hp⟩ := hp ()
    rcases eq_or_ne (firstCoord p) 0 with h0 | h0
    · exact hring (hp.trans (linearOrbit_eq_of_firstCoord a hb h0))
    · obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq h0
      rw [linearOrbit_sphereTube] at hp
      refine hasIntegralJonesSlopes_of_tube (T := h.symm ∘ sphereTube)
        (h.symm.isOpenEmbedding.comp isOpenEmbedding_sphereTube) hab ha u v ?_ fun J ⟨e⟩ => ?_
      · refine (h.toEquiv.symm_image_image K.carrier).symm.trans ((congrArg _ hp).trans ?_)
        exact (range_comp _ _).symm
      · obtain ⟨e'⟩ := hcompl h (A := range fun z => (h.symm ∘ sphereTube) (z, 0))
          (B := {y | secondCoord y = 0}) (by
            rw [← range_sphereTube_zero, ← range_comp]
            exact congrArg range (funext fun z => h.apply_symm_apply _))
        exact hasIntegralJonesSlopes_of_homeomorph_circle (e.trans e')
  · exact hring hj

end FurtherTheorems.GraphKnot
