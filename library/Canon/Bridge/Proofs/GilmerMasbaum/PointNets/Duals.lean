/-
Dual systems of the paths with legs from standard tangles.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Evaluation
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Bridge.Proofs.GilmerMasbaum.ProbePolynomial
import Canon.Lemmas.GilmerMasbaum.LatticeFree

/-!
# Dual systems of the paths with legs

Let tangles of one test manifold for the lower halves of pictures with legs and fillings for their
upper halves with meridians have as values one scalar times the brackets of the pictures, and let
the combinations of the tests over morphisms fixed by the idempotents of the rows kill the
3-manifolds with a turnback.  Then the dual pairs of the combs with legs give dual systems indexed
by the paths with legs: integral combinations of the fillings, the meridians weighted by the
coefficients of the probe polynomial, and functionals which are integral combinations of the
tests, pairing to the scalar times units of `ℤ[ζ, 1/h]`.

## Main results

* `Canon.BHMVPlanar.exists_sum_diagram`, `Canon.BHMVPlanar.exists_sum_diagram_reflect`
* `Canon.BHMVPlanar.coeff_probePoly_mem`, `Canon.BHMVPlanar.eval_probePoly_mem`
* `WRT.PointStateSpace.exists_dual_of_tests`
-/

noncomputable section

open Set Function Module Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize bundleSize)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {K : Type*} [Field K] {δ : K} {R : Subring K} {N : ℕ}

/-- An integral morphism from no points is an integral combination of the diagrams. -/
theorem exists_sum_diagram {f : TLCat.of δ 0 ⟶ TLCat.of δ N} (hf : f ∈ TL.integralHoms R δ 0 N) :
    ∃ r : PlanarMatching 0 N → R, f = ∑ D, (r D : K) • TL.diagram δ D := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
  exact ⟨r, hr.symm⟩

/-- An integral morphism to no points is an integral combination of reflected diagrams. -/
theorem exists_sum_diagram_reflect {f : TLCat.of δ N ⟶ TLCat.of δ 0}
    (hf : f ∈ TL.integralHoms R δ N 0) :
    ∃ r : PlanarMatching 0 N → R, f = ∑ E : PlanarMatching 0 N, (r E : K) • TL.diagram δ E.reflect
    := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
  refine ⟨fun E => r E.reflect, hr.symm.trans ?_⟩
  let e : PlanarMatching 0 N ≃ PlanarMatching N 0 :=
    ⟨PlanarMatching.reflect, PlanarMatching.reflect,
      PlanarMatching.reflect_reflect, PlanarMatching.reflect_reflect⟩
  exact (e.sum_comp fun D => r D • TL.diagram δ D).symm

variable {m : ℕ} [hp : Fact (2 * m + 1).Prime] {A : ℂˣ}

/-- The coefficients of the probe polynomial lie in `ℤ[ζ, 1/h]`. -/
theorem coeff_probePoly_mem (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (k : ℕ) : (probePoly A m).coeff k ∈ WRT.localizedRing A := by
  suffices h : probePoly A m ∈ (Polynomial.mapRingHom (WRT.localizedRing A).subtype).range by
    obtain ⟨f, hf⟩ := h
    rw [← hf, coe_mapRingHom, coeff_map]
    exact (f.coeff k).2
  have hC : ∀ x ∈ WRT.localizedRing A,
      C x ∈ (Polynomial.mapRingHom (WRT.localizedRing A).subtype).range := fun x hx =>
    ⟨C ⟨x, hx⟩, by rw [coe_mapRingHom, map_C]; rfl⟩
  refine Subring.mul_mem _ (hC _ (pow_mem WRT.inv_one_sub_sq_mem_localizedRing _))
    (Subring.prod_mem _ fun j _ => sub_mem ⟨X, by rw [coe_mapRingHom, map_X]⟩ (hC _ ?_))
  have h₁ := WRT.coe_mem_localizedRing (p := 2 * m + 1) (by omega) hA
  have h₂ := WRT.inv_mem_localizedRing (p := 2 * m + 1) (by omega) hA
  rw [Skein.Encircling.loopEigen]
  exact sub_mem (neg_mem (pow_mem h₁ _)) (pow_mem h₂ _)

/-- The value of the probe polynomial at `δ` is a unit of `ℤ[ζ, 1/h]`. -/
theorem eval_probePoly_mem (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) :
    (probePoly A m).eval (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) ≠ 0 ∧
      ((probePoly A m).eval (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)))⁻¹ ∈ WRT.localizedRing A := by
  obtain ⟨u, hu⟩ := exists_unit_eq_eval_probePoly (O := WRT.localizedRing A) hA
    (WRT.coe_mem_localizedRing (p := 2 * m + 1) (by omega) hA)
  have hu0 : ((u : WRT.localizedRing A) : ℂ) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have h0 := WRT.one_sub_sq_ne_zero (p := 2 * m + 1) (by omega) hA
  rw [hu]
  refine ⟨mul_ne_zero (pow_ne_zero _ h0) hu0, ?_⟩
  rw [mul_inv, ← inv_pow]
  refine mul_mem (pow_mem WRT.inv_one_sub_sq_mem_localizedRing _) ?_
  rw [inv_eq_of_mul_eq_one_right (b := ((↑u⁻¹ : WRT.localizedRing A) : ℂ))
    (by rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one])]
  exact Subtype.mem _

end Canon.BHMVPlanar

namespace WRT.PointStateSpace

open Canon Canon.BHMVPlanar
open WRT.PointFilling

variable {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ} {S : BordismB.ExtendedSurface} {δ : ℂ}

/-- The loops of a path with legs, as a row of petals. -/
abbrev loopRow {g n : ℕ} {c : Fin n → ℕ} (z : LegPath (2 * m - 1) m g c) : Fin g → ℕ :=
  fun j => (z.1.1 j : ℕ)

/-- The levels of the meridians of a term of the probe polynomial. -/
abbrev probeLevels {g : ℕ} (jv : Fin g → Fin ((probePoly A m).natDegree + 1)) :
    Fin g → Finset ℝ :=
  fun j => Canon.Skein.GraphModel.bandLevels (jv j : ℕ)

/-- **Dual systems from tests.**  Tests of one connected manifold for the lower halves of pictures,
connected fillings for the upper halves with meridians, with one scalar times the brackets as
values, and combinations which kill turnbacks give dual systems indexed by the paths with legs. -/
theorem exists_dual_of_tests (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ 2 * m) {g : ℕ} {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j a b, ∃ B : PetalBox (netHeight g) (petalCentre j) a b, B.chart = G j)
    (E' : {E' : BordismB.ExtendedSurface // IsEmpty E'.surface.carrier})
    (N : BordismB.ExtendedBordismB S E'.1) (hN : ConnectedSpace N.toBordismB.carrier) (k : ℤ)
    (K : ∀ z : LegPath (2 * m - 1) m g P.colour,
      PlanarMatching 0 (petalSize (loopRow z) + bundleSize P.colour) →
        {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K})
    (F : ∀ z : LegPath (2 * m - 1) m g P.colour,
      PlanarMatching 0 (petalSize (loopRow z) + bundleSize P.colour) →
        (Fin g → Fin ((probePoly A m).natDegree + 1)) → PointFilling P)
    (hF : ∀ w E jv, ConnectedSpace (F w E jv).2.1.toBordismB.carrier)
    (hval : ∀ z w D E jv, ∃ L : FramedLink (𝓡 3) Skein.LineKink.Space,
      L.support = (⋃ p, (fun t => framedPiece D E p (1, t)) '' Icc 0 1) ∪
        meridianSet G (probeLevels jv) ∧
      testValue (2 * m + 1) A ⟨E', N, K z D⟩ (F w E jv) =
        eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k *
          Skein.SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A L))
    (hkill : ∀ z, ∀ r : PlanarMatching 0 (petalSize (loopRow z) + bundleSize P.colour) → ℂ,
      (∑ D, r D • TL.diagram δ D) ≫ TL.tensorHom δ (TL.petalIdem δ (loopRow z))
          (TL.bundleIdem δ P.colour) = ∑ D, r D • TL.diagram δ D →
        ∀ F : PointFilling P, F.HasTurnback →
          ∑ D, r D * testValue (2 * m + 1) A ⟨E', N, K z D⟩ F = 0) :
    ∃ (X : LegPath (2 * m - 1) m g P.colour → PointStateSpace (2 * m + 1) A P)
      (Y : LegPath (2 * m - 1) m g P.colour → PointStateSpace (2 * m + 1) A P →ₗ[ℂ] ℂ)
      (u : LegPath (2 * m - 1) m g P.colour → ℂ) (k' : ℤ)
      (J : LegPath (2 * m - 1) m g P.colour → ℕ) (r : ∀ z, Fin (J z) → localizedRing A)
      (K' : ∀ z, Fin (J z) → {K : Set N.toBordismB.carrier //
        P.IsTangle N.toBordismB.inCollar K}),
      ConnectedSpace N.toBordismB.carrier ∧
      (∀ z, X z ∈ Submodule.span (localizedRing A)
        {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧
          mk (2 * m + 1) A F = v}) ∧
      (∀ z, u z ≠ 0 ∧ (u z)⁻¹ ∈ localizedRing A) ∧
      (∀ z z', Y z (X z') =
        if z = z' then eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k' * u z else 0) ∧
      ∀ F z, Y z (mk (2 * m + 1) A F) =
        ∑ j, (r z j : ℂ) * testValue (2 * m + 1) A ⟨E', N, K' z j⟩ F := by
  classical
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hδ0 : δ ≠ 0 := by
    obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
    have := hu 1 le_rfl (by omega)
    simpa using this
  obtain ⟨-, -, hu, hdet⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
  obtain ⟨cl, yy, u, hR, hcl, hyy, huR, hpair⟩ := exists_legPairs (g := g) hm hA hδ
    (coe_mem_localizedRing hp2 hA) (inv_mem_localizedRing hp2 hA)
    (fun d hd => inv_sub_inv_mem_localizedRing hp2 hA hd) hδ0 P.colour
    fun i => by have := hP i; omega
  choose cz hcz using fun z => exists_sum_diagram (hR z).1
  choose ew hew using fun z => exists_sum_diagram_reflect (hR z).2
  -- the functionals
  have hturn : ∀ z, ∀ F : PointFilling P, F.HasTurnback →
      ∑ D, (cz z D : ℂ) * testValue (2 * m + 1) A (⟨E', N, K z D⟩ : Test P) F = 0 := fun z =>
    hkill z (fun D => (cz z D : ℂ)) (hcz z ▸ hcl z)
  choose Y hY using fun z => exists_functional (fun D => (cz z D : ℂ))
    (fun D => (⟨E', N, K z D⟩ : Test P)) (hturn z)
  have hYmk : ∀ z (F : PointFilling P), Y z (mk (2 * m + 1) A F) =
      ∑ D, (cz z D : ℂ) * testValue (2 * m + 1) A ⟨E', N, K z D⟩ F := fun z F => by
    have h := hY z (Finsupp.single F 1)
    rw [mkLinear_single, one_smul] at h
    exact h.trans (Finset.sum_congr rfl fun D _ => congrArg _
      ((testEval_single _ F 1).trans (one_mul _)))
  -- the vectors
  let q : ℂ[X] := probePoly A m
  let X : LegPath (2 * m - 1) m g P.colour → PointStateSpace (2 * m + 1) A P := fun w =>
    ∑ E, ∑ jv : Fin g → Fin (q.natDegree + 1),
      ((ew w E : ℂ) * ∏ j, q.coeff (jv j)) • mk (2 * m + 1) A (F w E jv)
  obtain ⟨hq0, hqR⟩ := eval_probePoly_mem hm hA
  rw [← hδ] at hq0 hqR
  let e := fun z : LegPath (2 * m - 1) m g P.colour => Fintype.equivFin
    (PlanarMatching 0 (petalSize (loopRow z) + bundleSize P.colour))
  refine ⟨X, Y, fun z => u z * q.eval δ ^ g, k, _, fun z j => cz z ((e z).symm j),
    fun z j => K z ((e z).symm j), hN, fun w => ?_, fun z => ?_, fun z w => ?_, fun F' z => ?_⟩
  · refine Submodule.sum_mem _ fun E _ => Submodule.sum_mem _ fun jv _ => ?_
    have hmem : (ew w E : ℂ) * ∏ j, q.coeff (jv j) ∈ localizedRing A :=
      mul_mem (ew w E).2 (Subring.prod_mem _ fun j _ => coeff_probePoly_mem hA _)
    exact Submodule.smul_mem _ (⟨_, hmem⟩ : localizedRing A)
      (Submodule.subset_span ⟨F w E jv, hF w E jv, rfl⟩)
  · refine ⟨mul_ne_zero (huR z).1 (pow_ne_zero _ hq0), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact mul_mem (huR z).2.2 (pow_mem hqR _)
  · have hdeg : ∀ j : Fin g, loopRow z j + loopRow w j ≤ 2 * m - 2 := fun j => by
      have := (z.1.1 j).isLt
      have := (w.1.1 j).isLt
      simp only [loopRow]
      omega
    have hE : ∀ D E, ∑ jv : Fin g → Fin (q.natDegree + 1),
        (∏ j, q.coeff (jv j)) * testValue (2 * m + 1) A ⟨E', N, K z D⟩ (F w E jv) =
        eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k * (q.eval δ ^ g *
          TL.closureTrace (TL.diagram δ D ≫ TL.tensorHom δ
            (TL.petalBand δ (loopRow z) (loopRow w)) (𝟙 (TLCat.of δ (bundleSize P.colour))) ≫
              TL.diagram δ E.reflect)) := fun D E => by
      choose L hL hv using hval z w D E
      rw [← sum_spaceBracket_picture D E hG (q := q) (N := 2 * m - 2)
        (fun i hi => rootPoly_dvd_probePoly hA hi) hδ (fun i hi => hdet i (by omega)) hdeg L hL,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun jv _ => ?_
      rw [hv]
      ring
    have htr : TL.closureTrace (cl z ≫ TL.tensorHom δ
        (TL.petalBand δ (loopRow z) (loopRow w)) (𝟙 (TLCat.of δ (bundleSize P.colour))) ≫ yy w) =
        if z = w then u z else 0 := by
      have hid : TL.bundleIdem δ P.colour ≫ TL.bundleIdem δ P.colour = TL.bundleIdem δ P.colour :=
        TL.bundleIdem_comp_self (k := 2 * m - 1) hu P.colour fun i => by have := hP i; omega
      rw [← hpair z w]
      conv_lhs => rw [← hcl z, ← hyy w]
      simp only [Category.assoc]
      rw [← Category.assoc (TL.tensorHom δ _ (𝟙 _)), TL.tensorHom_comp, ← Category.assoc
        (TL.tensorHom δ (TL.petalIdem δ _) _), TL.tensorHom_comp, Category.id_comp, hid]
    calc Y z (X w)
        = ∑ E, ∑ jv : Fin g → Fin (q.natDegree + 1), ∑ D,
            (cz z D : ℂ) * (ew w E : ℂ) *
              ((∏ j, q.coeff (jv j)) * testValue (2 * m + 1) A ⟨E', N, K z D⟩ (F w E jv)) := by
          simp only [X, map_sum, map_smul, hYmk, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun jv _ =>
            Finset.sum_congr rfl fun D _ => ?_
          ring
      _ = ∑ E, ∑ D, (cz z D : ℂ) * (ew w E : ℂ) * (eta (2 * m + 1) A *
            kappa (2 * m + 1) A ^ k * (q.eval δ ^ g * TL.closureTrace (TL.diagram δ D ≫
              TL.tensorHom δ (TL.petalBand δ (loopRow z) (loopRow w))
                (𝟙 (TLCat.of δ (bundleSize P.colour))) ≫ TL.diagram δ E.reflect))) := by
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun D _ => by rw [← Finset.mul_sum, hE]
      _ = eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k * (q.eval δ ^ g *
            TL.closureTrace (cl z ≫ TL.tensorHom δ (TL.petalBand δ (loopRow z) (loopRow w))
              (𝟙 (TLCat.of δ (bundleSize P.colour))) ≫ yy w)) := by
          rw [hcz z, hew w]
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
            Linear.comp_smul, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_
          ring
      _ = _ := by
          rw [htr]
          split_ifs <;> ring
  · rw [hYmk, ← (e z).symm.sum_comp]

end WRT.PointStateSpace

end
