/-
The Azumaya locus of the moduli algebra of a surface with one disk removed: proof.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.CellToSimple
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.Centre
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.OpenCell
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SimpleToCell
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding
import Canon.FurtherTheorems.PuncturedSurface.Statements

/-!
# The moduli algebra of a surface with one disk removed at a root of unity: proof

The Azumaya locus consists of the points of `G ^ (2 g)` with a simple fibre, and these are the
points at which no coefficient of lowest weight on `G` vanishes under the moment map.
-/

open QuantumGroup ChainFactorization ClassicalCharacterVariety ShortProofs

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The trivial representation of the surface group is a point over the unit of `G`. -/
theorem exists_point_momentMap_eq_counit (g : ℕ) :
    ∃ x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ, ∀ f,
      x (momentMap (ClassicalFunctions G) g f) = Coalgebra.counit (R := ℂ) f := by
  refine ⟨framedLift fun _ => 1, fun f => ?_⟩
  have h := DFunLike.congr_fun (framedLift_comp_momentMap (H := ClassicalFunctions G) (g := g)
    (A := ℂ) fun _ => 1) f
  have h1 : commutatorProduct (g := g)
      (fun _ => (1 : AffineGroup.Points ℂ (ClassicalFunctions G) ℂ)) = 1 := by
    simp [commutatorProduct]
  rw [h1] at h
  exact h

/-- The coefficients of lowest weight do not vanish at the unit of `G`. -/
theorem IsLowestCoefficient.counit_ne_zero {x : Λ} {c : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) : Coalgebra.counit (R := ℂ) c ≠ 0 := by
  obtain ⟨V, _, v, φ, -, h1, -, -, rfl⟩ := hc
  have h : Coalgebra.counit (R := ℂ) (ClassicalFunctions.coeff V v φ) = φ v := by
    change φ (V.ρ 1 v) = φ v
    rw [map_one, Module.End.one_apply]
  rw [h, h1]
  exact one_ne_zero

/-- Proof of `FurtherTheorems.PuncturedSurface.exists_frobenius_azumayaLocus_eq`.

Route: Lemmas 4.1 and 4.2 of the source, with Lemma 3.31, are `exists_frobenius_algEquiv_center`;
departure: the algebra is finite over `O(G ^ (2 g))` by a dual basis, and the simple fibre that
determines the centre is found with the others. Lemma 3.33, that the Azumaya locus lies over the
open cell, is `apply_momentMap_ne_zero_of_isSimplePoint` with `mem_openCell`. Theorem 3.32, that
the algebra is Azumaya over the open cell, is `isSimplePoint_of_lowestCoefficient` with
`ne_zero_of_mem_openCell`; departure: in place of Poisson orders, each ideal over such a point is
stable under the small quantum group, and only one of these is proper. -/
theorem exists_frobenius_azumayaLocus_eq_proved (D : RibbonDatum G ℂ q) (hD : IsStandardBraiding D)
    (g : ℕ) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g ≃ₐ[ℂ] Subalgebra.center ℂ (moduliAlgebra D g),
      IsFrobeniusMap D g ((Subalgebra.center ℂ (moduliAlgebra D g)).val.comp Fr.toAlgHom) ∧
      Module.Finite (Subalgebra.center ℂ (moduliAlgebra D g)) (moduliAlgebra D g) ∧
      Algebra.azumayaLocus ℂ (moduliAlgebra D g) =
        {m | PrimeSpectrum.comap (Fr.toAlgHom.comp (momentMap (ClassicalFunctions G) g)).toRingHom
          m.toPrimeSpectrum ∈ openCell G} := by
  have hr := hD.qRoot_pow
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap_range_le_center (g := g) hD.isFrobeniusOrder hr
  have hsimple : ∀ x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ,
      (∀ y c, IsLowestCoefficient y c → x (momentMap (ClassicalFunctions G) g c) ≠ 0) →
        IsSimplePoint Fr x :=
    fun x => isSimplePoint_of_lowestCoefficient hr (fun z hz =>
      (hD.mem_mugerLattice_iff z).1 ((mem_mugerLattice_iff_doubleBraiding z).2 fun y => by
        rw [bicharacter_symm D y z, ← sq, hz])) hFr
  obtain ⟨x₀, hx₀⟩ := exists_point_momentMap_eq_counit (G := G) g
  obtain ⟨F, hF, hfin, hloc⟩ := exists_frobenius_algEquiv_center hr hFr
    (hsimple x₀ fun y c hc => by
      rw [hx₀]
      exact hc.counit_ne_zero)
  refine ⟨F, ?_, hfin, Set.ext fun m => ?_⟩
  · rwa [show (Subalgebra.center ℂ (moduliAlgebra D g)).val.comp F.toAlgHom = Fr from AlgHom.ext hF]
  · obtain ⟨x, hx, hm⟩ := hloc m
    have hP : (PrimeSpectrum.comap (F.toAlgHom.comp (momentMap (ClassicalFunctions G) g)).toRingHom
        m.toPrimeSpectrum).asIdeal =
        RingHom.ker (x.comp (momentMap (ClassicalFunctions G) g)) := Ideal.ext fun f => hx _
    rw [hm]
    exact ⟨fun h => mem_openCell hP fun _ _ hc =>
        apply_momentMap_ne_zero_of_isSimplePoint hr hFr h hc,
      fun h => hsimple x fun _ _ hc => ne_zero_of_mem_openCell hP h hc⟩

end FurtherTheorems.PuncturedSurface

end
