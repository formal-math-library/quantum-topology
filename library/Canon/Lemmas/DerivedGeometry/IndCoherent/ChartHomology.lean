import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Locality
import Canon.Lemmas.DerivedGeometry.SingularSupport.FiniteResolution

/-!
# Finitely generated homology at the charts

On a derived scheme almost of finite type the algebra of every chart has finitely generated
homology in each degree.

## Main results

* `DerivedGeometry.Prestack.finite_homologyModule_of_finite_homotopyGroup`
* `DerivedGeometry.Prestack.AffineChart.hasFiniteHomology_self`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Homology of a dg algebra in a degree `N ≥ 0` is finitely generated when the homotopy group of
its animated algebra is. -/
theorem finite_homologyModule_of_finite_homotopyGroup (σ : (DGAlgebra k) _⦋0⦌) (N : ℕ)
    (h : Module.Finite ((animatedAlgebras.piZeroChain ((toAnimated k).app _ σ)).obj (0 : Fin 1))
      (animatedAlgebras.homotopyGroup N ((toAnimated k).app _ σ) (0 : Fin 1))) :
    Module.Finite (simplexAlgebra σ (0 : Fin 1)).1.homologyZero
      ((simplexAlgebra σ (0 : Fin 1)).1.homologyModule (N : ℤ)) := by
  obtain ⟨t, ht⟩ := h.fg_top
  classical
  refine ⟨⟨t.image (homotopyGroupEquiv σ (0 : Fin 1) N).symm, eq_top_iff.2 fun c _ => ?_⟩⟩
  rw [Finset.coe_image, ← (homotopyGroupEquiv σ (0 : Fin 1) N).symm_apply_apply c]
  generalize (homotopyGroupEquiv σ (0 : Fin 1) N) c = z
  induction (ht.ge Submodule.mem_top : z ∈ Submodule.span _ (t : Set _)) using
    Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [homotopyGroupEquiv_symm_smul]; exact Submodule.smul_mem _ _ hx

set_option maxHeartbeats 800000 in
/-- On a derived scheme almost of finite type the homology of the algebra of a chart is finitely
generated in each degree. -/
theorem AffineChart.hasFiniteHomology_self
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (y : AffineChart Z)
    (n : ℤ) : (DGModule.self y.algebra.1.obj).HasFiniteHomology n := by
  have h := hfin _ y.2
  rw [y.proj_eq] at h
  refine DGModule.hasFiniteHomology_self ?_
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
    have : Subsingleton (y.algebra.1.homologyModule n) := subsingleton_of_forall_eq 0 fun c => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ c
      obtain rfl := G.eq_zero_of_neg hn hx.1
      exact (CommDGAlgCat.toHomologyModule_eq_zero_iff _).2 (zero_mem _)
    exact Module.Finite.of_finite
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    exact finite_homologyModule_of_finite_homotopyGroup ((dgPoints.algebra Z).app _ y.1) N (h.2 N)

end DerivedGeometry.Prestack

end
