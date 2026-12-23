import Canon.AffineVariety.AlgebraicSet.Sanity
import Canon.AffineVariety.Zariski
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.NoetherianSpace

/-!
# Tests for the Zariski topology of affine space

Closed sets (points, finite sets, a pair of lines, hypersurfaces), the closed sets of the line,
failure of the Hausdorff property, comparison with the Euclidean topology, the Noetherian
property and the link with zero loci of ideals.
-/

namespace AffineVariety.ZariskiSanity

open Topology MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- The closed sets are the zero loci of ideals of polynomials in the sense of Mathlib. -/
theorem isClosed_iff_zeroLocus (V : Set (σ → k)) :
    IsClosed[zariskiTopology k σ] V ↔ ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus k I :=
  (isClosed_iff_isAlgebraicSet V).trans (isAlgebraicSet_iff_zeroLocus V)

/-- Points are closed. -/
theorem t1Space_zariskiTopology : @T1Space (σ → k) (zariskiTopology k σ) := by
  let _ := zariskiTopology k σ
  exact ⟨fun a => (isClosed_iff_isAlgebraicSet _).2 (isAlgebraicSet_singleton a)⟩

/-- The pair of lines `xy = 0` is closed in the plane. -/
theorem isClosed_mul_eq_zero :
    IsClosed[zariskiTopology k (Fin 2)] {v : Fin 2 → k | v 0 * v 1 = 0} :=
  (isClosed_iff_isAlgebraicSet _).2 ⟨{X 0 * X 1}, by ext v; simp⟩

/-- The parabola `y = x²`, defined by an inhomogeneous equation, is closed in the plane. -/
theorem isClosed_parabola :
    IsClosed[zariskiTopology k (Fin 2)] {v : Fin 2 → k | v 1 = v 0 ^ 2} :=
  (isClosed_iff_isAlgebraicSet _).2 ⟨{X 1 - X 0 ^ 2}, by ext v; simp [sub_eq_zero]⟩

/-- A point other than the origin of the line is closed. -/
theorem isClosed_singleton_one :
    IsClosed[zariskiTopology ℂ Unit] ({fun _ => 1} : Set (Unit → ℂ)) :=
  (isClosed_iff_isAlgebraicSet _).2 (isAlgebraicSet_singleton _)

/-- The closed sets of the line are the finite sets and the line. -/
theorem isClosed_line_iff (V : Set (Unit → k)) :
    IsClosed[zariskiTopology k Unit] V ↔ V.Finite ∨ V = Set.univ :=
  (isClosed_iff_isAlgebraicSet V).trans (isAlgebraicSet_line_iff V)

/-- The line with a point removed is open and is not closed: the closed sets are the zero sets
and not their complements. -/
theorem not_isClosed_compl_singleton :
    ¬ IsClosed[zariskiTopology ℂ Unit] {x : Unit → ℂ | x () ≠ 0} := fun h =>
  not_isAlgebraicSet_punctured_line ((isClosed_iff_isAlgebraicSet _).1 h)

/-- The complex line is not Hausdorff: two non-empty open sets meet. -/
theorem inter_nonempty_of_isOpen_line [Infinite k] {U W : Set (Unit → k)}
    (hU : IsOpen[zariskiTopology k Unit] U) (hW : IsOpen[zariskiTopology k Unit] W)
    (hU' : U.Nonempty) (hW' : W.Nonempty) : (U ∩ W).Nonempty := by
  rw [← @isClosed_compl_iff _ (zariskiTopology k Unit), isClosed_line_iff] at hU hW
  have h1 := hU.resolve_right fun h => hU'.ne_empty (Set.compl_univ_iff.1 h)
  have h2 := hW.resolve_right fun h => hW'.ne_empty (Set.compl_univ_iff.1 h)
  have h3 := (h1.union h2).infinite_compl
  rw [← Set.compl_inter, compl_compl] at h3
  exact h3.nonempty

/-- Over `ℂ` a Zariski closed set is closed for the product topology. -/
theorem isClosed_of_isClosed_zariskiTopology {V : Set (σ → ℂ)}
    (hV : IsClosed[zariskiTopology ℂ σ] V) : IsClosed V := by
  obtain ⟨S, rfl⟩ := (isClosed_iff_isAlgebraicSet V).1 hV
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun p _ => isClosed_eq (continuous_eval p) continuous_const

/-- The natural numbers are closed in the complex line for the product topology and not for
the Zariski topology. -/
theorem not_isClosed_range_natCast :
    ¬ IsClosed[zariskiTopology ℂ Unit] (Set.range fun (n : ℕ) (_ : Unit) => (n : ℂ)) := by
  rw [isClosed_line_iff]
  rintro (h | h)
  · exact Set.infinite_range_of_injective
      (fun m n hmn => Nat.cast_injective (congrFun hmn ())) h
  · obtain ⟨n, hn⟩ := (Set.ext_iff.1 h fun _ => (-1 : ℂ)).2 (Set.mem_univ _)
    have h1 : ((n + 1 : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add_one, show (n : ℂ) = -1 from congrFun hn ()]
      ring
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.1 h1)

/-- Affine space of finite dimension is a Noetherian space. -/
theorem noetherianSpace_zariskiTopology [Finite σ] :
    @TopologicalSpace.NoetherianSpace (σ → k) (zariskiTopology k σ) := by
  let _ := zariskiTopology k σ
  have hanti : StrictAnti fun C : TopologicalSpace.Closeds (σ → k) =>
      vanishingIdeal k (C : Set (σ → k)) := fun C D h => by
    refine lt_of_le_of_ne (vanishingIdeal_anti_mono h.le) fun he =>
      h.ne (TopologicalSpace.Closeds.ext ?_)
    rw [← zeroLocus_vanishingIdeal_of_isAlgebraicSet
        ((isClosed_iff_isAlgebraicSet _).1 C.isClosed),
      ← zeroLocus_vanishingIdeal_of_isAlgebraicSet
        ((isClosed_iff_isAlgebraicSet _).1 D.isClosed)]
    exact congrArg (zeroLocus k) he.symm
  exact ((TopologicalSpace.noetherianSpace_TFAE _).out 0 1).2 hanti.wellFoundedLT

end AffineVariety.ZariskiSanity
