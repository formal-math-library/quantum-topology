import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DG.AcyclicPairs
import Canon.Lemmas.DerivedGeometry.DG.ZeroDifferential
import Canon.Lemmas.DerivedGeometry.DGExamples.EvenClosedGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientTruncation
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Tests for coherent dg modules
-/

noncomputable section

universe u

namespace DerivedGeometry.DGModule.CoherentSanity

open CategoryTheory CommDGAlgCat DirectSum

open ZeroDifferential AcyclicPairs

variable {P : Type} [CommRing P]
  {N : ℤ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module P (N n)]

/-- A homology group of a graded module with zero differential vanishes exactly when the module
does in that degree. -/
theorem homologyVanishes_zeroDiff_iff (n : ℤ) :
    (zeroDiff P N).HomologyVanishes n ↔ Subsingleton (N n) := by
  rw [HomologyVanishes, cycles_zeroDiff, boundaries_zeroDiff]
  constructor
  · intro h
    refine ⟨fun x y => DirectSum.of_injective n ?_⟩
    exact (AddSubgroup.mem_bot.1 (h ⟨x, rfl⟩)).trans (AddSubgroup.mem_bot.1 (h ⟨y, rfl⟩)).symm
  · rintro h _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- The homology of degree `n` is finitely generated exactly when the module of degree `n` is. -/
theorem hasFiniteHomology_zeroDiff_iff (n : ℤ) :
    (zeroDiff P N).HasFiniteHomology n ↔ Module.Finite P (N n) := by
  classical
  have hof : ∀ (a : P) (x : N n), DirectSum.of N n (a • x) = a • DirectSum.of N n x :=
    fun a x => DirectSum.of_smul (R := P) n a x
  have hzero : ∀ a : P, a ∈ groundDeg P 0 := fun a => by
    simp [groundDeg]
  constructor
  · rintro ⟨s, hs, hle⟩
    refine ⟨⟨s.image fun x : ⨁ m, N m => (x n : N n), ?_⟩⟩
    refine eq_top_iff.2 fun y _ => ?_
    have hy : DirectSum.of N n y ∈ (zeroDiff P N).cycles n := by
      rw [cycles_zeroDiff]; exact ⟨y, rfl⟩
    have hy' := hle hy
    rw [boundaries_zeroDiff, sup_bot_eq] at hy'
    have key : ∀ z : ⨁ m, N m, z ∈ AddSubgroup.closure
        {y : ⨁ m, N m | ∃ a ∈ groundDeg P 0, (0 : P →ₗ[P] P) a = 0 ∧
          ∃ x ∈ (s : Finset (⨁ m, N m)), a • x = y} →
        (z n : N n) ∈ Submodule.span P
          (↑((s : Finset (⨁ m, N m)).image fun x => (x n : N n)) : Set (N n)) := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨a, -, -, x, hx, rfl⟩ := hz
        rw [DirectSum.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hx))
      | zero => simp
      | add a b _ _ ha hb => rw [DirectSum.add_apply]; exact add_mem ha hb
      | neg a _ ha =>
        have : (-a) n = -(a n) := DFinsupp.neg_apply a n
        rw [this]; exact neg_mem ha
    have h := key _ hy'
    rwa [DirectSum.of_eq_same] at h
  · intro h
    obtain ⟨t, ht⟩ := h.fg_top
    refine ⟨t.image fun x : N n => (DirectSum.of N n x : ⨁ m, N m), ?_, ?_⟩
    · intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      rw [SetLike.mem_coe, cycles_zeroDiff]; exact ⟨x, rfl⟩
    · rw [cycles_zeroDiff, boundaries_zeroDiff, sup_bot_eq]
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span P (t : Set (N n)) := ht ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx =>
        refine AddSubgroup.subset_closure ⟨1, hzero 1, rfl, _, Finset.mem_image_of_mem _ hx, ?_⟩
        exact one_smul P _
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a x _ hx =>
        rw [hof]
        revert hx
        generalize (DirectSum.of N n x : ⨁ m, N m) = w
        intro hw
        induction hw using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨b, -, -, x, hx, rfl⟩ := hz
          exact AddSubgroup.subset_closure ⟨a * b, hzero _, rfl, x, hx, mul_smul a b x⟩
        | zero => simp
        | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
        | neg p _ hp => rw [smul_neg]; exact neg_mem hp

/-- A graded module with zero differential is coherent exactly when it lives in finitely many
degrees and is finitely generated in each. -/
theorem isCoherent_zeroDiff_iff :
    (zeroDiff P N).IsCoherent ↔
      (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (N n)) ∧ ∀ n, Module.Finite P (N n) := by
  simp only [IsCoherent, homologyVanishes_zeroDiff_iff, hasFiniteHomology_zeroDiff_iff]

/-- `ℚ` in every degree is not coherent: it is unbounded. -/
theorem not_isCoherent_unbounded : ¬ (zeroDiff ℚ fun _ => ℚ).IsCoherent := by
  rw [isCoherent_zeroDiff_iff]
  rintro ⟨⟨a, b, h⟩, -⟩
  exact not_subsingleton ℚ (h (b + 1) (Or.inr (by omega)))

/-- A homology group of infinite dimension is not finitely generated. -/
theorem hasFiniteHomology_infinite : ¬ (zeroDiff ℚ fun _ => ℕ →₀ ℚ).HasFiniteHomology 0 := by
  rw [hasFiniteHomology_zeroDiff_iff]
  intro h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- A line has finitely generated homology. -/
theorem hasFiniteHomology_line : (zeroDiff ℚ fun _ => ℚ).HasFiniteHomology 0 :=
  (hasFiniteHomology_zeroDiff_iff 0).2 inferInstance

/-- `ℚ` in every degree at most zero is not coherent: it is unbounded below. -/
theorem not_isCoherent_unboundedBelow :
    ¬ (zeroDiff ℚ fun n => Fin (if n ≤ 0 then 1 else 0) → ℚ).IsCoherent := by
  rw [isCoherent_zeroDiff_iff]
  rintro ⟨⟨a, b, h⟩, -⟩
  have := h (min a 0 - 1) (Or.inl (by omega))
  rw [if_pos (by omega)] at this
  exact not_subsingleton (Fin 1 → ℚ) this

/-- `ℚ` in degrees zero and one is coherent. -/
theorem isCoherent_two_degrees :
    (zeroDiff ℚ fun n => Fin (if n = 0 ∨ n = 1 then 1 else 0) → ℚ).IsCoherent := by
  rw [isCoherent_zeroDiff_iff]
  refine ⟨⟨0, 1, fun n hn => ?_⟩, fun n => inferInstance⟩
  rw [if_neg (by omega)]
  infer_instance

/-- A vector space of infinite dimension in degree zero is not coherent. -/
theorem not_isCoherent_infinite : ¬ (zeroDiff ℚ fun _ => ℕ →₀ ℚ).IsCoherent := by
  rw [isCoherent_zeroDiff_iff]
  rintro ⟨-, h⟩
  have := h 0
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- A vector space of infinite dimension in degree zero alone is bounded and not coherent. -/
theorem not_isCoherent_infinite_zero :
    ¬ (zeroDiff ℚ fun n => Fin (if n = 0 then 1 else 0) → ℕ →₀ ℚ).IsCoherent := by
  rw [isCoherent_zeroDiff_iff]
  rintro ⟨-, h⟩
  have h₀ : Module.Finite ℚ (Fin 1 → ℕ →₀ ℚ) := h 0
  have := Module.Finite.of_surjective
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 1 => ℕ →₀ ℚ) 0) fun x => ⟨fun _ => x, rfl⟩
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- An acyclic module is coherent however large its cycles are: coherence is about homology. -/
theorem isCoherent_acyclicPairs : (acyclicPairs ℚ (ℕ →₀ ℚ)).IsCoherent := by
  refine ⟨⟨0, 0, fun n _ => cycles_le_boundaries n⟩, fun n => ⟨∅, ?_, ?_⟩⟩
  · rw [Finset.coe_empty]
    exact Set.empty_subset _
  · exact (cycles_le_boundaries n).trans le_sup_right

/-- The notion of the source.  When `H₀` of a commutative algebra is Noetherian, as for the
functions on an affine scheme almost of finite type, a dg module is coherent exactly when its
homology lives in finitely many degrees and each homology module is coherent over `H₀`: finitely
generated, with all finitely generated submodules finitely presented. -/
theorem isCoherent_iff_coherent_homology {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    [IsNoetherianRing (zeroHomology R)] (M : DGModule R.obj) :
    M.IsCoherent ↔ (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (M.homology n)) ∧
      ∀ n, Module.Finite (zeroHomology R) (M.homology n) ∧
        ∀ L : Submodule (zeroHomology R) (M.homology n), L.FG →
          Module.FinitePresentation (zeroHomology R) L := by
  simp only [IsCoherent, homologyVanishes_iff_subsingleton, hasFiniteHomology_iff_finite]
  refine and_congr_right fun _ => forall_congr' fun n => ⟨fun h => ⟨h, fun L hL => ?_⟩, And.left⟩
  have := Module.Finite.iff_fg.2 hL
  exact Module.finitePresentation_of_finite _ _

/-- Polynomials in one variable are coherent over themselves, though of infinite dimension over
the ground field: homology is generated over `H₀` of the algebra. -/
theorem isCoherent_self_polynomial :
    (DGModule.self (ofAlgebra ℚ (Polynomial ℚ)).obj).IsCoherent := by
  have h₀ : ∀ n ≠ 0, (DGModule.self (ofAlgebra ℚ (Polynomial ℚ)).obj).HomologyVanishes n :=
    fun n hn (x : Polynomial ℚ) hx =>
      (eq_zero_of_mem_degreeZeroDeg (x := x) hn hx.1).symm ▸ zero_mem _
  refine ⟨⟨0, 0, fun n hn => h₀ n (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨{(1 : Polynomial ℚ)}, fun x hx => ?_, fun (x : Polynomial ℚ) _ =>
      AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x, mem_degreeZeroDeg_zero (k := ℚ) x, rfl, (1 : Polynomial ℚ), Finset.mem_singleton_self _,
          mul_one x⟩)⟩
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hx)
    exact ⟨mem_degreeZeroDeg_zero (k := ℚ) (1 : Polynomial ℚ), rfl⟩
  · exact ⟨∅, by simp, le_sup_of_le_right (h₀ n hn)⟩

/-- Polynomials in one closed variable of degree two are not coherent over themselves: they have
homology in all even degrees. -/
theorem not_isCoherent_self_evenAlgebra :
    ¬ (DGModule.self DGExamples.evenAlgebra.1.obj).IsCoherent := by
  rintro ⟨⟨_, b, h⟩, -⟩
  obtain ⟨a, ha, hda, hb⟩ := DGExamples.exists_cycle_evenAlgebra (b.toNat + 1)
  obtain ⟨w, -, hw⟩ := h (2 * (b.toNat + 1 : ℕ)) (Or.inr (by omega)) (x := a) ⟨ha, hda⟩
  exact hb w hw

/-- Coherence depends on a dg module up to quasi-isomorphism only. -/
theorem isCoherent_iff_of_quasiIso {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    {M N : DGModule A} (f : M ⟶ N) (hf : quasiIsomorphisms A f) :
    M.IsCoherent ↔ N.IsCoherent := by
  refine ⟨fun ⟨⟨a, b, h⟩, hM⟩ => ⟨⟨a, b, fun n hn y hy => ?_⟩, fun n =>
    (hM n).of_surjOn f (hf n).1⟩, IsCoherent.of_quasiIso f hf⟩
  obtain ⟨x, hx, hxy⟩ := (hf n).1 y hy
  simpa using sub_mem (map_mem_boundaries f (h n hn hx)) hxy

/-- The residue field of `ℚ[ε]`, with `ε` closed of degree one, is coherent, although this
resolution has infinitely many generators. -/
theorem isCoherent_residueField :
    Infinite OddResidueField.residueField.basis ∧
      OddResidueField.residueField.toDGModule.IsCoherent :=
  ⟨inferInstanceAs (Infinite ℕ), OddResidueField.isCoherent_residueField⟩

end DerivedGeometry.DGModule.CoherentSanity

end
