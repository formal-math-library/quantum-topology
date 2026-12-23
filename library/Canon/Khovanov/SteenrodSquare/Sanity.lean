/-
Tests for the Steenrod squares on Khovanov homology.
-/
import Canon.Khovanov.SteenrodSquare
import Canon.Khovanov.CellularIdentification.Sanity
import Canon.Khovanov.Homology.Sanity
import Canon.Khovanov.Spectrum.Sanity
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareTorsion
import Canon.Lemmas.Khovanov.CellularIdentification
import Canon.Topology.StableSteenrod.Sanity

/-!
# Tests for the Steenrod squares on Khovanov homology

* The notion back: whatever family of isomorphisms the cells induce, on the class that it
  assigns to a cohomology class `c` of the spectrum, the square on Khovanov homology is the
  class assigned to `Sqⁿ c`.
* Laws of the Steenrod squares, carried over: `Sq⁰` is the identity, `Sq¹ Sq¹ = 0`, and the
  square of Khovanov homology vanishes exactly when the square of the spectrum does, as it does
  on the classes that come from degrees below `n` of the space of the spectrum.
* `Sq¹` and torsion: a class of the bidegree `(i + 1, j)` that `Sq¹` sends to zero is a value of
  `Sq¹`, if `2` kills the Khovanov homology over `ℤ/4` in this bidegree.
* The choices: `Sq⁰` does not depend on the cells.
* Values, for the right-handed trefoil: `Sq¹ : Kh^{2,7} → Kh^{3,7}` is an isomorphism between two
  spaces of dimension one, whatever the cells are.
* Values, for the round circle: `Sq⁰` is not zero on the homology of the bidegree `(0, 1)`,
  which has two elements, and `Sqⁿ` is zero for `n > 0`, whatever the cells are.
-/

namespace KhovanovB

namespace SteenrodSquareSanity

open Diagram Topology CategoryTheory Burnside CellularIdentificationSanity

section Laws

variable {D : Diagram.PD} {o : D.Orientation} {j : ℤ} {k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {R : SpatialRefinement F k}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}
  {Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
    homology (ZMod 2) D o i j}
  (hΦ : IsCellularIdentification o R e Φ)

/-- The notion back. The square on Khovanov homology of the class that the identification
assigns to a cohomology class `c` of the spectrum is the class that it assigns to the Steenrod
square `Sqⁿ c` of the spectrum. -/
theorem steenrodSquare_apply (n : ℕ) (i : ℤ)
    (c : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i) :
    steenrodSquare n R hΦ.1 i (Φ i c) =
      Φ (i + n) (FormalSuspension.sq n (cellSpectrum o R) i c) := by
  simp [steenrodSquare, ← hΦ.eq_cellularIdentification]

/-- Two families of cohomology classes of a formal suspension, in degrees that are equal, are
equal when their components are. -/
theorem heq_of_apply_eq {E : FormalSuspension.{0}} {i i' : ℤ} (h : i' = i)
    (a : E.reducedCohomology (ZMod 2) (ZMod 2) i') (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (hac : ∀ m : {m : ℕ // (m : ℤ) + E.degree = i'}, a m = c ⟨m.1, by rw [← h]; exact m.2⟩) :
    HEq a c := by
  subst h
  exact heq_of_eq (funext fun m => hac m)

omit hΦ in
include Φ in
/-- The identification sends equal classes of equal degrees to equal classes. -/
theorem identification_heq {i i' : ℤ} (h : i' = i)
    {a : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i'}
    {c : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i}
    (hac : HEq a c) : HEq (Φ i' a) (Φ i c) := by
  subst h
  rw [eq_of_heq hac]

/-- Law. The square `Sq⁰` on Khovanov homology is the identity: `Sq⁰ x` is `x`, as classes of
the bidegrees `(i + 0, j)` and `(i, j)`, which are equal. -/
theorem steenrodSquare_zero_heq (i : ℤ) (x : homology (ZMod 2) D o i j) :
    HEq (steenrodSquare 0 R hΦ.1 i x) x := by
  obtain ⟨c, rfl⟩ := (Φ i).surjective x
  rw [steenrodSquare_apply hΦ]
  exact identification_heq (Φ := Φ) (by simp) (heq_of_apply_eq (by simp) _ _
    (FormalSuspension.sq_zero_apply (cellSpectrum o R) i c))

/-- Law. `Sq¹ Sq¹ = 0` on Khovanov homology. -/
theorem steenrodSquare_one_steenrodSquare_one (i : ℤ) (x : homology (ZMod 2) D o i j) :
    steenrodSquare 1 R hΦ.1 (i + ((1 : ℕ) : ℤ)) (steenrodSquare 1 R hΦ.1 i x) = 0 := by
  obtain ⟨c, rfl⟩ := (Φ i).surjective x
  rw [steenrodSquare_apply hΦ, steenrodSquare_apply hΦ, FormalSuspension.sq_one_sq_one, map_zero]

/-- The square on Khovanov homology vanishes exactly when the Steenrod square of the spectrum
does. -/
theorem steenrodSquare_eq_zero_iff (n : ℕ) (i : ℤ) :
    steenrodSquare n R hΦ.1 i = 0 ↔ FormalSuspension.sq n (cellSpectrum o R) i = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun c => (Φ (i + n)).injective ?_
    rw [← steenrodSquare_apply hΦ n i c, h]
    simp
  · intro h
    simp [steenrodSquare, h]

/-- The square `Sqⁿ` on Khovanov homology vanishes in the homological gradings `i` that lie
less than `n` above the degree of the spectrum: there the classes come from classes of degree
less than `n` of the space of the spectrum. -/
theorem steenrodSquare_eq_zero_of_lt (n : ℕ) {i : ℤ} (h : i < (cellSpectrum o R).degree + n) :
    steenrodSquare n R hΦ.1 i = 0 :=
  (steenrodSquare_eq_zero_iff hΦ n i).2 (FormalSuspension.sq_eq_zero_of_lt n (cellSpectrum o R) h)

/-- A class of a bidegree `(i', j)` that is equal to the zero class of an equal bidegree is zero. -/
theorem eq_zero_of_heq_zero {i i' : ℤ} (h : i' = i) (x : homology (ZMod 2) D o i j)
    (hx : HEq (0 : homology (ZMod 2) D o i' j) x) : x = 0 := by
  subst h
  exact (eq_of_heq hx).symm

/-- The square `Sq⁰` does not depend on the cells: any two refinements, with any matchings,
give the same `Sq⁰`. -/
theorem steenrodSquare_zero_eq {k' : ℕ}
    {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    {R' : SpatialRefinement F' k'}
    {e' : ∀ s : D.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}
    {Φ' : ∀ i : ℤ, (cellSpectrum o R').reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      homology (ZMod 2) D o i j}
    (hΦ' : IsCellularIdentification o R' e' Φ') (i : ℤ) :
    steenrodSquare 0 R' hΦ'.1 i = steenrodSquare 0 R hΦ.1 i :=
  LinearMap.ext fun x =>
    eq_of_heq ((steenrodSquare_zero_heq hΦ' i x).trans (steenrodSquare_zero_heq hΦ i x).symm)

/-- Law. The square `Sq¹` is the Bockstein homomorphism of `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, so it
detects torsion: if `2` kills the Khovanov homology over `ℤ/4` in the bidegree `(i + 1, j)`, then
every class `x` of this bidegree over `𝔽₂` with `Sq¹ x = 0` is a value of `Sq¹`. -/
theorem exists_steenrodSquare_one_eq {i : ℤ}
    (hi : 0 ≤ i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hT : ∀ C : homology (ZMod 4) D o (i + (1 : ℕ)) j, (2 : ZMod 4) • C = 0)
    (x : homology (ZMod 2) D o (i + (1 : ℕ)) j)
    (hx : steenrodSquare 1 R hΦ.1 (i + (1 : ℕ)) x = 0) :
    ∃ y, steenrodSquare 1 R hΦ.1 i y = x := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hi
  have hl := degree_cellSpectrum_add (o := o) R m hm.symm
  have hl1 : ((k + m + 1 : ℕ) : ℤ) + (cellSpectrum o R).degree = i + (1 : ℕ) := by
    rw [Nat.cast_add, add_right_comm, hl]
  have hl2 : ((k + m + 1 + 1 : ℕ) : ℤ) + (cellSpectrum o R).degree = i + (1 : ℕ) + (1 : ℕ) := by
    rw [Nat.cast_add, add_right_comm, hl1]
  obtain ⟨c, rfl⟩ := (Φ (i + (1 : ℕ))).surjective x
  rw [steenrodSquare_apply hΦ, LinearEquiv.map_eq_zero_iff] at hx
  obtain ⟨θ⟩ := IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology (ZMod 4)
    (isSpectrum_cellSpectrum (R := R) hΦ.1) (i + (1 : ℕ))
  obtain ⟨b, hb⟩ := AlgebraicTopology.exists_steenrodSq_one_eq_of_two_smul_eq_zero
    (fun C => by
      have h := hT (θ ((FormalSuspension.reducedCohomologyEquiv (ZMod 4) (ZMod 4)
        (cellSpectrum o R) hl1).symm C))
      rwa [← map_smul, ← map_smul, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h)
    (c := FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2) (cellSpectrum o R) hl1 c)
    (by rw [← FormalSuspension.reducedCohomologyEquiv_sq 1 _ hl1 hl2, hx, map_zero])
  refine ⟨Φ i ((FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
    (cellSpectrum o R) hl).symm b), ?_⟩
  rw [steenrodSquare_apply hΦ]
  refine congrArg (Φ _) ((FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
    (cellSpectrum o R) hl1).injective ?_)
  rw [FormalSuspension.reducedCohomologyEquiv_sq 1 _ hl hl1, LinearEquiv.apply_symm_apply, hb]

end Laws

section Unknot

variable {o : Example.unknot.Orientation} {j : ℤ} {k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube Example.unknot.numCrossings))
    FiniteSet.{0}}
  {R : SpatialRefinement F k}
  {e : ∀ s : Example.unknot.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : Example.unknot.Circle s → Bool //
      (EnhancedState.mk s l).qDegree +
          (Finset.univ.filter fun c => Example.unknot.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => Example.unknot.sign o c = -1).card ∈ ({j} : Set ℤ)}}
  {Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
    homology (ZMod 2) Example.unknot o i j}
  (hΦ : IsCellularIdentification o R e Φ)

/-- Value. On the Khovanov homology of the round circle the squares `Sqⁿ` with `n > 0` are zero,
whatever the cells: the homology is zero outside the homological grading `0`. -/
theorem steenrodSquare_unknot_eq_zero_of_pos {n : ℕ} (hn : 0 < n) (i : ℤ) :
    steenrodSquare n R hΦ.1 i = 0 := by
  refine LinearMap.ext fun x => ?_
  by_cases hi : i = 0
  · have := HomologySanity.homology_unknot_eq_zero (ZMod 2) o (i + n) j
      ⟨fun h => by have := (Prod.mk.inj h).1; omega, fun h => by have := (Prod.mk.inj h).1; omega⟩
    exact Subsingleton.elim _ _
  · have := HomologySanity.homology_unknot_eq_zero (ZMod 2) o i j
      ⟨fun h => hi (Prod.mk.inj h).1, fun h => hi (Prod.mk.inj h).1⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Value: the Steenrod squares of the round circle. In the quantum grading `1` the round
circle has cells for which `Sq⁰` is not zero on the homology of the bidegree `(0, 1)`, which has
two elements, and all the squares `Sqⁿ` with `n > 0` are zero. -/
theorem exists_steenrodSquare_unknot (o : Example.unknot.Orientation) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube Example.unknot.numCrossings))
        FiniteSet.{0}) (k : ℕ) (R : SpatialRefinement F k) (e : _)
      (he : IsGeneratorMatching Example.unknot o {1} F e),
      steenrodSquare 0 R he 0 ≠ 0 ∧ ∀ n : ℕ, 0 < n → ∀ i : ℤ, steenrodSquare n R he i = 0 := by
  obtain ⟨F, k, R, e, Φ, hΦ⟩ := nonempty_cells_unknot o 1
  refine ⟨F, k, R, e, hΦ.1, fun h0 => ?_, fun n hn i =>
    steenrodSquare_unknot_eq_zero_of_pos hΦ hn i⟩
  obtain ⟨a⟩ := (HomologySanity.homology_unknot (ZMod 2) o).1
  have hx := steenrodSquare_zero_heq hΦ 0 (a.symm 1)
  rw [h0, LinearMap.zero_apply] at hx
  have h1 := eq_zero_of_heq_zero (by simp) _ hx
  rw [LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

end Unknot

section Trefoil

open HomologySanity BasicSanity

/-- The trefoil has no enhanced state of height `4`. -/
theorem subsingleton_homology_trefoil_four (j : ℤ) :
    Subsingleton (homology (ZMod 2) trefoil trefoilOrientation (2 + (1 : ℕ) + (1 : ℕ)) j) := by
  have := subsingleton_bracketHomology (ZMod 2) trefoil 4 (j - 3) fun x hx => by
    have h : x.height ≤ 3 := Int.ofNat_le.2 (Finset.card_le_univ _)
    omega
  exact (homologyEquiv (ZMod 2) trefoil trefoilOrientation (2 + (1 : ℕ) + (1 : ℕ)) j 4 (j - 3)
    (by rw [card_neg_trefoil]; rfl)
    (by rw [card_neg_trefoil, card_pos_trefoil]; norm_num)).toEquiv.subsingleton

/-- **Value: a square that is not zero.** On the Khovanov homology of the right-handed trefoil the
square `Sq¹ : Kh^{2,7} → Kh^{3,7}` is an isomorphism between two spaces of dimension one, whatever
the cells are. It sees the torsion group `ℤ/2` that the integral Khovanov homology of the trefoil
has in the bidegree `(3, 7)`. -/
theorem bijective_steenrodSquare_one_trefoil {k : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube trefoil.numCrossings)) FiniteSet.{0}}
    (R : SpatialRefinement F k) {e}
    (he : IsGeneratorMatching trefoil trefoilOrientation {7} F e) :
    Function.Bijective (steenrodSquare 1 R he 2) := by
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_isCellularIdentification R he
  have hj : (7 : ℤ) - (Finset.univ.filter fun c : Fin trefoil.numCrossings =>
      trefoil.sign trefoilOrientation c = 1).card + 2 * (Finset.univ.filter fun c :
      Fin trefoil.numCrossings => trefoil.sign trefoilOrientation c = -1).card = 4 := by
    rw [card_neg_trefoil, card_pos_trefoil]
    norm_num
  have hT : ∀ C : homology (ZMod 4) trefoil trefoilOrientation (2 + (1 : ℕ)) 7,
      (2 : ZMod 4) • C = 0 := by
    obtain ⟨θ⟩ := bracketHomology_trefoil_3_4 (ZMod 4)
    refine fun C => ((homologyEquiv (ZMod 4) trefoil trefoilOrientation (2 + (1 : ℕ)) 7 3 4
      (by rw [card_neg_trefoil]; norm_num) hj).trans θ).injective ?_
    generalize (homologyEquiv (ZMod 4) trefoil trefoilOrientation (2 + (1 : ℕ)) 7 3 4
      _ hj).trans θ = η
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (η C)
    rw [map_smul, map_zero, ← hr, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hs : Function.Surjective (steenrodSquare 1 R he 2) := fun x => by
    have := subsingleton_homology_trefoil_four 7
    exact exists_steenrodSquare_one_eq hΦ (by rw [card_neg_trefoil]; norm_num) hT x
      (Subsingleton.elim _ _)
  obtain ⟨a⟩ := bracketHomology_trefoil_2_4_zmod
  obtain ⟨b⟩ := bracketHomology_trefoil_3_4 (ZMod 2)
  have a' := (homologyEquiv (ZMod 2) trefoil trefoilOrientation 2 7 2 4
    (by rw [card_neg_trefoil]; norm_num) hj).trans a
  have b' := ((homologyEquiv (ZMod 2) trefoil trefoilOrientation (2 + (1 : ℕ)) 7 3 4
    (by rw [card_neg_trefoil]; norm_num) hj).trans b).trans
      (Submodule.quotEquivOfEqBot _ (Ideal.span_singleton_eq_bot.2 (by decide)))
  have := Module.Finite.equiv a'.symm
  have := Module.Finite.equiv b'.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (a'.trans b'.symm).finrank_eq).2 hs, hs⟩

/-- **Value: a square that is not zero.** The diagram of the right-handed trefoil has cells in the
quantum grading `7`, and with them the square `Sq¹ : Kh^{2,7} → Kh^{3,7}` is not zero. -/
theorem exists_steenrodSquare_one_trefoil_ne_zero :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube trefoil.numCrossings)) FiniteSet.{0})
      (k : ℕ) (R : SpatialRefinement F k) (e : _)
      (he : IsGeneratorMatching trefoil trefoilOrientation {7} F e),
      steenrodSquare 1 R he 2 ≠ 0 := by
  obtain ⟨X, hX, -⟩ := SpectrumSanity.exists_isSpectrum_of_isPlanar trefoil_isPlanar
    trefoilOrientation {7} 3 le_rfl
  obtain ⟨F, k, R, e, Φ, -, hΦ⟩ := exists_isCellularIdentification hX
  obtain ⟨⟨a⟩, -⟩ := homology_trefoil_zmod_two
  refine ⟨F, k, R, e, hΦ.1, fun h => ?_⟩
  have h1 := (bijective_steenrodSquare_one_trefoil R hΦ.1).1 (a₁ := a.symm 1) (a₂ := 0)
    (by simp [h])
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h1)

end Trefoil

end SteenrodSquareSanity

end KhovanovB
