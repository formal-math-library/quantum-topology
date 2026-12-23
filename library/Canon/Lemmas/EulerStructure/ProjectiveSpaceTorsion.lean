/-
The torsion of real projective three-space.
-/
import Canon.Lemmas.CWComplex.InvolutionCovering
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.EulerStructure.TorsionHomology
import Canon.Lemmas.HomologyOrientation.Positive
import Canon.Lemmas.Manifold3.ProjectiveCells
import Canon.Lemmas.Manifold3.SphereCover

/-!
# The torsion of real projective three-space

Real projective three-space is the orbit space `Manifold3.SphereQuotient Quaternion.signSubgroup`
of the unit quaternions under `{1, -1}`.  Its first homology has order two, its maximal abelian
covering is the three-sphere, and for a non-trivial character of the first homology every value of
the torsion of an Euler structure, for every finite CW structure, is `± 1 / 4`: the value
`1 / ((a - 1) (a - 1))` of Franz and Reidemeister for `a = -1`.

## Main results

* `Manifold3.natCard_homology_one_projectiveSpace`: the first homology has order two.
* `Manifold3.nonempty_homeomorph_sphere_of_isMaximalAbelianCovering`: the maximal abelian covering
  is the three-sphere.
* `Manifold3.exists_monoidHom_projectiveSpace`: a non-trivial character.
* `Manifold3.exists_isEulerTorsion_projectiveSpace`: a finite CW structure with a torsion.
* `Manifold3.eq_quarter_or_neg_of_isEulerTorsion_projectiveSpace`: the torsion.
-/

open AlgebraicTopology CategoryTheory Metric
open scoped Quaternion Manifold

namespace Manifold3

/-- The first integral homology of real projective three-space has two elements. -/
theorem natCard_homology_one_projectiveSpace :
    Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) = 2 := by
  set P : SphereQuotient Quaternion.signSubgroup := SphereQuotient.mk _ 1
  have e := Hurewicz.hurewiczAddEquiv (X := SphereQuotient Quaternion.signSubgroup)
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv P
  obtain ⟨e₁⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.signSubgroup P
  have hcard : Nat.card (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) = 2 :=
    (Nat.card_congr e₁.toEquiv).trans Quaternion.card_signSubgroup
  have hcyc : IsCyclic (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) :=
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    isCyclic_of_prime_card hcard
  have hbot : commutator (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) = ⊥ :=
    letI := IsCyclic.commGroup (α := FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)
    commutator_eq_bot _
  rw [← Nat.card_congr e.toEquiv]
  refine Eq.trans ?_ hcard
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hbot).trans
    QuotientGroup.quotientBot).toEquiv

variable {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (SphereQuotient Quaternion.signSubgroup))) E]
  {p : C(E, SphereQuotient Quaternion.signSubgroup)}

/-- The maximal abelian covering of real projective three-space is the three-sphere. -/
theorem nonempty_homeomorph_sphere_of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p) :
    Nonempty (E ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := Quaternion.fact_finrank_eq_three_add_one
  have := Quaternion.simplyConnectedSpace_sphere
  have : LocallyPathConnectedSpace (sphere (0 : ℍ[ℝ]) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨Φ⟩ := hp.nonempty_homeomorph_of_commute
    ⟨SphereQuotient.mk Quaternion.signSubgroup, SphereQuotient.continuous_mk _⟩
    (SphereQuotient.isCoveringMap_mk _) fun P a b => by
      obtain ⟨e₁⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.signSubgroup P
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcyc : IsCyclic (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) :=
        isCyclic_of_prime_card ((Nat.card_congr e₁.toEquiv).trans Quaternion.card_signSubgroup)
      letI := IsCyclic.commGroup (α := FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)
      exact mul_comm a b
  exact ⟨Φ.symm.trans Quaternion.unitSphereHomeomorph⟩

/-- Real projective three-space has a non-trivial character of its first homology: it sends the
non-zero class to `-1`. -/
theorem exists_monoidHom_projectiveSpace :
    ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℂˣ,
      ∃ g, φ g = -1 := by
  classical
  obtain ⟨γ, hγ, hγu⟩ := (Nat.card_eq_two_iff' (1 : Multiplicative
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (SphereQuotient Quaternion.signSubgroup))))).1
    ((Nat.card_congr Multiplicative.toAdd).trans natCard_homology_one_projectiveSpace)
  have hk : ∀ k, k = 1 ∨ k = γ := fun k => or_iff_not_imp_left.2 (hγu k)
  refine ⟨MonoidHom.mk' (fun k => if k = 1 then 1 else -1) fun a b => ?_, γ, if_neg hγ⟩
  have hsq : γ * γ = 1 := (hk (γ * γ)).resolve_right fun h =>
    hγ (mul_right_cancel (h.trans (one_mul γ).symm))
  rcases hk a with rfl | rfl <;> rcases hk b with rfl | rfl <;> simp [hγ, hsq]

/-- **The torsion of real projective three-space.**  For every finite CW structure, every Euler
structure, every homology orientation and every non-trivial character `φ` of the first homology,
a value of Turaev's torsion twisted by `φ` is `1 / 4` or `-1 / 4`. -/
theorem eq_quarter_or_neg_of_isEulerTorsion_projectiveSpace
    [Topology.CWComplex (Set.univ : Set (SphereQuotient Quaternion.signSubgroup))]
    [Topology.RelCWComplex.Finite (Set.univ : Set (SphereQuotient Quaternion.signSubgroup))]
    {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℂˣ}
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))} (hg : φ g ≠ 1)
    {e : Topology.CWComplex.EulerStructure (SphereQuotient Quaternion.signSubgroup)}
    {ω : HomologyOrientation (SphereQuotient Quaternion.signSubgroup)} {t : ℂ}
    (h : Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω t) :
    t = 1 / 4 ∨ t = -(1 / 4) := by
  classical
  obtain ⟨E, _, _, p, hp, -⟩ := id h
  have hcard := (Nat.card_congr Multiplicative.toAdd).trans natCard_homology_one_projectiveSpace
  obtain ⟨γ, hγ, hγu⟩ := (Nat.card_eq_two_iff' (1 : Multiplicative
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (SphereQuotient Quaternion.signSubgroup))))).1 hcard
  have hk : ∀ k, k = 1 ∨ k = γ := fun k => or_iff_not_imp_left.2 (hγu k)
  obtain rfl : g = γ := (hk g).resolve_left fun h1 => hg (by rw [h1, map_one])
  have hsq : g * g = 1 := (hk (g * g)).resolve_right fun h1 =>
    hγ (mul_right_cancel (h1.trans (one_mul g).symm))
  have hφg : (φ g : ℂ) = -1 := by
    have h2 : (φ g : ℂ) * φ g = 1 := by rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    exact (mul_self_eq_one_iff.1 h2).resolve_left fun h1 => hg (Units.ext h1)
  let χ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℤ :=
    { toFun := fun k => if k = 1 then 1 else -1
      map_one' := if_pos rfl
      map_mul' := fun a b => by
        rcases hk a with rfl | rfl <;> rcases hk b with rfl | rfl <;> simp [hγ, hsq] }
  let ψ := (MonoidAlgebra.lift ℤ ℤ _ χ).toRingHom
  have hψ : ∀ k, k ≠ 1 → ψ (MonoidAlgebra.of ℤ _ k) = -1 := fun k hk' => by
    show MonoidAlgebra.lift ℤ ℤ _ χ (MonoidAlgebra.of ℤ _ k) = -1
    rw [MonoidAlgebra.lift_of]
    exact if_neg hk'
  have hcomp : (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom =
      (Int.castRingHom ℂ).comp ψ := by
    refine MonoidAlgebra.ringHom_ext (fun r => by simp [ψ]) fun k => ?_
    show MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ) (MonoidAlgebra.of ℤ _ k) =
      (MonoidAlgebra.lift ℤ ℤ _ χ (MonoidAlgebra.of ℤ _ k) : ℂ)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    rcases hk k with h1 | h1 <;> rw [h1]
    · simp
    · show (φ g : ℂ) = ((if g = 1 then (1 : ℤ) else -1 : ℤ) : ℂ)
      rw [hφg, if_neg hγ]
      simp
  rw [hcomp] at h
  obtain ⟨s, t₀, ht₀, rfl⟩ :=
    ((Topology.CWComplex.IsEulerTorsion.iff_ofCovering hp _ e ω t).1 h).exists_isReidemeisterTorsion
  obtain ⟨u, rfl⟩ := ht₀.exists_unit_eq_inv_four
    (nonempty_homeomorph_sphere_of_isMaximalAbelianCovering hp) hcard
    (fun r => ⟨r, Int.cast_id⟩) hψ (by norm_num)
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
    norm_num

open Topology Topology.CWComplex in
/-- **Real projective three-space has a torsion.**  It has a finite CW structure with Euler
structures and homology orientations, and for each of them and each ring homomorphism to a field
one value of the torsion. -/
theorem exists_isEulerTorsion_projectiveSpace
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℂˣ) :
    ∃ (_ : CWComplex (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))
      (_ : CWComplex.Finite (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))
      (e : EulerStructure (SphereQuotient Quaternion.signSubgroup))
      (ω : HomologyOrientation (SphereQuotient Quaternion.signSubgroup)) (t : ℂ),
      IsEulerTorsion (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω t := by
  classical
  obtain ⟨cw, fin, hcell⟩ := exists_finite_cwComplex_projectiveSpace
  have E : ∀ k, cell (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)) k ≃ PLift (k < 4) :=
    fun k => (hcell k).some
  have hsum : signedCellSum (fun _ : Σ n, cell
      (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)) n => (1 : ℤ)) = 0 := by
    let e₀ : (Σ n, cell (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)) n) ≃ Fin 4 :=
      (Equiv.sigmaCongrRight E).trans
        { toFun := fun x => ⟨x.1, x.2.down⟩
          invFun := fun i => ⟨i, ⟨i.2⟩⟩
          left_inv := fun ⟨_, ⟨_⟩⟩ => rfl
          right_inv := fun _ => rfl }
    rw [signedCellSum, ← finsum_comp_equiv e₀.symm, finsum_eq_sum_of_fintype, Fin.sum_univ_four]
    show ((-1 : ℤ) ^ 0 • (1 : ℤ)) + (-1 : ℤ) ^ 1 • (1 : ℤ) + (-1 : ℤ) ^ 2 • (1 : ℤ) +
      (-1 : ℤ) ^ 3 • (1 : ℤ) = 0
    norm_num
  obtain ⟨e⟩ := nonempty_eulerStructure_iff.2 hsum
  have hfin : ∀ k, Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) :=
    fun k => by
      have : Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
            (TopCat.of (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))) :=
        finite_homology ℝ (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)) k
      exact Module.Finite.equiv (singularHomologyLinearEquivOfHomeomorph
        (ModuleCat.of ℝ (ULift.{0} ℝ)) k (Homeomorph.Set.univ _))
  obtain ⟨ω, -⟩ := HomologyOrientation.exists_isPositive
    (X := SphereQuotient Quaternion.signSubgroup) (fun k => Module.finBasis ℝ _)
    ((Set.finite_lt_nat 4).subset fun k hk => by
      by_contra hk4
      have hk4' : 4 ≤ k := Nat.le_of_not_lt hk4
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
            (TopCat.of (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))) :=
        subsingleton_homology_of_isEmpty_cell ℝ
          (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)) k fun j hj =>
            ⟨fun i => absurd (E j i).down (by omega)⟩
      have hs : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
            (TopCat.of (SphereQuotient Quaternion.signSubgroup))) :=
        (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℝ (ULift.{0} ℝ)) k
          (Homeomorph.Set.univ _)).symm.injective.subsingleton
      exact hk Module.finrank_zero_of_subsingleton)
  obtain ⟨t, ht, -⟩ := IsEulerTorsion.existsUnique
    (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω
  exact ⟨cw, fin, e, ω, t, ht⟩

end Manifold3
