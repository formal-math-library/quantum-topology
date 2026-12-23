import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.QuasiCompactDiagonal
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane

/-!
# The plane with doubled origin is not `1`-Artin

The two copies of the plane in the plane with doubled origin meet in the complement of the origin,
the locus where one of the two coordinates is invertible.  So the diagonal is quasi-compact but not
affine, and the plane with doubled origin is a `2`-Artin stack that is not `1`-Artin.

## Main results

* `ComplementaryLemmas.DerivedArtin.isArtin_two_doubledPrestack`,
  `ComplementaryLemmas.DerivedArtin.hasAffineDiagonal_doubledPrestack`: affine schemes with a closed part
  doubled.
* `ComplementaryLemmas.DerivedArtin.not_isArtin_one_doubledPlane`: the plane with doubled origin.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ComplementaryLemmas.DerivedScheme FurtherNotions AlgebraicGeometry

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U : (Spec (CommRingCat.of k)).Opens}

/-- Let a closed part of an affine scheme be doubled that is defined by finitely many equations.  If
the resulting scheme is `1`-Artin, then its diagonal is affine. -/
theorem hasAffineDiagonal_doubledPrestack {κ : Type u} [Finite κ] [Nonempty κ] {x : κ → k}
    (hU : ∀ p : PrimeSpectrum k, p ∈ U ↔ ∃ t, x t ∉ p.asIdeal) (h : IsArtin 1 (doubledPrestack U)) :
    HasAffineDiagonal (doubledPrestack U).proj := by
  classical
  let P : ULift.{u} (Fin 2) → Set ((doubledPrestack U).points _⦋0⦌) := fun i =>
    ![elementsIn fun R ↦ {sectionPoint (firstCopy U) R},
      elementsIn fun R ↦ {sectionPoint (secondCopy U) R}] i.down
  refine h.hasAffineDiagonal (exists_isJointlySurjective_baseChange_diagonal (κ := κ) (P := P)
    (r := fun i j t w => if i = j then 1 else algebraMap k _ (x t)) ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro ⟨i⟩
    fin_cases i
    exacts [isZariskiOpen_elementsIn (exists_opens_sectionPoint (firstCopy U)),
      isZariskiOpen_elementsIn (exists_opens_sectionPoint (secondCopy U))]
  · rintro ⟨i⟩
    fin_cases i
    exacts [isAffineSubprestack_elementsIn (map_sectionPoint (firstCopy U)),
      isAffineSubprestack_elementsIn (map_sectionPoint (secondCopy U))]
  · intro w hw
    let := hw.toField
    exact (eq_sectionPoint_or U (elementAt w)).elim (fun h => ⟨⟨0⟩, h⟩) fun h => ⟨⟨1⟩, h⟩
  · intro i j t v w e
    dsimp only
    split_ifs
    exacts [map_one _, AlgHom.commutes _ _]
  · rintro ⟨i⟩ ⟨j⟩ t w hw hr
    by_cases hij : i = j
    · exact hij ▸ hw
    · have h := sectionPoint_copies_eq_of_isUnit U (x := x t) (fun p hp => (hU p).2 ⟨t, hp⟩) _
        (by rwa [if_neg fun h => hij (ULift.up.inj h)] at hr)
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hw.trans h.symm, hw.trans h, (hij rfl).elim]
  · rintro ⟨i⟩ ⟨j⟩ w hw hi hj
    by_cases hij : i = j
    · exact ⟨Classical.arbitrary κ, by rw [if_pos (congrArg _ hij)]; exact isUnit_one⟩
    · let R := pointRing (animatedAlgebras.piZero k) (doubledPrestack U).proj w
      have h : sectionPoint (firstCopy U) R = sectionPoint (secondCopy U) R := by
        fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, hi.symm.trans hj, hj.symm.trans hi, (hij rfl).elim]
      let := hw.toField
      obtain ⟨t, ht⟩ := (hU _).1 ((sectionPoint_copies_iff U R).1 h ⊥)
      refine ⟨t, ?_⟩
      rw [if_neg fun h => hij (ULift.up.inj h)]
      exact isUnit_iff_ne_zero.2 ht

/-- **Affine schemes with a closed part doubled are `2`-Artin.** -/
theorem isArtin_two_doubledPrestack (U : (Spec (CommRingCat.of k)).Opens) :
    IsArtin 2 (doubledPrestack U) := by
  have hY := (isHigherArtinStack_doubledPrestack U).1
  obtain ⟨n, P, hP, hcov⟩ := hasFiniteAffineOpenCover_doubledPrestack U
  exact isArtin_of_isArtinOfLevel 2 hY (isArtinOfLevel_two_of_affineOpens hY
    (P := fun i : ULift.{u + 1} (Fin n) => P i.down) (fun i => (hP i.down).1)
    (fun i => (hP i.down).2) fun x hx => ⟨⟨_⟩, (hcov x hx).choose_spec⟩)

/-- **The plane with doubled origin is not `1`-Artin.** -/
theorem not_isArtin_one_doubledPlane : ¬ IsArtin 1 (doubledPrestack awayFromOrigin) := fun h =>
  not_hasAffineDiagonal_doubledPlane (hasAffineDiagonal_doubledPrestack (x := MvPolynomial.X)
    (fun p => ⟨fun hp => hp.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩, fun ⟨t, ht⟩ => by
      fin_cases t
      exacts [Or.inl ht, Or.inr ht]⟩) h)

end ComplementaryLemmas.DerivedArtin
