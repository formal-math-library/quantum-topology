import Canon.Lemmas.ConformalNet.Decomposition
import Canon.Lemmas.ConformalNet.FiniteSummands

/-!
# Irreducible nets have no non-trivial decompositions

The projections of a direct sum of nets are central elements, and the centre of a factor consists of
scalars.  So all summands of an irreducible net but one are zero.  For a conformal net one of whose
algebras has finite-dimensional centre the converse holds: it is irreducible if in every
decomposition into two nets one of them is zero.

## Main results

* `ConformalNet.Net.IsIrreducible.subsingleton_or_of_isDirectSum`: of two summands of an irreducible
  net one is zero.
* `ConformalNet.Net.IsConformal.isIrreducible_iff_forall_isDirectSum`: a net is irreducible if and
  only if it has no non-trivial decomposition.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

/-- A net whose algebra on one interval is zero is zero. -/
theorem subsingleton_elements (A : Net) {I : Interval} (h : Subsingleton (A.alg I).Elements)
    (J : Interval) : Subsingleton (A.alg J).Elements := by
  have h1 : (1 : (A.alg J).Elements) = 0 := by
    rw [← A.map_one (Interval.affine I J), Subsingleton.elim (1 : (A.alg I).Elements) 0, map_zero]
  exact subsingleton_of_zero_eq_one h1.symm

/-- **Of two summands of an irreducible net one is zero.** -/
theorem IsIrreducible.subsingleton_or_of_isDirectSum {C : Net} (hC : C.IsIrreducible) {n : ℕ}
    {A : Fin n → Net} (h : C.IsDirectSum A) {i j : Fin n} (hij : i ≠ j) :
    (∀ I, Subsingleton ((A i).alg I).Elements) ∨ ∀ I, Subsingleton ((A j).alg I).Elements := by
  classical
  obtain ⟨π, -, hb⟩ := h
  let I : Interval := ⟨0, 1, one_pos⟩
  obtain ⟨x, hx⟩ := (hb I).2 (Pi.single i 1)
  have hx' (k) : π k I x = (Pi.single i 1 : ∀ k, ((A k).alg I).Elements) k := congrFun hx k
  have hc : ∀ y, Commute x y := fun y => (hb I).1 <| funext fun k => by
    show π k I (x * y) = π k I (y * x)
    rw [_root_.map_mul, _root_.map_mul, hx']
    obtain rfl | hk := eq_or_ne k i
    · rw [Pi.single_eq_same, one_mul, mul_one]
    · rw [Pi.single_eq_of_ne hk, zero_mul, mul_zero]
  obtain ⟨c, hc'⟩ := (Set.ext_iff.1 (hC I).inter_commutant _).1
    ((mem_centreAlgebra _).1 (C.mem_centreAlgebra_of_commute hc))
  have hxc : x = c • 1 := Subtype.ext (hc'.symm.trans (Algebra.algebraMap_eq_smul_one c))
  have hi : (1 : ((A i).alg I).Elements) = c • 1 := by
    have := hx' i
    rw [Pi.single_eq_same, hxc, map_smul, _root_.map_one] at this
    exact this.symm
  have hj : c • (1 : ((A j).alg I).Elements) = 0 := by
    have := hx' j
    rwa [Pi.single_eq_of_ne hij.symm, hxc, map_smul, _root_.map_one] at this
  obtain rfl | h0 := eq_or_ne c 0
  · exact Or.inl ((A i).subsingleton_elements
      (subsingleton_of_zero_eq_one (hi.trans (zero_smul _ _)).symm))
  · exact Or.inr ((A j).subsingleton_elements
      (subsingleton_of_zero_eq_one ((smul_eq_zero.1 hj).resolve_left h0).symm))

/-- The rest of a family of central projections. -/
def CentralFamily.compl {A : Net} (P : CentralFamily A) : CentralFamily A where
  proj I := 1 - P.proj I
  commute I x := (Commute.one_left x).sub_left (P.commute I x)
  isStarProjection I := (P.isStarProjection I).one_sub
  map_proj f := by rw [map_sub, A.map_one, P.map_proj]

/-- A family of central projections whose summand is zero is zero. -/
theorem CentralFamily.proj_eq_zero {A : Net} (P : CentralFamily A) {I : Interval}
    (h : Subsingleton (P.summand.alg I).Elements) : P.proj I = 0 := by
  have h1 : P.extend I (P.projection I (P.proj I)) = P.extend I 0 := congrArg _ (h.elim _ _)
  rwa [P.extend_projection, (P.isStarProjection I).isIdempotentElem.eq, map_zero] at h1

/-- **A conformal net is irreducible if and only if it has no non-trivial decomposition**: in every
decomposition into two nets one of them is zero.  One of its algebras is to have finite-dimensional
centre. -/
theorem IsConformal.isIrreducible_iff_forall_isDirectSum {A : Net} (hA : A.IsConformal)
    (I₀ : Interval) [FiniteDimensional ℂ (centreAlgebra (A.alg I₀).alg).toStarSubalgebra] :
    A.IsIrreducible ↔ ∀ B : Fin 2 → Net, A.IsDirectSum B →
      ∃ i, ∀ I, Subsingleton ((B i).alg I).Elements := by
  refine ⟨fun h B hB => ?_, fun h => ?_⟩
  · obtain h | h := h.subsingleton_or_of_isDirectSum hB zero_ne_one
    exacts [⟨0, h⟩, ⟨1, h⟩]
  obtain ⟨n, P, hP, hP0, -, hone⟩ := hA.exists_centralFamily I₀
  obtain - | n := n
  · refine fun I => ⟨Set.ext fun z => ?_⟩
    have h1 : (1 : (A.alg I).space →L[ℂ] (A.alg I).space) = 0 := congrArg Subtype.val (hone I).symm
    have hz : z = algebraMap ℂ _ 0 := by rw [map_zero, ← mul_one z, h1, mul_zero]
    refine ⟨fun _ => ⟨0, hz.symm⟩, fun _ => ?_⟩
    rw [hz, map_zero]
    exact ⟨zero_mem (A.alg I).alg, zero_mem (A.alg I).alg.commutant⟩
  have hd : A.IsDirectSum fun i => (![P 0, (P 0).compl] i).summand := by
    refine A.isDirectSum_summand _ (fun i j hij I => ?_) fun I => ?_
    · have h0 := (P 0).isStarProjection I |>.isIdempotentElem.eq
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · show (P 0).proj I * (1 - (P 0).proj I) = 0
        rw [mul_sub, mul_one, h0, sub_self]
      · show (1 - (P 0).proj I) * (P 0).proj I = 0
        rw [sub_mul, one_mul, h0, sub_self]
    · rw [Fin.sum_univ_two]
      exact add_sub_cancel _ _
  obtain ⟨i, hi⟩ := h _ hd
  fin_cases i
  · exact absurd ((P 0).proj_eq_zero (hi I₀)) (hP0 0 I₀)
  have h1 (I) : (P 0).proj I = 1 := (sub_eq_zero.1 ((P 0).compl.proj_eq_zero (hi I))).symm
  refine isIrreducible_of_bijective (fun I => (P 0).projection I)
    (fun I => ⟨fun x y hxy => ?_, (P 0).projection_surjective I⟩) (hP 0)
  have h2 := ((P 0).extend_projection x).symm.trans
    ((congrArg ((P 0).extend I) hxy).trans ((P 0).extend_projection y))
  rwa [h1, mul_one, mul_one] at h2

end Net

end ConformalNet
