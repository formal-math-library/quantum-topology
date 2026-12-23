/-
Knots that no Vassiliev invariant separates have the same coloured Jones polynomials.
-/
import Canon.JonesUnknot.Colored.Proofs.Fibred
import Canon.JonesUnknot.Colored.Proofs.SemiAdequate
import Canon.Knot.FiniteType.Separation.Statements
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.Knot.VassilievSphere
import Canon.Lemmas.MelvinMorton.FiniteType
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.Vassiliev.SingularAlexander
import Canon.Lemmas.Vassiliev.SingularCriterion

/-!
# Vassiliev invariants and the coloured Jones polynomials of knots in the sphere

The coefficients of the coloured Jones polynomials at `T = e ^ h` are Vassiliev invariants, and
the expansion determines the polynomial.  So the hypothesis of Vassiliev's conjecture for the
unknot gives the hypothesis of the conjecture that the coloured Jones polynomials detect the
unknot.  The first conjecture follows from the second, knot by knot, and it holds for the fibred
knots and for the knots with a semi-adequate diagram.  These are partial results, not a proof of
the conjecture.
-/

open scoped Manifold
open Metric

namespace FurtherProofs

open Braid Knot Diagram LinkPoly LaurentPolynomial

/-! ### Alternating sums of coloured Jones polynomials -/

section Marked

open ColoredJones

variable {m k : ℕ}

/-- A marked word contributes, letter by letter, a matrix whose entries vanish at `T = 1` to the
order of the number of its marks. -/
theorem crossedValue_framedLetter_mem (N : ℕ) (w : MarkedWord m k) (b a : Fin m → Fin N) :
    MarkedWord.crossedValue (fun i s => framedLetter N m (i, s)) (fun _ => AddMonoidHom.id _) 1 w
        b a ∈
      RingHom.ker (eval₂ (RingHom.id ℤ) 1 : ℤ[T;T⁻¹] →+* ℤ) ^ (MarkedWord.marks w).length := by
  induction w generalizing b a with
  | nil => simp
  | cons l w ih =>
    rcases l with ⟨i, s | j⟩
    · rw [MarkedWord.marks_cons_inl]
      show (_ * _ : Matrix _ _ _) b a ∈ _
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun y _ => Ideal.mul_mem_left _ _ (ih y a)
    · rw [MarkedWord.marks_cons_inr, List.length_cons, pow_succ']
      show (_ * _ : Matrix _ _ _) b a ∈ _
      rw [Matrix.mul_apply]
      refine Ideal.sum_mem _ fun y _ => Ideal.mul_mem_mul ?_ (ih y a)
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, eval₂_one_framedLetter, sub_self]

/-- The alternating sum of the coloured Jones polynomials over the resolutions of a word with `k`
marks lies in the `k`-th power of the ideal of Laurent polynomials that vanish at `T = 1`. -/
theorem altSum_unnormalized_mem (N : ℕ) {w : MarkedWord m k} (hw : w.IsMarked) :
    w.altSum (unnormalized N m) ∈
      RingHom.ker (eval₂ (RingHom.id ℤ) 1 : ℤ[T;T⁻¹] →+* ℤ) ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : k = 0 := by
      by_contra h
      obtain ⟨l, -⟩ := hw ⟨0, Nat.pos_of_ne_zero h⟩
      exact (w.get l).1.elim0
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hprod := hw.altSum_eq_crossedValue (f := fun u => (u.map (framedLetter N m)).prod)
    (c := fun i s => framedLetter N m (i, s)) (T := fun _ => AddMonoidHom.id _)
    fun i b u => by rw [List.map_cons, List.prod_cons]; rfl
  have hmem := fun b a => crossedValue_framedLetter_mem N w b a
  rw [hw.length_marks] at hmem
  let φ : Matrix (Fin m → Fin N) (Fin m → Fin N) ℤ[T;T⁻¹] →+ ℤ[T;T⁻¹] :=
    { toFun := fun A => QuantumGroup.qInt v N * ∑ a : Fin m → Fin N,
        if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
          A a a * T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0
      map_zero' := by simp
      map_add' := fun A B => by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [Matrix.add_apply, add_mul]
        · rw [add_zero] }
  have hφ : unnormalized N m = fun u => φ ((u.map (framedLetter N m)).prod) := funext fun u => by
    rw [unnormalized_of_ne_zero N hm.ne', normalized_eq_brokenTrace N hm.ne',
      brokenTrace_eq_sum_framed]
    rfl
  rw [hφ, MarkedWord.altSum_map, hprod]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun a _ => ?_)
  split_ifs
  · exact Ideal.mul_mem_right _ _ (hmem a a)
  · exact Ideal.zero_mem _

end Marked

/-! ### The coefficients are Vassiliev invariants -/

/-- Each coefficient of the expansion of a coloured Jones polynomial at `T = e ^ h` is a Vassiliev
invariant of the knots of the sphere. -/
theorem exists_isVassilievOfOrderLE_coeff_coloredJones (N n : ℕ) :
    ∃ v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ,
      Link.IsVassilievOfOrderLE n v ∧
        ∀ K (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          v K = PowerSeries.coeff n (expExpansion 1 (coloredJones P o N)) := by
  choose P o hP using fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
    PD.exists_isDiagramOfSphere_link K
  have hv : ∀ K K' (Q : PD) (q : Q.Orientation), K.IsotopicB K' → Q.IsDiagramOfSphere q K' →
      coloredJones (P K) (o K) N = coloredJones Q q N := fun K K' Q q h hQ =>
    coloredJones_eq_of_isDiagramOfSphere h (hP K) hQ N
  refine ⟨fun K => PowerSeries.coeff n (expExpansion 1 (coloredJones (P K) (o K) N)), ?_,
    fun K Q q hQ => congrArg (fun p => PowerSeries.coeff n (expExpansion 1 p))
      (hv K K Q q (Link.IsotopicB.refl K) hQ)⟩
  refine Link.isVassilievOfOrderLE_of_comp_toSphere
    (fun K K' h => by rw [hv K K' _ _ h (hP K')]) ?_
  refine Link.isVassilievOfOrderLE_of_exists_isPositiveResolution n _
    (fun L L' h => by rw [hv _ _ _ _ h.toSphere (hP L'.toSphere)]) fun k K hk => ?_
  obtain ⟨T, m, w, hT, hw, hcl⟩ := Vassiliev.exists_markedWord_isPositiveResolution_of_knot K
  refine ⟨T, hT, ?_⟩
  have hval : ∀ ε, coloredJones (P (T ε).toSphere) (o (T ε).toSphere) N =
      invert (ColoredJones.unnormalized N m (w.resolve ε)) := fun ε =>
    ConjectureProofs.JonesUnknot.coloredJones_eq_invert_unnormalized
      (Link.IsotopicB.refl _) (hcl ε) (hP _) N
  simp only [hval, expExpansion_invert_eq]
  have h := MarkedWord.altSum_map ((PowerSeries.coeff (R := ℚ) n).toAddMonoidHom.comp
    (expExpansion (-1)).toAddMonoidHom) (ColoredJones.unnormalized N m) w
  exact h.trans (ColoredJones.coeff_expExpansion_eq_zero_of_mem_ker_pow (-1)
    (altSum_unnormalized_mem N hw) hk)

/-! ### Consequences -/

variable {K K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P P₁ P₂ : PD} {o : P.Orientation} {o₁ : P₁.Orientation} {o₂ : P₂.Orientation}

/-- Knots that no rational Vassiliev invariant separates have the same coloured Jones polynomials,
in every colour. -/
theorem coloredJones_eq_of_forall_isVassilievOfOrderLE
    (h : ∀ (d : ℕ) (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ),
      Link.IsVassilievOfOrderLE d v → v K₁ = v K₂)
    (h₁ : P₁.IsDiagramOfSphere o₁ K₁) (h₂ : P₂.IsDiagramOfSphere o₂ K₂) (N : ℕ) :
    coloredJones P₁ o₁ N = coloredJones P₂ o₂ N := by
  refine expExpansion_injective (c := 1) one_ne_zero (PowerSeries.ext fun n => ?_)
  obtain ⟨v, hv, hval⟩ := exists_isVassilievOfOrderLE_coeff_coloredJones N n
  rw [← hval K₁ P₁ o₁ h₁, ← hval K₂ P₂ o₂ h₂]
  exact h n v hv

/-- **From the coloured Jones polynomials to Vassiliev invariants.**  If the coloured Jones
polynomials tell the knot `K` from the unknot, as the last clause of
`JonesUnknot.isotopic_unknot_iff_coloredJones_eq` asserts for every knot, then so do the Vassiliev
invariants. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE_of_coloredJones
    (hK : (∀ N : ℕ, 1 ≤ N → ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N) → K.IsotopicB unknot.toSphere)
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere) :
    K.IsotopicB unknot.toSphere := by
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOfSphere_link K
  obtain ⟨P', o', hP'⟩ := PD.exists_isDiagramOfSphere_link unknot.toSphere
  exact hK fun N _ => ⟨P, o, P', o', hP, hP',
    coloredJones_eq_of_forall_isVassilievOfOrderLE (fun d v => h ℚ d v) hP hP' N⟩

/-- Vassiliev's conjecture for the unknot holds for the knots with a semi-adequate diagram, one
that is `A`-adequate or `B`-adequate. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE_of_isAAdequate_or_isBAdequate
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere)
    (hP : P.IsDiagramOfSphere o K) (ha : P.IsAAdequate ∨ P.IsBAdequate) :
    K.IsotopicB unknot.toSphere :=
  isotopic_unknot_of_forall_isVassilievOfOrderLE_of_coloredJones
    (fun hJ => isotopic_unknot_of_coloredJones_eq_of_isAAdequate_or_isBAdequate hJ hP ha) h

/-- Vassiliev's conjecture for the unknot holds for the fibred knots. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE_of_isFibred
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere)
    (hK : IsFibred K) : K.IsotopicB unknot.toSphere :=
  isotopic_unknot_of_forall_isVassilievOfOrderLE_of_coloredJones
    (fun hJ => isotopic_unknot_of_coloredJones_eq_of_isFibred hJ hK) h

end FurtherProofs
