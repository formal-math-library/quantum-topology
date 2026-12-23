/-
Invariance, finiteness and Euler characteristic of coloured Khovanov homology.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CapSlideCurl
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlModel
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlUnit
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.JonesLimit
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PlainCable
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TwistTower
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CableBlackboard
import Canon.Lemmas.Diagram.CableFamilyDarts
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.HomologyEuler

/-!
# Coloured Khovanov homology from high stacks of curls

In a fixed bidegree projectors give the homology of high stacks of cabled curls, and this is the
Khovanov homology of the cable of a diagram with many negative twists.  So the homology is an
invariant of the framed link, finite in the sense of the theorem, and its Euler characteristic is
the limit of the Jones polynomials of the cables, which is the Kauffman–Lins evaluation.

## Main results

* `Diagram.PD.nonempty_colouredHomology_linearEquiv`: the invariance.
* `Diagram.PD.finite_colouredHomology`, `Diagram.PD.finite_nontrivial_colouredHomology`,
  `Diagram.PD.bddAbove_nontrivial_colouredHomology`: the finiteness.
* `Diagram.PD.exists_eulerChar_colouredHomology_projector`: the Euler characteristic.
* `Diagram.PD.nonempty_boxedHomology_iso`: homotopy equivalent boxes give the same homology.
-/

open CategoryTheory BarNatan

noncomputable section

namespace KhovanovB

open LaurentPolynomial in
/-- A coefficient of the unnormalized Jones polynomial is the Euler characteristic of Khovanov
homology in its degree. -/
theorem coeff_unnormalizedJones_eq_finsum (F : Type*) [Field F] (D : Diagram.PD)
    (o : D.Orientation) (q : ℤ) :
    (LinkPoly.unnormalizedJones D o).coeff q =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank F (homology F D o i q) := by
  rw [← finsum_negOnePow_finrank_homology_eq_unnormalizedJones F D.isPlanar o]
  have hfin : ((Function.support fun p : ℤ × ℤ =>
      ((p.1.negOnePow : ℤ) * (Module.finrank F (homology F D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]))).Finite :=
    (finite_support_finrank_homology F o).subset fun p hp h0 => hp (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp), AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [← finsum_eq_sum_of_support_subset
      (f := fun p : ℤ × ℤ => (((p.1.negOnePow : ℤ) *
        (Module.finrank F (homology F D o p.1 p.2) : ℤ)) • (T p.2 : ℤ[T;T⁻¹])).coeff q)
      (by
        refine fun p hp => ?_
        simp only [Set.Finite.coe_toFinset, Function.mem_support]
        intro h0
        exact hp (by simp [h0]))]
  rw [finsum_curry _ (hfin.subset fun p hp h0 => hp (by simp [h0]))]
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ q fun j hj => by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply, if_neg hj, smul_zero]]
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply, if_pos rfl, smul_eq_mul, mul_one]

end KhovanovB

namespace Diagram

namespace PD

variable {k : ℕ} {n : Fin k → ℕ} {hn : ∀ i, 0 < n i}

/-- **Stacks of curls give the Khovanov homology of a cable** of a twisted diagram, moved up by
`m ∑ n l (n l - 1)`. -/
theorem IsBlackboardDiagramOf.exists_cable_linearEquiv
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e) (cut : P.CutPoints o)
    (m : ℕ) :
    ∃ (P' : PD) (o' : P'.Orientation) (e' : P'.Component ≃ Fin k)
      (oE : (P'.cable (colourMult e' n)).Orientation),
      P'.IsBlackboardDiagramOf o' (L.twist fun _ => -(m : ℤ)) e' ∧
      (∀ x, oE.out x = o'.out ((P'.cableTriple (colourMult e' n) x.1).1, x.2)) ∧
      ∀ i q : ℤ,
        Nonempty (boxedHomology e n hn cut (fun l => curlPow ℚ (n l) m)
            (fun l => boundedAbove_curlPow ℚ (n l) m) i q ≃ₗ[ℚ]
          KhovanovB.homology ℚ (P'.cable (colourMult e' n)) oE i
            (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))) := by
  obtain ⟨P', o', e', cut', hP', h⟩ := hP.exists_twist_tower (hn := hn) cut fun _ => m
  obtain ⟨oE, hoE⟩ := P'.exists_orientation_cable (colourMult e' n) o'
  refine ⟨P', o', e', oE, hP', hoE, fun i q => ?_⟩
  obtain ⟨f⟩ := h 0 i (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))
  obtain ⟨g⟩ := nonempty_colouredHomology_curlPow_zero_linearEquiv e' n hn cut' oE hoE i
    (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))
  simp only [Pi.zero_apply, zero_add, ← Finset.mul_sum, sub_add_cancel] at f
  exact ⟨f.toLinearEquiv.symm.trans g⟩

/-- In a fixed bidegree projectors are high stacks of curls. -/
theorem exists_colouredHomology_iso_curlPow {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin k) (cut : P.CutPoints o) (i : ℤ) :
    ∃ m₀ : ℕ, ∀ (C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
      (hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l)) (m : ℕ), m₀ ≤ m → ∀ q,
        Nonempty (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q ≅
          boxedHomology e n hn cut (fun l => curlPow ℚ (n l) m)
            (fun l => boundedAbove_curlPow ℚ (n l) m) i q) := by
  obtain ⟨m₀, h⟩ := exists_homologyIso_curlPow (exists_curlComplex_unit ℚ)
    nonempty_cap_curlComplex e n hn cut
    (i + cableNumNegative P o (colourMult e n))
  exact ⟨m₀, fun C hC m hm q => h C hC m hm _⟩

/-- In a fixed quantum degree projectors are any high stack of curls. -/
theorem exists_colouredHomology_iso_stable {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin k) (cut : P.CutPoints o) (q : ℤ) :
    ∃ K : ℕ, ∀ (C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
      (hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l)) (m : ℕ), K ≤ m → ∀ i,
        Nonempty (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q ≅
          boxedHomology e n hn cut (fun l => curlPow ℚ (n l) m)
            (fun l => boundedAbove_curlPow ℚ (n l) m) i q) := by
  obtain ⟨K, hK⟩ := exists_homologyIso_stable (exists_curlComplex_unit ℚ)
    nonempty_cap_curlComplex e n hn cut
    (q - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n))
  refine ⟨K, fun C hC m hm i => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_colouredHomology_iso_curlPow (hn := hn) e cut i
  obtain ⟨f⟩ := hm₀ C hC (max m₀ K) (le_max_left _ _) q
  obtain ⟨g⟩ := hK (max m₀ K) (le_max_right _ _) (i + cableNumNegative P o (colourMult e n))
  obtain ⟨g'⟩ := hK m hm (i + cableNumNegative P o (colourMult e n))
  exact ⟨f ≪≫ g.symm ≪≫ g'⟩

/-- Homotopy equivalent boxes give isomorphic homology in every bidegree. -/
theorem nonempty_boxedHomology_iso {P : PD} {o : P.Orientation} (e : P.Component ≃ Fin k)
    (cut : P.CutPoints o) {X X' : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ}
    (hX : ∀ l, boundedAbove (X l)) (hX' : ∀ l, boundedAbove (X' l))
    (h : ∀ l, Nonempty (HomotopyEquiv (X l) (X' l))) (i q : ℤ) :
    Nonempty (boxedHomology e n hn cut X hX i q ≅ boxedHomology e n hn cut X' hX' i q) :=
  nonempty_boxHomology_iso e n hn cut hX hX' h _ _

variable {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
  {e : P.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e) (cut : P.CutPoints o)
  (C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
  (hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l))

include hP in
/-- **Invariance**: isotopic framed links, any blackboard diagrams, cut points and projectors. -/
theorem nonempty_colouredHomology_linearEquiv
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P' : PD} {o' : P'.Orientation}
    {e' : P'.Component ≃ Fin k} (cut' : P'.CutPoints o')
    (C' : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
    (hC' : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C' l))
    (hL : L.IsotopicB L') (hP' : P'.IsBlackboardDiagramOf o' L' e') (i q : ℤ) :
    Nonempty (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q ≃ₗ[ℚ]
      boxedHomology e' n hn cut' C' (fun l => (hC' l).boundedAbove) i q) := by
  obtain ⟨m₀, h⟩ := exists_colouredHomology_iso_curlPow (hn := hn) e cut i
  obtain ⟨m₀', h'⟩ := exists_colouredHomology_iso_curlPow (hn := hn) e' cut' i
  obtain ⟨f⟩ := h C hC (max m₀ m₀') (le_max_left _ _) q
  obtain ⟨f'⟩ := h' C' hC' (max m₀ m₀') (le_max_right _ _) q
  obtain ⟨Q, oQ, eQ, oE, hQ, hoE, g⟩ :=
    hP.exists_cable_linearEquiv (hn := hn) cut (max m₀ m₀')
  obtain ⟨Q', oQ', eQ', oE', hQ', hoE', g'⟩ :=
    hP'.exists_cable_linearEquiv (hn := hn) cut' (max m₀ m₀')
  obtain ⟨g⟩ := g i q
  obtain ⟨g'⟩ := g' i q
  obtain ⟨E⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℚ
    (planarChain_cable_of_isotopic (hL.twist _) hQ hQ' n hoE hoE') i
    (q - (max m₀ m₀' : ℕ) * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))
  exact ⟨f.toLinearEquiv ≪≫ₗ g ≪≫ₗ E ≪≫ₗ g'.symm ≪≫ₗ f'.toLinearEquiv.symm⟩

include hP in
/-- **Every bidegree is finite-dimensional.** -/
theorem finite_colouredHomology (i q : ℤ) :
    Module.Finite ℚ (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q) := by
  obtain ⟨m₀, h⟩ := exists_colouredHomology_iso_curlPow (hn := hn) e cut i
  obtain ⟨f⟩ := h C hC m₀ le_rfl q
  obtain ⟨Q, oQ, eQ, oE, -, -, g⟩ := hP.exists_cable_linearEquiv (hn := hn) cut m₀
  obtain ⟨g⟩ := g i q
  have := KhovanovB.finiteDimensional_homology ℚ oE i
    (q - m₀ * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))
  exact Module.Finite.equiv (f.toLinearEquiv ≪≫ₗ g).symm

/-- **Finitely many homological degrees** in every quantum degree. -/
theorem finite_nontrivial_colouredHomology (q : ℤ) :
    {i | Nontrivial
      (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q)}.Finite := by
  obtain ⟨K, hK⟩ := exists_colouredHomology_iso_stable (hn := hn) e cut q
  refine ((finite_nontrivial_homology_curlPow (exists_curlComplex_unit ℚ)
    nonempty_cap_curlComplex e n hn cut K
    (q - cableNumPositive P o (colourMult e n) +
      2 * cableNumNegative P o (colourMult e n))).preimage
    (f := fun i : ℤ => i + cableNumNegative P o (colourMult e n))
    (fun a _ b _ h => add_right_cancel h)).subset fun i hi => ?_
  obtain ⟨f⟩ := hK C hC K le_rfl i
  have : Nontrivial (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q) := hi
  exact f.toLinearEquiv.symm.toEquiv.nontrivial

/-- **The quantum degrees are bounded above.** -/
theorem bddAbove_nontrivial_colouredHomology :
    BddAbove {q | ∃ i, Nontrivial
      (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q)} := by
  obtain ⟨J, hJ⟩ := exists_isZero_homology_curlPow (exists_curlComplex_unit ℚ)
    nonempty_cap_curlComplex e n hn cut
  refine ⟨J + cableNumPositive P o (colourMult e n) - 2 * cableNumNegative P o (colourMult e n),
    fun q ⟨i, hi⟩ => ?_⟩
  by_contra hlt
  obtain ⟨K, hK⟩ := exists_colouredHomology_iso_stable (hn := hn) e cut q
  obtain ⟨f⟩ := hK C hC K le_rfl i
  exact ShiftedDotted.not_nontrivial_of_isZero
    ((hJ K (q - cableNumPositive P o (colourMult e n) +
      2 * cableNumNegative P o (colourMult e n))
      (i + cableNumNegative P o (colourMult e n)) (by omega)).of_iso f) hi

include hP in
/-- **The Euler characteristic** is a Laurent polynomial, the Kauffman–Lins evaluation. -/
theorem exists_eulerChar_colouredHomology_projector :
    ∃ p : LaurentPolynomial ℤ,
      (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
        ∀ q, p.coeff q = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
          Module.finrank ℚ
            (boxedHomology e n hn cut C (fun l => (hC l).boundedAbove) i q) := by
  choose Q oQ eQ oE hQ hoE g using fun m => hP.exists_cable_linearEquiv (hn := hn) cut m
  obtain ⟨p, hp⟩ := exists_coeff_unnormalizedJones_cable_eq L n Q oQ eQ hQ oE hoE
  have hcurlPow : ∀ q : ℤ, ∃ K : ℕ, ∀ m, K ≤ m → p.coeff q = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      Module.finrank ℚ (boxedHomology e n hn cut (fun j => curlPow ℚ (n j) m)
        (fun j => boundedAbove_curlPow ℚ (n j) m) i q) := fun q => by
    obtain ⟨K, hK⟩ := hp q
    refine ⟨K, fun m hm => ?_⟩
    rw [← hK m hm q le_rfl, KhovanovB.coeff_unnormalizedJones_eq_finsum ℚ _ (oE m)]
    exact finsum_congr fun i => by rw [(g m i q).some.finrank_eq]
  refine ⟨p, kauffmanLins_eq_of_eventually_eulerChar_curlPow (exists_curlComplex_unit ℚ)
    nonempty_cap_curlComplex e n hn cut p hcurlPow,
    fun q => ?_⟩
  obtain ⟨K, hK⟩ := hcurlPow q
  obtain ⟨K', hK'⟩ := exists_colouredHomology_iso_stable (hn := hn) e cut q
  rw [hK (max K K') (le_max_left _ _)]
  exact finsum_congr fun i => by
    rw [(hK' C hC (max K K') (le_max_right _ _) i).some.toLinearEquiv.finrank_eq]

end PD

end Diagram

end
