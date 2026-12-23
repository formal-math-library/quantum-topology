import Canon.Lemmas.Braid.Homological.Rel.CellDetect
import Canon.Lemmas.Braid.Homological.Rel.CellMaps

/-!
# Cells of real pairs in the relative homology module

For a set `B` of configurations, the relative homology of the cover `Braid.LKCover P` modulo its
part above `B` is a module over the group ring `Λ = ℤ[ℤ × ℤ]` of the covering group
(`Braid.LKCover.relHomology`).  This file restates the linear independence of the translates of a
cell of real pairs (`Braid.LKCover.exists_forall_sum_ofSimplex_deck_eq_zero_imp`) in that
module: the class of the cell is annihilated by no non-zero element of `Λ`.

## Main definitions

* `Braid.LKCover.simplexClass P B s`: the class of a singular `2`-simplex `s` of the cover in the
  module `Braid.LKCover.relHomology P B 2`.

## Main statements

* `Braid.LKCover.of_smul_simplexClass`: a group element of `Λ` translates the simplex.
* `Braid.LKCover.exists_forall_smul_simplexClass_eq_zero_imp`: the class of a cell of real pairs
  is not a torsion element.
* `Braid.LKCover.exists_pos_forall_smul_simplexClass_eq_zero_imp`: the case of the cell of the
  pairs of points of one edge between consecutive marked points, truncated at distance `η`, modulo
  the neighbourhood `Braid.PairConfig.badSet P r δ` of the ends of the configuration space.
* `Braid.LKCover.exists_pos_forall_smul_triCell_eq_zero_imp`: the triangle cell
  `Braid.LKCover.triCell` of the disc with the standard punctures is not a torsion element.
-/

open AlgebraicTopology Metric

namespace Braid

/-- No standard puncture lies strictly between two consecutive standard coordinates. -/
theorem re_le_standardCoord_or_le_of_mem_standardPunctures (n a : ℕ)
    {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ standardPunctures n) :
    (p : ℂ).re ≤ standardCoord n a ∨ standardCoord n (a + 1) ≤ (p : ℂ).re := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj, Complex.ofReal_re]
  rcases Nat.lt_or_ge a (j : ℕ) with hja | hja
  · exact Or.inr (standardCoord_le_standardCoord n hja)
  · exact Or.inl (standardCoord_le_standardCoord n hja)

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The class in the module `relHomology P B 2` of a singular `2`-simplex `s` of the cover whose
faces lie above `B`; it is `0` when the chain of `s` is not a cycle modulo the part above `B`. -/
noncomputable def simplexClass (B : Set (PairConfig P))
    (s : C(stdSimplex ℝ (Fin 3), LKCover P)) : relHomology P B 2 :=
  relativeHomology.ofSimplex ℤ Set.univ (over P B) (Set.subset_univ _) 2 s

variable {P}

/-- The group element `g` of the group ring sends the class of a simplex with faces above `B` to
the class of its translate by the covering transformation `g`. -/
theorem of_smul_simplexClass {B : Set (PairConfig P)} {s : C(stdSimplex ℝ (Fin 3), LKCover P)}
    (hface : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)), proj P (s (stdFace i x)) ∈ B)
    (g : Multiplicative (ℤ × ℤ)) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • simplexClass P B s =
      simplexClass P B ((deckMap P g).comp s) := by
  rw [of_smul_relHomology]
  exact relativeHomology.map_ofSimplex ℤ (Set.subset_univ (over P B)) 2 (deckMap P g)
    (Set.subset_univ (over P B)) (Set.mapsTo_univ _ _) (mapsTo_deckMap_over P B g) s
    (fun _ => Set.mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 s (fun _ => Set.mem_univ _) hface)

/-- An element of the group ring acts on the class of a simplex with faces above `B` as the
combination of the classes of its translates by the covering transformations. -/
theorem smul_simplexClass {B : Set (PairConfig P)} {s : C(stdSimplex ℝ (Fin 3), LKCover P)}
    (hface : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)), proj P (s (stdFace i x)) ∈ B)
    (lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    lam • simplexClass P B s =
      lam.coeff.sum fun g k => k • simplexClass P B ((deckMap P g).comp s) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single lam]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← of_smul_simplexClass hface g, ← smul_assoc]
  congr 1
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]

/-- **The class of a cell of real pairs is not torsion.**  The standard triangle has a point `b`,
none of whose barycentric coordinates vanishes, with the following property.  Let no marked point
have its real part strictly between `a` and `a'`, let `v 0`, `v 1`, `v 2` be the vertices of a
non-degenerate triangle of points `(x, y)` of the plane with `a < x < y < a'`, and let `s` be a
singular `2`-simplex of the cover such that the smaller and the larger real part of the two
points of the configuration below `s l` are the coordinates of the point with barycentric
coordinates `l`.  Let `B` be a set of configurations that contains those below the faces of `s`
and no pair whose real parts are the coordinates of the point with barycentric coordinates `b`.
Then no non-zero element of the group ring annihilates the class of `s` in the relative homology
of the cover modulo its part above `B`. -/
theorem exists_forall_smul_simplexClass_eq_zero_imp :
    ∃ b : stdSimplex ℝ (Fin 3), (∀ i, b i ≠ 0) ∧
      ∀ (P : Finset (Metric.ball (0 : ℂ) 1)) (a a' : ℝ),
        (∀ p ∈ P, (p : ℂ).re ≤ a ∨ a' ≤ (p : ℂ).re) →
        ∀ v : Fin 3 → ℝ × ℝ, (∀ i, a < (v i).1 ∧ (v i).1 < (v i).2 ∧ (v i).2 < a') →
        triDet v ≠ 0 →
        ∀ s : C(stdSimplex ℝ (Fin 3), LKCover P),
        (∀ l, (PairConfig.reMin P (proj P (s l)), PairConfig.reMax P (proj P (s l))) =
          triPoint v l) →
        ∀ B : Set (PairConfig P),
        (∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)), proj P (s (stdFace i x)) ∈ B) →
        (∀ c ∈ B, (PairConfig.reMin P c, PairConfig.reMax P c) ≠ triPoint v b) →
        ∀ lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)),
        lam • simplexClass P B s = 0 → lam = 0 := by
  obtain ⟨b, hb, h⟩ := exists_forall_sum_ofSimplex_deck_eq_zero_imp
  refine ⟨b, hb, fun P a a' hP v hv hdet s hs B hface hB lam hlam => ?_⟩
  rw [smul_simplexClass hface] at hlam
  have hc := h P a a' hP v hv hdet s hs (over P B) (fun g i x => hface i x)
    (fun z hz => hB _ hz) lam.coeff ?_
  · exact MonoidAlgebra.coeff_eq_zero.1 hc
  · exact Eq.trans (Finset.sum_congr rfl fun g _ => rfl) hlam

/-- **The class of the cell of the pairs on one edge is not torsion.**  There is a constant
`β > 0` with the following property.  Let no marked point have its real part strictly between `a`
and `a'`, let `0 < η < δ` with `5 δ ≤ β (a' - a)`, and let `s` be a singular `2`-simplex of the
cover such that the smaller and the larger real part of the two points of the configuration below
`s l` are the coordinates of the point with barycentric coordinates `l` in the triangle with
vertices `(a + η, a + 2 η)`, `(a' - 2 η, a' - η)`, `(a + η, a' - η)`, and such that the
configurations below the faces of `s` lie in `badSet P r δ`.  Then no non-zero element of the
group ring annihilates the class of `s` in the relative homology of the cover modulo its part
above `badSet P r δ`. -/
theorem exists_pos_forall_smul_simplexClass_eq_zero_imp :
    ∃ β : ℝ, 0 < β ∧
      ∀ (P : Finset (Metric.ball (0 : ℂ) 1)) (a a' : ℝ),
        (∀ p ∈ P, (p : ℂ).re ≤ a ∨ a' ≤ (p : ℂ).re) →
        ∀ η δ r : ℝ, 0 < η → η < δ → 5 * δ ≤ β * (a' - a) →
        ∀ s : C(stdSimplex ℝ (Fin 3), LKCover P),
        (∀ l, (PairConfig.reMin P (proj P (s l)), PairConfig.reMax P (proj P (s l))) =
          triPoint ![(a + η, a + 2 * η), (a' - 2 * η, a' - η), (a + η, a' - η)] l) →
        (∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)),
          proj P (s (stdFace i x)) ∈ PairConfig.badSet P r δ) →
        ∀ lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)),
        lam • simplexClass P (PairConfig.badSet P r δ) s = 0 → lam = 0 := by
  obtain ⟨b, hb, h⟩ := exists_forall_smul_simplexClass_eq_zero_imp
  have hb0 : ∀ i, 0 < b i := fun i => lt_of_le_of_ne (b.2.1 i) (hb i).symm
  have hsum : b 0 + b 1 + b 2 = 1 := by
    have := b.2.2
    rwa [Fin.sum_univ_three] at this
  refine ⟨min (b 0) (min (b 1) (b 2)), lt_min (hb0 0) (lt_min (hb0 1) (hb0 2)),
    fun P a a' hP η δ r hη hηδ hδ s hs hface lam hlam => ?_⟩
  set β := min (b 0) (min (b 1) (b 2)) with hβ
  have hβ0 : β ≤ b 0 := min_le_left _ _
  have hβ1 : β ≤ b 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ2 : β ≤ b 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hβpos : 0 < β := lt_min (hb0 0) (lt_min (hb0 1) (hb0 2))
  have hβ1' : β ≤ 1 := by linarith [hb0 1, hb0 2]
  have hδ0 : 0 < δ := hη.trans hηδ
  -- the length of the strip
  have hd : 5 * δ ≤ a' - a := by nlinarith
  have hd3 : 2 * δ ≤ β * (a' - a - 3 * η) := by nlinarith
  have hd3' : 0 < a' - a - 3 * η := by linarith
  have hk : ∀ t : ℝ, β ≤ t → 2 * δ ≤ t * (a' - a - 3 * η) := fun t ht =>
    hd3.trans (mul_le_mul_of_nonneg_right ht hd3'.le)
  refine h P a a' hP ![(a + η, a + 2 * η), (a' - 2 * η, a' - η), (a + η, a' - η)] ?_ ?_ s hs
    (PairConfig.badSet P r δ) hface ?_ lam hlam
  · intro i
    fin_cases i
    · exact ⟨by show a < a + η; linarith, by show a + η < a + 2 * η; linarith,
        by show a + 2 * η < a'; linarith⟩
    · exact ⟨by show a < a' - 2 * η; linarith, by show a' - 2 * η < a' - η; linarith,
        by show a' - η < a'; linarith⟩
    · exact ⟨by show a < a + η; linarith, by show a + η < a' - η; linarith,
        by show a' - η < a'; linarith⟩
  · have : triDet ![(a + η, a + 2 * η), (a' - 2 * η, a' - η), (a + η, a' - η)] =
        (a' - a - 3 * η) ^ 2 := by
      show (a' - 2 * η - (a + η)) * (a' - η - (a + 2 * η)) -
        (a' - η - (a + 2 * η)) * (a + η - (a + η)) = (a' - a - 3 * η) ^ 2
      ring
    rw [this]
    exact pow_ne_zero 2 hd3'.ne'
  · intro c hc hcb
    have h1 : PairConfig.reMin P c = a + η + b 1 * (a' - a - 3 * η) := by
      have e : PairConfig.reMin P c =
          ∑ i, b i * (![(a + η, a + 2 * η), (a' - 2 * η, a' - η), (a + η, a' - η)] i).1 :=
        congrArg Prod.fst hcb
      rw [Fin.sum_univ_three] at e
      have e' : PairConfig.reMin P c = b 0 * (a + η) + b 1 * (a' - 2 * η) + b 2 * (a + η) := e
      have h0 : b 0 = 1 - b 1 - b 2 := by linarith
      rw [e', h0]
      ring
    have h2 : PairConfig.reMax P c = a' - η - b 0 * (a' - a - 3 * η) := by
      have e : PairConfig.reMax P c =
          ∑ i, b i * (![(a + η, a + 2 * η), (a' - 2 * η, a' - η), (a + η, a' - η)] i).2 :=
        congrArg Prod.snd hcb
      rw [Fin.sum_univ_three] at e
      have e' : PairConfig.reMax P c = b 0 * (a + 2 * η) + b 1 * (a' - η) + b 2 * (a' - η) := e
      have h0 : b 2 = 1 - b 0 - b 1 := by linarith
      rw [e', h0]
      ring
    refine PairConfig.not_mem_badSet_of_le_reMin hP ?_ ?_ ?_ hc
    · rw [h1]
      linarith [hk (b 1) hβ1]
    · rw [h2]
      linarith [hk (b 0) hβ0]
    · rw [h1, h2]
      have h0 : a' - η - b 0 * (a' - a - 3 * η) - (a + η + b 1 * (a' - a - 3 * η)) =
          η + b 2 * (a' - a - 3 * η) := by
        have h0 : b 2 = 1 - b 0 - b 1 := by linarith
        rw [h0]
        ring
      rw [h0]
      linarith [hk (b 2) hβ2]

/-- The real parts of the two points of the configuration below the point of the lower section
at a pair `(x, y)` with `x.re < y.re`: the smaller one is `x.re` and the larger one is `y.re`. -/
theorem reMin_reMax_proj_lowerSec {P : Finset (Metric.ball (0 : ℂ) 1)} {x y : ℂ}
    (h : IsLowerPair P x y) (hxy : x.re < y.re) :
    (PairConfig.reMin P (proj P (lowerSec h)), PairConfig.reMax P (proj P (lowerSec h))) =
      (x.re, y.re) := by
  rw [proj_lowerSec]
  exact Prod.ext (min_eq_left hxy.le) (max_eq_right hxy.le)

/-- The point with barycentric coordinates `l` is the combination of the vertices. -/
theorem triPoint_eq_sum_smul (v : Fin 3 → ℝ × ℝ) (l : Fin 3 → ℝ) :
    triPoint v l = ∑ i, l i • v i := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    rfl

/-- **The triangle cell is not torsion.**  There is a constant `β > 0` such that, for the disc
with its `n` standard punctures, an edge `a`, a truncation `η` and `δ > η` with
`5 δ ≤ β · 2 / (n + 1)`, no non-zero element of the group ring of the covering group annihilates
the class `triCell n a δ` of the triangle of the pairs of points of the edge `a` in the relative
homology of the cover modulo its part above `PairConfig.badSet _ 2 δ`. -/
theorem exists_pos_forall_smul_triCell_eq_zero_imp :
    ∃ β : ℝ, 0 < β ∧ ∀ (n : ℕ) (a : Fin (n - 1)) (δ η : ℝ) (hη : 0 < η)
      (hη' : 3 * η < 2 / ((n : ℝ) + 1)), η < δ → 5 * δ ≤ β * (2 / ((n : ℝ) + 1)) →
      ∀ lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)),
        lam • triCell n a δ hη hη' = 0 → lam = 0 := by
  obtain ⟨β, hβ, h⟩ := exists_pos_forall_smul_simplexClass_eq_zero_imp
  refine ⟨β, hβ, fun n a δ η hη hη' hηδ hδ lam hlam => ?_⟩
  have hsucc : standardCoord n (a + 1) - standardCoord n a = 2 / ((n : ℝ) + 1) := by
    rw [standardCoord_succ]
    ring
  refine h (standardPunctures n) (standardCoord n a) (standardCoord n (a + 1))
    (fun p hp => re_le_standardCoord_or_le_of_mem_standardPunctures n a hp) η δ 2 hη hηδ
    (by rw [hsucc]; exact hδ)
    ((cellMap n a a).comp (affineSimplex (convex_cellDom n a a)
      ![cellPt _ _ (triCorner_mem n a hη hη').1, cellPt _ _ (triCorner_mem n a hη hη').2.1,
        cellPt _ _ (triCorner_mem n a hη hη').2.2])) ?_ ?_ lam hlam
  · intro l
    set z := affineSimplex (convex_cellDom n a a)
      ![cellPt _ _ (triCorner_mem n a hη hη').1, cellPt _ _ (triCorner_mem n a hη hη').2.1,
        cellPt _ _ (triCorner_mem n a hη hη').2.2] l with hz
    have hzlt : (((z : ℝ × ℝ).1 : ℝ) : ℂ).re < (((z : ℝ × ℝ).2 : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re, Complex.ofReal_re]
      exact z.2.2.2.2.2.1
    rw [ContinuousMap.comp_apply, cellMap_apply,
      reMin_reMax_proj_lowerSec (isLowerPair_of_mem_cellDom z.2) hzlt, Complex.ofReal_re,
      Complex.ofReal_re]
    have hzc : (z : ℝ × ℝ) = ∑ i, l i • ((![cellPt _ _ (triCorner_mem n a hη hη').1,
        cellPt _ _ (triCorner_mem n a hη hη').2.1,
        cellPt _ _ (triCorner_mem n a hη hη').2.2] i : cellDom n a a) : ℝ × ℝ) :=
      affineSimplex_apply_coe _ _ l
    rw [triPoint_eq_sum_smul, Fin.sum_univ_three]
    exact hzc.trans (Fin.sum_univ_three _)
  · intro i x
    obtain ⟨hAB, hBC, hAC⟩ := segmentMapsTo_tri n a hη hη' hηδ
    have key : AffineMapsTo (convex_cellDom n a a) (cellMap n a a)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (![triA n a hη hη', triB n a hη hη', triC n a hη hη'] ∘ i.succAbove) := by
      fin_cases i
      · exact hBC.affineMapsTo_pair (convex_cellDom n a a)
      · exact hAC.affineMapsTo_pair (convex_cellDom n a a)
      · exact hAB.affineMapsTo_pair (convex_cellDom n a a)
    have := key x
    rw [← affineSimplex_comp_stdFace] at this
    exact this

end LKCover

end Braid
