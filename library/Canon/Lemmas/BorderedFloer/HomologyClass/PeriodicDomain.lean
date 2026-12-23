/-
Periodic domains of a bordered Heegaard diagram are the domains of the periodic classes.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Lift
import Canon.Lemmas.BorderedFloer.HomologyClass.Multiplicities
import Canon.Lemmas.BorderedFloer.HomologyClass.PeriodicChain
import Canon.Lemmas.BorderedFloer.HomologyClass.Project

/-!
# Periodic domains and periodic classes

The periodic classes of a bordered Heegaard diagram are the homology classes from a generator to
itself, and their domains are the periodic domains.

## Main result

* `BorderedFloer.AnalyticBorderedDiagram.isPeriodicDomain_iff_exists_periodicClass`.
-/

open AlgebraicTopology Finsupp Metric Set SingularSubdivision TopManifold

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The projection of the product `Σ̄ × [0, 1] × [-2, 2]` to the closed surface. -/
def projection (H : AnalyticBorderedDiagram Z) : C(H.ThickSurface, H.Surface) :=
  ⟨fun v => v.1.1, by fun_prop⟩

/-- A point off the curves in the interior of `Σ̄` is not in the projection of `classBoundary`. -/
theorem mapsTo_projection {x y : H.Generator} {q : H.Surface} (hq : q ∈ interior H.innerDiscᶜ)
    (hq' : q ∉ H.alphaSet ∪ H.betaSet) : MapsTo H.projection (H.classBoundary x y) {q}ᶜ := by
  rintro v hv rfl
  rw [interior_compl_innerDisc] at hq
  exact (mapsTo_compactCurves x y hv).elim hq' fun h => hq (image_mono sphere_subset_closedBall h)

/-- The class of the projection of a chain to the closed surface, at a point off the curves. -/
theorem map_projection_relativeClass {x : H.Generator} {c : SChain H.ThickSurface 2}
    (hc : ∀ τ ∈ (sbdry _ 1 c).support, range τ ⊆ H.classBoundary x x) {q : H.Surface}
    (h : MapsTo H.projection (H.classBoundary x x) {q}ᶜ) :
    (relativeHomology.map ℤ H.projection (subset_univ _) (subset_univ {q}ᶜ) (mapsTo_univ _ univ) h
      2).hom (relativeClass (H.classBoundary x x) c) =
        relativeClass ({q}ᶜ : Set H.Surface) (push ⟨Subtype.val, continuous_subtype_val⟩ 2
          (push (ContinuousMap.fst.comp ContinuousMap.fst) 2 c)) := by
  rw [map_relativeClass _ h c hc, push_push]
  rfl

/-- Periodic domains are the domains of the classes of `π₂(x, x)`. -/
theorem isPeriodicDomain_iff_exists_mem_homologyClasses (μ : ROrientation ℤ 2 H.Surface)
    (x : H.Generator) (n : H.Surface → ℤ) :
    H.IsPeriodicDomain n ↔ ∃ B ∈ H.homologyClasses x x, ∀ p ∉ H.alphaSet ∪ H.betaSet,
      ∀ q ∈ interior H.innerDiscᶜ ∩ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p,
        ∃ h : MapsTo H.projection (H.classBoundary x x) {q}ᶜ,
          (relativeHomology.map ℤ H.projection (subset_univ _) (subset_univ {q}ᶜ)
            (mapsTo_univ _ univ) h 2).hom B = n p • (μ.toFun q).val := by
  classical
  constructor
  · intro hn
    obtain ⟨d, a, b, hd, -, hb0, ha, hb, hdn⟩ := hn.exists_compactSurface_chain μ
    obtain ⟨c, e, hB, hc, hce, he⟩ := exists_mem_homologyClasses x hd hb0 ha hb
    refine ⟨_, hB, fun p hp q hq => ?_⟩
    have hqc := connectedComponentIn_subset _ _ hq.2
    refine ⟨mapsTo_projection hq.1 hqc, ?_⟩
    have hqD := interior_compl_innerDisc (H := H) ▸ hq.1
    rw [map_projection_relativeClass hc, hce, map_add, relativeClass_add_of_range_subset]
    · refine (hdn ⟨q, interior_subset hq.1⟩ fun h => h.elim hqc fun h =>
        hqD (image_mono sphere_subset_closedBall h)).trans (congrArg (· • _) ?_)
      exact hn.1 p ⟨mem_univ _, hp⟩ q (compl_eq_univ_sdiff (H.alphaSet ∪ H.betaSet) ▸ hq.2)
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
      exact subset_compl_singleton_iff.2 fun ⟨t, ht⟩ => hqc (Or.inr (ht ▸ he σ hσ t))
  · rintro ⟨B, hB, hBn⟩
    obtain ⟨c, s, hc, hs, rfl⟩ := (mem_homologyClasses_iff B).1 hB
    obtain ⟨a, b, hab, hb0, ha, hb⟩ := exists_boundary_split hc hs
    refine isPeriodicDomain_of_chain μ hab hb0 ha hb fun p hp q hq hqp => ?_
    obtain ⟨h, hB⟩ := hBn p hp q ⟨hq, hqp⟩
    rw [← hB, map_projection_relativeClass (range_subset_classBoundary hc hs)]

/-- The boundary circle without the basepoint, in the chart. -/
theorem boundaryCircle_sdiff_basepoint :
    H.boundaryCircle \ {H.basepoint} = H.endChart.symm '' (sphere 0 (1 / 2) \ {1 / 2}) := by
  rw [boundaryCircle, basepoint, ← image_singleton]
  refine ((H.endChart.symm.injOn.mono fun z hz => ?_).image_sdiff_subset ?_).symm
  · exact H.mem_endChart_target (mem_sphere_zero_iff_norm.1 hz).le
  · simp

/-- **Periodic domains are the domains of the periodic classes.**  Let `F` be the compact surface
`Σ̄`, let `S` be the subset `α × 1 ∪ β × 0 ∪ (∂Σ̄ - z) × [0, 1]` of `Σ̄ × [0, 1]`, and let `T` be
the union of `S × [-2, 2]` and the strips `I a t` over the points `a` of the generator `x` at the
levels `t = -2` and `t = 2`.  A function `n` is a periodic domain if and only if there is a class
`B` of `π₂(x, x)` with the multiplicities `n`: a class of `H₂(Σ̄ × [0, 1] × [-2, 2], T)` whose
boundary, taken modulo `S × [-2, 2]`, is the fundamental class of the strips, and whose projection
has at every point of the region of `p` the local degree `n p`. -/
theorem isPeriodicDomain_iff_exists_periodicClass (μ : ROrientation ℤ 2 H.Surface)
    (x : H.Generator) (n : H.Surface → ℤ)
    {F : Set H.Surface} (hF : F = (H.endChart.symm '' ball 0 (1 / 2))ᶜ)
    {S : Set (F × unitInterval)}
    (hS : S = {v | v.1.1 ∈ H.alphaSet ∧ v.2 = 1 ∨ v.1.1 ∈ H.betaSet ∧ v.2 = 0 ∨
      v.1.1 ∈ H.endChart.symm '' (sphere 0 (1 / 2) \ {1 / 2})})
    {T : Set ((F × unitInterval) × Icc (-2 : ℝ) 2)}
    (hT : T = {v | v.1 ∈ S ∨ v.1.1.1 ∈ x.1 ∧ (v.2.1 = -2 ∨ v.2.1 = 2)})
    (hST : S ×ˢ univ ⊆ T)
    {I : F → Icc (-2 : ℝ) 2 → C(stdSimplex ℝ (Fin 2), (F × unitInterval) × Icc (-2 : ℝ) 2)}
    (hI : ∀ a t s, I a t s = ((a, stdSimplexHomeomorphUnitInterval s), t))
    {π : C((F × unitInterval) × Icc (-2 : ℝ) 2, H.Surface)} (hπ : ∀ v, π v = v.1.1) :
    H.IsPeriodicDomain n ↔ ∃ B : relativeHomology ℤ univ T (subset_univ T) 2,
      (relativeHomology.fromAbsolute ℤ T (S ×ˢ univ) hST 1).hom
          ((relativeHomology.boundary ℤ univ T (subset_univ T) 1).hom B) =
        ∑ᶠ a ∈ {a : F | a.1 ∈ x.1},
          (relativeHomology.ofSimplex ℤ T (S ×ˢ univ) hST 1 (I a ⟨-2, by norm_num⟩) -
            relativeHomology.ofSimplex ℤ T (S ×ˢ univ) hST 1 (I a ⟨2, by norm_num⟩)) ∧
      ∀ p ∉ H.alphaSet ∪ H.betaSet,
        ∀ q ∈ interior F ∩ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p,
          ∃ h : MapsTo π T {q}ᶜ, (relativeHomology.map ℤ π (subset_univ T) (subset_univ {q}ᶜ)
            (mapsTo_univ π univ) h 2).hom B = n p • (μ.toFun q).val := by
  subst hF
  rw [← boundaryCircle_sdiff_basepoint] at hS
  obtain rfl : S = H.sides := hS
  obtain rfl : T = H.classBoundary x x := by
    rw [hT]
    ext v
    simp only [classBoundary, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    tauto
  obtain rfl : I = H.strip := funext₂ fun a t => ContinuousMap.ext fun s => hI a t s
  obtain rfl : π = H.projection := ContinuousMap.ext hπ
  exact (isPeriodicDomain_iff_exists_mem_homologyClasses μ x n).trans (exists_congr fun B =>
    and_congr_left' (Eq.congr_right (finsum_mem_sub_distrib _ _
      (x.finite.preimage Subtype.val_injective.injOn)).symm))

end BorderedFloer.AnalyticBorderedDiagram
