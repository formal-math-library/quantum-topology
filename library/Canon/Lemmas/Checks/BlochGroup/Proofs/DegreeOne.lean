/-
Degree-one ideal triangulations by homeomorphisms, and the Bloch invariant.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EquivariantDegree
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.GeometricCycle
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SmallSimplex
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Independence

/-!
# Degree-one ideal triangulations and triangulations of the compactification

The degree-one ideal triangulations of an oriented hyperbolic manifold of finite volume whose map
is injective are the triangulations of its cusp compactification with an idealization, each with the
signs that its tetrahedra have in hyperbolic space. The class of the shapes lies in the Bloch group
and is the same for all degree-one ideal triangulations of the manifold.

## Main results

* `Checks.BlochGroup.injective_map_iff`
* `Checks.BlochGroup.blochClass_eq_and_mem`
-/

noncomputable section

open Set AlgebraicTopology SingularSubdivision Finsupp Hyperbolic

namespace Checks.BlochGroup

section

variable (K : OrderedGluing) {Y : Type} [TopologicalSpace Y] {g : C(K.Space, Y)} {y : Y}

/-- If the sides of the tetrahedra avoid a point, then they lie in its complement. -/
private theorem range_subset_of_mem_support
    (hy : ∀ i (z : stdSimplex ℝ (Fin 4)), (∃ j, z j = 0) → g (K.toSpace i z) ≠ y)
    (s : Finset (Fin K.numTet)) (ε : Fin K.numTet → ℤ) :
    ∀ τ ∈ (sbdry Y 2 (∑ i ∈ s, single (g.comp (K.simplexMap i)) (ε i))).support,
      range τ ⊆ ({y}ᶜ : Set Y) := by
  classical
  intro τ hτ
  rw [map_sum] at hτ
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  rw [← smul_single_one, map_smul, sbdry_single] at hi
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum (Finsupp.support_smul hi))
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hj))
  rintro _ ⟨z, rfl⟩
  refine hy i _ ⟨j, ?_⟩
  by_contra h
  obtain ⟨l, -, hl⟩ := (stdSimplex.support_map j.succAbove z).le h
  exact Fin.succAbove_ne j l hl

/-- Tetrahedra that avoid a point have class zero there. -/
private theorem relativeClass_eq_zero
    (hy : ∀ i (z : stdSimplex ℝ (Fin 4)), (∃ j, z j = 0) → g (K.toSpace i z) ≠ y)
    (s : Finset (Fin K.numTet)) (ε : Fin K.numTet → ℤ) (hs : ∀ i ∈ s, ∀ z, g (K.toSpace i z) ≠ y) :
    relativeClass ({y}ᶜ : Set Y) (∑ i ∈ s, single (g.comp (K.simplexMap i)) (ε i)) = 0 := by
  classical
  refine (relativeClass_eq_zero_iff _ (range_subset_of_mem_support K hy s ε)).2
    ⟨0, _, by rw [map_zero, zero_add], fun τ hτ => ?_⟩
  obtain ⟨i, hi, hiτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hiτ)
  rintro _ ⟨z, rfl⟩
  exact hs i hi z

/-- At an interior point of a tetrahedron the class of the signed tetrahedra under an injective map
is the class of this tetrahedron times its sign. -/
theorem localClass_of_injective (ε : Fin K.numTet → ℤ) (hg : Function.Injective g)
    (t : Fin K.numTet) {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, 0 < x i) :
    K.localClass ε g (g (K.toSpace t x)) = ε t • relativeHomology.ofSimplex ℤ univ
      {g (K.toSpace t x)}ᶜ (subset_univ _) 3 (g.comp (K.simplexMap t)) := by
  classical
  have hy : ∀ i (z : stdSimplex ℝ (Fin 4)), (∃ j, z j = 0) →
      g (K.toSpace i z) ≠ g (K.toSpace t x) := by
    rintro i z ⟨j, hj⟩ e
    obtain rfl := (OrderedGluing.eq_of_toSpace_eq_of_pos hx (hg e).symm).2
    exact (hx j).ne' hj
  have hs := range_subset_of_mem_support K hy
  have one : ∀ k : ℤ, ∀ τ ∈ (sbdry Y 2 (single (g.comp (K.simplexMap t)) k)).support,
      range τ ⊆ ({g (K.toSpace t x)}ᶜ : Set Y) := fun k => by simpa using hs {t} fun _ => k
  rw [K.localClass_eq_relativeClass ε g _ (fun i => g.comp (K.simplexMap i)) fun _ _ => rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t), relativeClass_add _ _ (one _) (hs _ _),
    relativeClass_eq_zero K hy _ _ fun i hi z e => Finset.ne_of_mem_erase hi
      (OrderedGluing.eq_of_toSpace_eq_of_pos hx (hg e).symm).1, add_zero, ← relativeClass_single,
    ← smul_single_one, relativeClass, map_zsmul, map_zsmul]
  exact (congrArg _ (Int.cast_smul_eq_zsmul ℤ (ε t) _).symm).trans ((cycleClass_smul ℤ 3 _ _
    (isCycle_univChain _ (one 1))).trans (Int.cast_smul_eq_zsmul ℤ (ε t) _))

end

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- If the map of a degree-one ideal triangulation of a manifold of finite volume is continuous at
the vertices as well, then it is surjective. -/
theorem map_surjective (hS : S.IsOriented) (hvol : S.volume < ⊤) (R : DegreeOneTriangulation S.Γ)
    (hR : Continuous R.map) : Function.Surjective R.map := by
  obtain ⟨k, m, l, g, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  obtain ⟨D⟩ := CompleteStructure.exists_admissibleData hS hc
  have := hc.t2Space_cuspCompactification hS
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have : CompactSpace R.gluing.Space := inferInstanceAs (CompactSpace (Quot R.gluing.GlueStep))
  refine range_eq_univ.1 (eq_univ_of_univ_subset ?_)
  rw [← (CompleteStructure.IsCuspCoordinates.denseRange_ofPoint D).closure_range]
  refine closure_minimal ?_ (isCompact_range hR).isClosed
  rintro _ ⟨p, rfl⟩
  by_contra hp
  let f : C(R.gluing.Space, CuspCompactification S.Γ) := ⟨R.map, hR⟩
  obtain ⟨s, v, P, hv, rfl, hP, hinj, hbij⟩ := S.exists_smallSimplex hS p
  obtain rfl : P = projectedSimplex S.Γ s := ContinuousMap.ext hP
  have h := (FurtherNotions.IdealDegree.hasDegreeOne_of_ae_coveringDegree_eq_one hS hc hvol
    R.isOrientation (φ := f) R.idealization R.degree_one).localClass_eq s v hinj hv
  have hy : ∀ i z, f (R.gluing.toSpace i z) ≠ projectedSimplex S.Γ s v := fun i z e =>
    hp ⟨_, e.trans (hP v)⟩
  rw [R.gluing.localClass_eq_relativeClass _ _ _ (fun i => f.comp (R.gluing.simplexMap i))
    fun _ _ => rfl, relativeClass_eq_zero _ (fun i z _ => hy i z) _ _ fun i _ => hy i] at h
  have hsign : simplexSign (fun u => (s u).coordinates) ≠ 0 := by
    rw [simplexSign]
    split_ifs <;> decide
  exact hsign (hbij.1 (h.symm.trans (zero_zsmul _).symm))

/-- **Triangulations of the compactification.** The map of a degree-one ideal triangulation is
continuous at the vertices as well and injective exactly when the triangulation is one of the cusp
compactification itself, with the signs of the lifted tetrahedra in hyperbolic space. -/
theorem injective_map_iff (hS : S.IsOriented) (hvol : S.volume < ⊤)
    (R : DegreeOneTriangulation S.Γ) : Continuous R.map ∧ Function.Injective R.map ↔
      ∃ (D : AdmissibleData S.Γ) (h₁ : _) (h₂ : _)
        (h : ∀ᵐ p : UpperHalfSpace, D.idealization.coveringDegree D.sign p = 1),
        R = ⟨D.gluing, D.sign, D.isOrientation_sign, D.homeo, D.idealization, h₁, h₂, h⟩ := by
  obtain ⟨k, m, l, g, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  constructor
  · rintro ⟨hRc, hR⟩
    have := hc.t2Space_cuspCompactification hS
    have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
    have : CompactSpace R.gluing.Space := inferInstanceAs (CompactSpace (Quot R.gluing.GlueStep))
    let e : R.gluing.Space ≃ₜ CuspCompactification S.Γ :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective R.map ⟨hR, map_surjective hS hvol R hRc⟩) hRc
    let D : AdmissibleData S.Γ := ⟨R.gluing, e, R.idealization⟩
    let f : C(R.gluing.Space, CuspCompactification S.Γ) := ⟨R.map, hRc⟩
    have hD : HasDegreeOne R.gluing D.sign f := D.hasDegreeOne hS hc
    have key : ∀ (ε : Fin R.gluing.numTet → ℤ) (h : R.gluing.IsOrientation ε), R.sign = ε →
        ∃ h' : ∀ᵐ p : UpperHalfSpace, R.idealization.coveringDegree ε p = 1,
          R = ⟨R.gluing, ε, h, R.map, R.idealization, R.lift_mem, R.tendsto_lift, h'⟩ := by
      rintro _ h rfl
      exact ⟨R.degree_one, rfl⟩
    refine ⟨D, R.lift_mem, R.tendsto_lift, key D.sign D.isOrientation_sign (funext fun t => ?_)⟩
    obtain ⟨x, hx⟩ : ∃ x : stdSimplex ℝ (Fin 4), ∀ i, 0 < x i :=
      ⟨⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩, fun _ => by
        show (0 : ℝ) < 1 / 4
        norm_num⟩
    have hp := R.idealization.lift_spec t x
      (stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 4) ≠ 1 by decide) (hx 0).ne' (hx 1).ne')
    obtain ⟨s, v, P, hv, hsv, hP, hinj, hbij⟩ := S.exists_smallSimplex hS (R.idealization.lift t x)
    obtain rfl : P = projectedSimplex S.Γ s := ContinuousMap.ext hP
    have h₁ := (FurtherNotions.IdealDegree.hasDegreeOne_of_ae_coveringDegree_eq_one hS hc hvol
      R.isOrientation (φ := f) R.idealization R.degree_one).localClass_eq s v hinj hv
    have h₂ := hD.localClass_eq s v hinj hv
    rw [show projectedSimplex S.Γ s v = f (R.gluing.toSpace t x) from
      (hP v).trans ((congrArg _ (congrArg _ hsv)).trans hp)] at h₁ h₂ hbij
    replace h₁ := (localClass_of_injective R.gluing R.sign (g := f) hR t hx).symm.trans h₁
    replace h₂ := (localClass_of_injective R.gluing D.sign (g := f) hR t hx).symm.trans h₂
    obtain ⟨n, hn⟩ := hbij.2 (relativeHomology.ofSimplex ℤ univ
      {f (R.gluing.toSpace t x)}ᶜ (subset_univ _) 3 (f.comp (R.gluing.simplexMap t)))
    rw [← hn, smul_smul] at h₁ h₂
    have e₁ := hbij.1 h₁
    have e₂ := hbij.1 h₂
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [mul_zero, simplexSign] at e₁
      split_ifs at e₁
      all_goals norm_num at e₁
    exact mul_right_cancel₀ hn0 (e₁.trans e₂.symm)
  · rintro ⟨D, h₁, h₂, h, rfl⟩
    exact ⟨D.homeo.continuous, D.homeo.injective⟩

/-- **The Bloch invariant.** The class of the shapes is the same for all degree-one ideal
triangulations of a manifold of finite volume, and it lies in the Bloch group. -/
theorem blochClass_eq_and_mem (hS : S.IsOriented) (hvol : S.volume < ⊤)
    (R R' : DegreeOneTriangulation S.Γ) :
    R.blochClass = R'.blochClass ∧ R.blochClass ∈ PreBloch.blochGroup := by
  obtain ⟨k, m, l, g, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  obtain ⟨D⟩ := CompleteStructure.exists_admissibleData hS hc
  refine ⟨DegreeOneTriangulation.blochClass_eq hS hc hvol R R', ?_⟩
  rw [DegreeOneTriangulation.blochClass_eq hS hc hvol R (D.toDegreeOne hS hc hvol),
    D.blochClass_toDegreeOne]
  exact hc.blochClass_mem_blochGroup hS D

end Checks.BlochGroup
