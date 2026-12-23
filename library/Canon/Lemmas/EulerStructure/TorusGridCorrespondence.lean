/-
The canonical correspondence on the triangulated torus, in displacements and winding numbers.
-/
import Canon.Lemmas.EulerStructure.AddCycle
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.TorusPush

/-!
# The canonical correspondence on the triangulated torus

On the torus triangulated by the grid a combinatorial Euler structure, given by an Euler chain
through the barycentres, corresponds to the class of the winding field with winding numbers `n`
exactly when `(n 1, -n 0)` is the displacement of the chain plus a constant.

## Main results

* `SmoothEulerStructure.exists_mk_barycentre`: every Euler structure of the triangulated torus is
  represented by an Euler chain through the barycentres.
* `SmoothEulerStructure.exists_isCanonical_iff_displacement`: the criterion.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex Manifold
  Manifold.FlatTorus

noncomputable section

namespace SmoothEulerStructure

attribute [local instance] torusGridCW finite_torusGridCW Manifold.FlatTorus.connectedSpace

/-- Every Euler structure of the triangulated torus is represented by an Euler chain whose
points are the barycentres of the simplices. -/
theorem exists_mk_barycentre (e' : EulerStructure (FlatTorus 2)) :
    ∃ ξ : EulerChain (FlatTorus 2), EulerStructure.mk ξ = e' ∧
      ∀ j, ξ.point j = torusGridTriangulation.barycentre j.2.down.1 j.2.down.2.1 := by
  obtain ⟨ξ₀, -, -, hξ₀, -⟩ := exists_eulerChain_torusGridTriangulation
  obtain ⟨h, hh⟩ := (EulerStructure.mk ξ₀).exists_vadd_eq e'
  exact ⟨ξ₀.addCycle (EulerStructure.cycleOfClass h), hh, hξ₀⟩

/-- **The correspondence on the triangulated torus.**  There are constants `K` such that an
Euler chain `ξ` through the barycentres corresponds to the winding field with winding numbers
`n` exactly when `n 0 = K 0 - D ξ 1` and `n 1 = K 1 + D ξ 0`, for a displacement `D`; and for
every chain there is such an `n`. -/
theorem exists_isCanonical_iff_displacement
    {D : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 →ₗ[ℤ]
        EuclideanSpace ℝ (Fin 2)} (hD : IsDisplacement D) :
    ∃ K : Fin 2 → ℝ, ∀ ξ : EulerChain (FlatTorus 2),
      (∀ j, ξ.point j = torusGridTriangulation.barycentre j.2.down.1 j.2.down.2.1) →
      (∀ n : Fin 2 → ℤ, IsCanonical (𝓡 2) torusGridTriangulation (EulerStructure.mk ξ)
          (mk (windingField n) (isRelativeVectorField_windingField n)) ↔
        ((n 0 : ℝ) = K 0 - D ξ.chain 1 ∧ (n 1 : ℝ) = K 1 + D ξ.chain 0)) ∧
      ∃ n : Fin 2 → ℤ, (n 0 : ℝ) = K 0 - D ξ.chain 1 ∧ (n 1 : ℝ) = K 1 + D ξ.chain 0 := by
  classical
  obtain ⟨K, hK⟩ := exists_winding_eq_displacement hD
  obtain ⟨d₀, hd₀⟩ := exists_eulerChain_displacement hD
  have hcells1 : ∀ n (i : cell (Set.univ : Set (FlatTorus 2)) n),
      ∃ s ∈ torusGridTriangulation.complex.faces, s.card = n.succ ∧
        closedCell n i = torusGridTriangulation.simplex s := by
    rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  have hcells2 : ∀ s ∈ torusGridTriangulation.complex.faces,
      ∃ (n : ℕ) (i : cell (Set.univ : Set (FlatTorus 2)) n),
        s.card = n.succ ∧ closedCell n i = torusGridTriangulation.simplex s := by
    intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  -- two chains with the same points and the same displacement have the same Euler structure
  have heq : ∀ ξ η : EulerChain (FlatTorus 2), ξ.point = η.point → D ξ.chain = D η.chain →
      EulerStructure.mk ξ = EulerStructure.mk η := by
    intro ξ η hp hd
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hp
      (hD.mem_boundariesOne _ ?_ ?_))
    · rw [map_sub, ξ.d_chain, η.d_chain, hp, sub_self]
    · rw [map_sub, hd, sub_self]
  -- two chains with the same points differ in displacement by an integer vector
  have hint : ∀ ξ η : EulerChain (FlatTorus 2), ξ.point = η.point →
      ∃ k : Fin 2 → ℤ, D ξ.chain = D η.chain + WithLp.toLp 2 fun i => (k i : ℝ) := by
    intro ξ η hp
    obtain ⟨k, hk⟩ := hD.exists_int (ξ.chain - η.chain) (by
      rw [map_sub, ξ.d_chain, η.d_chain, hp, sub_self])
    exact ⟨k, by rw [← hk, map_sub, add_sub_cancel]⟩
  -- the data of every displacement give corresponding structures
  have hdata : ∀ k : Fin 2 → ℤ, ∃ (ξ : EulerChain (FlatTorus 2)) (n : Fin 2 → ℤ),
      (∀ j, ξ.point j = torusGridTriangulation.barycentre j.2.down.1 j.2.down.2.1) ∧
      D ξ.chain = d₀ + WithLp.toLp 2 (fun i => (k i : ℝ)) ∧
      ((n 0 : ℝ) = K 0 - D ξ.chain 1 ∧ (n 1 : ℝ) = K 1 + D ξ.chain 0) ∧
      IsCanonical (𝓡 2) torusGridTriangulation (EulerStructure.mk ξ)
        (mk (windingField n) (isRelativeVectorField_windingField n)) := by
    intro k
    obtain ⟨ξ, φ, c, hpt, hφ, hζ, hc, hc0, hout, hdisp⟩ := hd₀ k
    have hu := isRelativeVectorField_flatTorus_two hc hc0
    obtain ⟨n, hn⟩ := exists_homologous_windingField hu
    refine ⟨ξ, n, hpt, hdisp, hK ξ φ c n hpt hφ hζ hc hc0 hout hn,
      isCanonical_iff_exists_ball.2 ⟨⟨le_rfl, fun _ hs => torusGridHomeomorph_smooth 1 hs⟩,
        hcells1, hcells2, ξ, rfl, ?_, φ, hφ, hζ, _, hu, Quotient.sound hn, ?_⟩⟩
    · rintro ⟨m, ⟨t⟩⟩ s hs hcell
      obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
        ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
      exact ⟨torusGridTriangulation.barycentreCoord t.1 t.2.1, fun i => rfl,
        (hpt ⟨m, ⟨t⟩⟩).symm⟩
    · intro s hs g hg y hy hA L hL
      show c _ = _
      rw [hout _ hA]
      have h := torusGridSingularCoeff_eq hs hg y hy hL
      rw [hg y hy] at h
      exact h
  refine ⟨K, fun ξ hpt => ?_⟩
  -- there are data with the displacement of `ξ`
  obtain ⟨ξ₀, -, hpt₀, hd₀', -, -⟩ := hdata 0
  have hp0 : ξ.point = ξ₀.point := funext fun j => (hpt j).trans (hpt₀ j).symm
  obtain ⟨k, hk⟩ := hint ξ ξ₀ hp0
  obtain ⟨η, m, hptη, hdη, hm, hη⟩ := hdata k
  have hηξ : D η.chain = D ξ.chain := by
    rw [hdη, hk, hd₀']
    congr 1
    have h0 : WithLp.toLp 2 (fun i => (((0 : Fin 2 → ℤ) i : ℤ) : ℝ)) =
        (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i
      simp
    rw [h0, add_zero]
  have hmk : EulerStructure.mk η = EulerStructure.mk ξ :=
    heq η ξ (funext fun j => (hptη j).trans (hpt j).symm) hηξ
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩, m, hηξ ▸ hm⟩
  · obtain ⟨-, -, -, ξ', hξ', hbary, φ, hφ, hζ, u, hu, hmku, hcan⟩ :=
      isCanonical_iff_exists_ball.1 h
    have hpt' : ∀ j, ξ'.point j =
        torusGridTriangulation.barycentre j.2.down.1 j.2.down.2.1 := by
      rintro ⟨m', ⟨t⟩⟩
      obtain ⟨y, hy, hyx⟩ :=
        hbary ⟨m', ⟨t⟩⟩ t.1 t.2.1 (TriangulationB.closedCell_cwComplex t)
      rw [← hyx]
      exact congrArg torusGridTriangulation.toHomeomorph (Subtype.ext (funext hy))
    let c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2) := fun q => u q
    have hout : ∀ q, q ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        c q = torusGridSingularCoeff q := by
      intro q hq
      obtain ⟨y, rfl⟩ := torusGridTriangulation.toHomeomorph.surjective q
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
      obtain ⟨g, hg, hcd, -⟩ := torusGridHomeomorph_smooth 1 hs
      have hdiff := ((hcd _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      have h1 := hcan s hs g hg y hys hq _ hdiff
      have h2 := torusGridSingularCoeff_eq hs hg y hys hdiff
      rw [hg y hys] at h2
      exact h1.trans h2.symm
    have hdd := hK ξ' φ c n hpt' hφ hζ (continuous_tangentBundle_snd.comp hu.1) hu.2.1 hout
      (Quotient.exact hmku)
    -- equal structures have equal displacements
    have hp : ξ'.point = ξ.point := funext fun j => (hpt' j).trans (hpt j).symm
    obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero (ξ'.chain - ξ.chain) (by
      rw [map_sub, ξ'.d_chain, ξ.d_chain, hp, sub_self])
    have he : ξ.addCycle z = ξ' := EulerChain.eq_of_chain_eq (by
      show ξ.chain + _ = ξ'.chain
      rw [hz]
      abel)
    obtain ⟨w, hw⟩ := EulerStructure.iCycles_mem_range_d_of_mk_addCycle_eq
      (ξ := ξ) (z := z) (by rw [he, hξ'])
    have hsame : D ξ'.chain = D ξ.chain := by
      rw [← sub_eq_zero, ← map_sub, ← hz, ← hw, hD.map_d]
    rwa [hsame] at hdd
  · have hn : n = m := by
      rw [hηξ] at hm
      funext i
      fin_cases i
      · exact_mod_cast (h.1.trans hm.1.symm : (n 0 : ℝ) = m 0)
      · exact_mod_cast (h.2.trans hm.2.symm : (n 1 : ℝ) = m 1)
    subst hn
    rw [← hmk]
    exact hη

/-- The coordinate loops of the torus are cycles. -/
theorem exists_iCycles_eq_coordSimplex (j : Fin 2) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).iCycles 1).hom z =
          simplexChain (coordSimplex j 0) :=
  exists_cycles_of_d_eq_zero _ (by rw [d_simplexChain_one, coordSimplex_vertex, sub_self])

end SmoothEulerStructure
