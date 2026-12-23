/-
Lemmas only: one signed triangle map keeps the groups of the levels, in both directions.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.Triangle.LevelPassage
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.HS.DiagramAssembly

/-!
# A move by one map

The signed triangle map of a move goes from the complex of one marked diagram to that of the other
and has its entries in a relation of generators along which the differences of levels agree.  So a
level function of the source gives one of the target that the map keeps.  If the map commutes with
the signed counts and is bijective in homology, the two diagrams have the same groups of levels.

If levels transfer in both directions, one map over one pair of paths out of every two generic
sets serves both directions, as each diagram has the same groups as itself.

## Main results

* `FarFloer.Signs.hasSameLineGroups_both_of_map`: both directions from one map.
* `FarFloer.Signs.hasSameLineGroups_both_of_triangleMap`: both directions from a triangle map.
-/

open Set Finsupp Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
open PointedDiagram
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A chain map with entries between equal levels that is bijective in homology gives isomorphic
groups of the levels. -/
theorem nonempty_lineGroup_addEquiv_of_map {P Q : MarkedDiagram} {A : AnalyticData P.1}
    {A' : AnalyticData Q.1}
    {o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper))}
    {o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
      (torus (range ∘ Q.1.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
    {L : P.1.Generator → ℤ} (hL : P.1.IsLevel P.2 L) {L' : Q.1.Generator → ℤ}
    (hL' : Q.1.IsLevel Q.2 L') {F : (Q.1.Generator →₀ ℤ) →ₗ[ℤ] (P.1.Generator →₀ ℤ)}
    (hF : ∀ x x', F (single x 1) x' ≠ 0 → L x' = L' x)
    (hcomm : F ∘ₗ blockedDifferential Q.2 o' J' = blockedDifferential P.2 o J ∘ₗ F)
    (hinj : ∀ a, blockedDifferential Q.2 o' J' a = 0 →
      F a ∈ LinearMap.range (blockedDifferential P.2 o J) →
        a ∈ LinearMap.range (blockedDifferential Q.2 o' J'))
    (hsurj : ∀ v, blockedDifferential P.2 o J v = 0 → ∃ a, blockedDifferential Q.2 o' J' a = 0 ∧
      v - F a ∈ LinearMap.range (blockedDifferential P.2 o J)) (b : ℤ) :
    Nonempty (lineGroup P.1 P.2 o J L b ≃+ lineGroup Q.1 Q.2 o' J' L' b) := by
  refine nonempty_lineGroup_addEquiv_of_supported hL hL' ?_
  have h := nonempty_supportedHomology_addEquiv_of_bijective_homology (c := 0)
    (blockedDifferential_single_mem o' J' hL') (blockedDifferential_single_mem o J hL)
    (fun x y hy => ?_) hcomm hinj hsurj b
  · rw [add_zero] at h
    exact ⟨h.some.symm⟩
  · rw [Finset.mem_coe, mem_support_iff] at hy
    show L y = L' x + 0
    rw [add_zero, hF x y hy]

/-- **Both directions from one map.**  Let levels of two rigid diagrams differ alike
along the pairs of `R` at joined ends on either side.  If every two generic sets of paths have a
pair over which, for one pair of systems, a chain map with entries in `R` is bijective in homology,
each diagram has the groups of the levels of the other. -/
theorem hasSameLineGroups_both_of_map {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) (R : Q.1.Generator → P.1.Generator → Prop)
    (htransfer : ∀ (L' : Q.1.Generator → ℤ) (B : P.1.Generator → ℤ) (x y : Q.1.Generator)
      (x' y' : P.1.Generator), Q.1.IsLevel Q.2 L' → P.1.IsLevel P.2 B → R x x' → R y y' →
        HS.Joined P.1 x' y' ∨ HS.Joined Q.1 x y → L' x - L' y = B x' - B y')
    (A : AnalyticData P.1) (A' : AnalyticData Q.1)
    (hmap : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
            (torus (range ∘ P.1.upper)))
          (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper)))
          (F : (Q.1.Generator →₀ ℤ) →ₗ[ℤ] (P.1.Generator →₀ ℤ)),
          (∀ x x', F (single x 1) x' ≠ 0 → R x x') ∧
          F ∘ₗ blockedDifferential Q.2 o' J' = blockedDifferential P.2 o J ∘ₗ F ∧
          (∀ a, blockedDifferential Q.2 o' J' a = 0 →
            F a ∈ LinearMap.range (blockedDifferential P.2 o J) →
              a ∈ LinearMap.range (blockedDifferential Q.2 o' J')) ∧
          ∀ v, blockedDifferential P.2 o J v = 0 →
            ∃ a, blockedDifferential Q.2 o' J' a = 0 ∧
              v - F a ∈ LinearMap.range (blockedDifferential P.2 o J)) :
    HasSameLineGroups P Q ∧ HasSameLineGroups Q P := by
  obtain ⟨B, hB⟩ := exists_isLevel hP.vanishes (Γ := ℤ)
  obtain ⟨B', hB'⟩ := exists_isLevel hQ.vanishes (Γ := ℤ)
  have hPP := hasSameLineGroups_self P hP
  have hQQ := hasSameLineGroups_self Q hQ
  refine ⟨hasSameLineGroups_of_generic_pair hPP hQQ A A' fun Good Good' hG hG' => ?_,
    hasSameLineGroups_of_generic_pair hQQ hPP A' A fun Good' Good hG' hG => ?_⟩
  · obtain ⟨J, J', hJ, hJ', o, o', F, hFR, hcomm, hinj, hsurj⟩ := hmap Good Good' hG hG'
    refine ⟨J, J', hJ, hJ', fun o₁ L' hL' => ?_⟩
    obtain ⟨L, hL, hval⟩ := HS.exists_isLevel_of_values
      (fun x => ⟨_, 0, isClassMultiplicity_refl x⟩) hB (fun x _ => L' x) (R := R)
      fun x x' y y' hx hy hj => htransfer L' B x y x' y' hL' hB hx hy (Or.inl hj)
    refine ⟨o, L, 0, hL, fun b => ?_⟩
    rw [add_zero]
    exact ⟨(nonempty_lineGroup_addEquiv_of_map hL hL' (fun x x' h => hval x x' (hFR x x' h))
      hcomm hinj hsurj b).some.trans (nonempty_lineGroup_addEquiv_system hQ o' o₁ J' hL' b).some⟩
  · obtain ⟨J, J', hJ, hJ', o, o', F, hFR, hcomm, hinj, hsurj⟩ := hmap Good Good' hG hG'
    refine ⟨J', J, hJ', hJ, fun o₁ L hL => ?_⟩
    obtain ⟨L', hL', hval⟩ := HS.exists_isLevel_of_values
      (fun x => ⟨_, 0, isClassMultiplicity_refl x⟩) hB' (fun x' _ => L x')
      (R := fun x' x => R x x') fun x' x y' y hx hy hj =>
        (htransfer B' L x y x' y' hB' hL hx hy (Or.inr hj)).symm
    refine ⟨o', L', 0, hL', fun b => ?_⟩
    rw [add_zero]
    exact ⟨(nonempty_lineGroup_addEquiv_of_map hL hL'
      (fun x x' h => (hval x' x (hFR x x' h)).symm) hcomm hinj hsurj b).some.symm.trans
        (nonempty_lineGroup_addEquiv_system hP o o₁ J hL b).some⟩

/-- The marked points of two rigid diagrams with the same lower circles lie off all circles. -/
theorem notMem_circleSet_of_isRigid {D : PointedDiagram} {z : Finset D.Surface}
    {a b c : Fin D.d → Circle → D.Surface} {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b}
    {hc : IsDiagramFamily D c} {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
    (hQ : IsRigid (withCircles ha hb hab) z) (hP : IsRigid (withCircles ha hc hac) z) :
    ∀ p ∈ range D.w ∪ (z : Set D.Surface), p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c := by
  rintro p (⟨i, rfl⟩ | hp)
  · exact ⟨ha.w_notMem i, hb.w_notMem i, hc.w_notMem i⟩
  · exact ⟨fun h => hQ.notMem_circleSet hp (Or.inl h),
      fun h => hQ.notMem_circleSet hp (Or.inr h), fun h => hP.notMem_circleSet hp (Or.inr h)⟩

/-- **Both directions from one triangle map** with entries on triangles through a generator with
free jumps. -/
theorem hasSameLineGroups_both_of_triangleMap {D : PointedDiagram} {z : Finset D.Surface}
    {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c) (hQ : IsRigid (withCircles ha hb hab) z)
    (hP : IsRigid (withCircles ha hc hac) z)
    {θ : SymmetricProductSpace D.Surface D.d} (hθb : θ ∈ torus (range ∘ b))
    (hθc : θ ∈ torus (range ∘ c)) (hθ : HasFreeJumps D z b c θ)
    (A : AnalyticData (withCircles ha hc hac)) (A' : AnalyticData (withCircles ha hb hab))
    (hmap : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ a)) (torus (range ∘ c)))
          (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
          (F : ((withCircles ha hb hab).Generator →₀ ℤ) →ₗ[ℤ]
            ((withCircles ha hc hac).Generator →₀ ℤ)),
          (∀ x x', F (single x 1) x' ≠ 0 → IsTriangleStep D z a b c θ x.1 x'.1) ∧
          F ∘ₗ blockedDifferential (D := withCircles ha hb hab) z o' J' =
            blockedDifferential (D := withCircles ha hc hac) z o J ∘ₗ F ∧
          (∀ v, blockedDifferential (D := withCircles ha hb hab) z o' J' v = 0 →
            F v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J) →
              v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hb hab) z o' J')) ∧
          ∀ v, blockedDifferential (D := withCircles ha hc hac) z o J v = 0 →
            ∃ u, blockedDifferential (D := withCircles ha hb hab) z o' J' u = 0 ∧
              v - F u ∈ LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J)) :
    HasSameLineGroups ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hb hab, z⟩ ∧
      HasSameLineGroups ⟨withCircles ha hb hab, z⟩ ⟨withCircles ha hc hac, z⟩ :=
  hasSameLineGroups_both_of_map (P := ⟨withCircles ha hc hac, z⟩)
    (Q := ⟨withCircles ha hb hab, z⟩) hP hQ (fun x x' => IsTriangleStep D z a b c θ x.1 x'.1)
    (fun _ _ _ _ _ _ hL' hB hx hy hj => level_sub_level_eq_of_isTriangleStep ha hb hc hab hbc hac
      (notMem_circleSet_of_isRigid hQ hP) hθb hθc hθ hx hy hL' hB hj) A A' hmap

end FarFloer.Signs

end
