/-
A rational class of the projective plane with self-pairing one.
-/
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Kirby.ProjectivePlaneSignature

/-!
# The rational form of the projective plane

For the complex orientation of the projective plane the class dual to the line pairs with itself
to one in the rational intersection form on chains.

## Main results

* `Kirby.ProjectivePlane.exists_selfPairing_eq_one`
-/

open scoped Manifold
open Set Function Module AlgebraicTopology

noncomputable section

namespace Kirby.ProjectivePlane

/-- **The self-pairing of the class dual to the line.** -/
theorem exists_selfPairing_eq_one
    (hO : IsOrientation fun (z : singularChain ProjectivePlane 4) x =>
      Manifold.IsLocalCycleAt orientation z x) :
    ∃ h : singularCohomologyB ℚ ProjectivePlane ℚ 2,
      Oriented.selfPairing hO (k := 2) rfl h h = 1 := by
  obtain ⟨o, ho⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  set g := singularChainPush 2 (line isLinePair_infinity) μ with hg
  -- the rational cocycle
  let D : singularChain ProjectivePlane 3 →ₗ[ℤ] singularChain ProjectivePlane 2 :=
    singularChainBoundary ProjectivePlane 3
  let G : ℤ × singularChain ProjectivePlane 3 →ₗ[ℤ] singularChain ProjectivePlane 2 :=
    (LinearMap.toSpanSingleton ℤ (singularChain ProjectivePlane 2) g).coprod D
  let f : ℤ × singularChain ProjectivePlane 3 →ₗ[ℤ] ℚ :=
    (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.fst ℤ _ _)
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℚ) G f (by
    rintro ⟨n, w⟩ hk
    have hk' : n • g + singularChainBoundary ProjectivePlane 3 w = 0 := hk
    change (n : ℚ) = 0
    by_contra hn
    refine zsmul_line_ne_boundary hμ (n := n) (fun h => hn (by rw [h, Int.cast_zero])) (-w) ?_
    rw [map_neg, ← hg]
    exact (neg_eq_of_add_eq_zero_left hk'))
  have he' : ∀ (n : ℤ) w, e (n • g + singularChainBoundary ProjectivePlane 3 w) = (n : ℚ) :=
    fun n w => LinearMap.congr_fun he (n, w)
  let φ : singularCochain ProjectivePlane ℚ 2 := cochainOfLinearMap e
  have hφ : singularCoboundary ℚ ProjectivePlane ℚ 2 φ = 0 := funext fun τ => by
    rw [singularCoboundary_cochainOfLinearMap_apply]
    simpa using he' 0 (Finsupp.single τ 1)
  have hφg : Finsupp.linearCombination ℤ φ g = 1 := by
    rw [linearCombination_cochainOfLinearMap]
    simpa using he' 1 0
  -- its real cochain is cohomologous to the two cocycles on the lines
  have hR : singularCoboundary ℝ ProjectivePlane ℝ 2 (realCochain φ) = 0 := by
    rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hφ]
    funext τ
    simp
  have hRg : Finsupp.linearCombination ℤ (realCochain φ) g = 1 := by
    rw [realCochain, linearCombination_comp_addMonoidHom, hφg]
    simp
  obtain ⟨a, ha, hav, haμ⟩ := exists_cocycle_isVanishingOn_affine hμ 0
  obtain ⟨b, hb, hbv, hbμ⟩ := exists_cocycle_isVanishingOn_affine hμ 1
  obtain ⟨η, hη⟩ := exists_coboundary_eq_sub hμ hR ha (hRg.trans haμ.symm)
  obtain ⟨η', hη'⟩ := exists_coboundary_eq_sub hμ hR hb (hRg.trans hbμ.symm)
  -- the value of `a ∪ b` on a fundamental cycle
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace orientation
    (n := 4) finrank_euclideanSpace_fin
  have hzc := hz.boundary_eq_zero
  have hval : ∀ {χ : singularCochain ProjectivePlane ℝ 2} {c c' : singularChain ProjectivePlane 2}
      {w : singularChain ProjectivePlane 3}, singularCoboundary ℝ ProjectivePlane ℝ 2 χ = 0 →
      singularChainBoundary ProjectivePlane 3 w = c - c' →
      Finsupp.linearCombination ℤ χ c = Finsupp.linearCombination ℤ χ c' := by
    intro χ c c' w hχ hw
    have h1 : Finsupp.linearCombination ℤ χ (singularChainBoundary ProjectivePlane 3 w) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hχ, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    rwa [hw, map_sub, sub_eq_zero] at h1
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_front hμ.boundary_eq_zero
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_back hμ.boundary_eq_zero
  have haf := (hval ha hw₁).trans haμ
  have hbb := (hval hb hw₂).trans ((hval hb hw₁).trans hbμ)
  have hbox := singularChainBoundary_boxChain_mem boxMap (A := affine 0) (B := affine 1)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_zero h
      rw [h0, h1] at hq
      norm_num at hq)
    (fun q hq => by
      by_contra h
      obtain ⟨h0, h1⟩ := boxMap_notMem_affine_one h
      rw [h0, h1] at hq
      norm_num at hq)
  have hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) z = 1 := by
    rw [(linearCombination_cochainCup_eq_of_homologousRel (isOpen_affine 0) (isOpen_affine 1)
      compl_origin_subset ha hb hav hbv (by rw [hzc]; exact Submodule.zero_mem _) hbox
      (homologousRel_fundamentalCycle_boxChain hz)).1]
    exact linearCombination_cochainCup_boxMap hμ ho ha hb hav hbv haf hbb
  have hsq : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (realCochain φ) (realCochain φ)) z = 1 := by
    have e1 : cochainCup (LinearMap.mul ℝ ℝ) 2 2 (realCochain φ) (realCochain φ) =
        cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b +
          cochainCup (LinearMap.mul ℝ ℝ) 2 2 a (singularCoboundary ℝ ProjectivePlane ℝ 1 η') +
          cochainCup (LinearMap.mul ℝ ℝ) 2 2 (singularCoboundary ℝ ProjectivePlane ℝ 1 η)
            (realCochain φ) := by
      rw [← map_add, hη', add_sub_cancel, ← LinearMap.add_apply, ← map_add, hη, add_sub_cancel]
    have h0 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 a
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η')) z = 0 :=
      linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hzc η' ha
    have h0' : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η) (realCochain φ)) z = 0 :=
      linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hzc η hR
    rw [e1, linearCombination_add_cochain, linearCombination_add_cochain, hab,
      show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η')) z = 0 from h0,
      show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ ProjectivePlane ℝ 1 η) (realCochain φ)) z = 0 from h0']
    norm_num
  have hcast : (realCochain (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ φ) :
      singularCochain ProjectivePlane ℝ 4) =
      cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 (realCochain φ) (realCochain φ) := by
    funext σ
    simp [realCochain, cochainCupAux_apply]
  have hsqQ : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ φ) z = 1 := by
    have h : Finsupp.linearCombination ℤ
        (realCochain (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ φ)) z = 1 := by
      rw [hcast]
      exact hsq
    rw [realCochain, linearCombination_comp_addMonoidHom] at h
    exact (Rat.cast_inj (α := ℝ)).1 (by simpa using h)
  have hmem : φ ∈ singularCocyclesB ℚ ProjectivePlane ℚ 2 := mem_singularCocycles_iff.2 hφ
  refine ⟨cocycleClass hmem, ?_⟩
  rw [Oriented.selfPairing_mk_eq hO rfl hmem hmem isCompact_univ
    (fun σ hσ => by
      rw [compl_univ] at hσ
      exact (hσ (stdSimplex.vertex 0)).elim)
    (z := z) ⟨by rw [hzc]; exact Submodule.zero_mem _,
      fun x _ => hz.2.2 x BoundarylessManifold.isInteriorPoint⟩]
  exact hsqQ

end Kirby.ProjectivePlane
