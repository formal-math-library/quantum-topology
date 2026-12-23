/-
The top class of a model of the grid complex.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatTransfer
import Canon.Lemmas.Grid.FilteredGraded

/-!
# The top class through a filtered quasi-isomorphism with the grid complex

With the filtration forgotten the homology of the grid complex vanishes in positive degrees and
has a class of degree zero that the coefficient at the top state detects.  The same holds for
every filtered complex quasi-isomorphic to it: this is the normalisation of the Maslov grading
(Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.exists_top_class_and_bounds`: the two properties.
-/

noncomputable section

namespace FloerAnalysis.Link

open MvPolynomial

/-- A filtered complex quasi-isomorphic to the grid complex has its top class in degree zero. -/
theorem exists_top_class_and_bounds {m l : ℕ} (G : Grid.Diagram (m + 2))
    (start : Fin l → Fin (m + 2)) {Y : Type} [AddCommGroup Y]
    [Module (MvPolynomial (Fin l) (ZMod 2)) Y] {gradeY : ℤ → AddSubgroup Y}
    {levelY : (G.Component → ℚ) → Submodule (MvPolynomial (Fin l) (ZMod 2)) Y}
    {dY : Y →ₗ[MvPolynomial (Fin l) (ZMod 2)] Y}
    (hY : Grid.IsFilteredComplex (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
      gradeY levelY dY)
    (h : letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin (m + 2)) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2)))
        gradeY levelY dY) :
    (∃ c ∈ gradeY 0, dY c = 0 ∧ c ∉ LinearMap.range dY) ∧
      ∀ e : ℤ, 0 < e → ∀ c ∈ gradeY e, dY c = 0 → c ∈ LinearMap.range dY := by
  classical
  letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin (m + 2)) (ZMod 2)).toRingHom.toAlgebra
  have hd : G.gridDifferential (ZMod 2) (fun _ => 1) = G.differential (ZMod 2) fun _ => 1 := by
    rw [Grid.Diagram.gridDifferential,
      if_pos (show Grid.IsSignFunction (ZMod 2) (fun _ => (1 : ℤˣ)) from Or.inl rfl)]
  have hG := isFilteredComplex_gridComplex_along G start
  obtain ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  obtain ⟨sG, hsG⟩ := hG.exists_level_eq_top
  obtain ⟨sC, hsC⟩ := hC.exists_level_eq_top
  obtain ⟨sY, hsY⟩ := hY.exists_level_eq_top
  set s := sG ⊔ sC ⊔ sY with hs
  have memG : ∀ a, a ∈ (G.alexanderFiltration (ZMod 2) s).restrictScalars
      (MvPolynomial (Fin l) (ZMod 2)) := fun a => by
    have := hsG s (le_sup_left.trans le_sup_left)
    beta_reduce at this
    rw [this]
    trivial
  have memC : ∀ a, a ∈ levelC s := fun a => by
    rw [hsC s (le_sup_right.trans le_sup_left)]; trivial
  have memY : ∀ a, a ∈ levelY s := fun a => by
    rw [hsY s le_sup_right]; trivial
  refine ⟨?_, fun e he c hc hdc => ?_⟩
  · obtain ⟨z, hz, hdz, hz1⟩ := G.exists_cycle_topCoeff_eq_one
    obtain ⟨c, hc, hdc, b, -, hb⟩ := (hφ.2.2.2 s).2 z (memG z) (by
      change G.gridDifferential (ZMod 2) (fun _ => 1) z = 0
      rw [hd]
      exact hdz)
    obtain ⟨c₀, hc₀, hc₀e, hdc₀, r, -, hre, rfl⟩ := hC.exists_cycle_of_mem_level hc hdc 0
    refine ⟨ψ c₀, hψ.1 0 c₀ hc₀e, by rw [← hψ.2.2.1, hdc₀, map_zero], ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨c', -, rfl⟩ := (hψ.2.2.2 s).1 c₀ hc₀ hdc₀ ⟨y, memY y, hy⟩
    have hr : G.topCoeff (φ r) = 0 := by
      have hle : (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), gradeC j) ≤
          G.topCoeff.ker.comap φ.toAddMonoidHom :=
        iSup₂_le fun j hj x hx => G.topCoeff_eq_zero_of_ne hj (hφ.1 j x hx)
      exact hle hre
    have hb' : φ (dC c' + r) - z = G.differential (ZMod 2) (fun _ => 1) b := by
      rw [← hd]
      exact hb.symm
    have hφc : φ (dC c') = G.differential (ZMod 2) (fun _ => 1) (φ c') := by
      rw [hφ.2.2.1, ← hd]
      rfl
    have h1 := congrArg G.topCoeff hb'
    rw [map_sub, map_add, map_add, hφc, G.topCoeff_differential, G.topCoeff_differential, hr,
      hz1] at h1
    exact absurd h1 (by decide)
  · have hGe : ∀ a ∈ (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2)), a ∈ (G.maslovPiece (ZMod 2) e).toAddSubgroup →
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2))) a = 0 →
        ∃ a' ∈ (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin l) (ZMod 2)),
          ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
            (MvPolynomial (Fin l) (ZMod 2))) a' = a := fun a _ ha hda => by
      change G.gridDifferential (ZMod 2) (fun _ => 1) a = 0 at hda
      rw [hd] at hda
      obtain ⟨a', -, h'⟩ := G.exists_differential_eq he.le ha hda
        (G.topCoeff_eq_zero_of_ne he.ne' ha)
      refine ⟨a', memG a', ?_⟩
      change G.gridDifferential (ZMod 2) (fun _ => 1) a' = a
      rwa [hd]
    obtain ⟨b, -, hb⟩ := hψ.exists_boundary_of_source hC hY
      (hφ.exists_boundary_of_target hGe) c (memY c) hc hdc
    exact ⟨b, hb⟩

end FloerAnalysis.Link
