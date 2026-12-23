/-
The grid complex with several variables on a component is the minus complex of a torus diagram.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.MinusRectangle
import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramComplex

/-!
# The grid complex as a minus complex, with several pairs on a component

For a grid diagram `G` and any columns `u i`, the grid complex, the variable `i` acting as that of
the column `u i`, is the minus complex of the torus diagram of the transpose of `G`, the variable
`i` acting as that of the row of the `O` of this column (Manolescu, Ozsváth and Sarkar,
Theorem 3.3).

## Main results

* `ComparisonTheorems.LinkGrading.exists_data_filteredQuasiIsomorphicAlong_gridPointed`.
-/

noncomputable section

namespace ComparisonTheorems.LinkGrading

open Set HeegaardFloer MvPolynomial FloerAnalysis FloerAnalysis.Link
open FloerAnalysis.Grid (horizontal vertical whitePoint gridGenerators squareCentre)
open _root_.Grid (State Diagram)
open scoped Manifold ContDiff

variable {k n r : ℕ}

/-- **The grid complex is the minus complex of the torus diagram of the transpose**, for a path
with the differential of the grid. -/
theorem exists_filteredQuasiIsomorphicAlong_gridPointed (G : Diagram n) (u : Fin k → Fin n)
    (e : G.Component ≃ Fin r)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hJ : ∀ x y : State n,
      minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G.transpose) J
          (Finsupp.single (gridGenerators n x) 1) (gridGenerators n y) =
        G.transpose.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) y) :
    ∃ eT : G.transpose.Component ≃ Fin r,
      (∀ i, eT (G.transpose.comp (G.O i)) = e (G.comp i)) ∧
      _root_.Grid.FilteredQuasiIsomorphicAlong
        (fun i : Fin k => Pi.single (e (G.comp (u i))) (1 : ℚ)) u (G.O ∘ u)
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s : Fin r → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (e c))
        (G.gridDifferential (ZMod 2) fun _ => 1)
        (maslovPiece (gridMaslov G.transpose))
        (alexanderLevel (fun i => eT (G.transpose.comp i)) (gridAlexander G.transpose eT))
        (minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G.transpose)
          J) := by
  classical
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨ε, hε⟩ := G.exists_equiv_component_transpose
  obtain ⟨T⟩ := _root_.Grid.nonempty_signAssignment n
  obtain ⟨Φ, hsmul, hd, hM, hA⟩ := Diagram.exists_linearEquiv_of_inv (k := ZMod 2) (G := G)
    (G' := G.transpose) rfl rfl T T
  refine ⟨ε.symm.trans e, fun i => by rw [← hε]; simp, ?_⟩
  set d := minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G.transpose) J
  let Ψ : (State n →₀ MvPolynomial (Fin n) (ZMod 2)) ≃ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)) →₀
        MvPolynomial (Fin n) (ZMod 2)) := Finsupp.domLCongr (gridGenerators n)
  have hΨ : ∀ c x, Ψ c (gridGenerators n x) = c x := fun c x => by
    simp [Ψ, Finsupp.equivMapDomain_apply]
  have hdG : ∀ H : Diagram n, H.gridDifferential (ZMod 2) (fun _ => 1) =
      H.differential (ZMod 2) T.sign := fun H => by
    rw [H.gridDifferential_of_two_eq_zero (ZMod 2) _ h2]
    exact H.differential_eq_of_two_eq_zero h2 _ _
  have hΨd : ∀ c, Ψ (G.transpose.gridDifferential (ZMod 2) (fun _ => 1) c) = d (Ψ c) := fun c => by
    have : Ψ.toLinearMap ∘ₗ G.transpose.gridDifferential (ZMod 2) (fun _ => 1) =
        d ∘ₗ Ψ.toLinearMap := by
      refine Finsupp.lhom_ext fun x p => ?_
      rw [← Finsupp.smul_single_one x p, map_smul, map_smul]
      congr 1
      refine Finsupp.ext fun g => ?_
      obtain ⟨y, rfl⟩ := (gridGenerators n).surjective g
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΨ]
      rw [show Ψ (Finsupp.single x 1) = Finsupp.single (gridGenerators n x) 1 by
        simp [Ψ]]
      exact (hJ x y).symm
    exact LinearMap.congr_fun this c
  let φ : (State n →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)) →₀
        MvPolynomial (Fin n) (ZMod 2)) := Ψ.toAddEquiv.toAddMonoidHom.comp
          Φ.toLinearMap.toAddMonoidHom
  have hφ : ∀ v, φ v = Ψ (Φ v) := fun v => rfl
  have hφd : ∀ v, φ (G.gridDifferential (ZMod 2) (fun _ => 1) v) = d (φ v) := fun v => by
    rw [hφ, hφ, hdG, hd, ← hdG, hΨd]
  have hgrade : ∀ k v, φ v ∈ maslovPiece (gridMaslov G.transpose) k ↔
      v ∈ G.maslovPiece (ZMod 2) k := fun k v => by
    rw [← hM k v, hφ, FloerAnalysis.MinusLaws.mem_maslovPiece_iff,
      G.transpose.mem_maslovPiece_iff, (gridGenerators n).surjective.forall]
    simp only [hΨ, gridMaslov, Equiv.symm_apply_apply]
  have hlevel : ∀ (s : Fin r → ℚ) v,
      φ v ∈ alexanderLevel (fun k => (ε.symm.trans e) (G.transpose.comp k))
          (gridAlexander G.transpose (ε.symm.trans e)) s ↔
        v ∈ G.alexanderFiltration (ZMod 2) fun c => s (e c) := fun s v => by
    rw [← hA (fun c => s (e c)) (fun c => s ((ε.symm.trans e) c))
        (fun i => by rw [← hε]; simp) v,
      hφ, FloerAnalysis.MinusLaws.mem_alexanderLevel_iff, G.transpose.mem_alexanderFiltration_iff,
      (gridGenerators n).surjective.forall]
    refine forall_congr' fun x => forall_congr' fun m => imp_congr (by rw [hΨ]) ?_
    refine ((ε.symm.trans e).surjective.forall).trans (forall_congr' fun c => ?_)
    simp [gridAlexander, Diagram.columns]
  have hinj : Function.Injective φ := Ψ.injective.comp Φ.injective
  have hsurj : ∀ b, ∃ a, φ a = b := fun b => ⟨Φ.symm (Ψ.symm b), by simp [hφ]⟩
  refine _root_.Grid.FilteredQuasiIsomorphicAlong.of_map
    (gA := fun c : Fin n => Pi.single (e (G.comp c)) (1 : ℚ)) ?_ (fun _ => rfl) φ (fun p v => ?_)
    (fun k v hv => (hgrade k v).2 hv) (fun s v hv => (hlevel s v).2 hv) hφd
    (fun s a ha _ ⟨b, hb, hdb⟩ => ?_) fun s b hb hdb => ?_
  · rw [hdG]
    exact G.isFilteredComplex_labelled e (T.isSignFunction (ZMod 2))
  · rw [hφ, hφ, hsmul, negVars_eq_id, rename_rename, map_smul]
  · obtain ⟨a', rfl⟩ := hsurj b
    rw [← hφd] at hdb
    exact ⟨a', (hlevel s a').1 hb, hinj hdb⟩
  · obtain ⟨a, rfl⟩ := hsurj b
    refine ⟨a, (hlevel s a).1 hb, hinj ?_, 0, zero_mem _, by simp⟩
    rw [hφd, hdb, map_zero]

/-- **The grid complex is the minus complex of a torus diagram**, for some data and a generic
path. -/
theorem exists_data_filteredQuasiIsomorphicAlong_gridPointed (hn : n ≠ 0) (G : Diagram n)
    (u : Fin k → Fin n) (e : G.Component ≃ Fin r) :
    ∃ A : AnalyticData (gridPointed G.transpose hn).D, A.HoldsForGenericPath fun J =>
      ∃ (M : (gridPointed G.transpose hn).D.Generator → ℤ)
        (A' : (gridPointed G.transpose hn).D.Generator → Fin r → ℚ),
        (gridPointed G.transpose hn).IsRelativeGrading (fun i => e (G.comp (G.O.symm i))) M A' ∧
        _root_.Grid.FilteredQuasiIsomorphicAlong
          (fun i : Fin k => Pi.single (e (G.comp (u i))) (1 : ℚ)) u (G.O ∘ u)
          (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
          (fun s : Fin r → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (e c))
          (G.gridDifferential (ZMod 2) fun _ => 1) (maslovPiece M)
          (alexanderLevel (fun i => e (G.comp (G.O.symm i))) A')
          ((gridPointed G.transpose hn).differential J) := by
  obtain ⟨A, hA⟩ := Grid.exists_analyticData G.transpose hn
  have hmark : ∀ i j : Fin n, squareCentre n i j ∈ (A.marked : Set AngleTorus) := fun i j => by
    rw [hA]
    exact ⟨(i, j), rfl⟩
  have hindex := fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ
  obtain ⟨U, hU, hUd, hUP⟩ := Grid.holdsForGenericPath_minusDifferential_eq G.transpose hn hindex
    counts_in_nice_diagrams_polygonDomain A hmark
  refine ⟨A, U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨eT, heT, hqi⟩ := exists_filteredQuasiIsomorphicAlong_gridPointed G u e (hUP J hJ)
  have hcomp : (fun i => eT (G.transpose.comp i)) = fun i => e (G.comp (G.O.symm i)) :=
    funext fun i => by rw [← heT, Equiv.apply_symm_apply]
  rw [hcomp] at hqi
  refine ⟨gridMaslov G.transpose, gridAlexander G.transpose eT, ?_, hqi⟩
  have hrel := isRelativeGrading_gridPointed G.transpose hn (fun x y φ =>
    (hindex (Grid.torusDiagram G.transpose hn) (Grid.gridGenerators n x)
      (Grid.gridGenerators n y) φ).2.2) eT
  rwa [hcomp] at hrel

end ComparisonTheorems.LinkGrading
