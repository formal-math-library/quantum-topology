/-
The grid complex is the minus complex of the torus diagram of its transpose.
-/
import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramBridge
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.FilteredRoof
import Canon.Lemmas.Grid.SymmetryFiltered

/-!
# The grid complex as a minus complex

When the minus differential of the torus diagram of the transpose of a grid diagram is the
differential of the grid complex of the transpose, reflecting in the diagonal and reading states
as points of the two tori is an isomorphism of the grid complex with `CF⁻`: it renames the
variable of the column `i` to that of the column `G.O i` of the transpose and keeps the Maslov
grading and the Alexander filtration (Manolescu, Ozsváth and Sarkar, Theorem 3.3).

## Main results

* `FloerAnalysis.Link.negVars_eq_id`: over two elements negating the variables does nothing.
* `FloerAnalysis.Link.exists_filteredQuasiIsomorphicAlong_gridPointed`: the comparison.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set HeegaardFloer MvPolynomial
open FloerAnalysis.Grid (horizontal vertical whitePoint gridGenerators)
open _root_.Grid (State Diagram)
open scoped Manifold ContDiff

variable {n l : ℕ}

/-- Over the field with two elements negating the variables is the identity. -/
theorem negVars_eq_id {σ : Type} (p : MvPolynomial σ (ZMod 2)) :
    _root_.Grid.negVars σ (ZMod 2) p = p := by
  refine (AlgHom.congr_fun (?_ : _root_.Grid.negVars σ (ZMod 2) = AlgHom.id (ZMod 2) _) p)
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [_root_.Grid.negVars_X, AlgHom.id_apply]
  exact CharTwo.neg_eq _

/-- **The grid complex is the minus complex of the torus diagram of the transpose**, for a path
with the differential of the grid. -/
theorem exists_filteredQuasiIsomorphicAlong_gridPointed (G : Diagram n)
    (start : Fin l → Fin n) (e : G.Component ≃ Fin l)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hJ : ∀ x y : State n,
      minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G.transpose) J
          (Finsupp.single (gridGenerators n x) 1) (gridGenerators n y) =
        G.transpose.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) y) :
    ∃ eT : G.transpose.Component ≃ Fin l,
      (∀ i, eT (G.transpose.comp (G.O i)) = e (G.comp i)) ∧
      _root_.Grid.FilteredQuasiIsomorphicAlong
        (fun i : Fin l => Pi.single (e (G.comp (start i))) (1 : ℚ)) start (G.O ∘ start)
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s : Fin l → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (e c))
        (G.gridDifferential (ZMod 2) fun _ => 1)
        (maslovPiece (gridMaslov G.transpose))
        (alexanderLevel (fun k => eT (G.transpose.comp k)) (gridAlexander G.transpose eT))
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
  have hlevel : ∀ (s : Fin l → ℚ) v,
      φ v ∈ alexanderLevel (fun k => (ε.symm.trans e) (G.transpose.comp k))
          (gridAlexander G.transpose (ε.symm.trans e)) s ↔
        v ∈ G.alexanderFiltration (ZMod 2) fun c => s (e c) := fun s v => by
    rw [← hA (fun c => s (e c)) (fun c => s ((ε.symm.trans e) c))
        (fun i => by rw [← hε]; simp) v,
      hφ, FloerAnalysis.MinusLaws.mem_alexanderLevel_iff, G.transpose.mem_alexanderFiltration_iff,
      (gridGenerators n).surjective.forall]
    refine forall_congr' fun x => forall_congr' fun m => imp_congr (by rw [hΨ]) ?_
    refine ((ε.symm.trans e).surjective.forall).trans (forall_congr' fun c => ?_)
    simp [gridAlexander, Diagram.columns, (ε.symm.trans e).injective.eq_iff]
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

end FloerAnalysis.Link
