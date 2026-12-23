/-
The potential family of a presentation that kills the vector of ones, read on the diagonal.
-/
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.KnotExteriorGamma
import Canon.Lemmas.Lescop.KernelLine

/-!
# The potential functions of a presentation on the diagonal

For a framed link of the sphere with linking matrix `E` and `E (1, …, 1) = 0` the value of Lescop's
formula is the sum of its potential family, numbered with one component as `none`, and the
numerator of the Alexander–Conway function on the diagonal is the sum that the algebra reads.

## Main results

* `Lescop.exists_diagonal_family`.
-/

noncomputable section

open AddMonoidAlgebra
open scoped Manifold Matrix
open Metric Finset

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The numerator of the whole link among those of its sublinks is the numerator of the link. -/
theorem _root_.Canon.Link.IsSublinkNumerator.eq_of_univ {M : Canon.Link}
    {q p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
    (hq : M.IsSublinkNumerator univ q)
    (hp : M.IsAlexanderConwayFunction (Canon.alexanderConwayValue p)) : q = p := by
  obtain ⟨p', hp', -, -, rfl⟩ := hq
  let e : Fin (M.sublink univ).numComponents ≃ Fin M.numComponents :=
    Equiv.ofBijective ((univ : Finset (Fin M.numComponents)).orderEmbOfFin rfl)
      ⟨((univ : Finset (Fin M.numComponents)).orderEmbOfFin rfl).injective, fun i => by
        have h := ((univ : Finset (Fin M.numComponents)).range_orderEmbOfFin rfl).ge (mem_univ i)
        exact h⟩
  rw [hp'.eq_mapDomain_of_isotopy e .refl (fun _ => .id) (fun _ _ => rfl) hp]
  refine AddMonoidAlgebra.ext ?_
  simp only [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
  refine Finsupp.mapDomain_comp.symm.trans
    ((Finsupp.mapDomain_congr (g := id) fun v _ => funext fun j => ?_).trans Finsupp.mapDomain_id)
  obtain ⟨i, rfl⟩ := e.surjective j
  exact (((univ : Finset (Fin M.numComponents)).orderEmbOfFin rfl).injective).extend_apply _ _ i

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 (k + 2)}

/-- **The family of a presentation that kills the vector of ones.** -/
theorem exists_diagonal_family (hE : L.toLink.linkingMatrix L.framing *ᵥ 1 = 0)
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 2)}
    (hiso : L.toLink.IsotopicB L₀.toSphere)
    {p : AddMonoidAlgebra ℤ (Fin L₀.toPeriodOne.numComponents → ℚ)}
    (hp : L₀.toPeriodOne.IsAlexanderConwayFunction (Canon.alexanderConwayValue p))
    {x : ℚ} (hx : IsFormulaValue L x) :
    ∃ (e : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (l : Fin (k + 1) → ℤ) (a : ℤ)
      (F : PotentialFamily (consMatrix e l a)),
      e.IsSymm ∧ (∀ i, ∑ j, e i j = -l i) ∧ a + ∑ i, l i = 0 ∧
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          (e.map (Int.cast : ℤ → ℝ)).negInertia ∧
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).rank =
          ((consMatrix e l a).map (Int.cast : ℤ → ℝ)).rank ∧
        mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) =
          lineHom (mapDomain (fun v => ∑ i, v i) p) ∧
        x = formulaSum (consMatrix e l a) F.zeta := by
  classical
  obtain ⟨M, f⟩ := L
  set E := M.linkingMatrix f with hEdef
  change E *ᵥ 1 = 0 at hE
  set e := (M.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc with he
  have hsub := linkingMatrix_submatrix_eq_consMatrix M f
  have hrows : ∀ i, ∑ j, E i j = 0 := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hE i
  have hcons : ∀ o, ∑ o', consMatrix e (lastLinking M) (f (Fin.last (k + 1))) o o' = 0 :=
      fun o => by
    rw [← hsub]
    exact (finSuccEquivLast.symm.sum_comp fun j => E (finSuccEquivLast.symm o) j).trans (hrows _)
  have hrow : ∀ i, ∑ j, e i j = -lastLinking M i := fun i => by
    have h := hcons (some i)
    simp [consMatrix, Fintype.sum_option] at h
    linarith
  have hlast : f (Fin.last (k + 1)) + ∑ i, lastLinking M i = 0 := by
    simpa [consMatrix, Fintype.sum_option] using hcons none
  obtain ⟨F₀, hF₀⟩ := L₀.toPeriodOne.exists_potentialFamily E fun i j hij =>
    (Knot.Link.linkingMatrix_apply_of_ne M f hij).trans ((hiso.sphereLinkingNumber_eq i j).trans
      (Knot.Link.sphereLinkingNumber_toSphere_eq_toPeriodOne L₀ hij))
  obtain ⟨F, hF⟩ := F₀.exists_comap finSuccEquivLast.symm.toEmbedding
    (consMatrix e (lastLinking M) (f (Fin.last (k + 1)))) fun i j _ => by
    rw [← hsub]
    rfl
  refine ⟨e, lastLinking M, f (Fin.last (k + 1)), F, Knot.Link.linkingMatrix_isSymm _ _, hrow,
    hlast, ?_, ?_, ?_, ?_⟩
  · rw [← negInertia_consMatrix_of_mulVec_one (Knot.Link.linkingMatrix_isSymm _ _) hrow hlast,
      ← hsub, ← Matrix.submatrix_map, Matrix.negInertia_submatrix_equiv]
  · rw [← hsub, ← Matrix.submatrix_map, Matrix.rank_submatrix]
  · have hpoly : F₀.poly univ = p :=
      Canon.Link.IsSublinkNumerator.eq_of_univ (hF₀ univ ⟨(0 : Fin (k + 2)), mem_univ _⟩).1 hp
    rw [hF, map_univ_equiv]
    erw [hpoly]
    simp only [lineHom, mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain,
      AddMonoidAlgebra.coeff_ofCoeff, ← Finsupp.mapDomain_comp]
    refine congrArg (fun q => AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain q p.coeff)) ?_
    funext v j
    simp only [Function.comp_apply, lineExponent_apply, mul_one]
    exact finSuccEquivLast.symm.sum_comp fun i => v i
  · obtain ⟨ζ, hζ, rfl⟩ := (isFormulaValue_iff_formulaSum _ _).1 hx
    have hdet : E.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨1, one_ne_zero, hE⟩
    have hsum : formulaSum (consMatrix e (lastLinking M) (f (Fin.last (k + 1)))) F.zeta =
        formulaSum E ζ := by
      refine formulaSum_conj finSuccEquivLast.symm (fun _ => 1) (fun _ => one_mul 1)
        (fun a b => by rw [← hsub]; simp [hEdef]) fun J hJ => ?_
      rw [PotentialFamily.zeta, hF, linkZeta_mapDomain_comp]
      exact (existsUnique_isZeta _ hJ.map.card_pos).unique
        (isZeta_sublink_of_hasZeta hiso hJ.map (hF₀ _ hJ.map).2) (hζ _ hJ.map)
    simp [hsum, ← hEdef, hdet]

end Lescop

end
