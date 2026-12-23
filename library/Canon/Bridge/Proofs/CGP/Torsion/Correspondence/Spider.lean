/-
A spider in a ball in place of an Euler chain supported in it.
-/
import Canon.Lemmas.EulerStructure.Spider

/-!
# Spiders in a ball

A 1-chain carried by a contractible subset is homologous to the paths in the subset from a fixed
point to the points of its boundary, with their coefficients.  So an Euler chain carried by such
a subset is, up to a boundary, a spider whose arcs lie in it.

## Main results

* `Topology.CWComplex.EulerChain.exists_spider_in`: the spider.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicTopology Set

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- **An Euler chain carried by a contractible subset is homologous to a spider in it.**  The
points of the chain lie in the subset, and with any point `x` of it there are paths in it from
`x` to the points whose signed sum differs from the chain by a boundary. -/
theorem EulerChain.exists_spider_in (ξ : EulerChain X) {U : Set X} [ContractibleSpace U] {x : X}
    (hx : x ∈ U)
    (hξ : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f 1).hom ζ = ξ.chain) :
    ∃ γ : ∀ c, Path x (ξ.point c), (∀ c t, γ c t ∈ U) ∧
      ξ.chain - signedCellSum (fun c => simplexChain ((γ c).toContinuousMap.comp
          ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) ∈
        LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  classical
  obtain ⟨ζ, hζ⟩ := hξ
  let g : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let P : ∀ q : ↥U, Path (⟨x, hx⟩ : ↥U) q := fun q => PathConnectedSpace.somePath _ _
  let seg : ↥U → C(stdSimplex ℝ (Fin 2), X) := fun q => ((P q).map g.continuous).toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hseg : ∀ q, Set.range (seg q) ⊆ U := fun q => by
    rintro _ ⟨s, rfl⟩
    exact (P q _).2
  have hseg0 : ∀ q, seg q (stdSimplex.vertex 0) = x := fun q => by
    show ((P q).map g.continuous) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = x
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl, Path.source]
    rfl
  have hseg1 : ∀ q, seg q (stdSimplex.vertex 1) = q := fun q => by
    show ((P q).map g.continuous) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = q
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl, Path.target]
    rfl
  obtain ⟨K₀, hK₀⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 0)
    fun ρ => if h : ρ (stdSimplex.vertex 0) ∈ U then simplexChain (seg ⟨_, h⟩) else 0
  let K : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ]
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1 :=
    { toFun := K₀
      map_add' := map_add K₀
      map_smul' := fun n a => by
        simpa only [RingHom.id_apply, Int.cast_id, LinearMap.toAddMonoidHom_coe] using
          map_intCast_smul K₀.toAddMonoidHom ℤ ℤ n a }
  have hK : ∀ ρ : C(stdSimplex ℝ (Fin 1), X), K (simplexChain ρ) =
      if h : ρ (stdSimplex.vertex 0) ∈ U then simplexChain (seg ⟨_, h⟩) else 0 := hK₀
  let dX := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
  let gs := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g)).f 1).hom
  let R := LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
  have hpt : ∀ c, ξ.point c ∈ U := fun c => by
    by_contra hc
    obtain ⟨κc, hκc⟩ := exists_linearMap_simplexChain (X := X) (n := 0)
      fun ρ => if ρ (stdSimplex.vertex 0) = ξ.point c then 1 else 0
    have hcomp : (κc.comp dX).comp gs = 0 := by
      refine singularChain_linearMap_ext (R := ℤ) fun σ => ?_
      rw [show singularSimplexChain ℤ σ = simplexChain
        (TopCat.toSSetObjEquiv (TopCat.of ↥U) (Opposite.op (SimplexCategory.mk 1)) σ) by
          rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]]
      simp only [LinearMap.comp_apply, dX, gs, map_simplexChain, d_simplexChain_one, map_sub, hκc,
        LinearMap.zero_apply]
      have hne : ∀ q : ↥U, (q : X) ≠ ξ.point c := fun q h => hc (h ▸ q.2)
      erw [if_neg (hne _), if_neg (hne _)]
      exact sub_self _
    have h0 : κc (dX ξ.chain) = 0 := by rw [← hζ]; exact LinearMap.congr_fun hcomp ζ
    rw [show dX ξ.chain = _ from ξ.d_chain, ← LinearMap.toAddMonoidHom_coe,
      map_signedCellSum] at h0
    simp only [LinearMap.toAddMonoidHom_coe, hκc] at h0
    have he : ∀ c', (if (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c'))
        (stdSimplex.vertex 0) = ξ.point c then (1 : ℤ) else 0) = if c' = c then 1 else 0 :=
      fun c' => if_congr ξ.point_injective.eq_iff rfl rfl
    simp only [he, signedCellSum_ite_eq] at h0
    simp at h0
  refine ⟨fun c => (P ⟨ξ.point c, hpt c⟩).map g.continuous, fun c t => (P _ t).2, ?_⟩
  have hkey : R.mkQ.comp gs = R.mkQ.comp (K.comp (dX.comp gs)) := by
    let _ : Module ℤ (_ ⧸ R) := Submodule.Quotient.module R
    refine @singularChain_linearMap_ext ℤ _ _ _ _ _ _ (Submodule.Quotient.module R) _ _
      fun σ => ?_
    rw [show singularSimplexChain ℤ σ = simplexChain
      (TopCat.toSSetObjEquiv (TopCat.of ↥U) (Opposite.op (SimplexCategory.mk 1)) σ) by
        rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]]
    generalize TopCat.toSSetObjEquiv (TopCat.of ↥U) (Opposite.op (SimplexCategory.mk 1)) σ = τ
    obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_triangle U (seg (τ (stdSimplex.vertex 0)))
      (g.comp τ) (seg (τ (stdSimplex.vertex 1))) (hseg _)
      (by rintro _ ⟨s, rfl⟩; exact (τ s).2) (hseg _) (hseg1 _)
      ((hseg0 _).trans (hseg0 _).symm) (hseg1 _).symm
    simp only [LinearMap.comp_apply, dX, gs,
      map_simplexChain, d_simplexChain_one, map_sub, hK, ContinuousMap.const_apply,
      ContinuousMap.comp_apply, g, ContinuousMap.coe_mk]
    erw [dif_pos (Subtype.coe_prop _), dif_pos (Subtype.coe_prop _)]
    exact (Submodule.Quotient.eq R).2 ⟨w, hw.trans (by simp only [Subtype.coe_eta]; abel)⟩
  have h1 : ξ.chain - K (dX ξ.chain) ∈ R := by
    rw [← hζ]
    exact (Submodule.Quotient.eq R).1 (DFunLike.congr_fun hkey ζ)
  rw [show dX ξ.chain = _ from ξ.d_chain, ← LinearMap.toAddMonoidHom_coe, map_signedCellSum] at h1
  have he : (fun c => K.toAddMonoidHom
      (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c)))) =
      fun c => simplexChain (seg ⟨ξ.point c, hpt c⟩) :=
    funext fun c => (hK _).trans (dif_pos (hpt c))
  rw [he] at h1
  exact h1

end Topology.CWComplex
