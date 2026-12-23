import Canon.Export.Surgery.ExistsChainBoundaryEqTubeBoundary.Statements
import Canon.Bridge.Proofs.Export.Surgery.LongitudeChain
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Proof that framed longitudes bound in the link complement
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Export

/-- A sum of morphisms of modules is applied term by term. -/
private theorem hom_sum_apply {M N : ModuleCat.{0} ℤ} {k : ℕ} (g : Fin k → (M ⟶ N)) (z : M) :
    (∑ i, g i).hom z = ∑ i, (g i).hom z := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- The boundary of the chain complex of finitely supported functions on singular simplices is the
alternating sum of the faces. -/
private theorem hom_d_eq_singularChainBoundary (X : Type) [TopologicalSpace X] (m : ℕ)
    (z : AlgebraicTopology.singularChain X (m + 1)) :
    (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (m + 1) m).hom z =
      singularChainBoundary X (m + 1) z := by
  have key : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (m + 1) m =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom
        (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).δ i)) :=
    AlternatingFaceMapComplex.obj_d_eq _ m
  rw [key]
  simp only [singularChainBoundary, LinearMap.sum_apply]
  exact hom_sum_apply (M := ModuleCat.of ℤ (AlgebraicTopology.singularChain X (m + 1)))
    (N := ModuleCat.of ℤ (AlgebraicTopology.singularChain X m))
    (fun i => (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom
      (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).δ i))) z

/-- Longitudes with signed multiples of meridians bound in the link complement.

Route: the meridian of each component links it `± 1` times and no other, so the cycle has
linking number zero with every component and bounds in the complement: this is
`Canon.SpatialFramedLink.exists_chain_boundary_eq_tubeBoundary`, read in period `2π` by
`Export.LongitudeChain.exists_chain` and on finitely supported functions by
`AlgebraicTopology.otherChainEquiv`; the linking numbers in the sphere are those in space by
`Knot.Link.sphereLinkingNumber_toSphere`. -/
theorem exists_chain_boundary_eq_tubeBoundary_proved {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube L.toLink)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, P 0 t = L.toLink i t) ∧ (∀ t, P 1 t = T i (t, 1)) ∧
        P.linkingNumber 0 1 = L.framing i) :
    let X := TopCat.of (EuclideanSpace ℝ (Fin 3))
    let Δ : Type := stdSimplex ℝ (Fin 2)
    ∃ ε : Fin n → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ i (r : ℝ), 0 < r →
      ∃ (S : (TopCat.toSSet.obj X) _⦋2⦌ →₀ ℤ) (l : (TopCat.toSSet.obj X) _⦋1⦌)
        (m : Fin n → (TopCat.toSSet.obj X) _⦋1⦌),
        (∀ s : Δ, TopCat.toSSetObjEquiv X (op ⦋1⦌) l s =
          T i (2 * Real.pi * s.1 1, (r : ℂ))) ∧
        (∀ j (s : Δ), TopCat.toSSetObjEquiv X (op ⦋1⦌) (m j) s =
          T j (0, (r : ℂ) * Complex.exp (((2 * Real.pi * s.1 1 : ℝ) : ℂ) * Complex.I))) ∧
        (∀ σ ∈ S.support,
          Set.range (TopCat.toSSetObjEquiv X (op ⦋2⦌) σ) ⊆ (L.toLink.carrier)ᶜ) ∧
        (((TopCat.singularChainComplexOver ℤ).obj X).d 2 1).hom S =
          Finsupp.single l 1 + ∑ j, Finsupp.single (m j)
            (ε j * L.toSphere.toLink.linkingMatrix L.toSphere.framing i j) := by
  have hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i := fun i => by
    obtain ⟨P, h0, h1, hl⟩ := hT i
    rw [← hl]
    congr 1
    refine Knot.Link.ext fun j t => ?_
    fin_cases j
    · exact (T.corePair_zero i t).trans (h0 t).symm
    · exact ((T.corePair_one i t).trans rfl).trans (h1 t).symm
  obtain ⟨ε, hε, h⟩ := LongitudeChain.exists_chain T hf
  refine ⟨ε, fun j => mul_self_eq_one_iff.1 (hε j), fun i r hr => ?_⟩
  obtain ⟨S', hS'⟩ := h i r hr
  let ι := Canon.subtypeInclusion (L.toLink.carrierᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  have hb : Canon.singularBoundary _ 1 (Canon.pushChain ι 2 S') = _ :=
    (Canon.singularBoundary_pushChain_eq_iff S' _).2 hS'
  set S := (otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 2).symm (Canon.pushChain ι 2 S')
  refine ⟨S, SingularSimplex.ofMap (ι.comp (Canon.pathSimplex (LongitudeChain.longitude T i hr))),
    fun j => SingularSimplex.ofMap
      (ι.comp (Canon.pathSimplex (LongitudeChain.meridian T j hr))),
    fun s => congrFun (congrArg DFunLike.coe (SingularSimplex.toMap_ofMap _)) s,
    fun j s => (congrFun (congrArg DFunLike.coe (SingularSimplex.toMap_ofMap _)) s).trans ?_,
    fun σ hσ => ?_, ?_⟩
  · exact congrArg (fun w : ℂ => T j (0, (r : ℂ) * w)) (Circle.coe_exp _)
  · have hmem := (otherChainEquiv_symm_mem_iff (Canon.pushChain ι 2 S')).2
      (Canon.pushChain_mem ι (fun x => x.2) S')
    exact Set.range_subset_iff.2 ((mem_singularChainsIn_iff S).1 hmem σ hσ)
  · have hd := (otherChainEquiv_symm_boundary (Canon.pushChain ι 2 S')).symm.trans
      (congrArg (otherChainEquiv _ 1).symm hb)
    refine (hom_d_eq_singularChainBoundary _ 1 S).trans (hd.trans ?_)
    simp only [map_add, map_sum, map_zsmul, Canon.pushChain_toChain, otherChainEquiv_symm_apply,
      chainOfOther_toChain, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    congr 2
    rw [LongitudeChain.matrix, Knot.Link.linkingMatrix, Matrix.of_apply]
    split_ifs
    · rfl
    · exact (Knot.Link.sphereLinkingNumber_toSphere L.toLink i j).symm

end Export

end
