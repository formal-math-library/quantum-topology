/-
Excision from descent along disks.
-/
import Canon.HomologyTheories.Proofs.Descent.DiscLike
import Canon.HomologyTheories.Proofs.Descent.OpenCoverColimit
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.InfinityCat.NerveHomotopy

/-!
# Excision from descent along disks

At a collar-gluing with finitary pieces, the preimages of the disc-like open subsets of `[-1, 1]`
are finitary open subsets, closed under intersections, and every finite set of points of the
manifold lies in one of them.  So a symmetric monoidal functor whose values have descent along
disks sends their cocone to a colimit cocone: it satisfies ⊗-excision.

## Main results

* `HomologyTheories.coneChain_preimageDiagram`
* `HomologyTheories.isExcisive_of_hasDiskDescent`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits TopologicalSpace
open FactorizationHomology InfinityCat

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {M : Mfld.{u} n} {f : C(M, ℝ)} (hf : IsCollarGluing n f)

/-- The finitary open subset of `M` over a disc-like subset. -/
abbrev preimageOpen (t : CollarSets n f) : FinitaryOpens M :=
  ⟨CollarSets.preimage hf t, CollarSets.isFinitaryManifold_preimage hf t⟩

/-- The diagram of preimages of the disc-like subsets among the open subsets of `M`. -/
abbrev preimageDiagram : CollarSets n f ⥤ OpensOver M where
  obj t := (preimageOpen hf t).toOver
  map a := homOfLE (toOver_le (CollarSets.preimage_mono hf (leOfHom a)))

/-- The cylinder of the diagram of preimages below `M` is the nerve of the cocone of
inclusions. -/
theorem coneChain_preimageDiagram :
    ((CollarSets.nerveIso n f).hom ▷ Δ[1] ≫
        SSet.coneChain (preimageDiagram hf) (⊤ : OpensOver M) (fun _ ↦ le_top)) ≫ opensChains M =
      InfinityCat.nerveCocone (IsExcisive.preimageCocone n f) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨U, t⟩ ↦ ?_
  let τ := fun i ↦ (SSet.stdSimplex.objEquiv t).toOrderHom i
  let a : IsExcisive.DiscLikeIndex n f → Fin 2 → OpensOver M := fun V j ↦
    if j = 0 then (preimageDiagram hf).obj ((CollarSets.ofIndex n f).obj V) else ⊤
  let P := transformationFunctor (IsExcisive.preimageCocone n f).ι
  have hobj : ∀ V j, (opensFunctor M).obj (a V j) = P.obj (j, V) := fun V j ↦ by
    fin_cases j <;> rfl
  have hmap : ∀ {V V' : IsExcisive.DiscLikeIndex n f} (g : V ⟶ V') {j j'}
      (hj : j ⟶ j') (h : a V j ⟶ a V' j'),
      (opensFunctor M).map h ≍ P.map ((hj, g) : (j, V) ⟶ (j', V')) := by
    intro V V' g j j' hj h
    fin_cases j <;> fin_cases j'
    · exact heq_of_eq (Category.id_comp ((IsExcisive.preimageFunctor n f).map g)).symm
    · exact heq_of_eq (Category.comp_id ((IsExcisive.preimageCocone n f).ι.app V)).symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom hj) (by decide)
    · exact heq_of_eq (Eq.trans ((opensFunctor M).map_id (⊤ : OpensOver M))
        (Category.id_comp (𝟙 (IsExcisive.preimageCocone n f).pt)).symm)
  exact CategoryTheory.Functor.hext (fun i ↦ hobj (U.obj i) (τ i)) fun i i' φ ↦
    hmap (U.map φ) (homOfLE ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ)))
      (homOfLE (SSet.ite_le_ite ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ))
        ((preimageDiagram hf).map ((CollarSets.ofIndex n f).map (U.map φ))).le le_top))

/-- With descent along disks the preimages of all disc-like subsets of `[-1, 1]` form a
colimit. -/
theorem HasDiskDescent.isColimitCylinder_preimageDiagram {Y : SSet.{u + 1}}
    [SSet.Quasicategory Y] {G : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ Y}
    (h : HasDiskDescent G M)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    SSet.IsColimitCylinder
      (SSet.coneChain (preimageDiagram hf) (⊤ : OpensOver M) (fun _ ↦ le_top) ≫ opensValues G M)
      ((opensValues G M).app _ (SSet.elementVertex (⊤ : OpensOver M))) :=
  h.isColimitCylinder_cover (T := CollarSets n f) (preimageOpen hf)
    (fun a ↦ CollarSets.preimage_mono hf (leOfHom a)) ⊤ (fun _ ↦ le_top)
    (fun _ hS _ ↦ CollarSets.exists_subset_preimage hf h₁ h₂ h₀ hS)
    fun _ _ hV ↦ CollarSets.isWeakEquivalence_above hf h₁ h₂ h₀ hV

/-- **Excision from descent.**  A symmetric monoidal functor on finitary manifolds whose values
have descent along disks at every manifold satisfies ⊗-excision. -/
theorem isExcisive_of_hasDiskDescent {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] {F : MfldOp.{u} n ⟶ V}
    (hF : IsSymMonFunctor (MfldOp.proj.{u} n) q F)
    (hdesc : ∀ M : Mfld.{u} n, HasDiskDescent (underlyingMap F hF.1) M) :
    IsExcisive n q F := by
  refine ⟨hF, fun M f hgl h₁ h₂ h₀ ↦ ?_⟩
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  let G := opensValues (underlyingMap F hF.1) M
  refine ⟨(CollarSets.nerveIso n f).hom ▷ Δ[1] ≫
    SSet.coneChain (preimageDiagram hgl) (⊤ : OpensOver M) (fun _ ↦ le_top) ≫ G,
    G.app _ (SSet.elementVertex (⊤ : OpensOver M)), ?_, ?_⟩
  · rw [← coneChain_preimageDiagram hgl]
    simp only [G, opensValues, Category.assoc, underlyingMap_ι]
    rw [← Category.assoc (opensMap M), opensMap_ι, Category.assoc]
  · exact isColimitCocone_iff_isColimitCylinder.2
      (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _
        ((hdesc M).isColimitCylinder_preimageDiagram hgl h₁ h₂ h₀))

end HomologyTheories

end
