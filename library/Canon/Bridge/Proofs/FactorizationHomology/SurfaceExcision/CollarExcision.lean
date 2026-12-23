import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.SurfaceExcision
import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.CollarReparam
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Excision at a collar-gluing, assembled

For a symmetric monoidal functor `G` on surfaces and a function `f` on a surface with a
trivialisation of its collar, the values of `G` on the preimages of the disc-like open subsets are
a pair of modules as soon as they are locally constant, and the cocone of the inclusions exhibits
the value on the surface as the relative tensor product as soon as its restriction to the subsets
that contain both end points is pulled back from a colimit cocone along the count of gaps.

## Main results

* `FactorizationHomology.Bridge.isModulePair_preimage`
* `FactorizationHomology.Bridge.exists_preimageCocone_lift`
* `FactorizationHomology.Bridge.isRelativeTensorProduct_preimage`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {G : (Mfld2Op.{u} s).1 ⟶ V}
  (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)

include hG

/-- At a trivialised collar the algebra of the collar and that of the gluing are a pair of a left
and a right module. -/
theorem isModulePair_preimage (M : Surface.{u} s) (f : C(M, ℝ))
    (hf : M.IsCollarGluing f) (Y : Type u) [TopologicalSpace Y]
    (g : M.collar hf ≃ₜ Y × ℝ) (hg : M.IsCollarTrivialization f g)
    (hB : IsE1Algebra q
      ((Mfld2Op.preimage (M.collar hf) Set.univ
        (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ))) (fun _ => Set.mem_univ _)).1.1 ≫ G))
    (hT : IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) q
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G)) :
    IsModulePair q
      ((Mfld2Op.preimage (M.collar hf) Set.univ
        (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ))) (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G) :=
  have := hB.1.isCoCartesianFibration.1
  ⟨hB, hT, Mfld2Op.areNaturallyEquivalentOver_preimage_collar hG.1 M f hf Y g hg⟩

/-- The cocone of the inclusions of the preimages lies in the underlying ∞-category, with the
value on the surface as its vertex. -/
theorem exists_preimageCocone_lift (M : Surface.{u} s) (J : Set ℝ) (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    ∃ (h : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = (Mfld2Op.preimage M J p hp).2.1 ≫ G ∧ ι₁ ≫ h = SSet.const x ∧
        x.1 = G.app _ (Mfld2Op.pt M) := by
  have hproj : ((Mfld2Op.preimage M J p hp).2.1 ≫ G) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hG.1, (Mfld2Op.preimage M J p hp).2.2.1, Mfld2Op.const_pt_comp_proj]
  have hx : G.app _ (Mfld2Op.pt M) ∈ (underlying q : V.Subcomplex).obj _ := by
    rw [InfinityCat.vertex_mem_fibre_iff]
    exact (congrArg (fun t => t.app _ (Mfld2Op.pt M)) hG.1).trans (Mfld2Op.proj_pt M)
  refine ⟨Subcomplex.lift _ (range_le_fibre q _ _ hproj), ⟨_, hx⟩, Subcomplex.lift_ι _ _, ?_, rfl⟩
  refine (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Mfld2Op.ofNerve s)
      (InfinityCat.ι₁_nerveCocone (Mfld2Op.preimage.cocone M p hp)))))).trans
    ((congrArg (· ≫ G) (SSet.const_comp _ _)).trans (SSet.const_comp _ _))

/-- The value on the surface is the relative tensor product when the restriction of the cocone of
inclusions to the subsets that contain both end points is pulled back from a colimit cocone
along the count of gaps. -/
theorem isRelativeTensorProduct_preimage (M : Surface.{u} s) (f : C(M, ℝ))
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) (B : (IntervalOp.{u} Set.univ).1 ⟶ V)
    (hpair : IsModulePair q B ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).1.1 ≫ G))
    (hbar : ∀ (h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).2.1 ≫ G →
      ι₁ ≫ h = SSet.const x →
      ∃ (bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
        (y : (underlying q : SSet.{u + 1}) _⦋0⦌), IsColimitCocone bar y ∧
          AreNaturallyEquivalent (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
            (IntervalOp.Disc.gapsMap ▷ Δ[1] ≫ bar)) :
    IsRelativeTensorProduct q B ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).1.1 ≫ G)
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).2.1 ≫ G) := by
  obtain ⟨h, x, hh, hx, -⟩ := exists_preimageCocone_lift hG M (Set.Icc (-1) 1) f hf
  refine ⟨hpair, ?_, h, x, hh, hx, hbar h x hh hx⟩
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Mfld2Op.ofNerve s)
      (InfinityCat.ι₀_nerveCocone (Mfld2Op.preimage.cocone M f hf)))))).trans rfl

end FactorizationHomology.Bridge
