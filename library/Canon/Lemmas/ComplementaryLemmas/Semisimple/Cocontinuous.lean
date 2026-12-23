import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Functors on semisimple categories

In an abelian category in which every monomorphism splits, every coequaliser is preserved by every
additive functor. So an additive functor that preserves small coproducts preserves all small
colimits. By Maschke's theorem this applies to the representations of a finite group whose order
is invertible.
-/

universe w v₁ v₂ u₁ u₂ u v

noncomputable section

open CategoryTheory Limits

namespace ComplementaryLemmas

section Abelian

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B]

/-- If every monomorphism splits, then for every morphism `d : X ⟶ Y` with cokernel `p` there are
`t : Y ⟶ X` and a section `s` of `p` with `t ≫ d + p ≫ s = 𝟙 Y`. -/
theorem exists_contraction (hA : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], IsSplitMono f) {X Y : A}
    (d : X ⟶ Y) : ∃ (t : Y ⟶ X) (s : cokernel d ⟶ Y),
      t ≫ d + cokernel.π d ≫ s = 𝟙 Y ∧ s ≫ cokernel.π d = 𝟙 _ := by
  let e := Abelian.factorThruImage d
  let i := Abelian.image.ι d
  have hk := hA (kernel.ι e)
  have hi := hA i
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ (ShortComplex.exact_kernel e)
    (retraction (kernel.ι e)) (IsSplitMono.id _) inferInstance
  let τ := ShortComplex.Splitting.ofExactOfRetraction _
    (ShortComplex.exact_kernel (cokernel.π d)) (retraction i) (IsSplitMono.id _) inferInstance
  have h : (τ.r ≫ σ.s) ≫ d = τ.r ≫ i :=
    (congrArg ((τ.r ≫ σ.s) ≫ ·) (Abelian.image.fac d)).symm.trans (by
      rw [Category.assoc, ← Category.assoc σ.s]
      exact congrArg (τ.r ≫ ·) ((congrArg (· ≫ i) σ.s_g).trans (Category.id_comp i)))
  exact ⟨τ.r ≫ σ.s, τ.s, (congrArg (· + cokernel.π d ≫ τ.s) h).trans τ.id, τ.s_g⟩

/-- If every monomorphism of an abelian category splits, then every additive functor on it
preserves coequalisers. -/
theorem preservesCoequalizers_of_isSplitMono (F : A ⥤ B) [F.Additive]
    (hA : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], IsSplitMono f) :
    PreservesColimitsOfShape WalkingParallelPair F where
  preservesColimit {K} := by
    have (X Y : A) (f g : X ⟶ Y) : PreservesColimit (parallelPair f g) F := by
      obtain ⟨t, s, hts, hs⟩ := exists_contraction hA (f - g)
      have w : f ≫ cokernel.π (f - g) = g ≫ cokernel.π (f - g) := by
        rw [← sub_eq_zero, ← Preadditive.sub_comp, cokernel.condition]
      have hs' : F.map s ≫ F.map (cokernel.π (f - g)) = 𝟙 _ := by
        rw [← F.map_comp, hs, F.map_id]
      have hts' : F.map t ≫ F.map (f - g) + F.map (cokernel.π (f - g)) ≫ F.map s = 𝟙 _ := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, hts, F.map_id]
      have hc : IsColimit (Cofork.ofπ (cokernel.π (f - g)) w) :=
        Preadditive.isColimitCoforkOfCokernelCofork (colimit.isColimit _)
      refine preservesColimit_of_preserves_colimit_cocone hc ((isColimitMapCoconeCoforkEquiv F w).symm
        (Cofork.IsColimit.mk _ (fun c => F.map s ≫ c.π) (fun c => ?_) fun c m hm => ?_))
      · have h : F.map (f - g) ≫ c.π = 0 := by
          rw [F.map_sub, Preadditive.sub_comp, c.condition, sub_self]
        have := congrArg (· ≫ c.π) hts'
        rw [Preadditive.add_comp, Category.assoc, h, comp_zero, zero_add, Category.id_comp,
          Category.assoc] at this
        exact this
      · rw [← hm]
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) hs').trans
          (Category.id_comp m))).symm
    exact preservesColimit_of_iso_diagram F (diagramIsoParallelPair K).symm

/-- If every monomorphism of an abelian category splits, then an additive functor on it that
preserves small coproducts preserves all small colimits. -/
theorem preservesColimits_of_isSplitMono [HasCoproducts.{w} A] (F : A ⥤ B) [F.Additive]
    [∀ J, PreservesColimitsOfShape (Discrete.{w} J) F]
    (hA : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], IsSplitMono f) : PreservesColimitsOfSize.{w, w} F :=
  have := preservesCoequalizers_of_isSplitMono F hA
  preservesColimits_of_preservesCoequalizers_and_coproducts F

end Abelian

section Maschke

open scoped MonoidAlgebra

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]

/-- Maschke's theorem: every monomorphism of representations of a finite group splits if the order
of the group is invertible. -/
theorem isSplitMono_rep [NeZero (Nat.card G : k)] ⦃V W : Rep.{w} k G⦄ (f : V ⟶ W) [Mono f] :
    IsSplitMono f := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{w} (k := k) (G := G)
  have hf : Function.Injective (E.functor.map f).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_leftInverse_of_injective (E.functor.map f).hom
    (LinearMap.ker_eq_bot.mpr hf)
  let r : E.functor.obj W ⟶ E.functor.obj V := ModuleCat.ofHom g
  refine ⟨⟨⟨E.functor.preimage r, E.functor.map_injective ?_⟩⟩⟩
  rw [E.functor.map_comp, E.functor.map_preimage, E.functor.map_id]
  exact ModuleCat.hom_ext hg

end Maschke

end ComplementaryLemmas
