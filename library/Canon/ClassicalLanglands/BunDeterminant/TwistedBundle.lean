import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.DetCohomology
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle

/-!
# Twisted bundles of families of torsors

For a scheme `C` and an affine group `G = Spec H` over a field `k`, a representation `V` of `G` and
a module `L` on `C`, a family `P` of `G`-bundles on `C` over `S` has a bundle `V_P ⊗ L` on `C × S`,
compatibly with maps of families.

## Main definitions

* `ClassicalLanglands.Bun.twistedBundle`: the bundle `V_P ⊗ L` of a family `P`.
* `ClassicalLanglands.Bun.twistedBundleComparison`: its comparison map along a map of families.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- The map `C × S' → C × S` over a map `φ : S' → S` is the one of determinants of cohomology. -/
theorem whiskerLeft_left_eq_totalMap {S S' : Over (Spec (CommRingCat.of k))} (φ : S' ⟶ S) :
    (C ◁ φ).left = totalMap C.hom φ := by
  apply Limits.pullback.hom_ext <;> simp [totalMap]
  · exact (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _).symm

/-- The bundle `V_P ⊗ L` on `C × S` of a family `P` of `G`-bundles over `S`, a representation `V`
of `G` and a module `L` on `C`, pulled back to `C × S`.

See more: glc-i-construction-functor p.11
See more: beilinson-drinfeld-hitchin p.149 -/
def twistedBundle (V : FDComod.{u, u} k H) (L : C.left.Modules)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (DetCohomology.Total C.hom P.base).Modules :=
  Scheme.Modules.tensorObj (P.torsor.associatedBundle V)
    ((Scheme.Modules.pullback (pullback.fst C.hom P.base.hom)).obj L)

variable {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- Along a map of families the actions on the total spaces correspond. -/
theorem schemeAct_comp_hom (φ : a ⟶ b) :
    a.torsor.schemeAct ≫ φ.map.hom.left =
      productMap (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left a.torsor.proj.left
        (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) ≫ b.torsor.schemeAct := by
  have h : a.torsor.act.left ≫ φ.map.hom.left =
      (lift (fst a.torsor.tot _ ≫ φ.map.hom) (snd a.torsor.tot _)).left ≫ b.torsor.act.left := by
    rw [← Over.comp_left, φ.map.act_hom, Over.comp_left]
  simp only [SchemeTorsor.schemeAct]
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  apply Limits.pullback.hom_ext <;> simp
  all_goals repeat' first
    | erw [Category.assoc]
    | erw [pullback.lift_fst]
    | erw [pullback.lift_snd]
    | erw [pullback.lift_fst_assoc]

/-- Along a map of families `φ`, the comparison `(1 × φ)^* V_P → V_{P'}` of associated bundles. -/
def associatedBundleMap (V : FDComod.{u, u} k H) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).obj (b.torsor.associatedBundle V) ⟶
      a.torsor.associatedBundle V :=
  (Scheme.Modules.pullbackCongr (whiskerLeft_left_eq_totalMap φ.base)).inv.app _ ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app V)

/-- Along a map of families, the comparison of the bundles `V_P ⊗ L`. -/
def twistedBundleComparison (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).obj (twistedBundle V L b) ⟶
      twistedBundle V L a :=
  Scheme.Modules.tensorPullback (totalMap C.hom φ.base) _ _ ≫
    Scheme.Modules.tensorMap (associatedBundleMap V φ)
      ((Scheme.Modules.pullbackComp (totalMap C.hom φ.base)
          (pullback.fst C.hom b.base.hom)).hom.app L ≫
        (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).hom.app L)

end ClassicalLanglands.Bun

end
