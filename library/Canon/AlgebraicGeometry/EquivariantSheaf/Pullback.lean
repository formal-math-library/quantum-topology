/-
Pullback of sheaves along equivariant morphisms.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived

/-!
# Pullback along equivariant morphisms

For an equivariant morphism `φ : X ⟶ Y` of diagrams of graded rings, the pullback of a module on
`Y` has as sections on an open `U` of `X` the extension of scalars of its sections on `φ.base U`.
It is the tensor product over the category of opens and weights of `Y` with the bimodule
`φ.bimodule`: at opens and weights `A` of `Y` and `B` of `X` the functions on `B.pos` of weight
`B.wt - A.wt` if `φ.base B.pos` lies in `A.pos`, and zero otherwise.

## Main definitions

* `GradedRingDiagram.Map.bimodule`: the bimodule of a morphism.
* `GradedRingDiagram.derivedPullback`: the derived pullback.
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace Map

variable (φ : Map X Y)

/-- The functions on `B.pos` of weight `B.wt - A.wt`, zero unless `φ.base B.pos` lies in
`A.pos`. -/
def homTo (A : Y.Site) (B : X.Site) : Submodule ℂ (X.ring B.pos) where
  carrier := {f | f ∈ X.piece B.pos (B.wt - A.wt) ∧ (¬A.pos ≤ φ.base B.pos → f = 0)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun hn => by rw [h.2 hn, h'.2 hn, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun hn => by rw [h.2 hn, smul_zero]⟩

open scoped Classical in
/-- Restriction to `B'.pos` followed by multiplication. -/
def resMul {B B' : X.Site} (g : B ⟶ B') : X.ring B.pos →ₗ[ℂ] X.ring B'.pos :=
  if h : B.pos ≤ B'.pos then LinearMap.mulRight ℂ g.1 ∘ₗ (X.res h).toLinearMap else 0

theorem resMul_apply {B B' : X.Site} (g : B ⟶ B') (h : B.pos ≤ B'.pos) (f : X.ring B.pos) :
    resMul g f = X.res h f * g.1 := by
  rw [resMul, dif_pos h]
  rfl

theorem resMul_mem {A : Y.Site} {B B' : X.Site} (g : B ⟶ B') {f : X.ring B.pos}
    (hf : f ∈ φ.homTo A B) : resMul g f ∈ φ.homTo A B' := by
  by_cases h : B.pos ≤ B'.pos
  · rw [resMul_apply g h]
    refine ⟨?_, fun hn => ?_⟩
    · rw [show B'.wt - A.wt = (B.wt - A.wt) + (B'.wt - B.wt) by ring]
      exact mul_mem_piece (res_mem_piece h hf.1) g.2.1
    · rw [hf.2 fun h' => hn (h'.trans (φ.base_monotone h)), map_zero, zero_mul]
  · rw [resMul, dif_neg h]
    exact zero_mem _

open scoped Classical in
/-- The pullback of a morphism `A' ⟶ A` of opens and weights of `Y` to an open of `X`. -/
def pullFun {A' A : Y.Site} (h : A' ⟶ A) (U : P) : X.ring U :=
  if hA : A.pos ≤ φ.base U then φ.app U (Y.res hA h.1) else 0

theorem pullFun_of_le {A' A : Y.Site} (h : A' ⟶ A) {U : P} (hA : A.pos ≤ φ.base U) :
    φ.pullFun h U = φ.app U (Y.res hA h.1) :=
  dif_pos hA

theorem pullFun_mul_mem {A' A : Y.Site} (h : A' ⟶ A) {B : X.Site} {f : X.ring B.pos}
    (hf : f ∈ φ.homTo A B) : φ.pullFun h B.pos * f ∈ φ.homTo A' B := by
  by_cases hA : A.pos ≤ φ.base B.pos
  · rw [φ.pullFun_of_le h hA]
    refine ⟨?_, fun hn => ?_⟩
    · rw [show B.wt - A'.wt = (A.wt - A'.wt) + (B.wt - A.wt) by ring]
      exact mul_mem_piece (φ.app_mem_piece (res_mem_piece hA h.2.1)) hf.1
    · rw [h.2.2 fun h' => hn (h'.trans hA), map_zero, map_zero, zero_mul]
  · rw [hf.2 hA, mul_zero]
    exact zero_mem _

/-- The functions to an open and weight of `X` from `A`, as a module on `X`. -/
def bimoduleObj (A : Y.Site) : X.Modules where
  obj :=
    { obj := fun B => ModuleCat.of ℂ (φ.homTo A B)
      map := fun g => ModuleCat.ofHom
        ((resMul g).restrict fun _ hf => φ.resMul_mem g hf)
      map_id := fun B => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
        show resMul (𝟙 B) f.1 = f.1
        rw [resMul_apply _ le_rfl, X.res_self]
        exact mul_one _
      map_comp := fun {B B' B''} g g' => ModuleCat.hom_ext <| LinearMap.ext fun f =>
        Subtype.ext <| by
          show resMul (g ≫ g') f.1 = resMul g' (resMul g f.1)
          by_cases h₁ : B.pos ≤ B'.pos
          · by_cases h₂ : B'.pos ≤ B''.pos
            · rw [resMul_apply _ (h₁.trans h₂), resMul_apply g h₁, resMul_apply g' h₂,
                map_mul, X.res_trans, mul_assoc]
              refine congrArg _ ?_
              exact Site.compVal_eq (fun hn => absurd h₁ hn) _ h₂
            · rw [show g' = 0 from Subtype.ext (g'.2.2 h₂), Limits.comp_zero]
              simp [resMul, h₂]
          · rw [show g = 0 from Subtype.ext (g.2.2 h₁), Limits.zero_comp]
            by_cases h : B.pos ≤ B''.pos
            · rw [resMul_apply _ h]
              simp only [resMul, h₁, dite_false, LinearMap.zero_apply, map_zero]
              exact mul_zero _
            · simp [resMul, h, h₁] }
  property := fun B B' r g g' => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
    show resMul (r • g + g') f.1 = r • resMul g f.1 + resMul g' f.1
    by_cases h : B.pos ≤ B'.pos
    · simp only [resMul_apply _ h]
      show X.res h f.1 * (r • g.1 + g'.1) = _
      rw [mul_add, mul_smul_comm]
    · simp [resMul, h]

/-- **The bimodule of a morphism**: the tensor product with it is pullback.

See more: standard textbooks -/
def bimodule : RightModule.PreBimodule ℂ Y.Site X.Site where
  obj A := φ.bimoduleObj A.unop
  map {A A'} h := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        ((LinearMap.mulLeft ℂ (φ.pullFun h.unop B.pos)).restrict fun _ hf =>
          φ.pullFun_mul_mem h.unop hf)
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
        show φ.pullFun h.unop B'.pos * resMul g f.1 = resMul g (φ.pullFun h.unop B.pos * f.1)
        by_cases hB : B.pos ≤ B'.pos
        · rw [resMul_apply g hB, resMul_apply g hB, map_mul]
          by_cases hA : A.unop.pos ≤ φ.base B.pos
          · rw [φ.pullFun_of_le _ hA, φ.pullFun_of_le _ (hA.trans (φ.base_monotone hB)),
              φ.natural hB, Y.res_trans, mul_assoc]
          · rw [f.2.2 hA]
            simp
        · simp [resMul, hB] }
  map_id A := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun f => Subtype.ext <| by
      show φ.pullFun (𝟙 A.unop) B.pos * f.1 = f.1
      by_cases hA : A.unop.pos ≤ φ.base B.pos
      · rw [φ.pullFun_of_le _ hA]
        show φ.app _ (Y.res hA 1) * f.1 = _
        rw [map_one, map_one, one_mul]
      · rw [f.2.2 hA, mul_zero]
  map_comp {A A' A''} h h' := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      show φ.pullFun (h'.unop ≫ h.unop) B.pos * f.1 =
        φ.pullFun h'.unop B.pos * (φ.pullFun h.unop B.pos * f.1)
      by_cases hA : A.unop.pos ≤ φ.base B.pos
      · by_cases h1 : A'.unop.pos ≤ A.unop.pos
        · rw [φ.pullFun_of_le _ hA, φ.pullFun_of_le _ hA, φ.pullFun_of_le _ (h1.trans hA),
            ← mul_assoc]
          refine congrArg (· * f.1) ?_
          rw [← map_mul, show (h'.unop ≫ h.unop).1 = Y.res h1 h'.unop.1 * h.unop.1 from
            Site.compVal_eq h'.unop.2.2 _ h1, map_mul, Y.res_trans]
        · rw [show h.unop = 0 from Subtype.ext (h.unop.2.2 h1), Limits.comp_zero]
          simp only [φ.pullFun_of_le _ hA]
          show φ.app _ (Y.res hA 0) * f.1 = _ * (φ.app _ (Y.res hA 0) * f.1)
          simp
      · rw [f.2.2 hA]
        simp

instance : RightModule.IsLinearBimodule φ.bimodule where
  map_linear A' A r h h' := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      show φ.pullFun (r • h + h') B.pos * f.1 =
        r • (φ.pullFun h B.pos * f.1) + φ.pullFun h' B.pos * f.1
      by_cases hA : A.pos ≤ φ.base B.pos
      · simp only [φ.pullFun_of_le _ hA]
        show φ.app _ (Y.res hA (r • h.1 + h'.1)) * f.1 = _
        rw [map_add, map_add, map_smul, map_smul, add_mul, smul_mul_assoc]
      · rw [f.2.2 hA]
        simp

end Map

/-- **Derived pullback along an equivariant morphism**: the derived tensor product with the
bimodule of the morphism.  On an open `U` of the source it is the derived extension of scalars
from the functions on `φ.base U` to those on `U`, keeping weights.  It is computed by the two-sided
bar complex, which resolves a module by sums of free modules, for complexes bounded or not.

See more: standard textbooks
Convention: the derived pullback is the derived extension of scalars on each open of the cover; it is defined on the derived category of all modules, with no boundedness assumed. -/
def derivedPullback (φ : Map X Y) :
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  HomologicalComplex₂.derivedTotalisation (RightModule.bar φ.bimodule)
    (RightModule.isInvertedBy_totalisation_bar φ.bimodule)

instance (φ : Map X Y) : (derivedPullback φ).CommShift ℤ := by
  unfold derivedPullback
  infer_instance

instance (φ : Map X Y) : (derivedPullback φ).IsTriangulated := by
  unfold derivedPullback
  infer_instance

end AlgebraicGeometry.GradedRingDiagram

end
