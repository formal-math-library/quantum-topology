/-
The pullback tensored with a fixed module.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback

/-!
# The pullback tensored with a fixed module

For a morphism `φ : Z ⟶ X` and a module `P` on `Z` the functor `M ↦ φ⁺ M ⊗ P`, underived, is the
tensor product with one bimodule: from an open and weight `A` of `X` to `B` of `Z` it has the
sections of `P` on `B.pos` of weight `B.wt - A.wt` if `φ.base B.pos` lies in `A.pos`, and zero
otherwise.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.Map.tensorBimodule`: the bimodule.
* `AlgebraicGeometry.GradedRingDiagram.Map.pullTensor`: the functor.
-/

open CategoryTheory CategoryTheory.Linear Opposite

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

namespace Map

variable (φ : Map Z X) (P : Z.Modules)

/-- The sections of `P` on `B.pos` of weight `B.wt - A.wt`, zero unless `φ.base B.pos` lies in
`A.pos`. -/
def tensorSections (A : X.Site) (B : Z.Site) :
    Submodule ℂ (P.obj.obj ((Site.shiftWeight A.wt).obj B)) where
  carrier := {p | ¬A.pos ≤ φ.base B.pos → p = 0}
  add_mem' h h' := fun hn => by rw [h hn, h' hn, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' c _ h := fun hn => by rw [h hn, smul_zero]

theorem map_mem_tensorSections {A : X.Site} {B B' : Z.Site} (g : B ⟶ B')
    {p : P.obj.obj ((Site.shiftWeight A.wt).obj B)} (hp : p ∈ φ.tensorSections P A B) :
    P.obj.map ((Site.shiftWeight A.wt).map g) p ∈ φ.tensorSections P A B' := fun hn => by
  by_cases h : B.pos ≤ B'.pos
  · rw [hp fun h' => hn (h'.trans (φ.base_monotone h)), map_zero]
  · rw [show g = 0 from Subtype.ext (g.2.2 h), Functor.map_zero, Functor.map_zero]
    rfl

/-- The sections to an open and weight of `Z` from `A`, as a module on `Z`. -/
def tensorBimoduleObj (A : X.Site) : Z.Modules where
  obj :=
    { obj := fun B => ModuleCat.of ℂ (φ.tensorSections P A B)
      map := fun g => ModuleCat.ofHom
        ((P.obj.map ((Site.shiftWeight A.wt).map g)).hom.restrict
          fun _ hp => φ.map_mem_tensorSections P g hp)
      map_id := fun B => ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
        show P.obj.map ((Site.shiftWeight A.wt).map (𝟙 B)) p.1 = p.1
        rw [(Site.shiftWeight (X := Z) A.wt).map_id, P.obj.map_id]
        rfl
      map_comp := fun g g' => ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
        show P.obj.map ((Site.shiftWeight A.wt).map (g ≫ g')) p.1 =
          P.obj.map ((Site.shiftWeight A.wt).map g') (P.obj.map ((Site.shiftWeight A.wt).map g) p.1)
        rw [Functor.map_comp, Functor.map_comp]
        rfl }
  property := fun B B' r g g' => ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
    show P.obj.map ((Site.shiftWeight A.wt).map (r • g + g')) p.1 =
      r • P.obj.map ((Site.shiftWeight A.wt).map g) p.1 +
        P.obj.map ((Site.shiftWeight A.wt).map g') p.1
    rw [Functor.map_add, (Site.shiftWeight (X := Z) A.wt).map_smul, P.property]
    rfl

theorem pullFun_mem {A' A : X.Site} (h : A' ⟶ A) (B : Z.Site) :
    φ.pullFun h B.pos ∈ Z.piece B.pos (B.wt - A'.wt - (B.wt - A.wt)) := by
  rw [sub_sub_sub_cancel_left]
  by_cases hA : A.pos ≤ φ.base B.pos
  · rw [φ.pullFun_of_le h hA]
    exact φ.app_mem_piece (res_mem_piece hA h.2.1)
  · rw [pullFun, dif_neg hA]
    exact zero_mem _

/-- The pullback of a morphism of opens and weights of `X` to `B`, as one of `Z`. -/
def pullArrow {A' A : X.Site} (h : A' ⟶ A) (B : Z.Site) :
    (Site.shiftWeight A.wt).obj B ⟶ (Site.shiftWeight A'.wt).obj B :=
  Site.homMk le_rfl (φ.pullFun_mem h B)

theorem pullArrow_coe {A' A : X.Site} (h : A' ⟶ A) (B : Z.Site) :
    (φ.pullArrow h B).1 = φ.pullFun h B.pos :=
  rfl

theorem pullArrow_mem {A' A : X.Site} (h : A' ⟶ A) {B : Z.Site}
    {p : P.obj.obj ((Site.shiftWeight A.wt).obj B)} (hp : p ∈ φ.tensorSections P A B) :
    P.obj.map (φ.pullArrow h B) p ∈ φ.tensorSections P A' B := fun hn => by
  by_cases hA : A.pos ≤ φ.base B.pos
  · rw [show φ.pullArrow h B = 0 from Subtype.ext <| by
      rw [pullArrow_coe, φ.pullFun_of_le h hA, h.2.2 fun h' => hn (h'.trans hA), map_zero,
        map_zero]
      rfl, Functor.map_zero]
    rfl
  · rw [hp hA, map_zero]

theorem pullArrow_naturality {A' A : X.Site} (h : A' ⟶ A) {B B' : Z.Site} (g : B ⟶ B')
    (hA : A.pos ≤ φ.base B.pos) :
    φ.pullArrow h B ≫ (Site.shiftWeight A'.wt).map g =
      (Site.shiftWeight A.wt).map g ≫ φ.pullArrow h B' := by
  by_cases hB : B.pos ≤ B'.pos
  · refine Subtype.ext ((Site.compVal_eq (fun hn => absurd le_rfl hn) _ hB).trans
      (Eq.trans ?_ (Site.compVal_eq (fun hn => absurd hB hn) _ (le_refl B'.pos)).symm))
    rw [Site.shiftWeight_map_val, Site.shiftWeight_map_val, pullArrow_coe, pullArrow_coe,
      Z.res_self, φ.pullFun_of_le h hA, φ.pullFun_of_le h (hA.trans (φ.base_monotone hB)),
      φ.natural hB, X.res_trans, mul_comm]
  · rw [show g = 0 from Subtype.ext (g.2.2 hB)]
    simp

/-- **The bimodule of `M ↦ φ⁺ M ⊗ P`.** -/
def tensorBimodule : RightModule.PreBimodule ℂ X.Site Z.Site where
  obj A := φ.tensorBimoduleObj P A.unop
  map {A A'} h := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        ((P.obj.map (φ.pullArrow h.unop B)).hom.restrict fun _ hp => φ.pullArrow_mem P h.unop hp)
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
        show P.obj.map (φ.pullArrow h.unop B') (P.obj.map ((Site.shiftWeight A.unop.wt).map g) p.1) =
          P.obj.map ((Site.shiftWeight A'.unop.wt).map g) (P.obj.map (φ.pullArrow h.unop B) p.1)
        by_cases hA : A.unop.pos ≤ φ.base B.pos
        · rw [map_comp_elem, map_comp_elem, φ.pullArrow_naturality h.unop g hA]
        · rw [p.2 hA]
          simp }
  map_id A := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun p => Subtype.ext <| by
      show P.obj.map (φ.pullArrow (𝟙 A.unop) B) p.1 = p.1
      by_cases hA : A.unop.pos ≤ φ.base B.pos
      · rw [show φ.pullArrow (𝟙 A.unop) B = 𝟙 _ from Subtype.ext <| by
          rw [pullArrow_coe, φ.pullFun_of_le _ hA]
          show φ.app _ (X.res hA 1) = _
          rw [map_one, map_one]
          rfl, P.obj.map_id]
        rfl
      · rw [p.2 hA]
        simp
  map_comp {A A' A''} h h' := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
      show P.obj.map (φ.pullArrow (h'.unop ≫ h.unop) B) p.1 =
        P.obj.map (φ.pullArrow h'.unop B) (P.obj.map (φ.pullArrow h.unop B) p.1)
      by_cases hA : A.unop.pos ≤ φ.base B.pos
      · rw [map_comp_elem]
        refine congrArg (fun a => P.obj.map a p.1) (Subtype.ext ?_)
        refine Eq.trans ?_ (Site.compVal_eq (fun hn => absurd le_rfl hn) _ (le_refl B.pos)).symm
        show φ.pullFun (h'.unop ≫ h.unop) B.pos =
          Z.res (le_refl B.pos) (φ.pullFun h.unop B.pos) * φ.pullFun h'.unop B.pos
        rw [Z.res_self, φ.pullFun_of_le _ hA, φ.pullFun_of_le h.unop hA]
        by_cases h1 : A'.unop.pos ≤ A.unop.pos
        · rw [φ.pullFun_of_le _ (h1.trans hA), show (h'.unop ≫ h.unop).1 =
              X.res h1 h'.unop.1 * h.unop.1 from Site.compVal_eq h'.unop.2.2 _ h1,
            map_mul, map_mul, X.res_trans, mul_comm]
        · rw [show h.unop = 0 from Subtype.ext (h.unop.2.2 h1), Limits.comp_zero]
          show φ.app _ (X.res hA 0) = φ.app _ (X.res hA 0) * _
          simp
      · rw [p.2 hA]
        simp

instance : RightModule.IsLinearBimodule (φ.tensorBimodule P) where
  map_linear A' A r h h' := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun p => Subtype.ext <| by
      show P.obj.map (φ.pullArrow (r • h + h') B) p.1 =
        r • P.obj.map (φ.pullArrow h B) p.1 + P.obj.map (φ.pullArrow h' B) p.1
      by_cases hA : A.pos ≤ φ.base B.pos
      · rw [show φ.pullArrow (r • h + h') B = r • φ.pullArrow h B + φ.pullArrow h' B from
          Subtype.ext <| by
            show _ = r • (φ.pullArrow h B).1 + (φ.pullArrow h' B).1
            simp only [pullArrow_coe, φ.pullFun_of_le _ hA]
            show φ.app _ (X.res hA (r • h.1 + h'.1)) = _
            rw [map_add, map_smul, map_add, map_smul]
            rfl, P.property]
        rfl
      · rw [p.2 hA]
        simp

/-- **The pullback tensored with `P`**, underived: `M ↦ φ⁺ M ⊗ P`. -/
abbrev pullTensor : X.Modules ⥤ Z.Modules :=
  RightModule.tensorWith (φ.tensorBimodule P)

end Map

end AlgebraicGeometry.GradedRingDiagram

end
