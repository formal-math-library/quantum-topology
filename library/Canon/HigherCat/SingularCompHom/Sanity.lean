import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Tests for the action of a structure group on framed field theories

A structure group `χ : G → O(n)` acts on the framed field theories through its matrices: the
translate of a field theory by `g` takes at the point the value at the point with its framing
changed by `(χ g)⁻¹`, so that an element whose matrix is not the unit matrix moves the identity
field theory, while a field theory that does not depend on the framings is fixed. The orthogonal
group with the identity homomorphism acts as it does, the trivial homomorphism (framings) gives
the trivial action, every rotation other than the identity (orientations) moves the identity
field theory, and in dimension one the identity and the trivial homomorphism of the orthogonal
group give different actions.

The general construction beneath, the action through a homomorphism of topological groups, is
computed on simplices and on singular complexes of spaces, where it is the usual action
`g • x = χ g • x`; the identity homomorphism changes nothing, the trivial homomorphism gives the
trivial action, and the units of the real numbers acting on the real line through inversion
show that the homomorphism is used. The rotation group acts through its inclusion in the
orthogonal group, a rotation acting as the same orthogonal matrix.
-/

namespace HigherCat.SingularCompHomSanity

universe u

open CategoryTheory MonoidalCategory Simplicial HigherBord

variable {G H : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- Through a homomorphism `χ`, a simplex `g` of `G` acts as the simplex `χ ∘ g` of `H`. -/
theorem smul_app (χ : G →ₜ* H) (Y : SSet.{u})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y]
    (k : SimplexCategoryᵒᵖ) (g : C(ExtSimplex k.unop.len, G)) (y : Y.obj k) :
    (ModObj.smul (self := extSing.compHom χ Y)).app k (g, y) =
      (ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop H) (X := Y)).app k
          ((χ : C(G, H)).comp g, y) :=
  rfl

/-- Through the identity homomorphism a group acts as it did: the case of the orthogonal group
itself as structure group. -/
theorem compHom_id (Y : SSet.{u}) [inst : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G) Y] :
    extSing.compHom (ContinuousMonoidHom.id G) Y = inst := by
  refine ModObj.ext _ _ ?_
  ext k p
  rfl

/-- Acting through a composite homomorphism is acting through the first homomorphism on the
action through the second. -/
theorem compHom_comp {K : Type u} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
    (ψ : K →ₜ* G) (χ : G →ₜ* H) (Y : SSet.{u})
        [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y] :
    extSing.compHom (χ.comp ψ) Y =
      letI := extSing.compHom χ Y
      extSing.compHom ψ Y := by
  refine ModObj.ext _ _ ?_
  ext k p
  rfl

/-- Through the trivial homomorphism every simplex acts as the identity: the case of the
trivial structure group, of framings. -/
theorem one_smul_app (Y : SSet.{u}) [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y]
    (k : SimplexCategoryᵒᵖ) (g : C(ExtSimplex k.unop.len, G)) (y : Y.obj k) :
    (ModObj.smul (self := extSing.compHom (1 : G →ₜ* H) Y)).app k (g, y) = y :=
  congrArg (fun f => f.app k (PUnit.unit, y))
      (ModObj.one_smul (M := ContinuousMap.yonedaPresheaf extSimplexTop H) Y)

/-- On the singular complex of a space with a continuous action of `H`, the action through `χ`
is the action of the simplicial group of `G` induced by the action `g • x = χ g • x` of `G` on
the space, such as `MulAction.compHom`. -/
theorem compHom_extSing (χ : G →ₜ* H) (X : Type u) [TopologicalSpace X]
    [MulAction H X] [ContinuousSMul H X] [MulAction G X] [ContinuousSMul G X]
    (h : ∀ (g : G) (x : X), g • x = χ g • x) :
    extSing.compHom χ (ContinuousMap.yonedaPresheaf extSimplexTop X) = extSing.modObj G X := by
  refine ModObj.ext _ _ ?_
  ext k p
  exact ContinuousMap.ext fun s => (h _ _).symm

/-- A map compatible with the actions of `H` is compatible with the actions of `G` through a
homomorphism. -/
theorem isModHom (χ : G →ₜ* H) {M N : SSet.{u}}
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) M]
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) N] (f : M ⟶ N)
        [IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop H) f] :
    letI := extSing.compHom χ M
    letI := extSing.compHom χ N
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop G) f :=
  Mod.scalarRestriction_hom _ M N f

/-- The units of the real numbers act on the real line by multiplication; through the inversion
homomorphism, the constant simplex at `2` sends the constant simplex at `1` to the constant
simplex at `1 / 2`. -/
theorem units_inv_smul (k : SimplexCategoryᵒᵖ) :
    (ModObj.smul (self := extSing.compHom (ContinuousMonoidHom.inv ℝˣ)
        (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))).app k
        (ContinuousMap.const _ (Units.mk0 2 two_ne_zero), ContinuousMap.const _ 1) =
      ContinuousMap.const _ (1 / 2) :=
  ContinuousMap.ext fun s => by
    show ((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹ : ℝˣ) • (1 : ℝ) = 1 / 2
    rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, mul_one, one_div]

/-- The actions of the units of the real numbers on the real line through the inversion and
through the identity differ: the homomorphism matters. -/
theorem compHom_inv_ne_id :
    extSing.compHom (ContinuousMonoidHom.inv ℝˣ) (ContinuousMap.yonedaPresheaf extSimplexTop ℝ) ≠
      extSing.compHom (ContinuousMonoidHom.id ℝˣ) (ContinuousMap.yonedaPresheaf extSimplexTop ℝ) :=
          by
  intro h
  have h1 := units_inv_smul (Opposite.op ⦋0⦌)
  rw [h] at h1
  have h2 := congrArg (fun f : C(ExtSimplex 0, ℝ) => f (ExtSimplex.vertex 0)) h1
  have h3 : ((Units.mk0 (2 : ℝ) two_ne_zero) : ℝˣ) • (1 : ℝ) = 1 / 2 := h2
  rw [Units.smul_def, Units.val_mk0, smul_eq_mul, mul_one] at h3
  norm_num at h3

/-- The rotation group `SO(n)`, the kernel of the determinant on the orthogonal group, acts
through its inclusion, as the structure group of oriented manifolds does: a simplex of rotations
acts on a simplex of a simplicial set with an action of `O(n)` as the same simplex of orthogonal
matrices. -/
theorem rotation_smul_app (n : ℕ) (Y : SSet.{0})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) Y]
        (k : SimplexCategoryᵒᵖ)
    (g : C(ExtSimplex k.unop.len,
      (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker))
    (y : Y.obj k) :
    (ModObj.smul (self := extSing.compHom
        (ContinuousMonoidHom.mk (Subgroup.subtype _) continuous_subtype_val :
          (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker →ₜ*
            Matrix.orthogonalGroup (Fin n) ℝ) Y)).app k (g, y) =
      (ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)) (X := Y)).app k
        ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp g, y) :=
  rfl

/-- Through the inclusion of the rotation group, the constant simplex at a rotation `r` sends
the constant simplex at an orthogonal matrix `m`, the orthogonal group acting on itself by left
multiplication, to the constant simplex at the product `r * m`. -/
theorem rotation_smul_const (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (r : (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker)
    (m : Matrix.orthogonalGroup (Fin n) ℝ) :
    (ModObj.smul (self := extSing.compHom
        (ContinuousMonoidHom.mk (Subgroup.subtype _) continuous_subtype_val :
          (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker →ₜ*
            Matrix.orthogonalGroup (Fin n) ℝ)
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))).app k
        (ContinuousMap.const _ r, ContinuousMap.const _ m) =
      ContinuousMap.const _ ((r : Matrix.orthogonalGroup (Fin n) ℝ) * m) :=
  rfl

section Framed

variable (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) {G : Type} [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G]

/-- A simplex `g` of the structure group acts on a simplex of framed field theories as the
simplex `χ ∘ g` of orthogonal matrices does. -/
theorem framed_smul_app (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (k : SimplexCategoryᵒᵖ)
    (g : C(ExtSimplex k.unop.len, G)) (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj k) :
    (ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ)).app k (g, Z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C).core
        ((χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)).comp g) Z :=
  rfl

/-- The orthogonal group itself, with the identity homomorphism, acts on the framed field
theories as it does by changing the framings. -/
theorem framed_compHom_id :
    PBordFrGamma.symmMonoidalFunModObj.compHom n C
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) =
      PBordFrGamma.symmMonoidalFunModObj.instCore n C := by
  refine ModObj.ext _ _ ?_
  ext k p
  rfl

/-- Through the trivial homomorphism, the case of framings, every simplex of the group fixes
every simplex of framed field theories. -/
theorem framed_one_smul_app (k : SimplexCategoryᵒᵖ) (g : C(ExtSimplex k.unop.len, G))
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj k) :
    (ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n C
        (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))).app k (g, Z) = Z :=
  one_smul_app (H := Matrix.orthogonalGroup (Fin n) ℝ)
    (symmMonoidalFun (PBordFrGamma n n) C).core k g Z

/-- The translate of a framed field theory `Z` by an element `g` of the structure group takes at
the point the value of `Z` at the point with its framing changed by the inverse of the matrix
of `g`. -/
theorem framed_evalObj_point_smul (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G)
    (Δ : SimplexCategoryᵒᵖ) (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (symmMonoidalFun.evalObj C (PBordFrGamma.point n)).app Δ
        ((ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ)).app Δ
          (ContinuousMap.const _ g, Z)) =
      (symmMonoidalFun.evalObj C
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (χ g)⁻¹)
          (PBordFrGamma.point n))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ (χ g)) (PBordFrGamma.point n) Δ Z

/-- An element of the structure group whose matrix is not the unit matrix moves the identity
field theory, the identity functor of the framed bordisms. -/
theorem framed_smul_ofNatTrans_id_ne (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G)
    (hg : χ g ≠ 1) :
    (ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n (PBordFrGamma n n)
        χ)).app (Opposite.op ⦋0⦌)
        (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)) := by
  intro h
  have h1 := framed_evalObj_point_smul n (PBordFrGamma n n) χ g (Opposite.op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))
  rw [h] at h1
  have key : ∀ p : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
      (symmMonoidalFun.evalObj (PBordFrGamma n n) p).app (Opposite.op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) = p := fun p => by
    rw [symmMonoidalFun.evalObj_eq]
    exact coherentNat.evalAt_ofNatTrans _ _ _
  exact PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg)
    ((key _).symm.trans (h1.symm.trans (key _)))

/-- A field theory that does not depend on the framings is fixed by the structure group: the
restriction to the framed bordisms of a natural transformation out of the bordisms without
framing is fixed by every element. -/
theorem framed_smul_ofNatTrans_forget (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (F : PBordGamma n n ⟶ C) (g : G) :
    (ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ)).app
        (Opposite.op ⦋0⦌)
        (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans
          ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F)) =
      symmMonoidalFun.ofNatTrans
        ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F) :=
  symmMonoidalFun.smul_ofNatTrans
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (PBordFrGamma n n) C _
    (fun m k c γ x => congrArg (((F.app m).app k).app c) (StableStrTuple.forget_rotate γ x))
    (ContinuousMap.const _ (χ g))

/-- The rotation group acts through its inclusion in the orthogonal group, as the structure
group of oriented manifolds: every rotation other than the identity moves the identity field
theory. -/
theorem framed_rotation_smul_ne
    (r : (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker)
    (hr : (r : Matrix.orthogonalGroup (Fin n) ℝ) ≠ 1) :
    (ModObj.smul (self := PBordFrGamma.symmMonoidalFunModObj.compHom n (PBordFrGamma n n)
        (ContinuousMonoidHom.mk (Subgroup.subtype _) continuous_subtype_val :
          (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker →ₜ*
            Matrix.orthogonalGroup (Fin n) ℝ))).app (Opposite.op ⦋0⦌)
        (ContinuousMap.const _ r, symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)) :=
  framed_smul_ofNatTrans_id_ne n
    (ContinuousMonoidHom.mk (Subgroup.subtype _) continuous_subtype_val :
      (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin n) ℝ).subtype).ker →ₜ*
        Matrix.orthogonalGroup (Fin n) ℝ) r hr

/-- In dimension one the identity and the trivial homomorphism of the orthogonal group give
different actions on the framed field theories: the homomorphism matters. -/
theorem framed_compHom_id_ne_one :
    PBordFrGamma.symmMonoidalFunModObj.compHom 1 (PBordFrGamma 1 1)
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin 1) ℝ)) ≠
      PBordFrGamma.symmMonoidalFunModObj.compHom 1 (PBordFrGamma 1 1)
        (1 : Matrix.orthogonalGroup (Fin 1) ℝ →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) := by
  intro h
  refine framed_smul_ofNatTrans_id_ne 1 (ContinuousMonoidHom.id _) (-1)
    (neg_one_ne_one_orthogonalGroup le_rfl) ?_
  rw [h]
  exact framed_one_smul_app 1 (PBordFrGamma 1 1) (Opposite.op ⦋0⦌) _ _

end Framed

end HigherCat.SingularCompHomSanity
