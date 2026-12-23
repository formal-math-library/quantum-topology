import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe v u

open CategoryTheory MonoidalCategory Limits Opposite

namespace CategoryTheory.Aut

variable {C : Type*} [Category C] {X : C}

/-- The underlying morphism of `F.mapAut X f` is `F.map f.hom`. -/
lemma mapAut_hom {D : Type*} [Category D] (F : C ⥤ D) (f : Aut X) :
    (F.mapAut X f).hom = F.map f.hom := rfl

end CategoryTheory.Aut

namespace CategoryTheory.TwistedBimoduleSanity

section Adjoint

variable {B : Type u} [Bicategory.{v} B]

/-- A left adjoint `N : b ⟶ a` of `M : a ⟶ b` (DSPS) is exactly `ev : N ≫ M ⟶ 𝟙 b`,
`coev : 𝟙 a ⟶ M ≫ N` with the two zig-zag identities; catches the adjunction taken the other
way round (`ev : M ≫ N → 𝟙 a`, `coev : 𝟙 b → N ≫ M`, Mathlib's `N ⊣ M`).
Catalogue: qt-def-bimodules-as-1-morphisms-and-adjoint-bimodules-dsps-conventi. -/
theorem leftAdjoint_iff {a b : B} (N : b ⟶ a) (M : a ⟶ b) :
    Nonempty (Bicategory.LeftAdjointDSPS N M) ↔ ∃ (ev : N ≫ M ⟶ 𝟙 b) (coev : 𝟙 a ⟶ M ≫ N),
      Bicategory.leftZigzag coev ev =
          (Bicategory.leftUnitor M).hom ≫ (Bicategory.rightUnitor M).inv ∧
        Bicategory.rightZigzag coev ev =
          (Bicategory.rightUnitor N).hom ≫ (Bicategory.leftUnitor N).inv :=
  ⟨fun ⟨a⟩ => ⟨a.counit, a.unit, a.left_triangle, a.right_triangle⟩,
    fun ⟨ev, coev, h₁, h₂⟩ => ⟨⟨coev, ev, h₁, h₂⟩⟩⟩

/-- The identity 1-morphism is its own left adjoint; catches a notion of adjoint that the
identity fails (extra conditions, or ev/coev between the wrong objects).
Catalogue: qt-def-bimodules-as-1-morphisms-and-adjoint-bimodules-dsps-conventi. -/
theorem leftAdjoint_id (a : B) : Nonempty (Bicategory.LeftAdjointDSPS (𝟙 a) (𝟙 a)) :=
  ⟨Bicategory.Adjunction.id a⟩

section Bimod

attribute [local instance] Bimod.monBicategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- In Mathlib's bicategory of bimodules over monoids, the identity bimodule `_A A_A` is its own
left adjoint; catches a notion that does not specialise to bimodules.
Catalogue: qt-def-bimodules-as-1-morphisms-and-adjoint-bimodules-dsps-conventi. -/
theorem leftAdjoint_id_bimod (A : Mon C) : Nonempty (Bicategory.LeftAdjointDSPS (𝟙 A) (𝟙 A)) :=
  leftAdjoint_id A

end Bimod

end Adjoint

section Dual

/-- For `M = R`, evaluation at `1` identifies `Hom_R(R_R, R_R)` with `R`; catches a dual made of
all additive maps (not right `R`-linear), for which evaluation at `1` is not injective.
Catalogue: qt-def-dual-bimodule. -/
theorem leftDual_self_bijective (R : Type u) [Ring R] :
    Function.Bijective (fun f : Bimodule.leftDual R R => f 1) := by
  refine ⟨fun f g h => LinearMap.ext fun m => ?_,
    fun a => ⟨⟨⟨fun m => a * m, mul_add a⟩, fun r m => ?_⟩, mul_one a⟩⟩
  · have h' : f 1 = g 1 := h
    have hf := map_smul f (MulOpposite.op m) 1
    have hg := map_smul g (MulOpposite.op m) 1
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at hf hg
    rw [hf, hg, h']
  · simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply, mul_assoc]

/-- The `R`-`S`-bimodule structure of the left dual: `(r • f) m = r * f m` and, through
Mathlib's `Module Sᵈᵐᵃ` action, `(DomMulAct.mk s • f) m = f (s • m)`; this rules out a dual
whose right `S`-action does not come from the `S`-action on `M` (a trivial or missing
`S`-action).
Catalogue: qt-def-dual-bimodule. -/
theorem leftDual_smul_apply (R S M : Type u) [Ring R] [Ring S] [AddCommGroup M] [Module S M]
    [Module Rᵐᵒᵖ M] [SMulCommClass Rᵐᵒᵖ S M] (r : R) (s : S) (f : Bimodule.leftDual R M)
    (m : M) : (r • f) m = r * f m ∧ (DomMulAct.mk s • f) m = f (s • m) := ⟨rfl, rfl⟩

/-- The left dual is an `R`-`S`-bimodule: the left `R`-action and the right `S`-action commute,
`r • (f · s) = (r • f) · s`, both sending `m` to `r * f (s • m)`; catches a dual whose two
actions are not compatible (no bimodule structure found by instance search).
Catalogue: qt-def-dual-bimodule. -/
theorem leftDual_smul_comm (R S M : Type u) [Ring R] [Ring S] [AddCommGroup M] [Module S M]
    [Module Rᵐᵒᵖ M] [SMulCommClass Rᵐᵒᵖ S M] (r : R) (s : S) (f : Bimodule.leftDual R M)
    (m : M) : r • (DomMulAct.mk s • f) = DomMulAct.mk s • (r • f) ∧
      (r • (DomMulAct.mk s • f)) m = r * f (s • m) :=
  ⟨smul_comm r (DomMulAct.mk s) f, rfl⟩

end Dual

section Duals

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- `*X` represents `W ↦ Hom(X ⊗ W, 𝟙)`; catches the duality functors exchanged (`*X` built
from the internal hom of `Cᴹᵒᵖ`, which represents `W ↦ Hom(W ⊗ X, 𝟙)`).
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem leftDualOfClosed_hom [MonoidalClosed C] (X W : C) :
    Nonempty ((W ⟶ (MonoidalClosed.leftDualOfClosed C).obj (op X)) ≃ (X ⊗ W ⟶ 𝟙_ C)) :=
  ⟨((ihom.adjunction X).homEquiv W (𝟙_ C)).symm⟩

/-- `X*` represents `W ↦ Hom(W ⊗ X, 1)`; catches the duality functors exchanged (`X*` built from
the internal hom of `C`, which represents `W ↦ Hom(X ⊗ W, 𝟙)`).
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem rightDualOfClosed_hom [MonoidalClosed Cᴹᵒᵖ] (X W : C) :
    Nonempty ((W ⟶ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃ (W ⊗ X ⟶ 𝟙_ C)) :=
  ⟨(({ toFun := fun f => f.mop, invFun := fun g => g.unmop, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl } :
      (W ⟶ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃
        (MonoidalOpposite.mop W ⟶ (ihom (MonoidalOpposite.mop X)).obj (𝟙_ Cᴹᵒᵖ))).trans
    ((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm).trans
    { toFun := fun f => f.unmop, invFun := fun g => g.mop, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }⟩

/-- When `X` has a right dual `Xᘁ` (evaluation `Xᘁ ⊗ X ⟶ 𝟙`), `X*` is isomorphic to `Xᘁ`: both
represent `W ↦ Hom(W ⊗ X, 𝟙)`, `Xᘁ` through Mathlib's `tensorRightHomEquiv`.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem rightDualOfClosed_iso_rightDual [MonoidalClosed Cᴹᵒᵖ] (X : C) [HasRightDual X] :
    Nonempty ((MonoidalClosed.rightDualOfClosed C).obj (op X) ≅ Xᘁ) := by
  let p (W : C) : (W ⟶ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃ (W ⊗ X ⟶ 𝟙_ C) :=
    ((⟨fun f => f.mop, fun g => g.unmop, fun _ => rfl, fun _ => rfl⟩ :
        (W ⟶ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃
          (MonoidalOpposite.mop W ⟶ (ihom (MonoidalOpposite.mop X)).obj (𝟙_ Cᴹᵒᵖ))).trans
      ((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm).trans
      ⟨fun f => f.unmop, fun g => g.mop, fun _ => rfl, fun _ => rfl⟩
  let e (W : C) : (W ⟶ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃ (W ⟶ Xᘁ) :=
    ((p W).trans (tensorRightHomEquiv W X Xᘁ (𝟙_ C))).trans
      (Iso.homCongr (Iso.refl W) (λ_ Xᘁ))
  refine ⟨Yoneda.ext _ _ (fun {W} => e W) (fun {W} => (e W).symm)
    (fun f => (e _).symm_apply_apply f) (fun f => (e _).apply_symm_apply f) ?_⟩
  intro W W' f g
  have h1 : ((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm (f ≫ g).mop =
      MonoidalOpposite.mop X ◁ f.mop ≫
        ((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm g.mop :=
    (ihom.adjunction (MonoidalOpposite.mop X)).homEquiv_naturality_left_symm f.mop g.mop
  have h2 (h : W ⊗ X ⟶ 𝟙_ C) : tensorRightHomEquiv W' X Xᘁ (𝟙_ C) (f ▷ X ≫ h) =
      f ≫ tensorRightHomEquiv W X Xᘁ (𝟙_ C) h := by
    rw [← Equiv.eq_symm_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  simp only [e, p, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  change (tensorRightHomEquiv W' X Xᘁ (𝟙_ C)
      (((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm (f ≫ g).mop).unmop) ≫
        (λ_ Xᘁ).hom = f ≫ (tensorRightHomEquiv W X Xᘁ (𝟙_ C)
      (((ihom.adjunction (MonoidalOpposite.mop X)).homEquiv _ _).symm g.mop).unmop) ≫ (λ_ Xᘁ).hom
  rw [h1]
  exact (congrArg (· ≫ (λ_ Xᘁ).hom) (h2 _)).trans (Category.assoc _ _ _)

/-- The source's printed chain `Hom(𝟙, Y ⊗ X*) ≅ Hom(X, Y)`, natural in `Y`, when `X` has a right
dual `Xᘁ`: through `X* ≅ Xᘁ` and Mathlib's `tensorRightHomEquiv`.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem rightDualOfClosed_unit_hom [MonoidalClosed Cᴹᵒᵖ] (X : C) [HasRightDual X] :
    ∃ e : ∀ Y : C, (𝟙_ C ⟶ Y ⊗ (MonoidalClosed.rightDualOfClosed C).obj (op X)) ≃ (X ⟶ Y),
      ∀ (Y Y' : C) (g : Y ⟶ Y')
        (f : 𝟙_ C ⟶ Y ⊗ (MonoidalClosed.rightDualOfClosed C).obj (op X)),
        e Y' (f ≫ g ▷ _) = e Y f ≫ g := by
  obtain ⟨i⟩ := CategoryTheory.TwistedBimoduleSanity.rightDualOfClosed_iso_rightDual C X
  refine ⟨fun Y => ((Iso.refl (𝟙_ C)).homCongr (whiskerLeftIso Y i)).trans
    ((tensorRightHomEquiv (𝟙_ C) X Xᘁ Y).symm.trans ((λ_ X).homCongr (Iso.refl Y))), ?_⟩
  intro Y Y' g f
  have h (k : 𝟙_ C ⟶ Y ⊗ Xᘁ) : (tensorRightHomEquiv (𝟙_ C) X Xᘁ Y').symm (k ≫ g ▷ Xᘁ) =
      (tensorRightHomEquiv (𝟙_ C) X Xᘁ Y).symm k ≫ g := by
    rw [Equiv.symm_apply_eq, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id, whiskerLeftIso_hom, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc f, h]

/-- The premise of `rightDualOfClosed_unit_hom` holds for every right rigid `C`: right duals of
`C` are left duals of `Cᴹᵒᵖ`, so `Cᴹᵒᵖ` is left rigid, hence monoidal closed.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem mop_monoidalClosed_of_rightRigid [RightRigidCategory C] :
    Nonempty (MonoidalClosed Cᴹᵒᵖ) := by
  let pair (X Y : C) [ExactPairing X Y] :
      ExactPairing (MonoidalOpposite.mop Y) (MonoidalOpposite.mop X) :=
    { coevaluation' := (η_ X Y).mop
      evaluation' := (ε_ X Y).mop
      coevaluation_evaluation' := by
        apply Quiver.Hom.unmop_inj
        simp only [unmop_tensorObj, unmop_tensorUnit, unmop_comp, unmop_whiskerLeft,
          Quiver.Hom.unmop_mop, unmop_inv_associator, unmop_whiskerRight,
          ExactPairing.evaluation_coevaluation, unmop_hom_rightUnitor, unmop_inv_leftUnitor]
      evaluation_coevaluation' := by
        apply Quiver.Hom.unmop_inj
        simp only [unmop_tensorObj, unmop_tensorUnit, unmop_comp, unmop_whiskerRight,
          Quiver.Hom.unmop_mop, unmop_hom_associator, unmop_whiskerLeft,
          ExactPairing.coevaluation_evaluation, unmop_hom_leftUnitor, unmop_inv_rightUnitor] }
  let _ : LeftRigidCategory Cᴹᵒᵖ :=
    { leftDual := fun Y =>
        { leftDual := MonoidalOpposite.mop (MonoidalOpposite.unmop Y)ᘁ
          exact := pair (MonoidalOpposite.unmop Y) (MonoidalOpposite.unmop Y)ᘁ } }
  exact ⟨monoidalClosedOfLeftRigidCategory Cᴹᵒᵖ⟩

/-- The premise of `rightDualOfClosed_unit_hom` at a category that is not degenerate:
`(FGModuleCat ℚ)ᴹᵒᵖ` is monoidal closed, and `ℚ²` has a right dual (Mathlib's instance).
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem fgModuleCat_rightDualOfClosed_premise :
    Nonempty (MonoidalClosed (FGModuleCat.{0} ℚ)ᴹᵒᵖ) ∧
      Nonempty (HasRightDual (FGModuleCat.of ℚ (Fin 2 → ℚ))) :=
  ⟨CategoryTheory.TwistedBimoduleSanity.mop_monoidalClosed_of_rightRigid (FGModuleCat.{0} ℚ),
    ⟨inferInstance⟩⟩

end Duals

section Matrix

variable (K : Type u) [Field K] (m : ℕ)

/-- `Mat_{0,0}` has exactly one object, the empty matrix; catches a carrier of the wrong size
(matrices indexed by something other than `Fin m × Fin m`).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem subsingleton_matrixCategory_zero : Subsingleton (MatrixCategory K 0) :=
  ⟨fun _ _ => funext fun i => i.elim0⟩

/-- Morphisms of `Mat_{m,m}` are the entrywise linear maps, `(A ⟶ B) = ∀ j l, A_{jl} ⟶ B_{jl}`;
catches a carrier without the entrywise morphisms (a bare type of matrices).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem matrixCategory_hom (A B : MatrixCategory K m) : (A ⟶ B) = ∀ j l, A j l ⟶ B j l := rfl

/-- `dim (A ✷ B)_{jl} = Σ_i dim A_{ji} · dim B_{il}` (matrix multiplication of dimensions);
catches a product contracting the wrong indices (`A_{ij} ⊗ B_{il}`, a transpose).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem finrank_tensorObj (A B : MatrixCategory K m) (j l : Fin m) :
    Module.finrank K (MatrixCategory.tensorObj K m A B j l) =
      ∑ i, Module.finrank K (A j i) * Module.finrank K (B i l) := by
  show Module.finrank K (∀ i : Fin m, TensorProduct K (A j i) (B i l)) = _
  simp only [Module.finrank_pi_fintype, Module.finrank_tensorProduct]

/-- `dim 1_{jl} = δ_{jl}`; catches a unit with `K` off the diagonal (the all-`K` matrix).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem finrank_tensorUnit (j l : Fin m) :
    Module.finrank K (MatrixCategory.tensorUnit K m j l) = if j = l then 1 else 0 := by
  show Module.finrank K (Fin (if j = l then 1 else 0) → K) = _
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The right unit law on dimensions: `dim (A ✷ 1)_{jl} = dim A_{jl}`; catches a unit or product
for which `1` is not a unit.
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem finrank_tensorObj_unit (A : MatrixCategory K m) (j l : Fin m) :
    Module.finrank K (MatrixCategory.tensorObj K m A (MatrixCategory.tensorUnit K m) j l) =
      Module.finrank K (A j l) := by
  refine (finrank_tensorObj K m A (MatrixCategory.tensorUnit K m) j l).trans ?_
  simp only [FGModuleCat.of_carrier, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `✷` is functorial: it sends a pair of identities to the identity; catches a product that is
not a bifunctor.
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem tensor_map_id (A B : MatrixCategory K m) :
    (MatrixCategory.tensor K m).map (𝟙 (A, B)) = 𝟙 (MatrixCategory.tensorObj K m A B) :=
  (MatrixCategory.tensor K m).map_id (A, B)

/-- On morphisms, `(f ✷ g)_{jl} = Π_i (f_{ji} ⊗ g_{il})`; catches the wrong indices contracted
(`f_{ij}`) or a map ignoring one factor.
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem tensor_map_apply {A A' B B' : MatrixCategory K m} (f : A ⟶ A') (g : B ⟶ B')
    (j l : Fin m) (x : MatrixCategory.tensorObj K m A B j l) (i : Fin m) :
    ((MatrixCategory.tensor K m).map ((f, g) : (A, B) ⟶ (A', B')) j l).hom.hom x i =
      TensorProduct.map (f j i).hom.hom (g i l).hom.hom (x i) := rfl

/-- The unit object of the tensor category `Mat_{m,m}` is `1` (`K` on the diagonal, `0` off it);
catches Mathlib's pointwise unit on matrices (the all-`K` matrix) found by instance search.
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem tensorUnit_eq : 𝟙_ (MatrixCategory K m) = MatrixCategory.tensorUnit K m := rfl

/-- The tensor product of objects of `Mat_{m,m}` is `✷`; catches Mathlib's entrywise (Hadamard)
product on matrices found by instance search.
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem tensorObj_eq (A B : MatrixCategory K m) : A ⊗ B = MatrixCategory.tensorObj K m A B := rfl

open TensorProduct in
/-- The associator of `Mat_{m,m}` rebrackets `((a ⊗ b)_p ⊗ c)_i` to `(a ⊗ (b ⊗ c)_i)_p`; catches an
associator that is not the canonical one (a sign, or the summation indices exchanged).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem associator_hom_single (A B C : MatrixCategory K m) (j l i p : Fin m) (a : A j p)
    (b : B p i) (c : C i l) :
    ((α_ A B C).hom j l).hom.hom (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) =
      Pi.single p (a ⊗ₜ Pi.single i (b ⊗ₜ c)) := by
  change MatrixCategory.piAssoc K (fun p => A j p) (fun p i => B p i) (fun i => C i l)
    (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) = _
  funext p'
  simp only [MatrixCategory.piAssoc, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (fun i' => (TensorProduct.piLeft K (C i' l) fun p => A j p ⊗[K] B p i')
      (Pi.single (M := fun i' => (∀ p, A j p ⊗[K] B p i') ⊗[K] C i' l) i
        (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) ⊗ₜ c) i') p') =
      Pi.single i (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) p' ⊗ₜ c) := by
    funext i'
    refine (Pi.apply_single
      (fun i' y => (TensorProduct.piLeft K (C i' l) fun p => A j p ⊗[K] B p i') y p')
      (fun _ => by simp only [TensorProduct.piLeft, map_zero, Pi.zero_apply]) i _ i').trans ?_
    simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply]
  rw [h1]
  have h2 : ∀ x : A j p' ⊗[K] B p' i,
      (LinearEquiv.piCongrRight fun i => TensorProduct.assoc K (A j p') (B p' i) (C i l))
        (Pi.single i (x ⊗ₜ c)) = Pi.single i (TensorProduct.assoc K _ _ _ (x ⊗ₜ c)) := by
    intro x
    funext i'
    exact Pi.apply_single (fun i' y => TensorProduct.assoc K (A j p') (B p' i') (C i' l) y)
      (fun _ => map_zero _) i _ i'
  rw [h2]
  by_cases h : p' = p
  · subst h
    simp only [Pi.single_eq_same, TensorProduct.assoc_tmul, TensorProduct.piRight_symm_single]
  · simp only [Pi.single_eq_of_ne h, TensorProduct.zero_tmul, map_zero, Pi.single_zero]

end Matrix

section UnitLaws

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] (F : C ⥤ D) (inst : F.OplaxMonoidal)

/-- Left unit law, on points `F x ⟶ 𝟙`, of the product through `δ_F` with unit `η_F`, for any
oplax monoidal functor `F`, the structure an explicit argument (helper for the unit laws of
`F_{A^(k)}`, applied to whichever structure `twistedAlgebraMul` resolves). -/
private theorem unit_mul_aux {x : C} (f : F.obj x ⟶ 𝟙_ D) :
    F.map (λ_ x).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) x ≫
      (Functor.OplaxMonoidal.η F ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom = f := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality,
    Functor.OplaxMonoidal.left_unitality_hom_assoc, Iso.map_inv_hom_id_assoc]

/-- Right unit law, on points `F x ⟶ 𝟙`, of the product through `δ_F` with unit `η_F`, for any
oplax monoidal functor `F`, the structure an explicit argument (helper for the unit laws of
`F_{A^(k)}`). -/
private theorem mul_unit_aux {x : C} (f : F.obj x ⟶ 𝟙_ D) :
    F.map (ρ_ x).inv ≫ Functor.OplaxMonoidal.δ F x (𝟙_ C) ≫
      (f ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ D)).hom = f := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, MonoidalCategory.unitors_equal,
    MonoidalCategory.rightUnitor_naturality, Functor.OplaxMonoidal.right_unitality_hom_assoc,
    Iso.map_inv_hom_id_assoc]

/-- Associativity, on points `F x ⟶ 𝟙`, of the product through `δ_F`, for any oplax monoidal
functor `F`, the structure an explicit argument (helper for associativity of `F_{A^(k)}`). -/
private theorem mul_assoc_aux {x y z : C} (f : F.obj x ⟶ 𝟙_ D) (g : F.obj y ⟶ 𝟙_ D)
    (h : F.obj z ⟶ 𝟙_ D) :
    F.map (α_ x y z).inv ≫ Functor.OplaxMonoidal.δ F (x ⊗ y) z ≫
        ((Functor.OplaxMonoidal.δ F x y ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ h) ≫
          (λ_ (𝟙_ D)).hom =
      Functor.OplaxMonoidal.δ F x (y ⊗ z) ≫
        (f ⊗ₘ (Functor.OplaxMonoidal.δ F y z ≫ (g ⊗ₘ h) ≫ (λ_ (𝟙_ D)).hom)) ≫
          (λ_ (𝟙_ D)).hom := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_inv_assoc,
    ← MonoidalCategory.whisker_exchange_assoc f (Functor.OplaxMonoidal.δ F y z)]
  monoidal

end UnitLaws

section Twist

open BraidedCategory MonoidalRightAction

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] (X Y : A)

/-- `monodromyAut` is the library's monodromy `Ω_{X,Y} = σ_{Y,X} σ_{X,Y}`
(`c_{Y,X} ∘ c_{X,Y}`) as an automorphism; catches a single braiding or the opposite
composite.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem monodromyAut_hom : (monodromyAut A X Y).hom = ((β_ X Y).hom ≫ (β_ Y X).hom) := rfl

/-- `I^(0)` is the identity tensor functor: trivial tensor structure; catches an off-by-one power.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem twistedIdentity_zero : ((twistedIdentity A 0).μIso X Y).hom = 𝟙 (X ⊗ Y) := by
  simp only [Functor.id_obj, twistedIdentity, zpow_ofNat, pow_zero, Aut.one_hom]

/-- `I^(1)` has tensor structure the double braiding `σ_{Y,X} σ_{X,Y}`; catches a trivial
monodromy, the inverse double braiding (the sign of `k`), or a single braiding squared wrongly.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem twistedIdentity_one :
    ((twistedIdentity A 1).μIso X Y).hom = (β_ X Y).hom ≫ (β_ Y X).hom := by
  change (monodromyAut A X Y ^ (1 : ℤ)).hom = _
  rw [zpow_one]
  rfl

/-- `I^(-1)` has tensor structure the inverse double braiding; catches the sign of `k` flipped
and a trivial monodromy.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem twistedIdentity_neg_one :
    ((twistedIdentity A (-1)).μIso X Y).hom = (β_ Y X).inv ≫ (β_ X Y).inv := by
  change (monodromyAut A X Y ^ (-1 : ℤ)).hom = _
  rw [zpow_neg_one]
  rfl

/-- The tensor structure of `I^(k+l)` is that of `I^(l)` followed by that of `I^(k)`; catches a
tensor structure that is not a power (`k`-fold of something non-multiplicative in `k`).
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem twistedIdentity_add (k l : ℤ) :
    ((twistedIdentity A (k + l)).μIso X Y).hom =
      ((twistedIdentity A l).μIso X Y).hom ≫ ((twistedIdentity A k).μIso X Y).hom := by
  simp only [Functor.id_obj, twistedIdentity, zpow_add, Aut.mul_hom]

/-- The unit constraint of `I^(k)` is trivial, for every `k`; catches a unit constraint twisted
along with the tensor structure.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
theorem twistedIdentity_ε (k : ℤ) : (twistedIdentity A k).εIso.hom = 𝟙 (𝟙_ A) := rfl

omit [BraidedCategory A] in
/-- The action functor `T ∘ (id ⊠ I^(k))` is `(X, Y) ↦ X ⊗ Y` on objects and `f ⊗ g` on
morphisms; catches a functor that drops or reorders a factor.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedAction_obj_map (k : ℤ) (x y : Fin 2 → A) (f : x ⟶ y) :
    (twistedAction A k).obj x = (x 0 ⊗ x 1) ∧
      (twistedAction A k).map f = (f 0 ⊗ₘ f 1 : x 0 ⊗ x 1 ⟶ y 0 ⊗ y 1) := ⟨rfl, rfl⟩

/-- The tensor structure of `T ∘ (id ⊠ I^(k))` is that of `T` followed by `id ⊗ (σσ)^k` on the
second factor; catches the twist dropped (`T` alone) or put on the first factor.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedAction_μ (k : ℤ) (x y : Fin 2 → A) :
    Functor.LaxMonoidal.μ (twistedAction A k) x y =
      Functor.LaxMonoidal.μ (regularMul A 2) x y ≫
        (𝟙 (x 0 ⊗ y 0) ⊗ₘ (monodromyAut A (x 1) (y 1) ^ k).hom) := rfl

/-- `A^(k)` is `A` with `m ⊙ᵣ (X, Y) = m ⊗ (X ⊗ Y)`; catches an action that is not the
regular one through `T`.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedRegular_actionObj (k : ℤ) (m : TwistedRegularBimodule A k) (x : Fin 2 → A) :
    (show A from (m ⊙ᵣ x : TwistedRegularBimodule A k)) = (show A from m) ⊗ (x 0 ⊗ x 1) :=
  rfl

/-- The associator of `A^(k)`: `m ⊙ (x ⊗ y) → (m ⊙ x) ⊙ y` is `m ◁ δ_{T_k}` then the associator
of the regular action of `A` on itself;
catches an action that ignores `k` (the untwisted regular bimodule for every `k`).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedRegular_actionAssoc (k : ℤ) (m : TwistedRegularBimodule A k) (x y : Fin 2 → A) :
    (MonoidalRightAction.actionAssocIso m x y).hom =
      (show A from m) ◁ Functor.OplaxMonoidal.δ (twistedAction A k) x y ≫
        (αᵣ (show A from m) ((twistedAction A k).obj x) ((twistedAction A k).obj y)).hom := rfl

omit [BraidedCategory A] in
/-- The points of `F_{A^(k)}` at `(X, Y)` are `Hom(X ⊗ Y, 𝟙)`, contravariantly by
precomposition with `f ⊗ g`; catches points recording only one factor, or `Hom(𝟙, X ⊗ Y)`.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebraPoints_obj_map (k : ℤ) {x y : Fin 2 → A} (f : x ⟶ y)
    (g : (twistedAction A k).obj y ⟶ 𝟙_ A) :
    (twistedAlgebraPoints A k).obj (op x) = (x 0 ⊗ x 1 ⟶ 𝟙_ A) ∧
      (twistedAlgebraPoints A k).map f.op g = (f 0 ⊗ₘ f 1) ≫ g := ⟨rfl, rfl⟩

/-- The product of `F_{A^(k)}` on points is twisted by the double braidings:
`f · g = (𝟙 ⊗ (σσ)^{-k}) ≫ δ_T ≫ (f ⊗ g) ≫ λ`; catches a product that ignores `k` (the untwisted
`δ_T` for every `k`) or twists by the wrong power.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebraMul_eq (k : ℤ) {x y : Fin 2 → A} (f : (twistedAction A k).obj x ⟶ 𝟙_ A)
    (g : (twistedAction A k).obj y ⟶ 𝟙_ A) :
    twistedAlgebraMul A k f g = ((𝟙 (x 0 ⊗ y 0) ⊗ₘ (monodromyAut A (x 1) (y 1) ^ k).inv) ≫
      Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom := rfl

/-- Associativity of `F_{A^(k)}` on points: `(f · g) · h = f · (g · h)` along `T(α⁻¹)`; catches
a product whose tensor structure is not associative (a twist applied on one side only).
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebraMul_assoc (k : ℤ) {x y z : Fin 2 → A}
    (f : (twistedAction A k).obj x ⟶ 𝟙_ A) (g : (twistedAction A k).obj y ⟶ 𝟙_ A)
    (h : (twistedAction A k).obj z ⟶ 𝟙_ A) :
    (twistedAction A k).map (α_ x y z).inv ≫
        twistedAlgebraMul A k (twistedAlgebraMul A k f g) h =
      twistedAlgebraMul A k f (twistedAlgebraMul A k g h) :=
  mul_assoc_aux (twistedAction A k) _ f g h

/-- For `k = 0` the product of `F_{A^(0)}` is the untwisted product `f ⊗ g` through `δ_T`;
catches the opposite product (`g ⊗ f` after a braiding) and an offset in the power of the double
braiding.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebraMul_zero {x y : Fin 2 → A} (f : (twistedAction A 0).obj x ⟶ 𝟙_ A)
    (g : (twistedAction A 0).obj y ⟶ 𝟙_ A) :
    twistedAlgebraMul A 0 f g =
      Functor.OplaxMonoidal.δ (regularMul A 2) x y ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom := by
  change ((𝟙 (x 0 ⊗ y 0) ⊗ₘ 𝟙 (x 1 ⊗ y 1)) ≫ Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom = _
  simp only [id_tensorHom_id]
  exact congrArg (· ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom) (Category.id_comp _)

/-- Left unit law of `F_{A^(k)}` on points: `unit · f = f` (along `T(λ⁻¹)`); catches a unit
point that is not a point (a map `𝟙 → T(𝟙)`) or a unit and product from different tensor
structures.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebra_unit_mul (k : ℤ) {x : Fin 2 → A} (f : (twistedAction A k).obj x ⟶ 𝟙_ A) :
    (twistedAction A k).map (λ_ x).inv ≫ twistedAlgebraMul A k (twistedAlgebraUnit A k) f = f := by
  exact unit_mul_aux (twistedAction A k) _ f

/-- Right unit law of `F_{A^(k)}` on points: `f · unit = f` (along `T(ρ⁻¹)`); catches a unit
point that is not a point or a unit and product from different tensor structures.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
theorem twistedAlgebra_mul_unit (k : ℤ) {x : Fin 2 → A} (f : (twistedAction A k).obj x ⟶ 𝟙_ A) :
    (twistedAction A k).map (ρ_ x).inv ≫ twistedAlgebraMul A k f (twistedAlgebraUnit A k) = f := by
  exact mul_unit_aux (twistedAction A k) _ f

end Twist

section Free

open scoped CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C) [MonObj F] (V : C)

/-- The free module on `V` is `F ⊗ V` with action `F ⊗ (F ⊗ V) → (F ⊗ F) ⊗ V → F ⊗ V`; catches
a functor that forgets `V` (`V ↦ F`) or acts other than through `μ_F`.
Catalogue: qt-con-free-module-functor-from-to-hc-a. -/
theorem free_obj : ((Mod.free F).obj V).X = F ⊗ V ∧
    ((Mod.free F).obj V).mod.smul = ((α_ F F V).inv ≫ μ[F] ▷ V : F ⊗ (F ⊗ V) ⟶ F ⊗ V) :=
  ⟨rfl, rfl⟩

/-- On a morphism `g : V ⟶ W` the free module functor is `F ◁ g`; catches a functor whose
action on morphisms does not tensor with `F`.
Catalogue: qt-con-free-module-functor-from-to-hc-a. -/
theorem free_map {W : C} (g : V ⟶ W) : ((Mod.free F).map g).hom = F ◁ g := rfl

end Free

section MatrixUnit

/-- The off-diagonal entry `1_{01}` of the unit of the tensor category `Mat_{2,2}` over `ℚ` is the
zero space; catches Mathlib's pointwise (Hadamard) tensor structure on matrices installed in place
of `✷`, whose unit is `ℚ` in every entry (`Mat_{1,1}` does not separate the two).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
theorem finrank_monoidalCategory_unit_zero_one :
    Module.finrank ℚ ((MatrixCategory.monoidalCategory (K := ℚ) (m := 2)).tensorUnit 0 1) = 0 :=
  (finrank_tensorUnit ℚ 2 0 1).trans (if_neg (by simp))

end MatrixUnit

section FreeAgreement

open scoped CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C) [MonObj F] (V : C)

/-- `CategoryTheory.Mod.free F` agrees with the source's free module functor `V ↦ F ⊗ V`: the free
left `F`-module on `V` is `F ⊗ V`, with action `F ⊗ (F ⊗ V) ≅ (F ⊗ F) ⊗ V → F ⊗ V` the
multiplication of `F`, and a morphism `g : V ⟶ W` goes to `F ◁ g`.
Catalogue: qt-con-free-module-functor-from-to-hc-a. -/
theorem free_mathlib_agreement {W : C} (g : V ⟶ W) :
    ((Mod.free F).obj V).X = F ⊗ V ∧
      ((Mod.free F).obj V).mod.smul = ((α_ F F V).inv ≫ μ[F] ▷ V : F ⊗ (F ⊗ V) ⟶ F ⊗ V) ∧
        ((Mod.free F).map g).hom = F ◁ g :=
  ⟨rfl, rfl, rfl⟩

end FreeAgreement

section TwistedAction

open BraidedCategory MonoidalRightAction

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The associator of the right action of `Fin 2 → A` on `A^(k)`, read off the instance with
the twist as `monodromyAut ^ k`: `m ◁ ((𝟙 ⊗ (σσ)^{-k}) ≫ δ_T)` then the associator of `A`
acting on itself; the module acted on from the right (`m` on the left), the twist on the second
factor alone, to the power `k`. Meant to catch an action that ignores
`k`, a twist on the first factor, and the opposite power.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedRegular_actionAssoc_monodromy (k : ℤ) (m : TwistedRegularBimodule A k)
    (x y : Fin 2 → A) :
    (MonoidalRightAction.actionAssocIso m x y).hom =
      (show A from m) ◁ ((𝟙 (x 0 ⊗ y 0) ⊗ₘ (monodromyAut A (x 1) (y 1) ^ k).inv) ≫
        Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫
          (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom := rfl

/-- For `k = 0` the associator of the action on `A^(0)` is the untwisted one, `m ◁ δ_T` then
the associator of `A` acting on itself; Meant to catch an offset in the
power of the double braiding.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedRegular_actionAssoc_zero (m : TwistedRegularBimodule A 0) (x y : Fin 2 → A) :
    (MonoidalRightAction.actionAssocIso m x y).hom =
      (show A from m) ◁ Functor.OplaxMonoidal.δ (regularMul A 2) x y ≫
        (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom := by
  change (show A from m) ◁ ((𝟙 (x 0 ⊗ y 0) ⊗ₘ 𝟙 (x 1 ⊗ y 1)) ≫
    Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫
      (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom = _
  simp only [id_tensorHom_id]
  exact congrArg (fun t => (show A from m) ◁ t ≫ (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom)
    (Category.id_comp _)

/-- For `k = 1` the associator of the action on `A^(1)` carries the inverse double braiding
`σ_{Y,X}⁻¹ ≫ σ_{X,Y}⁻¹` on the second factor, in the braidings themselves; Meant to catch the sign of `k` flipped, a single braiding, and a twist on the first
factor.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedRegular_actionAssoc_one (m : TwistedRegularBimodule A 1) (x y : Fin 2 → A) :
    (MonoidalRightAction.actionAssocIso m x y).hom =
      (show A from m) ◁ ((𝟙 (x 0 ⊗ y 0) ⊗ₘ ((β_ (y 1) (x 1)).inv ≫ (β_ (x 1) (y 1)).inv)) ≫
        Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫
          (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom := by
  change (show A from m) ◁ ((𝟙 (x 0 ⊗ y 0) ⊗ₘ (monodromyAut A (x 1) (y 1) ^ (1 : ℤ)).inv) ≫
    Functor.OplaxMonoidal.δ (regularMul A 2) x y) ≫
      (αᵣ (show A from m) (x 0 ⊗ x 1) (y 0 ⊗ y 1)).hom = _
  rw [zpow_one]
  rfl

/-- The tensor structure `twistedActionMonoidal A k` read in the braidings themselves: that of
`T` followed by `id ⊗ (σ_{Y,X} σ_{X,Y})^k` on the second factor, the automorphism
`σ_{X,Y} ≫ σ_{Y,X}` of `X ⊗ Y` raised to the power `k`; Meant to catch
a single braiding, the opposite composite, and the twist on the first factor.
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
theorem twistedAction_μ_doubleBraiding (k : ℤ) (x y : Fin 2 → A) :
    Functor.LaxMonoidal.μ (twistedAction A k) x y =
      Functor.LaxMonoidal.μ (regularMul A 2) x y ≫
        (𝟙 (x 0 ⊗ y 0) ⊗ₘ ((show Aut (x 1 ⊗ y 1) from β_ (x 1) (y 1) ≪≫ β_ (y 1) (x 1)) ^ k).hom) :=
  rfl

end TwistedAction

end CategoryTheory.TwistedBimoduleSanity
