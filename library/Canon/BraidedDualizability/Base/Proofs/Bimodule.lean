import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAdjointBimoduleFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport
import Canon.BraidedDualizability.Base.Proofs.Universal

/-!
# Bimodule functors in the two parts of the library

`PrTensor.BimodCatB.Hom` and `Canon.BimoduleFunctor` keep the same functor and lineators; they
differ in the direction of the lineators in the middle axiom, and the first also records that
the functor is cocontinuous. A bimodule transformation is the same on both sides.

## Main definitions and results

* `BraidedDualizability.bimodHom`, `BraidedDualizability.bimodHomBack`: the translations.
* `BraidedDualizability.transEquiv`: bimodule transformations correspond.
* `BraidedDualizability.nonempty_equivalence_of_isEquivalence`: a bimodule functor whose
  underlying functor is an equivalence of categories is an equivalence of bimodule categories.
* `BraidedDualizability.bimodComposite`, `BraidedDualizability.bimodCompositeBack`: the
  translations of composites of bimodule categories.
* `BraidedDualizability.exists_bimodComposite`: composable bimodule categories have a
  composite.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open Canon.Bridge.PrTensorCells

attribute [local instance] bimoduleCategory

/-- Tensoring on the left in a translated tensor category preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft_tens {k : Type u} [Field k] (T : PrTensor.TensCat k)
    (X : (tens T).carrier) : PreservesFiniteColimits (tensorLeft X) :=
  Canon.TensorCat.preservesFiniteColimits_tensorLeft (tens T) X

/-- Tensoring on the right in a translated tensor category preserves finite colimits. -/
theorem preservesFiniteColimits_tensorRight_tens {k : Type u} [Field k] (T : PrTensor.TensCat k)
    (X : (tens T).carrier) : PreservesFiniteColimits (tensorRight X) :=
  Canon.TensorCat.preservesFiniteColimits_tensorRight (tens T) X

variable {k : Type u} [Field k] {C D : PrTensor.TensCat k} {M N P : PrTensor.BimodCatB C D}

/-- A morphism of bimodule categories as a bimodule functor of the other part of the library. -/
noncomputable abbrev bimodHom (F : M ⟶ N) :
    Canon.BimoduleFunctor k (tens C).carrier (tens D).carrier (bimod M).carrier
      (bimod N).carrier where
  toFunctor := F.toBimoduleFunctor.toFunctor
  rightExactLinear :=
      TensorCat.isRightExactLinear_iff_other.1 F.toBimoduleFunctor.isRightExactLinear
  leftLinear := F.toBimoduleFunctor.leftLinear
  rightLinear := F.toBimoduleFunctor.rightLinear
  μ_middle c m d :=
    ((TensorCat.middle_μ_iff_middle_δ F.toBimoduleFunctor.toFunctor c m d).2
      (F.toBimoduleFunctor.middle c m d)).symm

/-- A cocontinuous bimodule functor of the other part of the library as a morphism of bimodule
categories. -/
noncomputable abbrev bimodHomBack
    (F : Canon.BimoduleFunctor k (tens C).carrier (tens D).carrier (bimod M).carrier
      (bimod N).carrier)
    (hF : PreservesColimitsOfSize.{u, u} F.toFunctor) : M ⟶ N where
  toBimoduleFunctor :=
    { toFunctor := F.toFunctor
      leftLinear := F.leftLinear
      rightLinear := F.rightLinear
      isRightExactLinear := TensorCat.isRightExactLinear_iff_other.2 F.rightExactLinear
      middle := fun c m d =>
        (TensorCat.middle_μ_iff_middle_δ F.toFunctor c m d).1 (F.μ_middle c m d).symm }
  preservesColimits := hF

/-- A transformation commutes with the lineators exactly when it commutes with their
inverses, for a left action. -/
theorem μₗ_comm_iff {A X Y : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} X]
    [Category.{u} Y] [MonoidalLeftAction A X] [MonoidalLeftAction A Y] {F G : X ⥤ Y}
    [F.LeftLinear A] [G.LeftLinear A] (η : F ⟶ G) (a : A) (x : X) :
    μₗ F a x ≫ η.app (a ⊙ₗ x) = a ⊴ₗ η.app x ≫ μₗ G a x ↔
      δₗ F a x ≫ a ⊴ₗ η.app x = η.app (a ⊙ₗ x) ≫ δₗ G a x := by
  constructor
  · intro h
    rw [← cancel_mono (μₗ G a x), Category.assoc, Category.assoc, ← h,
      Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  · intro h
    rw [← cancel_mono (δₗ G a x), Category.assoc, Category.assoc, ← h,
      Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id, Functor.LeftLinear.μₗ_comp_δₗ_assoc]

/-- A transformation commutes with the lineators exactly when it commutes with their
inverses, for a right action. -/
theorem μᵣ_comm_iff {A X Y : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} X]
    [Category.{u} Y] [MonoidalRightAction A X] [MonoidalRightAction A Y] {F G : X ⥤ Y}
    [F.RightLinear A] [G.RightLinear A] (η : F ⟶ G) (x : X) (a : A) :
    μᵣ F x a ≫ η.app (x ⊙ᵣ a) = η.app x ⊵ᵣ a ≫ μᵣ G x a ↔
      δᵣ F x a ≫ η.app x ⊵ᵣ a = η.app (x ⊙ᵣ a) ≫ δᵣ G x a := by
  constructor
  · intro h
    rw [← cancel_mono (μᵣ G x a), Category.assoc, Category.assoc, ← h,
      Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
  · intro h
    rw [← cancel_mono (δᵣ G x a), Category.assoc, Category.assoc, ← h,
      Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]

/-- Bimodule transformations of the two parts of the library correspond, with the same components. -/
noncomputable def transEquiv {F G : M ⟶ N} : (F ⟶ G) ≃ (bimodHom F ⟶ bimodHom G) where
  toFun η :=
    { toNatTrans := η.1
      left_comm := fun c m => (μₗ_comm_iff η.1 c m).2 (η.2.1 c m)
      right_comm := fun m d => (μᵣ_comm_iff η.1 m d).2 (η.2.2 m d) }
  invFun θ := ⟨θ.toNatTrans, fun c m => (μₗ_comm_iff θ.toNatTrans c m).1 (θ.left_comm c m),
    fun m d => (μᵣ_comm_iff θ.toNatTrans m d).1 (θ.right_comm m d)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bimodule functors are isomorphic exactly when their translations are. -/
theorem nonempty_iso_bimodHom_iff {F G : M ⟶ N} :
    Nonempty (bimodHom F ≅ bimodHom G) ↔ Nonempty (F ≅ G) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨transEquiv.symm e.hom, transEquiv.symm e.inv, transEquiv.injective e.hom_inv_id,
      transEquiv.injective e.inv_hom_id⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨transEquiv e.hom, transEquiv e.inv, congrArg transEquiv e.hom_inv_id,
      congrArg transEquiv e.inv_hom_id⟩⟩

section Equivalence

/-- A bimodule functor whose underlying functor is an equivalence of categories is the forward
functor of an equivalence of bimodule categories. -/
theorem exists_equivalence_hom_eq (F : M ⟶ N) [F.toBimoduleFunctor.toFunctor.IsEquivalence] :
    ∃ e : Bicategory.Equivalence M N, e.hom = F := by
  let S := bimodHom F
  have : S.toFunctor.IsEquivalence := ‹_›
  let e := S.toFunctor.asEquivalence
  let adj : S.toFunctor ⊣ S.toFunctor.inv := e.toAdjunction
  have hR : Canon.IsRightExactLinear k S.toFunctor.inv :=
    TensorCat.isRightExactLinear_iff_other.1
      (TensorCat.IsRightExactLinear.inverse e F.toBimoduleFunctor.isRightExactLinear)
  let G : N ⟶ M := bimodHomBack (S.quasiInverse hR)
    (inferInstanceAs (PreservesColimitsOfSize.{u, u} e.inverse))
  have h₁ : Nonempty (bimodHom (F ≫ G) ≅ bimodHom (𝟙 M)) := by
    let v : ∀ x, S.toFunctor.inv.obj (S.toFunctor.obj x) ⟶ x := fun x => e.unitInv.app x
    have hz : ∀ x, S.toFunctor.map (v x) = adj.counit.app (S.toFunctor.obj x) :=
      fun x => (e.counit_app_functor x).symm
    refine ⟨Canon.BimoduleFunctor.isoOfNatIso e.unitIso.symm (fun c m => ?_) fun m d => ?_⟩
    · refine S.toFunctor.map_injective ?_
      change S.toFunctor.map ((Canon.rightAdjointμ adj c (S.toFunctor.obj m) ≫
          S.toFunctor.inv.map (μₗ S.toFunctor c m)) ≫ v (c ⊙ₗ m)) =
        S.toFunctor.map (c ⊴ₗ v m ≫ 𝟙 _)
      simp only [Category.comp_id, Functor.map_comp, Category.assoc, hz]
      rw [adj.counit_naturality, Canon.map_rightAdjointμ_assoc, ← hz]
      simp
    · refine S.toFunctor.map_injective ?_
      change S.toFunctor.map ((Canon.BimoduleFunctor.rightAdjointμᵣ S adj (S.toFunctor.obj m) d ≫
          S.toFunctor.inv.map (μᵣ S.toFunctor m d)) ≫ v (m ⊙ᵣ d)) =
        S.toFunctor.map (v m ⊵ᵣ d ≫ 𝟙 _)
      simp only [Category.comp_id, Functor.map_comp, Category.assoc, hz]
      rw [adj.counit_naturality, Canon.BimoduleFunctor.map_rightAdjointμᵣ_assoc, ← hz]
      simp
  have h₂ : Nonempty (bimodHom (G ≫ F) ≅ bimodHom (𝟙 N)) := by
    refine ⟨Canon.BimoduleFunctor.isoOfNatIso e.counitIso (fun c n => ?_) fun n d => ?_⟩
    · change (μₗ S.toFunctor c (S.toFunctor.inv.obj n) ≫
          S.toFunctor.map (Canon.rightAdjointμ adj c n)) ≫ adj.counit.app (c ⊙ₗ n) =
        c ⊴ₗ adj.counit.app n ≫ 𝟙 _
      rw [Category.comp_id, Category.assoc, Canon.map_rightAdjointμ,
        Functor.LeftLinear.μₗ_comp_δₗ_assoc]
    · change (μᵣ S.toFunctor (S.toFunctor.inv.obj n) d ≫
          S.toFunctor.map (Canon.BimoduleFunctor.rightAdjointμᵣ S adj n d)) ≫
            adj.counit.app (n ⊙ᵣ d) = adj.counit.app n ⊵ᵣ d ≫ 𝟙 _
      rw [Category.comp_id, Category.assoc, Canon.BimoduleFunctor.map_rightAdjointμᵣ,
        Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
  obtain ⟨η⟩ := nonempty_iso_bimodHom_iff.1 h₁
  obtain ⟨ε⟩ := nonempty_iso_bimodHom_iff.1 h₂
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, rfl⟩

/-- A bimodule functor whose underlying functor is an equivalence of categories is an
equivalence of bimodule categories. -/
theorem nonempty_equivalence_of_isEquivalence (F : M ⟶ N)
    [F.toBimoduleFunctor.toFunctor.IsEquivalence] : Nonempty (Bicategory.Equivalence M N) :=
  ⟨(exists_equivalence_hom_eq F).choose⟩

end Equivalence

section Composite

variable {E : PrTensor.TensCat k} {L : PrTensor.BimodCatB C D} {R : PrTensor.BimodCatB D E}
  {Q : PrTensor.BimodCatB C E}

/-- The balanced functor of a composite, with the inverse lineators of its outer actions, as a
bimodule balanced functor of the other part of the library. -/
noncomputable def bimodComposite (c : PrTensor.BimodCatB.Composite L R Q) :
    Canon.BimoduleBalancedFunctor k (tens C).carrier (tens D).carrier (tens E).carrier
      (bimod L).carrier (bimod R).carrier (bimod Q).carrier where
  toBalancedFunctor := c.functor.toOther
  leftIso (a : C.carrier) (m : L.carrier) (n : R.carrier) :=
    Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a m
  rightIso (m : L.carrier) (n : R.carrier) (e : E.carrier) :=
    Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n e
  leftIso_naturality_left f m n := μₗ_naturality_left (c.functor.functor.flip.obj n) f m
  leftIso_naturality_middle a _ _ g n := μₗ_naturality_right (c.functor.functor.flip.obj n) a g
  leftIso_naturality_right (a : C.carrier) (m : L.carrier) {n n' : R.carrier} (g : n ⟶ n') := by
    change a ⊴ₗ (c.functor.functor.obj m).map g ≫ μₗ (c.functor.functor.flip.obj n') a m =
      μₗ (c.functor.functor.flip.obj n) a m ≫ (c.functor.functor.obj (a ⊙ₗ m)).map g
    have h := c.bimoduleStructure.2.1 a m g
    rw [← cancel_epi (δₗ (c.functor.functor.flip.obj n) a m),
      Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    erw [← reassoc_of% h]
    simp
  rightIso_naturality_left {m m' : L.carrier} (f : m ⟶ m') (n : R.carrier) (e : E.carrier) := by
    change (c.functor.functor.map f).app n ⊵ᵣ e ≫ μᵣ (c.functor.functor.obj m') n e =
      μᵣ (c.functor.functor.obj m) n e ≫ (c.functor.functor.map f).app (n ⊙ᵣ e)
    have h := c.bimoduleStructure.2.2.1 f n e
    rw [← cancel_epi (δᵣ (c.functor.functor.obj m) n e),
      Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
    erw [← reassoc_of% h]
    simp
  rightIso_naturality_middle m _ _ g e := μᵣ_naturality_left (c.functor.functor.obj m) g e
  rightIso_naturality_right m n _ _ f := μᵣ_naturality_right (c.functor.functor.obj m) n f
  leftIso_assoc a a' m n := μₗ_associativity (c.functor.functor.flip.obj n) a a' m
  leftIso_unit m n := (μₗ_unitality (c.functor.functor.flip.obj n) m).symm
  rightIso_assoc m n e e' := μᵣ_associativity (c.functor.functor.obj m) n e e'
  rightIso_unit m n := (μᵣ_unitality (c.functor.functor.obj m) n).symm
  leftIso_balance (a : C.carrier) (m : L.carrier) (d : D.carrier) (n : R.carrier) := by
    change a ⊴ₗ (c.functor.balancing m d n).hom ≫
        μₗ (c.functor.functor.flip.obj (d ⊙ₗ n)) a m =
      μₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ d) ≫
        (c.functor.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m d).inv).app n ≫
          (c.functor.balancing (a ⊙ₗ m) d n).hom
    have h := c.bimoduleStructure.2.2.2.2.1 a m d n
    rw [← cancel_epi (δₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ d)),
      ← cancel_epi
        ((c.functor.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m d).hom).app n),
      Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    erw [← reassoc_of% h]
    simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rightIso_balance (m : L.carrier) (d : D.carrier) (n : R.carrier) (e : E.carrier) := by
    change (c.functor.balancing m d n).hom ⊵ᵣ e ≫ μᵣ (c.functor.functor.obj m) (d ⊙ₗ n) e =
      μᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n e ≫ (c.functor.balancing m d (n ⊙ᵣ e)).hom ≫
        (c.functor.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso d n e).inv
    have h := c.bimoduleStructure.2.2.2.2.2 m d n e
    rw [← cancel_epi (δᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n e),
      Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
    erw [← reassoc_of% h]
    simp
  leftIso_rightIso (a : C.carrier) (m : L.carrier) (n : R.carrier) (e : E.carrier) := by
    change μₗ (c.functor.functor.flip.obj n) a m ⊵ᵣ e ≫
        μᵣ (c.functor.functor.obj (a ⊙ₗ m)) n e =
      (TensorCat.BimoduleCategory.middleAssocIso a ((c.functor.functor.obj m).obj n) e).hom ≫
        a ⊴ₗ μᵣ (c.functor.functor.obj m) n e ≫
          μₗ (c.functor.functor.flip.obj (n ⊙ᵣ e)) a m
    have h := c.bimoduleStructure.2.2.2.1 a m n e
    rw [← cancel_epi (δₗ (c.functor.functor.flip.obj n) a m ⊵ᵣ e),
      ← cancel_epi (δᵣ (c.functor.functor.obj (a ⊙ₗ m)) n e)]
    erw [← reassoc_of% h]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc]

/-- A composite is a composite of the other part of the library, through the same balanced functor. -/
theorem isBalancedDeligneKellyProduct_bimodComposite (c : PrTensor.BimodCatB.Composite L R Q) :
    (bimodComposite c).toBalancedFunctor.IsBalancedDeligneKellyProduct :=
  (isRelativeDeligneKellyProduct_iff c.functor).1 c.isRelativeDeligneKellyProduct

variable (T : Canon.BimoduleBalancedFunctor k (tens C).carrier (tens D).carrier (tens E).carrier
  (bimod L).carrier (bimod R).carrier (bimod Q).carrier)

/-- The left lineators of a bimodule balanced functor of the other part of the library. -/
noncomputable abbrev balancedLeftLinear (n : R.carrier) :
    (T.toFunctor.flip.obj n).LeftLinear C.carrier :=
  TensorCat.leftLinearOfLineator (T.toFunctor.flip.obj n) (fun a m => (T.leftIso a m n).symm)
    (fun {a a'} f m => by
      change (T.toFunctor.map (f ⊵ₗ m)).app n ≫ (T.leftIso a' m n).inv =
        (T.leftIso a m n).inv ≫ f ⊵ₗ (T.toFunctor.obj m).obj n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_left f m n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a {m m'} g => by
      change (T.toFunctor.map (a ⊴ₗ g)).app n ≫ (T.leftIso a m' n).inv =
        (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.map g).app n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_middle a g n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a a' m => by
      change (T.leftIso (a ⊗ a') m n).inv ≫ (αₗ a a' ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (αₗ a a' m).hom).app n ≫ (T.leftIso a (a' ⊙ₗ m) n).inv ≫
          a ⊴ₗ (T.leftIso a' m n).inv
      rw [Iso.inv_comp_eq, reassoc_of% (T.leftIso_assoc a a' m n)]
      simp [← MonoidalLeftAction.actionHomRight_comp])
    (fun m => by
      change (T.leftIso (𝟙_ C.carrier) m n).inv ≫ (λₗ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (λₗ m).hom).app n
      rw [Iso.inv_comp_eq]
      exact (T.leftIso_unit m n).symm)

/-- The right lineators of a bimodule balanced functor of the other part of the library. -/
noncomputable abbrev balancedRightLinear (m : L.carrier) :
    (T.toFunctor.obj m).RightLinear E.carrier :=
  TensorCat.rightLinearOfLineator (T.toFunctor.obj m) (fun n e => (T.rightIso m n e).symm)
    (fun n {e e'} f => by
      change (T.toFunctor.obj m).map (n ⊴ᵣ f) ≫ (T.rightIso m n e').inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).obj n ⊴ᵣ f
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_right m n f), Iso.hom_inv_id,
        Category.comp_id])
    (fun {n n'} g e => by
      change (T.toFunctor.obj m).map (g ⊵ᵣ e) ≫ (T.rightIso m n' e).inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).map g ⊵ᵣ e
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_middle m g e), Iso.hom_inv_id,
        Category.comp_id])
    (fun n e e' => by
      change (T.rightIso m n (e ⊗ e')).inv ≫ (αᵣ ((T.toFunctor.obj m).obj n) e e').hom =
        (T.toFunctor.obj m).map (αᵣ n e e').hom ≫ (T.rightIso m (n ⊙ᵣ e) e').inv ≫
          (T.rightIso m n e).inv ⊵ᵣ e'
      rw [Iso.inv_comp_eq, reassoc_of% (T.rightIso_assoc m n e e')]
      simp [← MonoidalRightAction.comp_actionHomLeft])
    (fun n => by
      change (T.rightIso m n (𝟙_ E.carrier)).inv ≫ (ρᵣ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.obj m).map (ρᵣ n).hom
      rw [Iso.inv_comp_eq]
      exact (T.rightIso_unit m n).symm)

/-- The lineators of a bimodule balanced functor of the other part of the library make it a balanced
functor of bimodule categories. -/
theorem isBimoduleBalanced_ofOther :
    letI : ∀ n, Functor.LeftLinear
        ((TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).functor.flip.obj n) C.carrier :=
      fun n => balancedLeftLinear T n
    letI : ∀ m, Functor.RightLinear
        ((TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).functor.obj m) E.carrier :=
      fun m => balancedRightLinear T m
    (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).IsBimoduleBalanced C.carrier
      E.carrier := by
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n e => ?_, fun a m n e => ?_,
      fun a m d n => ?_, fun m d n e => ?_⟩
  · change (T.toFunctor.obj (a ⊙ₗ m)).map g ≫ (T.leftIso a m n').inv =
      (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.obj m).map g
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_right a m g), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.toFunctor.map f).app (n ⊙ᵣ e) ≫ (T.rightIso m' n e).inv =
      (T.rightIso m n e).inv ≫ (T.toFunctor.map f).app n ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_left f n e), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.leftIso a m (n ⊙ᵣ e)).inv ≫ a ⊴ₗ (T.rightIso m n e).inv =
      (T.rightIso (a ⊙ₗ m) n e).inv ≫ (T.leftIso a m n).inv ⊵ᵣ e ≫
        (TensorCat.BimoduleCategory.middleAssocIso a ((T.toFunctor.obj m).obj n) e).hom
    rw [Iso.eq_inv_comp, ← cancel_epi ((T.leftIso a m n).hom ⊵ᵣ e)]
    erw [reassoc_of% (T.leftIso_rightIso a m n e)]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionHomRight_comp]
    rfl
  · change (T.balance (a ⊙ₗ m) d n).hom ≫ (T.leftIso a m (d ⊙ₗ n)).inv =
      (T.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso a m d).hom).app n ≫
        (T.leftIso a (m ⊙ᵣ d) n).inv ≫ a ⊴ₗ (T.balance m d n).hom
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, T.leftIso_balance,
      Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    erw [Iso.hom_inv_id]
    simp
  · change (T.balance m d (n ⊙ᵣ e)).hom ≫
        (T.toFunctor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso d n e).inv ≫
          (T.rightIso m (d ⊙ₗ n) e).inv =
      (T.rightIso (m ⊙ᵣ d) n e).inv ≫ (T.balance m d n).hom ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← cancel_mono (T.rightIso m (d ⊙ₗ n) e).hom, Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, T.rightIso_balance]
    rfl

/-- A bimodule balanced functor of the other part of the library that is a balanced Deligne–Kelly product
presents a composite. -/
noncomputable def bimodCompositeBack (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    PrTensor.BimodCatB.Composite L R Q where
  functor := TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor
  isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_ofOther hT
  bimoduleStructure :=
    ⟨(balancedLeftLinear T, balancedRightLinear T), isBimoduleBalanced_ofOther T⟩

variable (L R) in
/-- Composable bimodule categories have a composite. -/
theorem exists_bimodComposite :
    ∃ Q : PrTensor.BimodCatB C E, Nonempty (PrTensor.BimodCatB.Composite L R Q) := by
  have := D.isPrTensor.locallyPresentable
  have := L.isLocallyPresentable
  have := R.isLocallyPresentable
  have := D.isPrTensor.preservesColimits_tensorLeft
  have := D.isPrTensor.preservesColimits_tensorRight
  have := fun d => (L.rightAction_bilinear.1 d).2.2
  have := fun m => (L.rightAction_bilinear.2 m).2.2
  have := fun d => (R.leftAction_bilinear.1 d).2.2
  have := fun n => (R.leftAction_bilinear.2 n).2.2
  obtain ⟨U⟩ := exists_relativeDeligneKellyProduct (k := k) (A := D.carrier) (M := L.carrier)
    (N := R.carrier)
  obtain ⟨l, r, b, hl, hr, c, -⟩ :=
    PrTensor.BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct (A := C) (C := E)
      U.isUniversal
  exact ⟨_, ⟨c⟩⟩

end Composite

end BraidedDualizability
