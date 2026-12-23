import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.FurtherTheorems.LocalModules.ToricBoson
import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Canon.FurtherTheorems.LocalModules.Maps
import Canon.TensorCat.LocalModule.Braided.Sanity

/-!
# Tests for the maps between the Grothendieck rings of a category and of its local modules

* The columns of the first matrix are the classes of the objects of the simple local modules. Those
  of the second are the classes of the free modules, projected to the local modules.
* Over the unit object, whose modules are the objects, both matrices are the identity.
* For a condensable algebra the two matrices are transposes of each other, and both have the entry
  `1` at the unit objects.
* Example: for the algebra `A = 𝟙 ⊕ (1, 0)` of a boson of the toric code, `A` is the only simple
  local module. It contains the two lines of degree `(a, 0)`, and it is the free module on each of
  them. The free modules on the other two lines have no local part.
-/

namespace FurtherTheorems.LocalModuleMapsSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat TensorCat.LocalMod

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] {A : C} [MonObj A]

/-- Value. The entry of the map that forgets the actions does not depend on the choice of the simple
objects. -/
theorem forgetMatrix_mk_mk (V : C) [Simple V] (M : LocalMod A) [Simple M] :
    forgetMatrix k A (SimpleClass.mk V) (SimpleClass.mk M) = Module.finrank k (V ⟶ M.X) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso V
  obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso M
  exact congrArg Nat.cast (Linear.homCongr k e ((forget A).mapIso f)).finrank_eq

variable [MonoidalLinear k C]

/-- Value. The entry of the map to the local modules does not depend on the choice of the simple
objects. -/
theorem freeMatrix_mk_mk (M : LocalMod A) [Simple M] (V : C) [Simple V] :
    freeMatrix k A (SimpleClass.mk M) (SimpleClass.mk V) =
      Module.finrank k ((toRightMod A).obj M ⟶ RightMod.free A V) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso V
  obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso M
  exact congrArg Nat.cast (Linear.homCongr k ((toRightMod A).mapIso f)
    (RightMod.isoMk (M := RightMod.free A _) (N := RightMod.free A _) (whiskerRightIso e A)
      (by simp [RightMod.free, whisker_exchange]))).finrank_eq

end Values

section Grothendieck

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [IsFusion k C]
  {A : C} [MonObj A]

/-- Property. The class of the object of a simple local module is the sum of the classes of the
simple objects, with the entries of its column as coefficients. -/
theorem mk_X_eq_sum [Fintype (SimpleClass C)] (M : LocalMod A) [Simple M] :
    ∃ n : SimpleClass C → ℕ, GrothendieckRing.mk M.X = ∑ V, n V • GrothendieckRing.mk V.out ∧
      ∀ V, forgetMatrix k A V (SimpleClass.mk M) = n V := by
  refine ⟨fun V => Module.finrank k (V.out ⟶ M.X), ?_, fun V => ?_⟩
  · simpa using GrothendieckRing.mk_eq_sum_finrank_smul k M.X
  · obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso M
    exact congrArg Nat.cast (Linear.homCongr k (Iso.refl _) ((forget A).mapIso f)).finrank_eq

variable [MonoidalLinear k C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]

/-- A simple local module is simple as a module. -/
theorem simple_toRightMod_obj (hA : IsCondensable k A) (M : LocalMod A) [Simple M] :
    Simple ((toRightMod A).obj M) := by
  have : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := IsLocallyFinite.hasKernels k (LocalMod A)
  have : ∀ X Y : LocalMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [finrank_end_toRightMod]
  exact finrank_endomorphism_simple_eq_one k M

/-- Property. Let `P` be the projection of the Grothendieck ring of all modules to that of the local
modules that keeps the classes of the simple local modules and takes those of the other simple
modules to zero. It takes the class of the free module on a simple object to the sum of the classes
of the simple local modules, with the entries of the column of the object as coefficients. -/
theorem exists_projection_mk_free_eq_sum (hA : IsCondensable k A)
    [Fintype (SimpleClass (LocalMod A))] :
    ∃ P : GrothendieckRing (RightMod A) →+ GrothendieckRing (LocalMod A),
      (∀ M : LocalMod A, Simple M →
        P (GrothendieckRing.mk ((toRightMod A).obj M)) = GrothendieckRing.mk M) ∧
      (∀ R : RightMod A, Simple R → ¬ RightMod.isLocal A R → P (GrothendieckRing.mk R) = 0) ∧
      ∀ (V : C) (_ : Simple V), ∃ n : SimpleClass (LocalMod A) → ℕ,
        P (GrothendieckRing.mk (RightMod.free A V)) = ∑ M, n M • GrothendieckRing.mk M.out ∧
          ∀ M, freeMatrix k A M (SimpleClass.mk V) = n M := by
  classical
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := SimpleClass.finite_of_isFiniteAbelian k (RightMod A)
  let _ := Fintype.ofFinite (SimpleClass (RightMod A))
  have hs : ∀ R : RightMod A, (h : RightMod.isLocal A R) → Simple R → Simple (ofRightMod R h) :=
    fun R h _ => by
      have := IsLocallyFinite.hasKernels k (RightMod A)
      have : ∀ X Y : RightMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
      refine simple_of_finrank_end_eq_one k _ ?_
      rw [← finrank_end_toRightMod]
      exact finrank_endomorphism_simple_eq_one k R
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := RightMod A)
  let φ : SimpleClass (RightMod A) → GrothendieckRing (LocalMod A) := fun R =>
    if h : RightMod.isLocal A R.out then GrothendieckRing.mk (ofRightMod R.out h) else 0
  have hP : ∀ R, b.constr ℤ φ (GrothendieckRing.mk R.out) = φ R := fun R => by
    rw [← hb]
    exact b.constr_basis ℤ φ R
  have hP' : ∀ (R : RightMod A) (_ : Simple R),
      b.constr ℤ φ (GrothendieckRing.mk R) = φ (SimpleClass.mk R) := fun R _ => by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso R
    rw [← hP, GrothendieckRing.mk_eq_of_iso e]
  have hφ : ∀ (M : LocalMod A) (R : SimpleClass (RightMod A)),
      Nonempty (R.out ≅ (toRightMod A).obj M) → φ R = GrothendieckRing.mk M := fun M R ⟨e⟩ =>
    (dif_pos ((RightMod.isLocal A).prop_of_iso e.symm M.act_local)).trans
      (GrothendieckRing.mk_eq_of_iso ((toRightModFullyFaithful A).preimageIso e))
  refine ⟨(b.constr ℤ φ).toAddMonoidHom, fun M hM => ?_, fun R hR h => ?_, fun V hV =>
    ⟨fun M => Module.finrank k ((toRightMod A).obj M.out ⟶ RightMod.free A V), ?_, fun M => ?_⟩⟩
  · have := simple_toRightMod_obj hA M
    exact (hP' _ this).trans (hφ M _ (SimpleClass.nonempty_out_mk_iso _))
  · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso R
    exact (hP' R hR).trans (dif_neg fun h' => h ((RightMod.isLocal A).prop_of_iso e h'))
  · have hsim : ∀ M : SimpleClass (LocalMod A), Simple ((toRightMod A).obj M.out) := fun M =>
      simple_toRightMod_obj hA M.out
    refine (congrArg (b.constr ℤ φ) (GrothendieckRing.mk_eq_sum_finrank_smul k _)).trans ?_
    rw [map_sum]
    refine (Fintype.sum_of_injective (fun M => SimpleClass.mk ((toRightMod A).obj M.out))
      (fun M M' h => ?_) _ _ (fun R hR => ?_) fun M => ?_).symm
    · obtain ⟨t⟩ := (SimpleClass.mk_eq_mk_iff ((toRightMod A).obj M.out)
        ((toRightMod A).obj M'.out)).1 h
      exact SimpleClass.eq_of_nonempty_out_iso ⟨(toRightModFullyFaithful A).preimageIso t⟩
    · rw [map_zsmul, hP]
      refine (congrArg _ (dif_neg fun h => hR ?_)).trans (smul_zero _)
      have := hs R.out h inferInstance
      obtain ⟨t⟩ := SimpleClass.nonempty_out_mk_iso (ofRightMod R.out h)
      exact ⟨SimpleClass.mk (ofRightMod R.out h), ((SimpleClass.mk_eq_mk_iff _ R.out).2
        ⟨(toRightMod A).mapIso t⟩).trans (SimpleClass.mk_out R)⟩
    · obtain ⟨t⟩ := SimpleClass.nonempty_out_mk_iso ((toRightMod A).obj M.out)
      rw [map_zsmul, hP, hφ M.out _ ⟨t⟩, natCast_zsmul,
        (Linear.homCongr k t (Iso.refl (RightMod.free A V))).finrank_eq]
  · rw [← SimpleClass.mk_out M, freeMatrix_mk_mk, SimpleClass.mk_out]

/-- Property. For a condensable algebra the two matrices are transposes of each other. -/
theorem freeMatrix_eq_transpose (hA : IsCondensable k A) :
    freeMatrix k A = (forgetMatrix k A).transpose := by
  have : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  refine Matrix.ext fun M V => congrArg Nat.cast ?_
  have := simple_toRightMod_obj hA M.out
  rw [finrank_hom_simple_comm k, (RightMod.freeHomLinearEquiv k V.out _).finrank_eq]
  rfl

end Grothendieck

section Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism between the objects of two modules over the unit object commutes with the actions. -/
theorem act_comp_eq (N M : LocalMod (𝟙_ C)) (f : N.X ⟶ M.X) : N.act ≫ f = f ▷ 𝟙_ C ≫ M.act := by
  have h : ∀ K : LocalMod (𝟙_ C), K.act = (ρ_ K.X).hom := fun K => by simpa using K.act_one
  rw [h, h, rightUnitor_naturality]

variable [Preadditive C] [MonoidalPreadditive C]

/-- A simple object is a simple module over the unit object. -/
theorem simple_unitMod (W : C) [Simple W] : Simple (unitMod W) := by
  refine ⟨fun {N} f hf => ?_⟩
  have hm : Mono f.1 := ⟨fun {Z} g h hgh => by
    let g' : unitMod Z ⟶ N := ⟨g, act_comp_eq (unitMod Z) N g⟩
    let h' : unitMod Z ⟶ N := ⟨h, act_comp_eq (unitMod Z) N h⟩
    exact congrArg Subtype.val ((cancel_mono f).1 (Subtype.ext hgh : g' ≫ f = h' ≫ f))⟩
  refine Iff.trans ⟨fun h => (inferInstance : IsIso ((forget (𝟙_ C)).map f)), fun h => ?_⟩
    ((@Simple.mono_isIso_iff_nonzero _ _ _ W _ _ f.1 hm).trans
      (not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))
  have h' : IsIso f.1 := h
  exact (isoMk (asIso f.1) f.2).isIso_hom

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C] (V W : C) [Simple V]
  [Simple W] [Simple (unitMod W)]

open scoped Classical in
/-- Value. Over the unit object the first matrix is the identity. -/
theorem forgetMatrix_tensorUnit :
    forgetMatrix k (𝟙_ C) (SimpleClass.mk V) (SimpleClass.mk (unitMod W)) =
      if Nonempty (V ≅ W) then 1 else 0 := by
  have := IsLocallyFinite.hasKernels k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  rw [forgetMatrix_mk_mk]
  exact (congrArg Nat.cast (finrank_hom_simple_simple k V W)).trans (by split_ifs <;> simp)

variable [MonoidalLinear k C]

open scoped Classical in
/-- Value. Over the unit object the second matrix is the identity. -/
theorem freeMatrix_tensorUnit :
    freeMatrix k (𝟙_ C) (SimpleClass.mk (unitMod W)) (SimpleClass.mk V) =
      if Nonempty (W ≅ V) then 1 else 0 := by
  have := IsLocallyFinite.hasKernels k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h : Module.finrank k ((toRightMod (𝟙_ C)).obj (unitMod W) ⟶ RightMod.free (𝟙_ C) V) =
      Module.finrank k (W ⟶ V) := by
    refine LinearEquiv.finrank_eq ⟨⟨⟨fun f => f.1 ≫ (ρ_ V).hom,
      fun f g => Preadditive.add_comp _ _ _ _ _ _⟩, fun r f => Linear.smul_comp _ _ _ _ _ _⟩,
      fun g => ⟨g ≫ (ρ_ V).inv, ?_⟩, fun f => ?_, fun g => ?_⟩
    · simp [RightMod.free, unitMod, toRightMod]
    · exact Subtype.ext ((Category.assoc _ _ _).trans
        ((congrArg (f.1 ≫ ·) (ρ_ V).hom_inv_id).trans (Category.comp_id _)))
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (ρ_ V).inv_hom_id).trans
        (Category.comp_id _))
  rw [freeMatrix_mk_mk, h, finrank_hom_simple_simple k W V]
  split_ifs <;> simp

end Trivial

section Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [Simple (𝟙_ C)]
  {A : C} [MonObj A] [IsCommMonObj A] [Simple (LocalMod.unit A)]

/-- Value. A connected algebra contains the unit object once. -/
theorem forgetMatrix_unit_unit (hA : IsCondensable k A) :
    forgetMatrix k A (SimpleClass.mk (𝟙_ C)) (SimpleClass.mk (LocalMod.unit A)) = 1 := by
  rw [forgetMatrix_mk_mk]
  exact (congrArg Nat.cast hA.2.2).trans Nat.cast_one

variable [IsAlgClosed k] [MonoidalLinear k C] [IsFusion k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]

/-- Value. The free module on the unit object is the algebra itself. -/
theorem freeMatrix_unit_unit (hA : IsCondensable k A) :
    freeMatrix k A (SimpleClass.mk (LocalMod.unit A)) (SimpleClass.mk (𝟙_ C)) = 1 := by
  rw [freeMatrix_eq_transpose hA, Matrix.transpose_apply, forgetMatrix_unit_unit hA]

end Unit

section Toric

open ToricBoson

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- Example. For the algebra `A = 𝟙 ⊕ (1, 0)` of a boson of the toric code there is one simple local
module, which contains the lines of degree `(0, 0)` and `(1, 0)` once and the other two not at all.
It occurs once in the free modules on the first two lines and not at all in those on the other two.
-/
theorem exists_toric_values :
    ∃ (A : Toric) (_ : MonObj A) (_ : IsCommMonObj A) (M : SimpleClass (LocalMod A)),
      IsCondensable ℂ A ∧ (∀ N, N = M) ∧
        ∀ a b, forgetMatrix ℂ A (SimpleClass.mk (anyon a b)) M = (if b = 0 then 1 else 0) ∧
          freeMatrix ℂ A M (SimpleClass.mk (anyon a b)) = if b = 0 then 1 else 0 := by
  obtain ⟨A, _, _, hA, hf, -, hs, hu⟩ := exists_algebra
  have hL : IsFusion ℂ (LocalMod A) := isFusion_of_isNondegenerate ℂ
    (VecG.hasTrivialMugerCenter (VecG.toricCocycle_nondegenerate two_ne_zero)) hA
  have h : ∀ a b, forgetMatrix ℂ A (SimpleClass.mk (anyon a b)) (SimpleClass.mk (LocalMod.unit A)) =
      if b = 0 then 1 else 0 := fun a b => by
    rw [forgetMatrix_mk_mk]
    refine (congrArg Nat.cast (hf a b)).trans ?_
    split_ifs <;> simp
  refine ⟨A, inferInstance, inferInstance, SimpleClass.mk (LocalMod.unit A), hA, fun N => ?_,
    fun a b => ⟨h a b, ?_⟩⟩
  · rw [← SimpleClass.mk_out N]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 (hu N.out inferInstance)
  · rw [freeMatrix_eq_transpose hA, Matrix.transpose_apply, h]

end Toric

end FurtherTheorems.LocalModuleMapsSanity
