import Canon.Lemmas.Algebra.Homology.LeftResolutionAugmentation
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.TotalComplex

/-!
# Split functorial resolutions

Let a functorial left resolution cover every object `F M` in its image by a split epimorphism.
Then the objects covered by a split epimorphism are closed under retracts, and for such an object
the augmentation of the resolution is a homotopy equivalence, so every additive functor sends it
to a quasi-isomorphism.

## Main results

* `CategoryTheory.Abelian.LeftResolution.exists_homotopyEquiv_augmentation_app`
* `CategoryTheory.Abelian.LeftResolution.quasiIso_map_extendAugmentation_app`
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace CategoryTheory.Abelian.LeftResolution

variable {A : Type u} [Category.{v} A] [Abelian A] (Λ : LeftResolution (𝟭 A))

omit [Abelian A] in
/-- A retract of an object covered by a split epimorphism is covered by one. -/
lemma isSplitEpi_π_app_of_retract {X W : A} (r : Retract X W) (hW : IsSplitEpi (Λ.π.app W)) :
    IsSplitEpi (Λ.π.app X) :=
  ⟨⟨⟨r.i ≫ section_ (Λ.π.app W) ≫ Λ.F.map r.r, by
    rw [Category.assoc, Category.assoc]
    erw [Λ.π.naturality r.r, IsSplitEpi.id_assoc, r.retract]
    rfl⟩⟩⟩

/-- A term of a total complex is covered by a split epimorphism when the entries are. -/
theorem isSplitEpi_π_app_total_X {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (K : HomologicalComplex₂ A c₁ c₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
    [DecidableEq I₁₂] [K.HasTotal c₁₂] (h : ∀ p q, IsSplitEpi (Λ.π.app ((K.X p).X q))) (n : I₁₂) :
    IsSplitEpi (Λ.π.app ((K.total c₁₂).X n)) :=
  ⟨⟨⟨K.totalDesc fun p q hpq =>
      section_ (Λ.π.app ((K.X p).X q)) ≫ Λ.F.map (K.ιTotal c₁₂ p q n hpq),
    HomologicalComplex₂.total.hom_ext _ fun p q hpq => by
      rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc]
      erw [Λ.π.naturality, IsSplitEpi.id_assoc, Category.comp_id]
      rfl⟩⟩⟩

variable (hF : ∀ M, IsSplitEpi (Λ.π.app (Λ.F.obj M))) (X : A)
include hF

/-- Every term of a resolution is covered by a split epimorphism. -/
lemma isSplitEpi_π_app_chainComplex_X (m : ℕ) :
    IsSplitEpi (Λ.π.app ((Λ.chainComplex X).X m)) := by
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty ((Λ.chainComplex X).X m ≅ Λ.F.obj M) :=
    match m with
    | 0 => ⟨_, ⟨Λ.chainComplexXZeroIso X⟩⟩
    | 1 => ⟨_, ⟨Λ.chainComplexXOneIso X⟩⟩
    | m + 2 => ⟨_, ⟨Λ.chainComplexXIso X m⟩⟩
  exact Λ.isSplitEpi_π_app_of_retract e.retract (hF M)

/-- Every term of an extended resolution is covered by a split epimorphism. -/
lemma isSplitEpi_π_app_extend_X (q : ℤ) : IsSplitEpi
    (Λ.π.app (((Λ.chainComplex X).extend ComplexShape.embeddingDownNat).X q)) := by
  by_cases h : ∃ n, ComplexShape.embeddingDownNat.f n = q
  · obtain ⟨n, hn⟩ := h
    exact Λ.isSplitEpi_π_app_of_retract
      ((Λ.chainComplex X).extendXIso ComplexShape.embeddingDownNat hn).retract
      (Λ.isSplitEpi_π_app_chainComplex_X hF X n)
  · exact Λ.isSplitEpi_π_app_of_retract
      ⟨0, 0, ((Λ.chainComplex X).isZero_extend_X _ q fun n hn => h ⟨n, hn⟩).eq_of_src _ _⟩
      (hF X)

/-- A contracting map in one degree extends to the next one. -/
lemma exists_contraction_step (n : ℕ)
    (t : (Λ.chainComplex X).X n ⟶ (Λ.chainComplex X).X (n + 1))
    (ht : (Λ.chainComplex X).d (n + 1) n ≫ t ≫ (Λ.chainComplex X).d (n + 1) n =
      (Λ.chainComplex X).d (n + 1) n) :
    ∃ t', t' ≫ (Λ.chainComplex X).d (n + 2) (n + 1) + (Λ.chainComplex X).d (n + 1) n ≫ t = 𝟙 _ := by
  let d : (Λ.chainComplex X).X (n + 1) ⟶ (Λ.chainComplex X).X n :=
    (Λ.chainComplex X).d (n + 1) n
  let r : (Λ.chainComplex X).X (n + 1) ⟶ kernel d := kernel.lift d (𝟙 _ - d ≫ t)
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, sub_self])
  have hr : kernel.ι d ≫ r = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι d), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
      kernel.condition_assoc, zero_comp, sub_zero, Category.comp_id, Category.id_comp]
  have : IsSplitEpi (Λ.π.app (kernel d)) :=
    Λ.isSplitEpi_π_app_of_retract ⟨kernel.ι d, r, hr⟩
      (Λ.isSplitEpi_π_app_chainComplex_X hF X (n + 1))
  refine ⟨r ≫ section_ (Λ.π.app (kernel d)) ≫ (Λ.chainComplexXIso X n).inv, ?_⟩
  rw [show (Λ.chainComplex X).d (n + 2) (n + 1) = _ from Λ.map_chainComplex_d X n]
  change (r ≫ section_ (Λ.π.app (kernel d)) ≫ (Λ.chainComplexXIso X n).inv) ≫
    (Λ.chainComplexXIso X n).hom ≫ Λ.π.app (kernel d) ≫ kernel.ι d + d ≫ t = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [IsSplitEpi.id_assoc]
  rw [kernel.lift_ι, sub_add_cancel]

/-- The augmentation at an object covered by a split epimorphism is a homotopy equivalence. -/
theorem exists_homotopyEquiv_augmentation_app (hX : IsSplitEpi (Λ.π.app X)) :
    ∃ e : HomotopyEquiv (Λ.chainComplex X) ((ChainComplex.single₀ A).obj X),
      e.hom = Λ.augmentation.app X := by
  let C := Λ.chainComplex X
  let ε : C.X 0 ⟶ X := (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X
  let s : X ⟶ C.X 0 := section_ (Λ.π.app X) ≫ (Λ.chainComplexXZeroIso X).inv
  have hs : s ≫ ε = 𝟙 X := by
    simp only [s, ε, Category.assoc, Iso.inv_hom_id_assoc]
    exact IsSplitEpi.id _
  let l : Λ.F.obj X ⟶ kernel (Λ.π.app X) := kernel.lift _ (𝟙 _ - Λ.π.app X ≫ section_ _)
    (by erw [Preadditive.sub_comp, Category.id_comp, Category.assoc, IsSplitEpi.id, Category.comp_id,
      sub_self])
  have hl : kernel.ι (Λ.π.app X) ≫ l = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι (Λ.π.app X)), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
      kernel.condition_assoc, zero_comp, sub_zero, Category.comp_id, Category.id_comp]
  have : IsSplitEpi (Λ.π.app (kernel (Λ.π.app X))) :=
    Λ.isSplitEpi_π_app_of_retract ⟨kernel.ι _, l, hl⟩ (hF X)
  let t₀ : C.X 0 ⟶ C.X 1 := (Λ.chainComplexXZeroIso X).hom ≫ l ≫
    section_ (Λ.π.app (kernel (Λ.π.app X))) ≫ (Λ.chainComplexXOneIso X).inv
  have h₀ : t₀ ≫ C.d 1 0 + ε ≫ s = 𝟙 _ := by
    rw [show C.d 1 0 = _ from Λ.map_chainComplex_d_1_0 X]
    simp only [t₀, ε, s, C]
    dsimp
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [IsSplitEpi.id_assoc, kernel.lift_ι_assoc]
    simp [Preadditive.comp_sub, Preadditive.sub_comp]
  have ht₀ : C.d 1 0 ≫ t₀ ≫ C.d 1 0 = C.d 1 0 := by
    rw [eq_sub_of_add_eq h₀, Preadditive.comp_sub, ← Category.assoc, Λ.d_1_0_π X, zero_comp,
      sub_zero, Category.comp_id]
  choose g hg using fun n (t : {t // C.d (n + 1) n ≫ t ≫ C.d (n + 1) n = C.d (n + 1) n}) =>
    Λ.exists_contraction_step hF X n t.1 t.2
  let t : ∀ n, {t // C.d (n + 1) n ≫ t ≫ C.d (n + 1) n = C.d (n + 1) n} := fun n =>
    Nat.rec (motive := fun n => {t // C.d (n + 1) n ≫ t ≫ C.d (n + 1) n = C.d (n + 1) n})
      ⟨t₀, ht₀⟩ (fun m t => ⟨g m t, by
        rw [eq_sub_of_add_eq (hg m t), Preadditive.comp_sub, Category.comp_id,
          C.d_comp_d_assoc, zero_comp, sub_zero]⟩) n
  let φ := Λ.augmentation.app X
  let ψ : (ChainComplex.single₀ A).obj X ⟶ C := (ChainComplex.fromSingle₀Equiv C X).symm s
  have hψ : ψ ≫ φ = 𝟙 _ := by
    refine HomologicalComplex.to_single_hom_ext ?_
    change ψ.f 0 ≫ (Λ.augmentationApp X).f 0 = _
    rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, augmentationApp_f_zero]
    exact hs
  refine ⟨{
    hom := φ
    inv := ψ
    homotopyHomInvId := (Homotopy.symm
      { hom := fun i j => if h : i + 1 = j then (t i).1 ≫ eqToHom (congrArg C.X h) else 0
        zero := fun i j hij => dif_neg hij
        comm := fun n => ?_ })
    homotopyInvHomId := Homotopy.ofEq hψ }, rfl⟩
  rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), dif_pos rfl, eqToHom_refl,
    Category.comp_id]
  obtain _ | m := n
  · rw [dNext_eq_zero _ _ (by simp)]
    change 𝟙 (C.X 0) = 0 + t₀ ≫ C.d 1 0 + (Λ.augmentationApp X).f 0 ≫ ψ.f 0
    rw [zero_add, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, augmentationApp_f_zero]
    exact h₀.symm
  · rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl), dif_pos rfl, eqToHom_refl,
      Category.comp_id]
    change 𝟙 (C.X (m + 1)) = C.d (m + 1) m ≫ (t m).1 + g m (t m) ≫ C.d (m + 2) (m + 1) +
      (Λ.augmentationApp X).f (m + 1) ≫ ψ.f (m + 1)
    rw [(HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 X (m + 1)
      (by omega)).eq_of_tgt ((Λ.augmentationApp X).f (m + 1)) 0, zero_comp, add_zero]
    exact (hg m (t m)).symm.trans (add_comm _ _)

/-- An additive functor sends the augmentation at an object covered by a split epimorphism to a
quasi-isomorphism. -/
theorem quasiIso_map_extendAugmentation_app (hX : IsSplitEpi (Λ.π.app X)) {B : Type u'}
    [Category.{v'} B] [Abelian B] (H : A ⥤ B) [H.Additive] :
    QuasiIso ((H.mapHomologicalComplex _).map (Λ.extendAugmentation.app X)) := by
  obtain ⟨e, he⟩ := Λ.exists_homotopyEquiv_augmentation_app hF X hX
  let e' : HomotopyEquiv ((ComplexShape.embeddingDownNat.extendFunctor A).obj (Λ.chainComplex X))
      ((ComplexShape.embeddingDownNat.extendFunctor A).obj ((ChainComplex.single₀ A).obj X)) :=
    { hom := HomologicalComplex.extendMap e.hom _
      inv := HomologicalComplex.extendMap e.inv _
      homotopyHomInvId := (Homotopy.ofEq (HomologicalComplex.extendMap_comp _ _ _).symm).trans
        ((e.homotopyHomInvId.extend _).trans (Homotopy.ofEq (HomologicalComplex.extendMap_id _ _)))
      homotopyInvHomId := (Homotopy.ofEq (HomologicalComplex.extendMap_comp _ _ _).symm).trans
        ((e.homotopyInvHomId.extend _).trans (Homotopy.ofEq (HomologicalComplex.extendMap_id _ _))) }
  have : QuasiIso (H.mapHomotopyEquiv
      (e'.trans (HomotopyEquiv.ofIso (singleExtendIso.app X)))).hom := inferInstance
  change QuasiIso ((H.mapHomologicalComplex _).map
    (HomologicalComplex.extendMap (Λ.augmentation.app X) _ ≫ singleExtendIso.hom.app X))
  rw [← he]
  exact this

end CategoryTheory.Abelian.LeftResolution
