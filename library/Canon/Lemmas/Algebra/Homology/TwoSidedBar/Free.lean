/-
The bar complex of a free module.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Tactic.Abel

/-!
# The bar complex of a free module

The free module on a generator at `A` is a summand of its free cover, so its bar complex with a
bimodule `K` contracts onto `K A` in degree zero, naturally in `A`: the derived tensor product of
the free module with `K` is `K A`.

## Main results

* `CategoryTheory.Linear.RightModule.corepMap`: maps of free modules from maps of generators.
* `CategoryTheory.Linear.RightModule.barFreeHomotopyEquiv`, `barFree_naturality`.
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum ZeroObject ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D] (K : PreBimodule k C D)
  [IsLinearBimodule K]

open AugmentedResolution (power diff step aug)

variable (k) in
/-- The map of free modules that precomposes with a morphism of generators. -/
def corepMap {A A' : C} (h : A ⟶ A') : corep k A' ⟶ corep k A :=
  ObjectProperty.homMk ((linearCoyoneda k C).map h.op)

theorem corepMap_app {A A' : C} (h : A ⟶ A') (B : C) (f : A' ⟶ B) :
    (corepMap k h).hom.app B f = h ≫ f :=
  rfl

/-- The section of the free cover of a free module: the generator with the given morphism. -/
def freeSection (A : C) : corep k A ⟶ (freeCover k C).obj (corep k A) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        (incl (corep k) (corep k A) A B ∘ₗ TensorProduct.mk k (A ⟶ A) (A ⟶ B) (𝟙 A))
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun (f : A ⟶ B) =>
        (familySum_map_incl (corep k) (corep k A) A g (𝟙 A) f).symm }

theorem freeSection_counit (A : C) : freeSection A ≫ (freeCounit k C).app (corep k A) = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun (f : A ⟶ B) =>
      (freeCounit_app_incl (corep k A) A B (𝟙 A) f).trans (Category.id_comp f)

open scoped Classical in
/-- The tensor product of a free module with a bimodule, at an object. -/
def augmentAt (A : C) (B : D) :
    ((bimoduleSum K).obj (corep k A)).obj.obj B →ₗ[k] (K.obj (Opposite.op A)).obj.obj B :=
  DirectSum.toModule k C _ fun A' => leftActLin K A A' B

theorem augmentAt_incl (A A' : C) (B : D) (f : A ⟶ A')
    (y : (K.obj (Opposite.op A')).obj.obj B) :
    augmentAt K A B (incl _ (corep k A) A' B (f ⊗ₜ y)) = (K.map f.op).hom.app B y := by
  classical
  unfold augmentAt incl
  erw [DirectSum.toModule_lof]
  rfl

/-- The augmentation of the bar complex of a free module. -/
def augment (A : C) : (bimoduleSum K).obj (corep k A) ⟶ K.obj (Opposite.op A) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (augmentAt K A B)
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun (f : A ⟶ A') y => ?_
        show augmentAt K A B' (((bimoduleSum K).obj (corep k A)).obj.map g (incl _ _ A' B (f ⊗ₜ y))) =
          (K.obj (Opposite.op A)).obj.map g (augmentAt K A B (incl _ _ A' B (f ⊗ₜ y)))
        erw [familySum_map_incl, augmentAt_incl, augmentAt_incl]
        exact ConcreteCategory.congr_hom ((K.map f.op).hom.naturality g) y }

omit [IsLinearBimodule K] in
/-- The generator tensored with the bimodule. -/
def generator (A : C) : K.obj (Opposite.op A) ⟶ (bimoduleSum K).obj (corep k A) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        (incl _ (corep k A) A B ∘ₗ
          TensorProduct.mk k (A ⟶ A) ((K.obj (Opposite.op A)).obj.obj B) (𝟙 A))
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun y =>
        (familySum_map_incl (fun A => K.obj (Opposite.op A)) (corep k A) A g (𝟙 A) y).symm }

theorem generator_augment (A : C) : generator K A ≫ augment K A = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun y => (augmentAt_incl K A A B (𝟙 A) y).trans (by
      rw [op_id, K.map_id])

theorem freeSection_act (A : C) :
    (bimoduleSum K).map (freeSection A) ≫ actMap K (corep k A) = augment K A ≫ generator K A :=
  familySum_hom_ext fun A' B (f : A ⟶ A') y => by
    show ((bimoduleAct K).app (corep k A)).hom.app B
        (((bimoduleSum K).map (freeSection A)).hom.app B (incl _ _ A' B (f ⊗ₜ y))) =
      (generator K A).hom.app B (augmentAt K A B (incl _ _ A' B (f ⊗ₜ y)))
    rw [augmentAt_incl]
    refine Eq.trans (congrArg (fun z => ((bimoduleAct K).app (corep k A)).hom.app B z)
      (familySum_map_app_incl (fun A => K.obj (Opposite.op A)) (freeSection A) A' B f y)) ?_
    exact bimoduleAct_app_incl K (corep k A) A A' B (𝟙 A) f y

theorem augmentAt_bimoduleSum_map (A A₁ : C) {M : RightModule k C} (φ : M ⟶ corep k A) (B : D)
    (z : M.obj.obj A₁) (y : (K.obj (Opposite.op A₁)).obj.obj B) :
    augmentAt K A B (((bimoduleSum K).map φ).hom.app B (incl _ M A₁ B (z ⊗ₜ y))) =
      (K.map (show A ⟶ A₁ from φ.hom.app A₁ z).op).hom.app B y := by
  erw [familySum_map_app_incl]
  exact augmentAt_incl K A A₁ B _ y

set_option maxHeartbeats 1000000 in
theorem act_augment (A : C) :
    (bimoduleAct K).app (corep k A) ≫ augment K A =
      (bimoduleSum K).map ((freeCounit k C).app (corep k A)) ≫ augment K A :=
  freeCover_hom_ext K fun A₁ A₂ B (x : A ⟶ A₁) f y => by
    show augmentAt K A B (((bimoduleAct K).app (corep k A)).hom.app B
        (incl _ _ A₂ B (incl (corep k) _ A₁ A₂ (x ⊗ₜ f) ⊗ₜ y))) =
      augmentAt K A B (((bimoduleSum K).map ((freeCounit k C).app (corep k A))).hom.app B
        (incl _ _ A₂ B (incl (corep k) _ A₁ A₂ (x ⊗ₜ f) ⊗ₜ y)))
    erw [bimoduleAct_app_incl, augmentAt_incl, augmentAt_bimoduleSum_map]
    have e : (show A ⟶ A₂ from ((freeCounit k C).app (corep k A)).hom.app A₂
        (incl (corep k) (corep k A) A₁ A₂ (x ⊗ₜ f))) = x ≫ f :=
      freeCounit_app_incl (corep k A) A₁ A₂ x f
    erw [e]
    exact (ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app B) (K.map_comp f.op x.op)) y).symm

/-- The augmentation is natural in the generator. -/
theorem map_corepMap_augment {A A' : C} (h : A ⟶ A') :
    (bimoduleSum K).map (corepMap k h) ≫ augment K A = augment K A' ≫ K.map h.op :=
  familySum_hom_ext fun A₁ B (f : A' ⟶ A₁) y => by
    show augmentAt K A B (((bimoduleSum K).map (corepMap k h)).hom.app B
        (incl _ _ A₁ B (f ⊗ₜ y))) =
      (K.map h.op).hom.app B (augmentAt K A' B (incl _ _ A₁ B (f ⊗ₜ y)))
    rw [augmentAt_incl]
    erw [augmentAt_bimoduleSum_map]
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app B) (K.map_comp f.op h.op)) y

/-- The contraction of the resolution of a free module, signs included. -/
def contraction (A : C) :
    ∀ n, power (freeCover k C) (corep k A) n ⟶
      (freeCover k C).obj (power (freeCover k C) (corep k A) n)
  | 0 => -freeSection A
  | n + 1 => -(freeCover k C).map (contraction A n)

omit [IsLinearBimodule K] in
theorem contraction_step {X : RightModule k C} (σ : X ⟶ (freeCover k C).obj X)
    (d : (freeCover k C).obj X ⟶ X)
    (h : (-(freeCover k C).map σ) ≫ step (freeCounit k C) d + d ≫ σ = -𝟙 _) :
    (-(freeCover k C).map (-(freeCover k C).map σ)) ≫
        step (freeCounit k C) (step (freeCounit k C) d) +
      step (freeCounit k C) d ≫ (-(freeCover k C).map σ) = -𝟙 _ := by
  have h' := eq_sub_of_add_eq (congrArg (freeCover k C).map h |>.symm.trans
    ((freeCover k C).map_add) |>.symm)
  simp only [Functor.map_comp, Functor.map_neg, Functor.map_id, Preadditive.neg_comp] at h'
  generalize hδ : step (freeCounit k C) d = δ at h' ⊢
  rw [step, Functor.map_neg, neg_neg, Preadditive.comp_sub,
    AugmentedResolution.map_comp_aug, neg_eq_iff_eq_neg.1 h', Preadditive.comp_neg]
  conv_lhs => arg 2; rw [← hδ, step, Preadditive.sub_comp]
  abel

/-- The contraction of the resolution of a free module. -/
theorem contraction_comp_diff (A : C) (n : ℕ) :
    (-(freeCover k C).map (contraction A n)) ≫
        step (freeCounit k C) (coverDiff (corep k A) n) +
      coverDiff (corep k A) n ≫ contraction A n = -𝟙 _ := by
  induction n with
  | zero =>
    have h : (-(freeCover k C).map (-freeSection A)) ≫ step (freeCounit k C)
          (aug (freeCounit k C) (corep k A)) +
        aug (freeCounit k C) (corep k A) ≫ (-freeSection A) = -𝟙 _ := by
      rw [Functor.map_neg, neg_neg, step, Preadditive.comp_sub,
        AugmentedResolution.map_comp_aug, ← Functor.map_comp,
        show freeSection A ≫ aug (freeCounit k C) (corep k A) = 𝟙 _ from
          freeSection_counit A, Functor.map_id, Preadditive.comp_neg]
      abel
    exact h
  | succ n ih => exact contraction_step (contraction A n) (coverDiff (corep k A) n) ih

theorem contraction_bar_step {X : RightModule k C} (σ : X ⟶ (freeCover k C).obj X)
    (d : (freeCover k C).obj X ⟶ X)
    (h : (-(freeCover k C).map σ) ≫ step (freeCounit k C) d + d ≫ σ = -𝟙 _) :
    (bimoduleSum K).map (-(freeCover k C).map σ) ≫ (actMap K ((freeCover k C).obj X) -
        (bimoduleSum K).map (step (freeCounit k C) d)) +
      (actMap K X - (bimoduleSum K).map d) ≫ (bimoduleSum K).map σ = 𝟙 _ := by
  have h' := congrArg (bimoduleSum K).map h
  simp only [Functor.map_add, Functor.map_comp, Functor.map_neg, Functor.map_id,
    Preadditive.neg_comp] at h'
  have hn : (bimoduleSum K).map ((freeCover k C).map σ) ≫ actMap K ((freeCover k C).obj X) =
      actMap K X ≫ (bimoduleSum K).map σ := (bimoduleAct K).naturality σ
  rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_sub, Preadditive.sub_comp, hn,
    ← neg_inj, ← h']
  abel

theorem contraction_barDiff (A : C) (n : ℕ) :
    (bimoduleSum K).map (-(freeCover k C).map (contraction A n)) ≫
        (actMap K ((freeCover k C).obj (power (freeCover k C) (corep k A) n)) -
          (bimoduleSum K).map (step (freeCounit k C) (coverDiff (corep k A) n))) +
      (actMap K (power (freeCover k C) (corep k A) n) -
          (bimoduleSum K).map (coverDiff (corep k A) n)) ≫
        (bimoduleSum K).map (contraction A n) = 𝟙 _ :=
  contraction_bar_step K (contraction A n) (coverDiff (corep k A) n)
    (contraction_comp_diff A n)

theorem contraction_barDiff_zero (A : C) :
    (bimoduleSum K).map (-freeSection A) ≫ (actMap K (corep k A) -
        (bimoduleSum K).map (aug (freeCounit k C) (corep k A))) +
      augment K A ≫ generator K A = 𝟙 _ := by
  rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_sub, freeSection_act,
    ← Functor.map_comp,
    show freeSection A ≫ aug (freeCounit k C) (corep k A) = 𝟙 _ from
      freeSection_counit A, Functor.map_id]
  abel

/-- The augmentation of the bar complex of a free module, to a complex in degree zero. -/
def barFreeAugment (A : C) : (bar K).obj (corep k A) ⟶
    (HomologicalComplex.single (RightModule k D) (up ℤ) 0).obj (K.obj (Opposite.op A)) :=
  HomologicalComplex.mkHomToSingle (augment K A) fun i (hi : i + 1 = 0) => by
    obtain rfl : i = Int.negSucc 0 := by omega
    have h : (actMap K (corep k A) - (bimoduleSum K).map (aug (freeCounit k C) (corep k A))) ≫
        augment K A = 0 :=
      (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 (act_augment K A))
    show ((bar K).obj (corep k A)).d (Int.negSucc 0) (Int.negSucc 0 + 1) ≫ augment K A = 0
    simp only [bar, CochainComplex.of_d]
    exact h

/-- The generator in degree zero of the bar complex of a free module. -/
def barFreeGenerator (A : C) :
    (HomologicalComplex.single (RightModule k D) (up ℤ) 0).obj (K.obj (Opposite.op A)) ⟶
      (bar K).obj (corep k A) :=
  HomologicalComplex.mkHomFromSingle (generator K A) fun j (hj : (0 : ℤ) + 1 = j) => by
    subst hj
    exact (isZero_zero _).eq_of_tgt _ _

theorem barFreeAugment_f_zero (A : C) :
    (barFreeAugment K A).f 0 = augment K A ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (K.obj (Opposite.op A))).inv := by
  unfold barFreeAugment
  exact HomologicalComplex.mkHomToSingle_f _ _

theorem barFreeGenerator_f_zero (A : C) :
    (barFreeGenerator K A).f 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (K.obj (Opposite.op A))).hom ≫ generator K A := by
  unfold barFreeGenerator
  exact HomologicalComplex.mkHomFromSingle_f _ _

/-- The contraction in all degrees. -/
def barContraction (A : C) :
    ∀ p, ((bar K).obj (corep k A)).X (p + 1) ⟶ ((bar K).obj (corep k A)).X p
  | Int.negSucc (n + 1) => (bimoduleSum K).map (contraction A (n + 1))
  | Int.negSucc 0 => (bimoduleSum K).map (contraction A 0)
  | Int.ofNat _ => 0

theorem bar_d (M : RightModule k C) (p : ℤ) :
    ((bar K).obj M).d p (p + 1) = barD K M p :=
  CochainComplex.of_d _ _ _

omit [IsLinearBimodule K] in
theorem add_eq_id_of_eq_zero {P Q : RightModule k D} {a : P ⟶ Q} {z : Q ⟶ P} {c g : P ⟶ P}
    (hz : z = 0) (h : c + g = 𝟙 P) : a ≫ z + c + g = 𝟙 P := by
  rw [hz, comp_zero, zero_add, h]

omit [IsLinearBimodule K] in
theorem add_eq_id_of_eq_zero' {P : RightModule k D} {a b g : P ⟶ P}
    (hg : g = 0) (h : b + a = 𝟙 P) : a + b + g = 𝟙 P := by
  rw [hg, add_zero, add_comm, h]

set_option maxHeartbeats 1000000 in
theorem barContraction_spec (A : C) (p : ℤ) :
    ((bar K).obj (corep k A)).d (p + 1) (p + 1 + 1) ≫ barContraction K A (p + 1) +
        barContraction K A p ≫ ((bar K).obj (corep k A)).d p (p + 1) +
          (barFreeAugment K A ≫ barFreeGenerator K A).f (p + 1) =
      𝟙 (((bar K).obj (corep k A)).X (p + 1)) := by
  rw [bar_d, bar_d]
  match p with
  | Int.ofNat _ => exact (isZero_zero _).eq_of_src _ _
  | Int.negSucc 0 =>
    have e : (barFreeAugment K A ≫ barFreeGenerator K A).f 0 =
        augment K A ≫ generator K A := by
      rw [HomologicalComplex.comp_f, barFreeAugment_f_zero, barFreeGenerator_f_zero]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))
    refine add_eq_id_of_eq_zero rfl ?_
    erw [e]
    exact contraction_barDiff_zero K A
  | Int.negSucc 1 =>
    have e : (barFreeAugment K A).f (Int.negSucc 0) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ (Int.negSucc 0) (by omega)).eq_of_tgt _ _
    exact add_eq_id_of_eq_zero' ((congrArg (· ≫ _) e).trans zero_comp) (contraction_barDiff K A 0)
  | Int.negSucc (n + 2) =>
    have e : (barFreeAugment K A).f (Int.negSucc (n + 1)) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ (Int.negSucc (n + 1))
        (by omega)).eq_of_tgt _ _
    exact add_eq_id_of_eq_zero' ((congrArg (· ≫ _) e).trans zero_comp) (contraction_barDiff K A (n + 1))

theorem sub_comp_eq_nullHomotopicMap (A : C) :
    𝟙 ((bar K).obj (corep k A)) - barFreeAugment K A ≫ barFreeGenerator K A =
      Homotopy.nullHomotopicMap fun i j => if e : i = j + 1 then
        (((bar K).obj (corep k A)).XIsoOfEq e).hom ≫ barContraction K A j else 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by ring⟩
  rw [Homotopy.nullHomotopicMap_f (k₂ := p) (k₀ := p + 1 + 1)
    (show (up ℤ).Rel _ _ from rfl) (show (up ℤ).Rel _ _ from rfl), dif_pos rfl, dif_pos rfl,
    HomologicalComplex.sub_f_apply, HomologicalComplex.id_f]
  have h := eq_sub_of_add_eq (barContraction_spec K A p)
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact h.symm

/-- **The bar complex of a free module contracts onto the bimodule at the generator.** -/
def barFreeHomotopyEquiv (A : C) : HomotopyEquiv ((bar K).obj (corep k A))
    ((HomologicalComplex.single (RightModule k D) (up ℤ) 0).obj (K.obj (Opposite.op A))) where
  hom := barFreeAugment K A
  inv := barFreeGenerator K A
  homotopyHomInvId :=
    (Homotopy.equivSubZero.symm ((Homotopy.ofEq (sub_comp_eq_nullHomotopicMap K A)).trans
      (Homotopy.nullHomotopy _ fun i j (h : ¬(j + 1 = i)) => dif_neg fun e => h e.symm))).symm
  homotopyInvHomId := Homotopy.ofEq <| HomologicalComplex.from_single_hom_ext <| by
    rw [HomologicalComplex.comp_f, barFreeGenerator_f_zero, barFreeAugment_f_zero,
      HomologicalComplex.id_f]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (generator_augment K A)).trans (Category.id_comp _))))).trans
        (Iso.hom_inv_id _)

instance quasiIso_barFreeAugment (A : C) : QuasiIso (barFreeAugment K A) :=
  (barFreeHomotopyEquiv K A).quasiIso_hom

/-- The augmentation of the bar complex is natural in the generator. -/
theorem barFree_naturality {A A' : C} (h : A ⟶ A') :
    (bar K).map (corepMap k h) ≫ barFreeAugment K A =
      barFreeAugment K A' ≫ (HomologicalComplex.single (RightModule k D) (up ℤ) 0).map (K.map h.op) :=
  HomologicalComplex.to_single_hom_ext <| by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.single_map_f_self, barFreeAugment_f_zero, barFreeAugment_f_zero]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_corepMap_augment K h)).trans
      (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).symm.trans
        (Category.assoc _ _ _).symm)

end CategoryTheory.Linear.RightModule
