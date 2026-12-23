import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.Data.Int.Order.Units


open CategoryTheory MonoidalCategory Opposite FinBasedSet Simplicial

universe v u

namespace CategoryTheory

class PermutativeCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Prop where
  tensor_assoc (X Y Z : C) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  associator_hom (X Y Z : C) : (α_ X Y Z).hom = eqToHom (tensor_assoc X Y Z)
  unit_tensor (X : C) : 𝟙_ C ⊗ X = X
  leftUnitor_hom (X : C) : (λ_ X).hom = eqToHom (unit_tensor X)
  tensor_unit (X : C) : X ⊗ 𝟙_ C = X
  rightUnitor_hom (X : C) : (ρ_ X).hom = eqToHom (tensor_unit X)

class PicardCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    Prop extends PermutativeCategory C, IsGroupoid C where
  exists_tensor_iso_unit (X : C) : ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

noncomputable def PicardCategory.eta {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [PicardCategory C] (X : C) : Aut (𝟙_ C) :=
  let h := exists_tensor_iso_unit (X ⊗ X)
  h.choose_spec.some.symm ≪≫ whiskerRightIso (β_ X X) h.choose ≪≫ h.choose_spec.some

noncomputable def PicardCategory.etaHom (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [PicardCategory C] : Skeleton C →* Aut (𝟙_ C) :=
  let η (X : C) : Aut (𝟙_ C) :=
    let h := exists_tensor_iso_unit (X ⊗ X)
    h.choose_spec.some.symm ≪≫ whiskerRightIso (β_ X X) h.choose ≪≫ h.choose_spec.some
  have unit_comm (g h : 𝟙_ C ⟶ 𝟙_ C) : g ≫ h = h ≫ g := by
    have e := whisker_exchange g h
    have hg : g ▷ 𝟙_ C = (ρ_ _).hom ≫ g ≫ (ρ_ _).inv := by
      rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    have hh : 𝟙_ C ◁ h = (ρ_ _).hom ≫ h ≫ (ρ_ _).inv := by
      rw [← unitors_equal, ← unitors_inv_equal, ← leftUnitor_naturality_assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hg, hh] at e
    simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at e
    rw [← Category.assoc, ← Category.assoc g] at e
    exact ((cancel_mono _).mp e).symm
  have end_comm {B : C} (φ : B ≅ 𝟙_ C) (p q : B ⟶ B) : p ≫ q = q ≫ p := by
    have e := unit_comm (φ.inv ≫ p ≫ φ.hom) (φ.inv ≫ q ≫ φ.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at e
    rw [← Category.assoc, ← Category.assoc q] at e
    exact (cancel_mono _).mp e
  have conj_eq {A B : C} (φ : B ≅ 𝟙_ C) (M N : A ≅ B) (g : B ⟶ B) :
      M.hom ≫ g ≫ M.inv = N.hom ≫ g ≫ N.inv := by
    have h := end_comm φ (M.inv ≫ N.hom) g
    rw [← cancel_epi M.inv, ← cancel_mono N.hom]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      using h.symm
  have whisker_inj {W W' : C} (ψ : W ⊗ W' ≅ 𝟙_ C) {V V' : C} {p q : V ⟶ V'}
      (h : p ▷ W = q ▷ W) : p = q := by
    have key (k : V ⟶ V') : k = (α_ _ W W' ≪≫ whiskerLeftIso _ ψ ≪≫ ρ_ _).inv ≫
        ((k ▷ W) ▷ W') ≫ (α_ _ W W' ≪≫ whiskerLeftIso _ ψ ≪≫ ρ_ _).hom := by
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        rightUnitor_naturality, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
    rw [key p, key q, h]
  let S {Z : C} (g : 𝟙_ C ⟶ 𝟙_ C) (f : Z ⟶ Z) : Prop := g ▷ Z = (λ_ Z).hom ≫ f ≫ (λ_ Z).inv
  have S_unique {Z W : C} (ψ : Z ⊗ W ≅ 𝟙_ C) {g g' : 𝟙_ C ⟶ 𝟙_ C} {f : Z ⟶ Z}
      (h : S g f) (h' : S g' f) : g = g' :=
    whisker_inj ψ (h.trans h'.symm)
  have S_transport {Z Z' : C} (P : Z ≅ Z') {g : 𝟙_ C ⟶ 𝟙_ C} {f : Z ⟶ Z} (h : S g f) :
      S g (P.inv ≫ f ≫ P.hom) := by
    change g ▷ Z' = _
    rw [← cancel_epi (𝟙_ C ◁ P.hom), whisker_exchange, h]
    simp only [leftUnitor_inv_naturality, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  have S_whiskerRight {Z : C} (V : C) {g : 𝟙_ C ⟶ 𝟙_ C} {f : Z ⟶ Z} (h : S g f) :
      S g (f ▷ V) := by
    change g ▷ (Z ⊗ V) = _
    rw [← cancel_epi (α_ (𝟙_ C) Z V).hom, ← associator_naturality_left, h]
    simp only [leftUnitor_tensor_hom, leftUnitor_tensor_inv, comp_whiskerRight, Category.assoc,
      Iso.hom_inv_id_assoc]
  have S_comp {Z : C} {g g' : 𝟙_ C ⟶ 𝟙_ C} {f f' : Z ⟶ Z} (h : S g f) (h' : S g' f') :
      S (g ≫ g') (f ≫ f') := by
    change (g ≫ g') ▷ Z = _
    rw [comp_whiskerRight, h, h']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have S_conj {X Y : C} (φ : X ⊗ Y ≅ 𝟙_ C) (f : X ⟶ X) : S (φ.inv ≫ (f ▷ Y) ≫ φ.hom) f := by
    refine whisker_inj (β_ Y X ≪≫ φ) ?_
    have h1 (c : 𝟙_ C ⟶ 𝟙_ C) : c ▷ 𝟙_ C = (ρ_ _).hom ≫ c ≫ (ρ_ _).inv := by
      rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 (c : 𝟙_ C ⟶ 𝟙_ C) : c ▷ (X ⊗ Y) = 𝟙_ C ◁ φ.hom ≫ c ▷ 𝟙_ C ≫ 𝟙_ C ◁ φ.inv := by
      rw [whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
    have h3 (c : 𝟙_ C ⟶ 𝟙_ C) :
        (c ▷ X) ▷ Y = (α_ _ X Y).hom ≫ c ▷ (X ⊗ Y) ≫ (α_ _ X Y).inv := by
      rw [← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    have e := conj_eq φ (α_ (𝟙_ C) X Y ≪≫ whiskerLeftIso (𝟙_ C) φ ≪≫ ρ_ (𝟙_ C) ≪≫ φ.symm)
      (whiskerRightIso (λ_ X) Y) (f ▷ Y)
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc] at e
    rw [h3, h2, h1]
    simp only [comp_whiskerRight, Category.assoc]
    exact e
  have S_eta (a : C) : S (η a).hom (β_ a a).hom :=
    S_conj _ _
  have eta_iso {a b : C} (u : a ≅ b) : η a = η b := by
    obtain ⟨W, ⟨ψ⟩⟩ := PicardCategory.exists_tensor_iso_unit (b ⊗ b)
    refine Iso.ext (S_unique ψ ?_ (S_eta b))
    have h := S_transport (tensorIso u u) (S_eta a)
    rwa [tensorIso_inv, tensorIso_hom, ← BraidedCategory.braiding_naturality,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp] at h
  have eta_mul (a b : C) :
      η (a ⊗ b) = η a * η b := by
    obtain ⟨W, ⟨ψ⟩⟩ := PicardCategory.exists_tensor_iso_unit ((a ⊗ b) ⊗ (a ⊗ b))
    refine Iso.ext (S_unique ψ (S_eta (a ⊗ b)) ?_)
    have h1 := S_whiskerRight (b ⊗ b) (S_eta a)
    have h2 := S_transport (β_ (a ⊗ a) (b ⊗ b)).symm (S_whiskerRight (a ⊗ a) (S_eta b))
    rw [Iso.symm_inv, Iso.symm_hom, ← BraidedCategory.braiding_naturality_right_assoc,
      Iso.hom_inv_id, Category.comp_id] at h2
    have h3 := S_comp h1 h2
    rw [← tensorHom_def] at h3
    have h4 := S_transport ⟨tensorμ a a b b, tensorδ a a b b, tensorμ_tensorδ a a b b,
      tensorδ_tensorμ a a b b⟩ h3
    rw [← SymmetricCategory.tensorμ_braid_swap, tensorδ_tensorμ_assoc] at h4
    change S ((η b).hom ≫ (η a).hom) _
    rw [unit_comm]
    exact h4
  { toFun := _root_.Quotient.lift (s := isIsomorphicSetoid C) η
      fun _ _ ⟨u⟩ => eta_iso u
    map_one' := by
      obtain ⟨W, ⟨ψ⟩⟩ := PicardCategory.exists_tensor_iso_unit (𝟙_ C ⊗ 𝟙_ C)
      refine Iso.ext (S_unique ψ (S_eta (𝟙_ C)) ?_)
      change 𝟙 (𝟙_ C) ▷ _ = _
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp, Iso.hom_inv_id]
    map_mul' x y := by
      refine (eta_mul (_root_.Quotient.out x) (_root_.Quotient.out y)).trans ?_
      conv_rhs => rw [← _root_.Quotient.out_eq x, ← _root_.Quotient.out_eq y]
      rfl }

def DiscretePermutative (A : Type u) [AddCommMonoid A] : Type u := Discrete A

namespace DiscretePermutative

variable (A : Type u) [AddCommMonoid A]

instance : Category (DiscretePermutative A) := inferInstanceAs (Category (Discrete A))

instance (X Y : DiscretePermutative A) : Subsingleton (X ⟶ Y) := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

instance : MonoidalCategory (DiscretePermutative A) := Discrete.addMonoidal A

instance : SymmetricCategory (DiscretePermutative A) where
  braiding X Y := Discrete.eqToIso (add_comm (X : Discrete A).as (Y : Discrete A).as)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

instance : PermutativeCategory (DiscretePermutative A) where
  tensor_assoc X Y Z := Discrete.ext (add_assoc (X : Discrete A).as (Y : Discrete A).as
    (Z : Discrete A).as)
  associator_hom _ _ _ := Subsingleton.elim _ _
  unit_tensor X := Discrete.ext (zero_add (X : Discrete A).as)
  leftUnitor_hom _ := Subsingleton.elim _ _
  tensor_unit X := Discrete.ext (add_zero (X : Discrete A).as)
  rightUnitor_hom _ := Subsingleton.elim _ _

end DiscretePermutative

structure IntSignCategory (ε : ℤˣ) : Type where
  as : ℤ

namespace IntSignCategory

variable {ε : ℤˣ}

instance : Category (IntSignCategory ε) where
  Hom a b := {_u : ℤˣ // a.as = b.as}
  id _ := ⟨1, rfl⟩
  comp f g := ⟨f.1 * g.1, f.2.trans g.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

instance : MonoidalCategoryStruct (IntSignCategory ε) where
  tensorObj a b := ⟨a.as + b.as⟩
  whiskerLeft a _ _ f := ⟨f.1, congrArg (a.as + ·) f.2⟩
  whiskerRight f b := ⟨f.1, congrArg (· + b.as) f.2⟩
  tensorHom f g := ⟨f.1 * g.1, congrArg₂ (· + ·) f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := ⟨⟨1, add_assoc _ _ _⟩, ⟨1, (add_assoc _ _ _).symm⟩, Subtype.ext (one_mul _),
    Subtype.ext (one_mul _)⟩
  leftUnitor _ := ⟨⟨1, zero_add _⟩, ⟨1, (zero_add _).symm⟩, Subtype.ext (one_mul _),
    Subtype.ext (one_mul _)⟩
  rightUnitor _ := ⟨⟨1, add_zero _⟩, ⟨1, (add_zero _).symm⟩, Subtype.ext (one_mul _),
    Subtype.ext (one_mul _)⟩

local macro "sign_tac" : tactic => `(tactic| (
  apply Subtype.ext
  simp only [CategoryStruct.comp, CategoryStruct.id, MonoidalCategoryStruct.tensorHom,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
    MonoidalCategoryStruct.rightUnitor]
  try simp only [MonoidalCategoryStruct.tensorObj, mul_comm, mul_left_comm, mul_add, add_mul,
    zpow_add, mul_one, mul_right_inj]))

instance : MonoidalCategory (IntSignCategory ε) where
  tensorHom_def _ _ := by sign_tac
  id_tensorHom_id _ _ := by sign_tac
  tensorHom_comp_tensorHom _ _ _ _ := by sign_tac
  whiskerLeft_id _ _ := by sign_tac
  id_whiskerRight _ _ := by sign_tac
  associator_naturality _ _ _ := by sign_tac
  leftUnitor_naturality _ := by sign_tac
  rightUnitor_naturality _ := by sign_tac
  pentagon _ _ _ _ := by sign_tac
  triangle _ _ := by sign_tac

instance : SymmetricCategory (IntSignCategory ε) where
  braiding a b := ⟨⟨ε ^ (a.as * b.as), add_comm _ _⟩, ⟨ε ^ (a.as * b.as), add_comm _ _⟩,
    Subtype.ext (Int.units_mul_self _), Subtype.ext (Int.units_mul_self _)⟩
  braiding_naturality_right a b c f := by
    obtain ⟨f, hf⟩ := f; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c; cases hf; sign_tac
  braiding_naturality_left f c := by
    obtain ⟨f, hf⟩ := f; sign_tac; rw [hf]
  hexagon_forward _ _ _ := by sign_tac
  hexagon_reverse _ _ _ := by sign_tac
  symmetry a b := Subtype.ext (by
    change ε ^ (a.as * b.as) * ε ^ (b.as * a.as) = 1
    rw [mul_comm b.as, Int.units_mul_self])

instance : PicardCategory (IntSignCategory ε) :=
  have e {a b : IntSignCategory ε} (h : a = b) : (eqToHom h).1 = 1 := by subst h; rfl
  { tensor_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
    associator_hom _ _ _ := Subtype.ext (e _).symm
    unit_tensor _ := congrArg mk (zero_add _)
    leftUnitor_hom _ := Subtype.ext (e _).symm
    tensor_unit _ := congrArg mk (add_zero _)
    rightUnitor_hom _ := Subtype.ext (e _).symm
    all_isIso f := ⟨⟨⟨f.1⁻¹, f.2.symm⟩, Subtype.ext (mul_inv_cancel _),
      Subtype.ext (inv_mul_cancel _)⟩⟩
    exists_tensor_iso_unit a := ⟨⟨-a.as⟩, ⟨⟨⟨1, add_neg_cancel _⟩, ⟨1, (add_neg_cancel _).symm⟩,
      Subtype.ext (one_mul _), Subtype.ext (one_mul _)⟩⟩⟩ }

end IntSignCategory

instance PermutationCategory.instPermutativeCategory : PermutativeCategory PermutationCategory :=
  have e {X Y : PermutationCategory} (h : X = Y) (x : Fin X.len) :
      (show Fin X.len ≃ Fin Y.len from eqToHom h) x =
        Fin.cast (congrArg PermutationCategory.len h) x := by
    subst h; rfl
  { tensor_assoc X Y Z := congrArg PermutationCategory.mk (add_assoc X.len Y.len Z.len)
    associator_hom X Y Z := Equiv.ext fun x => by
      rw [e]
      induction x using Fin.addCases with
      | left y => induction y using Fin.addCases <;>
          simp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
            Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl,
            Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, id_eq,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, Fin.val_castAdd,
            Fin.val_natAdd, Fin.val_cast]
      | right z =>
        simp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.associator,
          Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
          Equiv.coe_refl, Sum.map_inr, id_eq, Equiv.sumAssoc_apply_inr, finSumFinEquiv_apply_right,
          Fin.ext_iff, Fin.val_natAdd, Fin.val_cast, add_assoc]
    unit_tensor X := congrArg PermutationCategory.mk (zero_add X.len)
    leftUnitor_hom X := Equiv.ext fun x => by
      rw [e]
      induction x using Fin.addCases with
      | left y => exact y.elim0
      | right z =>
        change (Equiv.emptySum (Fin 0) (Fin X.len)) (finSumFinEquiv.symm (Fin.natAdd 0 z)) =
          Fin.cast _ (Fin.natAdd 0 z)
        rw [finSumFinEquiv_symm_apply_natAdd]
        simp only [Equiv.emptySum_apply_inr, Fin.natAdd_zero, Fin.cast_cast, Fin.cast_eq_self]
    tensor_unit X := congrArg PermutationCategory.mk (add_zero X.len)
    rightUnitor_hom X := Equiv.ext fun x => by
      rw [e]
      induction x using Fin.addCases with
      | left y =>
        change (Equiv.sumEmpty (Fin X.len) (Fin 0)) (finSumFinEquiv.symm (Fin.castAdd 0 y)) =
          Fin.cast _ (Fin.castAdd 0 y)
        rw [finSumFinEquiv_symm_apply_castAdd]
        simp only [Equiv.sumEmpty_apply_inl, Nat.add_zero, Fin.castAdd_zero, Fin.cast_eq_self]
      | right z => exact z.elim0 }

namespace PermutativeCategory

abbrev Index (A : FinBasedSet) : Type := {S : Set A.obj.X // A.obj.point ∉ S}

def Index.empty {A : FinBasedSet} : Index A := ⟨∅, fun h => h⟩

def Index.union {A : FinBasedSet} (S T : Index A) : Index A :=
  ⟨S.1 ∪ T.1, fun h => h.elim S.2 T.2⟩

def Index.pre {A B : FinBasedSet} (α : A ⟶ B) (S : Index B) : Index A :=
  ⟨α.hom.toFun ⁻¹' S.1, fun h => S.2 (by
    have h' : α.hom.toFun A.obj.point ∈ S.1 := h
    rw [α.hom.map_point] at h'
    exact h')⟩

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

structure SumDiagram (A : FinBasedSet) where
  X : Index A → C
  ρ (S T : Index A) : Disjoint S.1 T.1 → (X S ⊗ X T ≅ X (S.union T))
  X_empty : X .empty = 𝟙_ C
  ρ_empty (S : Index A) (h) : (ρ S .empty h).hom = (X S ◁ eqToHom X_empty) ≫ (ρ_ (X S)).hom ≫
    eqToHom (congrArg X (Subtype.ext (Set.union_empty S.1).symm : S = S.union .empty))
  ρ_comm (S T : Index A) (h) : (β_ (X S) (X T)).hom ≫ (ρ T S (Disjoint.symm h)).hom =
    (ρ S T h).hom ≫ eqToHom (congrArg X (Subtype.ext (Set.union_comm S.1 T.1) :
      S.union T = T.union S))
  ρ_assoc (S T U : Index A) (h₁ h₂ h₃ h₄) : ((ρ S T h₁).hom ▷ X U) ≫ (ρ (S.union T) U h₂).hom =
    (α_ _ _ _).hom ≫ (X S ◁ (ρ T U h₃).hom) ≫ (ρ S (T.union U) h₄).hom ≫
      eqToHom (congrArg X (Subtype.ext (Set.union_assoc S.1 T.1 U.1).symm :
        S.union (T.union U) = (S.union T).union U))

variable {C} in
@[ext]
structure SumDiagram.Hom {A : FinBasedSet} (X Y : SumDiagram C A) where
  f (S : Index A) : X.X S ⟶ Y.X S
  f_empty : f .empty = eqToHom (X.X_empty.trans Y.X_empty.symm)
  comm (S T : Index A) (h) : (X.ρ S T h).hom ≫ f (S.union T) = (f S ⊗ₘ f T) ≫ (Y.ρ S T h).hom

instance (A : FinBasedSet) : Category (SumDiagram C A) where
  Hom := SumDiagram.Hom
  id X := ⟨fun _ => 𝟙 _, (eqToHom_refl _ _).symm, fun _ _ _ => by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]⟩
  comp F G := ⟨fun S => F.f S ≫ G.f S, by rw [F.f_empty, G.f_empty, eqToHom_trans],
    fun S T h => by
      rw [reassoc_of% F.comm S T h, G.comm S T h]
      simp only [tensorHom_comp_tensorHom_assoc]⟩
  id_comp _ := by ext; simp only [Category.id_comp]
  comp_id _ := by ext; simp only [Category.comp_id]
  assoc _ _ _ := by ext; simp only [Category.assoc]

def SumDiagram.map {A B : FinBasedSet} (α : A ⟶ B) : SumDiagram C A ⥤ SumDiagram C B where
  obj X := ⟨fun S => X.X (S.pre α), fun S T h => X.ρ _ _ (h.preimage _), X.X_empty,
    fun _ _ => X.ρ_empty _ _, fun _ _ _ => X.ρ_comm _ _ _,
    fun _ _ _ _ _ _ _ => X.ρ_assoc _ _ _ _ _ _ _⟩
  map F := ⟨fun S => F.f (S.pre α), F.f_empty, fun _ _ _ => F.comm _ _ _⟩

def gammaCategory [PermutativeCategory C] : FinBasedSet ⥤ Cat.{v, max u v} where
  obj A := Cat.of (SumDiagram C A)
  map α := (SumDiagram.map C α).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl


def SumDiagram.zero [PermutativeCategory C] (A : FinBasedSet) : SumDiagram C A where
  X _ := 𝟙_ C
  ρ _ _ _ := λ_ (𝟙_ C)
  X_empty := rfl
  ρ_empty _ _ := by
    simp only [leftUnitor_hom, rightUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans]
  ρ_comm _ _ _ := by
    have h := braiding_leftUnitor (𝟙_ C)
    rw [leftUnitor_hom, rightUnitor_hom] at h
    simp only [leftUnitor_hom, eqToHom_trans]
    exact h
  ρ_assoc _ _ _ _ _ _ _ := by
    simp only [leftUnitor_hom, associator_hom, whiskerLeft_eqToHom, eqToHom_whiskerRight,
      eqToHom_trans]

noncomputable instance [PermutativeCategory C] (k : SimplexCategoryᵒᵖ) :
    Unique ((nerve (SumDiagram C (plus 0))).obj k) :=
  have hI (S : Index (plus 0)) : S = .empty := Subtype.ext (Set.ext fun x => match x with
    | none => iff_of_false S.2 id
    | some i => i.elim0)
  have hO (X Y : SumDiagram C (plus 0)) : X = Y := by
    obtain ⟨X, ρ, hX, hρ, c, a⟩ := X
    obtain ⟨Y, σ, hY, hσ, c', a'⟩ := Y
    obtain rfl : X = Y := funext fun S => by rw [hI S, hX, hY]
    obtain rfl : ρ = σ := funext fun S => funext fun T => funext fun h => Iso.ext (by
      obtain rfl := hI T; rw [hρ, hσ])
    rfl
  have hH {X Y : SumDiagram C (plus 0)} (F G : SumDiagram.Hom X Y) : F = G :=
    SumDiagram.Hom.ext (funext fun S => by rw [hI S, F.f_empty, G.f_empty])
  { default := (Functor.const _).obj (SumDiagram.zero C _)
    uniq F := Functor.ext (fun _ => hO _ _) (fun _ _ _ => hH _ _) }

end PermutativeCategory

end CategoryTheory

namespace FintypeCat.Skeleton

def assocEquiv (a b c : ℕ) : Fin (a + b + c) ≃ Fin (a + (b + c)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      finSumFinEquiv)))

def isoOfEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : mk.{u} m ≅ mk n where
  hom x := ⟨e x.down⟩
  inv y := ⟨e.symm y.down⟩
  hom_inv_id := funext fun x => congrArg ULift.up (e.symm_apply_apply x.down)
  inv_hom_id := funext fun y => congrArg ULift.up (e.apply_symm_apply y.down)

instance monoidalCategoryStruct : MonoidalCategoryStruct Skeleton.{u} where
  tensorObj X Y := sumFunctor.obj (X, Y)
  whiskerLeft X _ _ g := sumFunctor.map ((𝟙 X, g) : (X, _) ⟶ (X, _))
  whiskerRight f Y := sumFunctor.map ((f, 𝟙 Y) : (_, Y) ⟶ (_, Y))
  tensorHom f g := sumFunctor.map ((f, g) : (_, _) ⟶ (_, _))
  tensorUnit := mk 0
  associator X Y Z := isoOfEquiv (assocEquiv X.len Y.len Z.len)
  leftUnitor X := isoOfEquiv (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin X.len)))
  rightUnitor X := isoOfEquiv (finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin X.len) (Fin 0)))

local macro "fin_eval" : tactic => `(tactic| simp only [assocEquiv, Fin.sumMap, id_eq,
  Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.symm_symm,
  Equiv.refl_symm, Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.refl_apply,
  finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.map_inl, Sum.map_inr,
  finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Equiv.sumAssoc_apply_inl_inl,
  Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl,
  Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr,
  Equiv.sumEmpty_apply_inl, Equiv.emptySum_apply_inr, finAddFlip_apply_castAdd,
  finAddFlip_apply_natAdd])

instance monoidalCategory : MonoidalCategory Skeleton.{u} :=
  have tensor_def {a b a' b' : ℕ} (f : Fin a → Fin a') (g : Fin b → Fin b') (x : Fin (a + b)) :
      Fin.sumMap f g x = Fin.sumMap id g (Fin.sumMap f id x) := by
    induction x using Fin.addCases <;> fin_eval
  have assoc_nat {a b c a' b' c' : ℕ} (f : Fin a → Fin a') (g : Fin b → Fin b')
      (h : Fin c → Fin c') (x : Fin (a + b + c)) :
      assocEquiv a' b' c' (Fin.sumMap (Fin.sumMap f g) h x) =
        Fin.sumMap f (Fin.sumMap g h) (assocEquiv a b c x) := by
    induction x using Fin.addCases with
    | left y => induction y using Fin.addCases <;> fin_eval
    | right z => fin_eval
  have left_nat {a a' : ℕ} (f : Fin a → Fin a') (x : Fin (0 + a)) :
      Equiv.emptySum (Fin 0) (Fin a') (finSumFinEquiv.symm (Fin.sumMap id f x)) =
        f (Equiv.emptySum (Fin 0) (Fin a) (finSumFinEquiv.symm x)) := by
    induction x using Fin.addCases with
    | left y => exact y.elim0
    | right z => fin_eval
  have right_nat {a a' : ℕ} (f : Fin a → Fin a') (x : Fin (a + 0)) :
      Equiv.sumEmpty (Fin a') (Fin 0) (finSumFinEquiv.symm (Fin.sumMap f id x)) =
        f (Equiv.sumEmpty (Fin a) (Fin 0) (finSumFinEquiv.symm x)) := by
    induction x using Fin.addCases with
    | left y => fin_eval
    | right z => exact z.elim0
  have pentagon (a b c d : ℕ) (x : Fin (a + b + c + d)) :
      Fin.sumMap id (assocEquiv b c d) (assocEquiv a (b + c) d
        (Fin.sumMap (assocEquiv a b c) id x)) =
        assocEquiv a b (c + d) (assocEquiv (a + b) c d x) := by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left y => induction y using Fin.addCases <;> fin_eval
      | right z => fin_eval
    | right z => fin_eval
  have triangle (a b : ℕ) (x : Fin (a + 0 + b)) :
      Fin.sumMap id (fun y => Equiv.emptySum (Fin 0) (Fin b) (finSumFinEquiv.symm y))
        (assocEquiv a 0 b x) =
      Fin.sumMap (fun y => Equiv.sumEmpty (Fin a) (Fin 0) (finSumFinEquiv.symm y)) id x := by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left y => fin_eval
      | right z => exact z.elim0
    | right z => fin_eval
  { tensorHom_def f g := funext fun x => congrArg ULift.up (tensor_def _ _ x.down)
    id_tensorHom_id X Y := sumFunctor.map_id (X, Y)
    tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
      (sumFunctor.map_comp ((f₁, f₂) : (_, _) ⟶ (_, _)) ((g₁, g₂) : (_, _) ⟶ (_, _))).symm
    whiskerLeft_id X Y := sumFunctor.map_id (X, Y)
    id_whiskerRight X Y := sumFunctor.map_id (X, Y)
    associator_naturality _ _ _ := funext fun x => congrArg ULift.up (assoc_nat _ _ _ x.down)
    leftUnitor_naturality _ := funext fun x => congrArg ULift.up (left_nat _ x.down)
    rightUnitor_naturality _ := funext fun x => congrArg ULift.up (right_nat _ x.down)
    pentagon W X Y Z := funext fun x =>
      congrArg ULift.up (pentagon W.len X.len Y.len Z.len x.down)
    triangle X Y := funext fun x => congrArg ULift.up (triangle X.len Y.len x.down) }

instance symmetricCategory : SymmetricCategory Skeleton.{u} :=
  have nat_right {a b b' : ℕ} (f : Fin b → Fin b') (x : Fin (a + b)) :
      finAddFlip (Fin.sumMap id f x) = Fin.sumMap f id (finAddFlip x) := by
    induction x using Fin.addCases <;> fin_eval
  have nat_left {a a' b : ℕ} (f : Fin a → Fin a') (x : Fin (a + b)) :
      finAddFlip (Fin.sumMap f id x) = Fin.sumMap id f (finAddFlip x) := by
    induction x using Fin.addCases <;> fin_eval
  have hex_fwd (a b c : ℕ) (x : Fin (a + b + c)) :
      assocEquiv b c a (finAddFlip (assocEquiv a b c x)) =
        Fin.sumMap id finAddFlip (assocEquiv b a c (Fin.sumMap finAddFlip id x)) := by
    induction x using Fin.addCases with
    | left y => induction y using Fin.addCases <;> fin_eval
    | right z => fin_eval
  have hex_rev (a b c : ℕ) (x : Fin (a + (b + c))) :
      (assocEquiv c a b).symm (finAddFlip ((assocEquiv a b c).symm x)) =
        Fin.sumMap finAddFlip id ((assocEquiv a c b).symm (Fin.sumMap id finAddFlip x)) := by
    induction x using Fin.addCases with
    | left y => fin_eval
    | right z => induction z using Fin.addCases <;> fin_eval
  have symm (a b : ℕ) (x : Fin (a + b)) : finAddFlip (finAddFlip x) = x := by
    induction x using Fin.addCases <;> fin_eval
  { braiding X Y := isoOfEquiv (finAddFlip : Fin (X.len + Y.len) ≃ Fin (Y.len + X.len))
    braiding_naturality_right _ _ _ _ := funext fun x => congrArg ULift.up (nat_right _ x.down)
    braiding_naturality_left _ _ := funext fun x => congrArg ULift.up (nat_left _ x.down)
    hexagon_forward X Y Z := funext fun x =>
      congrArg ULift.up (hex_fwd X.len Y.len Z.len x.down)
    hexagon_reverse X Y Z := funext fun x =>
      congrArg ULift.up (hex_rev X.len Y.len Z.len x.down)
    symmetry X Y := funext fun x => congrArg ULift.up (symm X.len Y.len x.down) }

instance instPermutativeCategory : PermutativeCategory Skeleton.{u} :=
  have e {X Y : Skeleton.{u}} (h : X = Y) (x : ULift (Fin X.len)) :
      (eqToHom h : X ⟶ Y) x = ⟨Fin.cast (congrArg len h) x.down⟩ := by
    subst h; rfl
  have assoc_cast (a b c : ℕ) (x : Fin (a + b + c)) :
      assocEquiv a b c x = Fin.cast (add_assoc a b c) x := by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases <;>
        simp only [assocEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl,
          Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, id_eq,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd, Fin.val_cast]
    | right z =>
      simp only [assocEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, id_eq, Equiv.sumAssoc_apply_inr,
        finSumFinEquiv_apply_right, Fin.ext_iff, Fin.val_natAdd, Fin.val_cast, add_assoc]
  have left_cast (a : ℕ) (x : Fin (0 + a)) :
      Equiv.emptySum (Fin 0) (Fin a) (finSumFinEquiv.symm x) = Fin.cast (zero_add a) x := by
    induction x using Fin.addCases with
    | left y => exact y.elim0
    | right z =>
      rw [finSumFinEquiv_symm_apply_natAdd]
      simp only [Equiv.emptySum_apply_inr, Fin.ext_iff, Fin.val_natAdd, Fin.val_cast,
        Nat.zero_add]
  have right_cast (a : ℕ) (x : Fin (a + 0)) :
      Equiv.sumEmpty (Fin a) (Fin 0) (finSumFinEquiv.symm x) = Fin.cast (add_zero a) x := by
    induction x using Fin.addCases with
    | left y =>
      rw [finSumFinEquiv_symm_apply_castAdd]
      simp only [Equiv.sumEmpty_apply_inl, Fin.ext_iff, Fin.val_castAdd, Fin.val_cast]
    | right z => exact z.elim0
  { tensor_assoc X Y Z := congrArg mk (add_assoc X.len Y.len Z.len)
    associator_hom X Y Z := funext fun x => (congrArg ULift.up
      (assoc_cast X.len Y.len Z.len x.down)).trans (e _ x).symm
    unit_tensor X := congrArg mk (zero_add X.len)
    leftUnitor_hom X := funext fun x => (congrArg ULift.up (left_cast X.len x.down)).trans
      (e _ x).symm
    tensor_unit X := congrArg mk (add_zero X.len)
    rightUnitor_hom X := funext fun x => (congrArg ULift.up (right_cast X.len x.down)).trans
      (e _ x).symm }

end FintypeCat.Skeleton

namespace SSet.SymmetricSpectrum

noncomputable def sphereFinBased (n : ℕ) : SimplexCategoryᵒᵖ ⥤ FinBasedSet where
  obj k := ⟨Pointed.of (none : (sphereLevel.{0} n).obj k), inferInstanceAs (Finite (Option _))⟩
  map θ := ObjectProperty.homMk ⟨fun x => (sphereLevel.{0} n).map θ x, rfl⟩
  map_id k := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    Functor.map_id_apply (sphereLevel.{0} n) k x))
  map_comp θ θ' := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    Functor.map_comp_apply (sphereLevel.{0} n) θ θ' x))

def diagonal (F : FinBasedSet ⥤ SSet.{0}) : (SimplexCategoryᵒᵖ ⥤ FinBasedSet) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj F ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj ((𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ))

noncomputable def sphereFinBasedMap {n m : ℕ} (f : sphereLevel.{0} n ⟶ sphereLevel.{0} m)
    (hf : ∀ k, f.app k none = none) : sphereFinBased n ⟶ sphereFinBased m where
  app k := ObjectProperty.homMk ⟨fun x => f.app k x, hf k⟩
  naturality _ _ θ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    NatTrans.naturality_apply f θ x))

noncomputable def sphereFinBasedAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereFinBased n) :=
  have app_eq {f g : sphereLevel.{0} n ⟶ sphereLevel.{0} n} (h : f = g) k x :
      f.app k x = g.app k x := by rw [h]
  { toFun γ :=
      { hom := sphereFinBasedMap (sphereLevelAction n γ).hom fun _ => rfl
        inv := sphereFinBasedMap (sphereLevelAction n γ).inv fun _ => rfl
        hom_inv_id := NatTrans.ext (funext fun k => InducedCategory.hom_ext (Pointed.Hom.ext
          (funext fun x => app_eq (sphereLevelAction n γ).hom_inv_id k x)))
        inv_hom_id := NatTrans.ext (funext fun k => InducedCategory.hom_ext (Pointed.Hom.ext
          (funext fun x => app_eq (sphereLevelAction n γ).inv_hom_id k x))) }
    map_one' := Iso.ext (NatTrans.ext (funext fun k => InducedCategory.hom_ext (Pointed.Hom.ext
      (funext fun x => app_eq (congrArg Iso.hom (sphereLevelAction n).map_one) k x))))
    map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun k => InducedCategory.hom_ext
      (Pointed.Hom.ext (funext fun x =>
        app_eq (congrArg Iso.hom ((sphereLevelAction n).map_mul γ δ)) k x)))) }

end SSet.SymmetricSpectrum

namespace CategoryTheory.PermutativeCategory

noncomputable def kTheoryLevel (C : Type) [SmallCategory C] [MonoidalCategory C]
    [SymmetricCategory C] [PermutativeCategory C] (n : ℕ) : SSet.{0} :=
  (SSet.SymmetricSpectrum.diagonal (gammaCategory C ⋙ nerveFunctor)).obj
    (SSet.SymmetricSpectrum.sphereFinBased n)

open SSet.SymmetricSpectrum in
noncomputable def kTheory (C : Type) [SmallCategory C] [MonoidalCategory C]
    [SymmetricCategory C] [PermutativeCategory C] : SSet.SymmetricSpectrum.{0} :=
  let F := gammaCategory C ⋙ nerveFunctor
  have Fcomp {A B D : FinBasedSet} (α : A ⟶ B) (β : B ⟶ D) k x :
      (F.map (α ≫ β)).app k x = (F.map β).app k ((F.map α).app k x) := by
    rw [F.map_comp]; rfl
  have Fid {A : FinBasedSet} k x : (F.map (𝟙 A)).app k x = x := by
    rw [F.map_id]; rfl
  have Fext {A B : FinBasedSet} {α β : A ⟶ B} (h : ∀ x, α.hom.toFun x = β.hom.toFun x) :
      α = β := InducedCategory.hom_ext (Pointed.Hom.ext (funext h))
  let zeroAt (A : FinBasedSet) : plus 0 ⟶ A := ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩
  have zeroAt_uniq {A : FinBasedSet} (α : plus 0 ⟶ A) : α = zeroAt A := Fext fun x => by
    obtain none | ⟨⟨_, h⟩⟩ := x
    · exact α.hom.map_point
    · exact absurd h (Nat.not_lt_zero _)
  let toZero (A : FinBasedSet) : A ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩
  have zero_subsingleton k (x y : (F.obj (plus 0)).obj k) : x = y :=
    Subsingleton.elim (α := (nerve (SumDiagram C (plus 0))).obj k) x y
  let pt (A : FinBasedSet) k : (F.obj A).obj k :=
    (F.map (zeroAt A)).app k (default : (nerve (SumDiagram C (plus 0))).obj k)
  have pt_map {A B : FinBasedSet} (α : A ⟶ B) k : (F.map α).app k (pt A k) = pt B k :=
    (Fcomp (zeroAt A) α k _).symm.trans (by rw [zeroAt_uniq (zeroAt A ≫ α)])
  have pt_simp (A : FinBasedSet) {k k'} (θ : k ⟶ k') : (F.obj A).map θ (pt A k) = pt A k' :=
    (NatTrans.naturality_apply (F.map (zeroAt A)) θ _).symm.trans
      (congrArg (fun w => (F.map (zeroAt A)).app k' w) (zero_subsingleton _ _ _))
  have pt_factor {A B : FinBasedSet} (α : A ⟶ B) (hα : ∀ x, α.hom.toFun x = B.obj.point) k x :
      (F.map α).app k x = pt B k := by
    rw [Fext (β := toZero A ≫ zeroAt B) hα, Fcomp]
    exact congrArg (fun w => (F.map (zeroAt B)).app k w) (zero_subsingleton _ _ _)
  let σAt (n : ℕ) {k} (t : (Δ[1] : SSet.{0}).obj k) :
      (sphereFinBased n).obj k ⟶ (sphereFinBased (n + 1)).obj k :=
    ObjectProperty.homMk ⟨fun x => (SSet.sphereLevelσ.{0} n).app k ⟨x, t⟩, rfl⟩
  have dmap (n : ℕ) {k k'} (θ : k ⟶ k') (x : (kTheoryLevel C n).obj k) :
      (kTheoryLevel C n).map θ x =
        (F.map ((sphereFinBased n).map θ)).app k' ((F.obj ((sphereFinBased n).obj k)).map θ x) :=
    (NatTrans.naturality_apply (F.map ((sphereFinBased n).map θ)) θ x).symm
  let σK (n : ℕ) : kTheoryLevel C n ⊗ Δ[1] ⟶ kTheoryLevel C (n + 1) :=
    { app k := TypeCat.ofHom fun xt => (F.map (σAt n xt.2)).app k xt.1
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
        change (F.map (σAt n ((Δ[1] : SSet.{0}).map θ t))).app k' ((kTheoryLevel C n).map θ x) =
          (kTheoryLevel C (n + 1)).map θ ((F.map (σAt n t)).app k x)
        have e : (sphereFinBased n).map θ ≫ σAt n ((Δ[1] : SSet.{0}).map θ t) =
            σAt n t ≫ (sphereFinBased (n + 1)).map θ :=
          Fext fun y => NatTrans.naturality_apply (SSet.sphereLevelσ.{0} n) θ ⟨y, t⟩
        erw [dmap, dmap, ← Fcomp, e, Fcomp, NatTrans.naturality_apply] }
  { X := kTheoryLevel C
    base n :=
      { app k := TypeCat.ofHom fun _ => pt ((sphereFinBased n).obj k) k
        naturality k k' θ := ConcreteCategory.hom_ext _ _ fun _ => by
          change pt _ k' = (kTheoryLevel C n).map θ (pt _ k)
          erw [dmap, pt_simp _ θ]
          exact (pt_map _ k').symm }
    act n := ((SSet.SymmetricSpectrum.diagonal F).mapAut _).comp (sphereFinBasedAction n)
    act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
      pt_map _ k)
    σ := σK
    σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ =>
      pt_map _ k)
    σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
      have hb {f g : SSet.sphereLevel.{0} n ⊗ (∂Δ[1] : SSet.{0}) ⟶ SSet.sphereLevel.{0} (n + 1)}
          (h : f = g) y : f.app k y = g.app k y := by rw [h]
      exact pt_factor _ (fun y => hb (sphereSpectrum.{0}.σ_boundary n) ⟨y, t⟩) k x)
    equivariant n m γ τ k x v := by
      have iter_none : ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{0}).obj k),
          iterStructureMap SSet.sphereLevelσ.{0} n k m none v = none := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih =>
          intro v
          change (SSet.sphereLevelσ.{0} (n + m)).app k
            ⟨iterStructureMap SSet.sphereLevelσ.{0} n k m none (Fin.init v), _⟩ = none
          rw [ih]
          rfl
      let iterAt {m : ℕ} (v : Fin m → (Δ[1] : SSet.{0}).obj k) :
          (sphereFinBased n).obj k ⟶ (sphereFinBased (n + m)).obj k :=
        ObjectProperty.homMk
          ⟨fun u => iterStructureMap SSet.sphereLevelσ.{0} n k m u v, iter_none m v⟩
      have iter_eq : ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{0}).obj k)
          (x : (kTheoryLevel C n).obj k),
          iterStructureMap σK n k m x v = (F.map (iterAt v)).app k x := by
        intro m
        induction m with
        | zero =>
          intro v x
          erw [show iterAt v = 𝟙 _ from Fext fun _ => rfl, Fid]
          rfl
        | succ m ih =>
          intro v x
          change (F.map (σAt (n + m) (v (Fin.last m)))).app k
            (iterStructureMap σK n k m x (Fin.init v)) = _
          erw [ih, ← Fcomp]
      erw [iter_eq, iter_eq, ← Fcomp, ← Fcomp]
      exact congrArg (fun α => (F.map α).app k x)
        (Fext fun u => sphereSpectrum.{0}.equivariant n m γ τ k u v) }

end CategoryTheory.PermutativeCategory
