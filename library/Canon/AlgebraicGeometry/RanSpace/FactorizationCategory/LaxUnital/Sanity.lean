import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular
import Canon.InfinityCat.RelativeLeftAdjoint.Sanity
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.NoRightAdjoint
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.NotTensorProduct
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.SubsetFamily
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Tests for unital factorization categories

The unit insertions and the products of a lax factorization category satisfy the laws of the source
up to natural equivalences.  The sets of functions on finite sets form a unital factorization
category; the sets of signs form a lax one whose products are not tensor products, and a lax unital
functor to such a category need not have a factorization right adjoint.

The unitalization of a symmetric monoidal infinity-category over itself is this category.
-/

namespace ComplementaryLemmas.LaxFactorizationCategory

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}} (C : LaxFactorizationCategory P V)

theorem exists_transport {A B : PointFamily P} (f : A ⟶ B) :
    ∃ F : (fibre C.proj A.pt : SSet.{u}) ⟶ fibre C.proj B.pt,
      IsAssociatedFunctor C.proj (PointFamily.edge f) F :=
  IsAssociatedFunctor.exists_of_isCoCartesianFibration C.isCoCartesianFibration_proj _

variable {C} in
theorem transport_comp {A B D : PointFamily P} {f : A ⟶ B} {g : B ⟶ D} {k : A ⟶ D} (h : f ≫ g = k)
    {F : (fibre C.proj A.pt : SSet.{u}) ⟶ fibre C.proj B.pt}
    {G : (fibre C.proj B.pt : SSet.{u}) ⟶ fibre C.proj D.pt}
    {K : (fibre C.proj A.pt : SSet.{u}) ⟶ fibre C.proj D.pt}
    (hF : IsAssociatedFunctor C.proj (PointFamily.edge f) F)
    (hG : IsAssociatedFunctor C.proj (PointFamily.edge g) G)
    (hK : IsAssociatedFunctor C.proj (PointFamily.edge k) K) : AreNaturallyEquivalent (F ≫ G) K :=
  IsAssociatedFunctor.areNaturallyEquivalent_comp C.isCoCartesianFibration_proj h hF hG hK

theorem isAssociatedFunctor_ins {S T : Finset P} (h : S ⊆ T) :
    IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.inclusion h)) (C.ins h).hom :=
  (IsAssociatedFunctor.exists_of_isCoCartesianFibration C.isCoCartesianFibration_proj _).choose_spec

/-- Inserting no units is the identity. -/
theorem ins_refl (S : Finset P) :
    AreNaturallyEquivalent (C.ins (Finset.Subset.refl S)).hom (𝟙 (C.obj S).obj) :=
  IsAssociatedFunctor.areNaturallyEquivalent_edgeMk_id C.isCoCartesianFibration_proj
    (C.isAssociatedFunctor_ins (Finset.Subset.refl S))

/-- Units can be inserted in steps. -/
theorem ins_comp {S T U : Finset P} (h : S ⊆ T) (h' : T ⊆ U) :
    AreNaturallyEquivalent ((C.ins h).hom ≫ (C.ins h').hom) (C.ins (h.trans h')).hom :=
  transport_comp rfl (C.isAssociatedFunctor_ins h) (C.isAssociatedFunctor_ins h')
    (C.isAssociatedFunctor_ins (h.trans h'))

/-- All objects over the family without members are equivalent. -/
theorem areNaturallyEquivalent_nil {X : SSet.{u}}
    (f g : X ⟶ (fibre C.proj (PointFamily.nil P).pt : SSet.{u})) : AreNaturallyEquivalent f g := by
  choose F hF using fun i => C.exists_transport ((PointFamily.nil P).member i)
  obtain ⟨_, -, G, hG, -⟩ := C.isEquivalence_members (PointFamily.nil P) hF
  have h : f ≫ Limits.Pi.lift F = g ≫ Limits.Pi.lift F :=
    Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
  refine (hG.comp_left f).trans (AreNaturallyEquivalent.symm ?_)
  rw [← Category.assoc, h, Category.assoc]
  exact hG.comp_left g

variable {C} in
/-- The functor of the morphism that creates `S` is constant at the unit. -/
theorem areNaturallyEquivalent_unit {S : Finset P} {X : SSet.{u}}
    (f : X ⟶ (fibre C.proj (PointFamily.nil P).pt : SSet.{u}))
    {F : (fibre C.proj (PointFamily.nil P).pt : SSet.{u}) ⟶ (C.obj S).obj}
    (hF : IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.create S)) F) :
    AreNaturallyEquivalent (f ≫ F) (SSet.const (C.unit S)) := by
  obtain ⟨G, z, hG, hz⟩ := (C.exists_isUnitObject S).choose_spec
  have e : (SSet.const (C.unit S) : X ⟶ _) = SSet.const z ≫ G :=
    (congrArg SSet.const hz.symm).trans (SSet.const_comp _ _).symm
  rw [e]
  have : Quasicategory (C.obj S).obj := (C.obj S).property
  exact ((C.areNaturallyEquivalent_nil f (SSet.const z)).comp_right F).trans
    ((hF.areNaturallyEquivalent C.isCoCartesianFibration_proj rfl hG).comp_left _)

/-- **Unit insertions preserve units.** -/
theorem ins_unit {S T : Finset P} (h : S ⊆ T) (X : SSet.{u}) :
    AreNaturallyEquivalent (SSet.const (C.unit S) ≫ (C.ins h).hom : X ⟶ _)
      (SSet.const (C.unit T)) := by
  obtain ⟨F, z, hF, hz⟩ := (C.exists_isUnitObject S).choose_spec
  obtain ⟨G, hG⟩ := C.exists_transport (PointFamily.create T)
  have e : (SSet.const (C.unit S) : X ⟶ _) = SSet.const z ≫ F :=
    (congrArg SSet.const hz.symm).trans (SSet.const_comp _ _).symm
  have hFG : AreNaturallyEquivalent (F ≫ (C.ins h).hom) G :=
    transport_comp (PointFamily.Hom.ext (funext fun i => Fin.elim0 i)) hF
      (C.isAssociatedFunctor_ins h) hG
  have : Quasicategory (C.obj T).obj := (C.obj T).property
  rw [e]
  exact (hFG.comp_left (SSet.const z)).trans (areNaturallyEquivalent_unit _ hG)

/-- The functors that take a pair of objects to its members. -/
theorem exists_members (S T : Finset P) :
    ∃ (F : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶ (C.obj S).obj)
      (G : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶ (C.obj T).obj),
      IsAssociatedFunctor C.proj (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2))) F ∧
      IsAssociatedFunctor C.proj (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2))) G :=
  let ⟨F, hF⟩ := C.exists_transport ((PointFamily.pair S T).member (0 : Fin 2))
  let ⟨G, hG⟩ := C.exists_transport ((PointFamily.pair S T).member (1 : Fin 2))
  ⟨F, G, hF, hG⟩

/-- The family of three sets. -/
def triple (S T U : Finset P) : PointFamily P :=
  ⟨3, ![S, T, U]⟩

/-- A joint equivalence to a family of three members is one to a product. -/
theorem isEquivalence_lift_of_three {X : SSet.{u}} {Z : Fin 3 → SSet.{u}} (F : ∀ i, X ⟶ Z i)
    (h : IsEquivalence (Limits.Pi.lift F)) :
    IsEquivalence (lift (lift (F 0) (F 1)) (F 2)) := by
  let e : ∏ᶜ Z ⟶ (Z 0 ⊗ Z 1) ⊗ Z 2 :=
    lift (lift (Limits.Pi.π Z 0) (Limits.Pi.π Z 1)) (Limits.Pi.π Z 2)
  have : IsIso e := ⟨Limits.Pi.lift fun i => match i with
      | 0 => fst _ _ ≫ fst _ _
      | 1 => fst _ _ ≫ snd _ _
      | 2 => snd _ _,
    Limits.Pi.hom_ext _ _ fun i => match i with
      | 0 => by simp [e]
      | 1 => by simp [e]
      | 2 => by simp [e],
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ (by simp [e])
      (by simp [e])) (by simp [e])⟩
  have he : Limits.Pi.lift F ≫ e = lift (lift (F 0) (F 1)) (F 2) := by simp [e]
  obtain ⟨-, _, -⟩ := id h
  exact he ▸ h.comp (isEquivalence_of_isIso e)

theorem eq_of_three {α : Type*} {f g : Fin 3 → α} (h₀ : f 0 = g 0) (h₁ : f 1 = g 1)
    (h₂ : f 2 = g 2) : f = g :=
  funext fun i => match i with
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂

/-- The functors that take a triple of objects to its members. -/
theorem exists_threeMembers (S T U : Finset P) :
    ∃ (F : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj S).obj)
      (G : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj T).obj)
      (H : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj U).obj),
      IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (0 : Fin 3))) F ∧
      IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (1 : Fin 3))) G ∧
      IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (2 : Fin 3))) H ∧
      IsEquivalence (lift (lift F G) H) := by
  choose F hF using fun i => C.exists_transport ((triple S T U).member i)
  exact ⟨F (0 : Fin 3), F (1 : Fin 3), F (2 : Fin 3), hF _, hF _, hF _,
    isEquivalence_lift_of_three F (C.isEquivalence_members _ hF)⟩

/-- A morphism out of a family of three pairwise disjoint sets. -/
def outOfTriple {S T U : Finset P} (h₁ : Disjoint S T) (h₂ : Disjoint S U) (h₃ : Disjoint T U)
    {B : PointFamily P} (m : Fin 3 → Option (Fin B.card))
    (hm : ∀ i j, m i = some j → ![S, T, U] i ⊆ B.set j) : triple S T U ⟶ B where
  map := m
  subset {i j} := hm i j
  disjoint {i i' _} _ _ := (fun i i' hne => match i, i', hne with
    | 0, 0, hne => absurd rfl hne
    | 0, 1, _ => h₁
    | 0, 2, _ => h₂
    | 1, 0, _ => h₁.symm
    | 1, 1, hne => absurd rfl hne
    | 1, 2, _ => h₃
    | 2, 0, _ => h₂.symm
    | 2, 1, _ => h₃.symm
    | 2, 2, hne => absurd rfl hne :
    ∀ i i' : Fin 3, i ≠ i' → Disjoint (![S, T, U] i) (![S, T, U] i')) i i'

variable [DecidableEq P] {S T : Finset P} (h : Disjoint S T)

theorem isExternalProduct_ext : C.IsExternalProduct h (C.ext S T h) :=
  (C.exists_isExternalProduct h).choose_spec

/-- **The product with the unit is the unit insertion.** -/
theorem ext_unit : AreNaturallyEquivalent
    (lift (𝟙 (C.obj S).obj) (SSet.const (C.unit T)) ≫ C.ext S T h)
    (C.ins Finset.subset_union_left).hom := by
  let j : PointFamily.single S ⟶ PointFamily.pair S T :=
    { map _ := some (0 : Fin 2)
      subset {_ k} hk := by
        obtain rfl : (0 : Fin 2) = k := Option.some.inj hk
        exact Finset.Subset.refl S
      disjoint {i i' _} _ _ hne := absurd (Subsingleton.elim (α := Fin 1) i i') hne }
  let n : PointFamily.single S ⟶ PointFamily.nil P :=
    { map _ := none
      subset hk := nomatch hk
      disjoint hk := nomatch hk }
  obtain ⟨J, hJ⟩ := C.exists_transport j
  obtain ⟨N, hN⟩ := C.exists_transport n
  obtain ⟨K, hK⟩ := C.exists_transport (PointFamily.create T)
  obtain ⟨F, G, hF, hG⟩ := C.exists_members S T
  obtain ⟨H, hH⟩ := C.exists_transport (PointFamily.union h)
  obtain ⟨K', hK'⟩ := C.exists_transport (n ≫ PointFamily.create T)
  have : Quasicategory (C.obj S).obj := (C.obj S).property
  have : Quasicategory (C.obj T).obj := (C.obj T).property
  have : Quasicategory (C.obj (S ∪ T)).obj := (C.obj (S ∪ T)).property
  have e₀ : j ≫ (PointFamily.pair S T).member (0 : Fin 2) = PointFamily.inclusion
      (Finset.Subset.refl S) :=
    PointFamily.Hom.ext (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) 0 i))
  have e₁ : j ≫ (PointFamily.pair S T).member (1 : Fin 2) = n ≫ PointFamily.create T :=
    PointFamily.Hom.ext (funext fun _ => rfl)
  have e : j ≫ PointFamily.union h = PointFamily.inclusion Finset.subset_union_left :=
    PointFamily.Hom.ext (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) 0 i))
  have hJF : AreNaturallyEquivalent (J ≫ F) (𝟙 (C.obj S).obj) :=
    (transport_comp e₀ hJ hF (C.isAssociatedFunctor_ins (Finset.Subset.refl S))).trans
      (C.ins_refl S)
  have hJG : AreNaturallyEquivalent (J ≫ G) (SSet.const (C.unit T)) :=
    ((transport_comp e₁ hJ hG hK').trans (transport_comp rfl hN hK hK').symm).trans
      (areNaturallyEquivalent_unit N hK)
  have hJH : AreNaturallyEquivalent (J ≫ H) (C.ins Finset.subset_union_left).hom :=
    transport_comp e hJ hH (C.isAssociatedFunctor_ins Finset.subset_union_left)
  refine ((hJF.prod_lift hJG).comp_right (C.ext S T h)).symm.trans
    (AreNaturallyEquivalent.trans ?_ hJH)
  rw [← comp_lift]
  exact (C.isExternalProduct_ext h F G H hF hG hH).comp_left J

/-- **The product is commutative.** -/
theorem ext_comm : AreNaturallyEquivalent
    (C.ext S T h ≫ (C.ins (Finset.union_comm S T).le).hom)
    (lift (snd _ _) (fst _ _) ≫ C.ext T S h.symm) := by
  let s : PointFamily.pair S T ⟶ PointFamily.pair T S :=
    { map := ![some (1 : Fin 2), some (0 : Fin 2)]
      subset {i k} := (Fin.forall_fin_two.2
        ⟨fun k hk => by
          obtain rfl : (1 : Fin 2) = k := Option.some.inj hk
          exact Finset.Subset.refl S, fun k hk => by
          obtain rfl : (0 : Fin 2) = k := Option.some.inj hk
          exact Finset.Subset.refl T⟩ : ∀ i k : Fin 2,
            ![some (1 : Fin 2), some (0 : Fin 2)] i = some k → ![S, T] i ⊆ ![T, S] k) i k
      disjoint {i i' k} hi hi' hne := absurd ((by decide : ∀ i i' k : Fin 2,
        ![some (1 : Fin 2), some (0 : Fin 2)] i = some k →
          ![some (1 : Fin 2), some (0 : Fin 2)] i' = some k → i = i') i i' k hi hi') hne }
  obtain ⟨J, hJ⟩ := C.exists_transport s
  obtain ⟨F, G, hF, hG⟩ := C.exists_members S T
  obtain ⟨H, hH⟩ := C.exists_transport (PointFamily.union h)
  obtain ⟨F', G', hF', hG'⟩ := C.exists_members T S
  obtain ⟨H', hH'⟩ := C.exists_transport (PointFamily.union h.symm)
  obtain ⟨K, hK⟩ := C.exists_transport (s ≫ PointFamily.union h.symm)
  have e₀ : s ≫ (PointFamily.pair T S).member (0 : Fin 2) =
      (PointFamily.pair S T).member (1 : Fin 2) :=
    PointFamily.Hom.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e₁ : s ≫ (PointFamily.pair T S).member (1 : Fin 2) =
      (PointFamily.pair S T).member (0 : Fin 2) :=
    PointFamily.Hom.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e : PointFamily.union h ≫ PointFamily.inclusion (Finset.union_comm S T).le =
      s ≫ PointFamily.union h.symm :=
    PointFamily.Hom.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have : Quasicategory (C.obj (T ∪ S)).obj := (C.obj (T ∪ S)).property
  have h₀ : AreNaturallyEquivalent (J ≫ F') G := transport_comp e₀ hJ hF' hG
  have h₁ : AreNaturallyEquivalent (J ≫ G') F := transport_comp e₁ hJ hG' hF
  refine areNaturallyEquivalent_of_pairs hF hG ?_
  have k₁ : AreNaturallyEquivalent (lift F G ≫ C.ext S T h ≫ (C.ins (Finset.union_comm S T).le).hom)
      K := by
    rw [← Category.assoc]
    exact ((C.isExternalProduct_ext h F G H hF hG hH).comp_right _).trans
      (transport_comp e hH (C.isAssociatedFunctor_ins _) hK)
  have k₂ : AreNaturallyEquivalent (J ≫ lift F' G' ≫ C.ext T S h.symm) K :=
    ((C.isExternalProduct_ext h.symm F' G' H' hF' hG' hH').comp_left J).trans
      (transport_comp rfl hJ hH' hK)
  have k₃ := (h₀.prod_lift h₁).comp_right (C.ext T S h.symm)
  rw [← comp_lift, Category.assoc] at k₃
  have k₄ : lift F G ≫ lift (snd _ _) (fst _ _) = lift G F := by
    rw [comp_lift, lift_snd, lift_fst]
  have k₅ := k₃.symm.trans k₂
  rw [← k₄, Category.assoc] at k₅
  exact k₁.trans k₅.symm

variable {U : Finset P}

/-- The product of three objects, the first two joined first, is the functor of the morphism that
joins three sets. -/
theorem ext_ext_left (h₁ : Disjoint S T) (h₂ : Disjoint S U) (h₃ : Disjoint T U)
    {F : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj S).obj}
    {G : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj T).obj}
    {H : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj U).obj}
    (hF : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (0 : Fin 3))) F)
    (hG : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (1 : Fin 3))) G)
    (hH : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (2 : Fin 3))) H)
    {f : triple S T U ⟶ PointFamily.single ((S ∪ T) ∪ U)} (hf : ∀ i, f.map i = some (0 : Fin 1))
    {K : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj ((S ∪ T) ∪ U)).obj}
    (hK : IsAssociatedFunctor C.proj (PointFamily.edge f) K) :
    AreNaturallyEquivalent (lift (lift F G ≫ C.ext S T h₁) H ≫
      C.ext (S ∪ T) U (Finset.disjoint_union_left.2 ⟨h₂, h₃⟩)) K := by
  let r : triple S T U ⟶ PointFamily.pair S T := outOfTriple h₁ h₂ h₃
    ![some (0 : Fin 2), some (1 : Fin 2), none] fun i (j : Fin 2) hij => match i, j, hij with
      | 0, 0, _ => Finset.Subset.refl S
      | 1, 1, _ => Finset.Subset.refl T
      | 2, _, h => nomatch h
  let a : triple S T U ⟶ PointFamily.pair (S ∪ T) U := outOfTriple h₁ h₂ h₃
    ![some (0 : Fin 2), some (0 : Fin 2), some (1 : Fin 2)]
    fun i (j : Fin 2) hij => match i, j, hij with
      | 0, 0, _ => Finset.subset_union_left
      | 1, 0, _ => Finset.subset_union_right
      | 2, 1, _ => Finset.Subset.refl U
  have hU := Finset.disjoint_union_left.2 ⟨h₂, h₃⟩
  have e₁ : r ≫ (PointFamily.pair S T).member (0 : Fin 2) = (triple S T U).member (0 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₂ : r ≫ (PointFamily.pair S T).member (1 : Fin 2) = (triple S T U).member (1 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₃ : a ≫ (PointFamily.pair (S ∪ T) U).member (0 : Fin 2) = r ≫ PointFamily.union h₁ :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₄ : a ≫ (PointFamily.pair (S ∪ T) U).member (1 : Fin 2) =
      (triple S T U).member (2 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₅ : a ≫ PointFamily.union hU = f := PointFamily.Hom.ext
    (eq_of_three (hf (0 : Fin 3)).symm (hf (1 : Fin 3)).symm (hf (2 : Fin 3)).symm)
  obtain ⟨R, hR⟩ := C.exists_transport r
  obtain ⟨A, hA⟩ := C.exists_transport a
  obtain ⟨F₁, G₁, hF₁, hG₁⟩ := C.exists_members S T
  obtain ⟨F₂, G₂, hF₂, hG₂⟩ := C.exists_members (S ∪ T) U
  obtain ⟨H₁, hH₁⟩ : ∃ H : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶
      (C.obj (S ∪ T)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.union h₁)) H := C.exists_transport _
  obtain ⟨H₂, hH₂⟩ : ∃ H : (fibre C.proj (PointFamily.pair (S ∪ T) U).pt : SSet.{u}) ⟶
      (C.obj ((S ∪ T) ∪ U)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.union hU)) H :=
    C.exists_transport _
  obtain ⟨L, hL⟩ : ∃ L : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj (S ∪ T)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (r ≫ PointFamily.union h₁)) L :=
    C.exists_transport _
  have : Quasicategory (C.obj S).obj := (C.obj S).property
  have : Quasicategory (C.obj T).obj := (C.obj T).property
  have : Quasicategory (C.obj U).obj := (C.obj U).property
  have : Quasicategory (C.obj (S ∪ T)).obj := (C.obj (S ∪ T)).property
  have : Quasicategory (C.obj ((S ∪ T) ∪ U)).obj := (C.obj ((S ∪ T) ∪ U)).property
  have k₁ : AreNaturallyEquivalent (R ≫ F₁) F := transport_comp e₁ hR hF₁ hF
  have k₂ : AreNaturallyEquivalent (R ≫ G₁) G := transport_comp e₂ hR hG₁ hG
  have k₃ : AreNaturallyEquivalent (R ≫ H₁) L := transport_comp rfl hR hH₁ hL
  have k₄ : AreNaturallyEquivalent (A ≫ F₂) L := transport_comp e₃ hA hF₂ hL
  have k₅ : AreNaturallyEquivalent (A ≫ G₂) H := transport_comp e₄ hA hG₂ hH
  have k₆ : AreNaturallyEquivalent (A ≫ H₂) K := transport_comp e₅ hA hH₂ hK
  have l₁ := (k₁.prod_lift k₂).comp_right (C.ext S T h₁)
  rw [← comp_lift, Category.assoc] at l₁
  have l₂ := (C.isExternalProduct_ext h₁ F₁ G₁ H₁ hF₁ hG₁ hH₁).comp_left R
  have l₃ := (k₄.trans (k₃.symm.trans (l₂.symm.trans l₁))).prod_lift k₅
  rw [← comp_lift] at l₃
  have l₄ := l₃.comp_right (C.ext (S ∪ T) U hU)
  rw [Category.assoc] at l₄
  exact l₄.symm.trans
    (((C.isExternalProduct_ext hU F₂ G₂ H₂ hF₂ hG₂ hH₂).comp_left A).trans k₆)

/-- The product of three objects, the last two joined first, is the functor of the morphism that
joins three sets. -/
theorem ext_ext_right (h₁ : Disjoint S T) (h₂ : Disjoint S U) (h₃ : Disjoint T U)
    {F : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj S).obj}
    {G : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj T).obj}
    {H : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj U).obj}
    (hF : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (0 : Fin 3))) F)
    (hG : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (1 : Fin 3))) G)
    (hH : IsAssociatedFunctor C.proj (PointFamily.edge ((triple S T U).member (2 : Fin 3))) H)
    {f : triple S T U ⟶ PointFamily.single (S ∪ (T ∪ U))} (hf : ∀ i, f.map i = some (0 : Fin 1))
    {K : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj (S ∪ (T ∪ U))).obj}
    (hK : IsAssociatedFunctor C.proj (PointFamily.edge f) K) :
    AreNaturallyEquivalent (lift F (lift G H ≫ C.ext T U h₃) ≫
      C.ext S (T ∪ U) (Finset.disjoint_union_right.2 ⟨h₁, h₂⟩)) K := by
  let r : triple S T U ⟶ PointFamily.pair T U := outOfTriple h₁ h₂ h₃
    ![none, some (0 : Fin 2), some (1 : Fin 2)] fun i (j : Fin 2) hij => match i, j, hij with
      | 0, _, h => nomatch h
      | 1, 0, _ => Finset.Subset.refl T
      | 2, 1, _ => Finset.Subset.refl U
  let a : triple S T U ⟶ PointFamily.pair S (T ∪ U) := outOfTriple h₁ h₂ h₃
    ![some (0 : Fin 2), some (1 : Fin 2), some (1 : Fin 2)] fun i (j : Fin 2) hij =>
      match i, j, hij with
      | 0, 0, _ => Finset.Subset.refl S
      | 1, 1, _ => Finset.subset_union_left
      | 2, 1, _ => Finset.subset_union_right
  have hU := Finset.disjoint_union_right.2 ⟨h₁, h₂⟩
  have e₁ : r ≫ (PointFamily.pair T U).member (0 : Fin 2) = (triple S T U).member (1 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₂ : r ≫ (PointFamily.pair T U).member (1 : Fin 2) = (triple S T U).member (2 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₃ : a ≫ (PointFamily.pair S (T ∪ U)).member (1 : Fin 2) = r ≫ PointFamily.union h₃ :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₄ : a ≫ (PointFamily.pair S (T ∪ U)).member (0 : Fin 2) =
      (triple S T U).member (0 : Fin 3) :=
    PointFamily.Hom.ext (eq_of_three rfl rfl rfl)
  have e₅ : a ≫ PointFamily.union hU = f := PointFamily.Hom.ext
    (eq_of_three (hf (0 : Fin 3)).symm (hf (1 : Fin 3)).symm (hf (2 : Fin 3)).symm)
  obtain ⟨R, hR⟩ := C.exists_transport r
  obtain ⟨A, hA⟩ := C.exists_transport a
  obtain ⟨F₁, G₁, hF₁, hG₁⟩ := C.exists_members T U
  obtain ⟨F₂, G₂, hF₂, hG₂⟩ := C.exists_members S (T ∪ U)
  obtain ⟨H₁, hH₁⟩ : ∃ H : (fibre C.proj (PointFamily.pair T U).pt : SSet.{u}) ⟶
      (C.obj (T ∪ U)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.union h₃)) H := C.exists_transport _
  obtain ⟨H₂, hH₂⟩ : ∃ H : (fibre C.proj (PointFamily.pair S (T ∪ U)).pt : SSet.{u}) ⟶
      (C.obj (S ∪ (T ∪ U))).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.union hU)) H :=
    C.exists_transport _
  obtain ⟨L, hL⟩ : ∃ L : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj (T ∪ U)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge (r ≫ PointFamily.union h₃)) L :=
    C.exists_transport _
  have : Quasicategory (C.obj S).obj := (C.obj S).property
  have : Quasicategory (C.obj T).obj := (C.obj T).property
  have : Quasicategory (C.obj U).obj := (C.obj U).property
  have : Quasicategory (C.obj (T ∪ U)).obj := (C.obj (T ∪ U)).property
  have : Quasicategory (C.obj (S ∪ (T ∪ U))).obj := (C.obj (S ∪ (T ∪ U))).property
  have k₁ : AreNaturallyEquivalent (R ≫ F₁) G := transport_comp e₁ hR hF₁ hG
  have k₂ : AreNaturallyEquivalent (R ≫ G₁) H := transport_comp e₂ hR hG₁ hH
  have k₃ : AreNaturallyEquivalent (R ≫ H₁) L := transport_comp rfl hR hH₁ hL
  have k₄ : AreNaturallyEquivalent (A ≫ G₂) L := transport_comp e₃ hA hG₂ hL
  have k₅ : AreNaturallyEquivalent (A ≫ F₂) F := transport_comp e₄ hA hF₂ hF
  have k₆ : AreNaturallyEquivalent (A ≫ H₂) K := transport_comp e₅ hA hH₂ hK
  have l₁ := (k₁.prod_lift k₂).comp_right (C.ext T U h₃)
  rw [← comp_lift, Category.assoc] at l₁
  have l₂ := (C.isExternalProduct_ext h₃ F₁ G₁ H₁ hF₁ hG₁ hH₁).comp_left R
  have l₃ := k₅.prod_lift (k₄.trans (k₃.symm.trans (l₂.symm.trans l₁)))
  rw [← comp_lift] at l₃
  have l₄ := l₃.comp_right (C.ext S (T ∪ U) hU)
  rw [Category.assoc] at l₄
  exact l₄.symm.trans
    (((C.isExternalProduct_ext hU F₂ G₂ H₂ hF₂ hG₂ hH₂).comp_left A).trans k₆)

/-- **The product is associative.** -/
theorem ext_assoc (h₁ : Disjoint S T) (h₂ : Disjoint S U) (h₃ : Disjoint T U) :
    AreNaturallyEquivalent
      (C.ext S T h₁ ▷ (C.obj U).obj ≫ C.ext (S ∪ T) U (Finset.disjoint_union_left.2 ⟨h₂, h₃⟩) ≫
        (C.ins (Finset.union_assoc S T U).le).hom)
      ((α_ _ _ _).hom ≫ (C.obj S).obj ◁ C.ext T U h₃ ≫
        C.ext S (T ∪ U) (Finset.disjoint_union_right.2 ⟨h₁, h₂⟩)) := by
  obtain ⟨F, G, H, hF, hG, hH, hL⟩ := C.exists_threeMembers S T U
  let f : triple S T U ⟶ PointFamily.single ((S ∪ T) ∪ U) := outOfTriple h₁ h₂ h₃
    (fun _ => some (0 : Fin 1)) fun i _ _ => match i with
      | 0 => Finset.subset_union_left.trans Finset.subset_union_left
      | 1 => Finset.subset_union_right.trans Finset.subset_union_left
      | 2 => Finset.subset_union_right
  obtain ⟨K, hK⟩ : ∃ K : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj ((S ∪ T) ∪ U)).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge f) K := C.exists_transport _
  obtain ⟨K', hK'⟩ : ∃ K : (fibre C.proj (triple S T U).pt : SSet.{u}) ⟶ (C.obj (S ∪ (T ∪ U))).obj,
      IsAssociatedFunctor C.proj (PointFamily.edge
        (f ≫ PointFamily.inclusion (Finset.union_assoc S T U).le)) K := C.exists_transport _
  have : Quasicategory (C.obj (S ∪ (T ∪ U))).obj := (C.obj (S ∪ (T ∪ U))).property
  have k₁ := (C.ext_ext_left h₁ h₂ h₃ hF hG hH (fun _ => rfl) hK).comp_right
    (C.ins (Finset.union_assoc S T U).le).hom
  have k₂ := C.ext_ext_right h₁ h₂ h₃ hF hG hH (fun _ => rfl) hK'
  have k₃ : AreNaturallyEquivalent (K ≫ (C.ins (Finset.union_assoc S T U).le).hom) K' :=
    transport_comp rfl hK (C.isAssociatedFunctor_ins _) hK'
  have e₁ : lift (lift F G) H ≫ C.ext S T h₁ ▷ (C.obj U).obj =
      lift (lift F G ≫ C.ext S T h₁) H := by
    simp
  have e₂ : lift (lift F G) H ≫ (α_ _ _ _).hom ≫ (C.obj S).obj ◁ C.ext T U h₃ =
      lift F (lift G H ≫ C.ext T U h₃) := by
    simp
  have k₄ := (k₁.trans k₃).trans k₂.symm
  rw [← e₁, ← e₂] at k₄
  exact hL.cancel_left (by simpa only [Category.assoc] using k₄)

end ComplementaryLemmas.LaxFactorizationCategory

namespace SSet.UnitalFactorizationCategory

universe w u

open CategoryTheory SSet Simplicial InfinityCat ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}} (C : UnitalFactorizationCategory P V)

/-- The product of `C_S` and `C_T` as a morphism over `V`. -/
noncomputable def productEdge [DecidableEq P] {S T : Finset P} (h : Disjoint S T) :=
  (Ulift.edgeUp.{u + 1} (PointFamily.edge (PointFamily.union h))).map C.toMap

/-- **Functors of two variables over `V` factor through the product.** -/
theorem exists_factor [DecidableEq P] {S T : Finset P} (h : Disjoint S T)
    {D : (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) _⦋0⦌}
    (K : Edge (C.toMap.app _ ⟨(PointFamily.pair S T).pt⟩) D)
    (φ : nerveEquiv ((commutativeModulesOver.proj PrLTensor.proj V).app _
        (C.toMap.app _ ⟨(PointFamily.single (S ∪ T)).pt⟩)) ⟶
      nerveEquiv ((commutativeModulesOver.proj PrLTensor.proj V).app _ D))
    (hφ : arrowBelow (commutativeModulesOver.proj PrLTensor.proj V) (C.productEdge h) ≫ φ =
      arrowBelow (commutativeModulesOver.proj PrLTensor.proj V) K) :
    ∃ G : Edge _ D, Nonempty (Edge.CompStruct (C.productEdge h) G K) :=
  let ⟨G, _, hG⟩ := (C.isCoCartesianEdge_of_isUnionEdge
    (PointFamily.edge (PointFamily.union h)).edge
    (PointFamily.isUnion_union h)).exists_comp_eq K φ hφ
  ⟨G, hG⟩

/-- **The sets of functions on finite sets are a unital factorization category.**  At a finite set
`S` it has the sets of functions `S → X`. -/
theorem exists_subsetFamily (P : Type) {X : Type} (x₀ : X) :
    ∃ C : UnitalFactorizationCategory P (SubsetFamily.base P x₀),
      C.toPresentable = setsMap (SubsetFamily.functions P x₀) ≫ PowerSets.map :=
  ⟨SubsetFamily.category P x₀, SubsetFamily.toPresentable_category x₀⟩

/-- A lax factorization category need not be a unital factorization category: for sets of signs the
products are not tensor products. -/
theorem ne_signSubsets (C : UnitalFactorizationCategory Bool (monoidBase signsAway)) :
    C.toLaxFactorizationCategory ≠ signSubsets := fun h =>
  not_isCoCartesianEdge_signSubsets (h ▸ C.isCoCartesianEdge_of_isUnionEdge)

end SSet.UnitalFactorizationCategory

namespace SSet.FactorizationFunctor

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat
  ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}} {C₁ C₂ : LaxFactorizationCategory P V}
  (Φ : FactorizationFunctor C₁ C₂)

/-- The functor on the objects over a family. -/
noncomputable def onFamily (A : PointFamily P) :
    (fibre C₁.proj A.pt : SSet.{u}) ⟶ fibre C₂.proj A.pt :=
  Subcomplex.lift (Subcomplex.homOfLE (C₁.fibre_le_unions A) ≫ Φ.toMap ≫ C₂.unions.ι)
    (range_le_fibre C₂.proj _ _ (by
      rw [Category.assoc, Category.assoc, Φ.toMap_proj, ← Category.assoc, Subcomplex.homOfLE_ι,
        fibre_ι_comp]))

theorem onFamily_ι (A : PointFamily P) : Φ.onFamily A ≫ (fibre C₂.proj A.pt).ι =
    Subcomplex.homOfLE (C₁.fibre_le_unions A) ≫ Φ.toMap ≫ C₂.unions.ι :=
  Subcomplex.lift_ι _ _

/-- A factorization functor commutes with the functors of the morphisms that join disjoint sets. -/
theorem areNaturallyEquivalent_onFamily {A B : PointFamily P} {f : A ⟶ B}
    (hf : PointFamily.Hom.IsUnion f)
    {F : (fibre C₁.proj A.pt : SSet.{u}) ⟶ fibre C₁.proj B.pt}
    (hF : IsAssociatedFunctor C₁.proj (PointFamily.edge f) F)
    {G : (fibre C₂.proj A.pt : SSet.{u}) ⟶ fibre C₂.proj B.pt}
    (hG : IsAssociatedFunctor C₂.proj (PointFamily.edge f) G) :
    AreNaturallyEquivalent (F ≫ Φ.onFamily B) (Φ.onFamily A ≫ G) := by
  obtain ⟨m, ⟨hmp, hmc⟩, hm₀, hm₁⟩ := hF
  obtain ⟨n, ⟨hnp, hnc⟩, hn₀, hn₁⟩ := hG
  have hm : Subcomplex.range m ≤ C₁.unions := by
    refine range_le_edgeSubcomplex m _ fun w => app_mem_of_homotopy m hm₀ hm₁ ?_ w ?_ ?_ ?_
    · intro t h₂ h₀
      have h (i) := δ_naturality_apply C₁.proj i t
      exact (congrArg PointFamily.IsUnionEdge (h 1)).mpr (PointFamily.IsUnionEdge.comp _
        ((congrArg PointFamily.IsUnionEdge (h 2)).mp h₂)
        ((congrArg PointFamily.IsUnionEdge (h 0)).mp h₀))
    · exact edge_mem_of_mem_edgeSubcomplex (X := C₁.total) (C₁.fibre_le_unions A _ w.1.2)
    · exact edge_mem_of_mem_edgeSubcomplex (X := C₁.total)
        (C₁.fibre_le_unions B _ (F.app _ w.1).2)
    · have h : C₁.proj.app _ (SSet.yonedaEquiv (lift
          (SSet.const ((fibre C₁.proj A.pt : SSet.{u}).δ 0 w.1)) (𝟙 Δ[1]) ≫ m)) =
            (PointFamily.edge f).edge := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hmp, lift_snd_assoc, Category.id_comp,
          Equiv.apply_symm_apply]
      exact (congrArg PointFamily.IsUnionEdge h).mpr hf
  have hl : Subcomplex.lift m hm ≫ C₁.unions.ι = m := Subcomplex.lift_ι _ _
  refine Straightening.areNaturallyEquivalent_of_transformations C₂.isCoCartesianFibration_proj
    (PointFamily.edge f).tgt_eq (G := Subcomplex.lift m hm ≫ Φ.toMap ≫ C₂.unions.ι)
    (G' := Φ.onFamily A ▷ Δ[1] ≫ n) ⟨?_, fun k => ?_⟩
    ⟨by rw [Category.assoc, hnp, whiskerRight_snd_assoc], fun k => ?_⟩ ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, Φ.toMap_proj, reassoc_of% hl, hmp]
  · exact Φ.isCoCartesianEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      Subcomplex.lift m hm)) (hmc k)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hnc _
  · rw [ι₀_comp_assoc, hn₀, onFamily_ι, ← Category.assoc]
    congr 1
    rw [← cancel_mono C₁.unions.ι, Category.assoc, hl, hm₀, Subcomplex.homOfLE_ι]
  · rw [Category.assoc, onFamily_ι, ← Category.assoc, ← Category.assoc F]
    congr 1
    rw [← cancel_mono C₁.unions.ι, Category.assoc, hl, hm₁, Category.assoc, Subcomplex.homOfLE_ι]
  · rw [ι₁_comp_assoc, hn₁, Category.assoc]

section Base

variable (C : LaxFactorizationCategory P V)

/-- The objects over the empty set are those of `V`. -/
theorem exists_base_eq {d : SimplexCategoryᵒᵖ} (x : (C.obj ∅).obj.obj d) :
    ∃ y, C.base.app d y = x.1 := by
  have h := congr_arg (fun φ => φ.app d x) (fibre_ι_comp C.proj (PointFamily.single ∅).pt)
  have e : (SSet.const (PointFamily.single ∅).pt : (C.obj ∅).obj ⟶ nerve (PointFamily P)) =
      SSet.const (NFin.pt 1) ≫ PointFamily.ofNFin P :=
    ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm
  obtain ⟨-, -, hs⟩ := (Limits.Types.isPullback_iff _ _ _ _).1
    ((isPullback_elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram).map
      ((evaluation _ _).obj d))
  obtain ⟨y, hy, -⟩ := hs x.1 ((SSet.const (NFin.pt 1) : (C.obj ∅).obj ⟶ _).app d x)
    (h.trans (congr_arg (fun φ => φ.app d x) e))
  have k : eqToHom (congrArg catElements C.diagram_empty) ≫ C.base =
      elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans (Category.id_comp _))
  exact ⟨(eqToHom (congrArg catElements C.diagram_empty)).app d y,
    (congr_arg (fun φ => φ.app d y) k).trans hy⟩

variable {C} in
/-- At the empty set a factorization functor is the identity of `V`. -/
theorem app_empty (Φ : FactorizationFunctor C C) : Φ.app ∅ = 𝟙 (C.obj ∅) := by
  refine ObjectProperty.hom_ext _ ?_
  ext d x
  refine Subtype.ext ?_
  obtain ⟨y, hy⟩ := exists_base_eq C x
  have e : (Subcomplex.lift C.base C.range_base_le).app d y =
      (Subcomplex.homOfLE (C.fibre_le_unions (PointFamily.single ∅))).app d x :=
    Subtype.ext hy
  exact (congr_arg (fun z => (Φ.toMap.app d z).1) e).symm.trans
    ((congr_arg (fun φ => (φ.app d y).1) Φ.toMap_base).trans hy)

end Base

variable [DecidableEq P] {S T : Finset P} (h : Disjoint S T)

/-- **A factorization functor preserves products.** -/
theorem areNaturallyEquivalent_ext : AreNaturallyEquivalent
    (C₁.ext S T h ≫ (Φ.app (S ∪ T)).hom)
    (((Φ.app S).hom ⊗ₘ (Φ.app T).hom) ≫ C₂.ext S T h) := by
  obtain ⟨F₁, G₁, hF₁, hG₁⟩ := C₁.exists_members S T
  obtain ⟨F₂, G₂, hF₂, hG₂⟩ := C₂.exists_members S T
  obtain ⟨H₁, hH₁⟩ : ∃ H : (fibre C₁.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶
      (C₁.obj (S ∪ T)).obj,
      IsAssociatedFunctor C₁.proj (PointFamily.edge (PointFamily.union h)) H :=
    C₁.exists_transport _
  obtain ⟨H₂, hH₂⟩ := C₂.exists_transport (PointFamily.union h)
  have : Quasicategory (C₂.obj S).obj := (C₂.obj S).property
  have : Quasicategory (C₂.obj T).obj := (C₂.obj T).property
  have : Quasicategory (C₂.obj (S ∪ T)).obj := (C₂.obj (S ∪ T)).property
  have h₀ : AreNaturallyEquivalent (F₁ ≫ (Φ.app S).hom) (Φ.onFamily _ ≫ F₂) :=
    Φ.areNaturallyEquivalent_onFamily (PointFamily.isUnion_member _ _) hF₁ hF₂
  have h₁ : AreNaturallyEquivalent (G₁ ≫ (Φ.app T).hom) (Φ.onFamily _ ≫ G₂) :=
    Φ.areNaturallyEquivalent_onFamily (PointFamily.isUnion_member _ _) hG₁ hG₂
  have h₂ : AreNaturallyEquivalent (H₁ ≫ (Φ.app (S ∪ T)).hom) (Φ.onFamily _ ≫ H₂) :=
    Φ.areNaturallyEquivalent_onFamily (PointFamily.isUnion_union h) hH₁ hH₂
  have k₁ : AreNaturallyEquivalent (lift F₁ G₁ ≫ C₁.ext S T h ≫ (Φ.app (S ∪ T)).hom)
      (H₁ ≫ (Φ.app (S ∪ T)).hom) := by
    rw [← Category.assoc]
    exact (C₁.isExternalProduct_ext h F₁ G₁ H₁ hF₁ hG₁ hH₁).comp_right _
  have k₂ := (C₂.isExternalProduct_ext h F₂ G₂ H₂ hF₂ hG₂ hH₂).comp_left (Φ.onFamily _)
  have k₃ := (h₀.prod_lift h₁).comp_right (C₂.ext S T h)
  rw [← comp_lift, Category.assoc, ← lift_map, Category.assoc] at k₃
  exact LaxFactorizationCategory.areNaturallyEquivalent_of_pairs hF₁ hG₁
    ((k₁.trans (h₂.trans k₂.symm)).trans k₃.symm)

end SSet.FactorizationFunctor

namespace SSet.LaxUnitalFunctor

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat
  ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}} {C₁ C₂ : LaxFactorizationCategory P V}
  {Φ : LaxUnitalFunctor C₁ C₂}

/-- The objects over a set, as objects of the part over the morphisms that join disjoint sets. -/
noncomputable def toUnions (C : LaxFactorizationCategory P V) (S : Finset P) :
    (C.obj S).obj ⟶ fibre (C.unions.ι ≫ C.proj) (PointFamily.single S).pt :=
  Subcomplex.lift (Subcomplex.homOfLE (C.fibre_le_unions (PointFamily.single S)))
    (range_le_fibre _ _ _ (by rw [← Category.assoc, Subcomplex.homOfLE_ι, fibre_ι_comp]))

/-- The inverse of `toUnions`. -/
noncomputable def ofUnions (C : LaxFactorizationCategory P V) (S : Finset P) :
    (fibre (C.unions.ι ≫ C.proj) (PointFamily.single S).pt : SSet.{u}) ⟶ (C.obj S).obj :=
  Subcomplex.lift ((fibre (C.unions.ι ≫ C.proj) (PointFamily.single S).pt).ι ≫ C.unions.ι)
    (range_le_fibre _ _ _ (by rw [Category.assoc, fibre_ι_comp]))

theorem toUnions_ofUnions (C : LaxFactorizationCategory P V) (S : Finset P) :
    toUnions C S ≫ ofUnions C S = 𝟙 _ :=
  (cancel_mono (fibre C.proj (PointFamily.single S).pt).ι).1 rfl

theorem ofUnions_toUnions (C : LaxFactorizationCategory P V) (S : Finset P) :
    ofUnions C S ≫ toUnions C S = 𝟙 _ :=
  (cancel_mono (fibre (C.unions.ι ≫ C.proj) (PointFamily.single S).pt).ι).1 rfl

/-- An adjunction over the families gives one for every set. -/
theorem nonempty_adjunction_unionsApp {R : (C₂.unions : SSet.{u}) ⟶ C₁.unions}
    (hR : R ≫ C₁.unions.ι ≫ C₁.proj = C₂.unions.ι ≫ C₂.proj)
    (h : IsRelativeLeftAdjoint (C := ⟨C₁.unions, inferInstance⟩) (D := ⟨C₂.unions, inferInstance⟩)
      (C₁.unions.ι ≫ C₁.proj) (C₂.unions.ι ≫ C₂.proj) (ObjectProperty.homMk R)
      (ObjectProperty.homMk Φ.toFactorizationFunctor.toMap)) (S : Finset P) :
    Nonempty (InfinityCat.Adjunction (Φ.app S) (unionsApp R hR S)) := by
  have h₁ : InnerFibration (C₁.unions.ι ≫ C₁.proj) := innerFibration_of_quasicategory_nerve _
  have h₂ : InnerFibration (C₂.unions.ι ≫ C₂.proj) := innerFibration_of_quasicategory_nerve _
  have q₁ : Quasicategory (fibre (C₁.unions.ι ≫ C₁.proj) (PointFamily.single S).pt : SSet.{u}) :=
    inferInstance
  have q₂ : Quasicategory (fibre (C₂.unions.ι ≫ C₂.proj) (PointFamily.single S).pt : SSet.{u}) :=
    inferInstance
  obtain ⟨a⟩ := h.nonempty_adjunction_fibre (PointFamily.single S).pt
  let a₁ := Adjunction.ofIso (C := C₁.obj S) (D := ⟨_, q₁⟩) (ObjectProperty.homMk (toUnions C₁ S))
    (ObjectProperty.homMk (ofUnions C₁ S)) (toUnions_ofUnions C₁ S) (ofUnions_toUnions C₁ S)
  let a₂ := Adjunction.ofIso (C := ⟨_, q₂⟩) (D := C₂.obj S) (ObjectProperty.homMk (ofUnions C₂ S))
    (ObjectProperty.homMk (toUnions C₂ S)) (ofUnions_toUnions C₂ S) (toUnions_ofUnions C₂ S)
  obtain ⟨b⟩ := a₁.nonempty_comp a
  exact b.nonempty_comp a₂

/-- **A factorization right adjoint is right adjoint for every set.** -/
theorem exists_adjunction (h : Φ.HasFactorizationRightAdjoint) :
    ∃ Ψ : FactorizationFunctor C₂ C₁,
      ∀ S, Nonempty (InfinityCat.Adjunction (Φ.app S) (Ψ.app S)) :=
  let ⟨Ψ, h⟩ := h
  ⟨Ψ, nonempty_adjunction_unionsApp Ψ.toMap_proj h⟩

/-- The identity has a factorization right adjoint. -/
theorem hasFactorizationRightAdjoint_id (C : LaxFactorizationCategory P V) :
    (LaxUnitalFunctor.id C).HasFactorizationRightAdjoint :=
  ⟨.id C, RelativeLeftAdjointSanity.isRelativeLeftAdjoint_id _⟩

/-- An edge of a nerve whose arrow is an identity, up to equality of its ends, is degenerate. -/
theorem edge_eq_of_homEquiv_eq {D : Type*} [Category* D] {x y s : (nerve D) _⦋0⦌} (f : Edge x y)
    (hx : x = s) (hy : y = s)
    (hf : nerve.homEquiv f = eqToHom (congrArg nerveEquiv (hx.trans hy.symm))) :
    f.edge = (nerve D).σ 0 s := by
  subst hx hy
  rw [show f = Edge.id _ from nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id _).symm)]
  rfl

variable (Φ) in
/-- **A lax unital functor `Φ` has a morphism from the unit to the image of the unit**, which is an
equivalence when `Φ` is strictly unital. -/
theorem exists_edge_unit {S : Finset P} {x : (C₁.obj S).obj _⦋0⦌} (hx : C₁.IsUnitObject x) :
    ∃ y, C₂.IsUnitObject y ∧ ∃ e : Edge y ((Φ.app S).hom.app _ x),
      Φ.IsStrictlyUnital → (C₂.obj S).obj.IsInvertibleEdge e.edge := by
  obtain ⟨F, z, ⟨m, ⟨-, hmc⟩, hm₀, hm₁⟩, rfl⟩ := hx
  obtain ⟨G, hG⟩ := C₂.exists_transport (PointFamily.create S)
  let z' := (fibreMap Φ.toMap Φ.toMap_proj (PointFamily.nil P).pt).app _ z
  refine ⟨G.app _ z', ⟨G, z', hG, rfl⟩, ?_⟩
  obtain ⟨n, ⟨-, hnc⟩, hn₀, hn₁⟩ := _root_.id hG
  let e : Edge z'.1 (Φ.toMap.app _ (F.app _ z).1) := (MapEdge.component m hm₀ hm₁ z).map Φ.toMap
  let c : Edge z'.1 (G.app _ z').1 := MapEdge.component n hn₀ hn₁ z'
  have hc : IsCoCartesianEdge C₂.proj c.edge := hnc z'
  have hs {A : PointFamily P} (y : (fibre C₂.proj A.pt : SSet.{u}) _⦋0⦌) :
      C₂.proj.app _ y.1 = A.pt := congr_arg (fun φ => φ.app _ y) (fibre_ι_comp C₂.proj A.pt)
  have h₀ := hs (G.app _ z')
  have h₁ := hs ((Φ.app S).hom.app _ (F.app _ z))
  obtain ⟨r, hr, ⟨s⟩⟩ := hc.exists_comp_eq e (eqToHom (congrArg nerveEquiv (h₀.trans h₁.symm)))
    (by
      have hnil : ∀ {A B : PointFamily P}, A = PointFamily.nil P → ∀ f g : A ⟶ B, f = g := by
        rintro _ B rfl f g
        exact PointFamily.Hom.ext (funext fun i => Fin.elim0 i)
      exact hnil (congrArg nerveEquiv (hs z')) _ _)
  have hre := edge_eq_of_homEquiv_eq (r.map C₂.proj) h₀ h₁ hr
  refine ⟨Edge.mk ⟨r.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hre⟩ (Subtype.ext r.src_eq)
    (Subtype.ext r.tgt_eq), fun h => ?_⟩
  have hq : Quasicategory (C₂.obj S).obj := (C₂.obj S).property
  have hri : C₂.total.IsInvertibleEdge r.edge := by
    refine hc.isInvertibleEdge_of_square (e' := e) (l := Edge.id _) (h _ (hmc z)) rfl
      (h₁.trans h₀.symm) (arrowBelow_id _) hr ?_ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    exact ((TwoCells.nonempty_compStruct_iff c r e).1 ⟨s⟩).trans
      ((TwoCells.nonempty_compStruct_iff (Edge.id _) e e).1 ⟨.idComp e⟩).symm
  obtain ⟨I⟩ := hri
  obtain ⟨e', he', _, _, ⟨s'⟩, ⟨t'⟩⟩ := exists_invertible_fibre_edge (q := C₂.proj)
    (f := Edge.mk' r.edge) ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ hre
  obtain rfl : e' = ⟨r.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hre⟩ := Subtype.ext he'
  exact SSet.isInvertibleEdge_of_left_right (Edge.mk' _) s' t'

/-- A lax unital functor can have right adjoints for all sets that preserve small colimits, but no
factorization right adjoint: for sets of signs the right adjoints do not preserve products. -/
theorem exists_not_hasFactorizationRightAdjoint {P : Type} {p q : P} (h : p ≠ q) :
    ∃ (V : PresentableBase.{0, 0}) (C₁ C₂ : LaxFactorizationCategory P V)
      (Φ : LaxUnitalFunctor C₁ C₂),
      (∀ S, ∃ R : C₂.obj S ⟶ C₁.obj S, PreservesSmallColimits.{0} R.hom ∧
        Nonempty (InfinityCat.Adjunction (Φ.app S) R)) ∧ ¬ Φ.HasFactorizationRightAdjoint :=
  ⟨_, _, _, unitFunctor (signs P), fun S => ⟨_, preservesSmallColimits_unitRightAdjoint _ S,
    nonempty_adjunction_unionsApp _ (isRelativeLeftAdjoint_unitRightAdjoint _) S⟩,
    not_hasFactorizationRightAdjoint_signs h⟩

end SSet.LaxUnitalFunctor

namespace SSet.Unitalization

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial ComplementaryLemmas

/-- The constant homotopy between equal maps. -/
noncomputable def constHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (e : f = g) : Homotopy f g where
  h := fst X Δ[1] ≫ f
  h₀ := by
    change ι₀ ≫ fst X Δ[1] ≫ f = f
    first | rfl | simp
  h₁ := by
    subst e
    change ι₁ ≫ fst X Δ[1] ≫ f = f
    first | rfl | simp
  rel := by
    first
    | exact (.refl _ : Homotopy f f).rel
    | exact (.refl : Homotopy f f).rel
    | (ext n ⟨⟨x, hx⟩, _⟩; exact False.elim hx)

/-- The components of a constant homotopy are identities, so they are invertible. -/
theorem componentwiseInvertible_constHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (e : f = g) :
    (constHomotopy e).ComponentwiseInvertible := by
  subst e
  have key (y : Y _⦋0⦌) (s : (Δ[0] : SSet.{u}) _⦋1⦌) :
      (Edge.id y).edge = (SSet.yonedaEquiv.symm y).app _ s := by
    have ht : (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) = stdSimplex.objEquiv s := by
      first
      | exact SimplexCategory.isTerminalZero.hom_ext _ _
      | exact Subsingleton.elim _ _
    exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => Y.map t.op y) ht
  refine fun x => ⟨(Edge.InvStruct.invStructId (f.app _ x)).ofEq ?_⟩
  have hx : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app _ x) := by
    rw [yonedaEquiv_symm_comp]
  change _ = (SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ fst X Δ[1] ≫ f).app _
    (prodStdSimplex.nonDegenerateEquiv₁ 0).1
  rw [whiskerRight_fst_assoc, hx]
  exact key _ ((fst Δ[0] Δ[1]).app _ (prodStdSimplex.nonDegenerateEquiv₁ 0).1)

/-- A map from a simplex to a simplex is known by the images of the vertices. -/
theorem stdSimplex_hom_ext {m n : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ l : Fin (m + 1), SSet.yonedaEquiv f l = SSet.yonedaEquiv g l) : f = g :=
  SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ h)

/-- A homotopy `c` followed by the identity, as a triangle. -/
theorem triangle_right {K Y : SSet.{u}} (c : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 2 ≫ K ◁ stdSimplex.σ 1 ≫ c = c ∧
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 1 ≫ c = fst K Δ[1] ≫ ι₁ ≫ c ∧
    K ◁ stdSimplex.δ 1 ≫ K ◁ stdSimplex.σ 1 ≫ c = c := by
  have h₂ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
    stdSimplex_hom_ext (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((2 : Fin 3).succAbove r) = r)
  have h₁ : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
    stdSimplex_hom_ext (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((1 : Fin 3).succAbove r) = r)
  have h₀ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    stdSimplex_hom_ext
      (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = (1 : Fin 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [← whiskerLeft_comp_assoc, h₂, whiskerLeft_id, Category.id_comp]
  · rw [← whiskerLeft_comp_assoc, h₀]
    rfl
  · rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_id, Category.id_comp]

/-- The identity followed by a homotopy `c`, as a triangle. -/
theorem triangle_left {K Y : SSet.{u}} (c : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 2 ≫ K ◁ stdSimplex.σ 0 ≫ c = fst K Δ[1] ≫ ι₀ ≫ c ∧
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 0 ≫ c = c ∧
    K ◁ stdSimplex.δ 1 ≫ K ◁ stdSimplex.σ 0 ≫ c = c := by
  have h₂ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex_hom_ext
      (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = (0 : Fin 2))
  have h₁ : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
    stdSimplex_hom_ext (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((1 : Fin 3).succAbove r) = r)
  have h₀ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
    stdSimplex_hom_ext (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((0 : Fin 3).succAbove r) = r)
  refine ⟨?_, ?_, ?_⟩
  · rw [← whiskerLeft_comp_assoc, h₂]
    rfl
  · rw [← whiskerLeft_comp_assoc, h₀, whiskerLeft_id, Category.id_comp]
  · rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_id, Category.id_comp]

variable {V : SSet.{u}} (μ : MonoidalData V)
  (β : Homotopy (lift (snd V V) (fst V V) ≫ μ.tensor) μ.tensor) (hβ : BraidingLaws μ.associator β)

/-- **`V ⊗_V V` is `V`**, with its symmetric tensor product: over the infinity-category `V` itself
no unit has to be added. -/
noncomputable def regular :
    Unitalization ⟨μ.tensor, μ.associator, μ.invertible.1, μ.coherent.pentagon⟩
      ⟨μ.tensor, μ.associator, μ.invertible.1, μ.coherent.pentagon⟩ β μ (𝟙 V) (𝟙 V) where
  p_monoidal := ⟨constHomotopy (by simp), componentwiseInvertible_constHomotopy _⟩
  ι_monoidal := ⟨constHomotopy (by simp), componentwiseInvertible_constHomotopy _⟩
  p_unit := ⟨μ.unit, Edge.id _, ⟨.invStructId _⟩⟩
  obj := V
  action := μ.regularAction
  monoidal := ⟨μ.tensor, μ.associator, μ.invertible.1, μ.coherent.pentagon⟩
  monoidal_linear := ⟨μ.associator, μ.invertible.1⟩
  braiding := β
  braiding_laws := hβ
  baseChange := 𝟙 V
  isBalanced := ⟨constHomotopy (by simp; rfl), componentwiseInvertible_constHomotopy _⟩
  baseChange_monoidal := ⟨constHomotopy (by simp), componentwiseInvertible_constHomotopy _,
    fun {K} a b => ⟨K ◁ stdSimplex.σ 1 ≫ lift a b ▷ Δ[1] ≫ β.h,
      K ◁ stdSimplex.σ 0 ≫ lift a b ▷ Δ[1] ≫ β.h, (triangle_right _).1, (triangle_right _).2.1.trans
        (by rw [ι₁_comp_assoc, β.h₁]; rfl), (triangle_left _).1.trans
        (by rw [ι₀_comp_assoc, β.h₀]; rfl), (triangle_left _).2.1,
      (triangle_left _).2.2.trans (triangle_right _).2.2.symm⟩⟩
  universal N a G h := ⟨G, h, ⟨constHomotopy rfl, componentwiseInvertible_constHomotopy _⟩,
    fun G'' _ h => h⟩
  unitFunctor := 𝟙 V
  unitFunctor_linear := ⟨constHomotopy (by simp; rfl), componentwiseInvertible_constHomotopy _⟩
  unitFunctor_comp := ⟨constHomotopy rfl, componentwiseInvertible_constHomotopy _⟩
  unitFunctor_monoidal := ⟨constHomotopy (by simp), componentwiseInvertible_constHomotopy _⟩

/-- Its unit object is the unit of `V`. -/
theorem regular_unit : (regular μ β hβ).unit = μ.unit := rfl

end SSet.Unitalization
