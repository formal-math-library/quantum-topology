import Canon.AlgebraicTopology.CofibrationCategory.Pointed
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.QuasiIso

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

section Concrete

local instance : CategoryWithWeakEquivalences (ModuleCat.{0} ℤ) :=
  ⟨MorphismProperty.isomorphisms _⟩
local instance : CategoryWithCofibrations (ModuleCat.{0} ℤ) := ⟨⊤⟩

/-- Non-instance: when the weak equivalences are the isomorphisms, `ℤ` is not weakly contractible
in `ModuleCat ℤ`. -/
theorem not_isWeaklyContractible_int : ¬ IsWeaklyContractible (ModuleCat.of ℤ ℤ) := by
  intro h
  have hi : IsIso (0 : ModuleCat.of ℤ ℤ ⟶ 0) := h
  have e : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by
    rw [← IsIso.hom_inv_id (0 : ModuleCat.of ℤ ℤ ⟶ 0), zero_comp]
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom (1 : ℤ)) e
  simp at h1

/-- Non-instance: the identity functor is the underlying functor of no cone functor on
`ModuleCat ℤ` (weak equivalences the isomorphisms), since `ℤ` is not weakly contractible. -/
theorem not_exists_coneFunctor_cone_eq_id :
    ¬ ∃ K : ConeFunctor (ModuleCat.{0} ℤ), K.cone = 𝟭 _ := by
  rintro ⟨K, hK⟩
  have h := K.isWeaklyContractible_cone (ModuleCat.of ℤ ℤ)
  rw [hK] at h
  exact not_isWeaklyContractible_int h

/-- Instance: the constant functor at the zero object, with the zero inclusion, is a cone functor
on `ModuleCat ℤ` (weak equivalences the isomorphisms, every map a cofibration), although `ℤ` itself
is not weakly contractible. -/
theorem nonempty_coneFunctor : Nonempty (ConeFunctor (ModuleCat.{0} ℤ)) :=
  ⟨{ cone := (Functor.const (ModuleCat.{0} ℤ)).obj 0
     ι := { app := fun _ ↦ 0 }
     cofibrations_ι := fun _ ↦ MorphismProperty.top_apply _
     isWeaklyContractible_cone := fun _ ↦ by
       change IsIso (0 : (0 : ModuleCat.{0} ℤ) ⟶ 0)
       rw [show (0 : (0 : ModuleCat.{0} ℤ) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _]
       infer_instance }⟩

/-- Non-instance: the identity of `ℤ` is a cofibration but not an object of the category of cones
of `ModuleCat ℤ`, its target not being weakly contractible. -/
theorem not_exists_coneCategory_id :
    ¬ ∃ X : ConeCategory (ModuleCat.{0} ℤ), X.obj.obj = Arrow.mk (𝟙 (ModuleCat.of ℤ ℤ)) := by
  rintro ⟨X, hX⟩
  have h : IsWeaklyContractible X.obj.obj.right := X.property
  rw [hX] at h
  exact not_isWeaklyContractible_int h

end Concrete

section ConcreteMono

local instance : CategoryWithWeakEquivalences (ModuleCat.{0} ℤ) := ⟨⊤⟩
local instance : CategoryWithCofibrations (ModuleCat.{0} ℤ) :=
  ⟨MorphismProperty.monomorphisms _⟩

/-- Non-instance: in `ModuleCat ℤ` with every map a weak equivalence and the monomorphisms as
cofibrations, the endomorphism `(0, 0)` of the cone `𝟙 ℤ` is not a cofibration of `Cone(C)`, its
source component `0 : ℤ ⟶ ℤ` not being a cofibration. -/
theorem exists_not_cofibrations_coneCategory :
    ∃ (X : ConeCategory (ModuleCat.{0} ℤ)) (f : X ⟶ X),
      ¬ cofibrations (ConeCategory (ModuleCat.{0} ℤ)) f := by
  let X : ConeCategory (ModuleCat.{0} ℤ) :=
    ⟨⟨Arrow.mk (𝟙 (ModuleCat.of ℤ ℤ)), (inferInstance : Mono (𝟙 (ModuleCat.of ℤ ℤ)))⟩,
      MorphismProperty.top_apply _⟩
  refine ⟨X, ObjectProperty.homMk (ObjectProperty.homMk (Arrow.homMk 0 0 (by simp))), ?_⟩
  intro h
  have hm : Mono (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := h.1
  have e : 𝟙 (ModuleCat.of ℤ ℤ) = 0 :=
    (cancel_mono (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).1 (by simp)
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom (1 : ℤ)) e
  simp at h1

end ConcreteMono

section Pointed

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasZeroMorphisms C] [HasZeroObject C]

omit [CategoryWithCofibrations C] in
/-- Degenerate case: if the weak equivalences contain the identities, the zero object is weakly
contractible. -/
theorem isWeaklyContractible_zero [(weakEquivalences C).ContainsIdentities] :
    IsWeaklyContractible (0 : C) := by
  have h : (0 : (0 : C) ⟶ 0) = 𝟙 0 := Subsingleton.elim _ _
  unfold IsWeaklyContractible
  rw [h]
  exact MorphismProperty.id_mem _ _

/-- Every cone inclusion `i_A` of a cone functor is an object of the category of cones. -/
theorem ConeFunctor.exists_coneCategory_obj (K : ConeFunctor C) (A : C) :
    ∃ X : ConeCategory C, X.obj.obj = Arrow.mk (K.inc A) :=
  ⟨⟨⟨Arrow.mk (K.inc A), K.cofibrations_ι A⟩, K.isWeaklyContractible_cone A⟩, rfl⟩

/-- A morphism of `Cone(C)` is a cofibration iff its image in `cof C` is one. -/
theorem ConeCategory.cofibrations_iff {X Y : ConeCategory C} (f : X ⟶ Y) :
    cofibrations (ConeCategory C) f ↔ cofibrations (CofibrationArrow C) f.hom :=
  Iff.rfl

variable [CofibrationCategory C] [∀ X : C, IsCofibrant X] (K : ConeFunctor C)

/-- The quotient map `p_A : Cone(A) ⟶ ΣA` kills the cone inclusion: `p_A ∘ i_A = 0`. -/
theorem ConeFunctor.inc_toSuspension (A : C) : K.inc A ≫ K.toSuspension A = 0 :=
  pushout.condition.trans zero_comp

/-- `p` is natural: `Σa ∘ p_A = p_B ∘ Cone(a)` for every `a : A ⟶ B`. -/
theorem ConeFunctor.toSuspension_comp_suspension_map {A B : C} (a : A ⟶ B) :
    K.toSuspension A ≫ K.suspension.map a = K.cone.map a ≫ K.toSuspension B :=
  pushout.inl_desc _ _ _

/-- Universal property of `ΣA = Cone(A)/A`: a morphism `f : Cone(A) ⟶ X` with `f ∘ i_A = 0`
factors uniquely through `p_A`. -/
theorem ConeFunctor.existsUnique_toSuspension_comp {A X : C} (f : K.cone.obj A ⟶ X)
    (hf : K.inc A ≫ f = 0) : ∃! g : K.suspension.obj A ⟶ X, K.toSuspension A ≫ g = f := by
  refine ⟨pushout.desc f 0 (by rw [hf, zero_comp]), pushout.inl_desc _ _ _, fun g hg ↦ ?_⟩
  apply pushout.hom_ext
  · rw [pushout.inl_desc]
    exact hg
  · exact Subsingleton.elim _ _

/-- The suspension on `Ho(C)` strictly commutes with the localization: `γ ⋙ Σ = Σ ⋙ γ`. -/
theorem ConeFunctor.Q_comp_hoSuspension (hK : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    weakEquivalences C f → weakEquivalences C (K.suspension.map f)) :
    (weakEquivalences C).Q ⋙ K.hoSuspension hK = K.suspension ⋙ (weakEquivalences C).Q :=
  Localization.Construction.fac _ _

/-- Counit: collapsing the first wedge summand of `κ_A` gives the identity of `ΣA` in `Ho(C)`. -/
theorem ConeFunctor.collapse_comp_desc_zero_id [HasBinaryCoproducts C] (A : C)
    (hA : weakEquivalences C (K.doubleConeToSuspension A)) :
    K.collapse A hA ≫ (weakEquivalences C).Q.map (coprod.desc 0 (𝟙 _)) = 𝟙 _ := by
  have h : K.doubleConeToWedge A ≫ coprod.desc 0 (𝟙 _) = K.doubleConeToSuspension A := by
    apply pushout.hom_ext
    · rw [ConeFunctor.doubleConeToWedge, ConeFunctor.doubleConeToSuspension,
        pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc, coprod.inl_desc, comp_zero]
    · rw [ConeFunctor.doubleConeToWedge, ConeFunctor.doubleConeToSuspension,
        pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc, coprod.inr_desc,
        Category.comp_id]
  rw [ConeFunctor.collapse, Category.assoc, ← Functor.map_comp, h,
    Localization.isoOfHom_inv_hom_id]

/-- Naturality: `(Σa ∨ Σa) ∘ κ_A = κ_B ∘ Σa` in `Ho(C)` for every `a : A ⟶ B`. -/
theorem ConeFunctor.collapse_naturality [HasBinaryCoproducts C] {A B : C} (a : A ⟶ B)
    (hA : weakEquivalences C (K.doubleConeToSuspension A))
    (hB : weakEquivalences C (K.doubleConeToSuspension B)) :
    K.collapse A hA ≫
        (weakEquivalences C).Q.map (coprod.map (K.suspension.map a) (K.suspension.map a)) =
      (weakEquivalences C).Q.map (K.suspension.map a) ≫ K.collapse B hB := by
  have hn : K.inc A ≫ K.cone.map a = a ≫ K.inc B := (K.ι.naturality a).symm
  have hS := K.toSuspension_comp_suspension_map a
  have d₁ (X : C) : pushout.inl (K.inc X) (K.inc X) ≫ K.doubleConeToSuspension X = 0 :=
    pushout.inl_desc _ _ _
  have d₂ (X : C) :
      pushout.inr (K.inc X) (K.inc X) ≫ K.doubleConeToSuspension X = K.toSuspension X :=
    pushout.inr_desc _ _ _
  have w₁ (X : C) : pushout.inl (K.inc X) (K.inc X) ≫ K.doubleConeToWedge X =
      K.toSuspension X ≫ coprod.inl :=
    pushout.inl_desc _ _ _
  have w₂ (X : C) : pushout.inr (K.inc X) (K.inc X) ≫ K.doubleConeToWedge X =
      K.toSuspension X ≫ coprod.inr :=
    pushout.inr_desc _ _ _
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : pushout (K.inc A) (K.inc A) ⟶ pushout (K.inc B) (K.inc B),
      pushout.inl (K.inc A) (K.inc A) ≫ m = K.cone.map a ≫ pushout.inl (K.inc B) (K.inc B) ∧
        pushout.inr (K.inc A) (K.inc A) ≫ m = K.cone.map a ≫ pushout.inr (K.inc B) (K.inc B) :=
    ⟨pushout.desc (K.cone.map a ≫ pushout.inl (K.inc B) (K.inc B))
      (K.cone.map a ≫ pushout.inr (K.inc B) (K.inc B)) (by
        rw [← Category.assoc, ← Category.assoc, hn, Category.assoc, Category.assoc,
          pushout.condition]), pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
  have h₁ : K.doubleConeToSuspension A ≫ K.suspension.map a =
      m ≫ K.doubleConeToSuspension B := by
    apply pushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, d₁, hm₁, zero_comp, Category.assoc, d₁,
        comp_zero]
    · rw [← Category.assoc, ← Category.assoc, d₂, hm₂, Category.assoc, d₂, hS]
  have h₂ : K.doubleConeToWedge A ≫ coprod.map (K.suspension.map a) (K.suspension.map a) =
      m ≫ K.doubleConeToWedge B := by
    apply pushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, w₁, hm₁, Category.assoc, Category.assoc,
        coprod.inl_map, w₁, reassoc_of% hS]
    · rw [← Category.assoc, ← Category.assoc, w₂, hm₂, Category.assoc, Category.assoc,
        coprod.inr_map, w₂, reassoc_of% hS]
  rw [ConeFunctor.collapse, ConeFunctor.collapse, Category.assoc, ← Functor.map_comp, h₂,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Localization.isoOfHom_hom,
    Localization.isoOfHom_hom, ← Functor.map_comp, ← Functor.map_comp, h₁]

variable {A B : C} (i : A ⟶ B) [Cofibration i]

omit [Cofibration i] in
/-- On the cone, `p ∪ 0 : C(i) ⟶ ΣA` is the quotient map `p_A`; on `B` it is zero. -/
theorem ConeFunctor.inl_mappingConeToSuspension :
    pushout.inl (K.inc A) i ≫ K.mappingConeToSuspension i = K.toSuspension A ∧
      pushout.inr (K.inc A) i ≫ K.mappingConeToSuspension i = 0 :=
  ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- `δ(i)` is the unique morphism `g` of `Ho(C)` with `g ∘ γ(0 ∪ q) = γ(p ∪ 0)`. -/
theorem ConeFunctor.comp_connectingMap_iff (hi : weakEquivalences C (K.mappingConeToQuotient i))
    (g : (weakEquivalences C).Q.obj (pushout i (0 : A ⟶ 0)) ⟶
      (weakEquivalences C).Q.obj (K.suspension.obj A)) :
    (weakEquivalences C).Q.map (K.mappingConeToQuotient i) ≫ g =
        (weakEquivalences C).Q.map (K.mappingConeToSuspension i) ↔ g = K.connectingMap i hi := by
  rw [ConeFunctor.connectingMap, Iso.eq_inv_comp, Localization.isoOfHom_hom]

/-- The composite `B ⟶ B/A ⟶ ΣA` of `γ(q)` and `δ(i)` is `γ` of the zero morphism. -/
theorem ConeFunctor.inl_comp_connectingMap
    (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    (weakEquivalences C).Q.map (pushout.inl i (0 : A ⟶ 0)) ≫ K.connectingMap i hi =
      (weakEquivalences C).Q.map 0 := by
  have h : pushout.inr (K.inc A) i ≫ K.mappingConeToQuotient i = pushout.inl i (0 : A ⟶ 0) :=
    pushout.inr_desc _ _ _
  rw [← h, Functor.map_comp, ConeFunctor.connectingMap, Category.assoc,
    Localization.isoOfHom_hom_inv_id_assoc, ← Functor.map_comp,
    (K.inl_mappingConeToSuspension i).2]

/-- Degenerate case `i = i_A`: `δ(i_A) = (Id + 0) ∘ κ_A`, the involution `m_A` of Prop. 1.18
(`−1` in the co-group `[ΣA, −]`, since `(Id + Id) ∘ κ_A = 0`), not the identity of `ΣA`. -/
theorem ConeFunctor.connectingMap_inc_eq_involution [HasBinaryCoproducts C] (A : C)
    (h : weakEquivalences C (K.doubleConeToSuspension A)) :
    K.connectingMap (K.inc A) h =
      K.collapse A h ≫ (weakEquivalences C).Q.map (coprod.desc (𝟙 _) 0) := by
  have e : K.doubleConeToWedge A ≫ coprod.desc (𝟙 _) 0 = K.mappingConeToSuspension (K.inc A) := by
    apply pushout.hom_ext
    · rw [ConeFunctor.doubleConeToWedge, ConeFunctor.mappingConeToSuspension,
        pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc, coprod.inl_desc,
        Category.comp_id]
    · rw [ConeFunctor.doubleConeToWedge, ConeFunctor.mappingConeToSuspension,
        pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc, coprod.inr_desc, comp_zero]
  rw [ConeFunctor.collapse, Category.assoc, ← Functor.map_comp, e]
  rfl

/-- In the elementary triangle, `γ(q) ∘ γ(i) = γ(0)`. -/
theorem ConeFunctor.cofiberSequence_map'_comp_zero
    (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    (K.cofiberSequence i hi).map' 0 1 ≫ (K.cofiberSequence i hi).map' 1 2 =
      (weakEquivalences C).Q.map (0 : A ⟶ pushout i (0 : A ⟶ 0)) := by
  have h : (weakEquivalences C).Q.map i ≫ (weakEquivalences C).Q.map (pushout.inl i (0 : A ⟶ 0)) =
      (weakEquivalences C).Q.map 0 := by
    rw [← Functor.map_comp, pushout.condition, zero_comp]
  dsimp [ConeFunctor.cofiberSequence]
  exact h

/-- In the elementary triangle, `δ(i) ∘ γ(q) = γ(0)`. -/
theorem ConeFunctor.cofiberSequence_map'_comp_one
    (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    (K.cofiberSequence i hi).map' 1 2 ≫ (K.cofiberSequence i hi).map' 2 3 =
      (weakEquivalences C).Q.map (0 : B ⟶ K.suspension.obj A) := by
  dsimp [ConeFunctor.cofiberSequence]
  exact K.inl_comp_connectingMap i hi

/-- The third morphism of the elementary triangle, precomposed with `γ(0 ∪ q)`, is `γ(p ∪ 0)`:
it is the connecting morphism and not, say, zero. -/
theorem ConeFunctor.comp_cofiberSequence_map'_two
    (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    (weakEquivalences C).Q.map (K.mappingConeToQuotient i) ≫ (K.cofiberSequence i hi).map' 2 3 =
      (weakEquivalences C).Q.map (K.mappingConeToSuspension i) := by
  dsimp [ConeFunctor.cofiberSequence]
  exact (K.comp_connectingMap_iff i hi _).2 rfl

end Pointed

namespace PointedWitness

/-- Cochain complexes of abelian groups (`ℤ`-modules), `ℤ`-graded. -/
abbrev Cx : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The cone functor `K ↦ mappingCone (𝟙 K)` on cochain complexes. -/
noncomputable def coneFunctor : Cx ⥤ Cx where
  obj K := CochainComplex.mappingCone (𝟙 K)
  map {K L} f := CochainComplex.mappingCone.map (𝟙 K) (𝟙 L) f f (by simp)
  map_id K := CochainComplex.mappingCone.map_id _
  map_comp f g := CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The cone inclusion `i_K = inr : K ⟶ mappingCone (𝟙 K)`. -/
noncomputable def coneInclusion : 𝟭 Cx ⟶ coneFunctor where
  app K := CochainComplex.mappingCone.inr (𝟙 K)
  naturality {K L} f := by
    dsimp [coneFunctor, CochainComplex.mappingCone.map]
    rw [CochainComplex.mappingCone.inr_desc]

/-- The mapping cone of an identity is homotopy equivalent to the zero complex. -/
noncomputable def coneHomotopyEquivZero (K : Cx) :
    HomotopyEquiv (CochainComplex.mappingCone (𝟙 K)) 0 where
  hom := 0
  inv := 0
  homotopyHomInvId :=
    (Homotopy.ofEq (by simp)).trans (CochainComplex.mappingCone.homotopyToZeroOfId K).symm
  homotopyInvHomId := Homotopy.ofEq (Subsingleton.elim _ _)

end PointedWitness

section Witness

open PointedWitness

/-- The weak equivalences of `Cx`: the quasi-isomorphisms (local to this section). -/
local instance cxWeakEquivalences : CategoryWithWeakEquivalences Cx :=
  ⟨HomologicalComplex.quasiIso _ _⟩

/-- The cofibrations of `Cx`: the monomorphisms, i.e. degreewise injections (local to this
section). -/
local instance cxCofibrations : CategoryWithCofibrations Cx :=
  ⟨MorphismProperty.monomorphisms _⟩

/-- Inhabitant of `ConeFunctor`: cochain complexes of abelian groups, with the
quasi-isomorphisms as weak equivalences and the monomorphisms as cofibrations; the cone is
`Cone(K) = mappingCone (𝟙 K)` (`Cone(K)ⁿ = Kⁿ⁺¹ ⊕ Kⁿ`, not zero when `K` is not) and `i_K` the
inclusion of `K`, a degreewise split mono; the cone is contractible, hence weakly contractible.
Catalogue: ht-def-cone-functor. -/
noncomputable def chainComplexConeFunctor_prepWitness : ConeFunctor Cx where
  cone := coneFunctor
  ι := coneInclusion
  cofibrations_ι K := by
    change Mono (CochainComplex.mappingCone.inr (𝟙 K))
    refine HomologicalComplex.mono_of_mono_f _ fun p ↦ ?_
    have h := CochainComplex.mappingCone.inr_f_snd_v (𝟙 K) p
    exact mono_of_mono_fac h
  isWeaklyContractible_cone K := by
    change QuasiIso (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0)
    rw [show (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0) = (coneHomotopyEquivZero K).hom from
      Subsingleton.elim _ _]
    infer_instance

end Witness

end HomotopicalAlgebra

