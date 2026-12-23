import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.TensorCat.Component
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic.ZeroModel
import Canon.CategoryTheory.Monoidal.Fusion.RepFiniteGroup
import Canon.Lemmas.Bimod.DualizableFinite
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.RepParity
import Canon.RT.Witnesses.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Tannaka

universe w v u v' u'

namespace CategoryTheory

open MonoidalCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- With the single unit summand `𝟙` (the fusion case), the component `C_{𝟙𝟙}` is all of `C`. -/
theorem componentSubcategory_id_id (X : C) : TensorCat.componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) X := by
  exact ⟨id_whiskerRight _ _, whiskerLeft_id _ _⟩

/-- An object of `C_{pq}` and of `C_{p'q'}` with `q q' = 0` (orthogonal right summands) is zero. -/
theorem isZero_of_componentSubcategory_right [Preadditive C] [MonoidalPreadditive C]
    {p q p' q' : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : TensorCat.componentSubcategory p q X)
    (h' : TensorCat.componentSubcategory p' q' X) (hq : q ≫ q' = 0) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 X = ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) ≫ ((ρ_ X).inv ≫ X ◁ q' ≫ (ρ_ X).hom) := by
        rw [((TensorCat.componentSubcategory_iff_unitor X).1 h).2,
          ((TensorCat.componentSubcategory_iff_unitor X).1 h').2, Category.comp_id]
    _ = 0 := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, hq,
          MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- An object of `C_{pq}` and of `C_{p'q'}` with `p p' = 0` (orthogonal left summands) is zero. -/
theorem isZero_of_componentSubcategory_left [Preadditive C] [MonoidalPreadditive C]
    {p q p' q' : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : TensorCat.componentSubcategory p q X)
    (h' : TensorCat.componentSubcategory p' q' X) (hp : p ≫ p' = 0) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 X = ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ ((λ_ X).inv ≫ p' ▷ X ≫ (λ_ X).hom) := by
        rw [((TensorCat.componentSubcategory_iff_unitor X).1 h).1,
          ((TensorCat.componentSubcategory_iff_unitor X).1 h').1, Category.comp_id]
    _ = 0 := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hp,
          MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

/-- The zero category (every object zero) is not indecomposable. -/
theorem not_isIndecomposable_of_forall_isZero (h : ∀ X : C, IsZero X) : ¬ IsIndecomposable C :=
  fun hI => hI.1.elim fun X hX => hX (h X)

/-- A product `C₁ × C₂` of two monoidal categories with nonzero objects is decomposable. -/
theorem not_isIndecomposable_prod {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂] (X₁ : C₁) (X₂ : C₂) (h₁ : ¬ IsZero X₁)
    (h₂ : ¬ IsZero X₂) : ¬ IsIndecomposable (C₁ × C₂) := by
  intro hI
  rcases hI.2 C₁ C₂ ⟨{ toEquivalence := Equivalence.refl, isMonoidal := inferInstance }⟩ with
    h | h
  · exact h₁ (h X₁)
  · exact h₂ (h X₂)

/-- For a multi-fusion `C`, indecomposability gives the condition: `C` is nonzero and no
`k`-linear monoidal equivalence `C ≌ C₁ × C₂` with `C₁`, `C₂` multi-fusion has both factors nonzero
(one direction of the dictionary between the wide predicate and the print). That `C` is nonzero
is our convention, not printed by ENO. -/
theorem IsIndecomposable.forall_multifusion_prod {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsMultifusionCategory k C] (h : IsIndecomposable C) :
    (∃ X : C, ¬ IsZero X) ∧ ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] [Abelian C₁]
      [Abelian C₂] [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
      [MonoidalPreadditive C₁] [MonoidalPreadditive C₂] [MonoidalLinear k C₁]
      [MonoidalLinear k C₂] [RigidCategory C₁] [RigidCategory C₂] [IsMultifusionCategory k C₁]
      [IsMultifusionCategory k C₂] (e : MonoidalEquivalence C (C₁ × C₂)),
      e.toEquivalence.functor.Linear k → (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X :=
  ⟨h.1, fun C₁ C₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e _ => h.2 C₁ C₂ ⟨e⟩⟩

/-- With absolutely simple unit, `𝟙 ∈ End(𝟙)` is a primitive idempotent. -/
theorem MultiBasicSanity.id_primitive [Preadditive C] [Linear k C] [IsAbsolutelySimple k (𝟙_ C)] :
    𝟙 (𝟙_ C) ≠ 0 ∧ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e →
      𝟙 (𝟙_ C) ≫ e = 𝟙 (𝟙_ C) ∨ 𝟙 (𝟙_ C) ≫ e = 0 := by
  refine ⟨id_nonzero _, Category.comp_id _, fun e he => ?_⟩
  have : Nontrivial (End (𝟙_ C)) := ⟨⟨𝟙 _, 0, id_nonzero _⟩⟩
  obtain ⟨c, rfl⟩ := IsAbsolutelySimple.surjective_algebraMap (k := k) e
  have hc : c * c = c := (algebraMap k (End (𝟙_ C))).injective (by
    rw [map_mul]
    exact he)
  rw [Category.id_comp]
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp hc) with rfl | rfl
  · exact Or.inr (map_zero _)
  · exact Or.inl (map_one (algebraMap k (End (𝟙_ C))))

section Dimension

variable [Preadditive C] [Linear k C]

/-- On a nonzero idempotent `p`, the scalar of `c • p` at the summand `𝟙_p` is `c`. -/
theorem unitComponentScalar_smul {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) (hp0 : p ≠ 0) (c : k) :
    unitComponentScalar k p (c • p) = c := by
  have key : ∀ d : k, p ≫ (c • p) = d • p → d = c := fun d hd => by
    rw [Linear.comp_smul, hp] at hd
    by_contra hne
    apply hp0
    have h0 : (d - c) • p = 0 := by rw [sub_smul, ← hd, sub_self]
    rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) p, h0, smul_zero]
  have hu : ∃! d : k, p ≫ (c • p) = d • p := ⟨c, by rw [Linear.comp_smul, hp], key⟩
  rw [unitComponentScalar, dif_pos hu]
  exact key _ hu.exists.choose_spec

/-- With absolutely simple unit, the scalar at the summand `𝟙` is the scalar of `End(𝟙) = k`. -/
theorem unitComponentScalar_id [IsAbsolutelySimple k (𝟙_ C)] (t : 𝟙_ C ⟶ 𝟙_ C) :
    unitComponentScalar k (𝟙 (𝟙_ C)) t = IsAbsolutelySimple.scalar k t := by
  have ht : t = IsAbsolutelySimple.scalar k t • 𝟙 (𝟙_ C) := by
    conv_lhs => rw [← Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) t)]
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  conv_lhs => rw [ht]
  exact unitComponentScalar_smul k (Category.comp_id _) (id_nonzero _) _

/-- In the fusion case (`p = q = 𝟙`) the component squared norm is Müger's squared norm. -/
theorem componentSquaredNorm_id_id [LeftRigidCategory C] [IsAbsolutelySimple k (𝟙_ C)] (x : C)
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) :
    componentSquaredNorm k (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) x h = squaredNorm k x h := by
  simp only [componentSquaredNorm, squaredNorm, unitComponentScalar_id]

/-- In the fusion case (`p = q = 𝟙`, primitive) the squared norm of a component is Müger's. -/
theorem componentSquaredNormOfPrimitive_id_id [LeftRigidCategory C] [IsAbsolutelySimple k (𝟙_ C)]
    (x : C) (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) :
    componentSquaredNormOfPrimitive k (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (MultiBasicSanity.id_primitive k)
      (MultiBasicSanity.id_primitive k) x (componentSubcategory_id_id x) h = squaredNorm k x h :=
  componentSquaredNorm_id_id k x h

open Classical in
/-- In the fusion case `dim C_{𝟙𝟙} = Σ_{V simple} |V|²`, the global dimension of `C`. -/
theorem componentGlobalDim_id_id [LeftRigidCategory C] [IsAbsolutelySimple k (𝟙_ C)] :
    componentGlobalDim k (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = ∑ᶠ V : SimpleClass C,
      if h : Nonempty ((ᘁ(ᘁV.1.out)) ≅ V.1.out) then squaredNorm k V.1.out h else 0 := by
  rw [componentGlobalDim]
  refine finsum_congr fun V => ?_
  rw [finsum_eq_if, if_pos (componentSubcategory_id_id _)]
  split_ifs with h
  · exact componentSquaredNorm_id_id k _ h
  · rfl

open Classical in
/-- In the fusion case (`p = q = 𝟙`, primitive) `dim C_{𝟙𝟙} = Σ_{V simple} |V|²`. -/
theorem componentGlobalDimOfPrimitive_id_id [LeftRigidCategory C] [IsAbsolutelySimple k (𝟙_ C)] :
    componentGlobalDimOfPrimitive k (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (MultiBasicSanity.id_primitive k)
      (MultiBasicSanity.id_primitive k) = ∑ᶠ V : SimpleClass C,
      if h : Nonempty ((ᘁ(ᘁV.1.out)) ≅ V.1.out) then squaredNorm k V.1.out h else 0 :=
  componentGlobalDim_id_id k

open Classical in
/-- The component for the zero idempotent has no simple objects, so its dimension is `0`. -/
theorem componentGlobalDim_zero_left [MonoidalPreadditive C] [LeftRigidCategory C]
    (q : 𝟙_ C ⟶ 𝟙_ C) : componentGlobalDim k (0 : 𝟙_ C ⟶ 𝟙_ C) q = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun V => ?_
  have hV : ¬ TensorCat.componentSubcategory (0 : 𝟙_ C ⟶ 𝟙_ C) q V.1.out := fun h => by
    have := V.2
    apply id_nonzero V.1.out
    rw [← ((TensorCat.componentSubcategory_iff_unitor _).1 h).1,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  rw [finsum_eq_if, if_neg hV]

/-- Off the diagonal, the second trace is read at `q`: for `q = 0` it has no scalar, so `|V|² = 0`
whatever `p` is. -/
theorem componentSquaredNorm_zero_right [LeftRigidCategory C] (p : 𝟙_ C ⟶ 𝟙_ C) (x : C)
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) : componentSquaredNorm k p 0 x h = 0 := by
  have h0 : ∀ t : 𝟙_ C ⟶ 𝟙_ C, unitComponentScalar k (0 : 𝟙_ C ⟶ 𝟙_ C) t = 0 := fun t => by
    rw [unitComponentScalar, dif_neg]
    rintro ⟨c, -, hc⟩
    exact zero_ne_one ((hc 0 (by simp only [zero_comp, smul_zero])).trans
      (hc 1 (by simp only [zero_comp, smul_zero])).symm)
  rw [componentSquaredNorm, h0, mul_zero]

open Classical in
/-- The component `C_{p0}` for the zero right idempotent has global dimension `0`. -/
theorem componentGlobalDim_zero_right [LeftRigidCategory C] (p : 𝟙_ C ⟶ 𝟙_ C) :
    componentGlobalDim k p (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
  have hV : ∀ V : SimpleClass C, (if h : Nonempty ((ᘁ(ᘁV.1.out)) ≅ V.1.out) then
      componentSquaredNorm k p 0 V.1.out h else 0) = 0 := fun V => by
    split_ifs with h
    · exact componentSquaredNorm_zero_right k p _ h
    · rfl
  simp only [componentGlobalDim, hV, finsum_zero]

end Dimension

section Quotient

variable [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusionCategory k C] (D : Type u') [Category.{v'} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [IsMultifusionCategory k D]

variable (C) in
/-- An indecomposable multi-fusion category is a quotient of itself, via the identity. -/
theorem isQuotientCategory_refl (hC : IsIndecomposable C) : IsQuotientCategory k C C :=
  ⟨hC, hC, 𝟭 C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun Y => ⟨Y, 𝟙 Y, inferInstance⟩⟩

/-- A quotient of the zero category is zero. Vacuous: a zero C is not
indecomposable, so `hC` contradicts `h.1.1`. -/
theorem isZero_of_isQuotientCategory (hC : ∀ X : C, IsZero X) (h : IsQuotientCategory k C D)
    (Y : D) : IsZero Y := by
  obtain ⟨_, _, F, _, _, _, _, _, _, hF⟩ := h
  obtain ⟨X, f, _⟩ := hF Y
  exact IsZero.of_mono f (F.map_isZero (hC X))

/-- A quotient category is indecomposable: a decomposable `D` is a quotient of nothing. -/
theorem isIndecomposable_of_isQuotientCategory (h : IsQuotientCategory k C D) :
    IsIndecomposable D :=
  h.2.1

end Quotient

/-- A multi-fusion category over `ℚ` that is not a quotient category of itself: the zero
category (one object, every object zero), which is multi-fusion but not indecomposable. -/
theorem exists_multifusion_not_isQuotientCategory_self :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℚ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℚ C) (_ : RigidCategory C)
      (_ : IsMultifusionCategory ℚ C), ¬ IsQuotientCategory ℚ C C :=
  ⟨MultiBasicZeroModel.ZeroCat, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun h =>
      not_isIndecomposable_of_forall_isZero MultiBasicZeroModel.isZero h.1⟩

omit [MonoidalCategory C] in
/-- An essentially surjective functor is dominant. -/
theorem Functor.isDominant_of_essSurj {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.EssSurj] : F.IsDominant :=
  fun Y _ => ⟨F.objPreimage Y, (F.objObjPreimageIso Y).inv, inferInstance⟩

omit [MonoidalCategory C] in
/-- A functor out of the zero category into a category with a simple object is not dominant. -/
theorem Functor.not_isDominant_of_forall_isZero {D : Type u'} [Category.{v'} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hC : ∀ X : C, IsZero X) (Y : D) [Simple Y] : ¬ F.IsDominant := by
  intro h
  obtain ⟨X, f, _⟩ := h Y inferInstance
  exact Simple.not_isZero Y (IsZero.of_mono f (F.map_isZero (hC X)))

/-- The doubling functor `X ↦ X ⊞ X`. -/
noncomputable def doublingFunctor (D : Type u') [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] : D ⥤ D where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The doubling functor is dominant (`Y ↪ Y ⊞ Y`), though no simple object is of the form
`X ⊞ X`: dominance asks for subobjects, not for objects in the image. -/
theorem doublingFunctor_isDominant (D : Type u') [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] : (doublingFunctor D).IsDominant :=
  fun Y _ => ⟨Y, (biprod.inl : Y ⟶ Y ⊞ Y), (inferInstance : Mono (biprod.inl : Y ⟶ Y ⊞ Y))⟩

/-- Example of the source's kind: for a group `G`, forgetting the action is a tensor functor from
the finite-dimensional representations of `G` to the finite-dimensional vector spaces (the
fibre functor of `Rep(G)`; both are fusion categories when `G` is finite of order invertible in
`k`, `RepFusion.isFusionCategory`), and it is surjective: a vector space carries the trivial
action. -/
theorem Functor.isDominant_forget_fdRep (G : Type u) [Monoid G] :
    (Action.forget (FGModuleCat.{w} k) G).IsDominant :=
  fun Y _ => ⟨⟨Y, 1⟩, 𝟙 Y, (inferInstance : Mono (𝟙 Y))⟩

/-- A tensor functor between fusion categories that is not surjective. The finite-dimensional
rational representations of the group `ℤˣ = {1, -1}` of order two form a (multi-)fusion
category, and restriction along the trivial endomorphism of the group, which keeps the vector
space and lets the group act trivially, is a faithful exact tensor functor from it to itself.
The sign representation is simple and every morphism from it to a representation with trivial
action is zero, so it is a subobject of no image. -/
theorem Functor.not_isDominant_res_one [RigidCategory (FDRep ℚ ℤˣ)] :
    IsMultifusionCategory ℚ (FDRep ℚ ℤˣ) ∧
      ¬ (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* ℤˣ)).IsDominant := by
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
    norm_num⟩
  refine ⟨(RepFusion.isFusionCategory (K := ℚ) (H := ℤˣ)).toIsMultifusionCategory, fun h => ?_⟩
  have hs : Simple (TensorCat.RepParity.scalarRep ℚ (TensorCat.RepParity.charOf ℚ (-1)) ℚ) :=
    TensorCat.fdRep_simple_of_simple_forget _
      (TensorCat.fgModuleCat_simple_of_finrank_eq_one
        (V := (TensorCat.RepParity.scalarRep ℚ (TensorCat.RepParity.charOf ℚ (-1)) ℚ).V)
        (Module.finrank_self ℚ))
  obtain ⟨X, f, hf⟩ := h _ hs
  have hX : TensorCat.RepParity.parity ℚ 1
      ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* ℤˣ)).obj X) := fun v => by
    rw [TensorCat.RepParity.signChar_one, one_smul]
    exact TensorCat.RepParity.ρ_one X v
  have h0 : f = 0 := TensorCat.RepParity.hom_eq_zero_of_parity_ne (by norm_num) (by decide)
    (TensorCat.RepParity.parity_scalarRep ℚ (-1) ℚ) hX f
  subst h0
  exact TensorCat.RepParity.not_isZero_scalarRep ℚ (TensorCat.RepParity.charOf ℚ (-1)) ℚ
    (IsZero.of_mono_zero _ ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* ℤˣ)).obj X))

/-- Surjectivity is invariant under natural isomorphism of functors. -/
theorem Functor.isDominant_of_iso {A : Type u} [Category.{v} A] {D : Type u'} [Category.{v'} D]
    [HasZeroMorphisms D] {F G : A ⥤ D} (e : F ≅ G) (h : F.IsDominant) : G.IsDominant :=
  fun Y hY => by
    obtain ⟨X, f, hf⟩ := h Y hY
    exact ⟨X, f ≫ e.hom.app X, mono_comp _ _⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- In the source's setting the simple objects suffice. Every object of a multi-fusion category
is a finite direct sum of simple objects, so an additive functor `F` into a multi-fusion
category is surjective exactly when every object of the target is a subobject of some `F(X)`
(the wording of Etingof–Nikshych–Ostrik §5.7 for all objects). -/
theorem Functor.isDominant_iff_forall_exists_mono {A : Type u} [Category.{v} A]
    [Preadditive A] [HasFiniteBiproducts A] {D : Type u'} [Category.{v'} D] [Abelian D]
    [CategoryTheory.Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [RigidCategory D] [IsMultifusionCategory k D] (F : A ⥤ D) [F.Additive] :
    F.IsDominant ↔ ∀ Y : D, ∃ (X : A) (f : Y ⟶ F.obj X), Mono f := by
  refine ⟨fun h Y => ?_, fun h Y _ => h Y⟩
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k) Y
  choose X f hf using fun i => h (S i) (hS i)
  have key (i : Fin n) : biproduct.desc (fun j => f j ≫ F.map (biproduct.ι X j)) ≫
      F.map (biproduct.π X i) = biproduct.π S i ≫ f i := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, ← F.map_comp]
    by_cases hji : j = i
    · subst hji
      rw [biproduct.ι_π_self, F.map_id, Category.comp_id, biproduct.ι_π_self_assoc]
    · rw [biproduct.ι_π_ne X hji, F.map_zero, comp_zero, biproduct.ι_π_ne_assoc S hji, zero_comp]
  have hm : Mono (biproduct.desc (fun j => f j ≫ F.map (biproduct.ι X j))) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => biproduct.hom_ext _ _ fun i => ?_
    have := hf i
    rw [zero_comp, ← cancel_mono (f i), zero_comp, Category.assoc, ← key i, ← Category.assoc, hg,
      zero_comp]
  exact ⟨⨁ X, e.hom ≫ biproduct.desc (fun j => f j ≫ F.map (biproduct.ι X j)), mono_comp _ _⟩

/-- `Hom_{Z(C)}(I(𝟙), Y) ≃ Hom_C(𝟙, Y)`: `I(𝟙)` corepresents the invariants of `Y`. -/
theorem Center.induction_unit_homEquiv [(Center.forget C).IsRightAdjoint] (Y : Center C) :
    Nonempty (((Center.induction C).obj (𝟙_ C) ⟶ Y) ≃ (𝟙_ C ⟶ Y.1)) :=
  ⟨(Adjunction.ofIsRightAdjoint (Center.forget C)).homEquiv (𝟙_ C) Y⟩

/-- The universal property: some `u : V ⟶ I(V)` makes `f ↦ u ≫ f` a bijection
`Hom_{Z(C)}(I(V), Y) → Hom_C(V, Y)` for every `Y ∈ Z(C)`. -/
theorem Center.induction_universal [(Center.forget C).IsRightAdjoint] (V : C) :
    ∃ u : V ⟶ ((Center.induction C).obj V).1, ∀ Y : Center C,
      Function.Bijective fun f : (Center.induction C).obj V ⟶ Y => u ≫ f.f := by
  refine ⟨(Adjunction.ofIsRightAdjoint (Center.forget C)).unit.app V, fun Y => ?_⟩
  have h := ((Adjunction.ofIsRightAdjoint (Center.forget C)).homEquiv V Y).bijective
  rwa [show ⇑((Adjunction.ofIsRightAdjoint (Center.forget C)).homEquiv V Y) =
      fun f => (Adjunction.ofIsRightAdjoint (Center.forget C)).unit.app V ≫
        (Center.forget C).map f from
    funext fun f => Adjunction.homEquiv_unit _ _ _ _] at h

section Fiber

variable {k} [Preadditive C] [Linear k C] {R : Type w} [Ring R] [Algebra k R]
  [FiniteDimensional k R] [IsSemisimpleRing R]

/-- The underlying vector-space functor of a fiber functor is faithful. -/
theorem BimodFiberFunctor.faithful_forget (F : BimodFiberFunctor k C R) :
    (F.toFunctor ⋙ Bimod.forget _).Faithful :=
  ⟨fun h => F.toFunctor.map_injective (Bimod.Hom.ext h)⟩

/-- A fiber functor sends `𝟙` to the regular bimodule: `F(𝟙) ≅ R` as vector spaces. -/
theorem BimodFiberFunctor.nonempty_unit_iso (F : BimodFiberFunctor k C R) :
    Nonempty ((F.toFunctor ⋙ Bimod.forget _).obj (𝟙_ C) ≅ ModuleCat.of k R) :=
  ⟨(Bimod.forget _).mapIso (Functor.Monoidal.εIso F.toFunctor).symm⟩

/-- A fiber functor sends `𝟙` to the regular bimodule, as bimodules: the unit object of
`R-bimod` is `R` with both actions the multiplication. -/
theorem BimodFiberFunctor.nonempty_unit_iso_bimod (F : BimodFiberFunctor k C R) :
    Nonempty (F.toFunctor.obj (𝟙_ C) ≅ 𝟙_ (AlgCat.Bimodules k R)) ∧
      (𝟙_ (AlgCat.Bimodules k R)).X = ModuleCat.of k R ∧
      (𝟙_ (AlgCat.Bimodules k R)).actLeft = ModuleCat.ofHom (LinearMap.mul' k R) ∧
      (𝟙_ (AlgCat.Bimodules k R)).actRight = ModuleCat.ofHom (LinearMap.mul' k R) :=
  ⟨⟨(Functor.Monoidal.εIso F.toFunctor).symm⟩, rfl, rfl, rfl⟩

/-- `A = End_k(F)` acts on every fiber: evaluation at `X` is a `k`-algebra map. -/
theorem BimodFiberFunctor.nonempty_evalAlgHom (F : BimodFiberFunctor k C R) (X : C) :
    Nonempty (F.EndAlgebra →ₐ[k] End ((F.toFunctor ⋙ Bimod.forget _).obj X)) :=
  ⟨{ toFun := fun a => a.app X
     map_one' := rfl
     map_mul' := fun _ _ => rfl
     map_zero' := rfl
     map_add' := fun _ _ => rfl
     commutes' := fun _ => rfl }⟩

/-- For `R ≠ 0`, `A = End_k(F)` is not the zero algebra: `1 ≠ 0` already at `F(𝟙) ≅ R`. -/
theorem BimodFiberFunctor.nontrivial_endAlgebra [Nontrivial R] (F : BimodFiberFunctor k C R) :
    Nontrivial F.EndAlgebra := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  obtain ⟨e⟩ := F.nonempty_unit_iso
  have h1 : 𝟙 ((F.toFunctor ⋙ Bimod.forget _).obj (𝟙_ C)) = 0 :=
    congr_arg (fun a : F.EndAlgebra => a.app (𝟙_ C)) h
  exact not_subsingleton R
    (ModuleCat.isZero_iff_subsingleton.mp (((IsZero.iff_id_eq_zero _).mpr h1).of_iso e.symm))

/-- There is no fiber functor to bimodules over the zero algebra `R = 0` unless `𝟙` is zero: it
would send `𝟙` to `0` and be faithful. -/
theorem BimodFiberFunctor.isEmpty_punit (h : ¬ IsZero (𝟙_ C)) :
    IsEmpty (BimodFiberFunctor k C PUnit.{w + 1}) := by
  refine ⟨fun F => h ?_⟩
  have := F.faithful_forget
  obtain ⟨e⟩ := F.nonempty_unit_iso
  have hz : IsZero ((F.toFunctor ⋙ Bimod.forget _).obj (𝟙_ C)) :=
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{w + 1})).of_iso e
  rw [IsZero.iff_id_eq_zero]
  exact (F.toFunctor ⋙ Bimod.forget _).map_injective (hz.eq_of_src _ _)

/-- An object whose fiber is the zero vector space is zero: a fiber functor is faithful. -/
theorem BimodFiberFunctor.isZero_of_isZero_fiber (F : BimodFiberFunctor k C R) {X : C}
    (h : IsZero ((F.toFunctor ⋙ Bimod.forget _).obj X)) : IsZero X := by
  have := F.faithful_forget
  rw [IsZero.iff_id_eq_zero]
  exact (F.toFunctor ⋙ Bimod.forget _).map_injective (h.eq_of_src _ _)

/-- The fiber of a fiber functor at an object with a dual is finite-dimensional: the image is a
bimodule with a dual over the finite-dimensional algebra `R`. -/
theorem BimodFiberFunctor.finite_fiber_of_exactPairing (F : BimodFiberFunctor k C R) (X Y : C)
    [ExactPairing X Y] : Module.Finite k ((F.toFunctor ⋙ Bimod.forget _).obj X) := by
  let := Functor.Monoidal.mapExactPairing F.toFunctor X Y
  have : Module.Finite k
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R)).X :=
    inferInstanceAs (Module.Finite k R)
  exact Bimod.finite_of_exactPairing (F.toFunctor.obj X) (F.toFunctor.obj Y)

/-- On a rigid category, so on a multi-fusion category, a fiber functor takes its values in the
finite-dimensional `R`-bimodules: the source's `R`-bimod comes back. -/
theorem BimodFiberFunctor.finite_fiber [RigidCategory C] (F : BimodFiberFunctor k C R) (X : C) :
    Module.Finite k ((F.toFunctor ⋙ Bimod.forget _).obj X) :=
  F.finite_fiber_of_exactPairing X Xᘁ

/-- If `C` has a fiber functor to the bimodules over `k` itself (the vector spaces), every
idempotent endomorphism of the unit object is `0` or the identity: the unit object does not
split. The fiber of the unit is a line, whose idempotent endomorphisms are `0` and `1`. -/
theorem BimodFiberFunctor.idempotent_unit (F : BimodFiberFunctor k C k) (e : 𝟙_ C ⟶ 𝟙_ C)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 _ := by
  have := F.faithful_forget
  obtain ⟨i⟩ := F.nonempty_unit_iso
  set G := F.toFunctor ⋙ Bimod.forget _ with hG
  let φ : ModuleCat.of k k ⟶ ModuleCat.of k k := i.inv ≫ G.map e ≫ i.hom
  have hφ : φ ≫ φ = φ := by
    simp only [φ, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← G.map_comp_assoc, he]
  have hc : φ.hom 1 * φ.hom 1 = φ.hom 1 := by
    have h1 := congr_arg (fun ψ : ModuleCat.of k k ⟶ ModuleCat.of k k => ψ.hom 1) hφ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    have h2 : φ.hom (φ.hom 1) = φ.hom 1 * φ.hom 1 := by
      conv_lhs => rw [← mul_one (φ.hom 1), ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [← h2]; exact h1
  have hext : ∀ ψ ψ' : ModuleCat.of k k ⟶ ModuleCat.of k k, ψ.hom 1 = ψ'.hom 1 → ψ = ψ' :=
    fun ψ ψ' h => ModuleCat.hom_ext (LinearMap.ext_ring h)
  have hback : ∀ f : 𝟙_ C ⟶ 𝟙_ C,
      i.inv ≫ G.map e ≫ i.hom = i.inv ≫ G.map f ≫ i.hom → e = f := by
    intro f h
    apply G.map_injective
    have := congr_arg (fun ψ => i.hom ≫ ψ ≫ i.inv) h
    simpa using this
  have hc' : φ.hom 1 * (φ.hom 1 - 1) = 0 := by rw [mul_sub, hc, mul_one, sub_self]
  rcases mul_eq_zero.mp hc' with h0 | h1
  · refine Or.inl (hback 0 (hext _ _ ?_))
    rw [G.map_zero, zero_comp, comp_zero]
    exact h0
  · refine Or.inr (hback (𝟙 _) (hext _ _ ?_))
    rw [G.map_id, Category.id_comp, Iso.inv_hom_id]
    exact sub_eq_zero.mp h1

end Fiber

namespace BimodPrep

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] {A B : Mon C}

/-- Whiskering is additive, so it commutes with negation. -/
theorem whiskerLeft_neg (X : C) {Y Z : C} (g : Y ⟶ Z) : X ◁ (-g) = -(X ◁ g) := by
  simpa using (tensorLeft X).map_neg (f := g)

/-- Whiskering is additive, so it commutes with negation. -/
theorem neg_whiskerRight {Y Z : C} (g : Y ⟶ Z) (X : C) : (-g) ▷ X = -(g ▷ X) :=
  (tensorRight X).map_neg (f := g)

/-- The maps `M.X ⟶ N.X` intertwining both actions form an additive subgroup of
`Hom_C(M.X, N.X)`: composition and whiskering are additive. -/
def homAddSubgroup (M N : Bimod A B) : AddSubgroup (M.X ⟶ N.X) where
  carrier := {g | M.actLeft ≫ g = A.X ◁ g ≫ N.actLeft ∧ M.actRight ≫ g = g ▷ B.X ≫ N.actRight}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
    · rw [Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  add_mem' := by
    rintro f g ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩
    refine ⟨?_, ?_⟩
    · rw [Preadditive.comp_add, hf₁, hg₁, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp]
    · rw [Preadditive.comp_add, hf₂, hg₂, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp]
  neg_mem' := by
    rintro f ⟨hf₁, hf₂⟩
    refine ⟨?_, ?_⟩
    · rw [Preadditive.comp_neg, hf₁, whiskerLeft_neg, Preadditive.neg_comp]
    · rw [Preadditive.comp_neg, hf₂, neg_whiskerRight, Preadditive.neg_comp]

/-- The underlying map of a bimodule morphism intertwines both actions. -/
theorem hom_mem {M N : Bimod A B} (f : M ⟶ N) : f.hom ∈ homAddSubgroup M N :=
  ⟨f.left_act_hom, f.right_act_hom⟩

/-- A bimodule morphism from an intertwining map. -/
def ofMem (M N : Bimod A B) (g : M.X ⟶ N.X) (h : g ∈ homAddSubgroup M N) : M ⟶ N :=
  Bimod.Hom.mk g h.1 h.2

instance instZeroHom (M N : Bimod A B) : Zero (M ⟶ N) :=
  ⟨ofMem M N 0 (zero_mem _)⟩

instance instAddHom (M N : Bimod A B) : Add (M ⟶ N) :=
  ⟨fun f g => ofMem M N (f.hom + g.hom) (add_mem (hom_mem f) (hom_mem g))⟩

instance instNegHom (M N : Bimod A B) : Neg (M ⟶ N) :=
  ⟨fun f => ofMem M N (-f.hom) (neg_mem (hom_mem f))⟩

instance instSubHom (M N : Bimod A B) : Sub (M ⟶ N) :=
  ⟨fun f g => ofMem M N (f.hom - g.hom) (sub_mem (hom_mem f) (hom_mem g))⟩

instance instSMulNatHom (M N : Bimod A B) : SMul ℕ (M ⟶ N) :=
  ⟨fun n f => ofMem M N (n • f.hom) (nsmul_mem (hom_mem f) n)⟩

instance instSMulIntHom (M N : Bimod A B) : SMul ℤ (M ⟶ N) :=
  ⟨fun n f => ofMem M N (n • f.hom) (zsmul_mem (hom_mem f) n)⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- `f ↦ f.hom` is injective on bimodule morphisms. -/
theorem hom_injective (M N : Bimod A B) : Function.Injective fun f : M ⟶ N => f.hom :=
  fun f g h => Bimod.hom_ext f g h

instance instAddCommGroupHom (M N : Bimod A B) : AddCommGroup (M ⟶ N) :=
  (hom_injective M N).addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `Bimod A B` is preadditive when `C` is preadditive and monoidally preadditive. -/
instance instPreadditiveBimod : Preadditive (Bimod A B) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f f' g := Bimod.hom_ext _ _ (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Bimod.hom_ext _ _ (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- `Bimod.forget` is additive (it is `f ↦ f.hom`). -/
instance instAdditiveForget : (Bimod.forget A (B := B)).Additive where
  map_add := rfl

end Preadditive

section Linear

variable [Preadditive C] [MonoidalPreadditive C] (S : Type w) [Semiring S] [Linear S C]
  [MonoidalLinear S C] {A B : Mon C}

/-- Intertwining maps are closed under scalars: composition and whiskering are linear. -/
theorem smul_mem_homAddSubgroup {M N : Bimod A B} (r : S) {g : M.X ⟶ N.X}
    (h : g ∈ homAddSubgroup M N) : r • g ∈ homAddSubgroup M N := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Linear.comp_smul, h₁, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  · rw [Linear.comp_smul, h₂, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

instance instSMulHom (M N : Bimod A B) : SMul S (M ⟶ N) :=
  ⟨fun r f => ofMem M N (r • f.hom) (smul_mem_homAddSubgroup S r (hom_mem f))⟩

/-- `f ↦ f.hom` as an additive map. -/
def homAddMonoidHom (M N : Bimod A B) : (M ⟶ N) →+ (M.X ⟶ N.X) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModuleHom (M N : Bimod A B) : Module S (M ⟶ N) :=
  Function.Injective.module S (homAddMonoidHom M N) (hom_injective M N) fun _ _ => rfl

/-- `Bimod A B` is `S`-linear when `C` is `S`-linear and monoidally `S`-linear. -/
instance instLinearBimod : Linear S (Bimod A B) where
  homModule := instModuleHom S
  smul_comp _ _ _ r f g := Bimod.hom_ext _ _ (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Bimod.hom_ext _ _ (Linear.comp_smul _ _ _ f.hom r g.hom)

/-- `Bimod.forget` is `S`-linear (it is `f ↦ f.hom`). -/
instance instLinearForget : (Bimod.forget A (B := B)).Linear S where
  map_smul _ _ := rfl

end Linear

end BimodPrep

namespace BimodPrep

section Bimodules

variable (R : Type w) [Ring R] [Algebra k R]

noncomputable instance instPreadditiveBimodules : Preadditive (AlgCat.Bimodules k R) :=
  inferInstanceAs (Preadditive (Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj
    (AlgCat.of k R)) (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R))))

noncomputable instance instLinearBimodules : Linear k (AlgCat.Bimodules k R) :=
  inferInstanceAs (Linear k (Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj
    (AlgCat.of k R)) (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R))))

variable [FiniteDimensional k R] [IsSemisimpleRing R]

/-- The identity of `R-bimod` as a fiber functor `R-bimod ⥤ R-bimod` (ENO §2.5, p. 8: the
forgetful functor of `Rep(A)` to `R-bimod` for a weak Hopf algebra `A` with base `R`, here
`A = R`): monoidal, faithful, exact, additive and `k`-linear on underlying vector spaces. -/
noncomputable def idFiberFunctor : BimodFiberFunctor k (AlgCat.Bimodules k R) R where
  toFunctor := 𝟭 _
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ => rfl }

end Bimodules

end BimodPrep

/-- The identity fiber functor of `(ℚ × ℚ)-bimod`. `R = ℚ × ℚ` is a finite-dimensional
semisimple `ℚ`-algebra with two non-isomorphic simple modules, so `R-bimod` is a multi-fusion
(not fusion) category in the sense of ENO, with unit `𝟙 = M₁₁ ⊕ M₂₂` (p. 4), and its identity
is the tautological fiber functor of §2.5 (pp. 7–8).
Catalogue: qt-def-fiber-functor-2. -/
noncomputable def idFiberFunctorQQ_prepWitness :
    BimodFiberFunctor ℚ (AlgCat.Bimodules ℚ (ℚ × ℚ)) (ℚ × ℚ) :=
  BimodPrep.idFiberFunctor ℚ (ℚ × ℚ)

/-- The underlying functor of the witness is the identity of `(ℚ × ℚ)-bimod`.
Catalogue: qt-def-fiber-functor-2. -/
theorem idFiberFunctorQQ_prepWitness_toFunctor :
    idFiberFunctorQQ_prepWitness.toFunctor = 𝟭 _ := rfl

/-- Non-degeneracy: the endomorphism algebra of the witness is not the zero algebra (its base
`ℚ × ℚ` is nonzero, of dimension `2`). Catalogue: qt-def-fiber-functor-2. -/
theorem nontrivial_endAlgebra_idFiberFunctorQQ_prepWitness :
    Nontrivial idFiberFunctorQQ_prepWitness.EndAlgebra :=
  BimodFiberFunctor.nontrivial_endAlgebra _

/-- Multiplication by `(1, 0)` on the regular bimodule of `ℚ × ℚ`, an endomorphism of the unit
object of `(ℚ × ℚ)-bimod`. -/
noncomputable def prodRatUnitIdempotent :
    𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) ⟶ 𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) :=
  Bimod.Hom.mk (ModuleCat.ofHom (LinearMap.mulLeft ℚ ((1, 0) : ℚ × ℚ)))
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro (a : ℚ × ℚ) (b : ℚ × ℚ)
      change ((1, 0) : ℚ × ℚ) * (a * b) = a * (((1, 0) : ℚ × ℚ) * b)
      exact mul_left_comm _ _ _)
    (by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro (a : ℚ × ℚ) (b : ℚ × ℚ)
      change ((1, 0) : ℚ × ℚ) * (a * b) = (((1, 0) : ℚ × ℚ) * a) * b
      exact (mul_assoc _ _ _).symm)

/-- Multiplication by `(1, 0)` is idempotent. -/
theorem prodRatUnitIdempotent_comp :
    prodRatUnitIdempotent ≫ prodRatUnitIdempotent = prodRatUnitIdempotent := by
  apply Bimod.Hom.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (a : ℚ × ℚ)
  change ((1, 0) : ℚ × ℚ) * (((1, 0) : ℚ × ℚ) * a) = ((1, 0) : ℚ × ℚ) * a
  rw [← mul_assoc]
  norm_num

/-- Multiplication by `(1, 0)` is not zero: it fixes `(1, 0)`. -/
theorem prodRatUnitIdempotent_ne_zero : prodRatUnitIdempotent ≠ 0 := by
  intro h
  have h1 := congr_arg
    (fun f : 𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) ⟶ 𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) =>
      (f.hom.hom (1 : ℚ × ℚ) : ℚ × ℚ)) h
  change ((1, 0) : ℚ × ℚ) * 1 = 0 at h1
  simp at h1

/-- Multiplication by `(1, 0)` is not the identity: it kills `(0, 1)`. -/
theorem prodRatUnitIdempotent_ne_id : prodRatUnitIdempotent ≠ 𝟙 _ := by
  intro h
  have h1 := congr_arg
    (fun f : 𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) ⟶ 𝟙_ (AlgCat.Bimodules ℚ (ℚ × ℚ)) =>
      (f.hom.hom (1 : ℚ × ℚ) : ℚ × ℚ)) h
  change ((1, 0) : ℚ × ℚ) * 1 = 1 at h1
  simp [Prod.ext_iff] at h1

/-- The bimodules over `ℚ × ℚ`, which carry the identity fiber functor to `(ℚ × ℚ)-bimod`, have
no fiber functor to `ℚ-bimod` (the rational vector spaces): their unit object splits, as
multiplication by `(1, 0)` is an idempotent endomorphism of it other than `0` and the identity.
Catalogue: qt-def-fiber-functor-2. -/
theorem BimodFiberFunctor.isEmpty_bimodules_prod_rat :
    IsEmpty (BimodFiberFunctor ℚ (AlgCat.Bimodules ℚ (ℚ × ℚ)) ℚ) :=
  ⟨fun F => (F.idempotent_unit _ prodRatUnitIdempotent_comp).elim prodRatUnitIdempotent_ne_zero
    prodRatUnitIdempotent_ne_id⟩

section VecFiber

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The forgetful equivalence from the bimodules over `k` itself to the vector spaces: `k` is
the unit object of the vector spaces, and a bimodule over the unit object is an object and
nothing more. -/
noncomputable def bimodulesSelfEquivalence : AlgCat.Bimodules k k ≌ ModuleCat.{w} k :=
  haveI := BimodCatB.isEquivalence_forget_trivial (C := ModuleCat.{w} k)
  (BimodCatB.forget (Mon.trivial (ModuleCat.{w} k))).asEquivalence

/-- A monoidal, faithful, exact, `k`-linear functor to vector spaces gives a fiber functor to the
bimodules over `k` itself: compose it with the inverse of the forgetful equivalence. -/
noncomputable def BimodFiberFunctor.ofVec (ω : C ⥤ ModuleCat.{w} k) [ω.Monoidal] [ω.Faithful]
    [PreservesFiniteLimits ω] [PreservesFiniteColimits ω] [ω.Additive] [ω.Linear k] :
    BimodFiberFunctor k C k :=
  letI : (bimodulesSelfEquivalence (k := k)).functor.Monoidal :=
    (BimodCatB.forgetTrivialCoreMonoidal (C := ModuleCat.{w} k)).toMonoidal
  letI : (bimodulesSelfEquivalence (k := k)).inverse.Monoidal :=
    (bimodulesSelfEquivalence (k := k)).inverseMonoidal
  { toFunctor := ω ⋙ (bimodulesSelfEquivalence (k := k)).inverse
    additive := Functor.additive_of_iso
      (Functor.isoWhiskerLeft ω (bimodulesSelfEquivalence (k := k)).counitIso ≪≫
        ω.rightUnitor).symm
    linear := Functor.linear_of_iso _
      (Functor.isoWhiskerLeft ω (bimodulesSelfEquivalence (k := k)).counitIso ≪≫
        ω.rightUnitor).symm }

/-- The fiber of `BimodFiberFunctor.ofVec ω` at `X` is `ω(X)`. -/
theorem BimodFiberFunctor.nonempty_ofVec_fiber_iso (ω : C ⥤ ModuleCat.{w} k) [ω.Monoidal]
    [ω.Faithful] [PreservesFiniteLimits ω] [PreservesFiniteColimits ω] [ω.Additive]
    [ω.Linear k] (X : C) :
    Nonempty (((BimodFiberFunctor.ofVec ω).toFunctor ⋙ Bimod.forget _).obj X ≅ ω.obj X) :=
  ⟨(bimodulesSelfEquivalence (k := k)).counitIso.app (ω.obj X)⟩

/-- An additive fiber functor to finite-dimensional vector spaces, in the sense of
`FiberFunctor`, gives a fiber functor to the bimodules over `k` itself. -/
noncomputable def BimodFiberFunctor.ofFiberFunctor (F : FiberFunctor k C) [F.toFunctor.Additive] :
    BimodFiberFunctor k C k :=
  letI := F.monoidal
  letI := F.linear
  letI := F.faithful
  letI := F.preservesFiniteLimits
  letI := F.preservesFiniteColimits
  BimodFiberFunctor.ofVec (F.toFunctor ⋙ forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k))

end VecFiber

/-- The forgetful functor of `Vec_ℚ`, the finite-dimensional rational vector spaces, as a fiber
functor to the bimodules over `ℚ`.
Catalogue: qt-def-fiber-functor-2. -/
noncomputable def BimodFiberFunctor.vecRat : BimodFiberFunctor ℚ (FGModuleCat.{0} ℚ) ℚ :=
  BimodFiberFunctor.ofVec (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))

attribute [local instance]
  RT.Witnesses.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.fgModuleCatRigid in
/-- The source's case: `Vec_ℚ` is a multi-fusion (indeed fusion) category over `ℚ`, `ℚ` is a
finite-dimensional semisimple `ℚ`-algebra, and the fiber of `BimodFiberFunctor.vecRat` at a
finite-dimensional space is that space.
Catalogue: qt-def-fiber-functor-2. -/
theorem BimodFiberFunctor.vecRat_fiber (V : FGModuleCat.{0} ℚ) :
    IsMultifusionCategory ℚ (FGModuleCat.{0} ℚ) ∧
      Nonempty ((BimodFiberFunctor.vecRat.toFunctor ⋙ Bimod.forget _).obj V ≅
        (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj V) :=
  ⟨RT.Witnesses.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.isMultifusionCategory_vecRat,
    ⟨(bimodulesSelfEquivalence (k := ℚ)).counitIso.app _⟩⟩

/-- The forgetful functor of the finite-dimensional rational representations of `ℤ/2` as a fiber
functor to the bimodules over `ℚ`: a representation goes to its underlying vector space.
Catalogue: qt-def-fiber-functor-2. -/
noncomputable def BimodFiberFunctor.repZModTwo :
    BimodFiberFunctor ℚ (FDRep ℚ (Multiplicative (ZMod 2))) ℚ :=
  letI : (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)).Linear ℚ :=
    inferInstanceAs ((Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))).Linear ℚ)
  letI : (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)).Additive :=
    inferInstanceAs ((Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))).Additive)
  letI : (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)).Faithful :=
    inferInstanceAs (Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))).Faithful
  letI : PreservesFiniteLimits (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)) :=
    inferInstanceAs
      (PreservesFiniteLimits (Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))))
  letI : PreservesFiniteColimits (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)) :=
    inferInstanceAs
      (PreservesFiniteColimits (Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))))
  BimodFiberFunctor.ofVec (forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ) ⋙
    forget₂ (FGModuleCat ℚ) (ModuleCat ℚ))

/-- The fiber of `BimodFiberFunctor.repZModTwo` at a representation is its underlying vector
space. Catalogue: qt-def-fiber-functor-2. -/
theorem BimodFiberFunctor.repZModTwo_fiber (V : FDRep ℚ (Multiplicative (ZMod 2))) :
    Nonempty ((BimodFiberFunctor.repZModTwo.toFunctor ⋙ Bimod.forget _).obj V ≅
      (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).obj
        ((forget₂ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ)).obj V)) :=
  ⟨(bimodulesSelfEquivalence (k := ℚ)).counitIso.app _⟩

/-- In `Vec_ℚ` the unit is not in the off-diagonal component `C_{𝟙,0}`: its right condition fails,
as `𝟙 ◁ 0 = 0 ≠ 𝟙`. Catches a component cut out by the left condition alone, or by the left
condition *or* the right one (the unit satisfies the left one).
Catalogue: qt-def-component-categories. -/
theorem not_componentSubcategory_id_zero_moduleCat :
    ¬ TensorCat.componentSubcategory (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) 0 (𝟙_ (ModuleCat.{0} ℚ)) := fun h => by
  have h0 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← ((TensorCat.componentSubcategory_iff_unitor _).1 h).2,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  exact not_subsingleton ℚ
    (ModuleCat.isZero_iff_subsingleton.mp ((IsZero.iff_id_eq_zero _).mpr h0))

/-- In `Vec_ℚ` the zero summand `p = 0` carries no unique scalar (`0 ≫ t = c • 0` for every `c`),
so the scalar of `𝟙` there is the junk value `0`; this is what makes `|V|²` and `dim C_{pq}` vanish
at `p = 0` or `q = 0`. Catches a scalar defaulting to `1` (or any nonzero value) off the primitive
idempotents. Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem unitComponentScalar_zero_moduleCat :
    unitComponentScalar ℚ (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) (𝟙 _) = 0 := by
  rw [unitComponentScalar, dif_neg]
  rintro ⟨c, -, hc⟩
  exact zero_ne_one ((hc 0 (by simp only [zero_comp, smul_zero])).trans
    (hc 1 (by simp only [zero_comp, smul_zero])).symm)

open MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear in
/-- The dual category `C*_M = Fun_C(M, M)` (ENO §2.3) is realised by `LeftModuleEndofunctor C M`:
its objects are the endofunctors of `M` with a `C`-module functor structure, its morphisms the
natural transformations compatible with the lineators, and its tensor product is composition.
Catalogue: qt-def-dual-category. -/
theorem leftModuleEndofunctor_agreement {M : Type u'} [Category.{v'} M]
    [MonoidalLeftAction C M] :
    Nonempty (LeftModuleEndofunctor C M ≃ Σ F : M ⥤ M, F.LeftLinear C) ∧
    (∀ (F G : LeftModuleEndofunctor C M) (τ : F.toFunctor ⟶ G.toFunctor),
      (∃ σ : F ⟶ G, σ.1 = τ) ↔ ∀ (c : C) (m : M),
        c ⊴ₗ τ.app m ≫ μₗ G.toFunctor c m = μₗ F.toFunctor c m ≫ τ.app (c ⊙ₗ m)) ∧
    ∀ F G : LeftModuleEndofunctor C M, (F ⊗ G).toFunctor = F.toFunctor ⋙ G.toFunctor := by
  refine ⟨⟨⟨fun F => ⟨F.toFunctor, F.leftLinear⟩, fun F => { toFunctor := F.1, leftLinear := F.2 },
    fun _ => rfl, fun _ => rfl⟩⟩, fun F G τ => ⟨?_, fun h => ⟨⟨τ, h⟩, rfl⟩⟩, fun _ _ => rfl⟩
  rintro ⟨σ, rfl⟩
  exact σ.2

omit [MonoidalCategory C] in
/-- An *injective* tensor functor (ENO §5.7) is a fully faithful one, realised as
`Functor.Full F ∧ Functor.Faithful F`: exactly the functors bijective on every hom-set
`Hom(X, Y) → Hom(F X, F Y)`. Catalogue: qt-def-fully-faithful-tensor-functor. -/
theorem full_and_faithful_iff_map_bijective {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    (Functor.Full F ∧ Functor.Faithful F) ↔
      ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  constructor
  · rintro ⟨_, _⟩ X Y
    exact ⟨F.map_injective, F.map_surjective⟩
  · intro h
    exact ⟨⟨fun {_ _} => (h _ _).2⟩, ⟨fun {_ _} => (h _ _).1⟩⟩

omit [MonoidalCategory C] in
/-- `[X : Y]` (ENO §5.8) is realised by `Linear.multiplicity k Y X`: it counts the copies of the
simple `Y` in a direct sum of copies of `Y`, `[Y^{⊕n} : Y] = n`.
Catalogue: qt-not-multiplicity-of-a-simple-object-in-a-decomposition. -/
theorem multiplicity_biproduct_const_agreement [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] (Y : C) [Simple Y] [FiniteDimensional k (Y ⟶ Y)] (n : ℕ) :
    Linear.multiplicity k Y (⨁ fun _ : Fin n => Y) = n := by
  let e : (Y ⟶ ⨁ fun _ : Fin n => Y) ≃ₗ[k] (Fin n → (Y ⟶ Y)) :=
    { toFun := fun g i => g ≫ biproduct.π _ i
      invFun := fun v => biproduct.lift v
      map_add' := fun f g => by funext i; simp
      map_smul' := fun c f => by funext i; simp
      left_inv := fun g => biproduct.hom_ext _ _ fun i => by simp
      right_inv := fun v => by funext i; simp }
  have : Nontrivial (Y ⟶ Y) := ⟨⟨𝟙 Y, 0, id_nonzero Y⟩⟩
  have hpos : 0 < Module.finrank k (Y ⟶ Y) := Module.finrank_pos
  rw [Linear.multiplicity, e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_div_cancel _ hpos]

end CategoryTheory
