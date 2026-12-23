import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Subcategory
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Transport

/-!
# The generating object of the category of perfect matchings

The morphisms `[n] ⟶ [m]` of the category of perfect matchings are the linear combinations of
perfect matchings of `n + m` points.  For the generating object `V = [1]` they are the morphisms
`V^{⊗n} ⟶ V^{⊗m}`; composition and tensoring with `V` are the operations on diagrams.
-/

universe v u

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory

section WideSubcategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : MorphismProperty C)
  [P.IsMonoidalStable]

/-- The inclusion of a wide monoidal subcategory is a monoidal functor, with identities as its
structure morphisms. -/
noncomputable instance wideSubcategoryInclusionMonoidal : (wideSubcategoryInclusion P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

variable {P}

/-- The comparison of the tensor powers of an object in a wide monoidal subcategory with those in
the whole category lies in the subcategory. -/
theorem tensorPowIso_hom_mem (V : WideSubcategory P) (n : ℕ) :
    P ((wideSubcategoryInclusion P).tensorPowIso V n).hom := by
  induction n with
  | zero => exact P.id_mem _
  | succ n ih => exact P.comp_mem _ _ (P.whiskerLeft_mem _ _ ih) (P.id_mem _)

/-- The inverse of the comparison `tensorPowIso_hom_mem` lies in the subcategory. -/
theorem tensorPowIso_inv_mem (V : WideSubcategory P) (n : ℕ) :
    P ((wideSubcategoryInclusion P).tensorPowIso V n).inv := by
  induction n with
  | zero => exact P.id_mem _
  | succ n ih => exact P.comp_mem _ _ (P.id_mem _) (P.whiskerLeft_mem _ _ ih)

/-- The image in the whole category of a morphism between tensor powers lies in the
subcategory. -/
theorem mapTensorPow_mem (V : WideSubcategory P) {n m : ℕ} (f : tensorPow V n ⟶ tensorPow V m) :
    P ((wideSubcategoryInclusion P).mapTensorPow V n m f) :=
  P.comp_mem _ _ (tensorPowIso_hom_mem V n) (P.comp_mem _ _ f.2 (tensorPowIso_inv_mem V m))

/-- A morphism between tensor powers that lies in the subcategory, as a morphism of the
subcategory. -/
noncomputable def liftTensorPow (V : WideSubcategory P) {n m : ℕ}
    (g : tensorPow ((wideSubcategoryInclusion P).obj V) n ⟶
      tensorPow ((wideSubcategoryInclusion P).obj V) m) (hg : P g) : tensorPow V n ⟶ tensorPow V m :=
  ⟨((wideSubcategoryInclusion P).tensorPowIso V n).inv ≫ g ≫
    ((wideSubcategoryInclusion P).tensorPowIso V m).hom,
    P.comp_mem _ _ (tensorPowIso_inv_mem V n) (P.comp_mem _ _ hg (tensorPowIso_hom_mem V m))⟩

/-- The lift of a morphism is a lift. -/
theorem mapTensorPow_liftTensorPow (V : WideSubcategory P) {n m : ℕ}
    (g : tensorPow ((wideSubcategoryInclusion P).obj V) n ⟶
      tensorPow ((wideSubcategoryInclusion P).obj V) m) (hg : P g) :
    (wideSubcategoryInclusion P).mapTensorPow V n m (liftTensorPow V g hg) = g := by
  have h : (wideSubcategoryInclusion P).map (liftTensorPow V g hg) =
      ((wideSubcategoryInclusion P).tensorPowIso V n).inv ≫ g ≫
        ((wideSubcategoryInclusion P).tensorPowIso V m).hom := rfl
  rw [Functor.mapTensorPow, h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- A morphism between tensor powers is determined by its image in the whole category. -/
theorem mapTensorPow_injective (V : WideSubcategory P) (n m : ℕ) :
    Function.Injective ((wideSubcategoryInclusion P).mapTensorPow V n m) := fun f g h => by
  refine WideSubcategory.hom_ext _ ?_
  rw [Functor.mapTensorPow, Functor.mapTensorPow, cancel_epi, cancel_mono] at h
  exact h

/-- The tensor powers in a wide monoidal subcategory are those of the whole category. -/
theorem tensorPow_obj (V : WideSubcategory P) (n : ℕ) :
    tensorPow ((wideSubcategoryInclusion P).obj V) n =
      (wideSubcategoryInclusion P).obj (tensorPow V n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (V.obj ⊗ ·) ih

/-- The comparison of the tensor powers is an identification of objects. -/
theorem tensorPowIso_hom_eq_eqToHom (V : WideSubcategory P) (n : ℕ) :
    ((wideSubcategoryInclusion P).tensorPowIso V n).hom = eqToHom (tensorPow_obj V n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change V.obj ◁ ((wideSubcategoryInclusion P).tensorPowIso V n).hom ≫ 𝟙 _ = _
    rw [ih, Category.comp_id]
    exact whiskerLeft_eqToHom V.obj (tensorPow_obj V n)

/-- The comparison of morphisms between tensor powers is an identification of objects. -/
theorem mapTensorPow_eq_eqToHom (V : WideSubcategory P) {n m : ℕ}
    (f : tensorPow V n ⟶ tensorPow V m) :
    (wideSubcategoryInclusion P).mapTensorPow V n m f =
      eqToHom (tensorPow_obj V n) ≫ (wideSubcategoryInclusion P).map f ≫
        eqToHom (tensorPow_obj V m).symm := by
  have h : ((wideSubcategoryInclusion P).tensorPowIso V m).inv =
      eqToHom (tensorPow_obj V m).symm := by
    rw [← cancel_epi ((wideSubcategoryInclusion P).tensorPowIso V m).hom, Iso.hom_inv_id,
      tensorPowIso_hom_eq_eqToHom, eqToHom_trans, eqToHom_refl]
  rw [Functor.mapTensorPow, tensorPowIso_hom_eq_eqToHom, h]

end WideSubcategory

section Linear

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Monoidal] (V : C) {n m : ℕ}

/-- An additive monoidal functor is additive on the morphisms between tensor powers. -/
theorem mapTensorPow_add [F.Additive] (f g : tensorPow V n ⟶ tensorPow V m) :
    F.mapTensorPow V n m (f + g) = F.mapTensorPow V n m f + F.mapTensorPow V n m g := by
  simp [Functor.mapTensorPow]

/-- A linear monoidal functor is linear on the morphisms between tensor powers. -/
theorem mapTensorPow_smul {k : Type*} [Semiring k] [Linear k C] [Linear k D] [Functor.Linear k F]
    (c : k) (f : tensorPow V n ⟶ tensorPow V m) :
    F.mapTensorPow V n m (c • f) = c • F.mapTensorPow V n m f := by
  simp [Functor.mapTensorPow, Functor.map_smul]

end Linear

section Subtype

variable {α R : Type*} [Semiring R] {P : α → Prop}

/-- A linear combination of elements with a property is supported on these elements. -/
theorem mapDomain_val_mem_supported (f : Subtype P →₀ R) :
    f.mapDomain Subtype.val ∈ Finsupp.supported R R {a | P a} := by
  classical
  refine (Finsupp.mem_supported R _).2 fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact b.2

/-- The coefficients of a linear combination of elements with a property. -/
theorem subtypeDomain_mapDomain_val (f : Subtype P →₀ R) :
    (f.mapDomain Subtype.val).subtypeDomain P = f :=
  Finsupp.ext fun a => Finsupp.mapDomain_apply Subtype.val_injective f a

/-- A linear combination that is supported on the elements with a property. -/
theorem mapDomain_val_subtypeDomain {f : α →₀ R} (hf : f ∈ Finsupp.supported R R {a | P a}) :
    (f.subtypeDomain P).mapDomain Subtype.val = f := by
  classical
  have h := Finsupp.extendDomain_subtypeDomain f fun a ha => (Finsupp.mem_supported R f).1 hf ha
  rwa [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.embDomain_eq_mapDomain] at h

end Subtype

namespace MatchingCategory

open DeligneCategory

variable (k : Type u) [CommRing k] (t : k)

/-- The generating object `[1]` of the category of perfect matchings. -/
abbrev V : MatchingCategory k t :=
  ⟨Pre.V k t⟩

/-- A linear combination of diagrams as a morphism between tensor powers of the generating object
of the partition category. -/
noncomputable def ofFinsupp {n m : ℕ} (f : PartitionDiagram n m →₀ k) :
    tensorPow (Pre.V k t) n ⟶ tensorPow (Pre.V k t) m :=
  (Pre.basis k t n m).repr.symm f

variable {k t}

/-- The linear combinations of perfect matchings, in terms of the basis of diagrams. -/
theorem matchingMorphisms_ofFinsupp {n m : ℕ} {f : PartitionDiagram n m →₀ k} :
    matchingMorphisms k t (ofFinsupp k t f) ↔ f ∈ Finsupp.supported k k {p | IsMatching p} := by
  have h (X Y X' Y' : Pre k t) (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
      matchingMorphisms k t f ↔
        matchingMorphisms k t ((Linear.homCongr k (eqToIso hX) (eqToIso hY)).symm f) := by
    subst hX hY
    rw [Linear.homCongr_symm_apply, eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp, Category.comp_id]
  refine (h _ _ _ _ (Pre.tensorPow_V k t n).symm (Pre.tensorPow_V k t m).symm
    (ofFinsupp k t f)).trans (iff_of_eq (congrArg (· ∈ _) ?_))
  exact (Pre.basis k t n m).repr.apply_symm_apply f

/-- A diagram with a coefficient is a multiple of a basis vector. -/
theorem ofFinsupp_single {n m : ℕ} (p : PartitionDiagram n m) (a : k) :
    ofFinsupp k t (Finsupp.single p a) = a • Pre.basis k t n m p :=
  (Pre.basis k t n m).repr_symm_single p a

theorem ofFinsupp_zero {n m : ℕ} : ofFinsupp k t (0 : PartitionDiagram n m →₀ k) = 0 :=
  map_zero (Pre.basis k t n m).repr.symm

theorem ofFinsupp_add {n m : ℕ} (f g : PartitionDiagram n m →₀ k) :
    ofFinsupp k t (f + g) = ofFinsupp k t f + ofFinsupp k t g :=
  map_add (Pre.basis k t n m).repr.symm f g

/-- The identity of a tensor power is the identity diagram. -/
theorem ofFinsupp_identity {n : ℕ} :
    ofFinsupp k t (Finsupp.single (PartitionDiagram.identity n) 1) = 𝟙 _ := by
  rw [ofFinsupp_single, one_smul, Pre.basis_apply]
  refine (congrArg (eqToHom (Pre.tensorPow_V k t n) ≫ ·)
    (Category.id_comp (X := (⟨n⟩ : Pre k t)) _)).trans ?_
  rw [eqToHom_trans, eqToHom_refl]

/-- Linear combinations of diagrams compose by stacking. -/
theorem ofFinsupp_comp {n m l : ℕ} (f : PartitionDiagram n m →₀ k)
    (g : PartitionDiagram m l →₀ k) :
    ofFinsupp k t f ≫ ofFinsupp k t g =
      ofFinsupp k t (PartitionDiagram.linComp (fun p q => t ^ p.loops q) f g) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [PartitionDiagram.linComp_zero_left, ofFinsupp_zero, ofFinsupp_zero, Limits.zero_comp]
  | add f f' h h' =>
    rw [PartitionDiagram.linComp_add_left, ofFinsupp_add, ofFinsupp_add, Preadditive.add_comp, h, h']
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero =>
      rw [PartitionDiagram.linComp_zero_right, ofFinsupp_zero, ofFinsupp_zero, Limits.comp_zero]
    | add g g' h h' =>
      rw [PartitionDiagram.linComp_add_right, ofFinsupp_add, ofFinsupp_add, Preadditive.comp_add,
        h, h']
    | single q b =>
      rw [PartitionDiagram.linComp_single_single, ofFinsupp_single, ofFinsupp_single,
        ofFinsupp_single, Linear.smul_comp, Linear.comp_smul, Pre.basis_comp, smul_smul, smul_smul]
      congr 1
      ring

/-- Tensoring with the generating object on the left adds a strand on the left. -/
theorem whiskerLeft_ofFinsupp {n m : ℕ} (f : PartitionDiagram n m →₀ k) :
    (Pre.V k t ◁ ofFinsupp k t f : tensorPow (Pre.V k t) (n + 1) ⟶ tensorPow (Pre.V k t) (m + 1)) =
      ofFinsupp k t (f.mapDomain PartitionDiagram.whiskerLeft) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, ofFinsupp_zero, ofFinsupp_zero, MonoidalPreadditive.whiskerLeft_zero]
    rfl
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, ofFinsupp_add, ofFinsupp_add, MonoidalPreadditive.whiskerLeft_add,
      ← hf, ← hg]
    rfl
  | single p a =>
    rw [Finsupp.mapDomain_single, ofFinsupp_single, ofFinsupp_single,
      MonoidalLinear.whiskerLeft_smul, ← Pre.whiskerLeft_basis]
    rfl

/-- Tensoring with the generating object on the right adds a strand on the right. -/
theorem whiskerRight_ofFinsupp {n m : ℕ} (f : PartitionDiagram n m →₀ k) :
    (tensorPowSuccIso (Pre.V k t) n).inv ≫ ofFinsupp k t f ▷ Pre.V k t ≫
        (tensorPowSuccIso (Pre.V k t) m).hom =
      ofFinsupp k t (f.mapDomain PartitionDiagram.whiskerRight) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, ofFinsupp_zero, ofFinsupp_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp, Limits.comp_zero]
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, ofFinsupp_add, ofFinsupp_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  | single p a =>
    rw [Finsupp.mapDomain_single, ofFinsupp_single, ofFinsupp_single,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Pre.whiskerRight_basis]

instance : (inclusion k t).Additive where
  map_add := rfl

instance : Functor.Linear k (inclusion k t) where
  map_smul _ _ := rfl

/-- The morphism of the category of perfect matchings that a linear combination of perfect
matchings gives. -/
noncomputable def ofMatchings {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    tensorPow (V k t) n ⟶ tensorPow (V k t) m :=
  liftTensorPow (V k t) (ofFinsupp k t (f.mapDomain Subtype.val))
    (matchingMorphisms_ofFinsupp.2 (mapDomain_val_mem_supported f))

/-- The image of `ofMatchings f` in the partition category is the linear combination `f`. -/
theorem mapTensorPow_ofMatchings {n m : ℕ}
    (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    (inclusion k t).mapTensorPow (V k t) n m (ofMatchings f) =
      ofFinsupp k t (f.mapDomain Subtype.val) :=
  mapTensorPow_liftTensorPow _ _ _

/-- A morphism is `ofMatchings f` if its image in the partition category is `f`. -/
theorem eq_ofMatchings_subtypeDomain {n m : ℕ} (g : tensorPow (V k t) n ⟶ tensorPow (V k t) m)
    {f : PartitionDiagram n m →₀ k}
    (h : (inclusion k t).mapTensorPow (V k t) n m g = ofFinsupp k t f) :
    g = ofMatchings (f.subtypeDomain _) := by
  have hf : f ∈ Finsupp.supported k k {p | IsMatching p} := by
    rw [← matchingMorphisms_ofFinsupp (t := t), ← h]
    exact mapTensorPow_mem (V k t) g
  refine mapTensorPow_injective _ _ _ (h.trans ?_)
  refine Eq.trans ?_ (mapTensorPow_ofMatchings _).symm
  rw [mapDomain_val_subtypeDomain hf]

variable (k t) in
/-- The morphisms between two tensor powers of the generating object are the linear combinations
of perfect matchings. -/
noncomputable def homEquivTensorPow (n m : ℕ) :
    ({p : PartitionDiagram n m // IsMatching p} →₀ k) ≃ₗ[k]
      (tensorPow (V k t) n ⟶ tensorPow (V k t) m) where
  toFun f := ofMatchings f
  invFun g := ((Pre.basis k t n m).repr
    ((inclusion k t).mapTensorPow (V k t) n m g)).subtypeDomain _
  map_add' f g := mapTensorPow_injective _ _ _ <| by
    refine Eq.trans ?_ (mapTensorPow_add (inclusion k t) (V k t) _ _).symm
    rw [mapTensorPow_ofMatchings, mapTensorPow_ofMatchings, mapTensorPow_ofMatchings,
      Finsupp.mapDomain_add]
    exact ofFinsupp_add _ _
  map_smul' c f := mapTensorPow_injective _ _ _ <| by
    refine Eq.trans ?_ (mapTensorPow_smul (inclusion k t) (V k t) _ _).symm
    rw [mapTensorPow_ofMatchings, mapTensorPow_ofMatchings, Finsupp.mapDomain_smul]
    exact map_smul (Pre.basis k t n m).repr.symm c _
  left_inv f := (congrArg (fun g => ((Pre.basis k t n m).repr g).subtypeDomain _)
    (mapTensorPow_ofMatchings f)).trans ((congrArg (Finsupp.subtypeDomain _)
      ((Pre.basis k t n m).repr.apply_symm_apply _)).trans (subtypeDomain_mapDomain_val f))
  right_inv g := (eq_ofMatchings_subtypeDomain g
    ((Pre.basis k t n m).repr.symm_apply_apply _).symm).symm

/-- The identity is the identity diagram. -/
theorem ofMatchings_identity (n : ℕ) :
    ofMatchings ((Finsupp.single (PartitionDiagram.identity n) 1).subtypeDomain _) =
      𝟙 (tensorPow (V k t) n) :=
  (eq_ofMatchings_subtypeDomain _
    ((Functor.mapTensorPow_id _ _ _).trans ofFinsupp_identity.symm)).symm

/-- Composition is stacking, each closed loop counting as the scalar `t`. -/
theorem ofMatchings_comp {n m l : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k)
    (g : {p : PartitionDiagram m l // IsMatching p} →₀ k) :
    (ofMatchings f ≫ ofMatchings g : tensorPow (V k t) n ⟶ tensorPow (V k t) l) =
      ofMatchings ((PartitionDiagram.linComp (fun p q => t ^ p.loops q) (f.mapDomain Subtype.val)
        (g.mapDomain Subtype.val)).subtypeDomain _) := by
  refine eq_ofMatchings_subtypeDomain _ ?_
  rw [Functor.mapTensorPow_comp, mapTensorPow_ofMatchings, mapTensorPow_ofMatchings]
  exact ofFinsupp_comp _ _

/-- Tensoring with the generating object on the left adds a strand on the left. -/
theorem whiskerLeft_ofMatchings {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    (V k t ◁ ofMatchings (t := t) f : tensorPow (V k t) (n + 1) ⟶ tensorPow (V k t) (m + 1)) =
      ofMatchings (((f.mapDomain Subtype.val).mapDomain
        PartitionDiagram.whiskerLeft).subtypeDomain _) := by
  refine eq_ofMatchings_subtypeDomain (n := n + 1) (m := m + 1) _ ?_
  refine ((inclusion k t).whiskerLeft_mapTensorPow (V k t) (ofMatchings f)).symm.trans ?_
  rw [mapTensorPow_ofMatchings]
  exact whiskerLeft_ofFinsupp _

/-- Tensoring with the generating object on the right adds a strand on the right. -/
theorem whiskerRight_ofMatchings {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    (tensorPowSuccIso (V k t) n).inv ≫ ofMatchings f ▷ V k t ≫ (tensorPowSuccIso (V k t) m).hom =
      ofMatchings (((f.mapDomain Subtype.val).mapDomain
        PartitionDiagram.whiskerRight).subtypeDomain _) := by
  refine eq_ofMatchings_subtypeDomain _ ?_
  rw [← Functor.mapTensorPow_whiskerRight, mapTensorPow_ofMatchings]
  exact whiskerRight_ofFinsupp _

end MatchingCategory

end ComplementaryLemmas
