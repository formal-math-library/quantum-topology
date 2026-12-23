import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.Lemmas.CategoryTheory.UnitIdempotentImage
import Canon.TensorCat.Component
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

universe v u

namespace CategoryTheory.MonoidalCategory.ComponentSanity

open _root_.CategoryTheory.Limits

section Ring

variable (k : Type*) [Field k]

/-- Degenerate case: `0` is not a primitive idempotent.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem not_isPrimitiveIdempotentElem_zero {R : Type*} [Semiring R] :
    ¬IsPrimitiveIdempotentElem (0 : R) := fun h => h.ne_zero rfl

/-- Non-instance: `1 = (1, 0) + (0, 1)` is not a primitive idempotent of `k × k`.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem not_isPrimitiveIdempotentElem_one_prod : ¬IsPrimitiveIdempotentElem (1 : k × k) := by
  intro h
  rcases h.eq_zero_or_eq_zero (1, 0) (0, 1) (by simp [IsIdempotentElem])
    (by simp [IsIdempotentElem]) (by simp) (by simp) (by simp) with h0 | h1
  · simp at h0
  · simp at h1

/-- Instance: `(1, 0)` is a primitive idempotent of `k × k`.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem isPrimitiveIdempotentElem_fst : IsPrimitiveIdempotentElem ((1, 0) : k × k) where
  isIdempotentElem := by simp [IsIdempotentElem]
  ne_zero := by simp
  eq_zero_or_eq_zero := fun ⟨a, b⟩ ⟨c, d⟩ _ _ hfg _ hsum => by
    simp only [Prod.mk_mul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk.injEq] at hfg hsum ⊢
    have hb : b = 0 := mul_self_eq_zero.1 (by linear_combination b * hsum.2 - hfg.2)
    have hd : d = 0 := by simpa [hb] using hsum.2
    rcases mul_eq_zero.1 hfg.1 with ha | hc
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hc, hd⟩

end Ring

section Components

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {p q : 𝟙_ C ⟶ 𝟙_ C}

/-- For an idempotent `p`, `1_p` is a retract of `𝟙`. -/
lemma ι_π (hp : p ≫ p = p) : image.ι p ≫ factorThruImage p = 𝟙 _ := by
  rw [← cancel_mono (image.ι p), Category.assoc, image.fac, Category.id_comp,
    ← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

/-- `ι ≫ p = ι`. -/
lemma ι_p (hp : p ≫ p = p) : image.ι p ≫ p = image.ι p := by
  rw [← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

/-- Characterisation: `p` acts on `1_p` from the left as the identity.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem whiskerRight_unitComponent (hp : p ≫ p = p) : p ▷ unitComponent p = 𝟙 _ :=
  (show p ▷ unitComponent p = (𝟙_ C ◁ image.ι p ≫ p ▷ 𝟙_ C) ≫ 𝟙_ C ◁ factorThruImage p by
    rw [whisker_exchange, Category.assoc, ← whiskerLeft_comp, ι_π hp, whiskerLeft_id,
      Category.comp_id]).trans
    (by simp [unitors_equal, unitors_inv_equal, reassoc_of% (ι_p hp), reassoc_of% (ι_π hp)])

/-- Characterisation: `p` acts on `1_p` from the right as the identity.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem whiskerLeft_unitComponent (hp : p ≫ p = p) : unitComponent p ◁ p = 𝟙 _ :=
  (show unitComponent p ◁ p = (image.ι p ▷ 𝟙_ C ≫ 𝟙_ C ◁ p) ≫ factorThruImage p ▷ 𝟙_ C by
    rw [← whisker_exchange, Category.assoc, ← comp_whiskerRight, ι_π hp, id_whiskerRight,
      Category.comp_id]).trans
    (by simp [unitors_equal, unitors_inv_equal, reassoc_of% (ι_p hp), reassoc_of% (ι_π hp)])

/-- Degenerate case: the component of a nonzero `p` is a nonzero object.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem not_isZero_unitComponent (hp0 : p ≠ 0) : ¬IsZero (unitComponent p) := fun h =>
  hp0 ((image.fac p).symm.trans (by rw [h.eq_of_src (image.ι p) 0, comp_zero]))

omit [Abelian C] in
/-- `f ▷ -` is the identity on `X` if it is on an isomorphic `Z`. -/
lemma whiskerRight_eq_id_of_iso {W Z X : C} (f : W ⟶ W) (e : Z ≅ X) (h : f ▷ Z = 𝟙 _) :
    f ▷ X = 𝟙 _ := by
  have := whisker_exchange f e.hom
  rw [h, Category.id_comp] at this
  rw [← cancel_epi (W ◁ e.hom), this, Category.comp_id]

omit [Abelian C] in
/-- `- ◁ f` is the identity on `X` if it is on an isomorphic `Z`. -/
lemma whiskerLeft_eq_id_of_iso {W Z X : C} (f : W ⟶ W) (e : Z ≅ X) (h : Z ◁ f = 𝟙 _) :
    X ◁ f = 𝟙 _ := by
  have := whisker_exchange e.hom f
  rw [h, Category.id_comp] at this
  rw [← cancel_epi (e.hom ▷ W), ← this, Category.comp_id]

/-- `1_p ⊗ X ≅ X` when `p` acts on `X` as the identity. -/
noncomputable def leftIso (hp : p ≫ p = p) (X : C) (h : p ▷ X = 𝟙 _) :
    unitComponent p ⊗ X ≅ X where
  hom := image.ι p ▷ X ≫ (λ_ X).hom
  inv := (λ_ X).inv ≫ factorThruImage p ▷ X
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ι_π hp, id_whiskerRight]
  inv_hom_id := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, image.fac, h, Category.id_comp, Iso.inv_hom_id]

/-- `X ⊗ 1_q ≅ X` when `q` acts on `X` as the identity. -/
noncomputable def rightIso (hq : q ≫ q = q) (X : C) (h : X ◁ q = 𝟙 _) :
    X ⊗ unitComponent q ≅ X where
  hom := X ◁ image.ι q ≫ (ρ_ X).hom
  inv := (ρ_ X).inv ≫ X ◁ factorThruImage q
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, ι_π hq, whiskerLeft_id]
  inv_hom_id := by
    rw [Category.assoc, ← whiskerLeft_comp_assoc, image.fac, h, Category.id_comp, Iso.inv_hom_id]

/-- Characterisation (EGNO Remark 4.3.4): `X` lies in `C_pq` iff `p` acts on it from the left and
`q` from the right as the identity.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem componentSubcategory_iff (hp : p ≫ p = p) (hq : q ≫ q = q) (X : C) :
    componentSubcategory p q X ↔ p ▷ X = 𝟙 _ ∧ X ◁ q = 𝟙 _ := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have h1 : p ▷ ((unitComponent p ⊗ Y) ⊗ unitComponent q) = 𝟙 _ := by
      simp [whiskerRight_unitComponent hp]
    have h2 : ((unitComponent p ⊗ Y) ⊗ unitComponent q) ◁ q = 𝟙 _ := by
      simp [whiskerLeft_unitComponent hq]
    exact ⟨whiskerRight_eq_id_of_iso p e h1, whiskerLeft_eq_id_of_iso q e h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨X, ⟨rightIso hq (unitComponent p ⊗ X) (by simp [h2]) ≪≫ leftIso hp X h1⟩⟩

omit [Abelian C] in
/-- `λ⁻¹ ≫ p ▷ X ≫ λ = 𝟙` iff `p ▷ X = 𝟙`. -/
lemma leftUnitor_conj_eq_id_iff (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X ↔ p ▷ X = 𝟙 _ := by
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.cancel_iso_hom_right (p ▷ X) (𝟙 _) (λ_ X),
    Category.id_comp]

omit [Abelian C] in
/-- `ρ⁻¹ ≫ X ◁ q ≫ ρ = 𝟙` iff `X ◁ q = 𝟙`. -/
lemma rightUnitor_conj_eq_id_iff (q : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom = 𝟙 X ↔ X ◁ q = 𝟙 _ := by
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.cancel_iso_hom_right (X ◁ q) (𝟙 _) (ρ_ X),
    Category.id_comp]

/-- Agreement with the library's second form of the notion, `TensorCat.componentSubcategory` (the
objects on which `p` acts as the identity from the left and `q` from the right): for idempotents
`p`, `q` the two properties of objects coincide. -/
theorem componentSubcategory_iff_tensorCat (hp : p ≫ p = p) (hq : q ≫ q = q) (X : C) :
    componentSubcategory p q X ↔ TensorCat.componentSubcategory p q X :=
  componentSubcategory_iff hp hq X

/-- Characterisation (EGNO Exercise 4.3.3, `1_i ⊗ 1_i ≅ 1_i`): `1_p` lies in `C_pp`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem unitComponent_mem (hp : p ≫ p = p) : componentSubcategory p p (unitComponent p) :=
  (componentSubcategory_iff hp hp _).2 ⟨whiskerRight_unitComponent hp, whiskerLeft_unitComponent hp⟩

end Components

section Degenerate

/-- Degenerate case: every object of `C_{0,q}` is zero (for bilinear `⊗`).
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem isZero_of_componentSubcategory_zero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C] [HasImages C]
    (q : 𝟙_ C ⟶ 𝟙_ C) (X : C) (hX : componentSubcategory 0 q X) : IsZero X := by
  unfold componentSubcategory at hX
  obtain ⟨Y, ⟨e⟩⟩ := hX
  have h0 : IsZero (unitComponent (0 : 𝟙_ C ⟶ 𝟙_ C)) := (isZero_zero C).of_iso imageZero
  have h1 : IsZero (unitComponent (0 : 𝟙_ C ⟶ 𝟙_ C) ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h0.eq_zero_of_src (𝟙 _),
      MonoidalPreadditive.zero_whiskerRight]
  have h2 : IsZero ((unitComponent (0 : 𝟙_ C ⟶ 𝟙_ C) ⊗ Y) ⊗ unitComponent q) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h1.eq_zero_of_src (𝟙 _),
      MonoidalPreadditive.zero_whiskerRight]
  exact h2.of_iso e.symm

/-- Non-instance: the unit of `ℚ`-vector spaces is not in `C_{0,0}`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem unit_not_mem_componentSubcategory_zero :
    ¬ componentSubcategory (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) 0
      (𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  have h2 := ModuleCat.isZero_iff_subsingleton.mp (isZero_of_componentSubcategory_zero 0 _ h)
  exact zero_ne_one (@Subsingleton.elim ℚ h2 0 1)

/-- Every idempotent endomorphism of the unit of `ℚ`-vector spaces is `0` or `𝟙`. -/
theorem rat_unit_idempotent (e : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ))
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 _ := by
  have h1 : ∀ x : ℚ, e.hom x = x * e.hom 1 := fun x => by
    simpa [smul_eq_mul] using e.hom.map_smul x (1 : ℚ)
  have hc : @IsIdempotentElem ℚ _ (e.hom 1) := by
    have := congrArg (fun f => f.hom (1 : ℚ)) he
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [h1 (e.hom 1)] at this
    exact this
  rcases (IsIdempotentElem.iff_eq_zero_or_one (G₀ := ℚ)).mp hc with h | h
  · left
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa using h
  · right
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa using h

end Degenerate

section Matrix

variable (n : ℕ)

/-- Test (EGNO Example 4.1.3): the unit of `Mat_n(Vec)` is the diagonal algebra `k^n`, the
`A` of `A-bimod` with `n` one-dimensional blocks; it has dimension `n`.
Catalogue: qt-con-matrix-category-construction-mat-n-c. -/
theorem finrank_tensorUnit_matrixCategory (k : Type) [Field k] :
    Module.finrank k (Bimod.X (C := ModuleCat.{0} k) (A := diagonalMon (ModuleCat.{0} k) n)
      (B := diagonalMon (ModuleCat.{0} k) n) (𝟙_ (MatrixCategory (ModuleCat.{0} k) n))) = n :=
  (LinearEquiv.finrank_eq
    (ModuleCat.biproductIsoPi fun _ : Fin n => 𝟙_ (ModuleCat.{0} k)).toLinearEquiv).trans
    (Module.finrank_fin_fun (R := k))

/-- Degenerate case (the module's Decisions, `n = 0` allowed): the unit of `Mat_0(Vec)` is the
zero algebra, the empty biproduct.
Catalogue: qt-con-matrix-category-construction-mat-n-c. -/
theorem finrank_tensorUnit_matrixCategory_zero (k : Type) [Field k] :
    Module.finrank k (Bimod.X (C := ModuleCat.{0} k) (A := diagonalMon (ModuleCat.{0} k) 0)
      (B := diagonalMon (ModuleCat.{0} k) 0) (𝟙_ (MatrixCategory (ModuleCat.{0} k) 0))) = 0 :=
  finrank_tensorUnit_matrixCategory 0 k

/-- Test (EGNO Example 4.1.3, the matrix units): `e_i e_j = 0` for `i ≠ j` in the diagonal
algebra `𝟙^{⊕n}`, checked on every coordinate `k`.
Catalogue: qt-con-matrix-category-construction-mat-n-c. -/
theorem diagonalMon_mul_ne {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C] (i j k : Fin n) (hij : i ≠ j) :
    (biproduct.ι (fun _ : Fin n => 𝟙_ C) i ⊗ₘ biproduct.ι (fun _ : Fin n => 𝟙_ C) j) ≫
      (MonObj.mul : (diagonalMon C n).X ⊗ (diagonalMon C n).X ⟶ (diagonalMon C n).X) ≫
        biproduct.π (fun _ : Fin n => 𝟙_ C) k = 0 := by
  erw [biproduct.lift_π]
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc]
  by_cases hik : i = k
  · subst hik
    rw [biproduct.ι_π_self, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp_assoc,
      biproduct.ι_π_ne _ hij.symm]
    simp
  · rw [biproduct.ι_π_ne _ hik]
    simp

/-- Any two bimodule maps over the zero algebra `𝟙^{⊕ 0}` agree. -/
theorem bimod_diagonalMon_zero_hom_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [HasFiniteBiproducts C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (X Y : Bimod (diagonalMon C 0) (diagonalMon C 0)) (f g : X ⟶ Y) : f = g := by
  have hB : IsZero (⨁ fun _ : Fin 0 => 𝟙_ C) :=
    ⟨fun Z => ⟨⟨⟨0⟩, fun h => biproduct.hom_ext' _ _ (fun j => j.elim0)⟩⟩,
      fun Z => ⟨⟨⟨0⟩, fun h => biproduct.hom_ext _ _ (fun j => j.elim0)⟩⟩⟩
  have hA : IsZero (diagonalMon C 0).X := hB.of_iso (Iso.refl _)
  have hI : IsInitial ((diagonalMon C 0).X ⊗ X.X) :=
    IsInitial.isInitialObj (tensorRight X.X) _ hA.isInitial
  have e1 := hI.hom_ext (X.actLeft ≫ f.hom) (X.actLeft ≫ g.hom)
  apply Bimod.hom_ext
  calc f.hom = (λ_ X.X).inv ≫ MonObj.one ▷ X.X ≫ X.actLeft ≫ f.hom := by
        rw [Bimod.one_actLeft_assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ X.X).inv ≫ MonObj.one ▷ X.X ≫ X.actLeft ≫ g.hom := by rw [e1]
    _ = g.hom := by rw [Bimod.one_actLeft_assoc, Iso.inv_hom_id_assoc]

/-- Degenerate case (`n = 0`): `Mat_0(C)` is trivial, its unit algebra being zero, so all its
hom-sets are subsingletons.
Catalogue: qt-con-matrix-category-construction-mat-n-c. -/
theorem matrixCategory_zero_subsingleton {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [HasFiniteBiproducts C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (X Y : MatrixCategory C 0) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => bimod_diagonalMon_zero_hom_eq X Y f g⟩

end Matrix

section Endofunctors

open ModuleCat.EndoRatProd

/-- An idempotent `a` of `ℚ × ℚ` with `a * b = 0` and `a + b` a coordinate idempotent. -/
theorem rat_prod_eq_zero_or_eq_zero (a b : ℚ × ℚ) (ha : a * a = a) (hab : a * b = 0)
    (hsum : a + b = (1, 0) ∨ a + b = (0, 1)) : a = 0 ∨ b = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk_mul_mk, Prod.mk_add_mk, Prod.mk.injEq, Prod.mk_eq_zero] at ha hab hsum ⊢
  rcases hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha2 : a2 = 0 := by nlinarith [ha.2, hab.2]
    have hb2 : b2 = 0 := by linarith
    rcases mul_eq_zero.1 hab.1 with h | h
    · exact Or.inl ⟨h, ha2⟩
    · exact Or.inr ⟨h, hb2⟩
  · have ha1 : a1 = 0 := by nlinarith [ha.1, hab.1]
    have hb1 : b1 = 0 := by linarith
    rcases mul_eq_zero.1 hab.2 with h | h
    · exact Or.inl ⟨ha1, h⟩
    · exact Or.inr ⟨hb1, h⟩

/-- The scalar of a coordinate idempotent of `ℚ × ℚ` is a primitive idempotent of
`End(𝟙)`, every endomorphism of the identity functor being a scalar. -/
theorem isPrimitiveIdempotentElem_scalar (e : ℚ × ℚ) (he : e = (1, 0) ∨ e = (0, 1)) :
    IsPrimitiveIdempotentElem (A := End (𝟙_ ModuleCat.EndoRatProd)) (scalar e) where
  isIdempotentElem := by
    show scalar e ≫ scalar e = scalar e
    rw [scalar_comp]
    rcases he with rfl | rfl <;> simp
  ne_zero := fun h => by
    have h0 := scalar_injective (h.trans scalar_zero.symm)
    rcases he with rfl | rfl <;> simp at h0
  eq_zero_or_eq_zero f g hf _ hfg _ hsum := by
    obtain ⟨a, rfl⟩ := scalar_surjective f
    obtain ⟨b, rfl⟩ := scalar_surjective g
    have ha : a * a = a := scalar_injective ((scalar_comp a a).symm.trans hf)
    have hab : a * b = 0 :=
      scalar_injective (((scalar_comp b a).symm.trans hfg).trans scalar_zero.symm)
    have hs : a + b = e := scalar_injective ((scalar_add a b).trans hsum)
    rcases rat_prod_eq_zero_or_eq_zero a b ha hab (hs ▸ he) with rfl | rfl
    · exact Or.inl scalar_zero
    · exact Or.inr scalar_zero

/-- Instance (the source's `{p_i}`): in the endofunctors of `Mod(ℚ × ℚ)` the unit is the identity
functor, `End(𝟙) = ℚ × ℚ`, and multiplication by `(1, 0)` is a primitive idempotent `p₁`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem isPrimitiveIdempotentElem_scalar_fst :
    IsPrimitiveIdempotentElem (A := End (𝟙_ ModuleCat.EndoRatProd)) (scalar (1, 0)) :=
  isPrimitiveIdempotentElem_scalar _ (Or.inl rfl)

/-- Instance (the source's `{p_i}`): multiplication by `(0, 1)` is a primitive idempotent `p₂`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem isPrimitiveIdempotentElem_scalar_snd :
    IsPrimitiveIdempotentElem (A := End (𝟙_ ModuleCat.EndoRatProd)) (scalar (0, 1)) :=
  isPrimitiveIdempotentElem_scalar _ (Or.inr rfl)

/-- Characterisation (the source's `1 = ⊕ 1_i`): the two primitive idempotents are orthogonal and
add up to the identity of the unit.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem scalar_fst_add_scalar_snd :
    scalar (1, 0) + scalar (0, 1) = 𝟙 (𝟙_ ModuleCat.EndoRatProd) ∧
      scalar (1, 0) ≫ scalar (0, 1) = 0 := by
  constructor
  · rw [← scalar_add, ← scalar_one]
    congr 1
    simp
  · rw [scalar_comp, ← scalar_zero]
    congr 1
    simp

/-- Test (an off-diagonal component): the constant endofunctor at the module `0 × ℚ` lies in
`C₁₂ = 1₁ ⊗ C ⊗ 1₂`. A constant functor ignores its argument, which is the condition on the
left, and `p₂` acts on its value `0 × ℚ` as the identity, which is the condition on the right.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem constSnd_mem_componentSubcategory :
    componentSubcategory (scalar (1, 0)) (scalar (0, 1)) constSnd :=
  (componentSubcategory_iff isPrimitiveIdempotentElem_scalar_fst.isIdempotentElem.eq
    isPrimitiveIdempotentElem_scalar_snd.isIdempotentElem.eq _).2
    ⟨whiskerRight_constSnd _, constSnd_whiskerLeft_scalar_snd⟩

/-- Non-instance (the order of the indices matters): the same functor does not lie in
`C₂₁ = 1₂ ⊗ C ⊗ 1₁`, since `p₁` acts on `0 × ℚ` as zero. So `C₁₂ ≠ C₂₁`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem constSnd_not_mem_componentSubcategory_swap :
    ¬ componentSubcategory (scalar (0, 1)) (scalar (1, 0)) constSnd := fun h =>
  constSnd_whiskerLeft_scalar_fst
    ((componentSubcategory_iff isPrimitiveIdempotentElem_scalar_snd.isIdempotentElem.eq
      isPrimitiveIdempotentElem_scalar_fst.isIdempotentElem.eq _).1 h).2

/-- Characterisation (left and right are independent): with the identity on the right there is
no condition on the right, `C_{p,𝟙} = 1_p ⊗ C`, and the constant functor lies in `1₁ ⊗ C`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem constSnd_mem_componentSubcategory_fst_id :
    componentSubcategory (scalar (1, 0)) (𝟙 _) constSnd :=
  (componentSubcategory_iff isPrimitiveIdempotentElem_scalar_fst.isIdempotentElem.eq
    (Category.id_comp _) _).2 ⟨whiskerRight_constSnd _, whiskerLeft_id _ _⟩

/-- Non-instance (left and right are independent): the constant functor does not lie in
`C_{𝟙,p₁} = C ⊗ 1₁`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem constSnd_not_mem_componentSubcategory_id_fst :
    ¬ componentSubcategory (𝟙 _) (scalar (1, 0)) constSnd := fun h =>
  constSnd_whiskerLeft_scalar_fst
    ((componentSubcategory_iff (Category.id_comp _)
      isPrimitiveIdempotentElem_scalar_fst.isIdempotentElem.eq _).1 h).2

end Endofunctors

section UnitDecomposition

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The source's `1 = ⊕ 1_i`: for a finite family of idempotents of `End(𝟙)` that are pairwise
orthogonal and add up to the identity, the unit is the direct sum of the components `1_i`, the
inclusion of the `i`-th summand being the inclusion `1_i → 𝟙` of the image. -/
theorem exists_iso_biproduct_unitComponent {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] {n : ℕ} (p : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (hp : ∀ i, p i ≫ p i = p i)
    (horth : ∀ i j, i ≠ j → p i ≫ p j = 0) (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) :
    ∃ e : (⨁ fun i => unitComponent (p i)) ≅ 𝟙_ C,
      ∀ i, biproduct.ι (fun i => unitComponent (p i)) i ≫ e.hom = image.ι (p i) := by
  refine ⟨⟨biproduct.desc fun i => image.ι (p i),
    biproduct.lift fun i => factorThruImage (p i), ?_, ?_⟩, fun i => biproduct.ι_desc _ _⟩
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : i = j
    · subst h
      rw [ι_π (hp i), biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ h, ← cancel_mono (image.ι (p j)), Category.assoc, image.fac,
        zero_comp, ← ι_p (hp i), Category.assoc, horth i j h, comp_zero]
  · rw [biproduct.lift_desc]
    simp only [image.fac]
    exact hsum

open ModuleCat.EndoRatProd

/-- The endofunctors of `Mod(ℚ × ℚ)`: the unit, the identity functor, is the direct sum of its
two components `1₁` and `1₂`, those of the primitive idempotents `(1, 0)` and `(0, 1)`. -/
theorem exists_iso_biprod_unitComponent_scalar :
    ∃ e : unitComponent (scalar (1, 0)) ⊞ unitComponent (scalar (0, 1)) ≅
        𝟙_ ModuleCat.EndoRatProd,
      biprod.inl ≫ e.hom = image.ι (scalar (1, 0)) ∧
        biprod.inr ≫ e.hom = image.ι (scalar (0, 1)) := by
  have h1 := isPrimitiveIdempotentElem_scalar_fst.isIdempotentElem.eq
  have h2 := isPrimitiveIdempotentElem_scalar_snd.isIdempotentElem.eq
  have h12 : scalar (1, 0) ≫ scalar (0, 1) = 0 := scalar_fst_add_scalar_snd.2
  have h21 : scalar (0, 1) ≫ scalar (1, 0) = 0 := by
    rw [scalar_comp, ← scalar_zero]
    congr 1
    simp
  refine ⟨⟨biprod.desc (image.ι (scalar (1, 0))) (image.ι (scalar (0, 1))),
    biprod.lift (factorThruImage (scalar (1, 0))) (factorThruImage (scalar (0, 1))), ?_, ?_⟩,
    biprod.inl_desc _ _, biprod.inr_desc _ _⟩
  · refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.comp_id,
        biprod.inl_fst]
      exact ι_π h1
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.comp_id,
        biprod.inl_snd]
      rw [← cancel_mono (image.ι (scalar (0, 1))), Category.assoc, image.fac, zero_comp,
        ← ι_p h1, Category.assoc, h12, comp_zero]
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.comp_id,
        biprod.inr_fst]
      rw [← cancel_mono (image.ι (scalar (1, 0))), Category.assoc, image.fac, zero_comp,
        ← ι_p h2, Category.assoc, h21, comp_zero]
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.comp_id,
        biprod.inr_snd]
      exact ι_π h2
  · rw [biprod.lift_desc, image.fac, image.fac]
    exact scalar_fst_add_scalar_snd.1

/-- A component computed: in the endofunctors of `Mod(ℚ × ℚ)` the component of the scalar `e`
sends a module `M` to `e M`, the range of multiplication by `e` on `M`. So `1₁` is
`M ↦ (1, 0) M` and `1₂` is `M ↦ (0, 1) M`. -/
theorem nonempty_unitComponent_scalar_obj_iso (e : ℚ × ℚ) (M : ModuleCat.{0} (ℚ × ℚ)) :
    Nonempty (Functor.obj (unitComponent (scalar e) : ModuleCat.EndoRatProd) M ≅
      ModuleCat.of (ℚ × ℚ) (LinearMap.range (e • LinearMap.id : M →ₗ[ℚ × ℚ] M))) := by
  let η : 𝟭 (ModuleCat.{0} (ℚ × ℚ)) ⟶ 𝟭 (ModuleCat.{0} (ℚ × ℚ)) := scalarNat e
  exact ⟨((Abelian.imageIsoImage η).symm.app M) ≪≫ Abelian.FunctorCategory.imageObjIso η M ≪≫
    Abelian.imageIsoImage (η.app M) ≪≫ ModuleCat.imageIsoRange (η.app M)⟩

end UnitDecomposition

end CategoryTheory.MonoidalCategory.ComponentSanity
