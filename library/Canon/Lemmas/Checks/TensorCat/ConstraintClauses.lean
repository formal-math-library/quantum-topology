/-
Presentations of products of finite tensor categories that satisfy only a part of the associativity
or unit constraint.
-/
import Canon.Lemmas.Checks.TensorCat.ObjectwiseIdentity
import Canon.Lemmas.Checks.TensorCat.ProductConstraints
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Finite.DeligneExistence

/-!
# Presentations that satisfy a part of a constraint

The associativity and unit constraints of the Deligne tensor product of finite tensor categories ask
for isomorphisms that are natural and compatible with tensor products.  Neither can be left out: a
presentation, followed or preceded by a monoidal autoequivalence, can keep the one and lose the
other.

## Main results

* `Checks.ConstraintClauses.exists_iso_not_isRightUnit`,
  `Checks.ConstraintClauses.exists_iso_not_isLeftUnit`,
  `Checks.ConstraintClauses.exists_iso_not_isAssociative`: natural isomorphisms that no choice makes
  compatible with tensor products.
* `Checks.ConstraintClauses.exists_tensor_isos_not_isRightUnit`,
  `Checks.ConstraintClauses.exists_tensor_isos_not_isLeftUnit`,
  `Checks.ConstraintClauses.exists_tensor_isos_not_isAssociative`: isomorphisms compatible with
  tensor products and units that no choice makes natural.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace Checks.ConstraintClauses

variable {k : Type w} [Field k]

section Precomp

variable {C' C D E : FinTensorCat.{w, v, u} k}

/-- A presentation of a product after a monoidal equivalence of the first factor. -/
def precomp (T : FinTensorCat.Product C D E) (F : C'.carrier ⥤ C.carrier) [F.Monoidal]
    [F.IsEquivalence] (hF : IsRightExactLinear k F) : FinTensorCat.Product C' D E where
  functor := F.prod (𝟭 D.carrier) ⋙ T.functor
  isDeligneTensorProduct := IsDeligneTensorProduct.of_iso
    (T := F ⋙ Functor.curry.obj T.functor ⋙ (Functor.whiskeringLeft _ _ _).obj (𝟭 D.carrier))
    (NatIso.ofComponents fun c => NatIso.ofComponents fun d => Iso.refl _)
    (T.isDeligneTensorProduct.precomp_of_isEquivalence F hF (𝟭 D.carrier)
      ⟨inferInstance, inferInstance, inferInstance⟩)

end Precomp

section RightUnit

variable {C : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C (FinTensorCat.vect k) C}
  (ψ : ∀ c : C.carrier, T.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier) ≅ c)
  (hψ : ∀ {c c' : C.carrier} (f : c ⟶ c'),
    T.functor.map (Prod.mkHom f (𝟙 (𝟙_ (FinTensorCat.vect k).carrier))) ≫ (ψ c').hom =
      (ψ c).hom ≫ f)
  (hμ : ∀ c c' : C.carrier,
    μ T.functor (c, 𝟙_ (FinTensorCat.vect k).carrier) (c', 𝟙_ (FinTensorCat.vect k).carrier) ≫
      T.functor.map (Prod.mkHom (𝟙 (c ⊗ c'))
        (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).hom) ≫ (ψ (c ⊗ c')).hom =
      (ψ c).hom ⊗ₘ (ψ c').hom)
  (F : C.carrier ⥤ C.carrier) [F.Monoidal] [F.IsEquivalence] (hF : IsRightExactLinear k F)

include hψ hμ

/-- The comparison maps of `c ↦ F c ⊠ k` are those of `F`, up to the isomorphisms
`F c ⊠ k ≅ F c`. -/
theorem tensor_precomp (c c' : C.carrier) :
    μ (precomp T F hF).functor (c, 𝟙_ (FinTensorCat.vect k).carrier)
        (c', 𝟙_ (FinTensorCat.vect k).carrier) ≫
      (precomp T F hF).functor.map (Prod.mkHom (𝟙 (c ⊗ c'))
        (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).hom) =
      ((ψ (F.obj c)).hom ⊗ₘ (ψ (F.obj c')).hom) ≫ μ F c c' ≫ (ψ (F.obj (c ⊗ c'))).inv := by
  let u := 𝟙_ (FinTensorCat.vect k).carrier
  have h₁ : T.functor.map (Prod.mkHom (μ F c c') (𝟙 (u ⊗ u))) ≫
      T.functor.map (Prod.mkHom (F.map (𝟙 (c ⊗ c'))) (λ_ u).hom) =
      T.functor.map (Prod.mkHom (𝟙 (F.obj c ⊗ F.obj c')) (λ_ u).hom) ≫
        T.functor.map (Prod.mkHom (μ F c c') (𝟙 u)) := by
    rw [← T.functor.map_comp, ← T.functor.map_comp]
    congr 1
    ext <;> simp
  change (μ T.functor (F.obj c, u) (F.obj c', u) ≫
    T.functor.map (Prod.mkHom (μ F c c') (𝟙 (u ⊗ u)))) ≫
      T.functor.map (Prod.mkHom (F.map (𝟙 (c ⊗ c'))) (λ_ u).hom) = _
  rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
    Category.assoc, hψ, ← hμ]
  simp only [Category.assoc]
  rfl

/-- If the presentation of a right unit constraint is still one after an autoequivalence of the
first factor, then this is isomorphic to the identity, compatibly with tensor products. -/
theorem exists_iso_of_isRightUnit_precomp (h : (precomp T F hF).IsRightUnit) :
    ∃ e : F ≅ 𝟭 C.carrier,
      ∀ X Y, μ F X Y ≫ e.hom.app (X ⊗ Y) = e.hom.app X ⊗ₘ e.hom.app Y := by
  obtain ⟨φ, hφ, hφμ⟩ :
      ∃ φ : ∀ c, T.functor.obj (F.obj c, 𝟙_ (FinTensorCat.vect k).carrier) ≅ c,
        (∀ {c c' : C.carrier} (f : c ⟶ c'),
          T.functor.map (Prod.mkHom (F.map f) (𝟙 (𝟙_ (FinTensorCat.vect k).carrier))) ≫
            (φ c').hom = (φ c).hom ≫ f) ∧
        ∀ X Y : C.carrier, (((ψ (F.obj X)).hom ⊗ₘ (ψ (F.obj Y)).hom) ≫ μ F X Y ≫
          (ψ (F.obj (X ⊗ Y))).inv) ≫ (φ (X ⊗ Y)).hom = (φ X).hom ⊗ₘ (φ Y).hom := by
    obtain ⟨φ, hφ, hφμ, -⟩ := h
    refine ⟨φ, hφ, fun X Y => ?_⟩
    rw [← tensor_precomp ψ hψ hμ F hF X Y]
    exact (Category.assoc _ _ _).trans (hφμ X Y)
  refine ⟨NatIso.ofComponents (fun c => (ψ (F.obj c)).symm ≪≫ φ c) fun {c c'} f => ?_,
    fun X Y => ?_⟩
  · change F.map f ≫ (ψ (F.obj c')).inv ≫ (φ c').hom = ((ψ (F.obj c)).inv ≫ (φ c).hom) ≫ f
    rw [Category.assoc, Iso.eq_inv_comp, ← reassoc_of% hψ (F.map f), Iso.hom_inv_id_assoc, hφ]
  · change μ F X Y ≫ (ψ (F.obj (X ⊗ Y))).inv ≫ (φ (X ⊗ Y)).hom =
      ((ψ (F.obj X)).inv ≫ (φ X).hom) ⊗ₘ ((ψ (F.obj Y)).inv ≫ (φ Y).hom)
    rw [← tensorHom_comp_tensorHom, ← hφμ]
    simp

end RightUnit

open ObjectwiseIdentity

/-- An isomorphism of `c ↦ c ⊠ k` with the identity does not make a right unit constraint. -/
theorem exists_iso_not_isRightUnit :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : IsSemisimple C.carrier)
      (T : FinTensorCat.Product C (FinTensorCat.vect ℚ) C),
      Nonempty (Prod.sectL C.carrier (𝟙_ (FinTensorCat.vect ℚ).carrier) ⋙ T.functor ≅
        𝟭 C.carrier) ∧ ¬ T.IsRightUnit := by
  obtain ⟨C, hC, F, _, _, hF, ⟨e⟩, h⟩ := exists_iso_not_isMonoidal
  obtain ⟨ψ, hψ, hμ, -⟩ := C.rightUnitProduct_isRightUnit
  refine ⟨C, hC, precomp C.rightUnitProduct F hF,
    ⟨NatIso.ofComponents (fun c => ψ (F.obj c) ≪≫ e.app c) fun {c c'} f => ?_⟩, fun h' => ?_⟩
  · refine Eq.trans ?_ ((congrArg ((ψ (F.obj c)).hom ≫ ·) (e.hom.naturality f)).trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app c') (hψ (F.map f))).trans
      (Category.assoc _ _ _))
  · obtain ⟨e', he'⟩ := exists_iso_of_isRightUnit_precomp ψ hψ hμ F hF h'
    exact h e' he'

/-- Isomorphisms `c ⊠ k ≅ c` that are compatible with tensor products and units, but not natural,
do not make a right unit constraint. -/
theorem exists_tensor_isos_not_isRightUnit :
    ∃ (C : FinTensorCat.{0, 0, 1} ℝ) (_ : IsSemisimple C.carrier)
      (T : FinTensorCat.Product C (FinTensorCat.vect ℝ) C),
      (∃ ψ : ∀ c, T.functor.obj (c, 𝟙_ (FinTensorCat.vect ℝ).carrier) ≅ c,
        (∀ c c', μ T.functor (c, 𝟙_ (FinTensorCat.vect ℝ).carrier)
            (c', 𝟙_ (FinTensorCat.vect ℝ).carrier) ≫
              T.functor.map (Prod.mkHom (𝟙 (c ⊗ c'))
                (λ_ (𝟙_ (FinTensorCat.vect ℝ).carrier)).hom) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
        ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧ ¬ T.IsRightUnit := by
  obtain ⟨C, hC, F, _, _, hF, ⟨e, heμ, heε⟩, h⟩ := exists_tensor_isos_not_natural
  obtain ⟨ψ, hψ, hμ, hε⟩ := C.rightUnitProduct_isRightUnit
  refine ⟨C, hC, precomp C.rightUnitProduct F hF,
    ⟨fun c => ψ (F.obj c) ≪≫ e c, fun c c' => ?_, ?_⟩, fun h' => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (tensor_precomp ψ hψ hμ F hF c c')).trans ?_)
    change (((ψ (F.obj c)).hom ⊗ₘ (ψ (F.obj c')).hom) ≫ μ F c c' ≫ (ψ (F.obj (c ⊗ c'))).inv) ≫
      (ψ (F.obj (c ⊗ c'))).hom ≫ (e (c ⊗ c')).hom =
        ((ψ (F.obj c)).hom ≫ (e c).hom) ⊗ₘ ((ψ (F.obj c')).hom ≫ (e c').hom)
    rw [← tensorHom_comp_tensorHom, ← heμ]
    simp
  · change (ε C.rightUnitProduct.functor ≫ C.rightUnitProduct.functor.map
      (Prod.mkHom (ε F) (𝟙 _))) ≫ (ψ (F.obj (𝟙_ C.carrier))).hom ≫ (e (𝟙_ C.carrier)).hom = _
    rw [Category.assoc, reassoc_of% hψ (ε F), reassoc_of% hε, heε]
  · obtain ⟨e', -⟩ := exists_iso_of_isRightUnit_precomp ψ hψ hμ F hF h'
    exact h.false e'

/-- A presentation is that of a right unit constraint if the presentation with exchanged factors is
that of a left one. -/
theorem isRightUnit_of_swap {C : FinTensorCat.{w, w, w + 1} k}
    {T : FinTensorCat.Product C (FinTensorCat.vect k) C} (h : T.swap.IsLeftUnit) :
    T.IsRightUnit := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  exact ⟨ψ, hψ, fun c c' => (congrArg (· ≫ _) (T.swap_μ c c' _ _)).symm.trans (hμ c c'),
    (congrArg (· ≫ _) T.swap_ε).symm.trans hε⟩

/-- An isomorphism of `c ↦ k ⊠ c` with the identity does not make a left unit constraint. -/
theorem exists_iso_not_isLeftUnit :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : IsSemisimple C.carrier)
      (T : FinTensorCat.Product (FinTensorCat.vect ℚ) C C),
      Nonempty (Prod.sectR (𝟙_ (FinTensorCat.vect ℚ).carrier) C.carrier ⋙ T.functor ≅
        𝟭 C.carrier) ∧ ¬ T.IsLeftUnit := by
  obtain ⟨C, hC, T, ⟨e⟩, h⟩ := exists_iso_not_isRightUnit
  exact ⟨C, hC, T.swap, ⟨NatIso.ofComponents (fun c => e.app c) fun f => e.hom.naturality f⟩,
    fun h' => h (isRightUnit_of_swap h')⟩

/-- Isomorphisms `k ⊠ c ≅ c` that are compatible with tensor products and units, but not natural,
do not make a left unit constraint. -/
theorem exists_tensor_isos_not_isLeftUnit :
    ∃ (C : FinTensorCat.{0, 0, 1} ℝ) (_ : IsSemisimple C.carrier)
      (T : FinTensorCat.Product (FinTensorCat.vect ℝ) C C),
      (∃ ψ : ∀ c, T.functor.obj (𝟙_ (FinTensorCat.vect ℝ).carrier, c) ≅ c,
        (∀ c c', μ T.functor (𝟙_ (FinTensorCat.vect ℝ).carrier, c)
            (𝟙_ (FinTensorCat.vect ℝ).carrier, c') ≫
              T.functor.map (Prod.mkHom (λ_ (𝟙_ (FinTensorCat.vect ℝ).carrier)).hom
                (𝟙 (c ⊗ c'))) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
        ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧ ¬ T.IsLeftUnit := by
  obtain ⟨C, hC, T, ⟨ψ, hμ, hε⟩, h⟩ := exists_tensor_isos_not_isRightUnit
  exact ⟨C, hC, T.swap, ⟨ψ, fun c c' => (congrArg (· ≫ _) (T.swap_μ c c' _ _)).trans (hμ c c'),
    (congrArg (· ≫ _) T.swap_ε).trans hε⟩, fun h' => h (isRightUnit_of_swap h')⟩

section Associative

/-- Two families of isomorphisms that are natural for the same maps are natural together. -/
theorem comp_inv_natural {A : Type*} [Category* A] {X X' Y Y' Z Z' : A} {p : X ≅ Y} {p' : X' ≅ Y'}
    {q : Z ≅ Y} {q' : Z' ≅ Y'} {t : X ⟶ X'} {s : Y ⟶ Y'} {r : Z ⟶ Z'}
    (h : t ≫ p'.hom = p.hom ≫ s) (h' : r ≫ q'.hom = q.hom ≫ s) :
    t ≫ p'.hom ≫ q'.inv = (p.hom ≫ q.inv) ≫ r := by
  rw [reassoc_of% h, Category.assoc, Iso.cancel_iso_hom_left, Iso.comp_inv_eq, Category.assoc, h',
    Iso.inv_hom_id_assoc]

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k} {T₁₂ : FinTensorCat.Product C₁ C₂ E₁₂}
  {T₂₃ : FinTensorCat.Product C₂ C₃ E₂₃} {T : FinTensorCat.Product C₁ E₂₃ W}
  {T' : FinTensorCat.Product E₁₂ C₃ W}
  (φ : ∀ c₁ c₂ c₃, T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
    T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃))
  (hφ : ∀ {c₁ c₁' : C₁.carrier} {c₂ c₂' : C₂.carrier} {c₃ c₃' : C₃.carrier}
    (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (f₃ : c₃ ⟶ c₃'),
    T.functor.map (Prod.mkHom f₁ (T₂₃.functor.map (Prod.mkHom f₂ f₃))) ≫ (φ c₁' c₂' c₃').hom =
      (φ c₁ c₂ c₃).hom ≫
        T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom f₁ f₂)) f₃))
  (F : C₁.carrier ⥤ C₁.carrier) [F.Monoidal] (e : ∀ c, F.obj c ≅ c)

include hφ

/-- The isomorphisms `c ⊠ (v ⊠ w) ≅ F c ⊠ (v ⊠ w) ≅ (F c ⊠ v) ⊠ w` are compatible with tensor
products if the isomorphisms `F c ≅ c` are. -/
theorem tensor_associative_precomp
    (he : ∀ X Y, μ F X Y ≫ (e (X ⊗ Y)).hom = (e X).hom ⊗ₘ (e Y).hom)
    (hμ : ∀ c₁ c₁' c₂ c₂' c₃ c₃',
      μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
          T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
            (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
        ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
          μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
            T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃'))))
    (c c' : C₁.carrier) (v v' : C₂.carrier) (w w' : C₃.carrier) :
    μ T.functor (c, T₂₃.functor.obj (v, w)) (c', T₂₃.functor.obj (v', w')) ≫
        T.functor.map (Prod.mkHom (𝟙 (c ⊗ c')) (μ T₂₃.functor (v, w) (v', w'))) ≫
          T.functor.map (Prod.mkHom (e (c ⊗ c')).inv (𝟙 (T₂₃.functor.obj (v ⊗ v', w ⊗ w')))) ≫
            (φ (F.obj (c ⊗ c')) (v ⊗ v') (w ⊗ w')).hom =
      ((T.functor.map (Prod.mkHom (e c).inv (𝟙 (T₂₃.functor.obj (v, w)))) ≫
          (φ (F.obj c) v w).hom) ⊗ₘ
        (T.functor.map (Prod.mkHom (e c').inv (𝟙 (T₂₃.functor.obj (v', w')))) ≫
          (φ (F.obj c') v' w').hom)) ≫
        μ T'.functor (T₁₂.functor.obj (F.obj c, v), w) (T₁₂.functor.obj (F.obj c', v'), w') ≫
          T'.functor.map (Prod.mkHom (μ T₁₂.functor (F.obj c, v) (F.obj c', v') ≫
            T₁₂.functor.map (Prod.mkHom (μ F c c') (𝟙 (v ⊗ v')))) (𝟙 (w ⊗ w'))) := by
  have h₁ : (e (c ⊗ c')).inv = ((e c).inv ⊗ₘ (e c').inv) ≫ μ F c c' := by
    rw [← cancel_mono (e (c ⊗ c')).hom, Iso.inv_hom_id, Category.assoc, he,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  have h₂ : T'.functor.map (Prod.mkHom (μ T₁₂.functor (F.obj c, v) (F.obj c', v') ≫
        T₁₂.functor.map (Prod.mkHom (μ F c c') (𝟙 (v ⊗ v')))) (𝟙 (w ⊗ w'))) =
      T'.functor.map (Prod.mkHom (μ T₁₂.functor (F.obj c, v) (F.obj c', v')) (𝟙 (w ⊗ w'))) ≫
        T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom (μ F c c') (𝟙 (v ⊗ v'))))
          (𝟙 (w ⊗ w'))) := by
    rw [← T'.functor.map_comp]
    congr 1
    ext <;> simp
  have h₃ := hμ (F.obj c) (F.obj c') v v' w w'
  have h₄ := hφ (μ F c c') (𝟙 (v ⊗ v')) (𝟙 (w ⊗ w'))
  have h₅ : T₂₃.functor.map (Prod.mkHom (𝟙 (v ⊗ v')) (𝟙 (w ⊗ w'))) = 𝟙 _ :=
    T₂₃.functor.map_id (v ⊗ v', w ⊗ w')
  rw [h₅] at h₄
  rw [h₁, ← tensorHom_comp_tensorHom, h₂]
  simp only [Category.assoc]
  rw [← reassoc_of% h₃, ← h₄, μ_natural_assoc]
  congr 1
  simp only [← T.functor.map_comp_assoc]
  congr 2
  ext <;> simp

/-- The isomorphisms `c ⊠ (v ⊠ w) ≅ F c ⊠ (v ⊠ w) ≅ (F c ⊠ v) ⊠ w` are compatible with units if the
isomorphism `F 1 ≅ 1` is. -/
theorem unit_associative_precomp (he : ε F ≫ (e (𝟙_ C₁.carrier)).hom = 𝟙 (𝟙_ C₁.carrier))
    (hε : ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
        (φ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom =
      ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier)))) :
    ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
        T.functor.map (Prod.mkHom (e (𝟙_ C₁.carrier)).inv
          (𝟙 (T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)))) ≫
            (φ (F.obj (𝟙_ C₁.carrier)) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom =
      ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor ≫
        T₁₂.functor.map (Prod.mkHom (ε F) (𝟙 (𝟙_ C₂.carrier)))) (𝟙 (𝟙_ C₃.carrier))) := by
  have h₁ : (e (𝟙_ C₁.carrier)).inv = ε F := by
    rw [← cancel_mono (e (𝟙_ C₁.carrier)).hom, Iso.inv_hom_id, he]
  have h₂ : T'.functor.map (Prod.mkHom (ε T₁₂.functor ≫
        T₁₂.functor.map (Prod.mkHom (ε F) (𝟙 (𝟙_ C₂.carrier)))) (𝟙 (𝟙_ C₃.carrier))) =
      T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier))) ≫
        T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom (ε F) (𝟙 (𝟙_ C₂.carrier))))
          (𝟙 (𝟙_ C₃.carrier))) := by
    rw [← T'.functor.map_comp]
    congr 1
    ext <;> simp
  have h₃ := hφ (ε F) (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))
  have h₄ : T₂₃.functor.map (Prod.mkHom (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))) = 𝟙 _ :=
    T₂₃.functor.map_id (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)
  rw [h₄] at h₃
  rw [h₁, h₂, ← reassoc_of% hε, ← h₃]

/-- If the associativity constraint also holds after an autoequivalence of the first factor, then
this does not change the functors `c ↦ c ⊠ n`. -/
theorem nonempty_iso_of_isAssociative_precomp [F.IsEquivalence] (hF : IsRightExactLinear k F)
    (h : (precomp T₁₂ F hF).IsAssociative T₂₃ T T') :
    Nonempty (F ⋙ Prod.sectL C₁.carrier (T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) ⋙
      T.functor ≅
        Prod.sectL C₁.carrier (T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) ⋙ T.functor) := by
  obtain ⟨φ', hφ', -⟩ := h
  refine ⟨NatIso.ofComponents (fun c => φ (F.obj c) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier) ≪≫
    (φ' c (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).symm) fun {c c'} f => ?_⟩
  have h₁ := hφ (F.map f) (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))
  have h₂ := hφ' f (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))
  have h₃ : T₂₃.functor.map (Prod.mkHom (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))) = 𝟙 _ :=
    T₂₃.functor.map_id (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)
  rw [h₃] at h₁ h₂
  exact comp_inv_natural h₁ h₂

end Associative

/-- Isomorphisms `c₁ ⊠ (c₂ ⊠ c₃) ≅ (c₁ ⊠ c₂) ⊠ c₃` that are compatible with tensor products and
units, but not natural, do not make an associativity constraint. -/
theorem exists_tensor_isos_not_isAssociative :
    ∃ (C : FinTensorCat.{0, 0, 1} ℝ) (_ : IsSemisimple C.carrier)
      (T₁₂ : FinTensorCat.Product C (FinTensorCat.vect ℝ) C)
      (T₂₃ : FinTensorCat.Product (FinTensorCat.vect ℝ) (FinTensorCat.vect ℝ) (FinTensorCat.vect ℝ))
      (T T' : FinTensorCat.Product C (FinTensorCat.vect ℝ) C),
      (∃ φ : ∀ c₁ c₂ c₃, T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
          T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃),
        (∀ c₁ c₁' c₂ c₂' c₃ c₃',
          μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
              T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
                (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
            ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
              μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
                T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))) ∧
        ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ε T₂₃.functor)) ≫
            (φ (𝟙_ C.carrier) (𝟙_ _) (𝟙_ _)).hom =
          ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ _)))) ∧
      ¬ T₁₂.IsAssociative T₂₃ T T' := by
  obtain ⟨C, hC, F, _, _, hF, ⟨e, heμ, heε⟩, h⟩ := exists_tensor_isos_not_natural
  let U := C.rightUnitProduct
  let V := (FinTensorCat.vect ℝ).rightUnitProduct
  obtain ⟨T', φ, hφ, hμ, hε⟩ := U.exists_isAssociative V U
  refine ⟨C, hC, precomp U F hF, V, U, T',
    ⟨fun c v w => U.functor.mapIso (Iso.prod (e c).symm (Iso.refl (V.functor.obj (v, w)))) ≪≫
      φ (F.obj c) v w, fun c c' v v' w w' => ?_, ?_⟩, fun h' => ?_⟩
  · exact tensor_associative_precomp φ hφ F e heμ hμ c c' v v' w w'
  · exact unit_associative_precomp φ hφ F e heε hε
  · obtain ⟨ψ, hψ, -⟩ := C.rightUnitProduct_isRightUnit
    obtain ⟨i⟩ := nonempty_iso_of_isAssociative_precomp φ hφ F hF h'
    let j : Prod.sectL C.carrier (V.functor.obj (𝟙_ _, 𝟙_ _)) ⋙ U.functor ≅ 𝟭 C.carrier :=
      NatIso.ofComponents (fun c => U.functor.mapIso (Iso.prod (Iso.refl c)
        (Functor.Monoidal.εIso V.functor).symm) ≪≫ ψ c) fun {c c'} f => by
          let n := (Functor.Monoidal.εIso V.functor).inv
          change U.functor.map (Prod.mkHom f (𝟙 _)) ≫ U.functor.map (Prod.mkHom (𝟙 c') n) ≫
            (ψ c').hom = (U.functor.map (Prod.mkHom (𝟙 c) n) ≫ (ψ c).hom) ≫ f
          rw [Category.assoc, ← hψ, ← U.functor.map_comp_assoc, ← U.functor.map_comp_assoc]
          congr 2
          ext <;> simp
    exact h.false (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F j.symm ≪≫ i ≪≫ j)

open ProductConstraints

attribute [local instance] sectLMonoidal inverseAssociatorMonoidal

section Insertion

variable (A : Type*) [Category* A] [MonoidalCategory A] {B : Type*} [Category* B]
  [MonoidalCategory B] (G : B × B ⥤ B) [G.Monoidal]

/-- The functors `a ↦ (a, G (1, 1))` and `a ↦ (a, 1)` are isomorphic. -/
def insertionIso : Prod.sectL A (𝟙_ (B × B)) ⋙ (𝟭 A).prod G ≅ Prod.sectL A (𝟙_ B) :=
  NatIso.ofComponents (fun a => Iso.prod (Iso.refl a) (Functor.Monoidal.εIso G).symm)
    fun {a a'} f => Prod.hom_ext (show f ≫ 𝟙 a' = 𝟙 a ≫ f by simp)
      (show G.map (𝟙 (𝟙_ B, 𝟙_ B)) ≫ (Functor.Monoidal.εIso G).inv =
        (Functor.Monoidal.εIso G).inv ≫ 𝟙 (𝟙_ B) by simp)

/-- The isomorphism of `a ↦ (a, G (1, 1))` and `a ↦ (a, 1)` is monoidal. -/
theorem isMonoidal_insertionIso : NatTrans.IsMonoidal (insertionIso A G).hom where
  unit := Prod.hom_ext
    (show (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A)) ≫ 𝟙 (𝟙_ A) = 𝟙 (𝟙_ A) by simp)
    (show (ε G ≫ G.map (𝟙 (𝟙_ B, 𝟙_ B))) ≫ (Functor.Monoidal.εIso G).inv = 𝟙 (𝟙_ B) by simp)
  tensor X Y := Prod.hom_ext
    (show (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) by simp)
    (show (μ G (𝟙_ B, 𝟙_ B) (𝟙_ B, 𝟙_ B) ≫ G.map (λ_ (𝟙_ (B × B))).hom) ≫ η G =
        (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ B)).hom by
      rw [Functor.Monoidal.map_leftUnitor, MonoidalCategory.tensorHom_def]
      simp)

variable {A}

/-- If a functor with a monoidal section is isomorphic to two monoidal functors that differ by `F`,
then `F` is isomorphic to the identity as a monoidal functor. -/
theorem exists_monoidal_iso (S : A ⥤ B) [S.Monoidal] (G K : B ⥤ A) [G.Monoidal] [K.Monoidal]
    (F : A ⥤ A) [F.Monoidal] (i : G ≅ K) (i' : G ≅ K ⋙ F) (σ : S ⋙ G ≅ 𝟭 A)
    [NatTrans.IsMonoidal i.hom] [NatTrans.IsMonoidal i'.hom] [NatTrans.IsMonoidal σ.hom] :
    ∃ θ : F ≅ 𝟭 A, NatTrans.IsMonoidal θ.hom :=
  ⟨F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight σ.symm F ≪≫ Functor.associator S G F ≪≫
      Functor.isoWhiskerLeft S (Functor.isoWhiskerRight i F ≪≫ i'.symm) ≪≫ σ,
    inferInstanceAs (NatTrans.IsMonoidal (F.leftUnitor.inv ≫ Functor.whiskerRight σ.inv F ≫
      (Functor.associator S G F).hom ≫
        Functor.whiskerLeft S (Functor.whiskerRight i.hom F ≫ i'.inv) ≫ σ.hom))⟩

end Insertion

/-- An isomorphism of the two functors of three variables does not make an associativity
constraint. -/
theorem exists_iso_not_isAssociative :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : IsSemisimple C.carrier)
      (T₁₂ : FinTensorCat.Product C (FinTensorCat.vect ℚ) C)
      (T₂₃ : FinTensorCat.Product (FinTensorCat.vect ℚ) (FinTensorCat.vect ℚ) (FinTensorCat.vect ℚ))
      (T T' : FinTensorCat.Product C (FinTensorCat.vect ℚ) C),
      Nonempty ((𝟭 C.carrier).prod T₂₃.functor ⋙ T.functor ≅
        prod.inverseAssociator C.carrier (FinTensorCat.vect ℚ).carrier
          (FinTensorCat.vect ℚ).carrier ⋙ T₁₂.functor.prod (𝟭 _) ⋙ T'.functor) ∧
        ¬ T₁₂.IsAssociative T₂₃ T T' := by
  obtain ⟨C, hC, F, _, _, hF, ⟨e⟩, h⟩ := exists_iso_not_isMonoidal
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨V, -⟩ := (FinTensorCat.vect ℚ).exists_product_isRightUnit
  obtain ⟨T', hT'⟩ := U.exists_isAssociative V U
  obtain ⟨i, hi⟩ := (isAssociative_iff U V U T').1 hT'
  refine ⟨C, hC, U, V, U, postcomp T' F hF, ⟨i ≪≫ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ e.symm⟩, fun h' => ?_⟩
  obtain ⟨i', hi'⟩ := (isAssociative_iff U V U (postcomp T' F hF)).1 h'
  obtain ⟨j, hj⟩ := (isRightUnit_iff U).1 hU
  let A := prod.inverseAssociator C.carrier (FinTensorCat.vect ℚ).carrier
    (FinTensorCat.vect ℚ).carrier
  let P := U.functor.prod (𝟭 (FinTensorCat.vect ℚ).carrier)
  let i'' : (𝟭 C.carrier).prod V.functor ⋙ U.functor ≅ A ⋙ P ⋙ T'.functor ⋙ F := i'
  have hi'' : NatTrans.IsMonoidal i''.hom := hi'
  let α : A ⋙ P ⋙ T'.functor ⋙ F ≅ (A ⋙ P ⋙ T'.functor) ⋙ F :=
    Functor.isoWhiskerLeft A (Functor.associator P T'.functor F).symm ≪≫
      (Functor.associator A (P ⋙ T'.functor) F).symm
  have hα : NatTrans.IsMonoidal α.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft A
      (Functor.associator P T'.functor F).inv ≫ (Functor.associator A (P ⋙ T'.functor) F).inv))
  have hiα : NatTrans.IsMonoidal (i'' ≪≫ α).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (i''.hom ≫ α.hom))
  let S := Prod.sectL C.carrier
    (𝟙_ ((FinTensorCat.vect ℚ).carrier × (FinTensorCat.vect ℚ).carrier))
  let Q := (𝟭 C.carrier).prod V.functor
  let κ := insertionIso C.carrier V.functor
  have hκ : NatTrans.IsMonoidal κ.hom := isMonoidal_insertionIso C.carrier V.functor
  let σ : S ⋙ Q ⋙ U.functor ≅ 𝟭 C.carrier :=
    (Functor.associator S Q U.functor).symm ≪≫ Functor.isoWhiskerRight κ U.functor ≪≫ j
  have hσ : NatTrans.IsMonoidal σ.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator S Q U.functor).inv ≫
      Functor.whiskerRight κ.hom U.functor ≫ j.hom))
  obtain ⟨θ, hθ⟩ := exists_monoidal_iso S _ _ F i (i'' ≪≫ α) σ
  exact h θ fun X Y => (hθ.tensor X Y).trans (Category.comp_id _)

end Checks.ConstraintClauses
