import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.TensorCat.ProdBraidedUnit

/-!
# The two variables of a functor exhibiting a Deligne product

Let `T : M × M' ⥤ P` be a functor of two variables between monoidal categories.

* `TensorCat.fstFunctor T : M ⥤ P` is the functor `x ↦ T (x, 𝟙)` and
  `TensorCat.sndFunctor T : M' ⥤ P` is the functor `y ↦ T (𝟙, y)`.  They are monoidal when `T`
  is, and braided when `T` is braided for the product braiding.
* When `T` exhibits a Deligne product they are additive and linear
  (`TensorCat.IsDeligneProduct.additive_fstFunctor` and its companions).
* `TensorCat.fstFunctorProdIso F F' T`, `TensorCat.sndFunctorProdIso F F' T`: for monoidal
  functors `F` and `F'`, the functors `b ↦ T (F b, 𝟙)` and `b ↦ T (𝟙, F' b)` are the two
  variables of `(b, b') ↦ T (F b, F' b')`, by monoidal isomorphisms.
* `TensorCat.IsDeligneProduct.eq_zero_of_forall_left_eq_zero`,
  `TensorCat.IsDeligneProduct.exists_eq_map_of_forall_eq_smul_left`,
  `TensorCat.IsDeligneProduct.eq_of_map_eq_left`: the morphisms `T (X, Y) ⟶ T (X', Y')` when
  the morphisms `X ⟶ X'` are the multiples of one morphism; the mirror images of the results
  of `Canon.Lemmas.DeligneProduct.FirstVariable`.
-/

open CategoryTheory MonoidalCategory TensorProduct
open CategoryTheory.Functor.LaxMonoidal

universe w v v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TensorCat

section Mirror

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- In a Deligne product there is no non-zero morphism `T (X, Y) ⟶ T (X', Y')` when there is
no non-zero morphism `X ⟶ X'`. -/
theorem IsDeligneProduct.eq_zero_of_forall_left_eq_zero (hT : IsDeligneProduct k T) {X X' : C}
    {Y Y' : D} (h0 : ∀ f : X ⟶ X', f = 0) (q : T.obj (X, Y) ⟶ T.obj (X', Y')) : q = 0 := by
  obtain ⟨e, -⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective q
  have ht : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul f g => rw [h0 f, TensorProduct.zero_tmul]
    | add s t hs ht => rw [hs, ht, add_zero]
  rw [ht, map_zero]

/-- In a Deligne product, when every morphism `X ⟶ X'` is a multiple of `f₀`, every morphism
`T (X, Y) ⟶ T (X', Y')` is `T (f₀, g)` for a morphism `g : Y ⟶ Y'`. -/
theorem IsDeligneProduct.exists_eq_map_of_forall_eq_smul_left (hT : IsDeligneProduct k T)
    {X X' : C} {Y Y' : D} (f₀ : X ⟶ X') (h : ∀ f : X ⟶ X', ∃ a : k, f = a • f₀)
    (q : T.obj (X, Y) ⟶ T.obj (X', Y')) : ∃ g : Y ⟶ Y', q = T.map (Prod.mkHom f₀ g) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective q
  have ht : ∃ g : Y ⟶ Y', t = f₀ ⊗ₜ[k] g := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul f g =>
      obtain ⟨a, rfl⟩ := h f
      exact ⟨a • g, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
    | add s t hs ht =>
      obtain ⟨g, rfl⟩ := hs
      obtain ⟨g', rfl⟩ := ht
      exact ⟨g + g', (TensorProduct.tmul_add _ _ _).symm⟩
  obtain ⟨g, rfl⟩ := ht
  exact ⟨g, he f₀ g⟩

/-- In a Deligne product, `T (f₀, g) = T (f₀, g')` for a non-zero morphism `f₀` only if
`g = g'`. -/
theorem IsDeligneProduct.eq_of_map_eq_left (hT : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    {f₀ : X ⟶ X'} {g g' : Y ⟶ Y'} (hf : f₀ ≠ 0)
    (h : T.map (Prod.mkHom f₀ g) = T.map (Prod.mkHom f₀ g')) : g = g' := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  rw [← he, ← he] at h
  have h1 : f₀ ⊗ₜ[k] (g - g') = 0 := by
    rw [TensorProduct.tmul_sub, e.injective h, sub_self]
  rcases (tmul_eq_zero_iff _ _).1 h1 with h2 | h2
  · exact absurd h2 hf
  · exact sub_eq_zero.1 h2

end Mirror

section Functors

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {M' : Type u₂} [Category.{v₂} M'] [MonoidalCategory M']
  {P : Type u₃} [Category.{v₃} P] (T : M × M' ⥤ P)

/-- The first variable `x ↦ T (x, 𝟙)` of a functor `T` of two variables. -/
def fstFunctor : M ⥤ P :=
  Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M')) ⋙ T

/-- The second variable `y ↦ T (𝟙, y)` of a functor `T` of two variables. -/
def sndFunctor : M' ⥤ P :=
  Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M') ⋙ T

omit [MonoidalCategory M] in
/-- The first variable of `T` takes an object `x` to `T (x, 𝟙)`. -/
@[simp]
theorem fstFunctor_obj (x : M) : (fstFunctor T).obj x = T.obj (x, 𝟙_ M') :=
  rfl

omit [MonoidalCategory M] in
/-- The first variable of `T` takes a morphism `f` to `T (f, 𝟙)`. -/
@[simp]
theorem fstFunctor_map {x x' : M} (f : x ⟶ x') :
    (fstFunctor T).map f = T.map (Prod.mkHom f (𝟙 (𝟙_ M'))) :=
  rfl

omit [MonoidalCategory M'] in
/-- The second variable of `T` takes an object `y` to `T (𝟙, y)`. -/
@[simp]
theorem sndFunctor_obj (y : M') : (sndFunctor T).obj y = T.obj (𝟙_ M, y) :=
  rfl

omit [MonoidalCategory M'] in
/-- The second variable of `T` takes a morphism `g` to `T (𝟙, g)`. -/
@[simp]
theorem sndFunctor_map {y y' : M'} (g : y ⟶ y') :
    (sndFunctor T).map g = T.map (Prod.mkHom (𝟙 (𝟙_ M)) g) :=
  rfl

variable [MonoidalCategory P] [T.Monoidal]

/-- The first variable of a monoidal functor of two variables is monoidal. -/
instance fstFunctor.monoidal : (fstFunctor T).Monoidal :=
  letI := Functor.constUnitMonoidalB M (D := M')
  inferInstanceAs (Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M')) ⋙ T).Monoidal

/-- The second variable of a monoidal functor of two variables is monoidal. -/
instance sndFunctor.monoidal : (sndFunctor T).Monoidal :=
  letI := Functor.constUnitMonoidalB M' (D := M)
  inferInstanceAs (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M') ⋙ T).Monoidal

/-- The tensorator of the first variable of `T`: that of `T` followed by the image of the
unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of the second factor. -/
theorem μ_fstFunctor (x x' : M) :
    μ (fstFunctor T) x x' =
      μ T (x, 𝟙_ M') (x', 𝟙_ M') ≫ T.map (Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ M')).hom) := by
  let _ := Functor.constUnitMonoidalB M (D := M')
  have key : μ (Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M'))) x x' =
      Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ M')).hom := by
    ext <;> simp
    rfl
  change μ T _ _ ≫ T.map (μ (Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M'))) x x') = _
  rw [key]
  rfl

/-- The tensorator of the second variable of `T`: that of `T` followed by the image of the
unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of the first factor. -/
theorem μ_sndFunctor (y y' : M') :
    μ (sndFunctor T) y y' =
      μ T (𝟙_ M, y) (𝟙_ M, y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ M)).hom (𝟙 (y ⊗ y'))) := by
  let _ := Functor.constUnitMonoidalB M' (D := M)
  have key : μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) y y' =
      Prod.mkHom (λ_ (𝟙_ M)).hom (𝟙 (y ⊗ y')) := by
    ext <;> simp
    rfl
  change μ T _ _ ≫ T.map (μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) y y') = _
  rw [key]
  rfl

/-- The unit comparison of the first variable of `T` is that of `T`. -/
theorem ε_fstFunctor : ε (fstFunctor T) = ε T := by
  let _ := Functor.constUnitMonoidalB M (D := M')
  have key : ε (Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M'))) = 𝟙 _ := by
    ext <;> simp
    rfl
  change ε T ≫ T.map (ε (Functor.prod' (𝟭 M) ((Functor.const M).obj (𝟙_ M')))) = _
  rw [key, T.map_id, Category.comp_id]

/-- The unit comparison of the second variable of `T` is that of `T`. -/
theorem ε_sndFunctor : ε (sndFunctor T) = ε T := by
  let _ := Functor.constUnitMonoidalB M' (D := M)
  have key : ε (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) = 𝟙 _ := by
    ext <;> simp
    rfl
  change ε T ≫ T.map (ε (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M'))) = _
  rw [key, T.map_id, Category.comp_id]

end Functors

section Braided

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] [BraidedCategory M]
  {M' : Type u₂} [Category.{v₂} M'] [MonoidalCategory M'] [BraidedCategory M']
  {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P] [BraidedCategory P]
  (T : M × M' ⥤ P) [T.Monoidal] [Fact (IsProdBraided T)]

/-- The first variable of a functor that is braided for the product braiding is braided. -/
instance fstFunctor.braided : (fstFunctor T).Braided where
  braided :=
    letI := Functor.constUnitMonoidalB M (D := M')
    (prodConstCompBraided (𝟭 M) T Fact.out).braided

/-- The second variable of a functor that is braided for the product braiding is braided. -/
instance sndFunctor.braided : (sndFunctor T).Braided where
  braided := fun X Y => by
    let _ := Functor.constUnitMonoidalB M' (D := M)
    have key : μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) X Y ≫
        (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')).map (β_ X Y).hom =
        Prod.mkHom (β_ (𝟙_ M) (𝟙_ M)).hom (β_ X Y).hom ≫
          μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) Y X := by
      ext
      · simp only [CategoryTheory.prod_comp_fst, Functor.prod'_μ_fst, Functor.prod'_map,
          Functor.const_obj_map, Prod.mkHom, braiding_tensorUnit_left]
        change (λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M) =
          ((λ_ (𝟙_ M)).hom ≫ (ρ_ (𝟙_ M)).inv) ≫ (λ_ (𝟙_ M)).hom
        rw [unitors_equal, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
      · simp
    have h3 := (Fact.out : IsProdBraided T) (𝟙_ M) (𝟙_ M) X Y
    change (μ T (𝟙_ M, X) (𝟙_ M, Y) ≫
        T.map (μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) X Y)) ≫
      T.map ((Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')).map (β_ X Y).hom) =
      (β_ (T.obj (𝟙_ M, X)) (T.obj (𝟙_ M, Y))).hom ≫ μ T (𝟙_ M, Y) (𝟙_ M, X) ≫
        T.map (μ (Functor.prod' ((Functor.const M').obj (𝟙_ M)) (𝟭 M')) Y X)
    rw [Category.assoc, ← T.map_comp, key, T.map_comp, reassoc_of% h3]

end Braided

section Linear

variable {k : Type w} [Field k]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {T : M × M' ⥤ P}

omit [MonoidalCategory M] in
/-- The first variable of a functor exhibiting a Deligne product is additive. -/
theorem IsDeligneProduct.additive_fstFunctor (hT : IsDeligneProduct k T) :
    (fstFunctor T).Additive :=
  hT.additive_prod'_const_comp (𝟭 M) (𝟙_ M')

omit [MonoidalCategory M] in
/-- The first variable of a functor exhibiting a Deligne product is linear. -/
theorem IsDeligneProduct.linear_fstFunctor (hT : IsDeligneProduct k T) :
    haveI := hT.additive_fstFunctor
    (fstFunctor T).Linear k :=
  hT.linear_prod'_const_comp (𝟭 M) (𝟙_ M')

omit [MonoidalCategory M'] in
/-- The second variable of a functor exhibiting a Deligne product is additive. -/
theorem IsDeligneProduct.additive_sndFunctor (hT : IsDeligneProduct k T) :
    (sndFunctor T).Additive := by
  refine ⟨fun {y y'} {g g'} => ?_⟩
  obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ M) (𝟙_ M) y y'
  exact map_add_right_of_tmul e.toLinearMap he _ _ _

omit [MonoidalCategory M'] in
/-- The second variable of a functor exhibiting a Deligne product is linear. -/
theorem IsDeligneProduct.linear_sndFunctor (hT : IsDeligneProduct k T) :
    haveI := hT.additive_sndFunctor
    (sndFunctor T).Linear k := by
  have := hT.additive_sndFunctor
  refine ⟨fun {y y'} g a => ?_⟩
  obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ M) (𝟙_ M) y y'
  exact map_smul_right_of_tmul e.toLinearMap he _ _ _

end Linear

section UnitIso

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {M' : Type u₂} [Category.{v₂} M'] [MonoidalCategory M']
  {P : Type u₃} [Category.{v₃} P]
  (F : B ⥤ M) (F' : B ⥤ M') (T : M × M' ⥤ P)

/-- For monoidal functors `F` and `F'`, the functor `b ↦ T (F b, 𝟙)` is the first variable of
`(b, b') ↦ T (F b, F' b')`, by the unit isomorphism `𝟙 ≅ F' 𝟙` of `F'`. -/
def fstFunctorProdIso [F'.Monoidal] : F ⋙ fstFunctor T ≅ fstFunctor (F.prod F' ⋙ T) :=
  NatIso.ofComponents
    (fun b => T.mapIso (Iso.prod (Iso.refl (F.obj b)) (Functor.Monoidal.εIso F')))
    (fun {b c} f => by
      change T.map (Prod.mkHom (F.map f) (𝟙 _)) ≫ T.map (Prod.mkHom (𝟙 _) (ε F')) =
        T.map (Prod.mkHom (𝟙 _) (ε F')) ≫ T.map (Prod.mkHom (F.map f) (F'.map (𝟙 _)))
      rw [← T.map_comp, ← T.map_comp]
      congr 1
      ext <;> simp)

/-- For monoidal functors `F` and `F'`, the functor `b ↦ T (𝟙, F' b)` is the second variable of
`(b, b') ↦ T (F b, F' b')`, by the unit isomorphism `𝟙 ≅ F 𝟙` of `F`. -/
def sndFunctorProdIso [F.Monoidal] : F' ⋙ sndFunctor T ≅ sndFunctor (F.prod F' ⋙ T) :=
  NatIso.ofComponents
    (fun b => T.mapIso (Iso.prod (Functor.Monoidal.εIso F) (Iso.refl (F'.obj b))))
    (fun {b c} f => by
      change T.map (Prod.mkHom (𝟙 _) (F'.map f)) ≫ T.map (Prod.mkHom (ε F) (𝟙 _)) =
        T.map (Prod.mkHom (ε F) (𝟙 _)) ≫ T.map (Prod.mkHom (F.map (𝟙 _)) (F'.map f))
      rw [← T.map_comp, ← T.map_comp]
      congr 1
      ext <;> simp)

omit [MonoidalCategory M] in
/-- The component at `b` of the isomorphism of the first variables is the image under `T` of the
identity of `F b` and the unit morphism of `F'`. -/
@[simp]
theorem fstFunctorProdIso_hom_app [F'.Monoidal] (b : B) :
    (fstFunctorProdIso F F' T).hom.app b = T.map (Prod.mkHom (𝟙 (F.obj b)) (ε F')) :=
  rfl

omit [MonoidalCategory M'] in
/-- The component at `b` of the isomorphism of the second variables is the image under `T` of the
unit morphism of `F` and the identity of `F' b`. -/
@[simp]
theorem sndFunctorProdIso_hom_app [F.Monoidal] (b : B) :
    (sndFunctorProdIso F F' T).hom.app b = T.map (Prod.mkHom (ε F) (𝟙 (F'.obj b))) :=
  rfl

variable [MonoidalCategory P] [F.Monoidal] [F'.Monoidal] [T.Monoidal]

omit [MonoidalCategory M'] [MonoidalCategory P] [F'.Monoidal] [T.Monoidal] in
/-- The unit comparison and the tensorator of a monoidal functor agree on the unit object. -/
theorem leftUnitor_hom_comp_ε :
    (λ_ (𝟙_ M)).hom ≫ ε F = (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ B) (𝟙_ B) ≫ F.map (λ_ (𝟙_ B)).hom := by
  have h := Functor.LaxMonoidal.left_unitality F (𝟙_ B)
  rw [tensorHom_def', Category.assoc, ← h, leftUnitor_naturality]

/-- The isomorphism `fstFunctorProdIso` is monoidal. -/
instance fstFunctorProdIso_isMonoidal : NatTrans.IsMonoidal (fstFunctorProdIso F F' T).hom where
  unit := by
    change (ε (fstFunctor T) ≫ (fstFunctor T).map (ε F)) ≫
      T.map (Prod.mkHom (𝟙 (F.obj (𝟙_ B))) (ε F')) = ε (fstFunctor (F.prod F' ⋙ T))
    rw [ε_fstFunctor, ε_fstFunctor]
    change (ε T ≫ T.map (Prod.mkHom (ε F) (𝟙 _))) ≫ T.map (Prod.mkHom (𝟙 _) (ε F')) =
      ε T ≫ T.map (Prod.mkHom (ε F) (ε F'))
    rw [Category.assoc, ← T.map_comp]
    congr 2
    ext <;> simp
  tensor b c := by
    simp only [Functor.LaxMonoidal.comp_μ, μ_fstFunctor, fstFunctor_map, fstFunctor_obj,
      fstFunctorProdIso_hom_app, Functor.comp_obj, Functor.comp_map, Functor.prod_obj,
      Functor.prod_map, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp, ← T.map_comp, ← T.map_comp,
      ← T.map_comp]
    congr 2
    ext
    · simp
    · simp only [CategoryTheory.prod_comp_snd, prodMonoidal_tensorHom, Prod.mkHom,
        Functor.prod_μ_snd]
      rw [Category.id_comp]
      exact leftUnitor_hom_comp_ε F'

/-- The isomorphism `sndFunctorProdIso` is monoidal. -/
instance sndFunctorProdIso_isMonoidal : NatTrans.IsMonoidal (sndFunctorProdIso F F' T).hom where
  unit := by
    change (ε (sndFunctor T) ≫ (sndFunctor T).map (ε F')) ≫
      T.map (Prod.mkHom (ε F) (𝟙 (F'.obj (𝟙_ B)))) = ε (sndFunctor (F.prod F' ⋙ T))
    rw [ε_sndFunctor, ε_sndFunctor]
    change (ε T ≫ T.map (Prod.mkHom (𝟙 _) (ε F'))) ≫ T.map (Prod.mkHom (ε F) (𝟙 _)) =
      ε T ≫ T.map (Prod.mkHom (ε F) (ε F'))
    rw [Category.assoc, ← T.map_comp]
    congr 2
    ext <;> simp
  tensor b c := by
    simp only [Functor.LaxMonoidal.comp_μ, μ_sndFunctor, sndFunctor_map, sndFunctor_obj,
      sndFunctorProdIso_hom_app, Functor.comp_obj, Functor.comp_map, Functor.prod_obj,
      Functor.prod_map, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp, ← T.map_comp, ← T.map_comp,
      ← T.map_comp]
    congr 2
    ext
    · simp only [CategoryTheory.prod_comp_fst, prodMonoidal_tensorHom, Prod.mkHom,
        Functor.prod_μ_fst]
      rw [Category.id_comp]
      exact leftUnitor_hom_comp_ε F
    · simp

end UnitIso

end TensorCat
