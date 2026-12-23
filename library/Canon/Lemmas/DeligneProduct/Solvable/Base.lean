import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.TensorCat.FPdimCatOne

/-!
# A Deligne product of two copies of the vector spaces

In a category tensor
equivalent to the finite-dimensional vector spaces the identity of every object is a finite sum
of morphisms through the unit object; this property passes to a multiplicative Deligne product,
and a fusion category with this property is tensor equivalent to the vector spaces.
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

omit [MonoidalCategory E] in
/-- A partition of the identity of an object through a fixed object, indexed by a finite type,
can be indexed by an initial segment of the natural numbers. -/
theorem exists_fin_sum_comp_eq_id {U Z : E} {ι : Type*} [Fintype ι] (i : ι → (U ⟶ Z))
    (p : ι → (Z ⟶ U)) (h : ∑ j, p j ≫ i j = 𝟙 Z) :
    ∃ (n : ℕ) (i' : Fin n → (U ⟶ Z)) (p' : Fin n → (Z ⟶ U)), ∑ j, p' j ≫ i' j = 𝟙 Z := by
  refine ⟨Fintype.card ι, fun j => i ((Fintype.equivFin ι).symm j),
    fun j => p ((Fintype.equivFin ι).symm j), ?_⟩
  rw [← h]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun j => rfl

/-- In a category that is tensor equivalent to the category of finite-dimensional vector
spaces the identity of every object is a finite sum of morphisms through the unit object. -/
theorem IsTensorEquivalent.exists_sum_comp_eq_id_unit
    (hC : IsTensorEquivalent k C (FGModuleCat.{w} k)) (X : C) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)), ∑ j, p j ≫ i j = 𝟙 X := by
  obtain ⟨F, _, hF, _⟩ := hC
  have := hF.additive
  let i' : Fin (Module.finrank k (F.obj X)) → (𝟙_ (FGModuleCat.{w} k) ⟶ F.obj X) :=
    fun j => (fgModuleCatBasisBicone (F.obj X)).ι j
  let p' : Fin (Module.finrank k (F.obj X)) → (F.obj X ⟶ 𝟙_ (FGModuleCat.{w} k)) :=
    fun j => (fgModuleCatBasisBicone (F.obj X)).π j
  refine ⟨_, fun j => F.preimage ((Functor.Monoidal.εIso F).inv ≫ i' j),
    fun j => F.preimage (p' j ≫ (Functor.Monoidal.εIso F).hom), ?_⟩
  apply F.map_injective
  rw [Functor.map_sum]
  simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
  rw [F.map_id]
  exact fgModuleCatBasisBicone_total (F.obj X)

/-- If the identities of the objects of two linear monoidal categories are finite sums of
morphisms through the unit objects, then so are the identities of the objects of a
multiplicative Deligne product of the two categories. -/
theorem IsMultiplicativeDeligneProduct.exists_sum_comp_eq_id_unit {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T)
    (hC : ∀ X : C, ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)),
      ∑ j, p j ≫ i j = 𝟙 X)
    (hD : ∀ Y : D, ∃ (n : ℕ) (i : Fin n → (𝟙_ D ⟶ Y)) (p : Fin n → (Y ⟶ 𝟙_ D)),
      ∑ j, p j ≫ i j = 𝟙 Y) (Z : E) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ E ⟶ Z)) (p : Fin n → (Z ⟶ 𝟙_ E)), ∑ j, p j ≫ i j = 𝟙 Z := by
  obtain ⟨n, X, Y, π, ι, hπι⟩ := hT.toIsDeligneProduct.exists_sum_comp_eq_id Z
  choose n₁ i₁ p₁ h₁ using fun a => hC (X a)
  choose n₂ i₂ p₂ h₂ using fun a => hD (Y a)
  obtain ⟨u⟩ := hT.unit
  have key : ∀ a, ∑ j, ∑ l, (T.map (Prod.mkHom (p₁ a j) (p₂ a l)) ≫ u.hom) ≫
      (u.inv ≫ T.map (Prod.mkHom (i₁ a j) (i₂ a l))) = 𝟙 (T.obj (X a, Y a)) := by
    intro a
    have e : ∀ j l, (T.map (Prod.mkHom (p₁ a j) (p₂ a l)) ≫ u.hom) ≫
        (u.inv ≫ T.map (Prod.mkHom (i₁ a j) (i₂ a l))) =
          T.map (Prod.mkHom (p₁ a j ≫ i₁ a j) (p₂ a l ≫ i₂ a l)) := by
      intro j l
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact (T.map_comp _ _).symm
    calc ∑ j, ∑ l, (T.map (Prod.mkHom (p₁ a j) (p₂ a l)) ≫ u.hom) ≫
          (u.inv ≫ T.map (Prod.mkHom (i₁ a j) (i₂ a l)))
        = ∑ j, T.map (Prod.mkHom (p₁ a j ≫ i₁ a j) (∑ l, p₂ a l ≫ i₂ a l)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [hT.toIsDeligneProduct.map_mkHom_sum_right]
            exact Finset.sum_congr rfl fun l _ => e j l
      _ = T.map (Prod.mkHom (∑ j, p₁ a j ≫ i₁ a j) (∑ l, p₂ a l ≫ i₂ a l)) :=
          (hT.toIsDeligneProduct.map_mkHom_sum_left _ _ _).symm
      _ = 𝟙 (T.obj (X a, Y a)) := by
          rw [h₁ a, h₂ a]
          exact T.map_id (X a, Y a)
  refine exists_fin_sum_comp_eq_id (ι := Σ a : Fin n, Fin (n₁ a) × Fin (n₂ a))
    (fun x => u.inv ≫ T.map (Prod.mkHom (i₁ x.1 x.2.1) (i₂ x.1 x.2.2)) ≫ ι x.1)
    (fun x => π x.1 ≫ T.map (Prod.mkHom (p₁ x.1 x.2.1) (p₂ x.1 x.2.2)) ≫ u.hom) ?_
  rw [Fintype.sum_sigma, ← hπι]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  have e : ∀ j l, (π a ≫ T.map (Prod.mkHom (p₁ a j) (p₂ a l)) ≫ u.hom) ≫
      u.inv ≫ T.map (Prod.mkHom (i₁ a j) (i₂ a l)) ≫ ι a =
        π a ≫ ((T.map (Prod.mkHom (p₁ a j) (p₂ a l)) ≫ u.hom) ≫
          (u.inv ≫ T.map (Prod.mkHom (i₁ a j) (i₂ a l)))) ≫ ι a :=
    fun j l => by simp only [Category.assoc]
  simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, key a, Category.id_comp]

variable [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [IsFusion k E]

omit [IsAlgClosed k] [IsFusion k C] [IsFusion k D] in
/-- A multiplicative Deligne product of two copies of the
category of vector spaces is the category of vector spaces. -/
theorem IsMultiplicativeDeligneProduct.isTensorEquivalent_fgModuleCat {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T)
    (hC : IsTensorEquivalent k C (FGModuleCat.{w} k))
    (hD : IsTensorEquivalent k D (FGModuleCat.{w} k)) :
    IsTensorEquivalent k E (FGModuleCat.{w} k) :=
  isTensorEquivalent_fgModuleCat_of_sum_comp_eq_id
    (hT.exists_sum_comp_eq_id_unit hC.exists_sum_comp_eq_id_unit hD.exists_sum_comp_eq_id_unit)

end TensorCat
