import Canon.CategoryTheory.Monoidal.Fusion.RepFiniteGroup

/-!
# Tests for the pieces of `Rep(G)` as a fusion category

* `RepFusion.endTensorUnitEquiv`: the scalar of an endomorphism of the trivial representation. It is
  multiplicative, sends `c • 𝟙` to `c`, and every endomorphism is multiplication by its scalar.
* `RepFusion.underlyingModule`: the vector space of a representation; on morphisms it is the
  underlying linear map, it is faithful, and it sends the unit to a line.
* `RepFusion.regularRep`: `K[H]` with `g · e_h = e_{gh}`; its dimension is `|H|`, and it is not the
  trivial representation on `K[H]` unless `H` is trivial.
* `RepFusion.biprodBiproductIso`: the regrouping `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`; the summand `S a` goes
  to the summand of index `a`, the summand `T b` to the summand of index `m + b`, by identities.
-/

noncomputable section

universe u v

namespace RepFusionSanity

open CategoryTheory MonoidalCategory Limits RepFusion

section Unit

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The identity of the trivial representation has scalar `1`. -/
theorem endTensorUnitEquiv_one : endTensorUnitEquiv k G (𝟙 (𝟙_ (FDRep k G))) = 1 :=
  rfl

/-- The scalar of `c • 𝟙` is `c`. -/
theorem endTensorUnitEquiv_smul_id (c : k) :
    endTensorUnitEquiv k G (c • 𝟙 (𝟙_ (FDRep k G))) = c :=
  (endTensorUnitEquiv k G).apply_symm_apply c

/-- Every endomorphism of the trivial representation `k` is multiplication by its scalar. -/
theorem hom_apply (f : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G)) (x : k) :
    f.hom.hom.hom x = endTensorUnitEquiv k G f * x := by
  have h := congrArg (fun g : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G) => g.hom.hom.hom x)
    ((endTensorUnitEquiv k G).symm_apply_apply f)
  exact h.symm

/-- The scalar is multiplicative: composition of endomorphisms is the product in `k`. -/
theorem endTensorUnitEquiv_comp (f g : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G)) :
    endTensorUnitEquiv k G (f ≫ g) = endTensorUnitEquiv k G g * endTensorUnitEquiv k G f :=
  hom_apply k G g _

/-- Distinct scalars give distinct endomorphisms: `End(𝟙)` is not zero. -/
theorem id_ne_zero : (𝟙 (𝟙_ (FDRep k G)) : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G)) ≠ 0 := fun h =>
  one_ne_zero (α := k) (by
    have := congrArg (endTensorUnitEquiv k G) h
    rwa [endTensorUnitEquiv_one, map_zero] at this)

end Unit

section Underlying

variable {K : Type u} [Field K] {H : Type u} [Group H]

/-- On morphisms `underlyingModule` is the underlying linear map. -/
theorem underlyingModule_map_apply {V W : FDRep K H} (f : V ⟶ W) (x : underlyingModule.obj V) :
    (underlyingModule.map f).hom x = f.hom.hom.hom x :=
  rfl

/-- `underlyingModule` forgets the action and then the finiteness: on objects it is the carrier
module of the representation. -/
theorem underlyingModule_obj (V : FDRep K H) : underlyingModule.obj V = V.V.obj :=
  rfl

/-- A morphism of representations is determined by its underlying linear map. -/
theorem faithful_underlyingModule : (underlyingModule (K := K) (H := H)).Faithful :=
  inferInstance

/-- The trivial representation has a one-dimensional underlying space. -/
theorem finrank_underlyingModule_unit :
    Module.finrank K (underlyingModule.obj (𝟙_ (FDRep K H))) = 1 :=
  Module.finrank_self K

/-- The underlying space of the representation on `V` given by `ρ` is `V`. -/
theorem finrank_underlyingModule_of {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K H V) :
    Module.finrank K (underlyingModule.obj (FDRep.of ρ)) = Module.finrank K V :=
  rfl

end Underlying

section Regular

variable (K : Type u) [Field K] (H : Type u) [Group H] [Finite H]

/-- In the regular representation, `g` sends the basis vector `e_h` to `e_{gh}`. -/
theorem regularRep_ρ_single (g h : H) :
    (regularRep K H).ρ g (MonoidAlgebra.single h (1 : K)) = MonoidAlgebra.single (g * h) (1 : K) :=
  Representation.ofMulAction_single g h 1

/-- `regularRep` is Mathlib's left regular representation, as an object of `Rep(H)`. -/
theorem regularRep_ρ : (regularRep K H).ρ = Representation.leftRegular K H :=
  rfl

/-- The regular representation has dimension `|H|`. -/
theorem finrank_regularRep :
    Module.finrank K (underlyingModule.obj (regularRep K H)) = Nat.card H := by
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact (MonoidAlgebra.coeffLinearEquiv K).finrank_eq.trans
    (Module.finrank_finsupp_self (R := K) (ι := H))

/-- For a nontrivial group the regular representation is not a trivial one: some element moves a
basis vector. -/
theorem exists_regularRep_ρ_ne [Nontrivial H] :
    ∃ (g : H) (x : (regularRep K H).V), (regularRep K H).ρ g x ≠ x := by
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  refine ⟨g, MonoidAlgebra.single 1 (1 : K), fun h => hg ?_⟩
  rw [regularRep_ρ_single, mul_one] at h
  exact Finsupp.single_left_injective (one_ne_zero (α := K)) (congrArg MonoidAlgebra.coeff h)

end Regular

section Regroup

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  {m n : ℕ} (S : Fin m → C) (T : Fin n → C)

/-- The summand `S a` of the first block goes identically to the summand of index `a`. -/
theorem ι_inl_biprodBiproductIso (a : Fin m) :
    biproduct.ι S a ≫ biprod.inl ≫ (biprodBiproductIso S T).hom =
      eqToHom (by simp) ≫ biproduct.ι (sumFam S T ∘ finSumFinEquiv.symm) (Fin.castAdd n a) := by
  have h : biproduct.ι S a ≫ biprod.inl ≫ (biprodBiproductSumIso S T).hom =
      biproduct.ι (sumFam S T) (Sum.inl a) := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [biprodBiproductSumIso]
  simp only [biprodBiproductIso, Iso.trans_hom, biproduct.whiskerEquiv_hom]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (biproduct.ι S a), h, biproduct.ι_desc]
  rfl

/-- The summand `T b` of the second block goes identically to the summand of index `m + b`. -/
theorem ι_inr_biprodBiproductIso (b : Fin n) :
    biproduct.ι T b ≫ biprod.inr ≫ (biprodBiproductIso S T).hom =
      eqToHom (by simp) ≫ biproduct.ι (sumFam S T ∘ finSumFinEquiv.symm) (Fin.natAdd m b) := by
  have h : biproduct.ι T b ≫ biprod.inr ≫ (biprodBiproductSumIso S T).hom =
      biproduct.ι (sumFam S T) (Sum.inr b) := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [biprodBiproductSumIso]
  simp only [biprodBiproductIso, Iso.trans_hom, biproduct.whiskerEquiv_hom]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (biproduct.ι T b), h, biproduct.ι_desc]
  rfl

/-- The first block does not meet the summands of the second: its image projects to zero on each
index `m + b`. -/
theorem ι_inl_biprodBiproductIso_π_natAdd (a : Fin m) (b : Fin n) :
    biproduct.ι S a ≫ biprod.inl ≫ (biprodBiproductIso S T).hom ≫
      biproduct.π (sumFam S T ∘ finSumFinEquiv.symm) (Fin.natAdd m b) = 0 := by
  have h := ι_inl_biprodBiproductIso S T a
  rw [← Category.assoc, ← Category.assoc, Category.assoc (biproduct.ι S a), h, Category.assoc,
    biproduct.ι_π_ne _ (by
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega), comp_zero]

end Regroup

end RepFusionSanity

end
