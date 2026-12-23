/-
Natural transformations of functors on families of vector spaces, recovered from their components
at constant families.
-/
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.Basic

/-!
# Balanced transformations of functors on families of vector spaces

Let `H` and `H'` be functors on families of vector spaces indexed by a group `A`. Restricted to
the constant families at `V ⊗ W` they are balanced functors of `V` and `W` over the
representations of `A`. A natural transformation from `H` to `H'` is the same as a balanced
transformation of these restrictions.

* `ComplementaryLemmas.GradedCoinvariants.natTrans_ext_tensor`: a natural transformation is determined by
  its components at the constant families `V ⊗ W`.
* `ComplementaryLemmas.GradedCoinvariants.exists_natTrans`: every balanced transformation of the
  restrictions comes from a natural transformation. The balancing makes it commute with all
  morphisms of constant families (`ComplementaryLemmas.GradedCoinvariants.unitComponent_naturality`), and
  every family is a direct summand of a constant one.
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory

noncomputable section

variable {k : Type u} [Field k] {A : Type} {D : Type*} [Category* D]
  {H H' : (Discrete A ⥤ ModuleCat.{u} k) ⥤ D}

/-- Two natural transformations of functors on families of vector spaces are equal if they have
the same components at the constant families. -/
theorem natTrans_ext {θ θ' : H ⟶ H'}
    (h : ∀ V : ModuleCat.{u} k, θ.app ((const k A).obj V) = θ'.app ((const k A).obj V)) :
    θ = θ' := by
  ext X
  have e : ∀ θ : H ⟶ H', θ.app X =
      H.map (toConst X) ≫ θ.app ((const k A).obj (colimit X)) ≫ H'.map (ofConst X) := fun θ => by
    rw [← θ.naturality, ← Functor.map_comp_assoc, toConst_ofConst, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [e, e θ', h]

/-- Two natural transformations of functors on families of vector spaces are equal if they have
the same components at the constant families `V ⊗ W`. -/
theorem natTrans_ext_tensor {θ θ' : H ⟶ H'} (h : ∀ V W : ModuleCat.{u} k,
    θ.app ((const k A).obj (V ⊗ W)) = θ'.app ((const k A).obj (V ⊗ W))) : θ = θ' := by
  refine natTrans_ext fun V => ?_
  have e := h V (𝟙_ (ModuleCat.{u} k))
  rw [← cancel_epi (H.map ((const k A).map (ρ_ V).hom)), θ.naturality, θ'.naturality, e]

variable (η : pairingFunctor k A ⋙ (Functor.whiskeringRight _ _ _).obj H ⟶
    pairingFunctor k A ⋙ (Functor.whiskeringRight _ _ _).obj H')

/-- The component of a transformation of the restrictions at a pair of vector spaces. -/
def component (V W : ModuleCat.{u} k) :
    H.obj ((const k A).obj (V ⊗ W)) ⟶ H'.obj ((const k A).obj (V ⊗ W)) :=
  (η.app V).app W

/-- The components are natural in the first variable. -/
@[reassoc]
theorem component_left {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) :
    H.map ((const k A).map (f ▷ W)) ≫ component η V' W =
      component η V W ≫ H'.map ((const k A).map (f ▷ W)) :=
  congrArg (fun t => NatTrans.app t W) (η.naturality f)

/-- The components are natural in the second variable. -/
@[reassoc]
theorem component_right (V : ModuleCat.{u} k) {W W' : ModuleCat.{u} k} (f : W ⟶ W') :
    H.map ((const k A).map (V ◁ f)) ≫ component η V W' =
      component η V W ≫ H'.map ((const k A).map (V ◁ f)) :=
  (η.app V).naturality f

/-- The components at the pairs of a vector space and the field, as a transformation between the
restrictions to constant families. -/
def unitComponent : const k A ⋙ H ⟶ const k A ⋙ H' where
  app V := H.map ((const k A).map (ρ_ V).inv) ≫ component η V (𝟙_ (ModuleCat.{u} k)) ≫
      H'.map ((const k A).map (ρ_ V).hom)
  naturality V V' f := by
    simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
    rw [← rightUnitor_naturality, rightUnitor_inv_naturality]
    simp only [Functor.map_comp, Category.assoc]
    rw [component_left_assoc]

variable [Group A] {η}
  (hη : ∀ (V : ModuleCat.{u} k) (M : Action (ModuleCat.{u} k) A) (W : ModuleCat.{u} k),
  H.map (bal V M W).hom ≫ component η V (M.V ⊗ W) =
    component η (V ⊗ M.V) W ≫ H'.map (bal V M W).hom)

include hη

/-- The component of a balanced transformation at `(V, W)` is the one at `(V ⊗ W, k)`. -/
theorem component_eq (V W : ModuleCat.{u} k) :
    component η V W = (unitComponent η).app (V ⊗ W) := by
  have h := hη V ⟨W, 1⟩ (𝟙_ (ModuleCat.{u} k))
  have hb : (bal (A := A) V ⟨W, 1⟩ (𝟙_ (ModuleCat.{u} k))).hom =
      (const k A).map (α_ V W (𝟙_ (ModuleCat.{u} k))).hom := by
    ext a : 2
    change (V ◁ 𝟙 W) ▷ _ ≫ _ = _
    simp
  rw [hb] at h
  have h' : H.map ((const k A).map (ρ_ (V ⊗ W)).hom) ≫ component η V W =
      component η (V ⊗ W) (𝟙_ (ModuleCat.{u} k)) ≫
        H'.map ((const k A).map (ρ_ (V ⊗ W)).hom) := by
    rw [rightUnitor_tensor_hom, Functor.map_comp, Functor.map_comp, Category.assoc,
      component_right, reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp]
  change _ = H.map ((const k A).map (ρ_ (V ⊗ W)).inv) ≫
    component η (V ⊗ W) (𝟙_ (ModuleCat.{u} k)) ≫ H'.map ((const k A).map (ρ_ (V ⊗ W)).hom)
  rw [← h', ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A balanced transformation commutes with the morphism of constant families that is
`v ↦ j (v ⊗ a m)` in degree `a`, for a vector `m` of a representation and a linear map `j`. -/
theorem unitComponent_orbit {V V' : ModuleCat.{u} k} (M : Action (ModuleCat.{u} k) A) (m : M.V)
    (j : V ⊗ M.V ⟶ V') (t : (const k A).obj V ⟶ (const k A).obj V')
    (ht : ∀ a : Discrete A, t.app a = ins V ((M.ρ a.as).hom m) ≫ j) :
    H.map t ≫ (unitComponent η).app V' = (unitComponent η).app V ≫ H'.map t := by
  have e : t = (const k A).map (ins V m ≫ V ◁ (ρ_ M.V).inv) ≫
      (bal V M (𝟙_ (ModuleCat.{u} k))).inv ≫ (const k A).map ((ρ_ (V ⊗ M.V)).hom ≫ j) := by
    ext a : 2
    rw [ht, ← ins_whiskerLeft]
    change _ = (ins V m ≫ V ◁ (ρ_ M.V).inv) ≫ ((α_ V M.V (𝟙_ (ModuleCat.{u} k))).inv ≫
      (V ◁ M.ρ a.as) ▷ 𝟙_ (ModuleCat.{u} k)) ≫ (ρ_ (V ⊗ M.V)).hom ≫ j
    simp
  have h : H.map (bal V M (𝟙_ (ModuleCat.{u} k))).inv ≫
      (unitComponent η).app ((V ⊗ M.V) ⊗ 𝟙_ (ModuleCat.{u} k)) =
      (unitComponent η).app (V ⊗ M.V ⊗ 𝟙_ (ModuleCat.{u} k)) ≫
        H'.map (bal V M (𝟙_ (ModuleCat.{u} k))).inv := by
    have h := hη V M (𝟙_ (ModuleCat.{u} k))
    rw [component_eq hη, component_eq hη] at h
    rw [← Functor.mapIso_inv, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc,
      Iso.eq_comp_inv]
    exact h.symm
  have n₁ := (unitComponent η).naturality (ins V m ≫ V ◁ (ρ_ M.V).inv)
  have n₂ := (unitComponent η).naturality ((ρ_ (V ⊗ M.V)).hom ≫ j)
  simp only [Functor.comp_map] at n₁ n₂
  generalize ins V m ≫ V ◁ (ρ_ M.V).inv = x at e n₁
  generalize (ρ_ (V ⊗ M.V)).hom ≫ j = y at e n₂
  rw [e, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, n₂, reassoc_of% h, reassoc_of% n₁]

/-- A balanced transformation commutes with all morphisms of constant families. -/
theorem unitComponent_naturality {V V' : ModuleCat.{u} k}
    (t : (const k A).obj V ⟶ (const k A).obj V') :
    H.map t ≫ (unitComponent η).app V' = (unitComponent η).app V ≫ H'.map t :=
  unitComponent_orbit hη (regular k A) (Finsupp.single 1 (1 : k)) (mate t) t
    fun a => (ins_mate t a).symm

/-- Every balanced transformation of the restrictions comes from a natural transformation. -/
theorem exists_natTrans : ∃ θ : H ⟶ H', ∀ V W : ModuleCat.{u} k,
    θ.app ((const k A).obj (V ⊗ W)) = component η V W := by
  refine ⟨{ app X := H.map (toConst X) ≫ (unitComponent η).app (colimit X) ≫ H'.map (ofConst X)
            naturality X Y f := ?_ }, fun V W => ?_⟩
  · rw [← Functor.map_comp_assoc, toConst_naturality, Functor.map_comp_assoc,
      reassoc_of% unitComponent_naturality hη, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ofConst_naturality]
  · change H.map (toConst ((const k A).obj (V ⊗ W))) ≫ (unitComponent η).app _ ≫
      H'.map (ofConst ((const k A).obj (V ⊗ W))) = _
    rw [reassoc_of% unitComponent_naturality hη (toConst ((const k A).obj (V ⊗ W))),
      ← Functor.map_comp, toConst_ofConst, CategoryTheory.Functor.map_id, Category.comp_id,
      component_eq hη]

end

end ComplementaryLemmas.GradedCoinvariants
