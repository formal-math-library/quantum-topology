import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.CategoryTheory.Monoidal.Fusion.DiagonalRingProof.Theorem431
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

universe w v u

namespace CategoryTheory.DiagonalRingSanity

open MonoidalCategory Limits

section Unit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [Linear k C]

/-- Theorem 4.3.1 at `𝟙 = 0`: `End(𝟙) ≃ₐ k^m` forces `m = 0` (zero copies of `k`). -/
theorem eq_zero_of_isZero_tensorUnit (hz : IsZero (𝟙_ C)) (m : ℕ)
    (φ : End (𝟙_ C) ≃ₐ[k] (Fin m → k)) : m = 0 := by
  by_contra hm
  have h1 : (1 : End (𝟙_ C)) = 0 := hz.eq_of_src _ _
  have h2 : (1 : Fin m → k) ⟨0, Nat.pos_of_ne_zero hm⟩ = 0 := by
    rw [← map_one φ, h1, map_zero, Pi.zero_apply]
  exact one_ne_zero h2

/-- EGNO Theorem 4.3.1 at a retyped copy of the type of the library's `sorry` statement
`CategoryTheory.IsMultiringCategory.isSemisimpleRing_end_tensorUnit` (Multiring/Statements.lean,
`k` and `C` explicit there). This file does not import Statements.lean, so Lean does not compare
the two types here; the term offered to close the library's statement is
`semisimple_end_tensorUnit k`. -/
theorem isSemisimpleRing_end_tensorUnit_libraryType (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsAlgClosed k] [IsMultiringCategory k C] :
    IsSemisimpleRing (End (𝟙_ C)) ∧ ∃ m : ℕ, Nonempty (End (𝟙_ C) ≃ₐ[k] (Fin m → k)) :=
  IsMultiringCategory.semisimple_end_tensorUnit k

/-- Components with `p ≫ q = 0` meet only in zero objects (a wrong component fails here). -/
theorem isZero_of_mem_of_comp_eq_zero [MonoidalPreadditive C] {p q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hp : TensorCat.componentSubcategory p p X) (hq : TensorCat.componentSubcategory q q X) (hpq : p ≫ q = 0) :
    IsZero X := by
  refine (IsZero.iff_id_eq_zero X).2 ?_
  have hp' := hp.1
  have hq' := hq.1
  have h : (p ≫ q) ▷ X = 𝟙 _ := by rw [comp_whiskerRight, hp', hq', Category.comp_id]
  rw [hpq, MonoidalPreadditive.zero_whiskerRight] at h
  calc 𝟙 X = (λ_ X).inv ≫ 𝟙 _ ≫ (λ_ X).hom := by rw [Category.id_comp, Iso.inv_hom_id]
    _ = 0 := by rw [← h, zero_comp, comp_zero]

end Unit

/-- `1 ∈ k × k` is NOT primitive (`1 = (1,0) + (0,1)`). -/
theorem not_isPrimitiveIdempotentElem_one (k : Type w) [Field k] :
    ¬ IsPrimitiveIdempotentElem (1 : k × k) := fun h => by
  rcases h.eq_zero_or_eq_zero (1, 0) (0, 1)
    (Prod.ext (mul_one 1) (mul_zero 0)) (Prod.ext (mul_zero 0) (mul_one 1))
    (Prod.ext (mul_zero 1) (zero_mul 1)) (Prod.ext (zero_mul 1) (mul_zero 1))
    (Prod.ext (add_zero 1) (zero_add 1)) with h0 | h1
  · exact one_ne_zero (congrArg _root_.Prod.fst h0)
  · exact one_ne_zero (congrArg _root_.Prod.snd h1)

section Vec

variable (k : Type u) [Field k]

/-- A monomorphism of `FGModuleCat k` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- A bijective morphism of `FGModuleCat k` is an isomorphism. -/
theorem isIso_of_bijective {X Y : FGModuleCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.hom) : IsIso f := by
  have : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  exact isIso_of_reflects_iso f (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- The dimension of a subobject is strictly monotone in the subobject. -/
theorem finrank_strictMono (X : FGModuleCat.{u} k) :
    StrictMono fun S : Subobject X => Module.finrank k (S : FGModuleCat.{u} k).obj := by
  intro S T hST
  have : Module.Finite k (T : FGModuleCat.{u} k).obj := (T : FGModuleCat.{u} k).property
  have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom := injective_of_mono k g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso g := isIso_of_bijective k g
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- Every finite-dimensional vector space has finite length in `FGModuleCat k`. -/
theorem isFiniteLengthObject_fg (X : FGModuleCat.{u} k) : IsFiniteLengthObject X := by
  have : Module.Finite k X.obj := X.property
  let d : Subobject X → Fin (Module.finrank k X.obj + 1) := fun S =>
    ⟨Module.finrank k (S : FGModuleCat.{u} k).obj, by
      have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
      exact Nat.lt_succ_of_le
        (LinearMap.finrank_le_finrank_of_injective (injective_of_mono k S.arrow))⟩
  have hd : StrictMono d := fun S T h => by
    change Module.finrank k _ < Module.finrank k _
    exact finrank_strictMono k X h
  exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- `Vec` is locally finite. -/
theorem isLocallyFiniteAbelian_vec : IsLocallyFiniteAbelian k (FGModuleCat.{u} k) :=
  ⟨fun _ _ => inferInstance, isFiniteLengthObject_fg k⟩

/-- `End(𝟙_Vec) = End_k(k) ≃ k`, `f ↦ f 1`. -/
noncomputable def unitEndEquiv :
    (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  InducedCategory.homLinearEquiv.trans
    ((ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k k))

/-- `unitEndEquiv (c • 𝟙) = c`. -/
theorem unitEndEquiv_smul_id (c : k) :
    unitEndEquiv k (c • 𝟙 (𝟙_ (FGModuleCat.{u} k))) = c := by
  rw [map_smul]
  change c • (1 : k) = c
  exact mul_one c

/-- `Vec` is a multiring category (EGNO Example 4.2.4 for the trivial monoid): `X ⊗ -` and
`- ⊗ X` have adjoints on both sides (Mathlib's right duals, and left duals through the symmetry),
hence are exact. -/
theorem isMultiringCategory_vec : IsMultiringCategory k (FGModuleCat.{u} k) :=
  { toIsLocallyFiniteAbelian := isLocallyFiniteAbelian_vec k
    preservesFiniteLimits_tensorLeft := fun X =>
      have := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
      inferInstance
    preservesFiniteColimits_tensorLeft := fun X =>
      letI : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
      have := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
      inferInstance
    preservesFiniteLimits_tensorRight := fun X =>
      letI : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
      have := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
      inferInstance
    preservesFiniteColimits_tensorRight := fun X =>
      have := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
      inferInstance }

end Vec

end CategoryTheory.DiagonalRingSanity

namespace CategoryTheory.DiagonalRingSanity.VecTwoModel

open MonoidalCategory Limits

variable (k : Type u) [Field k]

/-- `Vec ⊕ Vec`: functors `Discrete (Fin 2) ⥤ Vec`, with the pointwise tensor product. -/
abbrev VecTwo : Type (u + 1) := Discrete (Fin 2) ⥤ FGModuleCat.{u} k

/-- `⊗` on `Vec ⊕ Vec` is additive in each variable (pointwise). -/
instance : MonoidalPreadditive (VecTwo k) where
  whiskerLeft_zero {X Y Z} := NatTrans.ext (funext fun j => by
    change X.obj j ◁ (0 : Y ⟶ Z).app j = (0 : X ⊗ Y ⟶ X ⊗ Z).app j
    rw [NatTrans.app_zero, NatTrans.app_zero]
    exact MonoidalPreadditive.whiskerLeft_zero)
  zero_whiskerRight {X Y Z} := NatTrans.ext (funext fun j => by
    change (0 : Y ⟶ Z).app j ▷ X.obj j = (0 : Y ⊗ X ⟶ Z ⊗ X).app j
    rw [NatTrans.app_zero, NatTrans.app_zero]
    exact MonoidalPreadditive.zero_whiskerRight)
  whiskerLeft_add {X Y Z} f g := NatTrans.ext (funext fun j => by
    change X.obj j ◁ (f + g).app j = (X ◁ f + X ◁ g).app j
    rw [NatTrans.app_add, NatTrans.app_add]
    exact MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight {X Y Z} f g := NatTrans.ext (funext fun j => by
    change (f + g).app j ▷ X.obj j = (f ▷ X + g ▷ X).app j
    rw [NatTrans.app_add, NatTrans.app_add]
    exact MonoidalPreadditive.add_whiskerRight _ _)

/-- `⊗` on `Vec ⊕ Vec` is `k`-linear in each variable (pointwise). -/
instance : MonoidalLinear k (VecTwo k) where
  whiskerLeft_smul X {Y Z} r f := NatTrans.ext (funext fun j => by
    change X.obj j ◁ (r • f).app j = (r • (X ◁ f)).app j
    rw [NatTrans.app_smul, NatTrans.app_smul]
    exact MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight r {Y Z} f X := NatTrans.ext (funext fun j => by
    change (r • f).app j ▷ X.obj j = (r • (f ▷ X)).app j
    rw [NatTrans.app_smul, NatTrans.app_smul]
    exact MonoidalLinear.smul_whiskerRight _ _ _)

/-- The components of a natural transformation, a `k`-linear map. -/
def appLinearMap (F G : VecTwo k) :
    (F ⟶ G) →ₗ[k] ((j : Fin 2) → (F.obj ⟨j⟩ ⟶ G.obj ⟨j⟩)) where
  toFun α j := α.app ⟨j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hom spaces of `Vec ⊕ Vec` are finite-dimensional. -/
theorem finiteDimensional_hom (F G : VecTwo k) : FiniteDimensional k (F ⟶ G) :=
  FiniteDimensional.of_injective (appLinearMap k F G) fun _ _ h =>
    NatTrans.ext (funext fun ⟨j⟩ => congrFun h j)

/-- The total dimension of an object of `Vec ⊕ Vec`. -/
noncomputable def dim (F : VecTwo k) : ℕ :=
  Module.finrank k (F.obj ⟨0⟩).obj + Module.finrank k (F.obj ⟨1⟩).obj

/-- Total dimension is strictly monotone on subobjects. -/
theorem dim_strictMono (F : VecTwo k) :
    StrictMono fun S : Subobject F => dim k (S : VecTwo k) := by
  intro S T hST
  let g := Subobject.ofLE S T hST.le
  have hle : ∀ j, Module.finrank k ((S : VecTwo k).obj j).obj ≤
      Module.finrank k ((T : VecTwo k).obj j).obj := fun j => by
    have : Module.Finite k ((T : VecTwo k).obj j).obj := ((T : VecTwo k).obj j).property
    exact LinearMap.finrank_le_finrank_of_injective
      (DiagonalRingSanity.injective_of_mono k (g.app j))
  refine lt_of_le_of_ne (Nat.add_le_add (hle _) (hle _)) fun heq => hST.ne ?_
  have heq0 : dim k (S : VecTwo k) = dim k (T : VecTwo k) := heq
  unfold dim at heq0
  have h0 := hle ⟨0⟩
  have h1 := hle ⟨1⟩
  have heq' : ∀ j : Fin 2, Module.finrank k ((S : VecTwo k).obj ⟨j⟩).obj =
      Module.finrank k ((T : VecTwo k).obj ⟨j⟩).obj :=
    Fin.forall_fin_two.2 ⟨le_antisymm h0 (by omega), le_antisymm h1 (by omega)⟩
  have : ∀ j, IsIso (g.app j) := fun j => by
    have : Module.Finite k ((S : VecTwo k).obj j).obj := ((S : VecTwo k).obj j).property
    have : Module.Finite k ((T : VecTwo k).obj j).obj := ((T : VecTwo k).obj j).property
    have hinj := DiagonalRingSanity.injective_of_mono k (g.app j)
    exact DiagonalRingSanity.isIso_of_bijective k (g.app j)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (heq' j.as)).1 hinj⟩
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- A subobject has total dimension at most that of the object. -/
theorem dim_le (F : VecTwo k) (S : Subobject F) : dim k (S : VecTwo k) ≤ dim k F := by
  have hle : ∀ j, Module.finrank k ((S : VecTwo k).obj j).obj ≤ Module.finrank k (F.obj j).obj :=
    fun j => by
      have : Module.Finite k (F.obj j).obj := (F.obj j).property
      exact LinearMap.finrank_le_finrank_of_injective
        (DiagonalRingSanity.injective_of_mono k (S.arrow.app j))
  exact Nat.add_le_add (hle _) (hle _)

/-- Every object of `Vec ⊕ Vec` has finite length. -/
theorem isFiniteLengthObject (F : VecTwo k) : IsFiniteLengthObject F := by
  let d : Subobject F → Fin (dim k F + 1) := fun S =>
    ⟨dim k (S : VecTwo k), Nat.lt_succ_of_le (dim_le k F S)⟩
  have hd : StrictMono d := fun S T h => dim_strictMono k F h
  exact ⟨(isArtinianObject_iff_not_strictAnti F).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono F).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- `X ⊗ -` then evaluation at `j` is evaluation at `j` then `X_j ⊗ -` (componentwise `⊗`). -/
def tensorLeftEvalIso (X : VecTwo k) (j : Discrete (Fin 2)) :
    tensorLeft X ⋙ (evaluation _ _).obj j ≅ (evaluation _ _).obj j ⋙ tensorLeft (X.obj j) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- `- ⊗ X` then evaluation at `j` is evaluation at `j` then `- ⊗ X_j` (componentwise `⊗`). -/
def tensorRightEvalIso (X : VecTwo k) (j : Discrete (Fin 2)) :
    tensorRight X ⋙ (evaluation _ _).obj j ≅ (evaluation _ _).obj j ⋙ tensorRight (X.obj j) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- `Vec ⊕ Vec` is a multiring category: locally finite, and `⊗` is exact componentwise. -/
theorem isMultiringCategory : IsMultiringCategory k (VecTwo k) :=
  have hV := isMultiringCategory_vec k
  { finiteDimensional_hom := finiteDimensional_hom k
    isFiniteLengthObject := isFiniteLengthObject k
    preservesFiniteLimits_tensorLeft := fun X => ⟨fun J _ _ =>
      preservesLimitsOfShape_of_evaluation _ J fun j =>
        have := hV.preservesFiniteLimits_tensorLeft (X.obj j)
        preservesLimitsOfShape_of_natIso (tensorLeftEvalIso k X j).symm⟩
    preservesFiniteColimits_tensorLeft := fun X => ⟨fun J _ _ =>
      preservesColimitsOfShape_of_evaluation _ J fun j =>
        have := hV.preservesFiniteColimits_tensorLeft (X.obj j)
        preservesColimitsOfShape_of_natIso (tensorLeftEvalIso k X j).symm⟩
    preservesFiniteLimits_tensorRight := fun X => ⟨fun J _ _ =>
      preservesLimitsOfShape_of_evaluation _ J fun j =>
        have := hV.preservesFiniteLimits_tensorRight (X.obj j)
        preservesLimitsOfShape_of_natIso (tensorRightEvalIso k X j).symm⟩
    preservesFiniteColimits_tensorRight := fun X => ⟨fun J _ _ =>
      preservesColimitsOfShape_of_evaluation _ J fun j =>
        have := hV.preservesFiniteColimits_tensorRight (X.obj j)
        preservesColimitsOfShape_of_natIso (tensorRightEvalIso k X j).symm⟩ }

/-- The `j`-th coordinate of an endomorphism of `𝟙`: its component is `coord j f • 𝟙`. -/
noncomputable def coord (j : Discrete (Fin 2)) (f : End (𝟙_ (VecTwo k))) : k :=
  unitEndEquiv k (f.app j)

/-- A component of an endomorphism of `𝟙` is its coordinate times `𝟙`. -/
theorem app_eq (j : Discrete (Fin 2)) (f : End (𝟙_ (VecTwo k))) :
    f.app j = coord k j f • 𝟙 (𝟙_ (FGModuleCat.{u} k)) :=
  (unitEndEquiv k).injective (by rw [unitEndEquiv_smul_id]; rfl)

/-- The coordinate read off a component `c • 𝟙`. -/
theorem coord_eq (j : Discrete (Fin 2)) (f : End (𝟙_ (VecTwo k))) (c : k)
    (h : f.app j = c • 𝟙 (𝟙_ (FGModuleCat.{u} k))) : coord k j f = c := by
  unfold coord
  rw [h, unitEndEquiv_smul_id]

/-- Scalars compose by multiplication on `𝟙_Vec`. -/
theorem smul_id_comp_smul_id (a b : k) :
    (a • 𝟙 (𝟙_ (FGModuleCat.{u} k))) ≫ (b • 𝟙 (𝟙_ (FGModuleCat.{u} k))) =
      (a * b) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

/-- Coordinates are multiplicative. -/
theorem coord_mul (j : Discrete (Fin 2)) (f g : End (𝟙_ (VecTwo k))) :
    coord k j (f * g) = coord k j f * coord k j g :=
  coord_eq k j _ _ (by
    rw [show (f * g).app j = g.app j ≫ f.app j from rfl, app_eq k j f, app_eq k j g]
    exact (smul_id_comp_smul_id k _ _).trans (by rw [mul_comm]))

/-- Coordinates are additive. -/
theorem coord_add (j : Discrete (Fin 2)) (f g : End (𝟙_ (VecTwo k))) :
    coord k j (f + g) = coord k j f + coord k j g :=
  coord_eq k j _ _ (by rw [NatTrans.app_add, app_eq k j f, app_eq k j g, add_smul])

/-- The coordinates of `0` vanish. -/
theorem coord_zero (j : Discrete (Fin 2)) : coord k j (0 : End (𝟙_ (VecTwo k))) = 0 :=
  coord_eq k j _ _ (by rw [NatTrans.app_zero, zero_smul])

/-- The coordinates of `c • 1` are `c`. -/
theorem coord_smul_one (j : Discrete (Fin 2)) (c : k) :
    coord k j (c • 𝟙 (𝟙_ (VecTwo k))) = c :=
  coord_eq k j _ _ (by rw [NatTrans.app_smul, NatTrans.id_app]; rfl)

/-- An endomorphism of `𝟙` is determined by its two coordinates. -/
theorem ext_coord {f g : End (𝟙_ (VecTwo k))} (h : ∀ j : Fin 2, coord k ⟨j⟩ f = coord k ⟨j⟩ g) :
    f = g :=
  NatTrans.ext (funext fun j => by rw [app_eq k j f, app_eq k j g, h j.as])

/-- The idempotent `p = (1, 0)` of `End(𝟙)`: identity on the first summand, zero on the second;
built directly. -/
def p₀ : End (𝟙_ (VecTwo k)) :=
  Discrete.natTrans fun j => if j.as = 0 then 𝟙 _ else 0

/-- The first coordinate of `p` is `1`. -/
theorem coord_p₀_zero : coord k ⟨0⟩ (p₀ k) = 1 :=
  coord_eq k _ _ _ (by
    rw [one_smul]
    change (if (0 : Fin 2) = 0 then 𝟙 (𝟙_ (FGModuleCat.{u} k)) else 0) = _
    exact if_pos rfl)

/-- The second coordinate of `p` is `0`. -/
theorem coord_p₀_one : coord k ⟨1⟩ (p₀ k) = 0 :=
  coord_eq k _ _ _ (by
    rw [zero_smul]
    change (if (1 : Fin 2) = 0 then 𝟙 (𝟙_ (FGModuleCat.{u} k)) else 0) = _
    exact if_neg (by decide))

/-- `p = (1, 0)` is a primitive idempotent of `End(𝟙)`. -/
theorem isPrimitiveIdempotentElem_p₀ : IsPrimitiveIdempotentElem (p₀ k) :=
  ⟨ext_coord k (Fin.forall_fin_two.2
      ⟨by rw [coord_mul, coord_p₀_zero, mul_one], by rw [coord_mul, coord_p₀_one, mul_zero]⟩),
    fun h => one_ne_zero ((coord_p₀_zero k).symm.trans ((congrArg (coord k ⟨0⟩) h).trans
      (coord_zero k _))),
    fun f g hf _ hfg _ hsum => by
      have ha : ∀ j, coord k j f * coord k j f = coord k j f := fun j => by
        rw [← coord_mul, hf.eq]
      have hab : ∀ j, coord k j f * coord k j g = 0 := fun j => by
        rw [← coord_mul, hfg, coord_zero]
      have hs : ∀ j, coord k j f + coord k j g = coord k j (p₀ k) := fun j => by
        rw [← coord_add, hsum]
      have hs1 := hs ⟨1⟩
      rw [coord_p₀_one] at hs1
      have ha1 : coord k ⟨1⟩ f = 0 := by
        linear_combination -(ha ⟨1⟩) + coord k ⟨1⟩ f * hs1 - hab ⟨1⟩
      have hb1 : coord k ⟨1⟩ g = 0 := by linear_combination hs1 - ha1
      rcases mul_eq_zero.1 (hab ⟨0⟩) with h0 | h0
      · exact Or.inl (ext_coord k (Fin.forall_fin_two.2
          ⟨by rw [h0, coord_zero], by rw [ha1, coord_zero]⟩))
      · exact Or.inr (ext_coord k (Fin.forall_fin_two.2
          ⟨by rw [h0, coord_zero], by rw [hb1, coord_zero]⟩))⟩

/-- `p ≠ 𝟙`: the corner is proper. -/
theorem p₀_ne_one : p₀ k ≠ 𝟙 (𝟙_ (VecTwo k)) := fun h => by
  have h1 := congrArg (coord k ⟨1⟩) h
  rw [coord_p₀_one, ← one_smul k (𝟙 (𝟙_ (VecTwo k))), coord_smul_one] at h1
  exact zero_ne_one h1

/-- THE ROW THAT FAILS IF `1_i` WERE TAKEN FOR `𝟙`: the unit `𝟙` of `Vec ⊕ Vec` is NOT an object
of the component `C_pp` (its left action of `p` is `p ≠ 𝟙`). -/
theorem not_componentSubcategory_tensorUnit :
    ¬ TensorCat.componentSubcategory (p₀ k) (p₀ k) (𝟙_ (VecTwo k)) := fun h =>
  p₀_ne_one k ((leftUnitAction_tensorUnit (p₀ k)).symm.trans
    ((leftUnitAction_eq_id_iff (p₀ k) _).2 h.1))

end CategoryTheory.DiagonalRingSanity.VecTwoModel
