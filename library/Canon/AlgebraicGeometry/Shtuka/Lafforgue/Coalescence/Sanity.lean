import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Coalescence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Tactic.FinCases

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry AlgebraicGeometry.Chtouca

noncomputable section

namespace ChtoucaCoalescenceSanity

/-- `u ∈ ℚˣ` acts on `ℚ` by multiplication by `u`. -/
theorem toLinearMap_units_apply (u : ℚˣ) (v : ℚ) :
    DistribSMul.toLinearMap ℚ ℚ u v = (u : ℚ) * v :=
  rfl

/-- For `ζ = (0, 0, 1) : Fin 3 → Fin 2`, `(g₀, g₁) ↦ (g₀, g₀, g₁)`, at `(−1, 1)`.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem precompMonoidHom_fin_three :
    Pi.precompMonoidHom ℚˣ (![0, 0, 1] : Fin 3 → Fin 2) ![-1, 1] = ![-1, -1, 1] := by
  funext i; fin_cases i <;> rfl

/-- Agreement: for `J` a point, `Ĝ^J → Ĝ^I` is the diagonal `Pi.constMonoidHom`.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem precompMonoidHom_punit {I LG : Type} [Group LG] (g : PUnit.{1} → LG) :
    Pi.precompMonoidHom LG (fun _ : I => PUnit.unit) g = Pi.constMonoidHom I LG (g PUnit.unit) :=
  rfl

/-- The character `g ↦ g₀` of `(ℚˣ)²` on `ℚ`. -/
def charFst : Representation ℚ (Fin 2 → ℚˣ) ℚ :=
  (DistribMulAction.toModuleEnd ℚ ℚ).comp (Pi.evalMonoidHom (fun _ => ℚˣ) 0)

/-- The character `g ↦ g₀ g₁` of `(ℚˣ)²` on `ℚ`. -/
def charProd : Representation ℚ (Fin 2 → ℚˣ) ℚ :=
  (DistribMulAction.toModuleEnd ℚ ℚ).comp
    (Pi.evalMonoidHom (fun _ => ℚˣ) 0 * Pi.evalMonoidHom (fun _ => ℚˣ) 1)

/-- The map `Fin 2 → Fin 1` (two legs coalescing). -/
abbrev ζ₂ : Fin 2 → Fin 1 := fun _ => 0

/-- `(g ↦ g₀)^ζ` is the identity character of `ℚˣ`: `−1` acts by `−1`.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceRes_charFst :
    (FDRep.ρ ((FDRep.coalescenceRes ℚ ℚˣ ζ₂).obj (FDRep.of charFst)) (fun _ => -1) :
      ℚ →ₗ[ℚ] ℚ) (1 : ℚ) = (-1 : ℚ) := by
  change charFst (fun _ => -1) 1 = -1
  exact (toLinearMap_units_apply (-1) 1).trans (by simp)

/-- `(g ↦ g₀ g₁)^ζ` is the square character of `ℚˣ`: `−1` acts by `1`.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceRes_charProd :
    (FDRep.ρ ((FDRep.coalescenceRes ℚ ℚˣ ζ₂).obj (FDRep.of charProd)) (fun _ => -1) :
      ℚ →ₗ[ℚ] ℚ) (1 : ℚ) = (1 : ℚ) := by
  change charProd (fun _ => -1) 1 = 1
  exact (toLinearMap_units_apply _ 1).trans (by simp)

/-- Agreement: for `J` a point, `W^ζ` is `W` restricted to the diagonal `Pi.constMonoidHom`
(the `ζ*` of `Canon.AlgebraicGeometry.Shtuka.Lafforgue.CreationAnnihilation`).
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceRes_eq_res_const (W : FDRep ℚ (Fin 2 → ℚˣ)) (g : Fin 1 → ℚˣ) :
    FDRep.ρ ((FDRep.coalescenceRes ℚ ℚˣ ζ₂).obj W) g =
      FDRep.ρ ((Action.res (FGModuleCat ℚ) (Pi.constMonoidHom (Fin 2) ℚˣ)).obj W) (g 0) :=
  rfl

/-- `Δ_ζ(5, 7) = (5, 5, 7)` for `ζ = (0, 0, 1)`.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceDiagonal_fin_three :
    coalescenceDiagonal (X := ℕ) (![0, 0, 1] : Fin 3 → Fin 2) ![5, 7] = ![5, 5, 7] := by
  funext i; fin_cases i <;> rfl

/-- Characterisation: for `ζ` onto, `Δ_ζ` is injective (a closed immersion).
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceDiagonal_injective :
    Function.Injective (coalescenceDiagonal (X := ℕ) (![0, 0, 1] : Fin 3 → Fin 2)) := by
  intro x y h
  funext j
  fin_cases j
  · exact congrFun h 0
  · exact congrFun h 2

/-- Non-instance: for `ζ : Fin 1 → Fin 2` not onto, `Δ_ζ` forgets a coordinate.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
theorem coalescenceDiagonal_not_injective :
    ¬ Function.Injective (coalescenceDiagonal (X := ℕ) (fun _ : Fin 1 => (0 : Fin 2))) := by
  intro h
  have := congrFun (h (a₁ := ![5, 7]) (a₂ := ![5, 8]) rfl) 1
  exact absurd this (by decide)

section Coalesce

universe u

variable {X S₀ : Scheme.{u}} {p : X ⟶ S₀} {𝒢 : Over X} [GrpObj 𝒢] {N : X.IdealSheafData}
  {I J K : Type u} {k : ℕ} {part : J → Fin k} {S : Over S₀} {frob : S ⟶ S}

/-- Degenerate: coalescence along `ζ = id` is the identity.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalesce_id (c : Chtouca p 𝒢 N part S frob) :
    c.coalesce id Function.surjective_id = c :=
  rfl

/-- Characterisation: `Cht_J → Cht_I` lies over `Δ_ζ : (X ∖ N)^J → (X ∖ N)^I`.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem legs_coalesce (c : Chtouca p 𝒢 N part S frob) (ζ : I → J) (hζ : Function.Surjective ζ) :
    (c.coalesce ζ hζ).legs.1 = coalescenceDiagonal ζ c.legs.1 :=
  rfl

/-- Characterisation: coalescing along `ζ` then `η` is coalescing along `ζ ∘ η`.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalesce_coalesce (c : Chtouca p 𝒢 N part S frob) (ζ : I → J)
    (hζ : Function.Surjective ζ) (η : K → I) (hη : Function.Surjective η) :
    (c.coalesce ζ hζ).coalesce η hη = c.coalesce (ζ ∘ η) (hζ.comp hη) :=
  rfl

/-- Along `Sum.elim id id : J ⊕ J → J` every leg is doubled, `(x, x)`.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalesce_sumElim_leg (c : Chtouca p 𝒢 N part S frob) :
    (c.coalesce (Sum.elim id id : J ⊕ J → J) fun j => ⟨.inl j, rfl⟩).leg =
      Sum.elim c.leg c.leg := by
  funext i; cases i <;> rfl

end Coalesce

/-- `ℤ`-modules, as a category with morphisms in `Type 1`, with `⊗_ℤ`. -/
abbrev ModLift : Type 1 :=
  Monoidal.Transported (ULiftHom.equiv : ModuleCat.{0} ℤ ≌ ULiftHom.{1} (ModuleCat.{0} ℤ))

/-- The underlying `ℤ`-module of an object of `ModLift`. -/
def car (M : ModLift) : ModuleCat.{0} ℤ := ULiftHom.objDown M

/-- A linear map as a morphism of `ModLift`. -/
def modHom {M N : ModLift} (f : car M →ₗ[ℤ] car N) : M ⟶ N :=
  ⟨ModuleCat.ofHom (X := car M) (Y := car N) f⟩

/-- A linear equivalence as an isomorphism of `ModLift`. -/
def modIso {M N : ModLift} (e : car M ≃ₗ[ℤ] car N) : M ≅ N where
  hom := modHom e.toLinearMap
  inv := modHom e.symm.toLinearMap
  hom_inv_id := ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ e.symm_apply_apply x))
  inv_hom_id := ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ e.apply_symm_apply x))

/-- The trivial shift `[n] = 𝟭` on `X → ModLift`. -/
def modShift (X : Type) : ShiftMkCore (X → ModLift) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, Functor.id_map,
      Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Category.comp_id]

/-- `f^*` in the module model, `K ↦ K ∘ f`. -/
def modPull {X Y : Type} (f : X ⟶ Y) : (Y → ModLift) ⥤ (X → ModLift) :=
  Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ ModLift) (f x)

/-- `f^*` is monoidal for the pointwise `⊗`. -/
instance {X Y : Type} (f : X ⟶ Y) : (modPull f).Monoidal :=
  inferInstanceAs (Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ ModLift) (f x)).Monoidal

/-- `f_!` in the module model, `(f_! K)_y = ∏_{f x = y} K_x`. -/
def modPush {X Y : Type} (f : X ⟶ Y) : (X → ModLift) ⥤ (Y → ModLift) where
  obj K y := ULiftHom.objUp
    (@ModuleCat.of ℤ _ (∀ x : {x // f x = y}, car (K x)) _ (Pi.module _ _ _))
  map φ y := modHom (LinearMap.pi fun x : {x // f x = y} ↦ (φ x.1).down.hom ∘ₗ LinearMap.proj x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre of `𝟙` over `y` is the point `y`. -/
@[instance_reducible] def uniqueFibre {X : Type} (y : X) : Unique {x // (𝟙 X : X ⟶ X) x = y} where
  default := ⟨y, rfl⟩
  uniq := fun ⟨_, hx⟩ ↦ Subtype.ext hx

/-- `𝟙_! ≅ 𝟭` in the module model, `∏_{x = y} K_x = K_y`. -/
def modPushId (X : Type) : modPush (𝟙 X) ≅ 𝟭 (X → ModLift) :=
  NatIso.ofComponents (fun K ↦ Pi.isoMk fun y ↦
    letI := uniqueFibre y
    modIso (LinearEquiv.piUnique ℤ fun x : {x // (𝟙 X : X ⟶ X) x = y} ↦ car (K x)))
    fun _ ↦ rfl

/-- `𝟙^* ≅ 𝟭` in the module model, the sign `−1` on every stalk. -/
def modPullId (X : Type) : modPull (𝟙 X) ≅ 𝟭 (X → ModLift) :=
  NatIso.ofComponents (fun K ↦ Pi.isoMk fun x ↦ modIso (LinearEquiv.neg ℤ)) fun φ ↦ by
    funext x
    refine ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
    change -((φ x).down.hom v) = (φ x).down.hom (-v)
    exact (map_neg (φ x).down.hom v).symm

/-- The module model. -/
def modModel : ShriekSheafFormalism.{1} (Type) where
  D X := X → ModLift
  hasShift X := hasShiftMk _ _ (modShift X)
  pull f := modPull f
  pushShriek f := modPush f
  pullId X := modPullId X
  pullComp _ _ := Iso.refl _
  pushShriekId X := modPushId X

/-- The constant Satake functor `W ↦ E` on a point. -/
def constSatake : FDRep ℚ (PUnit.{1} → ℚˣ) ⥤ modModel.D PUnit.{1} :=
  (Functor.const _).obj (fun _ => 𝟙_ ModLift : PUnit.{1} → ModLift)

/-- The fusion isomorphism `θ = −1` for `ζ = id` on a point. -/
def negTheta : FDRep.coalescenceRes ℚ ℚˣ (id : PUnit.{1} → PUnit.{1}) ⋙ constSatake ≅
    constSatake ⋙ modModel.pull (TypeCat.ofHom id) :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun _ => modIso (LinearEquiv.neg ℤ)) fun _ => by
    rfl

/-- A base change isomorphism `bc = −1` on every stalk, for `δ`, `p` identities on a
point. -/
def negBc : modModel.pull (TypeCat.ofHom (id : PUnit.{1} → PUnit.{1})) ⋙
      cohomologySheaf modModel (fun _ : PUnit.{1} => (id : PUnit.{1} → PUnit.{1})) Set.univ ≅
    cohomologySheaf modModel (fun _ : PUnit.{1} => (id : PUnit.{1} → PUnit.{1})) Set.univ ⋙
      modModel.pull
        (TypeCat.ofHom (coalescenceDiagonal (X := PUnit.{1}) (id : PUnit.{1} → PUnit.{1}))) :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun _ => modIso (LinearEquiv.neg ℤ)) fun φ => by
    funext x
    refine ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
    change -((modPush _).map _ x).down.hom v = ((modPush _).map _ x).down.hom (-v)
    exact (map_neg _ v).symm

/-- With `δ`, `δ_Gr`, `ε` identities, `χ` on intersection complexes is `ε_J^*θ`, here
`θ = −1` (not `+1`, as a spurious `𝟙^* ≅ 𝟭` would make it in this model).
Catalogue: nt-def-coalescence-isomorphism. -/
theorem intersectionComplexCoalescence_modModel (W : FDRep ℚ (PUnit.{1} → ℚˣ)) :
    (intersectionComplexCoalescence modModel (id : PUnit.{1} → PUnit.{1}) constSatake constSatake
      id id id id (fun _ => rfl) negTheta).hom.app W = negTheta.hom.app W := by
  rfl

/-- Characterisation: `χ_ζ` at `W` is `R(p_J)_!` of the coalescence of intersection complexes,
then the base change isomorphism.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalescenceIso_hom_app.{w, u} (F : ShriekSheafFormalism.{w} (Type u)) {E LG X I J : Type u}
    [Field E] [Group LG] {ZI ZJ GrI GrJ : Type u} (ζ : I → J) (SI : FDRep E (I → LG) ⥤ F.D GrI)
    (SJ : FDRep E (J → LG) ⥤ F.D GrJ) (εI : ZI → GrI) (εJ : ZJ → GrJ) (δ : ZJ → ZI)
    (δGr : GrJ → GrI) (hε : ∀ z, εI (δ z) = δGr (εJ z))
    (θ : FDRep.coalescenceRes E LG ζ ⋙ SJ ≅ SI ⋙ F.pull (TypeCat.ofHom δGr))
    (pI : ZI → I → X) (pJ : ZJ → J → X) (truncI : Set ZI) (truncJ : Set ZJ)
    (hp : ∀ z, pI (δ z) = coalescenceDiagonal ζ (pJ z)) (htr : δ ⁻¹' truncI = truncJ)
    (bc : F.pull (TypeCat.ofHom δ) ⋙ cohomologySheaf F pJ truncJ ≅
      cohomologySheaf F pI truncI ⋙ F.pull (TypeCat.ofHom (coalescenceDiagonal ζ)))
    (W : FDRep E (I → LG)) :
    (coalescenceIso F ζ SI SJ εI εJ δ δGr hε θ pI pJ truncI truncJ hp htr bc).hom.app W =
      (cohomologySheaf F pJ truncJ).map
          ((intersectionComplexCoalescence F ζ SI SJ εI εJ δ δGr hε θ).hom.app W) ≫
        bc.hom.app ((intersectionComplexOfRep F SI εI).obj W) := by
  exact (Category.id_comp _).trans
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

/-- With `δ`, `ε`, `p` identities and `bc = id`, `χ_ζ` is `p_!` of `θ = −1`.
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalescenceIso_modModel (W : FDRep ℚ (PUnit.{1} → ℚˣ)) :
    (coalescenceIso modModel (X := PUnit.{1}) (id : PUnit.{1} → PUnit.{1}) constSatake constSatake
      id id id id (fun _ => rfl) negTheta (fun _ => id) (fun _ => id) Set.univ Set.univ
      (fun _ => rfl) (Set.preimage_univ) (Iso.refl _)).hom.app W =
      (cohomologySheaf modModel (fun _ : PUnit.{1} => (id : PUnit.{1} → PUnit.{1})) Set.univ).map
        (negTheta.hom.app W) := by
  rfl

/-- With `δ`, `ε`, `p` identities, `θ = −1` and `bc = −1`, `χ_ζ` is `p_!(θ_W) ≫ bc = +1`
(`bc` omitted or applied twice gives `−1`).
Catalogue: nt-def-coalescence-isomorphism. -/
theorem coalescenceIso_modModel_negBc (W : FDRep ℚ (PUnit.{1} → ℚˣ)) :
    (coalescenceIso modModel (X := PUnit.{1}) (id : PUnit.{1} → PUnit.{1}) constSatake constSatake
      id id id id (fun _ => rfl) negTheta (fun _ => id) (fun _ => id) Set.univ Set.univ
      (fun _ => rfl) (Set.preimage_univ) negBc).hom.app W = 𝟙 _ := by
  funext x
  refine ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
  change -(-v) = v
  exact neg_neg v

end ChtoucaCoalescenceSanity
