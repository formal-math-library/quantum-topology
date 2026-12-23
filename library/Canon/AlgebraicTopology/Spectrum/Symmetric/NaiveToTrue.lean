import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.Localization
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Preadditive.FunctorCategory


open CategoryTheory Limits Equiv FinInjOmega InjectionMonoid Opposite

noncomputable section
attribute [local instance high] Rep.hV2
universe w v u

namespace SymmetricSpectrum
namespace LevelHomotopy

def extendingPerm {n m : ℕ} (α : Fin n ↪ Fin m) (h : n ≤ m) :
    {γ : Perm (Fin m) // ∀ j, γ (Fin.castLE h j) = α j} := by
  classical
  have hc := Fin.castLE_injective h
  exact ⟨((Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective α α.injective)).extendSubtype,
    fun j => by
      rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨j, rfl⟩]
      simp only [trans_apply, ofInjective_symm_apply hc j, ofInjective_apply]⟩

def iFunctor (D : LevelHomotopy.{w}) : FinitePart ⥤ AddCommGrpCat.{w} :=
  have ind {n m : ℕ} (h : n ≤ m) (γ γ' : Perm (Fin m))
      (hγ : ∀ j, γ (Fin.castLE h j) = γ' (Fin.castLE h j)) (x : D.levels.obj n) :
      ((Perm.sign γ' : ℤˣ) : ℤ) • D.act m γ' (D.levels.map (homOfLE h) x) =
        ((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x) := by
    obtain ⟨τ, rfl⟩ : ∃ τ, γ' = γ * τ := ⟨γ⁻¹ * γ', by rw [mul_inv_cancel_left]⟩
    have hτ := D.act_map h 1 τ (fun j => γ.injective (hγ j).symm) x
    simp only [map_one, Module.End.one_apply, mul_one] at hτ
    rw [Perm.sign_mul, map_mul, Module.End.mul_apply, hτ]
    simp only [map_zsmul, smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  have comp {n m r : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ r) (γ : Perm (Fin m))
      (δ ε : Perm (Fin r))
      (hε : ∀ j,
        ε (Fin.castLE (h₁.trans h₂) j) = δ (Fin.castLE h₂ (γ (Fin.castLE h₁ j))))
      (x : D.levels.obj n) :
      ((Perm.sign ε : ℤˣ) : ℤ) • D.act r ε (D.levels.map (homOfLE (h₁.trans h₂)) x) =
        ((Perm.sign δ : ℤˣ) : ℤ) • D.act r δ (D.levels.map (homOfLE h₂)
          (((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h₁) x))) := by
    obtain ⟨γ₂, hγ₂⟩ := extendingPerm (γ.toEmbedding.trans (Fin.castLEEmb h₂)) h₂
    have e := D.act_map h₂ γ γ₂ hγ₂ (D.levels.map (homOfLE h₁) x)
    have hu : Perm.sign δ * Perm.sign γ₂ * (Perm.sign γ₂ * Perm.sign γ) =
        Perm.sign δ * Perm.sign γ := by
      rw [mul_assoc, ← mul_assoc (Perm.sign γ₂), Int.units_mul_self, one_mul]
    rw [ind (h₁.trans h₂) (δ * γ₂) ε
      (fun j => (congrArg δ (hγ₂ (Fin.castLE h₁ j))).trans (hε j).symm) x,
      show homOfLE (h₁.trans h₂) = homOfLE h₁ ≫ homOfLE h₂ from rfl, Functor.map_comp,
      CategoryTheory.comp_apply, Perm.sign_mul, map_mul, Module.End.mul_apply, e]
    simp only [map_zsmul, smul_smul, ← Units.val_mul, hu]
  { obj p := D.levels.obj p
    map {p q} α := AddCommGrpCat.ofHom <|
      ((((Perm.sign (extendingPerm α.hom (Fin.le_of_embedding α.hom)).1 : ℤˣ) : ℤ) •
        D.act q (extendingPerm α.hom (Fin.le_of_embedding α.hom)).1).toAddMonoidHom).comp
          (D.levels.map (homOfLE (Fin.le_of_embedding α.hom))).hom
    map_id p := by
      ext x
      simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply]
      refine (ind _ 1 _ (fun j => ((extendingPerm (𝟙 p : p ⟶ p).hom
        (Fin.le_of_embedding (𝟙 p : p ⟶ p).hom)).2 j).symm) x).trans ?_
      simp only [Units.val_one, map_one, homOfLE_refl, CategoryTheory.Functor.map_id,
        AddCommGrpCat.hom_id, AddMonoidHom.id_apply, Module.End.one_apply, one_smul]
    map_comp {p q r} α β := by
      ext x
      simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, CategoryTheory.comp_apply]
      exact comp _ _ _ _ _ (fun j => ((extendingPerm (α ≫ β).hom _).2 j).trans
        ((congrArg (fun y : Fin q => (show Fin q ↪ Fin r from β.hom) y)
          ((extendingPerm α.hom _).2 j).symm).trans ((extendingPerm β.hom _).2 _).symm)) x }

end LevelHomotopy

namespace LevelSetting
variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{0} C} (P : LevelSetting S)

abbrev iFunctor (k : ℤ) (X : C) : IFunctor := (P.homotopy k X).iFunctor

def naiveRep (k : ℤ) : C ⥤ Rep.{0} ℤ InjectionMonoid where
  obj X := Rep.of (P.action k X).ρ
  map {X Y} g := Rep.ofHom ⟨(colim.map (P.homotopyMap k g)).hom.toIntLinearMap, fun f => by
    have sq : AddCommGrpCat.ofHom ((P.action k X).ρ f).toAddMonoidHom ≫
        colim.map (P.homotopyMap k g) =
        colim.map (P.homotopyMap k g) ≫
          AddCommGrpCat.ofHom ((P.action k Y).ρ f).toAddMonoidHom :=
      colimit.hom_ext fun n => by
        have hb : ∀ i < n, f.1 i < (Finset.range n).sup (f.1 · + 1) + n := fun i hi =>
          Nat.lt_of_lt_of_le (Finset.le_sup (f := (f.1 · + 1)) (Finset.mem_range.2 hi))
            (Nat.le_add_right _ _)
        obtain ⟨γ, hγ⟩ :=
          LevelHomotopy.extendingPerm (f.restrict hb).hom (Nat.le_add_left _ _)
        have hγ' : ∀ j : Fin n, (γ (Fin.castLE (Nat.le_add_left _ _) j) : ℕ) = f.1 j :=
          fun j => congrArg Fin.val (hγ j)
        ext x
        simp only [colim_obj, colim_map, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
          AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
          (P.action k X).ρ_ι f _ γ hγ', homOfLE_leOfHom, map_zsmul, colimit.ι_map_apply,
          P.homotopyMap_act, NatTrans.naturality_apply, colimit.cocone_x, ι_colimMap_assoc,
          (P.action k Y).ρ_ι f _ γ hγ']
    exact LinearMap.ext fun v => by
      simpa only [colim_obj, colim_map, LinearMap.coe_comp, AddMonoidHom.coe_toIntLinearMap,
        Function.comp_apply, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
        AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, colimit.cocone_x] using
        ConcreteCategory.congr_hom sq v⟩
  map_id X := by ext v; simp only [Rep.hom_ofHom, P.homotopyMap_id]; rw [colim.map_id]; rfl
  map_comp f g := by
    ext v; simp only [Rep.hom_ofHom, P.homotopyMap_comp]; rw [colim.map_comp]; rfl

abbrev colimitModule (k : ℤ) (H : FinitePart ⥤ C) :
    Action (Rep ℤ InjectionMonoid) InjectionMonoid :=
  colimitAction (H ⋙ P.naiveRep k)

def diagonalAction (k : ℤ) (H : FinitePart ⥤ C) :
    Representation ℤ InjectionMonoid (P.colimitModule k H).V where
  toFun f := (P.colimitModule k H).V.ρ f ∘ₗ ((P.colimitModule k H).ρ f).hom.toLinearMap
  map_one' := by
    ext v
    simp only [map_one, End.one_def, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
      LinearMap.comp_id, Module.End.one_apply]
  map_mul' f g := by
    ext v
    simp only [LinearMap.comp_apply, map_mul, End.mul_def, Rep.hom_comp, Module.End.mul_apply]
    exact congrArg ((P.colimitModule k H).V.ρ f)
      (Rep.hom_comm_apply ((P.colimitModule k H).ρ f) g
        (((P.colimitModule k H).ρ g).hom v)).symm

def diagonalLevels (k : ℤ) (H : FinitePart ⥤ C) : ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.diag ℕ ⋙ Functor.uncurry.obj (inclusions ⋙ H ⋙
    { obj := fun X => (P.homotopy k X).levels, map := fun f => P.homotopyMap k f,
      map_id := P.homotopyMap_id k, map_comp := P.homotopyMap_comp k })

def diagonalComparison (k : ℤ) (H : FinitePart ⥤ C) :
    colimit (P.diagonalLevels k H) ⟶ AddCommGrpCat.of (P.colimitModule k H).V :=
  colimit.desc _ ⟨_, fun n => colimit.ι (P.homotopy k (H.obj (inclusions.obj n))).levels n ≫
    AddCommGrpCat.ofHom
      (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n).hom.toLinearMap.toAddMonoidHom,
    fun n n' f => by
      have hR : colimMap (P.homotopyMap k (H.map (inclusions.map f))) ≫ AddCommGrpCat.ofHom
          (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n').hom.toLinearMap.toAddMonoidHom =
          AddCommGrpCat.ofHom
            (colimit.ι (inclusions ⋙ H ⋙ P.naiveRep k) n).hom.toLinearMap.toAddMonoidHom := by
        ext y
        exact congrArg (fun g => (Rep.Hom.hom g) y)
          (colimit.w (inclusions ⋙ H ⋙ P.naiveRep k) f)
      refine Eq.trans ?_ (Category.comp_id _).symm
      dsimp only [diagonalLevels, Functor.comp_map, Functor.comp_obj, Functor.uncurry_obj_map,
        Functor.diag_map, Functor.diag_obj]
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (colimit.w_assoc _ f _)).trans ?_
      exact (ι_colimMap_assoc _ _ _).symm.trans (congrArg (colimit.ι _ n ≫ ·) hR)⟩

end LevelSetting

namespace HomotopySetting
variable {C : Type u} [Category.{w} C] (S : HomotopySetting.{w} C)

abbrev RelativeHomotopyGroup (𝒞 : ObjectProperty C) (k : ℤ) (A : C) : Type _ :=
  𝒞.ι ⋙ coyoneda.obj (op A) ⋙ AddCommGrpCat.free ⟶ 𝒞.ι ⋙ S.naive k

def relativeHomotopyGroupRestrict {𝒞 𝒟 : ObjectProperty C} (h : 𝒟 ≤ 𝒞) (k : ℤ)
    (A : C) : S.RelativeHomotopyGroup 𝒞 k A →+ S.RelativeHomotopyGroup 𝒟 k A :=
  ⟨⟨fun τ => Functor.whiskerLeft (ObjectProperty.ιOfLE h) τ, rfl⟩, fun _ _ => rfl⟩

end HomotopySetting
end SymmetricSpectrum

abbrev SSet.SymmetricSpectrum.SemistableHomotopyGroup
    (S : _root_.SymmetricSpectrum.HomotopySetting.{u} SSet.SymmetricSpectrum.{u}) (k : ℤ)
    (A : SSet.SymmetricSpectrum.{u}) : Type _ :=
  S.RelativeHomotopyGroup (fun X => ∀ l, IsIso ((S.comparison l).app X)) k A
