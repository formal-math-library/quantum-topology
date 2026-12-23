import Canon.Lemmas.CategoryTheory.FiberCategory.TensorDesc

/-!
# Restriction of scalars along an automorphism of a central commutative algebra

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`, and let the
category of `A`-modules in `D` carry a monoidal structure presented as the relative tensor product
over `A` (`CentralCommAlgebra.TargetData`). For an automorphism `e` of the algebra `A` that
commutes with the half-braiding, restriction of scalars along `e` is a monoidal functor. Its
tensorator lies over the identity of `M ⊗ N`: it is the map induced on relative tensor products
by the two identities, which are semilinear for `e`. Its unit constraint is `e` itself, on the
regular module.

## Main results

* `CentralCommAlgebra.TargetData.comapTensorHom`: the tensorator on underlying objects.
* `CentralCommAlgebra.TargetData.comapCoreMonoidal`: the monoidal structure of `Mod.comap e.hom`.
-/

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}

section Semilinear

variable (f : 𝔸.obj.1 ⟶ 𝔸.obj.1) [IsMonHom f]

/-- The identity of `M`, from the restriction of `M` along `f` to `M`, is semilinear for `f`. -/
theorem smul_comap_id (M : Mod D 𝔸.obj.1) :
    ModObj.smul (M := 𝔸.obj.1) (X := ((Mod.comap (D := D) f).obj M).X) ≫ 𝟙 M.X =
      𝔸.obj.1 ◁ 𝟙 M.X ≫ f ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) := by
  change (f ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) ≫ 𝟙 M.X = _
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Semilinear

section Regular

variable (e : 𝔸.obj.1 ≅ 𝔸.obj.1) [IsMonHom e.hom]

/-- The identity of `M`, from `M` to its restriction along `e`, is semilinear for the inverse
of `e`. -/
theorem smul_id_comap (M : Mod D 𝔸.obj.1) :
    ModObj.smul (M := 𝔸.obj.1) (X := M.X) ≫ 𝟙 M.X =
      𝔸.obj.1 ◁ 𝟙 M.X ≫ e.inv ▷ M.X ≫
        ModObj.smul (M := 𝔸.obj.1) (X := ((Mod.comap (D := D) e.hom).obj M).X) := by
  change _ = 𝔸.obj.1 ◁ 𝟙 M.X ≫ e.inv ▷ M.X ≫ e.hom ▷ M.X ≫
    ModObj.smul (M := 𝔸.obj.1) (X := M.X)
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    inv_hom_whiskerRight_assoc]

/-- An automorphism of the algebra `A` is an isomorphism of modules from the regular module to
its restriction along the automorphism. -/
def comapRegularIso :
    Mod.regular 𝔸.obj.1 ≅ (Mod.comap (D := D) e.hom).obj (Mod.regular 𝔸.obj.1) where
  hom := Mod.Hom.mk' e.hom (by
    change μ[𝔸.obj.1] ≫ e.hom = 𝔸.obj.1 ◁ e.hom ≫ e.hom ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1]
    rw [IsMonHom.mul_hom, tensorHom_def'_assoc])
  inv := Mod.Hom.mk' e.inv (by
    change (e.hom ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1]) ≫ e.inv = 𝔸.obj.1 ◁ e.inv ≫ μ[𝔸.obj.1]
    rw [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def_assoc,
      hom_inv_whiskerRight_assoc])
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

/-- An automorphism of the algebra fixes the unit: after a map `u` out of `A` with a retraction
`v`, the unit followed by `u` is unchanged by `v`, the automorphism and `u`. -/
theorem unit_comp_inv_comp_hom {X : D} (u : 𝔸.obj.1 ⟶ X) (v : X ⟶ 𝔸.obj.1)
    (huv : u ≫ v = 𝟙 _) : (η[𝔸.obj.1] ≫ u) ≫ v ≫ e.hom ≫ u = η[𝔸.obj.1] ≫ u := by
  rw [Category.assoc, reassoc_of% huv, IsMonHom.one_hom_assoc]

/-- Two conjugates, by a map `u` out of `A` with a retraction `v`, compose to the conjugate of
the composite. -/
theorem conj_comp_conj {X : D} (u : 𝔸.obj.1 ⟶ X) (v : X ⟶ 𝔸.obj.1) (huv : u ≫ v = 𝟙 _)
    (a b : 𝔸.obj.1 ⟶ 𝔸.obj.1) : (v ≫ a ≫ u) ≫ v ≫ b ≫ u = v ≫ (a ≫ b) ≫ u := by
  simp only [Category.assoc, reassoc_of% huv]

end Regular

namespace TargetData

variable {m : MonoidalCategory (Mod D 𝔸.obj.1)} (t : 𝔸.TargetData m)
  (e : 𝔸.obj.1 ≅ 𝔸.obj.1) [IsMonHom e.hom]
  (he : ∀ X : D, e.hom ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ e.hom)

omit [IsMonHom e.hom] in
include he in
/-- The inverse of an automorphism commuting with the half-braiding commutes with it. -/
theorem inv_central (X : D) :
    e.inv ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ e.inv := by
  have h := he X
  rw [← cancel_epi (e.hom ▷ X), hom_inv_whiskerRight_assoc, reassoc_of% h,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

include he in
/-- The identities of `M` and `N` respect the two actions of `A`, from the restricted modules. -/
theorem condition_comap (M N : Mod D 𝔸.obj.1) :
    𝔸.pairL ((Mod.comap (D := D) e.hom).obj M) ((Mod.comap (D := D) e.hom).obj N) ≫
        (𝟙 M.X ⊗ₘ 𝟙 N.X) ≫ t.mu M N =
      𝔸.pairR ((Mod.comap (D := D) e.hom).obj M) ((Mod.comap (D := D) e.hom).obj N) ≫
        (𝟙 M.X ⊗ₘ 𝟙 N.X) ≫ t.mu M N :=
  t.condition_of_semilinear e.hom (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
    (N' := (Mod.comap (D := D) e.hom).obj N) (N := N) (𝟙 M.X) (𝟙 N.X) he
    (smul_comap_id e.hom M) (smul_comap_id e.hom N)

include he in
/-- The identities of `M` and `N` respect the two actions of `A`, to the restricted modules. -/
theorem condition_comap' (M N : Mod D 𝔸.obj.1) :
    𝔸.pairL M N ≫ (𝟙 M.X ⊗ₘ 𝟙 N.X) ≫
        t.mu ((Mod.comap (D := D) e.hom).obj M) ((Mod.comap (D := D) e.hom).obj N) =
      𝔸.pairR M N ≫ (𝟙 M.X ⊗ₘ 𝟙 N.X) ≫
        t.mu ((Mod.comap (D := D) e.hom).obj M) ((Mod.comap (D := D) e.hom).obj N) :=
  t.condition_of_semilinear e.inv (M' := M) (M := (Mod.comap (D := D) e.hom).obj M) (N' := N)
    (N := (Mod.comap (D := D) e.hom).obj N) (𝟙 M.X) (𝟙 N.X) (inv_central e he)
    (smul_id_comap e M) (smul_id_comap e N)

/-- The tensorator of restriction of scalars on underlying objects: the map induced on relative
tensor products by the identities of `M` and `N`. -/
def comapTensorHom (M N : Mod D 𝔸.obj.1) :
    ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X ⟶ (M ⊗ N).X :=
  t.tensorDesc (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
    (N' := (Mod.comap (D := D) e.hom).obj N) (N := N) (𝟙 M.X) (𝟙 N.X)
    (t.condition_comap e he M N)

/-- The tensorator lies over the identity of `M ⊗ N`. -/
theorem mu_comapTensorHom (M N : Mod D 𝔸.obj.1) :
    t.mu ((Mod.comap (D := D) e.hom).obj M) ((Mod.comap (D := D) e.hom).obj N) ≫
      t.comapTensorHom e he M N = t.mu M N :=
  (t.mu_tensorDesc (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
    (N' := (Mod.comap (D := D) e.hom).obj N) (N := N) (𝟙 M.X) (𝟙 N.X)
    (t.condition_comap e he M N)).trans
    ((congrArg (· ≫ t.mu M N) ((tensorHom_id (𝟙 M.X) N.X).trans (id_whiskerRight M.X N.X))).trans
      (Category.id_comp _))

/-- The inverse of the tensorator on underlying objects. -/
def comapTensorInv (M N : Mod D 𝔸.obj.1) :
    (M ⊗ N).X ⟶ ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X :=
  t.tensorDesc (M' := M) (M := (Mod.comap (D := D) e.hom).obj M) (N' := N)
    (N := (Mod.comap (D := D) e.hom).obj N) (𝟙 M.X) (𝟙 N.X) (t.condition_comap' e he M N)

theorem comapTensorHom_comapTensorInv (M N : Mod D 𝔸.obj.1) :
    t.comapTensorHom e he M N ≫ t.comapTensorInv e he M N = 𝟙 _ :=
  t.tensorDesc_comp_eq_id (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
    (N' := (Mod.comap (D := D) e.hom).obj N) (N := N) (𝟙 M.X) (𝟙 N.X) (𝟙 M.X) (𝟙 N.X)
    (Category.id_comp _) (Category.id_comp _) _ _

theorem comapTensorInv_comapTensorHom (M N : Mod D 𝔸.obj.1) :
    t.comapTensorInv e he M N ≫ t.comapTensorHom e he M N = 𝟙 _ :=
  t.tensorDesc_comp_eq_id (M' := M) (M := (Mod.comap (D := D) e.hom).obj M) (N' := N)
    (N := (Mod.comap (D := D) e.hom).obj N) (𝟙 M.X) (𝟙 N.X) (𝟙 M.X) (𝟙 N.X)
    (Category.id_comp _) (Category.id_comp _) _ _

/-- The unit constraint of restriction of scalars: the unit object is the regular module, and
the automorphism `e` carries the regular module to its restriction. -/
def comapUnitIso :
    𝟙_ (Mod D 𝔸.obj.1) ≅ (Mod.comap (D := D) e.hom).obj (𝟙_ (Mod D 𝔸.obj.1)) :=
  t.unitIso.symm ≪≫ comapRegularIso e ≪≫ (Mod.comap (D := D) e.hom).mapIso t.unitIso

/-- The unit constraint fixes the unit of the lax structure of the forgetful functor. -/
theorem eps_comapUnitIso : t.eps ≫ (t.comapUnitIso e).hom.hom = t.eps :=
  (congrArg (· ≫ (t.comapUnitIso e).hom.hom) t.one_unitIso.symm).trans
    ((unit_comp_inv_comp_hom e t.unitIso.hom.hom t.unitIso.inv.hom
      (congrArg Mod.Hom.hom t.unitIso.hom_inv_id)).trans t.one_unitIso)

variable (hs : ∀ M N : Mod D 𝔸.obj.1, IsSplitEpi (t.mu M N))

include hs in
/-- The tensorator is semilinear for `e`. -/
theorem smul_comapTensorHom (M N : Mod D 𝔸.obj.1) :
    ModObj.smul (M := 𝔸.obj.1)
        (X := ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X) ≫
      t.comapTensorHom e he M N =
    𝔸.obj.1 ◁ t.comapTensorHom e he M N ≫ e.hom ▷ (M ⊗ N).X ≫
      ModObj.smul (M := 𝔸.obj.1) (X := (M ⊗ N).X) :=
  t.smul_tensorDesc e.hom (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
    (N' := (Mod.comap (D := D) e.hom).obj N) (N := N) (𝟙 M.X) (𝟙 N.X) hs
    (smul_comap_id e.hom M) (t.condition_comap e he M N)

include hs in
/-- The inverse of the tensorator is semilinear for the inverse of `e`. -/
theorem smul_comapTensorInv (M N : Mod D 𝔸.obj.1) :
    ModObj.smul (M := 𝔸.obj.1) (X := (M ⊗ N).X) ≫ t.comapTensorInv e he M N =
    𝔸.obj.1 ◁ t.comapTensorInv e he M N ≫
      e.inv ▷ ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X ≫
        ModObj.smul (M := 𝔸.obj.1)
          (X := ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X) :=
  t.smul_tensorDesc e.inv (M' := M) (M := (Mod.comap (D := D) e.hom).obj M) (N' := N)
    (N := (Mod.comap (D := D) e.hom).obj N) (𝟙 M.X) (𝟙 N.X) hs (smul_id_comap e M)
    (t.condition_comap' e he M N)

/-- The tensorator of restriction of scalars, as an isomorphism of modules. -/
def comapTensorIso (M N : Mod D 𝔸.obj.1) :
    (Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N ≅
      (Mod.comap (D := D) e.hom).obj (M ⊗ N) where
  hom := Mod.Hom.mk' (t.comapTensorHom e he M N) (t.smul_comapTensorHom e he hs M N)
  inv := Mod.Hom.mk' (t.comapTensorInv e he M N) (by
    have h := t.smul_comapTensorInv e he hs M N
    change (e.hom ▷ (M ⊗ N).X ≫ ModObj.smul (M := 𝔸.obj.1) (X := (M ⊗ N).X)) ≫
        t.comapTensorInv e he M N =
      𝔸.obj.1 ◁ t.comapTensorInv e he M N ≫ ModObj.smul (M := 𝔸.obj.1)
        (X := ((Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N).X)
    rw [Category.assoc, h, ← whisker_exchange_assoc, hom_inv_whiskerRight_assoc])
  hom_inv_id := Mod.hom_ext _ _ (t.comapTensorHom_comapTensorInv e he M N)
  inv_hom_id := Mod.hom_ext _ _ (t.comapTensorInv_comapTensorHom e he M N)

/-- Restriction of scalars along an automorphism of the algebra that commutes with the
half-braiding is a monoidal functor for the relative tensor product: the tensorator lies over
the identity of `M ⊗ N` and the unit constraint is the automorphism on the regular module. -/
def comapCoreMonoidal : (Mod.comap (D := D) e.hom).CoreMonoidal where
  εIso := t.comapUnitIso e
  μIso := t.comapTensorIso e he hs
  μIso_hom_natural_left {M N} f P := Mod.hom_ext _ _
    (t.whiskerRight_tensorDesc_comm (M₁' := (Mod.comap (D := D) e.hom).obj M)
      (M₂' := (Mod.comap (D := D) e.hom).obj N) (M₁ := M) (M₂ := N)
      (P' := (Mod.comap (D := D) e.hom).obj P) (P := P) ((Mod.comap (D := D) e.hom).map f) f
      (𝟙 M.X) (𝟙 N.X) (𝟙 P.X) ((Category.id_comp _).trans (Category.comp_id _).symm)
      (t.condition_comap e he M P) (t.condition_comap e he N P))
  μIso_hom_natural_right {M N} P f := Mod.hom_ext _ _
    (t.whiskerLeft_tensorDesc_comm (M' := (Mod.comap (D := D) e.hom).obj P) (M := P)
      (P₁' := (Mod.comap (D := D) e.hom).obj M) (P₂' := (Mod.comap (D := D) e.hom).obj N)
      (P₁ := M) (P₂ := N) ((Mod.comap (D := D) e.hom).map f) f
      (𝟙 P.X) (𝟙 M.X) (𝟙 N.X) ((Category.id_comp _).trans (Category.comp_id _).symm)
      (t.condition_comap e he P M) (t.condition_comap e he P N))
  associativity M N P := Mod.hom_ext _ _ (by
    have hl := t.condition_of_semilinear e.hom
      (M' := (Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N) (M := M ⊗ N)
      (N' := (Mod.comap (D := D) e.hom).obj P) (N := P) (t.comapTensorHom e he M N) (𝟙 P.X) he
      (t.smul_comapTensorHom e he hs M N) (smul_comap_id e.hom P)
    have hr := t.condition_of_semilinear e.hom (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (N' := (Mod.comap (D := D) e.hom).obj N ⊗ (Mod.comap (D := D) e.hom).obj P) (N := N ⊗ P)
      (𝟙 M.X) (t.comapTensorHom e he N P) he (smul_comap_id e.hom M)
      (t.smul_comapTensorHom e he hs N P)
    have a := t.whiskerRight_tensorDesc
      (M'' := (Mod.comap (D := D) e.hom).obj M ⊗ (Mod.comap (D := D) e.hom).obj N)
      (M' := (Mod.comap (D := D) e.hom).obj (M ⊗ N)) (M := M ⊗ N)
      (N' := (Mod.comap (D := D) e.hom).obj P) (N := P) (t.comapTensorIso e he hs M N).hom
      (𝟙 (M ⊗ N).X) (𝟙 P.X) (t.comapTensorHom e he M N) (Category.comp_id _)
      (t.condition_comap e he (M ⊗ N) P) hl
    have b := t.whiskerLeft_tensorDesc (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (N'' := (Mod.comap (D := D) e.hom).obj N ⊗ (Mod.comap (D := D) e.hom).obj P)
      (N' := (Mod.comap (D := D) e.hom).obj (N ⊗ P)) (N := N ⊗ P)
      (t.comapTensorIso e he hs N P).hom (𝟙 M.X) (𝟙 (N ⊗ P).X) (t.comapTensorHom e he N P)
      (Category.comp_id _) (t.condition_comap e he M (N ⊗ P)) hr
    have c := t.tensorDesc_associator hs (M₁' := (Mod.comap (D := D) e.hom).obj M)
      (M₂' := (Mod.comap (D := D) e.hom).obj N) (M₃' := (Mod.comap (D := D) e.hom).obj P)
      (M₁ := M) (M₂ := N) (M₃ := P) (𝟙 M.X) (𝟙 N.X) (𝟙 P.X) (t.condition_comap e he M N)
      (t.condition_comap e he N P) hl hr
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (α_ M N P).hom.hom) a).trans
      (c.trans (congrArg ((α_ ((Mod.comap (D := D) e.hom).obj M)
        ((Mod.comap (D := D) e.hom).obj N) ((Mod.comap (D := D) e.hom).obj P)).hom.hom ≫ ·)
        b.symm))))
  left_unitality M := Mod.hom_ext _ _ (by
    have hu := t.condition_of_semilinear e.hom (M' := 𝟙_ (Mod D 𝔸.obj.1))
      (M := 𝟙_ (Mod D 𝔸.obj.1)) (N' := (Mod.comap (D := D) e.hom).obj M) (N := M)
      (t.comapUnitIso e).hom.hom (𝟙 M.X) he
      (IsModHom.smul_hom (A := 𝔸.obj.1) (f := (t.comapUnitIso e).hom.hom))
      (smul_comap_id e.hom M)
    have a := t.whiskerRight_tensorDesc (M'' := 𝟙_ (Mod D 𝔸.obj.1))
      (M' := (Mod.comap (D := D) e.hom).obj (𝟙_ (Mod D 𝔸.obj.1))) (M := 𝟙_ (Mod D 𝔸.obj.1))
      (N' := (Mod.comap (D := D) e.hom).obj M) (N := M) (t.comapUnitIso e).hom
      (𝟙 (𝟙_ (Mod D 𝔸.obj.1)).X) (𝟙 M.X) (t.comapUnitIso e).hom.hom (Category.comp_id _)
      (t.condition_comap e he (𝟙_ _) M) hu
    have c := t.tensorDesc_leftUnitor (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (t.comapUnitIso e).hom.hom (t.eps_comapUnitIso e) (𝟙 M.X) hu
    exact ((Category.comp_id _).symm.trans c.symm).trans
      ((congrArg (· ≫ (λ_ M).hom.hom) a.symm).trans (Category.assoc _ _ _)))
  right_unitality M := Mod.hom_ext _ _ (by
    have hu := t.condition_of_semilinear e.hom (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (N' := 𝟙_ (Mod D 𝔸.obj.1)) (N := 𝟙_ (Mod D 𝔸.obj.1)) (𝟙 M.X)
      (t.comapUnitIso e).hom.hom he (smul_comap_id e.hom M)
      (IsModHom.smul_hom (A := 𝔸.obj.1) (f := (t.comapUnitIso e).hom.hom))
    have a := t.whiskerLeft_tensorDesc (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (N'' := 𝟙_ (Mod D 𝔸.obj.1))
      (N' := (Mod.comap (D := D) e.hom).obj (𝟙_ (Mod D 𝔸.obj.1))) (N := 𝟙_ (Mod D 𝔸.obj.1))
      (t.comapUnitIso e).hom (𝟙 M.X) (𝟙 (𝟙_ (Mod D 𝔸.obj.1)).X) (t.comapUnitIso e).hom.hom
      (Category.comp_id _) (t.condition_comap e he M (𝟙_ _)) hu
    have c := t.tensorDesc_rightUnitor (M' := (Mod.comap (D := D) e.hom).obj M) (M := M)
      (t.comapUnitIso e).hom.hom (t.eps_comapUnitIso e) (𝟙 M.X) hu
    exact ((Category.comp_id _).symm.trans c.symm).trans
      ((congrArg (· ≫ (ρ_ M).hom.hom) a.symm).trans (Category.assoc _ _ _)))

end TargetData

end CategoryTheory.CentralCommAlgebra
