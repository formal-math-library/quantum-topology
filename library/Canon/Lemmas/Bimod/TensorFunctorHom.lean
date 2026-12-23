/-
Transformations between tensor functors of bimodules.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.Bimod.RightLinearTensor
import Canon.Lemmas.Bimod.TensorFunctorMap

/-!
# The module transformations between tensor functors are the bimodule maps

Let `N` and `N'` be `S`-`R`-bimodules and `G`, `G'` module functors exhibited as `N ⊗_R -` and
`N' ⊗_R -`. The unit of `R` identifies `N` with the bimodule `G R`, so a module transformation
`G ⟶ G'` is induced by exactly one bimodule map. A tensor functor is linear.

* `Bimod.TensorFunctorData.isoOfRightLinear`: the bimodule is the image of the regular module.
* `Bimod.TensorFunctorData.exists_map_eq`, `Bimod.TensorFunctorData.map_injective`: the
  transformations are the bimodule maps.
* `Bimod.TensorFunctorData.additive`, `Bimod.TensorFunctorData.linear`: linearity.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A}

/-- The component of a module transformation at the regular module is a map of the bimodules. -/
def ofRightLinearHom {F F' : Mod A R.X ⥤ Mod A S.X} [F.LaxRightLinear A] [F'.LaxRightLinear A]
    (α : F ⟶ F') (hα : NatTrans.IsRightLinear A α) : ofRightLinear F ⟶ ofRightLinear F' where
  hom := (α.app (regularLeft R)).hom
  left_act_hom := (α.app (regularLeft R)).isModHom.smul_hom
  right_act_hom := by
    have h : α.app (regularLeft R) ⊵ᵣ R.X ≫ actProj F' (regularLeft R) =
        actProj F (regularLeft R) ≫ α.app (regularLeft R) := by
      rw [actProj, actProj, reassoc_of% (hα (regularLeft R) R.X), Category.assoc, α.naturality]
    exact (congrArg Mod.Hom.hom h).symm

namespace TensorFunctorData

variable {N N' : Bimod S R} {G G' : Mod A R.X ⥤ Mod A S.X} [G.RightLinear A]
  [G'.RightLinear A]

/-- The map `N ⟶ N ⊗_R R` given by the unit. -/
def unitHom (T : TensorFunctorData N G) : N.X ⟶ (G.obj (regularLeft R)).X :=
  (ρ_ N.X).inv ≫ N.X ◁ η[R.X] ≫ T.π (regularLeft R)

/-- The action on the right of `N` factors through the projection onto `N ⊗_R R`. -/
theorem actRight_unitHom (T : TensorFunctorData N G) :
    N.actRight ≫ unitHom T = T.π (regularLeft R) := by
  have h : N.actRight ▷ R.X ≫ T.π (regularLeft R) =
      ((α_ N.X R.X R.X).hom ≫ N.X ◁ μ[R.X]) ≫ T.π (regularLeft R) := T.balanced (regularLeft R)
  calc N.actRight ≫ unitHom T
      = (ρ_ (N.X ⊗ R.X)).inv ≫ (N.actRight ▷ 𝟙_ A ≫ N.X ◁ η[R.X]) ≫ T.π (regularLeft R) := by
        unfold unitHom; monoidal
    _ = (ρ_ (N.X ⊗ R.X)).inv ≫ (N.X ⊗ R.X) ◁ η[R.X] ≫
          N.actRight ▷ R.X ≫ T.π (regularLeft R) := by
        rw [← whisker_exchange, Category.assoc]
    _ = (ρ_ (N.X ⊗ R.X)).inv ≫ (α_ N.X R.X (𝟙_ A)).hom ≫
          N.X ◁ (R.X ◁ η[R.X] ≫ μ[R.X]) ≫ T.π (regularLeft R) := by
        rw [h]; monoidal
    _ = T.π (regularLeft R) := by rw [MonObj.mul_one]; monoidal

/-- The projection is the unit followed by the projection of the functor. -/
theorem unitHom_actProj (T : TensorFunctorData N G) (X : Mod A R.X) :
    unitHom T ▷ X.X ≫ (actProj G X).hom = T.π X := by
  have h₁ := T.π_μᵣ (regularLeft R) X.X
  rw [Iso.inv_comp_eq] at h₁
  have h₂ : N.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ T.π X =
      T.π (regularLeft R ⊙ᵣ X.X) ≫ (G.map (actModHom X)).hom := T.naturality (actModHom X)
  change unitHom T ▷ X.X ≫ (μᵣ G (regularLeft R) X.X).hom ≫ (G.map (actModHom X)).hom = T.π X
  calc unitHom T ▷ X.X ≫ (μᵣ G (regularLeft R) X.X).hom ≫ (G.map (actModHom X)).hom
      = ((ρ_ N.X).inv ≫ N.X ◁ η[R.X]) ▷ X.X ≫
          ((T.π (regularLeft R)) ▷ X.X ≫ (μᵣ G (regularLeft R) X.X).hom) ≫
            (G.map (actModHom X)).hom := by
        unfold unitHom; simp only [comp_whiskerRight, Category.assoc]
    _ = ((ρ_ N.X).inv ≫ N.X ◁ η[R.X]) ▷ X.X ≫ (α_ N.X R.X X.X).hom ≫
          T.π (regularLeft R ⊙ᵣ X.X) ≫ (G.map (actModHom X)).hom := by
        erw [h₁]; rw [Category.assoc]
    _ = N.X ◁ ((λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ ModObj.smul (M := R.X) (X := X.X)) ≫ T.π X := by
        rw [← h₂]; monoidal
    _ = T.π X := by
        erw [ModObj.one_smul_self R.X X.X, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The inverse of `unitHom`: the action on the right of `N`. -/
noncomputable def unitInv (T : TensorFunctorData N G) : (G.obj (regularLeft R)).X ⟶ N.X :=
  Cofork.IsColimit.desc (T.isColimit (regularLeft R)) N.actRight (by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((Iso.inv_comp_eq _).1 N.right_assoc.symm))

@[reassoc]
theorem π_unitInv (T : TensorFunctorData N G) :
    T.π (regularLeft R) ≫ unitInv T = N.actRight :=
  Cofork.IsColimit.π_desc' (T.isColimit (regularLeft R)) _ _

theorem unitHom_unitInv (T : TensorFunctorData N G) : unitHom T ≫ unitInv T = 𝟙 N.X := by
  rw [unitHom, Category.assoc, Category.assoc, π_unitInv, N.actRight_one, Iso.inv_hom_id]

theorem unitInv_unitHom (T : TensorFunctorData N G) :
    unitInv T ≫ unitHom T = 𝟙 (G.obj (regularLeft R)).X :=
  T.hom_ext (by rw [π_unitInv_assoc, actRight_unitHom, Category.comp_id])

/-- The bimodule of a tensor functor is the image of the regular module. -/
noncomputable def isoOfRightLinear (T : TensorFunctorData N G) : N ≅ ofRightLinear G :=
  Bimod.isoOfIso ⟨unitHom T, unitInv T, unitHom_unitInv T, unitInv_unitHom T⟩
    (by
      change N.actLeft ≫ unitHom T =
        S.X ◁ unitHom T ≫ ModObj.smul (M := S.X) (X := (G.obj (regularLeft R)).X)
      calc N.actLeft ≫ unitHom T
          = (ρ_ (S.X ⊗ N.X)).inv ≫ (N.actLeft ▷ 𝟙_ A ≫ N.X ◁ η[R.X]) ≫ T.π (regularLeft R) := by
            unfold unitHom; monoidal
        _ = (ρ_ (S.X ⊗ N.X)).inv ≫ (α_ S.X N.X (𝟙_ A)).hom ≫ S.X ◁ N.X ◁ η[R.X] ≫
              ((α_ S.X N.X R.X).inv ≫ N.actLeft ▷ R.X ≫ T.π (regularLeft R)) := by
            rw [← whisker_exchange]; monoidal
        _ = _ := by erw [← T.π_smul (regularLeft R)]; unfold unitHom; monoidal)
    ((actRight_unitHom T).trans (unitHom_actProj T (regularLeft R)).symm)

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

/-- Every module transformation between tensor functors is induced by a bimodule map. -/
theorem exists_map_eq (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (α : G ⟶ G') (hα : NatTrans.IsRightLinear A α) : ∃ f : N ⟶ N', map T T' f = α := by
  refine ⟨(isoOfRightLinear T).hom ≫ ofRightLinearHom α hα ≫ (isoOfRightLinear T').inv,
    (eq_map T T' _ α fun X => ?_).symm⟩
  have hX : actProj G X ≫ α.app X = α.app (regularLeft R) ⊵ᵣ X.X ≫ actProj G' X := by
    rw [actProj, actProj, reassoc_of% (hα (regularLeft R) X.X), Category.assoc, α.naturality]
  have hX' : (actProj G X).hom ≫ (α.app X).hom =
      (α.app (regularLeft R)).hom ▷ X.X ≫ (actProj G' X).hom := congrArg Mod.Hom.hom hX
  change T.π X ≫ (α.app X).hom =
    (unitHom T ≫ (α.app (regularLeft R)).hom ≫ unitInv T') ▷ X.X ≫ T'.π X
  rw [← unitHom_actProj T X, ← unitHom_actProj T' X, Category.assoc, hX',
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  congr 2
  simp only [Category.assoc]
  rw [unitInv_unitHom, Category.comp_id]

/-- A bimodule map is determined by the transformation of tensor functors it induces. -/
theorem map_injective (T : TensorFunctorData N G) (T' : TensorFunctorData N' G') {f g : N ⟶ N'}
    (h : map T T' f = map T T' g) : f = g := by
  refine Bimod.hom_ext _ _ ?_
  have hw : f.hom ▷ R.X ≫ T'.π (regularLeft R) = g.hom ▷ R.X ≫ T'.π (regularLeft R) :=
    (π_map_app T T' f (regularLeft R)).symm.trans
      ((congrArg (fun t : G ⟶ G' => T.π (regularLeft R) ≫ (t.app (regularLeft R)).hom) h).trans
        (π_map_app T T' g (regularLeft R)))
  have ha : N.actRight ≫ f.hom = N.actRight ≫ g.hom := by
    rw [f.right_act_hom, g.right_act_hom, ← π_unitInv T', reassoc_of% hw]
  calc f.hom = ((ρ_ N.X).inv ≫ N.X ◁ η[R.X] ≫ N.actRight) ≫ f.hom := by
        rw [N.actRight_one, Iso.inv_hom_id, Category.id_comp]
    _ = ((ρ_ N.X).inv ≫ N.X ◁ η[R.X] ≫ N.actRight) ≫ g.hom := by
        simp only [Category.assoc, ha]
    _ = g.hom := by rw [N.actRight_one, Iso.inv_hom_id, Category.id_comp]

variable [Preadditive A] [MonoidalPreadditive A]

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
/-- A tensor functor is additive. -/
theorem additive (T : TensorFunctorData N G) : G.Additive where
  map_add {X Y f g} := Mod.hom_ext _ _ (T.hom_ext (by
    change T.π X ≫ (G.map (f + g)).hom = T.π X ≫ ((G.map f).hom + (G.map g).hom)
    rw [← T.naturality, Preadditive.comp_add, ← T.naturality, ← T.naturality]
    change N.X ◁ (f.hom + g.hom) ≫ _ = _
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]))

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
/-- A tensor functor is linear. -/
theorem linear (k : Type w) [Semiring k] [Linear k A] [MonoidalLinear k A]
    (T : TensorFunctorData N G) : G.Linear k where
  map_smul {X Y} f r := Mod.hom_ext _ _ (T.hom_ext (by
    change T.π X ≫ (G.map (r • f)).hom = T.π X ≫ (r • (G.map f).hom)
    rw [← T.naturality, Linear.comp_smul, ← T.naturality]
    change N.X ◁ (r • f.hom) ≫ _ = _
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]))

end TensorFunctorData

end Bimod
