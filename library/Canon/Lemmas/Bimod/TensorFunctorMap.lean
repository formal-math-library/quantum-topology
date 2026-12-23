/-
Maps between tensor functors of bimodules.
-/
import Canon.CategoryTheory.Monoidal.Module.RelativeTensor

/-!
# The functoriality of tensoring with a bimodule

Let `N` and `N'` be `S`-`R`-bimodules in a monoidal category whose tensor products preserve
colimits, and `G`, `G'` functors exhibited as `N ⊗_R -` and `N' ⊗_R -`. A bimodule map `f`
induces a unique transformation `G ⟶ G'` under the projections; it commutes with the lineators,
and its formation respects identities and composition.

* `Bimod.TensorFunctorData.map`: that transformation, with `π_map_app` characterising it.
* `Bimod.TensorFunctorData.natTrans_ext`: the uniqueness.
* `Bimod.TensorFunctorData.map_id`, `map_comp`, `mapIso`: the functoriality.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod.TensorFunctorData

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A}
  {N N' N'' : Bimod S R} {G G' G'' : Mod A R.X ⥤ Mod A S.X}
  [G.RightLinear A] [G'.RightLinear A] [G''.RightLinear A]

/-- Two maps out of a tensor product that agree after the projection are equal. -/
theorem hom_ext (T : TensorFunctorData N G) {X : Mod A R.X} {Z : A}
    {a b : (G.obj X).X ⟶ Z} (h : T.π X ≫ a = T.π X ≫ b) : a = b :=
  Cofork.IsColimit.hom_ext (T.isColimit X) h

/-- The projection onto a tensor product is an epimorphism. -/
theorem epi_π (T : TensorFunctorData N G) (X : Mod A R.X) : Epi (T.π X) :=
  ⟨fun _ _ h => T.hom_ext h⟩

/-- A natural transformation between tensor functors is determined after the projections. -/
theorem natTrans_ext (T : TensorFunctorData N G) {F : Mod A R.X ⥤ Mod A S.X} {α β : G ⟶ F}
    (h : ∀ X, T.π X ≫ (α.app X).hom = T.π X ≫ (β.app X).hom) : α = β :=
  NatTrans.ext (funext fun X => Mod.hom_ext _ _ (T.hom_ext (h X)))

/-- The map of underlying objects induced on tensor products by a map of bimodules. -/
noncomputable def descHom (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (f : N ⟶ N') (X : Mod A R.X) : (G.obj X).X ⟶ (G'.obj X).X :=
  Cofork.IsColimit.desc (T.isColimit X) (f.hom ▷ X.X ≫ T'.π X) (by
    rw [← comp_whiskerRight_assoc, f.right_act_hom, comp_whiskerRight_assoc, T'.balanced,
      Category.assoc, Category.assoc, associator_naturality_left_assoc, whisker_exchange_assoc])

@[reassoc (attr := simp)]
theorem π_descHom (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (f : N ⟶ N') (X : Mod A R.X) : T.π X ≫ descHom T T' f X = f.hom ▷ X.X ≫ T'.π X :=
  Cofork.IsColimit.π_desc' (T.isColimit X) _ _

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

/-- The induced map commutes with the actions of `S`. -/
theorem smul_descHom (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (f : N ⟶ N') (X : Mod A R.X) :
    ModObj.smul (M := S.X) (X := (G.obj X).X) ≫ descHom T T' f X =
      S.X ◁ descHom T T' f X ≫ ModObj.smul (M := S.X) (X := (G'.obj X).X) := by
  have := T.epi_π X
  have : Epi (S.X ◁ T.π X) := (tensorLeft S.X).map_epi (T.π X)
  rw [← cancel_epi (S.X ◁ T.π X), reassoc_of% T.π_smul X, π_descHom,
    ← whiskerLeft_comp_assoc, π_descHom, whiskerLeft_comp_assoc, T'.π_smul X,
    ← comp_whiskerRight_assoc, f.left_act_hom, comp_whiskerRight_assoc,
    associator_inv_naturality_middle_assoc]

/-- The transformation of tensor functors induced by a map of bimodules. -/
noncomputable def map (T : TensorFunctorData N G) (T' : TensorFunctorData N' G') (f : N ⟶ N') :
    G ⟶ G' where
  app X := Mod.Hom.mk' (descHom T T' f X) (smul_descHom T T' f X)
  naturality X Y g := Mod.hom_ext _ _ (T.hom_ext (by
    change T.π X ≫ (G.map g).hom ≫ descHom T T' f Y = T.π X ≫ descHom T T' f X ≫ (G'.map g).hom
    rw [← reassoc_of% T.naturality g, π_descHom, π_descHom_assoc, ← T'.naturality g,
      whisker_exchange_assoc]))

/-- The induced transformation is `f ⊗ X` under the projections. -/
@[reassoc]
theorem π_map_app (T : TensorFunctorData N G) (T' : TensorFunctorData N' G') (f : N ⟶ N')
    (X : Mod A R.X) : T.π X ≫ ((map T T' f).app X).hom = f.hom ▷ X.X ≫ T'.π X :=
  π_descHom T T' f X

/-- A transformation that is `f ⊗ X` under the projections is the induced one. -/
theorem eq_map (T : TensorFunctorData N G) (T' : TensorFunctorData N' G') (f : N ⟶ N')
    (α : G ⟶ G') (h : ∀ X, T.π X ≫ (α.app X).hom = f.hom ▷ X.X ≫ T'.π X) :
    α = map T T' f :=
  T.natTrans_ext fun X => (h X).trans (π_map_app T T' f X).symm

/-- The identity induces the identity. -/
theorem map_id (T : TensorFunctorData N G) : map T T (𝟙 N) = 𝟙 G :=
  (eq_map T T (𝟙 N) (𝟙 G) fun X => by
    change T.π X ≫ 𝟙 _ = 𝟙 N.X ▷ X.X ≫ T.π X
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]).symm

/-- A composite induces the composite. -/
theorem map_comp (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (T'' : TensorFunctorData N'' G'') (f : N ⟶ N') (g : N' ⟶ N'') :
    map T T'' (f ≫ g) = map T T' f ≫ map T' T'' g :=
  (eq_map T T'' (f ≫ g) _ fun X => by
    change T.π X ≫ ((map T T' f).app X).hom ≫ ((map T' T'' g).app X).hom =
      (f.hom ≫ g.hom) ▷ X.X ≫ T''.π X
    rw [π_map_app_assoc, π_map_app, comp_whiskerRight_assoc]).symm

/-- An isomorphism of bimodules induces an isomorphism of tensor functors. -/
@[simps]
noncomputable def mapIso (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (f : N ≅ N') : G ≅ G' where
  hom := map T T' f.hom
  inv := map T' T f.inv
  hom_inv_id := by rw [← map_comp, f.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, f.inv_hom_id, map_id]

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The induced transformation commutes with the lineators. -/
theorem isRightLinear_map (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (f : N ⟶ N') : NatTrans.IsRightLinear A (map T T' f) := by
  intro X a
  have := T.epi_π X
  have : Epi (T.π X ▷ a) := (tensorRight a).map_epi (T.π X)
  apply Mod.hom_ext
  change ((map T T' f).app X).hom ▷ a ≫ (μᵣ G' X a).hom =
    (μᵣ G X a).hom ≫ ((map T T' f).app (X ⊙ᵣ a)).hom
  rw [← cancel_epi (T.π X ▷ a), ← comp_whiskerRight_assoc, π_map_app, comp_whiskerRight_assoc,
    ← cancel_epi (α_ N.X X.X a).inv, reassoc_of% T.π_μᵣ X a, π_map_app,
    ← associator_inv_naturality_left_assoc, T'.π_μᵣ X a]
  rfl

end Bimod.TensorFunctorData
