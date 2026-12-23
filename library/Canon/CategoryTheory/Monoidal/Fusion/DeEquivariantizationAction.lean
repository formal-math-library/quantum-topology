import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.CentralFunctor

open MonoidalLeftAction

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The image `T(r_g) : A ⟶ A` of the right translation `r_g` of `Fun(G)` under the tensor functor
`Rep(G) → Z(D) → D`: the action of `G` on `A` by right translations.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def algebraTranslation (g : G) : T.algebra ⟶ T.algebra :=
  (T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G g)

/-- `T(r_g)` is an algebra endomorphism of `A`: the image of one under a monoidal functor.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
instance algebraTranslation_isMonHom (g : G) : IsMonHom (T.algebraTranslation g) :=
  Functor.map.instIsMonHom ..

/-- `T(r_g) ≫ T(r_h) = T(r_{hg})`: `g ↦ T(r_g)` is a homomorphism `G →* End A`.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem algebraTranslation_comp (g h : G) :
    T.algebraTranslation g ≫ T.algebraTranslation h = T.algebraTranslation (h * g) := by
  rw [algebraTranslation, algebraTranslation, algebraTranslation, ← Functor.map_comp]
  congr 1
  exact ((Rep.FinDim.rightTranslationHom k G).map_mul h g).symm

/-- `T(r_1) = 𝟙`.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem algebraTranslation_one : T.algebraTranslation (1 : G) = 𝟙 _ := by
  rw [algebraTranslation, show Rep.FinDim.rightTranslation k G 1 = 𝟙 _ from
    (Rep.FinDim.rightTranslationHom k G).map_one, Functor.map_id]

/-- Restriction of scalars along equal algebra maps `A ⟶ A`: identity on underlying objects.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4, pdf p. 35.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def comapIsoOfEq {f f' : T.algebra ⟶ T.algebra} [IsMonHom f] [IsMonHom f'] (h : f = f') :
    Mod.comap (D := D) f ≅ Mod.comap (D := D) f' :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by subst h; simp)
                inv := Mod.Hom.mk' (𝟙 _) (by subst h; simp)
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restriction of scalars along `f ≫ f'` is restriction along `f'`, then along `f`.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4, pdf p. 35.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def comapComp (f f' : T.algebra ⟶ T.algebra) [IsMonHom f] [IsMonHom f'] :
    Mod.comap (D := D) f' ⋙ Mod.comap (D := D) f ≅ Mod.comap (D := D) (f ≫ f') :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (f ⊵ₗ M.X ≫ f' ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ (f ≫ f') ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)
                  simp only [Category.comp_id, actionHomRight_id, comp_actionHomLeft,
                    Category.assoc, Category.id_comp])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change ((f ≫ f') ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ f ⊵ₗ M.X ≫ f' ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)
                  simp only [comp_actionHomLeft, Category.assoc, Category.comp_id,
                    actionHomRight_id, Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restriction of scalars along `𝟙 A` is the identity functor.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4, pdf p. 35.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def comapId : Mod.comap (D := D) (𝟙 T.algebra) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => { hom := Mod.Hom.mk' (𝟙 _) (by
                  change (𝟙 _ ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ ModObj.smul (M := T.algebra) (X := M.X)
                  simp only [id_actionHomLeft, Category.id_comp, Category.comp_id,
                    actionHomRight_id])
                inv := Mod.Hom.mk' (𝟙 _) (by
                  change ModObj.smul (M := T.algebra) (X := M.X) ≫ 𝟙 _ =
                    _ ⊴ₗ 𝟙 _ ≫ 𝟙 _ ⊵ₗ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X)
                  simp only [Category.comp_id, actionHomRight_id, id_actionHomLeft,
                    Category.id_comp])
                hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
                inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The action of `g ∈ G` on the fiber category `D_G = Mod D A`: `T_g = Res_{T(r_{g⁻¹})}`, the
`A`-module `M` with `A` acting through the right translation `T(r_{g⁻¹})`, morphisms unchanged.
This gives the action of `G` on `D_G` described in the source; only the functors and their
composition isomorphisms are given here, not a tensor structure on `T_g`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def deEquivTranslate (g : G) : T.DeEquivariantization ⥤ T.DeEquivariantization :=
  Mod.comap (T.algebraTranslation g⁻¹)

/-- `T_g ≅ T_{g'}` when `g = g'` (identity on underlying objects).

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def deEquivTranslateIsoOfEq {g g' : G} (h : g = g') :
    T.deEquivTranslate g ≅ T.deEquivTranslate g' :=
  T.comapIsoOfEq (by rw [h])

/-- `T_1 ≅ 𝟭`: `r_1` is the identity (identity on underlying objects).
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def deEquivTranslateOneIso : T.deEquivTranslate (1 : G) ≅ 𝟭 _ :=
  T.comapIsoOfEq (by rw [inv_one, algebraTranslation_one]) ≪≫ T.comapId

/-- `T_g ∘ T_h ≅ T_{gh}`, from `T(r_{g⁻¹}) ≫ T(r_{h⁻¹}) = T(r_{(gh)⁻¹})` (identity on underlying
objects).
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def deEquivTranslateMulIso (g h : G) :
    T.deEquivTranslate h ⋙ T.deEquivTranslate g ≅ T.deEquivTranslate (g * h) :=
  T.comapComp _ _ ≪≫ T.comapIsoOfEq (by rw [algebraTranslation_comp, mul_inv_rev])

end CategoryTheory.CentralFunctor
