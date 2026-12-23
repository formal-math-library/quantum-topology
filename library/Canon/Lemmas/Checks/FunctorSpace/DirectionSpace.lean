import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Shapes
import Canon.Lemmas.HigherFusion.Condensation.SourceCells

/-!
# Coherent transformations out of products with represented diagrams

For a functor `p : D ⥤ C` and two diagrams `F`, `G` of simplicial sets on `D` the spaces of
coherent transformations from `F × C(c, p -)` to `G` form a diagram on `C`.  Maps into it out of a
diagram of sets `U` are the coherent transformations from `F × (U ∘ p)` to `G`, so it restricts to
subshapes by fibrations when `G` has Kan levels.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The diagram of the spaces of coherent transformations out of the products of `F` with the
diagrams represented along `p`. -/
def directionSpace (p : D ⥤ C) (F G : D ⥤ SSet.{u}) : C ⥤ SSet.{u} where
  obj c := coherentNat (F ⊗ (p ⋙ corepresented.{u} c ⋙ discrete)) G
  map f := HigherCat.coherentNat.precomp
    (F ◁ Functor.whiskerLeft p (Functor.whiskerRight (corepresented.map f) discrete)) G
  map_id c := by
    rw [corepresented.map_id, Functor.whiskerRight_id', Functor.whiskerLeft_id',
      MonoidalCategory.whiskerLeft_id, HigherCat.coherentNat.precomp_id]
  map_comp f g := by
    rw [corepresented.map_comp, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, HigherCat.coherentNat.precomp_comp]

variable {p : D ⥤ C} {F G : D ⥤ SSet.{u}} {U V : C ⥤ Type u}

/-- Restriction of coherent transformations along a map of diagrams of sets on `C`. -/
abbrev directionRes (p : D ⥤ C) (F G : D ⥤ SSet.{u}) (α : U ⟶ V) :
    coherentNat (F ⊗ (p ⋙ V ⋙ discrete)) G ⟶ coherentNat (F ⊗ (p ⋙ U ⋙ discrete)) G :=
  HigherCat.coherentNat.precomp (F ◁ Functor.whiskerLeft p (Functor.whiskerRight α discrete)) G

/-- The map out of a represented diagram given by an element. -/
def ofElement {c : C} (x : U.obj c) : corepresented.{u} c ⟶ U where
  app d := ↾fun f => U.map f.down x
  naturality d d' g := by
    ext f
    exact ConcreteCategory.congr_hom (U.map_comp f.down g) x

/-- The map of the image of an element. -/
theorem map_comp_ofElement {c c' : C} (f : c ⟶ c') (x : U.obj c) :
    corepresented.map f ≫ ofElement x = ofElement (U.map f x) := by
  ext d g
  exact ConcreteCategory.congr_hom (U.map_comp f g.down) x

/-- The coherent family of a map into the diagram of coherent transformations. -/
def gluedFamily {q : SimplexCategoryᵒᵖ} (s : U ⟶ (directionSpace p F G).flip.obj q) :
    CoherentFamily (F ⊗ (p ⋙ U ⋙ discrete)) G (SSet.stdSimplex.obj q.unop) := fun m σ =>
  { app := fun Δ => ↾fun x => ((s.app (p.obj σ.left) x.1.2).1 m σ).app Δ
      ⟨⟨x.1.1, ULift.up (𝟙 _)⟩, x.2⟩
    naturality := fun Δ Δ' θ => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      exact NatTrans.naturality_apply ((s.app (p.obj σ.left) x.1.2).1 m σ) θ
        (⟨⟨x.1.1, ULift.up (𝟙 _)⟩, x.2⟩ : ((F ⊗ (p ⋙ corepresented.{u} (p.obj σ.left) ⋙
          discrete)).obj σ.left ⊗ Δ[m] ⊗ SSet.stdSimplex.obj q.unop).obj Δ) }

/-- The value of the family of a map at an element carried along an arrow. -/
theorem app_map_apply {q : SimplexCategoryᵒᵖ} (s : U ⟶ (directionSpace p F G).flip.obj q) {c c' : C}
    (g : c ⟶ c') (x : U.obj c) {m : ℕ} (σ : ComposableArrows D m) {Δ : SimplexCategoryᵒᵖ}
    (a : (F.obj σ.left).obj Δ) (h : c' ⟶ p.obj σ.left)
    (t : (Δ[m] ⊗ SSet.stdSimplex.obj q.unop : SSet.{u}).obj Δ) :
    ((s.app c' (U.map g x)).1 m σ).app Δ ⟨⟨a, ULift.up h⟩, t⟩ =
      ((s.app c x).1 m σ).app Δ ⟨⟨a, ULift.up (g ≫ h)⟩, t⟩ := by
  have e := NatTrans.naturality_apply s g x
  exact congrArg (fun φ : (coherentNat (F ⊗ (p ⋙ corepresented.{u} c' ⋙ discrete)) G).obj q =>
    (φ.1 m σ).app Δ ⟨⟨a, ULift.up h⟩, t⟩) e

/-- The family of a map is coherent. -/
theorem gluedFamily_isCoherent {q : SimplexCategoryᵒᵖ}
    (s : U ⟶ (directionSpace p F G).flip.obj q) : (gluedFamily s).IsCoherent := fun k m θ σ => by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨⟨a, x⟩, t, r⟩ => ?_
  let g := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  refine (congrArg ((G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ)
    ((app_map_apply s (p.map g) x ((nerve D).map θ.op σ) ((F.map g).app Δ a) (𝟙 _) ⟨t, r⟩).trans
      ?_)).trans ((s.app (p.obj σ.left) x).2.app_apply θ σ ⟨a, ULift.up (𝟙 _)⟩ t r)
  exact congrArg (fun h => ((s.app (p.obj σ.left) x).1 k ((nerve D).map θ.op σ)).app Δ
    ⟨⟨(F.map g).app Δ a, ULift.up h⟩, t, r⟩) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The restrictions of a coherent transformation to the elements of a diagram of sets. -/
def restrictToElements {q : SimplexCategoryᵒᵖ}
    (φ : (coherentNat (F ⊗ (p ⋙ U ⋙ discrete)) G).obj q) :
    U ⟶ (directionSpace p F G).flip.obj q where
  app c := ↾fun x => (directionRes p F G (ofElement x)).app q φ
  naturality c c' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine funext fun m => funext fun σ => SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨a, h⟩, t⟩
    exact congrArg (fun y => (φ.1 m σ).app Δ ⟨⟨a, y⟩, t⟩)
      (ConcreteCategory.congr_hom (U.map_comp f h.down) x).symm

/-- **Maps out of a diagram of sets** into the diagram of coherent transformations are the
coherent transformations out of its product with `F`. -/
def shapeDirectionIso (p : D ⥤ C) (F G : D ⥤ SSet.{u}) (U : C ⥤ Type u) :
    shapeSpace U (directionSpace p F G) ≅ coherentNat (F ⊗ (p ⋙ U ⋙ discrete)) G :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := fun s => ⟨gluedFamily s, gluedFamily_isCoherent s⟩
      invFun := restrictToElements
      left_inv := fun s => by
        refine shapeSpace.hom_ext fun c x => Subtype.ext ?_
        refine funext fun m => funext fun σ => SSet.hom_ext fun Δ =>
          ConcreteCategory.hom_ext _ _ ?_
        rintro ⟨⟨a, ⟨h⟩⟩, t⟩
        refine (app_map_apply s h x σ a (𝟙 _) t).trans ?_
        exact congrArg (fun g => ((s.app c x).1 m σ).app Δ ⟨⟨a, ULift.up g⟩, t⟩)
          (Category.comp_id h)
      right_inv := fun φ => by
        refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun Δ =>
          ConcreteCategory.hom_ext _ _ ?_)
        rintro ⟨⟨a, x⟩, t⟩
        exact congrArg (fun y => (φ.1 m σ).app Δ ⟨⟨a, y⟩, t⟩)
          (ConcreteCategory.congr_hom (U.map_id (p.obj σ.left)) x) })
    (fun θ => rfl)

/-- The identification is natural in the diagram of sets. -/
theorem res_comp_shapeDirectionIso (α : U ⟶ V) :
    shapeSpace.res α (directionSpace p F G) ≫ (shapeDirectionIso p F G U).hom =
      (shapeDirectionIso p F G V).hom ≫ directionRes p F G α :=
  rfl

/-- The diagram of coherent transformations into a diagram of Kan complexes restricts to subshapes
by fibrations. -/
theorem hasFibrantRestrictions_directionSpace (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HasFibrantRestrictions (directionSpace p F G) := by
  intro c U
  have : ∀ d, Mono ((F ◁ Functor.whiskerLeft p (Functor.whiskerRight U.ι discrete)).app d) :=
    fun d => (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 fun x y h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
  have := HigherCat.coherentNat.fibration_precomp_of_mono
    (F ◁ Functor.whiskerLeft p (Functor.whiskerRight U.ι discrete)) hG
  rw [show shapeSpace.res U.ι (directionSpace p F G) = (shapeDirectionIso p F G _).hom ≫
      directionRes p F G U.ι ≫ (shapeDirectionIso p F G _).inv by
    rw [← Category.assoc, Iso.eq_comp_inv, res_comp_shapeDirectionIso]]
  infer_instance

end Checks.FunctorSpace
