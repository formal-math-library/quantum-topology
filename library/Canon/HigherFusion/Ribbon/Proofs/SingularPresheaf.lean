import Canon.HigherFusion.Ribbon.Proofs.ParameterLifts
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# The singular presheaf of a presheaf of simplicial sets

Let `p` send the objects of a category to simplices of parameters.  The singular presheaf of `F`
has as `n`-simplices at `J` the natural families of `n`-simplices of `F` over the prism on `J`
and `[n]`: for a presheaf of sets, the simplices of the families of its elements in the
parameters.  It receives `F` by constant families, and for an injectively fibrant presheaf with
invariant lifts this map is a levelwise weak equivalence, the diagonal of the maps out of the
prisms.

## Main definitions

* `HigherFusion.singularPresheaf`, `HigherFusion.singularMap`, `HigherFusion.singularUnit`
* `HigherFusion.singularTensor`: a product with a simplicial set into the singular presheaf of
  the product.

## Main results

* `HigherFusion.isLevelwiseWeakEquivalence_singularUnit`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

variable {C : Type} [SmallCategory C] (p : C ⥤ SimplexCategory) {F F' : Cᵒᵖ ⥤ SSet.{0}}

/-- A natural family of `n`-simplices of `F` over the prism on `J` and `[n]`. -/
structure SingularSimplex (F : Cᵒᵖ ⥤ SSet.{0}) (J : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) where
  /-- The simplex over a map to `J` and an operator to `[n]`. -/
  app : ∀ {K : Cᵒᵖ}, (J ⟶ K) → (p.obj K.unop ⟶ n.unop) → (F.obj K).obj n
  /-- The family is natural. -/
  naturality : ∀ {K L : Cᵒᵖ} (g : K ⟶ L) (f : J ⟶ K) (q : p.obj K.unop ⟶ n.unop),
    app (f ≫ g) (p.map g.unop ≫ q) = (F.map g).app n (app f q)

variable {p}

/-- Two families with the same values are equal. -/
@[ext]
theorem SingularSimplex.ext' {J : Cᵒᵖ} {n : SimplexCategoryᵒᵖ} {σ τ : SingularSimplex p F J n}
    (h : ∀ (K : Cᵒᵖ) (f : J ⟶ K) q, σ.app f q = τ.app f q) : σ = τ := by
  obtain ⟨σ, _⟩ := σ
  obtain ⟨τ, _⟩ := τ
  have : @σ = @τ := funext fun K => funext fun f => funext fun q => h K f q
  subst this
  rfl

variable (p)

/-- The action of an operator of simplices on the natural families. -/
def SingularSimplex.reindex {J : Cᵒᵖ} {n n' : SimplexCategoryᵒᵖ} (a : n ⟶ n')
    (σ : SingularSimplex p F J n) : SingularSimplex p F J n' where
  app {K} f q := (F.obj K).map a (σ.app f (q ≫ a.unop))
  naturality {K L} g f q := by
    rw [Category.assoc, σ.naturality]
    exact (NatTrans.naturality_apply (F.map g) a _).symm

/-- The restriction of a natural family along a map of objects. -/
def SingularSimplex.restrict {J J' : Cᵒᵖ} (g : J ⟶ J') {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex p F J n) : SingularSimplex p F J' n where
  app f q := σ.app (g ≫ f) q
  naturality h f q := by rw [← Category.assoc, σ.naturality]

/-- The simplicial set of natural families at one object. -/
def singularObj (F : Cᵒᵖ ⥤ SSet.{0}) (J : Cᵒᵖ) : SSet.{0} where
  obj n := SingularSimplex p F J n
  map a := ↾fun σ => σ.reindex p a
  map_id n := by
    refine TypeCat.homEquiv.injective (funext fun σ => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    change (F.obj K).map (𝟙 n) (σ.app f (q ≫ 𝟙 n.unop)) = σ.app f q
    rw [Category.comp_id, Functor.map_id_apply]
  map_comp a b := by
    refine TypeCat.homEquiv.injective (funext fun σ => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    change (F.obj K).map (a ≫ b) (σ.app f (q ≫ b.unop ≫ a.unop)) =
      (F.obj K).map b ((F.obj K).map a (σ.app f ((q ≫ b.unop) ≫ a.unop)))
    rw [Category.assoc, Functor.map_comp_apply]

/-- The singular presheaf. -/
def singularPresheaf (F : Cᵒᵖ ⥤ SSet.{0}) : Cᵒᵖ ⥤ SSet.{0} where
  obj J := singularObj p F J
  map g :=
    { app := fun _ => ↾fun σ => SingularSimplex.restrict p g σ
      naturality := fun _ _ _ => rfl }
  map_id J := by
    refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun σ => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    change SingularSimplex.app σ (𝟙 J ≫ f) q = SingularSimplex.app σ f q
    rw [Category.id_comp]
  map_comp g h := by
    refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun σ => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    change SingularSimplex.app σ ((g ≫ h) ≫ f) q = SingularSimplex.app σ (g ≫ h ≫ f) q
    rw [Category.assoc]

/-- A map of presheaves acts on the natural families. -/
def singularMap (φ : F ⟶ F') : singularPresheaf p F ⟶ singularPresheaf p F' where
  app J :=
    { app := fun n => ↾fun σ =>
        { app := fun {K} f q => (φ.app K).app n (σ.app f q)
          naturality := fun {K L} g f q =>
            (congrArg ((φ.app L).app n) (σ.naturality g f q)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) n) _) }
      naturality := fun n n' a => by
        refine TypeCat.homEquiv.injective (funext fun σ => ?_)
        refine SingularSimplex.ext' fun K f q => ?_
        exact NatTrans.naturality_apply (φ.app K) a _ }
  naturality _ _ _ := rfl

/-- The constant families. -/
def singularUnit (F : Cᵒᵖ ⥤ SSet.{0}) : F ⟶ singularPresheaf p F where
  app J :=
    { app := fun n => ↾fun x =>
        { app := fun {K} f _ => (F.map f).app n x
          naturality := fun {K L} g f q =>
            ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) n) x }
      naturality := fun n n' a => by
        refine TypeCat.homEquiv.injective (funext fun x => ?_)
        refine SingularSimplex.ext' fun K f q => ?_
        exact NatTrans.naturality_apply (F.map f) a x }
  naturality J J' g := by
    refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp g f) n) x).symm

/-- The constant families are natural in the presheaf. -/
theorem singularUnit_singularMap (φ : F ⟶ F') :
    singularUnit p F ≫ singularMap p φ = φ ≫ singularUnit p F' := by
  refine NatTrans.ext (funext fun J => SSet.hom_ext fun n =>
    TypeCat.homEquiv.injective (funext fun x => ?_))
  refine SingularSimplex.ext' fun K f q => ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) n) x

/-- The action on families respects composition. -/
theorem singularMap_comp {F'' : Cᵒᵖ ⥤ SSet.{0}} (φ : F ⟶ F') (ψ : F' ⟶ F'') :
    singularMap p (φ ≫ ψ) = singularMap p φ ≫ singularMap p ψ :=
  rfl

/-- A natural family times a simplex is a natural family in the product. -/
def singularTensor (F : Cᵒᵖ ⥤ SSet.{0}) (K : SSet.{0}) :
    singularPresheaf p F ⋙ tensorRight K ⟶ singularPresheaf p (F ⋙ tensorRight K) where
  app _ :=
    { app := fun _ => ↾fun x =>
        { app := fun f q => (x.1.app f q, x.2)
          naturality := fun g f q => Prod.ext (x.1.naturality g f q) rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The constant families in a product. -/
theorem singularUnit_singularTensor (F : Cᵒᵖ ⥤ SSet.{0}) (K : SSet.{0}) :
    Functor.whiskerRight (singularUnit p F) (tensorRight K) ≫ singularTensor p F K =
      singularUnit p (F ⋙ tensorRight K) :=
  rfl

/-- The action on families is natural for products. -/
theorem singularTensor_singularMap (φ : F ⟶ F') (K : SSet.{0}) :
    Functor.whiskerRight (singularMap p φ) (tensorRight K) ≫ singularTensor p F' K =
      singularTensor p F K ≫ singularMap p (Functor.whiskerRight φ (tensorRight K)) :=
  rfl

section Diagonal

open CobordismProgram.Bisimplicial (diag)

variable (Z : Cᵒᵖ ⥤ SSet.{0}) (J : Cᵒᵖ)

/-- The change of the interval of a prism. -/
def prismMap {n n' : SimplexCategory} (a : n ⟶ n') : prism p J n ⟶ prism p J n' where
  app _ := ↾fun x => (x.1, x.2 ≫ a)
  naturality _ _ _ := TypeCat.homEquiv.injective (funext fun x =>
    Prod.ext rfl (Category.assoc _ x.2 a))

/-- The maps out of the prisms on `J`, as a simplicial object in simplicial sets. -/
def prismMaps : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj n := mapSpace (prism p J n.unop ⋙ Functor.const SimplexCategoryᵒᵖ) Z
  map a := mapSpace.precomp
    (Functor.whiskerRight (prismMap p J a.unop) (Functor.const SimplexCategoryᵒᵖ)) Z
  map_id n := by
    have e : prismMap p J (𝟙 n : n ⟶ n).unop = 𝟙 _ := NatTrans.ext (funext fun K =>
      TypeCat.homEquiv.injective (funext fun x => Prod.ext rfl (Category.comp_id x.2)))
    rw [e]
    exact mapSpace.precomp_id _ _
  map_comp a b := by
    have e : prismMap p J (a ≫ b).unop = prismMap p J b.unop ≫ prismMap p J a.unop :=
      NatTrans.ext (funext fun K => TypeCat.homEquiv.injective (funext fun x =>
        Prod.ext rfl (Category.assoc x.2 b.unop a.unop).symm))
    rw [e, Functor.whiskerRight_comp]
    exact mapSpace.precomp_comp _ _ _

/-- The constant maps out of the prisms. -/
def prismConst : (Functor.const SimplexCategoryᵒᵖ).obj (Z.obj J) ⟶ prismMaps p Z J where
  app n := (mapSpace.evalCorep J Z).inv ≫ mapSpace.precomp (prismProj p J n.unop) Z
  naturality n n' a := by
    change _ = ((mapSpace.evalCorep J Z).inv ≫ mapSpace.precomp (prismProj p J n.unop) Z) ≫
      mapSpace.precomp _ Z
    rw [Category.assoc, ← mapSpace.precomp_comp]
    exact (Category.id_comp _).trans rfl

/-- A family of maps out of the prisms at the level of its degree is a natural family. -/
def singularOfPrismMaps : diag.obj (prismMaps p Z J) ⟶ singularObj p Z J where
  app n := ↾fun φ =>
    { app := fun {K} f q => (φ.app K).app n ((f, q), mapSpace.idSimplex n)
      naturality := fun {K L} g f q =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) n)
          (((f, q), mapSpace.idSimplex n) :
            ((prism p J n.unop).obj K) × _) }
  naturality n n' a := by
    refine TypeCat.homEquiv.injective (funext fun φ => ?_)
    refine SingularSimplex.ext' fun K f q => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ.app K) a
      (((f, q ≫ a.unop), mapSpace.idSimplex n) : _ × _))
    exact congrArg (fun t => (φ.app K).app n' ((f, q ≫ a.unop), t))
      (SSet.stdSimplex.objEquiv.injective
        ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm))

/-- A natural family is the one of a unique map out of the prism. -/
theorem isIso_singularOfPrismMaps : IsIso (singularOfPrismMaps p Z J) := by
  have : ∀ n, IsIso ((singularOfPrismMaps p Z J).app n) := fun n => by
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ h => ?_, fun σ => ?_⟩
    · refine NatTrans.ext (funext fun K => SSet.hom_ext fun m =>
        TypeCat.homEquiv.injective (funext ?_))
      rintro ⟨⟨f, q⟩, t⟩
      obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
      have e : ∀ φ' : (((prismMaps p Z J).obj n).obj n),
          (φ'.app K).app m ((f, q), SSet.stdSimplex.objEquiv.symm a) =
            (Z.obj K).map a.op ((φ'.app K).app n ((f, q), mapSpace.idSimplex n)) := fun φ' => by
        refine Eq.trans ?_ (NatTrans.naturality_apply (φ'.app K) a.op
          (((f, q), mapSpace.idSimplex n) : _ × _))
        exact congrArg (fun t => (φ'.app K).app m ((f, q), t))
          (SSet.stdSimplex.objEquiv.injective (Category.comp_id a).symm)
      exact (e φ).trans ((congrArg (fun σ => (Z.obj K).map a.op (SingularSimplex.app σ f q))
        h).trans (e ψ).symm)
    · obtain ⟨app, hσ⟩ := σ
      refine ⟨{ app := fun K =>
                  { app := fun m => ↾fun x =>
                      (Z.obj K).map (SSet.stdSimplex.objEquiv x.2).op (app x.1.1 x.1.2)
                    naturality := fun m m' b => TypeCat.homEquiv.injective (funext fun x =>
                      Functor.map_comp_apply (Z.obj K) (SSet.stdSimplex.objEquiv x.2).op b
                        (app x.1.1 x.1.2)) }
                naturality := fun K L g => SSet.hom_ext fun m =>
                  TypeCat.homEquiv.injective (funext fun x => ?_) }, ?_⟩
      · exact (congrArg ((Z.obj L).map (SSet.stdSimplex.objEquiv x.2).op)
          (hσ g x.1.1 x.1.2)).trans (NatTrans.naturality_apply (Z.map g) _ _).symm
      · refine SingularSimplex.ext' fun K f q => ?_
        exact ConcreteCategory.congr_hom ((Z.obj K).map_id n) (app f q)
  exact NatIso.isIso_of_isIso_app _

/-- The constant families are the diagonal of the constant maps out of the prisms. -/
theorem diag_prismConst :
    diag.map (prismConst p Z J) ≫ singularOfPrismMaps p Z J = (singularUnit p Z).app J := by
  refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
  refine SingularSimplex.ext' fun K f q => ?_
  exact congrArg ((Z.map f).app n) (ConcreteCategory.congr_hom ((Z.obj J).map_id n) x)

/-- **For an injectively fibrant presheaf with invariant lifts the constant families are a
levelwise weak equivalence.** -/
theorem isLevelwiseWeakEquivalence_singularUnit {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (hL : HasInvariantLifts p Z) :
    Canon.IsLevelwiseWeakEquivalence (singularUnit p Z) := fun J => by
  have := isIso_singularOfPrismMaps p Z J
  rw [← diag_prismConst]
  refine Canon.IsWeakEquivalence.comp ?_ (@Canon.IsWeakEquivalence.of_isIso _ _ _ this)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _ fun n => ?_)
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.of_isIso (mapSpace.evalCorep J Z).inv).comp
      (isWeakEquivalence_precomp_prismProj hZ hL J n.unop))

end Diagonal

end HigherFusion

end
