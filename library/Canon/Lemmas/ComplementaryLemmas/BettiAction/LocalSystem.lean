import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Representations along a local system

A local system on `X` with group `G` and trivialised fibres is a functor from the fundamental
groupoid of `X` to the one-object groupoid of `G`. It turns representations of `G ^ I` into local
systems of modules on `X ^ I`. With a monoidal functor `Φ` from modules to a monoidal category `E`
this gives monoidal functors from the representations of `G ^ I` to the local systems on `X ^ I`
with values in `E`, compatible with the diagonals.
-/

universe w u₁ u₂ u₃ u₄ v₄

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]

/-- The local system with group `G ^ I` on `X ^ I` whose `i`-th component is the pullback of `σ`
along the `i`-th projection. -/
def powerLocalSystem (σ : FundamentalGroupoid X ⥤ SingleObj G) (I : Type w) :
    FundamentalGroupoid (I → X) ⥤ SingleObj (I → G) where
  obj _ := SingleObj.star _
  map p := fun i => σ.map ((FundamentalGroupoid.map
    (⟨fun x => x i, continuous_apply i⟩ : C(I → X, X))).map p)
  map_id x := by
    funext i
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp p q := by
    funext i
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

variable (τ : FundamentalGroupoid X ⥤ SingleObj G)

/-- The local system of modules of a representation of `G` along a local system with group `G`:
its fibres are the representation, its monodromy is that of the local system. -/
def associatedModules : Rep.{u₁} k G ⥤ (FundamentalGroupoid X ⥤ ModuleCat.{u₁} k) where
  obj V :=
    { obj _ := ModuleCat.of k V
      map p := ModuleCat.ofHom (V.ρ (τ.map p))
      map_id x := by
        rw [τ.map_id]
        exact congrArg ModuleCat.ofHom (map_one V.ρ)
      map_comp p q := by
        rw [τ.map_comp]
        exact congrArg ModuleCat.ofHom (map_mul V.ρ (show G from τ.map q) (show G from τ.map p)) }
  map f :=
    { app _ := ModuleCat.ofHom f.hom.toLinearMap
      naturality x y p := by
        ext v
        exact Rep.hom_comm_apply f _ v }

instance associatedModules_additive : (associatedModules (k := k) τ).Additive where

instance associatedModules_linear : (associatedModules (k := k) τ).Linear k where

/-- The local system of a tensor product is the tensor product of the local systems. -/
instance associatedModulesMonoidal : (associatedModules (k := k) τ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun _ => Iso.refl _)
      μIso V W := NatIso.ofComponents (fun _ => Iso.refl _)
      μIso_hom_natural_left _ _ := by ext : 2; rfl
      μIso_hom_natural_right _ _ := by ext : 2; rfl
      associativity _ _ _ := by
        ext : 2
        erw [id_whiskerRight, whiskerLeft_id]
        rfl
      left_unitality _ := by
        ext : 2
        erw [id_whiskerRight]
        rfl
      right_unitality _ := by
        ext : 2
        erw [whiskerLeft_id]
        rfl }

variable {E : Type u₄} [Category.{v₄} E] (Φ : ModuleCat.{u₁} k ⥤ E)

/-- The local system with values in `E` of a representation of `G`, for a local system with group
`G` and a functor `Φ` from modules to `E`. -/
def monodromyFunctor : Rep.{u₁} k G ⥤ (FundamentalGroupoid X ⥤ E) :=
  associatedModules τ ⋙ (Functor.whiskeringRight _ _ _).obj Φ

instance monodromyFunctor_additive [Preadditive E] [Φ.Additive] :
    (monodromyFunctor τ Φ).Additive where
  map_add {V W f g} := by
    ext x : 2
    exact Φ.map_add (f := ModuleCat.ofHom f.hom.toLinearMap)
      (g := ModuleCat.ofHom g.hom.toLinearMap)

instance monodromyFunctor_linear [Preadditive E] [Linear k E] [Φ.Linear k] :
    (monodromyFunctor τ Φ).Linear k where
  map_smul {V W} f r := by
    ext x : 2
    exact Φ.map_smul r (ModuleCat.ofHom f.hom.toLinearMap)

/-- If `Φ` preserves colimits, then so does the functor to local systems. -/
instance monodromyFunctor_preservesColimits [PreservesColimitsOfSize.{u₁, u₁} Φ] :
    PreservesColimitsOfSize.{u₁, u₁} (monodromyFunctor τ Φ) where
  preservesColimitsOfShape {J} _ := by
    have (x : FundamentalGroupoid X) : PreservesColimitsOfShape J
        (monodromyFunctor τ Φ ⋙ (evaluation _ _).obj x) :=
      inferInstanceAs (PreservesColimitsOfShape J (forget₂ (Rep.{u₁} k G) (ModuleCat k) ⋙ Φ))
    exact preservesColimitsOfShape_of_evaluation _ _ this

/-- Restriction of representations along `G ^ J → G ^ I` corresponds to pulling back local systems
along `X ^ J → X ^ I`, for a map `f : I → J` of index sets. -/
def monodromyNaturality (σ : FundamentalGroupoid X ⥤ SingleObj G) {I J : Type w} (f : I → J) :
    Rep.resFunctor (k := k)
        ({ toFun := fun g i => g (f i), map_one' := rfl, map_mul' := fun _ _ => rfl } :
          (J → G) →* (I → G)) ⋙ monodromyFunctor (powerLocalSystem σ J) Φ ≅
      monodromyFunctor (powerLocalSystem σ I) Φ ⋙ (Functor.whiskeringLeft _ _ _).obj
        (FundamentalGroupoid.map (⟨fun x i => x (f i), by fun_prop⟩ : C(J → X, I → X))) :=
  NatIso.ofComponents (fun V => NatIso.ofComponents (fun x => Iso.refl _) (by
      intro x y p
      obtain ⟨p⟩ := p
      exact (Category.comp_id _).trans (Category.id_comp _).symm)) (by
      intro V W g
      ext x : 2
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable [MonoidalCategory E] [Φ.Monoidal]

attribute [local instance] GeometricLanglands.resFunctorMonoidal

instance monodromyFunctorMonoidal : (monodromyFunctor τ Φ).Monoidal :=
  inferInstanceAs (associatedModules τ ⋙ (Functor.whiskeringRight _ _ _).obj Φ).Monoidal

/-- The comparison of restriction and pullback respects tensor products. -/
instance isMonoidal_monodromyNaturality (σ : FundamentalGroupoid X ⥤ SingleObj G) {I J : Type w}
    (f : I → J) : NatTrans.IsMonoidal (monodromyNaturality Φ σ f).hom where
  unit := by
    refine NatTrans.ext (funext fun x => ?_)
    have h := congrArg (fun t => NatTrans.app t x) ((monodromyFunctor (powerLocalSystem σ J) Φ
      ).map_id (𝟙_ (Rep.{u₁} k (J → G))))
    let e := NatTrans.app (Functor.LaxMonoidal.ε (monodromyFunctor (powerLocalSystem σ J) Φ)) x
    exact (congrArg (fun t => (e ≫ t) ≫ 𝟙 _) h).trans
      (((Category.comp_id _).trans (Category.comp_id e)).trans (Category.id_comp e).symm)
  tensor V W := by
    refine NatTrans.ext (funext fun x => ?_)
    let φ : (J → G) →* (I → G) :=
      { toFun := fun g i => g (f i), map_one' := rfl, map_mul' := fun _ _ => rfl }
    let F := monodromyFunctor (powerLocalSystem σ J) Φ
    let V' := (Rep.resFunctor (k := k) φ).obj V
    let W' := (Rep.resFunctor (k := k) φ).obj W
    have h := congrArg (fun t => NatTrans.app t x) (F.map_id (V' ⊗ W'))
    let m : (F.obj V').obj x ⊗ (F.obj W').obj x ⟶ (F.obj (V' ⊗ W')).obj x :=
      NatTrans.app (Functor.LaxMonoidal.μ F V' W') x
    refine (congrArg (fun t => (m ≫ t) ≫ 𝟙 _) h).trans
      (((Category.comp_id _).trans (Category.comp_id _)).trans ?_)
    have e : (𝟙 ((F.obj V').obj x) ⊗ₘ 𝟙 ((F.obj W').obj x)) ≫ 𝟙 _ ≫ m = m := by
      rw [id_tensorHom_id, Category.id_comp, Category.id_comp]
    exact e.symm

end ComplementaryLemmas
