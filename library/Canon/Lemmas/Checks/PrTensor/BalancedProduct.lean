/-
Balanced functors out of a Deligne–Kelly product of two module categories.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.PrTensor.Bimodule

/-!
# Balanced functors out of a Deligne–Kelly product

Let a monoidal category `C` act on `M` from the right and on `N` from the left. A `C`-balanced
functor on the pair is a cocontinuous linear functor `F` out of the Deligne–Kelly product of `M`
and `N`, with isomorphisms `F ((m ⊙ᵣ c) ⊠ n) ≅ F (m ⊠ (c ⊙ₗ n))`. `TensorCat.BalancedFunctor` has
a functor of two variables in place of `F`. Both forms are the same, and so are the relative
tensor products that they define.

## Main statements

* `Checks.ProductBalanced`: balanced functors out of a Deligne–Kelly product, a category.
* `Checks.ProductBalanced.isEquivalence_toBalanced`: their category is that of cocontinuous
  balanced functors of two variables.
* `Checks.ProductBalanced.isRelativeDeligneKellyProduct_iff`: a balanced functor out of the
  product is universal exactly when its functor of two variables is.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace Checks

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

variable (k C) in
/-- A `C`-balanced functor out of `P`, where `T : M × N → P` is the universal functor of a
Deligne–Kelly product: a cocontinuous linear functor `F` with isomorphisms
`F ((m ⊙ᵣ c) ⊠ n) ≅ F (m ⊠ (c ⊙ₗ n))`, natural and compatible with the associators and the unitors
of the two actions. -/
structure ProductBalanced (T : M ⥤ N ⥤ P) (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] where
  /-- The functor out of the product. -/
  functor : P ⥤ L
  /-- It is cocontinuous and linear. -/
  isCocontinuousLinear : IsCocontinuousLinear k functor
  /-- The balancing. -/
  balancing (m : M) (c : C) (n : N) :
    functor.obj ((T.obj (m ⊙ᵣ c)).obj n) ≅ functor.obj ((T.obj m).obj (c ⊙ₗ n))
  balancing_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    functor.map ((T.map (f ⊙ᵣₘ g)).app n) ≫ functor.map ((T.obj (m' ⊙ᵣ c')).map h) ≫
        (balancing m' c' n').hom =
      (balancing m c n).hom ≫ functor.map ((T.map f).app (c ⊙ₗ n)) ≫
        functor.map ((T.obj m').map (g ⊙ₗₘ h))
  pentagon (m : M) (c c' : C) (n : N) :
    functor.map ((T.map (αᵣ m c c').hom).app n) ≫ (balancing (m ⊙ᵣ c) c' n).hom ≫
        (balancing m c (c' ⊙ₗ n)).hom =
      (balancing m (c ⊗ c') n).hom ≫ functor.map ((T.obj m).map (αₗ c c' n).hom)
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ C) n).hom ≫ functor.map ((T.obj m).map (λₗ n).hom) =
      functor.map ((T.map (ρᵣ m).hom).app n)

namespace ProductBalanced

variable {T : M ⥤ N ⥤ P} {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A transformation of balanced functors out of the product commutes with the balancings. -/
@[ext]
structure Hom (F G : ProductBalanced k C T L) where
  /-- The natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  comm (m : M) (c : C) (n : N) :
    (F.balancing m c n).hom ≫ natTrans.app ((T.obj m).obj (c ⊙ₗ n)) =
      natTrans.app ((T.obj (m ⊙ᵣ c)).obj n) ≫ (G.balancing m c n).hom

instance category : Category (ProductBalanced k C T L) where
  Hom := Hom
  id F := ⟨𝟙 F.functor, fun m c n => by simp⟩
  comp η θ := ⟨η.natTrans ≫ θ.natTrans, fun m c n => by
    rw [NatTrans.comp_app, NatTrans.comp_app, reassoc_of% η.comm, θ.comm, Category.assoc]⟩

variable (hT : IsCocontinuousBilinear k T)

/-- The balanced functor of two variables of a balanced functor out of the product. -/
def toBalancedObj (F : ProductBalanced k C T L) : BalancedFunctor k C M N L where
  functor := T ⋙ (Functor.whiskeringRight N P L).obj F.functor
  isRightExactBilinear :=
    ⟨fun m => ((hT.1 m).comp k F.isCocontinuousLinear).isRightExactLinear k,
      fun n => ((hT.2 n).comp k F.isCocontinuousLinear).isRightExactLinear k⟩
  balancing := F.balancing
  balancing_naturality := F.balancing_naturality
  pentagon := F.pentagon
  triangle := F.triangle

/-- Balanced functors out of the product, as balanced functors of two variables. -/
def toBalanced :
    ProductBalanced k C T L ⥤ (cocontinuousBalanced k C M N L).FullSubcategory where
  obj F := ⟨F.toBalancedObj hT, fun m => (hT.1 m).comp k F.isCocontinuousLinear,
    fun n => (hT.2 n).comp k F.isCocontinuousLinear⟩
  map η := ObjectProperty.homMk
    { natTrans := Functor.whiskerLeft T ((Functor.whiskeringRight N P L).map η.natTrans)
      comm := η.comm }

section ofIso

variable (B : BalancedFunctor k C M N L) {G : P ⥤ L}
  (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅ B.functor)

/-- The isomorphism at a pair of objects. -/
private def pairIso (m : M) (n : N) : G.obj ((T.obj m).obj n) ≅ (B.functor.obj m).obj n :=
  (e.app m).app n

omit [Preadditive P] [Linear k P] in
private theorem map_fst_comp {m m' : M} (f : m ⟶ m') (n : N) :
    G.map ((T.map f).app n) ≫ (pairIso B e m' n).hom =
      (pairIso B e m n).hom ≫ (B.functor.map f).app n :=
  congrArg (fun t => t.app n) (e.hom.naturality f)

omit [Preadditive P] [Linear k P] in
private theorem map_snd_comp (m : M) {n n' : N} (g : n ⟶ n') :
    G.map ((T.obj m).map g) ≫ (pairIso B e m n').hom =
      (pairIso B e m n).hom ≫ (B.functor.obj m).map g :=
  (e.hom.app m).naturality g

/-- A cocontinuous linear functor out of the product that agrees with a balanced functor of two
variables on pairs is balanced. -/
def ofIso (hG : IsCocontinuousLinear k G) : ProductBalanced k C T L where
  functor := G
  isCocontinuousLinear := hG
  balancing m c n :=
    pairIso B e (m ⊙ᵣ c) n ≪≫ B.balancing m c n ≪≫ (pairIso B e m (c ⊙ₗ n)).symm
  balancing_naturality {m m' c c' n n'} f g h := by
    have h₁ := B.balancing_naturality f g h
    rw [← cancel_mono (pairIso B e m' (c' ⊙ₗ n')).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% map_snd_comp B e, reassoc_of% map_fst_comp B e, h₁, map_snd_comp B e,
      reassoc_of% map_fst_comp B e, Iso.inv_hom_id_assoc]
  pentagon m c c' n := by
    have h₁ := B.pentagon m c c' n
    rw [← cancel_mono (pairIso B e m (c ⊙ₗ c' ⊙ₗ n)).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% map_fst_comp B e, h₁, map_snd_comp B e, Iso.inv_hom_id_assoc]
  triangle m n := by
    have h₁ := B.triangle m n
    rw [← cancel_mono (pairIso B e m n).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [map_snd_comp B e, map_fst_comp B e, Iso.inv_hom_id_assoc, h₁]

end ofIso

section equivalence

variable (hT : IsDeligneKellyProduct k T) [IsLocallyPresentable.{u} L]

/-- Balanced functors out of a Deligne–Kelly product are the same as cocontinuous balanced functors
of two variables. -/
theorem isEquivalence_toBalanced :
    (toBalanced (C := C) (L := L) hT.isCocontinuousBilinear).IsEquivalence where
  faithful := ⟨fun {F G η θ} h => by
    refine Hom.ext (hT.natTrans_ext F.isCocontinuousLinear G.isCocontinuousLinear fun m n => ?_)
    exact congrArg (fun t => ((BalancedFunctor.Hom.natTrans (InducedCategory.Hom.hom t)).app m).app
      n) h⟩
  full := ⟨fun {F G} φ => by
    let θ (m : M) (n : N) : F.functor.obj ((T.obj m).obj n) ⟶ G.functor.obj ((T.obj m).obj n) :=
      (φ.hom.natTrans.app m).app n
    have h₁ {m m' : M} (f : m ⟶ m') (n : N) :
        F.functor.map ((T.map f).app n) ≫ θ m' n = θ m n ≫ G.functor.map ((T.map f).app n) :=
      congrArg (fun t => t.app n) (φ.hom.natTrans.naturality f)
    have h₂ (m : M) {n n' : N} (g : n ⟶ n') :
        F.functor.map ((T.obj m).map g) ≫ θ m n' = θ m n ≫ G.functor.map ((T.obj m).map g) :=
      (φ.hom.natTrans.app m).naturality g
    obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app F.isCocontinuousLinear G.isCocontinuousLinear θ
      fun f g => by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁]
    refine ⟨⟨γ, fun m c n => ?_⟩, InducedCategory.hom_ext (BalancedFunctor.Hom.ext ?_)⟩
    · rw [hγ, hγ]
      exact φ.hom.comm m c n
    · ext m n
      exact hγ m n⟩
  essSurj := ⟨fun B => by
    have := hT.isEquivalence L
    let Φ := postcompBilinear k L T hT.isCocontinuousBilinear
    let G := Φ.objPreimage ⟨B.obj.functor, B.property⟩
    let e := (cocontinuousBilinear k M N L).ι.mapIso
      (Φ.objObjPreimageIso ⟨B.obj.functor, B.property⟩)
    refine ⟨ofIso B.obj e G.property, ⟨ObjectProperty.isoMk _ (BalancedFunctor.isoMk e ?_)⟩⟩
    intro m c n
    change (pairIso B.obj e (m ⊙ᵣ c) n ≪≫ B.obj.balancing m c n ≪≫
      (pairIso B.obj e m (c ⊙ₗ n)).symm).hom ≫ (pairIso B.obj e m (c ⊙ₗ n)).hom =
        (pairIso B.obj e (m ⊙ᵣ c) n).hom ≫ _
    simp⟩

/-- A balanced functor out of the product, followed by a cocontinuous linear functor. -/
def postcomp {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    (B : ProductBalanced k C T Q) (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] : (cocontinuousLinear k Q L).FullSubcategory ⥤ ProductBalanced k C T L where
  obj G :=
    { functor := B.functor ⋙ G.obj
      isCocontinuousLinear := B.isCocontinuousLinear.comp k G.property
      balancing := fun m c n => G.obj.mapIso (B.balancing m c n)
      balancing_naturality := fun f g h => by
        have := congrArg G.obj.map (B.balancing_naturality f g h)
        simp only [Functor.map_comp] at this
        exact this
      pentagon := fun m c c' n => by
        have := congrArg G.obj.map (B.pentagon m c c' n)
        simp only [Functor.map_comp] at this
        exact this
      triangle := fun m n => by
        have := congrArg G.obj.map (B.triangle m n)
        simp only [Functor.map_comp] at this
        exact this }
  map η :=
    { natTrans := Functor.whiskerLeft B.functor η.hom
      comm := fun m c n => η.hom.naturality (B.balancing m c n).hom }

/-- The relative tensor product of two module categories may be read with balanced functors out of
their Deligne–Kelly product: such a functor is universal among these exactly when its functor of two
variables is a relative Deligne–Kelly tensor product. -/
theorem isRelativeDeligneKellyProduct_iff {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q]
    [Linear k Q] (hT : IsDeligneKellyProduct k T) (B : ProductBalanced k C T Q) :
    IsRelativeDeligneKellyProduct k (B.toBalancedObj hT.isCocontinuousBilinear) ↔
      IsLocallyPresentable.{u} Q ∧ ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
        [Linear k L] [IsLocallyPresentable.{u} L], (B.postcomp L).IsEquivalence := by
  have hB : IsCocontinuousBilinear k (B.toBalancedObj hT.isCocontinuousBilinear).functor :=
    ((toBalanced (C := C) hT.isCocontinuousBilinear).obj B).property
  have key (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
      [IsLocallyPresentable.{u} L] :
      (B.postcomp L).IsEquivalence ↔ (postcompBalanced k L _ hB).IsEquivalence := by
    have := isEquivalence_toBalanced (C := C) (L := L) hT
    let i : B.postcomp L ⋙ toBalanced hT.isCocontinuousBilinear ≅ postcompBalanced k L _ hB :=
      Iso.refl _
    constructor
    · intro h
      exact Functor.isEquivalence_of_iso i
    · intro h
      have := Functor.isEquivalence_of_iso i.symm
      exact Functor.isEquivalence_of_comp_right _ (toBalanced hT.isCocontinuousBilinear)
  constructor
  · intro h
    exact ⟨h.isLocallyPresentable, fun L _ _ _ _ => (key L).2 (h.isEquivalence L)⟩
  · intro h
    exact ⟨h.1, hB, fun L _ _ _ _ => (key L).1 (h.2 L)⟩

end equivalence

end ProductBalanced

end Checks
