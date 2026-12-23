import Canon.AlgebraicTopology.ModelCategory.Rectification
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

universe v

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Functor

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.Rectification

noncomputable section

/-- Precomposition `Y^K ⟶ Y^{K'}` along `f : K' ⟶ K`. -/
@[simps]
def restrict {K' K : SSet.{v}} (f : K' ⟶ K) (Y : SSet.{v}) :
    K.functorHom Y ⟶ K'.functorHom Y where
  app _ := TypeCat.ofHom fun h => (HomObj.ofNatTrans f).comp h

/-- The cotensor `(K, Y) ↦ Y^K = [K, Y]` of simplicial sets. -/
@[simps]
def cotensor : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v} where
  obj K := FunctorToTypes.rightAdj K.unop
  map f := { app Y := restrict f.unop Y }

/-- Exchange of the two arguments of a `HomObj` between simplicial sets. -/
@[simps]
def swapHomObj {K X Y : SSet.{v}} (H : HomObj K Y X) : HomObj X Y K where
  app c k := TypeCat.ofHom fun x => H.app c x k
  naturality f k := by
    ext x
    exact ConcreteCategory.congr_hom (H.naturality f x) k

/-- `swapHomObj` as an equivalence. -/
@[simps]
def swapEquiv (K X Y : SSet.{v}) : HomObj K Y X ≃ HomObj X Y K where
  toFun := swapHomObj
  invFun := swapHomObj
  left_inv _ := rfl
  right_inv _ := rfl

/-- `C(X, Y^K) ≃ sSet(K, Map(X, Y))`. -/
def homEquiv (K X Y : SSet.{v}) : (X ⟶ K.functorHom Y) ≃ (K ⟶ X.functorHom Y) :=
  (Functor.functorHomEquiv K Y X).trans
    ((swapEquiv K X Y).trans (Functor.functorHomEquiv X Y K).symm)

/-- The simplices of `homEquiv g`. -/
lemma homEquiv_app_app (K X Y : SSet.{v}) (g : X ⟶ K.functorHom Y) (n : SimplexCategoryᵒᵖ)
    (k : K.obj n) (c : SimplexCategoryᵒᵖ) (a : n ⟶ c) (x : X.obj c) :
    ((homEquiv K X Y g).app n k).app c a x = (g.app c x).app c (𝟙 c) (K.map a k) := rfl

/-- Naturality of `homEquiv` in `X`. -/
lemma homEquiv_comp_left' {K : SSet.{v}} {X' X Y : SSet.{v}} (f : X' ⟶ X)
    (g : X ⟶ K.functorHom Y) :
    homEquiv K X' Y (f ≫ g) = homEquiv K X Y g ≫ eHomWhiskerRight SSet f Y := by
  ext n k c a x
  rfl

/-- Naturality of `homEquiv` in `Y`. -/
lemma homEquiv_comp_right' {K : SSet.{v}} {X Y Y' : SSet.{v}} (g : X ⟶ K.functorHom Y)
    (h : Y ⟶ Y') :
    homEquiv K X Y' (g ≫ (cotensor.obj (op K)).map h) =
      homEquiv K X Y g ≫ eHomWhiskerLeft SSet X h := by
  ext n k c a x
  rfl

/-- Naturality of `homEquiv` in `K`. -/
lemma homEquiv_comp_cotensor' {K' K : SSet.{v}} {X Y : SSet.{v}} (k : K' ⟶ K)
    (g : X ⟶ K.functorHom Y) :
    homEquiv K' X Y (g ≫ (cotensor.map k.op).app Y) = k ≫ homEquiv K X Y g := by
  ext n k' c a x
  change (g.app c x).app c (𝟙 c) (k.app c (K'.map a k')) =
    (g.app c x).app c (𝟙 c) (K.map a (k.app n k'))
  rw [NatTrans.naturality_apply]

/-- `Y^{𝟙} ⟶ Y`, evaluation at the unique simplex. -/
@[simps]
def unitHom (Y : SSet.{v}) : (𝟙_ SSet.{v}).functorHom Y ⟶ Y where
  app n := TypeCat.ofHom fun h => h.app n (𝟙 n) PUnit.unit
  naturality n m f := by
    ext h
    have := ConcreteCategory.congr_hom (h.naturality f (𝟙 n)) PUnit.unit
    simp at this
    change h.app m (f ≫ 𝟙 m) PUnit.unit = _
    rw [Category.comp_id]
    exact this

/-- `Y ⟶ Y^{𝟙}`, the constant map. -/
@[simps]
def unitInv (Y : SSet.{v}) : Y ⟶ (𝟙_ SSet.{v}).functorHom Y where
  app n := TypeCat.ofHom fun y => { app c a := TypeCat.ofHom fun _ => Y.map a y }
  naturality n m f := by
    ext y c a u
    change Y.map a (Y.map f y) = Y.map (f ≫ a) y
    simp

/-- `Y^{𝟙} ≅ Y`. -/
def unitIso : cotensor.obj (op (𝟙_ SSet.{v})) ≅ 𝟭 SSet.{v} :=
  NatIso.ofComponents (fun Y =>
    { hom := unitHom Y
      inv := unitInv Y
      hom_inv_id := by
        ext n h
        change (unitInv Y).app n ((unitHom Y).app n h) = h
        apply Functor.functorHom_ext; intro c a
        ext u
        have := ConcreteCategory.congr_hom (h.naturality a (𝟙 n)) PUnit.unit
        simp at this
        change Y.map a (h.app n (𝟙 n) PUnit.unit) = h.app c a u
        rw [← this]
        rfl
      inv_hom_id := by
        ext n y
        change Y.map (𝟙 n) y = y
        simp })
    (fun f => by ext; rfl)

/-- `(Y^K)^L ⟶ Y^{K × L}`. -/
@[simps]
def prodHom (K L Y : SSet.{v}) : L.functorHom (K.functorHom Y) ⟶ (K ⊗ L).functorHom Y where
  app n := TypeCat.ofHom fun h =>
    { app c a := TypeCat.ofHom fun p => (h.app c a p.2).app c (𝟙 c) p.1
      naturality {c d} f a := by
        ext ⟨k, l⟩
        have h2 := ConcreteCategory.congr_hom ((h.app c a l).naturality f (𝟙 c)) k
        simp at h2
        have h1 := ConcreteCategory.congr_hom (h.naturality f a) l
        change ((h.app d (a ≫ f) (L.map f l)).app d (𝟙 d)) (K.map f k) = _
        erw [h1]
        change ((h.app c a l).app d (f ≫ 𝟙 d)) (K.map f k) =
          Y.map f ((h.app c a l).app c (𝟙 c) k)
        rw [Category.comp_id]
        exact h2 }

/-- `Y^{K × L} ⟶ (Y^K)^L`. -/
@[simps]
def prodInv (K L Y : SSet.{v}) : (K ⊗ L).functorHom Y ⟶ L.functorHom (K.functorHom Y) where
  app n := TypeCat.ofHom fun g =>
    { app c a := TypeCat.ofHom fun l =>
        { app c' b := TypeCat.ofHom fun k => g.app c' (a ≫ b) (k, L.map b l)
          naturality {c' d'} f b := by
            ext k
            have := ConcreteCategory.congr_hom (g.naturality f (a ≫ b))
              (show (K ⊗ L).obj c' from (k, L.map b l))
            change g.app d' (a ≫ b ≫ f) (K.map f k, L.map (b ≫ f) l) =
              Y.map f (g.app c' (a ≫ b) (k, L.map b l))
            rw [Functor.map_comp_apply, ← Category.assoc]
            exact this }
      naturality {c d} f a := by
        ext l c' b k
        change g.app c' ((a ≫ f) ≫ b) (k, L.map b (L.map f l)) =
          g.app c' (a ≫ f ≫ b) (k, L.map (f ≫ b) l)
        rw [Category.assoc, Functor.map_comp_apply] }
  naturality n m f := by
    ext g c a l c' b k
    change g.app c' (f ≫ a ≫ b) (k, L.map b l) = g.app c' ((f ≫ a) ≫ b) (k, L.map b l)
    rw [Category.assoc]

/-- `(Y^K)^L ≅ Y^{K × L}`. -/
def prodIso (K L : SSet.{v}) :
    cotensor.obj (op K) ⋙ cotensor.obj (op L) ≅ cotensor.obj (op (K ⊗ L)) :=
  NatIso.ofComponents (fun Y =>
    { hom := prodHom K L Y
      inv := prodInv K L Y
      hom_inv_id := by
        ext n h
        change (prodInv K L Y).app n ((prodHom K L Y).app n h) = h
        ext c a l c' b k
        have := ConcreteCategory.congr_hom (h.naturality b a) l
        change (h.app c' (a ≫ b) (L.map b l)).app c' (𝟙 c') k = (h.app c a l).app c' b k
        erw [this]
        change (h.app c a l).app c' (b ≫ 𝟙 c') k = _
        rw [Category.comp_id]
      inv_hom_id := by
        ext n g
        change (prodHom K L Y).app n ((prodInv K L Y).app n g) = g
        ext c a ⟨k, l⟩
        change g.app c (a ≫ 𝟙 c) (k, L.map (𝟙 c) l) = g.app c a (k, l)
        simp })
    (fun f => by ext; rfl)

/-- The exchange `Map(X, Y^K) ⟶ [K, Map(X, Y)]` of simplicial sets. -/
@[simps]
def swapHom (X K Y : SSet.{v}) :
    X.functorHom (K.functorHom Y) ⟶ K.functorHom (X.functorHom Y) where
  app n := TypeCat.ofHom fun h =>
    { app c a := TypeCat.ofHom fun k =>
        { app c' b := TypeCat.ofHom fun x => (h.app c' (a ≫ b) x).app c' (𝟙 c') (K.map b k)
          naturality {c' d'} f b := by
            ext x
            have h1 := ConcreteCategory.congr_hom (HomObj.congr_app
              (ConcreteCategory.congr_hom (h.naturality f (a ≫ b)) x) d' (𝟙 d'))
              (K.map f (K.map b k))
            have h2 := ConcreteCategory.congr_hom
              ((h.app c' (a ≫ b) x).naturality f (𝟙 c')) (K.map b k)
            change (h.app d' (a ≫ b ≫ f) (X.map f x)).app d' (𝟙 d') (K.map (b ≫ f) k) =
              Y.map f ((h.app c' (a ≫ b) x).app c' (𝟙 c') (K.map b k))
            rw [Functor.map_comp_apply, ← Category.assoc]
            refine h1.trans ?_
            change (h.app c' (a ≫ b) x).app d' (f ≫ 𝟙 d') (K.map f (K.map b k)) = _
            rw [Category.comp_id]
            refine Eq.trans ?_ h2
            change _ = (h.app c' (a ≫ b) x).app d' (𝟙 c' ≫ f) (K.map f (K.map b k))
            rw [Category.id_comp] }
      naturality {c d} f a := by
        ext k c' b x
        change (h.app c' ((a ≫ f) ≫ b) x).app c' (𝟙 c') (K.map b (K.map f k)) =
          (h.app c' (a ≫ f ≫ b) x).app c' (𝟙 c') (K.map (f ≫ b) k)
        rw [Category.assoc, Functor.map_comp_apply] }
  naturality n m f := by
    ext h c a k c' b x
    change (h.app c' (f ≫ a ≫ b) x).app c' (𝟙 c') (K.map b k) =
      (h.app c' ((f ≫ a) ≫ b) x).app c' (𝟙 c') (K.map b k)
    rw [Category.assoc]

/-- `swapHom` is its own inverse. -/
lemma swapHom_swapHom (X K Y : SSet.{v}) : swapHom X K Y ≫ swapHom K X Y = 𝟙 _ := by
  ext n h c a x c' b k
  have h1 := ConcreteCategory.congr_hom (HomObj.congr_app
    (ConcreteCategory.congr_hom (h.naturality b a) x) c' (𝟙 c')) k
  change (h.app c' ((a ≫ b) ≫ 𝟙 c') (X.map b x)).app c' (𝟙 c') (K.map (𝟙 c') k) =
    (h.app c a x).app c' b k
  rw [Category.comp_id, Functor.map_id_apply]
  refine h1.trans ?_
  change (h.app c a x).app c' (b ≫ 𝟙 c') k = _
  rw [Category.comp_id]

/-- The comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` is `swapHom`. -/
lemma cotensorComparison_eq (K Y X : SSet.{v}) :
    cotensorComparison SSet.{v} (homEquiv K ((cotensor.obj (op K)).obj Y) Y (𝟙 _)) X =
      swapHom X K Y := by
  ext n h
  rfl

/-- Each `Y^K` is an enriched cotensor. -/
lemma isIso_cotensorComparison' (K Y X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v}
      (homEquiv K ((cotensor.obj (op K)).obj Y) Y (𝟙 _)) X) := by
  rw [cotensorComparison_eq]
  exact ⟨swapHom K X Y, swapHom_swapHom _ _ _, swapHom_swapHom _ _ _⟩

/-- `prodIso` is the comparison induced by `homEquiv`. -/
lemma homEquiv_prodIso' (K L : SSet.{v}) {X Y : SSet.{v}}
    (g : X ⟶ (cotensor.obj (op L)).obj ((cotensor.obj (op K)).obj Y)) :
    homEquiv (K ⊗ L) X Y (g ≫ (prodIso K L).hom.app Y) =
      MonoidalClosed.uncurry (homEquiv L X _ g ≫
        cotensorComparison SSet.{v} (homEquiv K ((cotensor.obj (op K)).obj Y) Y (𝟙 _)) X) := by
  rw [cotensorComparison_eq]
  ext n ⟨k, l⟩ c a x
  change ((g.app c x).app c (𝟙 c) (L.map a l)).app c (𝟙 c) (K.map a k) =
    ((g.app c x).app c (𝟙 c) (L.map (𝟙 n ≫ a) l)).app c (𝟙 c) (K.map a k)
  rw [Category.id_comp]

attribute [local instance] Functor.Braided.ofChosenFiniteProducts

/-- `(−)^K` preserves finite products (it is a right adjoint). -/
instance (K : SSet.{v}ᵒᵖ) : PreservesFiniteProducts (cotensor.obj K) :=
  haveI := (FunctorToTypes.adj K.unop).rightAdjoint_preservesLimits
  inferInstanceAs (PreservesFiniteProducts (FunctorToTypes.rightAdj K.unop))

/-- The right unit coherence of `prodIso`. -/
lemma prodIso_rightUnitor' (K Y : SSet.{v}) :
    (prodIso K (𝟙_ _)).hom.app Y ≫ (cotensor.map (ρ_ K).inv.op).app Y =
      unitIso.hom.app ((cotensor.obj (op K)).obj Y) := by
  ext n x
  change _ = (unitHom _).app n x
  refine Functor.functorHom_ext (F := K) (G := Y) (X := n) (fun c a => ?_)
  ext k
  have h1 := ConcreteCategory.congr_hom
    (HomObj.congr_app (ConcreteCategory.congr_hom (x.naturality a (𝟙 n)) PUnit.unit)
      c (𝟙 c)) k
  change (x.app c a PUnit.unit).app c (𝟙 c) k = (x.app n (𝟙 n) PUnit.unit).app c a k
  calc (x.app c a PUnit.unit).app c (𝟙 c) k
      = (x.app c (𝟙 n ≫ a) PUnit.unit).app c (𝟙 c) k := by rw [Category.id_comp]
    _ = (x.app n (𝟙 n) PUnit.unit).app c (a ≫ 𝟙 c) k := h1
    _ = _ := by rw [Category.comp_id]

/-- The category of simplicial sets, with its cartesian (symmetric) monoidal structure and its
self-enrichment `Map(X, Y) = [X, Y]`, cotensored over simplicial sets by the internal hom
`Y^K = [K, Y]`: `(−)^K` is lax braided (it preserves products), `C(X, Y^K) ≃ sSet(K, Map(X, Y))`
by exchanging the arguments, `Y^{𝟙} ≅ Y` by evaluation at the point, and
`(Y^K)^L ≅ Y^{K × L}` by uncurrying. This is the base case `A = sSet` of Lurie, Higher Algebra,
Remark 4.5.4.8 (sSet is a simplicial symmetric monoidal model category, HA Definition 4.1.7.8),
and the standard cotensoring of sSet over itself (Riehl, Categorical homotopy theory, §3.7). -/
def sSetCotensoring : SimplicialCategory.Cotensoring SSet.{v} where
  cotensor := cotensor
  laxBraided K := inferInstance
  isMonoidal_map f := inferInstance
  homEquiv := homEquiv
  homEquiv_comp_left f g := homEquiv_comp_left' f g
  homEquiv_comp_right g h := homEquiv_comp_right' g h
  homEquiv_comp_cotensor k g := homEquiv_comp_cotensor' k g
  isIso_cotensorComparison K Y X := isIso_cotensorComparison' K Y X
  unitIso := unitIso
  homEquiv_unit g := by ext; rfl
  isMonoidal_unitIso_hom := inferInstance
  prodIso := prodIso
  isMonoidal_prodIso_hom K L := inferInstance
  homEquiv_prodIso := homEquiv_prodIso'
  prodIso_natural_left L k Y := by ext; rfl
  prodIso_natural_right _ _ _ _ _ := by ext; rfl
  prodIso_assoc K L M Y := by ext; rfl
  prodIso_leftUnitor K Y := by ext; rfl
  prodIso_rightUnitor K Y := prodIso_rightUnitor' K Y

end

end HT.Witnesses.AlgebraicTopology.ModelCategory.Rectification

