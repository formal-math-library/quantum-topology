import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Enriched.Tensored
import Canon.CategoryTheory.Presentable.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.MonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The vertex `Z_{w₀} ⊗ (Z_{w₁} ⊗ (⋯ ⊗ 𝟙_))` of the cube of `X ⟶ Y` at the word `w`, where
`Z_false = X` and `Z_true = Y`.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def cubeVertex (X Y : A) : List Bool → A
  | [] => 𝟙_ A
  | a :: w => cond a Y X ⊗ cubeVertex X Y w

/-- The word `w` with its letter `k` set to `true` (`w` itself if `k ≥ |w|`).
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def cubeFlipIndex : ℕ → List Bool → List Bool
  | 0, _ :: w => true :: w
  | k + 1, a :: w => a :: cubeFlipIndex k w
  | _, [] => []

/-- The cube edge from `w` to `cubeFlipIndex k w`: `f` in slot `k` if `wₖ = false`, else `𝟙`.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def cubeFlip {X Y : A} (f : X ⟶ Y) :
    (k : ℕ) → (w : List Bool) → (cubeVertex X Y w ⟶ cubeVertex X Y (cubeFlipIndex k w))
  | 0, false :: w => f ▷ cubeVertex X Y w
  | 0, true :: _ => 𝟙 _
  | k + 1, a :: w => cond a Y X ◁ cubeFlip f k w
  | 0, [] => 𝟙 _
  | _ + 1, [] => 𝟙 _

/-- The word `w` with its letters `k` and `k + 1` exchanged (`w` itself if `k + 1 ≥ |w|`).
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def cubeSwapIndex : ℕ → List Bool → List Bool
  | 0, a :: b :: w => b :: a :: w
  | k + 1, a :: w => a :: cubeSwapIndex k w
  | _, w => w

/-- The action of the transposition `(k k+1) ∈ Σₙ` on the cube: the braiding of slots `k`,
`k + 1`, from the vertex at `w` to the vertex at the swapped word.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def cubeBraid [BraidedCategory A] (X Y : A) :
    (k : ℕ) → (w : List Bool) → (cubeVertex X Y w ⟶ cubeVertex X Y (cubeSwapIndex k w))
  | 0, a :: b :: w => (α_ (cond a Y X) (cond b Y X) (cubeVertex X Y w)).inv ≫
      ((β_ (cond a Y X) (cond b Y X)).hom ▷ cubeVertex X Y w) ≫
      (α_ (cond b Y X) (cond a Y X) (cubeVertex X Y w)).hom
  | k + 1, a :: w => cond a Y X ◁ cubeBraid X Y k w
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | _ + 1, [] => 𝟙 _

end CategoryTheory.MonoidalCategory

namespace HomotopicalAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]

/-- `∧ⁿ(f) : □ⁿ(f) ⟶ Y^{⊗n}` has the left lifting property in `A^{Σₙ}` against `p`: every
equivariant square, given by an equivariant cocone `u` on the punctured cube and an equivariant
`v` on the top vertex, has an equivariant diagonal `l` making both triangles commute.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def HasPowerLift {X Y : A} (f : X ⟶ Y) (n : ℕ) {E B : Action A (Equiv.Perm (Fin n))}
    (p : E ⟶ B) : Prop :=
  ∀ (u : ∀ w : List Bool, w.length = n ∧ false ∈ w → (cubeVertex X Y w ⟶ E.V))
    (v : ∀ w : List Bool, w.length = n ∧ false ∉ w → (cubeVertex X Y w ⟶ B.V)),
    (∀ w k h h', u w h = cubeFlip f k w ≫ u (cubeFlipIndex k w) h') →
    (∀ w k (hk : k + 1 < n) h h', cubeBraid X Y k w ≫ u (cubeSwapIndex k w) h' =
      u w h ≫ E.ρ (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) →
    (∀ w k (hk : k + 1 < n) h h', cubeBraid X Y k w ≫ v (cubeSwapIndex k w) h' =
      v w h ≫ B.ρ (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) →
    (∀ w k h h', u w h ≫ p.hom = cubeFlip f k w ≫ v (cubeFlipIndex k w) h') →
    ∃ l : ∀ w : List Bool, w.length = n ∧ false ∉ w → (cubeVertex X Y w ⟶ E.V),
      (∀ w k (hk : k + 1 < n) h h', cubeBraid X Y k w ≫ l (cubeSwapIndex k w) h' =
        l w h ≫ E.ρ (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) ∧
      (∀ w k h h', cubeFlip f k w ≫ l (cubeFlipIndex k w) h' = u w h) ∧
      ∀ w h, l w h ≫ p.hom = v w h

variable [ModelCategory A]

/-- `f` is a power cofibration if for every `n ≥ 0` the associated `n`-th power map of `f` is
a cofibration of `A^{Σₙ}` for the projective model structure. Here this is stated as: for every
`n` and every map `p` of `Σₙ`-objects whose underlying map is a trivial fibration, `f` has the
power lifting property `HasPowerLift f n p`.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibration. -/
def IsPowerCofibration {X Y : A} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) {E B : Action A (Equiv.Perm (Fin n))} (p : E ⟶ B),
    trivialFibrations A p.hom → HasPowerLift f n p

/-- An object `X` is power cofibrant if the map `initial.to X` from the initial object is a
power cofibration.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-power-cofibrant-object. -/
def IsPowerCofibrant (X : A) : Prop :=
  IsPowerCofibration (initial.to X)

variable (A) in
/-- A *freely powered combinatorial symmetric monoidal model category*: `A` is combinatorial
and symmetric monoidal model, and (F1) the monoid axiom holds, (F2) `A` is left proper and its
cofibrations are generated by the cofibrations between cofibrant objects, and (F3) every
cofibration is a power cofibration.
See more: Lurie, Higher Algebra, §4.5.4, Definition 4.5.4.2.
Catalogue: ht-def-freely-powered-combinatorial-symmetric-monoidal-model-catego. -/
@[pp_with_univ]
structure IsFreelyPowered : Prop where
  /-- combinatorial: locally presentable, with small generating sets -/
  isLocallyPresentable : IsLocallyPresentable.{w} A
  exists_generators : ∃ I J : MorphismProperty A, I.IsSmall.{w} ∧ J.IsSmall.{w} ∧
    cofibrations A = I.weakSaturation.{w} ∧ trivialCofibrations A = J.weakSaturation.{w}
  /-- Tensoring on the left with `X` preserves small colimits. -/
  preservesColimits (X : A) : PreservesColimitsOfSize.{w, w} (tensorLeft X)
  /-- the pushout-product axiom -/
  pushoutProduct {X₁ Y₁ X₂ Y₂ : A} (i : X₁ ⟶ Y₁) (j : X₂ ⟶ Y₂) (hi : cofibrations A i)
    (hj : cofibrations A j) :
    cofibrations A ((Arrow.pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom ∧
      (weakEquivalences A i ∨ weakEquivalences A j →
        weakEquivalences A ((Arrow.pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom)
  /-- the unit is cofibrant -/
  isCofibrant_unit : IsCofibrant (𝟙_ A)
  /-- (F1) the weak saturation of the `Z ◁ f`, `f` a trivial cofibration, is in `W` -/
  monoidAxiom : MorphismProperty.weakSaturation.{w} (MorphismProperty.ofHoms
    fun i : (Σ _ : A, {g : Arrow A // trivialCofibrations A g.hom}) => i.1 ◁ i.2.1.hom) ≤
      weakEquivalences A
  /-- (F2) left properness: pushouts of weak equivalences along cofibrations -/
  leftProper : (weakEquivalences A).IsStableUnderCobaseChangeAgainst (cofibrations A)
  /-- (F2) the cofibrations are the weak saturation of the cofibrations between cofibrant
objects -/
  cofibrations_eq : cofibrations A = MorphismProperty.weakSaturation.{w}
    (fun X Y g => cofibrations A g ∧ IsCofibrant X ∧ IsCofibrant Y)
  /-- (F3) every cofibration is a power cofibration -/
  isPowerCofibration {X Y : A} (f : X ⟶ Y) : cofibrations A f → IsPowerCofibration f

end HomotopicalAlgebra

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An algebra `R` is *proper* if its underlying object is dualizable (has a right dual).
See more: Lurie, Higher Algebra, §4.6, p. 616, unnumbered (introduction to §4.6).
See more: Lurie, Higher Algebra, §4.6.4, Definition 4.6.4.2.
Catalogue: ht-def-proper-algebra. -/
def Mon.IsProper (R : Mon C) : Prop :=
  ∃ D : C, Nonempty (ExactPairing R.X D)

end CategoryTheory

open CartesianMonoidalCategory Simplicial

namespace CategoryTheory

namespace SimplicialCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [SimplicialCategory C]

/-- A *cotensoring* of a simplicial category `C` by simplicial sets, through lax symmetric
monoidal functors: `Y ↦ Y^K` (`cotensor`, contravariant in `K`, each `(−)^K` lax braided with
monoidal restriction maps), the cotensor adjunction `C(X, Y^K) ≃ sSet(K, Map(X, Y))` natural in
`K`, `X`, `Y` (`homEquiv`), each `Y^K` an enriched cotensor (`EnrichedCotensor`) with counit
`homEquiv (𝟙 (Y^K))`, and the monoidal comparisons `Y^{𝟙} ≅ Y` and `(Y^K)^L ≅ Y^{K × L}`
(`unitIso`, `prodIso`), monoidal and coherent (a strong monoidal `(sSetᵒᵖ, ×) ⥤ (End C, ∘)`)
and equal to the comparisons induced by `homEquiv`. The lax braided structure of `(−)^K` is
free input data; Lurie's is the canonical one, induced by `⊗` being a simplicial functor.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
structure Cotensoring where
  /-- the cotensor `Y ↦ Y^K` -/
  cotensor : SSet.{v}ᵒᵖ ⥤ C ⥤ C
  /-- each `(−)^K` is lax symmetric monoidal -/
  laxBraided (K : SSet.{v}ᵒᵖ) : (cotensor.obj K).LaxBraided
  /-- the restriction maps `Y^K ⟶ Y^{K'}` are monoidal -/
  isMonoidal_map {K K' : SSet.{v}ᵒᵖ} (f : K ⟶ K') :
    letI := laxBraided K; letI := laxBraided K'; NatTrans.IsMonoidal (cotensor.map f)
  /-- `C(X, Y^K) ≃ sSet(K, Map(X, Y))` -/
  homEquiv (K : SSet.{v}) (X Y : C) : (X ⟶ (cotensor.obj (op K)).obj Y) ≃ (K ⟶ sHom X Y)
  /-- naturality of `homEquiv` in `X` -/
  homEquiv_comp_left {K : SSet.{v}} {X' X Y : C} (f : X' ⟶ X)
    (g : X ⟶ (cotensor.obj (op K)).obj Y) :
    homEquiv K X' Y (f ≫ g) = homEquiv K X Y g ≫ eHomWhiskerRight SSet f Y
  /-- naturality of `homEquiv` in `Y` -/
  homEquiv_comp_right {K : SSet.{v}} {X Y Y' : C} (g : X ⟶ (cotensor.obj (op K)).obj Y)
    (h : Y ⟶ Y') :
    homEquiv K X Y' (g ≫ (cotensor.obj (op K)).map h) =
      homEquiv K X Y g ≫ eHomWhiskerLeft SSet X h
  /-- naturality of `homEquiv` in `K` -/
  homEquiv_comp_cotensor {K' K : SSet.{v}} {X Y : C} (k : K' ⟶ K)
    (g : X ⟶ (cotensor.obj (op K)).obj Y) :
    homEquiv K' X Y (g ≫ (cotensor.map k.op).app Y) = k ≫ homEquiv K X Y g
  /-- `Y^K` is an enriched cotensor (`EnrichedCotensor`) with counit `homEquiv (𝟙 (Y^K))`: the
  comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` is an isomorphism of simplicial sets -/
  isIso_cotensorComparison (K : SSet.{v}) (Y X : C) :
    IsIso (cotensorComparison SSet.{v} (homEquiv K ((cotensor.obj (op K)).obj Y) Y (𝟙 _)) X)
  /-- `Y^{𝟙} ≅ Y` -/
  unitIso : cotensor.obj (op (𝟙_ SSet.{v})) ≅ 𝟭 C
  /-- `Y^{𝟙} ≅ Y` is the comparison induced by `homEquiv`: the `0`-simplex of `g : X ⟶ Y^{𝟙}`
  is the point `𝟙_ ⟶ Map(X, Y)` of `g ≫ (Y^{𝟙} ≅ Y)` -/
  homEquiv_unit {X Y : C} (g : X ⟶ (cotensor.obj (op (𝟙_ SSet.{v}))).obj Y) :
    homEquiv (𝟙_ SSet.{v}) X Y g = eHomEquiv SSet.{v} (g ≫ unitIso.hom.app Y)
  /-- `Y^{𝟙} ≅ Y` is monoidal -/
  isMonoidal_unitIso_hom : letI := laxBraided (op (𝟙_ _)); NatTrans.IsMonoidal unitIso.hom
  /-- `(Y^K)^L ≅ Y^{K × L}` -/
  prodIso (K L : SSet.{v}) : cotensor.obj (op K) ⋙ cotensor.obj (op L) ≅ cotensor.obj (op (K ⊗ L))
  /-- `(Y^K)^L ≅ Y^{K × L}` is monoidal -/
  isMonoidal_prodIso_hom (K L : SSet.{v}) :
    letI := laxBraided (op K); letI := laxBraided (op L); letI := laxBraided (op (K ⊗ L))
    NatTrans.IsMonoidal (prodIso K L).hom
  /-- `(Y^K)^L ≅ Y^{K × L}` is the comparison induced by `homEquiv`: for `g : X ⟶ (Y^K)^L`, the
  map `K × L ⟶ Map(X, Y)` of `g` composed with it is the transpose of
  `L ⟶ Map(X, Y^K) ≅ [K, Map(X, Y)]` -/
  homEquiv_prodIso (K L : SSet.{v}) {X Y : C}
    (g : X ⟶ (cotensor.obj (op L)).obj ((cotensor.obj (op K)).obj Y)) :
    homEquiv (K ⊗ L) X Y (g ≫ (prodIso K L).hom.app Y) =
      MonoidalClosed.uncurry (homEquiv L X _ g ≫
        cotensorComparison SSet.{v} (homEquiv K ((cotensor.obj (op K)).obj Y) Y (𝟙 _)) X)
  /-- naturality of `prodIso` in `K` -/
  prodIso_natural_left {K' K : SSet.{v}} (L : SSet.{v}) (k : K' ⟶ K) (Y : C) :
    (cotensor.obj (op L)).map ((cotensor.map k.op).app Y) ≫ (prodIso K' L).hom.app Y =
      (prodIso K L).hom.app Y ≫ (cotensor.map (k ▷ L).op).app Y
  /-- naturality of `prodIso` in `L` -/
  prodIso_natural_right (K : SSet.{v}) {L' L : SSet.{v}} (l : L' ⟶ L) (Y : C) :
    (cotensor.map l.op).app ((cotensor.obj (op K)).obj Y) ≫ (prodIso K L').hom.app Y =
      (prodIso K L).hom.app Y ≫ (cotensor.map (K ◁ l).op).app Y
  /-- associativity coherence of `prodIso` -/
  prodIso_assoc (K L M : SSet.{v}) (Y : C) :
    (cotensor.obj (op M)).map ((prodIso K L).hom.app Y) ≫ (prodIso (K ⊗ L) M).hom.app Y ≫
        (cotensor.map (α_ K L M).inv.op).app Y =
      (prodIso L M).hom.app ((cotensor.obj (op K)).obj Y) ≫ (prodIso K (L ⊗ M)).hom.app Y
  /-- left unit coherence -/
  prodIso_leftUnitor (K : SSet.{v}) (Y : C) :
    (prodIso (𝟙_ _) K).hom.app Y ≫ (cotensor.map (λ_ K).inv.op).app Y =
      (cotensor.obj (op K)).map (unitIso.hom.app Y)
  /-- right unit coherence -/
  prodIso_rightUnitor (K : SSet.{v}) (Y : C) :
    (prodIso K (𝟙_ _)).hom.app Y ≫ (cotensor.map (ρ_ K).inv.op).app Y =
      unitIso.hom.app ((cotensor.obj (op K)).obj Y)

namespace Cotensoring

attribute [instance] laxBraided

variable {C} (F : Cotensoring C)

/-- The restriction maps of the cotensor are monoidal (instance).
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
instance {K K' : SSet.{v}ᵒᵖ} (f : K ⟶ K') : NatTrans.IsMonoidal (F.cotensor.map f) :=
  F.isMonoidal_map f

/-- The comparison `Y^{𝟙} ≅ Y` is monoidal (instance).
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
instance : NatTrans.IsMonoidal F.unitIso.hom := F.isMonoidal_unitIso_hom

/-- The comparison `(Y^K)^L ≅ Y^{K × L}` is monoidal (instance).
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
instance (K L : SSet.{v}) : NatTrans.IsMonoidal (F.prodIso K L).hom := F.isMonoidal_prodIso_hom K L

/-- The cotensor as a functor to lax braided endofunctors.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def toLaxBraided : SSet.{v}ᵒᵖ ⥤ LaxBraidedFunctor C C where
  obj K := { toFunctor := F.cotensor.obj K, laxBraided := F.laxBraided K }
  map f := LaxBraidedFunctor.homMk (F.cotensor.map f)
  map_id K := by ext1; exact F.cotensor.map_id K
  map_comp f g := by ext1; exact F.cotensor.map_comp f g

attribute [reassoc] prodIso_natural_left prodIso_natural_right prodIso_assoc

end Cotensoring

end SimplicialCategory

namespace CommMon

open SimplicialCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [SimplicialCategory C] (F : SimplicialCategory.Cotensoring C)

/-- The cotensor `R ↦ R^K` of commutative algebras: a commutative algebra structure on `Y` induces
one on `Y^K`, since `(−)^K` is lax symmetric monoidal.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def cotensor : SSet.{v}ᵒᵖ ⥤ CommMon C ⥤ CommMon C :=
  F.toLaxBraided ⋙ Functor.mapCommMonFunctor C C

/-- `R^{𝟙} ≅ R` as commutative algebras.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def cotensorUnitIso : (cotensor F).obj (op (𝟙_ SSet.{v})) ≅ 𝟭 (CommMon C) :=
  @Functor.mapCommMonNatIso _ _ _ _ _ _ _ _ _ _ _ _ F.unitIso F.isMonoidal_unitIso_hom ≪≫
    Functor.mapCommMonIdIso

/-- The constant map `R ⟶ R^K` (restriction along `K ⟶ 𝟙`), a map of algebras.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def cotensorUnit (K : SSet.{v}) : 𝟭 (CommMon C) ⟶ (cotensor F).obj (op K) :=
  (cotensorUnitIso F).inv ≫ (cotensor F).map (toUnit K).op

/-- The diagonal `(R^K)^K ≅ R^{K × K} ⟶ R^K`, a map of algebras.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def cotensorMul (K : SSet.{v}) :
    (cotensor F).obj (op K) ⋙ (cotensor F).obj (op K) ⟶ (cotensor F).obj (op K) :=
  (Functor.mapCommMonCompIso (F := F.cotensor.obj (op K)) (G := F.cotensor.obj (op K))).inv ≫
    @Functor.mapCommMonNatTrans _ _ _ _ _ _ _ _ _ _ _ _
      ((F.prodIso K K).hom ≫ F.cotensor.map (lift (𝟙 K) (𝟙 K)).op)
      (inferInstance : NatTrans.IsMonoidal ((F.prodIso K K).hom ≫ F.cotensor.map _))

/-- The underlying object of `R^K` is `(R.X)^K`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensor_obj_obj_X (K : SSet.{v}ᵒᵖ) (R : CommMon C) :
    (((cotensor F).obj K).obj R).X = (F.cotensor.obj K).obj R.X := rfl

/-- The underlying map of `g^K` is `(g.hom)^K`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensor_obj_map_hom (K : SSet.{v}ᵒᵖ) {R S : CommMon C} (g : R ⟶ S) :
    (((cotensor F).obj K).map g).hom.hom = (F.cotensor.obj K).map g.hom.hom := rfl

/-- The underlying map of a restriction `R^K ⟶ R^{K'}`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensor_map_app_hom {K K' : SSet.{v}ᵒᵖ} (f : K ⟶ K') (R : CommMon C) :
    (((cotensor F).map f).app R).hom.hom = (F.cotensor.map f).app R.X := rfl

/-- The underlying map of `R ≅ R^{𝟙}`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensorUnitIso_inv_app_hom (R : CommMon C) :
    ((cotensorUnitIso F).inv.app R).hom.hom = F.unitIso.inv.app R.X :=
  Category.id_comp _

/-- The underlying map of `R^{𝟙} ≅ R`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensorUnitIso_hom_app_hom (R : CommMon C) :
    ((cotensorUnitIso F).hom.app R).hom.hom = F.unitIso.hom.app R.X :=
  Category.comp_id _

/-- The underlying map of `(R^K)^K ⟶ R^K`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[simp]
lemma cotensorMul_app_hom (K : SSet.{v}) (R : CommMon C) :
    ((cotensorMul F K).app R).hom.hom =
      (F.prodIso K K).hom.app R.X ≫
        (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app R.X :=
  Category.id_comp _

/-- The simplicial mapping space of `CAlg(C)`: `Map(R, S)ₙ = CAlg(R, S^{Δⁿ})`.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
def simplicialHom (R S : CommMon C) : SSet.{v} :=
  SSet.stdSimplex.op ⋙ cotensor F ⋙ (evaluation _ _).obj S ⋙ coyoneda.obj (op R)

/-- The simplicial category structure on `CAlg(C)`: hom-objects `simplicialHom`, identities
the constant maps, composition `(f, g) ↦ f ≫ g^{Δⁿ} ≫ (diagonal)` levelwise, and
`(R ⟶ S) ≃ Map(R, S)₀` through `R^{Δ⁰} ≅ R`. The enriched laws are the monad laws of
`R ↦ R^K` (from the coherences of `prodIso`, `unitIso`) and the Kleisli laws built on them.
See more: Lurie, Higher Algebra, §4.5.4, Remark 4.5.4.8.
Catalogue: ht-con-simplicial-category-structure-on-calg-a-for-a-simplicial. -/
@[instance_reducible]
def simplicialCategory : SimplicialCategory (CommMon C) where
  Hom := simplicialHom F
  id R :=
    { app n := TypeCat.ofHom fun _ => (cotensorUnit F (SSet.stdSimplex.obj n.unop)).app R
      naturality n m θ := by
        ext
        have hR {K' K : SSet.{v}} (s : K' ⟶ K) (T : CommMon C) :
            (cotensorUnit F K).app T ≫ ((cotensor F).map s.op).app T =
              (cotensorUnit F K').app T := by
          rw [← NatTrans.comp_app, cotensorUnit, cotensorUnit, Category.assoc,
            ← Functor.map_comp, ← op_comp, comp_toUnit]
        exact (hR (SSet.stdSimplex.map θ.unop) R).symm }
  comp R S U :=
    { app n := TypeCat.ofHom fun p => p.1 ≫ ((cotensor F).obj _).map p.2 ≫ (cotensorMul F _).app U
      naturality n m θ := by
        ext p
        have hm {K'' K' K : SSet.{v}} (f : K'' ⟶ K') (g : K' ⟶ K) (Y : C) :
            (F.cotensor.map g.op).app Y ≫ (F.cotensor.map f.op).app Y =
              (F.cotensor.map (f ≫ g).op).app Y := by
          rw [op_comp, Functor.map_comp, NatTrans.comp_app]
        have hC {K' K : SSet.{v}} (s : K' ⟶ K) (Y : C) :
            (F.cotensor.map s.op).app ((F.cotensor.obj (op K)).obj Y) ≫
              (F.cotensor.obj (op K')).map ((F.cotensor.map s.op).app Y) ≫
                (F.prodIso K' K').hom.app Y ≫ (F.cotensor.map (lift (𝟙 K') (𝟙 K')).op).app Y =
              ((F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y) ≫
                (F.cotensor.map s.op).app Y := by
          rw [F.prodIso_natural_left_assoc, F.prodIso_natural_right_assoc, reassoc_of% hm, hm,
            Category.assoc, hm,
            show lift (𝟙 K') (𝟙 K') ≫ s ▷ K' ≫ K ◁ s = s ≫ lift (𝟙 K) (𝟙 K) by
              refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
                simp only [lift_whiskerRight_assoc, Category.id_comp, lift_whiskerLeft, lift_fst,
                  lift_snd, comp_lift, Category.comp_id]]
        have hA {K' K : SSet.{v}} (s : K' ⟶ K) (T : CommMon C) :
            ((cotensor F).map s.op).app (((cotensor F).obj (op K)).obj T) ≫
              ((cotensor F).obj (op K')).map (((cotensor F).map s.op).app T) ≫
                (cotensorMul F K').app T =
              (cotensorMul F K).app T ≫ ((cotensor F).map s.op).app T := by
          ext
          simp only [CommMon.comp_hom, cotensorMul_app_hom, cotensor_obj_obj_X,
            cotensor_obj_map_hom, cotensor_map_app_hom]
          exact hC s T.X
        have hK {K' K : SSet.{v}} (s : K' ⟶ K) (f : R ⟶ ((cotensor F).obj (op K)).obj S)
            (g : S ⟶ ((cotensor F).obj (op K)).obj U) :
            (f ≫ ((cotensor F).map s.op).app S) ≫
                ((cotensor F).obj (op K')).map (g ≫ ((cotensor F).map s.op).app U) ≫
                  (cotensorMul F K').app U =
              (f ≫ ((cotensor F).obj (op K)).map g ≫ (cotensorMul F K).app U) ≫
                ((cotensor F).map s.op).app U := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← hA, NatTrans.naturality_assoc ((cotensor F).map s.op) g]
        exact hK (SSet.stdSimplex.map θ.unop) p.1 p.2 }
  id_comp R S := by
    ext n x
    have hu (K : SSet.{v}) (T : CommMon C) : ((cotensorUnit F K).app T).hom.hom =
        F.unitIso.inv.app T.X ≫ (F.cotensor.map (toUnit K).op).app T.X := by
      rw [cotensorUnit, NatTrans.comp_app, CommMon.comp_hom, cotensorUnitIso_inv_app_hom,
        cotensor_map_app_hom]
      rfl
    have hm {K'' K' K : SSet.{v}} (f : K'' ⟶ K') (g : K' ⟶ K) (Y : C) :
        (F.cotensor.map g.op).app Y ≫ (F.cotensor.map f.op).app Y =
          (F.cotensor.map (f ≫ g).op).app Y := by
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
    have hC (K : SSet.{v}) (Y : C) :
        (F.unitIso.inv.app ((F.cotensor.obj (op K)).obj Y) ≫
            (F.cotensor.map (toUnit K).op).app ((F.cotensor.obj (op K)).obj Y)) ≫
          (F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y = 𝟙 _ := by
      rw [Category.assoc, F.prodIso_natural_right_assoc, hm,
        show lift (𝟙 K) (𝟙 K) ≫ K ◁ toUnit K = (ρ_ K).inv by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp only [lift_whiskerLeft, comp_toUnit, lift_fst, lift_snd, rightUnitor_inv_fst,
              rightUnitor_inv_snd],
        F.prodIso_rightUnitor, Iso.inv_hom_id_app]
    have hA (K : SSet.{v}) (T : CommMon C) :
        (cotensorUnit F K).app (((cotensor F).obj (op K)).obj T) ≫ (cotensorMul F K).app T =
          𝟙 _ := by
      ext
      simp only [CommMon.comp_hom, CommMon.id_hom, hu, cotensorMul_app_hom, cotensor_obj_obj_X,
        Functor.id_obj]
      exact hC K T.X
    have hK (K : SSet.{v}) (x : R ⟶ ((cotensor F).obj (op K)).obj S) :
        (cotensorUnit F K).app R ≫ ((cotensor F).obj (op K)).map x ≫ (cotensorMul F K).app S =
          x := by
      rw [← Category.assoc, ← (cotensorUnit F K).naturality x, Functor.id_map, Category.assoc,
        hA, Category.comp_id]
    exact hK _ x
  comp_id R S := by
    ext n x
    have hu (K : SSet.{v}) (T : CommMon C) : ((cotensorUnit F K).app T).hom.hom =
        F.unitIso.inv.app T.X ≫ (F.cotensor.map (toUnit K).op).app T.X := by
      rw [cotensorUnit, NatTrans.comp_app, CommMon.comp_hom, cotensorUnitIso_inv_app_hom,
        cotensor_map_app_hom]
      rfl
    have hm {K'' K' K : SSet.{v}} (f : K'' ⟶ K') (g : K' ⟶ K) (Y : C) :
        (F.cotensor.map g.op).app Y ≫ (F.cotensor.map f.op).app Y =
          (F.cotensor.map (f ≫ g).op).app Y := by
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
    have hC (K : SSet.{v}) (Y : C) :
        (F.cotensor.obj (op K)).map (F.unitIso.inv.app Y ≫
            (F.cotensor.map (toUnit K).op).app Y) ≫
          (F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y = 𝟙 _ := by
      rw [Functor.map_comp, Category.assoc, F.prodIso_natural_left_assoc, hm,
        show lift (𝟙 K) (𝟙 K) ≫ toUnit K ▷ K = (λ_ K).inv by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp only [lift_whiskerRight, comp_toUnit, lift_fst, lift_snd, leftUnitor_inv_fst,
              leftUnitor_inv_snd],
        F.prodIso_leftUnitor, ← Functor.map_comp, Iso.inv_hom_id_app]
      exact Functor.map_id _ _
    have hA (K : SSet.{v}) (T : CommMon C) :
        ((cotensor F).obj (op K)).map ((cotensorUnit F K).app T) ≫ (cotensorMul F K).app T =
          𝟙 _ := by
      ext
      simp only [CommMon.comp_hom, CommMon.id_hom, hu, cotensorMul_app_hom, cotensor_obj_obj_X,
        cotensor_obj_map_hom, Functor.id_obj]
      exact hC K T.X
    have hK (K : SSet.{v}) (x : R ⟶ ((cotensor F).obj (op K)).obj S) :
        x ≫ ((cotensor F).obj (op K)).map ((cotensorUnit F K).app S) ≫
          (cotensorMul F K).app S = x := by
      rw [hA]
      exact Category.comp_id x
    exact hK _ x
  assoc R S U W := by
    ext n x
    have hm {K'' K' K : SSet.{v}} (f : K'' ⟶ K') (g : K' ⟶ K) (Y : C) :
        (F.cotensor.map g.op).app Y ≫ (F.cotensor.map f.op).app Y =
          (F.cotensor.map (f ≫ g).op).app Y := by
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
    have hC (K : SSet.{v}) (Y : C) :
        ((F.prodIso K K).hom.app ((F.cotensor.obj (op K)).obj Y) ≫
            (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app ((F.cotensor.obj (op K)).obj Y)) ≫
          (F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y =
        (F.cotensor.obj (op K)).map ((F.prodIso K K).hom.app Y ≫
            (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y) ≫
          (F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y := by
      rw [Category.assoc, F.prodIso_natural_right_assoc, hm,
        Functor.map_comp (F.cotensor.obj (op K)),
        Category.assoc, F.prodIso_natural_left_assoc, hm,
        show lift (𝟙 K) (𝟙 K) ≫ lift (𝟙 K) (𝟙 K) ▷ K =
            (lift (𝟙 K) (𝟙 K) ≫ K ◁ lift (𝟙 K) (𝟙 K)) ≫ (α_ K K K).inv by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp only [lift_whiskerRight, comp_lift, Category.comp_id, lift_fst, lift_snd,
              lift_whiskerLeft, lift_lift_associator_inv],
        ← hm (lift (𝟙 K) (𝟙 K) ≫ K ◁ lift (𝟙 K) (𝟙 K)) (α_ K K K).inv,
        F.prodIso_assoc_assoc]
    have hA (K : SSet.{v}) (T : CommMon C) :
        (cotensorMul F K).app (((cotensor F).obj (op K)).obj T) ≫ (cotensorMul F K).app T =
          ((cotensor F).obj (op K)).map ((cotensorMul F K).app T) ≫ (cotensorMul F K).app T := by
      ext
      simp only [CommMon.comp_hom, cotensorMul_app_hom, cotensor_obj_obj_X,
        cotensor_obj_map_hom]
      exact hC K T.X
    have hK (K : SSet.{v}) (f : R ⟶ ((cotensor F).obj (op K)).obj S)
        (g : S ⟶ ((cotensor F).obj (op K)).obj U) (h : U ⟶ ((cotensor F).obj (op K)).obj W) :
        (f ≫ ((cotensor F).obj (op K)).map g ≫ (cotensorMul F K).app U) ≫
            ((cotensor F).obj (op K)).map h ≫ (cotensorMul F K).app W =
          f ≫ ((cotensor F).obj (op K)).map (g ≫ ((cotensor F).obj (op K)).map h ≫
            (cotensorMul F K).app W) ≫ (cotensorMul F K).app W := by
      simp only [Functor.map_comp, Category.assoc]
      rw [← hA, ← NatTrans.naturality_assoc (cotensorMul F K) h]
      rfl
    exact hK _ x.1 x.2.1 x.2.2
  homEquiv {R S} :=
    { toFun f :=
        { app n := TypeCat.ofHom fun _ => f ≫ (cotensorUnit F (SSet.stdSimplex.obj n.unop)).app S
          naturality n m θ := by
            ext
            have hR {K' K : SSet.{v}} (s : K' ⟶ K) (T : CommMon C) :
                (cotensorUnit F K).app T ≫ ((cotensor F).map s.op).app T =
                  (cotensorUnit F K').app T := by
              rw [← NatTrans.comp_app, cotensorUnit, cotensorUnit, Category.assoc,
                ← Functor.map_comp, ← op_comp, comp_toUnit]
            exact (congrArg (f ≫ ·) (hR (SSet.stdSimplex.map θ.unop) S)).symm.trans
              (Category.assoc _ _ _).symm }
      invFun g := g.app (op ⦋0⦌) PUnit.unit ≫
        ((cotensor F).map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{v})).op).app S ≫
          (cotensorUnitIso F).hom.app S
      left_inv f := by
        have hR {K' K : SSet.{v}} (s : K' ⟶ K) (T : CommMon C) :
            (cotensorUnit F K).app T ≫ ((cotensor F).map s.op).app T =
              (cotensorUnit F K').app T := by
          rw [← NatTrans.comp_app, cotensorUnit, cotensorUnit, Category.assoc,
            ← Functor.map_comp, ← op_comp, comp_toUnit]
        change (f ≫ (cotensorUnit F Δ[0]).app S) ≫ _ = f
        rw [Category.assoc, ← Category.assoc ((cotensorUnit F _).app S), hR,
          show cotensorUnit F (𝟙_ SSet.{v}) = (cotensorUnitIso F).inv by
            rw [cotensorUnit, toUnit_unit, op_id, Functor.map_id, Category.comp_id],
          Iso.inv_hom_id_app]
        exact Category.comp_id f
      right_inv g := by
        ext n x
        have hc {K' : SSet.{v}} (c : 𝟙_ SSet.{v} ⟶ K') (K : SSet.{v}) (T : CommMon C) :
            ((cotensor F).map c.op).app T ≫ (cotensorUnitIso F).hom.app T ≫
              (cotensorUnit F K).app T = ((cotensor F).map (toUnit K ≫ c).op).app T := by
          rw [cotensorUnit, NatTrans.comp_app, Iso.hom_inv_id_app_assoc, ← NatTrans.comp_app,
            ← Functor.map_comp, ← op_comp]
        have h := NatTrans.naturality_apply g
          (SimplexCategory.isTerminalZero.from n.unop).op PUnit.unit
        refine Eq.trans ?_ h.symm
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
        refine congrArg (_ ≫ ·) ((hc _ _ S).trans ?_)
        exact congrArg (fun t => ((cotensor F).map (Quiver.Hom.op t)).app S)
          (SSet.stdSimplex.ext₀ (f := toUnit _ ≫ _)
            (g := SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from n.unop))) }
  homEquiv_id R := by
    ext n x
    exact Category.id_comp _
  homEquiv_comp f g := by
    ext n x
    have hu (K : SSet.{v}) (T : CommMon C) : ((cotensorUnit F K).app T).hom.hom =
        F.unitIso.inv.app T.X ≫ (F.cotensor.map (toUnit K).op).app T.X := by
      rw [cotensorUnit, NatTrans.comp_app, CommMon.comp_hom, cotensorUnitIso_inv_app_hom,
        cotensor_map_app_hom]
      rfl
    have hm {K'' K' K : SSet.{v}} (f : K'' ⟶ K') (g : K' ⟶ K) (Y : C) :
        (F.cotensor.map g.op).app Y ≫ (F.cotensor.map f.op).app Y =
          (F.cotensor.map (f ≫ g).op).app Y := by
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
    have hC (K : SSet.{v}) (Y : C) :
        (F.unitIso.inv.app ((F.cotensor.obj (op K)).obj Y) ≫
            (F.cotensor.map (toUnit K).op).app ((F.cotensor.obj (op K)).obj Y)) ≫
          (F.prodIso K K).hom.app Y ≫ (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Y = 𝟙 _ := by
      rw [Category.assoc, F.prodIso_natural_right_assoc, hm,
        show lift (𝟙 K) (𝟙 K) ≫ K ◁ toUnit K = (ρ_ K).inv by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp only [lift_whiskerLeft, comp_toUnit, lift_fst, lift_snd, rightUnitor_inv_fst,
              rightUnitor_inv_snd],
        F.prodIso_rightUnitor, Iso.inv_hom_id_app]
    have hA (K : SSet.{v}) (T : CommMon C) :
        (cotensorUnit F K).app (((cotensor F).obj (op K)).obj T) ≫ (cotensorMul F K).app T =
          𝟙 _ := by
      ext
      simp only [CommMon.comp_hom, CommMon.id_hom, hu, cotensorMul_app_hom, cotensor_obj_obj_X,
        Functor.id_obj]
      exact hC K T.X
    have hK (K : SSet.{v}) {T₁ T₂ T₃ : CommMon C} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
        (f ≫ (cotensorUnit F K).app T₂) ≫
            ((cotensor F).obj (op K)).map (g ≫ (cotensorUnit F K).app T₃) ≫
              (cotensorMul F K).app T₃ =
          (f ≫ g) ≫ (cotensorUnit F K).app T₃ := by
      rw [Category.assoc, ← NatTrans.naturality_assoc (cotensorUnit F K) (g ≫ _), Functor.id_map,
        Category.assoc, Category.assoc, hA, Category.comp_id]
    exact (hK _ f g).symm

end CommMon

end CategoryTheory
