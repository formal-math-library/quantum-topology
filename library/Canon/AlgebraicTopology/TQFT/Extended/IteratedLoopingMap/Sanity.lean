import Canon.AlgebraicTopology.TQFT.Extended.IteratedLoopingMap

universe u

namespace IteratedLoopingMapSanity

open CategoryTheory Opposite Simplicial SimplexCategory
open CategoryTheory.NFoldSimplicialObject FinBasedSet

/-- Transport of the iterated identity loop along an equality of base points.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21,
pdf p. 18.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem eqToHom_iteratedIdLoop {m : ℕ} (k : ℕ) (W : NFoldSimplicialObject (m + k)
    DeltaGenerated.{u}) {a b : W.obj fun _ => op ⦋0⦌} (e : a = b) :
    ((eqToHom (congrArg (iteratedLooping k W) e)).app _).hom.hom (iteratedIdLoop k W a) =
      iteratedIdLoop k W b := by
  subst e
  rfl

/-- The induced map is pointed at every stage: `Ω^k_x(f)` sends the trivial k-morphism
`1^k_x ∈ Ω^k_x(X)` to `1^k_{f x} ∈ Ω^k_{f x}(Y)` (Definition 2.21: `x` as a trivial
k-morphism via the degeneracies). A reading that loops the target at a point other than the
image, or forgets the identification `f_*(1_x) = 1_{f x}`, fails this.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2 and
Definition 2.21, pdf pp. 72, 18.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem iteratedLoopingMap_iteratedIdLoop {m : ℕ} (k : ℕ)
    {X Y : NFoldSimplicialObject (m + k) DeltaGenerated.{u}} (f : X ⟶ Y)
    (x : X.obj fun _ => op ⦋0⦌) :
    ((iteratedLoopingMap k f x).app _).hom.hom (iteratedIdLoop k X x) =
      iteratedIdLoop k Y ((f.app _).hom.hom x) :=
  match k, X, Y, f, x with
  | 0, _, _, _, _ => rfl
  | k + 1, X, Y, f, x =>
    (congrArg (fun q => ((eqToHom (congrArg (iteratedLooping k (homObject Y _ _))
        (homObjectMap_app_idLoop f x))).app _).hom.hom q)
      (iteratedLoopingMap_iteratedIdLoop k (homObjectMap f x x) (idLoop X x))).trans
      (eqToHom_iteratedIdLoop k _ (homObjectMap_app_idLoop f x))

/-- On one looping the induced map is the induced map of homotopy fibre products
`f_* : Hom_X(x, x) → Hom_Y(f x, f x)` (Definition 1.11 (2), Definition 2.20).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.20 and
Remark 10.2, pdf pp. 17, 72.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem iteratedLoopingMap_one {m : ℕ} {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}}
    (f : X ⟶ Y) (x : X.obj fun _ => op ⦋0⦌) :
    iteratedLoopingMap 1 f x = homObjectMap f x x := by
  change homObjectMap f x x ≫ eqToHom (rfl : homObject Y ((f.app _).hom.hom x)
    ((f.app _).hom.hom x) = _) = _
  rw [eqToHom_refl, Category.comp_id]

/-- The group `ℤ/2`, written multiplicatively.
See more: none; a test input.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The discrete nerve of `B(ℤ/2)` as a simplicial space (one direction).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Example 1.10,
pdf p. 5.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
abbrev bz2 : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve (SingleObj Z2) ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- The map of simplicial spaces `N(B(ℤ/2)) → N(B(ℤ/2))` induced by a functor.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Example 1.10,
pdf p. 5.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
def bz2Map (F : SingleObj Z2 ⥤ SingleObj Z2) : bz2 ⟶ bz2 :=
  Functor.whiskerLeft (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0)
    (Functor.whiskerRight (nerveMap F) (TopCat.discrete ⋙ TopCat.toDeltaGenerated))

/-- The unique object of `B(ℤ/2)`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.20,
pdf p. 17.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
def bz2Pt : bz2.obj fun _ => op ⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star Z2)

/-- Points of `X_0` of `N(B(ℤ/2))` are all equal.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.20,
pdf p. 17.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem bz2_vert_eq {k : Fin 0 → SimplexCategoryᵒᵖ} (u v : (level bz2 0).obj k) : u = v :=
  ComposableArrows.ext₀ (C := SingleObj Z2) (F := u) (G := v) rfl

/-- The loop `(x, g, x)` of `B(ℤ/2)` with edge `g`, constant paths.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.20,
pdf p. 17.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
def bz2Loop (k : Fin 0 → SimplexCategoryᵒᵖ) (g : Z2) : homSpace bz2 bz2Pt bz2Pt k :=
  ⟨(ContinuousMap.const _ (degen _ bz2Pt k),
    (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) g : (level bz2 1).obj k),
    ContinuousMap.const _ (degen _ bz2Pt k)),
    rfl, bz2_vert_eq _ _, bz2_vert_eq _ _, rfl⟩

/-- The functor `B(ℤ/2) → B(ℤ/2)` of the trivial homomorphism.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Example 1.10,
pdf p. 5.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
abbrev trivialFunctor : SingleObj Z2 ⥤ SingleObj Z2 :=
  SingleObj.mapHom Z2 Z2 (1 : Z2 →* Z2)

/-- The edge of a point of `X_1` of `N(B(ℤ/2))`, as a group element.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Example 1.10,
pdf p. 5.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
def edgeOf {k : Fin 0 → SimplexCategoryᵒᵖ} (e : (level bz2 1).obj k) : Z2 :=
  (e : ComposableArrows (SingleObj Z2) 1).map' 0 1

/-- Value computed: `Ω^1(f)` for the map induced by a functor `F` sends the loop with edge `g`
to a loop with edge `F g`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2 and
Definition 1.11 (2), pdf pp. 72, 5.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem edgeOf_iteratedLoopingMap_one (F : SingleObj Z2 ⥤ SingleObj Z2)
    (k : Fin 0 → SimplexCategoryᵒᵖ) (g : Z2) :
    edgeOf (((iteratedLoopingMap 1 (bz2Map F) bz2Pt).app k).hom.hom (bz2Loop k g)).1.2.1 =
      (F.map (X := SingleObj.star Z2) (Y := SingleObj.star Z2) g : Z2) := by
  rw [iteratedLoopingMap_one]
  rfl

/-- Value computed at the non-trivial loop: the trivial functor sends the loop with edge the
generator to a loop with trivial edge.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2,
pdf p. 72.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem edgeOf_trivialFunctor (k : Fin 0 → SimplexCategoryᵒᵖ) :
    edgeOf (((iteratedLoopingMap 1 (bz2Map trivialFunctor) bz2Pt).app k).hom.hom
      (bz2Loop k (Multiplicative.ofAdd 1))).1.2.1 = 1 :=
  edgeOf_iteratedLoopingMap_one _ k _

/-- Non-example: the map induced by the trivial functor is not the identity on the loop with
edge the generator (a reading for which the induced map does not see `f` fails this).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2,
pdf p. 72.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem iteratedLoopingMap_trivialFunctor_ne (k : Fin 0 → SimplexCategoryᵒᵖ) :
    edgeOf (((iteratedLoopingMap 1 (bz2Map trivialFunctor) bz2Pt).app k).hom.hom
      (bz2Loop k (Multiplicative.ofAdd 1))).1.2.1 ≠
      edgeOf (bz2Loop k (Multiplicative.ofAdd 1)).1.2.1 := by
  rw [edgeOf_trivialFunctor]
  change (1 : Z2) ≠ Multiplicative.ofAdd 1
  decide

/-- Value computed: the identity functor keeps the loop with edge the generator.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2,
pdf p. 72.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem edgeOf_identity (k : Fin 0 → SimplexCategoryᵒᵖ) :
    edgeOf (((iteratedLoopingMap 1 (bz2Map (𝟭 _)) bz2Pt).app k).hom.hom
      (bz2Loop k (Multiplicative.ofAdd 1))).1.2.1 = Multiplicative.ofAdd 1 :=
  edgeOf_iteratedLoopingMap_one _ k _

end IteratedLoopingMapSanity
