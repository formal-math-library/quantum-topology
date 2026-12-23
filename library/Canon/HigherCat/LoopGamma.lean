import Canon.HigherCat.Gamma
import Canon.HigherCat.Looping
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Loopings of Γ-objects

Iterated looping is functorial for maps that respect the base objects. Applied value by value to
a functor out of Segal's category `Γ`, at the images of one object of the value at `⟨0⟩`, it
gives again a functor out of `Γ`: the looping of a symmetric monoidal object at its unit.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.iteratedLoopingMap k f h`: the map induced on `k`-fold loopings.
* `HigherCat.loopGamma k A e`: the `k`-fold looping of a `Γ`-object `A` at the object `e` of
  `A⟨0⟩`.
* `HigherCat.loopGammaMap k Z h`: the map of loopings induced by a map `Z` of `Γ`-objects.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

section HomSpaceMap

variable {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map induced by a map `f` of (n+1)-uple simplicial spaces from the space of arrows between
two objects `x`, `y` to the space of arrows between two objects `x'`, `y'` that are the images of
`x` and `y` under `f`. It is `homSpaceMap f x y`, with the images of the objects given names. -/
noncomputable def homSpaceMapOfEq (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') : X.homSpace x y ⟶ Y.homSpace x' y' :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋1⦌)) (𝟙 _)
    (MonoidalCategory.tensorHom ((curryMap f).app (op ⦋0⦌)) ((curryMap f).app (op ⦋0⦌)))
    (by ext : 1 <;> simp)
    (by subst hx hy; ext : 1 <;> simp [objPoint_comp_curryMap])

/-- With the images of the objects themselves as names, the induced map is `homSpaceMap`. -/
theorem homSpaceMapOfEq_rfl (f : X ⟶ Y) (x y : X.Obj) :
    homSpaceMapOfEq f (rfl : objMap f x = _) (rfl : objMap f y = _) = homSpaceMap f x y :=
  rfl

/-- The identity map induces the identity map on spaces of arrows. -/
theorem homSpaceMapOfEq_id (x y : X.Obj) (hx : objMap (𝟙 X) x = x) (hy : objMap (𝟙 X) y = y) :
    homSpaceMapOfEq (𝟙 X) hx hy = 𝟙 (X.homSpace x y) :=
  homSpaceMap_id X x y

/-- The map induced by a composite is the composite of the induced maps. -/
theorem homSpaceMapOfEq_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X.Obj} {x' y' : Y.Obj}
    {x'' y'' : Z.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (hx' : objMap g x' = x'')
    (hy' : objMap g y' = y'') (hx'' : objMap (f ≫ g) x = x'') (hy'' : objMap (f ≫ g) y = y'') :
    homSpaceMapOfEq (f ≫ g) hx'' hy'' = homSpaceMapOfEq f hx hy ≫ homSpaceMapOfEq g hx' hy' := by
  subst hx hy hx' hy'
  exact homSpaceMap_comp f g x y

/-- The induced map on spaces of arrows carries the identity arrow to the identity arrow. -/
theorem objMap_homSpaceMapOfEq_idHom (f : X ⟶ Y) {x : X.Obj} {x' : Y.Obj}
    (hx : objMap f x = x') : objMap (homSpaceMapOfEq f hx hx) (X.idHom x) = Y.idHom x' := by
  subst hx
  exact objMap_homSpaceMap_idHom f x

end HomSpaceMap

/-- The map induced on `k`-fold iterated loopings by a map `f` of (n+k)-uple simplicial spaces
that sends the base object `x` to the base object `y`: for `k = 0` it is `f`; for `k + 1` it is
the map induced on `k`-fold loopings by the map that `f` induces on the spaces of arrows from
the base object to itself, which sends the identity arrow to the identity arrow. -/
noncomputable def iteratedLoopingMap :
    (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} → (f : X ⟶ Y) →
      {x : X.Obj} → {y : Y.Obj} → objMap f x = y → (iteratedLooping k X x ⟶ iteratedLooping k Y y)
  | 0, _, _, _, f, _, _, _ => f
  | k + 1, _, _, _, f, _, _, h =>
      iteratedLoopingMap k (homSpaceMapOfEq f h h) (objMap_homSpaceMapOfEq_idHom f h)

/-- The induced map on iterated loopings depends only on the map. -/
theorem iteratedLoopingMap_congr (k : ℕ) {X Y : NUpleSimplicialSpace.{u} (n + k)} {f g : X ⟶ Y}
    (hfg : f = g) {x : X.Obj} {y : Y.Obj} (hf : objMap f x = y) (hg : objMap g x = y) :
    iteratedLoopingMap k f hf = iteratedLoopingMap k g hg := by
  subst hfg
  rfl

/-- The identity map induces the identity map on iterated loopings. -/
theorem iteratedLoopingMap_id :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj)
      (h : objMap (𝟙 X) x = x), iteratedLoopingMap k (𝟙 X) h = 𝟙 (iteratedLooping k X x)
  | 0, _, _, _, _ => rfl
  | k + 1, _, X, x, h =>
      (iteratedLoopingMap_congr k (homSpaceMapOfEq_id x x h h) _ rfl).trans
        (iteratedLoopingMap_id k (X.homSpace x x) (X.idHom x) rfl)

/-- The map induced on iterated loopings by a composite is the composite of the induced maps. -/
theorem iteratedLoopingMap_comp :
    ∀ (k : ℕ) {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) (g : Y ⟶ Z)
      {x : X.Obj} {y : Y.Obj} {z : Z.Obj} (hf : objMap f x = y) (hg : objMap g y = z)
      (hfg : objMap (f ≫ g) x = z),
      iteratedLoopingMap k (f ≫ g) hfg = iteratedLoopingMap k f hf ≫ iteratedLoopingMap k g hg
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, f, g, _, _, _, hf, hg, hfg =>
      (iteratedLoopingMap_congr k (homSpaceMapOfEq_comp f g hf hf hg hg hfg hfg) _
        (by
          rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
          exact (congrArg _ (objMap_homSpaceMapOfEq_idHom f hf)).trans
            (objMap_homSpaceMapOfEq_idHom g hg))).trans
        (iteratedLoopingMap_comp k _ _ _ _ _)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-- The unique morphism from `⟨0⟩` to `⟨m⟩` in Segal's category `Γ`. -/
def SegalGamma.unitHom (m : SegalGamma) : @Quiver.Hom SegalGamma _ (0 : ℕ) m :=
  InducedCategory.homMk
    { toFun := fun _ => 0
      map_point := rfl }

/-- Any two morphisms out of `⟨0⟩` in Segal's category `Γ` are equal. -/
theorem SegalGamma.hom_zero_ext {m : SegalGamma} (f g : @Quiver.Hom SegalGamma _ (0 : ℕ) m) :
    f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [hj]
  exact f.hom.map_point.trans g.hom.map_point.symm

variable {n : ℕ}

/-- The image in the value `A⟨m⟩` of an object `e` of the value `A⟨0⟩` of a functor `A` out of
Segal's category `Γ`, under the unique morphism from `⟨0⟩` to `⟨m⟩`. -/
abbrev gammaBase (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) : (A.obj m).Obj :=
  objMap (A.map (SegalGamma.unitHom m)) e

/-- The maps of a functor out of `Γ` carry the images of an object of the value at `⟨0⟩` to
each other. -/
theorem objMap_map_gammaBase (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m') :
    objMap (A.map f) (gammaBase A e m) = gammaBase A e m' := by
  have h : SegalGamma.unitHom m ≫ f = SegalGamma.unitHom m' := SegalGamma.hom_zero_ext _ _
  rw [gammaBase, gammaBase, ← h, A.map_comp]
  rfl

/-- A map of functors out of `Γ` carries the images of an object `e` of the value at `⟨0⟩` to
the images of the image of `e`. -/
theorem objMap_app_gammaBase {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : A ⟶ A')
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    objMap (Z.app m) (gammaBase A e m) = gammaBase A' (objMap (Z.app (0 : ℕ)) e) m :=
  congrArg (fun t => objMap t e) (Z.naturality (SegalGamma.unitHom m))

/-- A map of functors out of `Γ` carries the images of an object `e` of the value at `⟨0⟩` to
the images of an object `e'` that is the image of `e`. -/
theorem objMap_app_gammaBase_of_eq {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin n => ⦋0⦌)).app (op ⦋0⦌) e = e') (m : SegalGamma) :
    objMap (Z.app m) (gammaBase A e m) = gammaBase A' e' m :=
  h ▸ objMap_app_gammaBase Z e m

/-- The `k`-fold looping of a functor `A` from Segal's category `Γ` to (n+k)-uple simplicial
spaces at an object `e` of the value `A⟨0⟩`: the functor from `Γ` to n-uple simplicial spaces
whose value at `⟨m⟩` is the `k`-fold iterated looping of `A⟨m⟩` at the image of `e` under the
unique morphism from `⟨0⟩` to `⟨m⟩`, and which sends a morphism of `Γ` to the map induced on
iterated loopings. For a symmetric monoidal `A` these images are the monoidal units, and this is
the looping of `A` at its unit.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
Convention: stated for every functor from `Γ` and every number `k` of loopings, the source's looping being `k = 1` for a symmetric monoidal n-fold Segal space; the object `e` of `A⟨0⟩` whose images are the base objects is an argument, where the source picks one out of the weakly contractible space `A⟨0⟩`. -/
noncomputable def loopGamma (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (e : (A.obj (0 : ℕ)).Obj) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := iteratedLooping k (A.obj m) (gammaBase A e m)
  map f := iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e f)
  map_id m :=
    (iteratedLoopingMap_congr k (A.map_id m) _ rfl).trans (iteratedLoopingMap_id k _ _ rfl)
  map_comp f g :=
    (iteratedLoopingMap_congr k (A.map_comp f g) _
      (by
        rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
        exact (congrArg _ (objMap_map_gammaBase A e f)).trans (objMap_map_gammaBase A e g))).trans
      (iteratedLoopingMap_comp k _ _ _ _ _)

/-- The map of `k`-fold loopings induced by a map `Z` of functors from Segal's category `Γ` to
(n+k)-uple simplicial spaces: the natural transformation from the `k`-fold looping of `A` at an
object `e` of `A⟨0⟩` to the `k`-fold looping of `A'` at an object `e'` of `A'⟨0⟩` that is the
image of `e` under `Z`, whose component at `⟨m⟩` is the map that the component of `Z` at `⟨m⟩`
induces on iterated loopings.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
Convention: the target is looped at the image under `Z` of the base object of the source, the only base object for which a map of `Γ`-objects induces a map of loopings without further choices; that image is named `e'`, with the equality `h` as an argument, on which the map does not depend. -/
noncomputable def loopGammaMap (k : ℕ) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    loopGamma k A e ⟶ loopGamma k A' e' where
  app m := iteratedLoopingMap k (Z.app m) (objMap_app_gammaBase_of_eq Z h m)
  naturality m m' f := by
    have h₁ : objMap (A.map f ≫ Z.app m') (gammaBase A e m) = gammaBase A' e' m' := by
      rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
      exact (congrArg _ (objMap_map_gammaBase A e f)).trans (objMap_app_gammaBase_of_eq Z h m')
    have h₂ : objMap (Z.app m ≫ A'.map f) (gammaBase A e m) = gammaBase A' e' m' := by
      rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
      exact (congrArg _ (objMap_app_gammaBase_of_eq Z h m)).trans (objMap_map_gammaBase A' _ f)
    exact ((iteratedLoopingMap_comp k (A.map f) (Z.app m') _ _ h₁).symm.trans
      (iteratedLoopingMap_congr k (Z.naturality f) h₁ h₂)).trans
      (iteratedLoopingMap_comp k (Z.app m) (A'.map f) _ _ h₂)

end HigherCat
