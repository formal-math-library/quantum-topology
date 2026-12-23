/-
The action of the complex numbers on the 3-morphisms of a symmetric monoidal 3-category that
contains the 3-category of fusion categories.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCat
import Canon.TensorCat.FinBimodEnd
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars among the 3-morphisms

If the fully dualizable part of a symmetric monoidal 3-category `C` contains `Fus`, the
endomorphisms of the identity 2-morphism of the unit object receive the endomorphisms of the
category of vector spaces as a 3-morphism, the complex numbers. By the symmetric monoidal
structure they act on all 3-morphisms of the fully dualizable part of `C`.

## Main definitions

* `HigherFusion.IsUnitMultiple φ η θ`: the 3-morphism `θ` is the product of `η` with the
  endomorphism `φ` of the identity of the identity of the unit.
* `HigherFusion.FusEmbedding.IsUnitScalar E z φ`: an endomorphism of the identity of the identity
  of the unit is the number `z`.
* `HigherFusion.FusEmbedding.IsScalarMultiple E z η θ`: the 3-morphism `θ` is `z` times `η`.
* `HigherFusion.FusEmbedding.IsScalar E z φ`: an endomorphism of any 2-morphism is `z` times its
  identity.
* `HigherFusion.FusEmbedding.PreservesScalarMultiples E G`: a functor out of a category
  of 3-morphisms carries these multiples to those of a linear category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

universe v w

/-- The map of 2-morphisms between two 1-morphisms induced by a map of 3-uple spaces that carries
the ends and the 1-morphisms to given ones. -/
def twoHomMap {X Y : NUpleSimplicialSpace.{0} 3} (g : X ⟶ Y) {a b : X.Obj} {a' b' : Y.Obj}
    (ha : objMap g a = a') (hb : objMap g b = b') {f f' : (X.homSpace a b).Obj}
    {h h' : (Y.homSpace a' b').Obj} (hf : objMap (homSpaceMapOfEq g ha hb) f = h)
    (hf' : objMap (homSpaceMapOfEq g ha hb) f' = h') :
    (X.homSpace a b).homSpace f f' ⟶ (Y.homSpace a' b').homSpace h h' :=
  homSpaceMapOfEq (homSpaceMapOfEq g ha hb) hf hf'

/-- The map of 2-morphisms between two 1-morphisms to those between their images. -/
def twoHomImage {X Y : NUpleSimplicialSpace.{0} 3} (s : X ⟶ Y) {a b : X.Obj}
    (f f' : (X.homSpace a b).Obj) :
    (X.homSpace a b).homSpace f f' ⟶
      (Y.homSpace (objMap s a) (objMap s b)).homSpace (objMap (homSpaceMap s a b) f)
        (objMap (homSpaceMap s a b) f') :=
  twoHomMap s rfl rfl rfl rfl

/-- The maps of 2-morphisms induced by two maps compose. -/
theorem twoHomMap_comp {X Y Z : NUpleSimplicialSpace.{0} 3} (g : X ⟶ Y) (g' : Y ⟶ Z)
    {a b : X.Obj} {a' b' : Y.Obj} {a'' b'' : Z.Obj} (ha : objMap g a = a') (hb : objMap g b = b')
    (ha' : objMap g' a' = a'') (hb' : objMap g' b' = b'') {f f' : (X.homSpace a b).Obj}
    {h h' : (Y.homSpace a' b').Obj} {k k' : (Z.homSpace a'' b'').Obj}
    (hf : objMap (homSpaceMapOfEq g ha hb) f = h) (hf' : objMap (homSpaceMapOfEq g ha hb) f' = h')
    (hk : objMap (homSpaceMapOfEq g' ha' hb') h = k)
    (hk' : objMap (homSpaceMapOfEq g' ha' hb') h' = k') :
    twoHomMap g ha hb hf hf' ≫ twoHomMap g' ha' hb' hk hk' =
      twoHomMap (g ≫ g') (show objMap (g ≫ g') a = a'' by subst ha ha'; rfl)
        (show objMap (g ≫ g') b = b'' by subst hb hb'; rfl)
        (by
          rw [homSpaceMapOfEq_comp g g' ha hb ha' hb']
          subst hf hk
          rfl)
        (by
          rw [homSpaceMapOfEq_comp g g' ha hb ha' hb']
          subst hf' hk'
          rfl) := by
  unfold twoHomMap
  generalize_proofs p₁ p₂ p₃ p₄
  revert p₃ p₄
  rw [homSpaceMapOfEq_comp g g' ha hb ha' hb' p₁ p₂]
  intro p₃ p₄
  exact (homSpaceMapOfEq_comp _ _ hf hf' hk hk' p₃ p₄).symm

/-- A map equal to the identity induces the identity of 2-morphisms. -/
theorem twoHomMap_eq_id {X : NUpleSimplicialSpace.{0} 3} {q : X ⟶ X} (hq : q = 𝟙 X) {a b : X.Obj}
    (ha : objMap q a = a) (hb : objMap q b = b) {f f' : (X.homSpace a b).Obj}
    (hf : objMap (homSpaceMapOfEq q ha hb) f = f)
    (hf' : objMap (homSpaceMapOfEq q ha hb) f' = f') :
    twoHomMap q ha hb hf hf' = 𝟙 _ := by
  subst hq
  unfold twoHomMap
  revert hf hf'
  rw [homSpaceMapOfEq_id]
  exact fun hf hf' => homSpaceMapOfEq_id f f' hf hf'

/-- Equal maps induce the same map of 2-morphisms. -/
theorem twoHomMap_congr {X Y : NUpleSimplicialSpace.{0} 3} {g g' : X ⟶ Y} (hg : g = g')
    {a b : X.Obj} {a' b' : Y.Obj} (ha : objMap g a = a') (hb : objMap g b = b')
    {f f' : (X.homSpace a b).Obj} {h h' : (Y.homSpace a' b').Obj}
    (hf : objMap (homSpaceMapOfEq g ha hb) f = h)
    (hf' : objMap (homSpaceMapOfEq g ha hb) f' = h') :
    twoHomMap g ha hb hf hf' = twoHomMap g' (hg ▸ ha) (hg ▸ hb) (by subst hg; exact hf)
      (by subst hg; exact hf') := by
  subst hg
  rfl

/-- The images of an arrow around a commuting square of maps agree. -/
theorem objMap_homSpaceMap_square {n : ℕ} {X Y Y' Z : NUpleSimplicialSpace.{0} (n + 1)}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Y'} {s : Y' ⟶ Z} (h : p ≫ q = r ≫ s) {a b : X.Obj}
    (f : (X.homSpace a b).Obj) :
    objMap (homSpaceMapOfEq q (congrArg (fun t => objMap t a) h)
        (congrArg (fun t => objMap t b) h)) (objMap (homSpaceMap p a b) f) =
      objMap (homSpaceMap s (objMap r a) (objMap r b)) (objMap (homSpaceMap r a b) f) := by
  have key : ∀ (v v' : X ⟶ Z) (_ : v = v') {c d : Z.Obj} (hx : objMap v a = c) (hy : objMap v b = d)
      (hx' : objMap v' a = c) (hy' : objMap v' b = d),
      objMap (homSpaceMapOfEq v hx hy) f = objMap (homSpaceMapOfEq v' hx' hy') f := by
    intro v v' hv c d hx hy hx' hy'
    subst hv
    rfl
  have h₁ := congrArg (fun t => objMap t f) (homSpaceMapOfEq_comp p q rfl rfl
    (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h)
    (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h))
  have h₂ := congrArg (fun t => objMap t f)
    (homSpaceMapOfEq_comp r s (x := a) (y := b) rfl rfl rfl rfl rfl rfl)
  exact h₁.symm.trans ((key _ _ h _ _ rfl rfl).trans h₂)

/-- Maps of 2-morphisms around a commuting square of maps agree. -/
theorem twoHomMap_square {X Y Y' Z : NUpleSimplicialSpace.{0} 3} {p : X ⟶ Y} {q : Y ⟶ Z}
    {r : X ⟶ Y'} {s : Y' ⟶ Z} (h : p ≫ q = r ≫ s) {a b : X.Obj}
    {f f' : (X.homSpace a b).Obj} :
    twoHomMap p rfl rfl (f := f) (f' := f') rfl rfl ≫
        twoHomMap q (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h)
          (objMap_homSpaceMap_square h f) (objMap_homSpaceMap_square h f') =
      twoHomMap r rfl rfl rfl rfl ≫ twoHomMap s rfl rfl rfl rfl := by
  refine (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).symm)
  exact twoHomMap_congr h _ _ _ _

section ClosedTwo

variable {n : ℕ} {U W Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- The arrows between two objects of `U`, as arrows of `U` with ends in `U` up to paths. -/
def toRelId (U : NUpleSimplicialSpace.{0} (n + 1)) (e e' : U.Obj) :
    U.homSpace e e' ⟶ relHom (𝟙 U) :=
  homSpaceToRelHom (𝟙 U) e e'

/-- The map of arrows induced by `v` followed by keeping the ends in the source is keeping the
ends followed by the map induced by `v`. -/
theorem homSpaceMap_comp_homSpaceToRelHom (v : W ⟶ Y) (e e' : W.Obj) :
    homSpaceMap v e e' ≫ homSpaceToRelHom v e e' = toRelId W e e' ≫ relHomMap (𝟙 W) v rfl := by
  unfold homSpaceMap homSpaceToRelHom toRelId relHomMap
  erw [hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  apply hoPullbackFunctor.map_congr
  · simp
  · ext : 1 <;> simp [curryMap_id]
  · ext : 1 <;> simp

end ClosedTwo

section Closed

variable {U X : NUpleSimplicialSpace.{0} 3}

/-- The map from the arrows of `U` to the arrows of `X` with ends in `U`, ends up to paths. -/
abbrev endsRel (u : U ⟶ X) : relHom (𝟙 U) ⟶ relHom u :=
  relHomMap (𝟙 U) u rfl

/-- The 2-morphisms of `X` whose ends of every dimension lie in `U`, with paths, for a map `u` to
`X`, together with their 3-morphisms. For `U` weakly contractible these are the endomorphisms of
the identity of a base object, with no base chosen. -/
abbrev closedTwo (u : U ⟶ X) : NUpleSimplicialSpace.{0} 1 :=
  relHom (endsRel u)

/-- The 2-morphisms of `U` itself, ends up to paths. -/
abbrev closedTwoZero (U : NUpleSimplicialSpace.{0} 3) : NUpleSimplicialSpace.{0} 1 :=
  relHom (𝟙 (relHom (𝟙 U)))

/-- The 2-morphisms of `U` as closed 2-morphisms of `X`. -/
def closedTwoUnit (u : U ⟶ X) : closedTwoZero U ⟶ closedTwo u :=
  relHomMap (𝟙 _) (endsRel u) rfl

/-- The map of closed 2-morphisms induced by a commuting square. -/
def closedTwoMap {U' X' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U')
    (b : X ⟶ X') (h : u ≫ b = a ≫ u') : closedTwo u ⟶ closedTwo u' :=
  relHomMap (relHomMap a a (by simp)) (relHomMap a b h) (by
    refine (relHomMap_comp (𝟙 U) u rfl a b h).symm.trans ?_
    refine Eq.trans ?_ (relHomMap_comp a a (by simp) (𝟙 U') u' rfl)
    exact relHomMap_congr _ (by simp) h)

variable (u : U ⟶ X) {e e' : U.Obj} (g g' : (U.homSpace e e').Obj)

/-- The 2-morphisms between the images of two 1-morphisms of `U`, as closed 2-morphisms. -/
def toClosedTwo :
    (X.homSpace (objMap u e) (objMap u e')).homSpace (objMap (homSpaceMap u e e') g)
      (objMap (homSpaceMap u e e') g') ⟶ closedTwo u :=
  homSpaceToRelHom (homSpaceMap u e e') g g' ≫
    relHomMap (toRelId U e e') (homSpaceToRelHom u e e') (homSpaceMap_comp_homSpaceToRelHom u e e')

/-- Images of 2-morphisms of `U` are closed 2-morphisms of `U`. -/
theorem twoHomImage_comp_toClosedTwo :
    twoHomImage u g g' ≫ toClosedTwo u g g' =
      (toRelId (U.homSpace e e') g g' ≫ relHomMap (toRelId U e e') (toRelId U e e') (by simp)) ≫
        closedTwoUnit u := by
  change homSpaceMap (homSpaceMap u e e') g g' ≫ homSpaceToRelHom (homSpaceMap u e e') g g' ≫ _ =
    (toRelId _ g g' ≫ _) ≫ _
  rw [← Category.assoc, homSpaceMap_comp_homSpaceToRelHom, Category.assoc, Category.assoc]
  congr 1
  refine (relHomMap_comp _ _ _ _ _ _).symm.trans ?_
  refine Eq.trans ?_ (relHomMap_comp _ _ _ _ _ _)
  exact relHomMap_congr _ (by simp) (homSpaceMap_comp_homSpaceToRelHom u e e')

end Closed

section Factors

variable {U X Y Z : NUpleSimplicialSpace.{0} 3} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ U} {u : U ⟶ Z}
  {g : Y ⟶ X} {a b : X.Obj} {f f' : (X.homSpace a b).Obj}

/-- A retraction of a map takes the image of a cell back to the cell. -/
theorem objMap_retract (h : p ≫ g = 𝟙 X) (c : X.Obj) : objMap g (objMap p c) = c :=
  congrArg (fun t => objMap t c) h

/-- The same for 1-morphisms. -/
theorem objMap_homSpaceMap_retract (h : p ≫ g = 𝟙 X) (k : (X.homSpace a b).Obj) :
    objMap (homSpaceMapOfEq g (objMap_retract h a) (objMap_retract h b))
      (objMap (homSpaceMap p a b) k) = k := by
  have key : ∀ (v : X ⟶ X) (_ : v = 𝟙 X) (ha : objMap v a = a) (hb : objMap v b = b),
      objMap (homSpaceMapOfEq v ha hb) k = k := by
    intro v hv ha hb
    subst hv
    rw [homSpaceMapOfEq_id]
    rfl
  exact (congrArg (fun t => objMap t k) (homSpaceMapOfEq_comp p g rfl rfl (objMap_retract h a)
    (objMap_retract h b) (objMap_retract h a) (objMap_retract h b)).symm).trans (key _ h _ _)

/-- A retraction of a map, on the 2-morphisms between images. -/
def twoHomRetract (h : p ≫ g = 𝟙 X) :
    (Y.homSpace (objMap p a) (objMap p b)).homSpace (objMap (homSpaceMap p a b) f)
      (objMap (homSpaceMap p a b) f') ⟶ (X.homSpace a b).homSpace f f' :=
  twoHomMap g (objMap_retract h a) (objMap_retract h b) (objMap_homSpaceMap_retract h f)
    (objMap_homSpaceMap_retract h f')

/-- The retraction of the map is the identity. -/
theorem twoHomImage_comp_twoHomRetract (h : p ≫ g = 𝟙 X) :
    twoHomImage p f f' ≫ twoHomRetract h = 𝟙 _ :=
  (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (twoHomMap_eq_id h _ _ _ _)

/-- An image has its origin as image under a retraction. -/
theorem twoHomRetract_obj (h : p ≫ g = 𝟙 X) (c : hoCat ((X.homSpace a b).homSpace f f')) :
    (hoCat.map (twoHomRetract h)).obj ((hoCat.map (twoHomImage p f f')).obj c) = c :=
  congrArg hoCat.mk (congrArg (fun t => objMap t c.as) (twoHomImage_comp_twoHomRetract h))

/-- For a commuting square, the cells of `Y` between images from `X` give cells of `Z` whose ends
come from `U`, kept up to paths inside `U`. -/
def sideFactor (h : p ≫ q = r ≫ u) :
    (Y.homSpace (objMap p a) (objMap p b)).homSpace (objMap (homSpaceMap p a b) f)
      (objMap (homSpaceMap p a b) f') ⟶ closedTwo u :=
  twoHomMap q (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h)
      (objMap_homSpaceMap_square h f) (objMap_homSpaceMap_square h f') ≫
    toClosedTwo u (objMap (homSpaceMap r a b) f) (objMap (homSpaceMap r a b) f')

/-- The image in `U` of a 2-morphism, its ends up to paths. -/
def zeroFactor (r : X ⟶ U) (f f' : (X.homSpace a b).Obj) :
    (X.homSpace a b).homSpace f f' ⟶ closedTwoZero U :=
  twoHomImage r f f' ≫ toRelId _ _ _ ≫ relHomMap (toRelId U _ _) (toRelId U _ _) (by simp)

/-- The factor of an image comes from `U`. -/
theorem twoHomImage_comp_sideFactor (h : p ≫ q = r ≫ u) :
    twoHomImage p f f' ≫ sideFactor h = zeroFactor r f f' ≫ closedTwoUnit u := by
  have h₁ := twoHomMap_square h (f := f) (f' := f')
  have h₂ := twoHomImage_comp_toClosedTwo u (objMap (homSpaceMap r a b) f)
    (objMap (homSpaceMap r a b) f')
  unfold sideFactor zeroFactor twoHomImage at *
  generalize toClosedTwo u (objMap (homSpaceMap r a b) f)
    (objMap (homSpaceMap r a b) f') = T at h₂ ⊢
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) h₁)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (twoHomMap r rfl rfl rfl rfl ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

/-- The factor of the image of an object comes from `U`. -/
theorem sideFactor_obj (h : p ≫ q = r ≫ u) (c : hoCat ((X.homSpace a b).homSpace f f')) :
    (hoCat.map (sideFactor h)).obj ((hoCat.map (twoHomImage p f f')).obj c) =
      (hoCat.map (closedTwoUnit u)).obj ((hoCat.map (zeroFactor r f f')).obj c) :=
  Functor.congr_obj ((hoCat.map_comp (twoHomImage p f f') (sideFactor h)).symm.trans
    ((congrArg hoCat.map (twoHomImage_comp_sideFactor h)).trans (hoCat.map_comp _ _))) c

end Factors

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of `Γ` onto the second element. -/
def inclSecond : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![2]

/-- The inclusion of the second element followed by the second Segal morphism is the identity. -/
theorem inclSecond_comp_segalMorphism_one :
    inclSecond ≫ SegalGamma.segalMorphism 2 1 = 𝟙 _ :=
  SegalGamma.hom_ext (by decide)

/-- The inclusion of the second element followed by the fold is the identity. -/
theorem inclSecond_comp_foldMorphism : inclSecond ≫ foldMorphism = 𝟙 _ :=
  SegalGamma.hom_ext (by decide)

/-- The inclusion of the second element followed by the first Segal morphism factors through
`⟨0⟩`. -/
theorem inclSecond_comp_segalMorphism_zero :
    inclSecond ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ) :=
  SegalGamma.hom_ext (by decide)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The morphism `⟨1⟩ ⟶ ⟨0⟩` of `Γ`. -/
def toZeroHom : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
  SegalGamma.ofFun (m' := 0) ![0]

/-- Forgetting the second element of a cell over it gives the unit cell under it. -/
theorem map_inclSecond_comp_segalMorphism_zero :
    C.map inclSecond ≫ C.map (SegalGamma.segalMorphism 2 0) =
      C.map toZeroHom ≫ C.map (SegalGamma.unitHom (1 : ℕ)) :=
  (C.map_comp _ _).symm.trans
    ((congrArg C.map inclSecond_comp_segalMorphism_zero).trans (C.map_comp _ _))

/-- A morphism of `Γ` out of `⟨2⟩` fixing the second element gives a retraction of the inclusion. -/
theorem map_inclSecond_comp {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
    (hg : inclSecond ≫ g = 𝟙 _) : C.map inclSecond ≫ C.map g = 𝟙 _ :=
  (C.map_comp inclSecond g).symm.trans ((congrArg C.map hg).trans (C.map_id _))

variable {C} {x y : (C.obj (1 : ℕ)).Obj} {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- The 3-morphism `θ` is the monoidal product of the endomorphism `φ` of the identity of the
identity of the unit with `η`: a morphism over `⟨2⟩` between the 2-morphisms over the second
element has second Segal image `η` and fold `θ`, and its first Segal image is `φ`, up to
conjugation, followed by a morphism from `⟨0⟩`.

Convention: tensor with `φ` in Example 3.8's span at `⟨2⟩`, a relation: ends of `η`, `θ` fixed, of `φ` up to paths in `C⟨0⟩`; that factor up to conjugation and maps from `C⟨0⟩`, which in a symmetric monoidal 3-fold Segal space are unique, its loops commuting, so `θ = φ ⊗ η`; elsewhere a default.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def IsUnitMultiple {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η θ : g ⟶ h) : Prop :=
  ∃ t : (hoCat.map (twoHomImage (C.map inclSecond) f f')).obj g ⟶
      (hoCat.map (twoHomImage (C.map inclSecond) f f')).obj h,
    (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one))).map t =
        eqToHom (twoHomRetract_obj _ g) ≫ η ≫ eqToHom (twoHomRetract_obj _ h).symm ∧
      (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_foldMorphism))).map t =
        eqToHom (twoHomRetract_obj _ g) ≫ θ ≫ eqToHom (twoHomRetract_obj _ h).symm ∧
      ∃ (ρ : (hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g ⟶
          (hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj h)
        (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj
          ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g) ≅ a),
        (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).map t =
          eqToHom (sideFactor_obj _ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫
            (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).map ρ ≫
              eqToHom (sideFactor_obj _ h).symm

/-- The label of the scalar `z`: `z` times the identity transformation of the identity functor of
the regular bimodule category of vector spaces. -/
def scalarLabel (z : ℂ) : 𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)) ⟶
    𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)) :=
  z • 𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)))

/-- In a presentation of the 3-category of finite tensor categories, the 3-morphism that the scalar
`z` labels: `z` times the identity transformation of the identity functor of the regular bimodule
category of vector spaces, as an endomorphism of that 2-morphism, its ends kept fixed.

See more: freed-teleman-gapped-boundary-3d p.5
See more: dsps-dualizable-tensor-categories p.42
Convention: the unit 2-morphism is taken in the form of its label, the identity functor of `Vect`, with ends fixed: with free ends every invertible scalar would be identified with 1. -/
def vectScalar {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A) (z : ℂ) :
    End (hoCat.mk (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ))))) :=
  hoCat.homMk (P.three (scalarLabel z))

section Through

variable {M A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : M ⟶ A) (β : M ⟶ D)
  {x y : (A.obj (1 : ℕ)).Obj} {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} (v : ℂ → (g ⟶ g)) (z : ℂ)
  {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)

/-- An endomorphism `φ` of the identity of the identity of the unit of `D` is the scalar `z`, read
through maps `α` and `β` out of a model `M` and cells `v` of `A` named by scalars: it is conjugate
to the image under `β` of an endomorphism whose image under `α` multiplies `v 1` to `v z`. -/
def IsScalarThrough : Prop :=
  ∃ (m : hoCat (closedTwo (M.map (SegalGamma.unitHom (1 : ℕ))))) (ψ : m ⟶ m),
    IsUnitMultiple ((hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ))
      (α.naturality _))).map ψ) (v 1) (v z) ∧
    ∃ i, φ = Iso.hom i ≫
      (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) (β.naturality _))).map ψ ≫
        Iso.inv i

end Through

/-- The morphism `θ` is the product of `η` with some endomorphism of the unit in the class `S`. -/
def IsMultipleBy {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (S : ∀ {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {x y : (D.obj (1 : ℕ)).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η θ : g ⟶ h) : Prop :=
  ∃ (a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))) (φ : a ⟶ a),
    S φ ∧ IsUnitMultiple φ η θ

/-- The endomorphism `φ` is the product of the identity of its 2-morphism with some endomorphism of
the unit in the class `S`. -/
def IsScalarBy {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (S : ∀ {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {x y : (D.obj (1 : ℕ)).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f')} (φ : g ⟶ g) : Prop :=
  IsMultipleBy S (𝟙 g) φ

/-- The functor `G` is linear for the relation `R` of being a multiple by a number: it carries
related morphisms to multiples. -/
def IsLinearFor {A : Type*} [Category A] {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] (R : ℂ → ∀ {g h : A}, (g ⟶ h) → (g ⟶ h) → Prop) (G : A ⥤ B) : Prop :=
  ∀ (z : ℂ) {g h : A} (η θ : g ⟶ h), R z η θ → G.map θ = z • G.map η

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The scalar `z` at the unit: the endomorphism `φ` is the number `z` among the endomorphisms of
the identity of the identity of the unit object, which are complex numbers as `Fus` is full in the
fully dualizable part. These are the scalars that act on all 3-morphisms; the scalars at an
arbitrary 2-morphism are `IsScalar`.

Convention: the ends of `φ` are up to paths over `⟨0⟩`; as hom sets are not linear, `φ` is, up to conjugation, the image of a `ψ` of `Fus` whose product with the identity of `id_Vect` is `z` times it.

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.8 -/
def IsUnitScalar (z : ℂ) {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))}
    (φ : a ⟶ a) : Prop :=
  IsScalarThrough (E.embedding.toBase ≫ fusGamma.ι E.pres) E.embedding.incl
    (vectScalar E.pres) z φ

variable {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}

/-- In the fully dualizable part, among the 3-morphisms between 2-morphisms from `f` to `f'`, the
morphism `θ` is `z` times `η`: it is the product of `η` with the image of the scalar `z` among
the endomorphisms of the unit.

Convention: in `z η θ` the first 3-morphism is the one multiplied, `θ = z · η`; the product is read through the span of the symmetric monoidal structure with all ends fixed, those of the unit factor up to paths inside the value at `⟨0⟩`; it is taken as a relation.

See more: freed-teleman-gapped-boundary-3d p.8
See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def IsScalarMultiple (z : ℂ)
    {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η θ : g ⟶ h) : Prop :=
  IsMultipleBy (fun {_} φ => E.IsUnitScalar z φ) η θ

/-- The endomorphism `φ` of a 2-morphism `g` of the fully dualizable part is the scalar `z`: it is
`z` times the identity of `g`, for the action of the complex numbers among the endomorphisms of
the identity of the identity of the unit.

Convention: `g` is any 2-morphism, with fixed ends; as the 3-morphisms between 2-morphisms carry no sum of their own, `z · id` is the product of the identity of `g` with the number `z` at the unit.

See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.5 -/
def IsScalar (z : ℂ) {g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    (φ : g ⟶ g) : Prop :=
  IsScalarBy (fun {_} ψ => E.IsUnitScalar z ψ) φ

/-- A functor out of the category of 2-morphisms between `f` and `f'` and their 3-morphisms into a
complex linear category preserves scalar multiples: where `θ` is `z` times `η`, its value at `θ` is
`z` times its value at `η`.

See more: freed-teleman-gapped-boundary-3d p.8
Convention: the complex structure on 3-morphisms is that of the scalars of `Fus`, a relation `z η θ` meaning `θ = z · η`; only multiples are compared, as the 3-morphisms carry no sum of their own (for equivalences onto categories with biproducts sums are then preserved too). -/
def PreservesScalarMultiples {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj} {B : Type w}
    [Category.{v} B] [Preadditive B] [Linear ℂ B]
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) : Prop :=
  IsLinearFor (fun z {_ _} η θ => E.IsScalarMultiple z η θ) G

end FusEmbedding

end HigherFusion
