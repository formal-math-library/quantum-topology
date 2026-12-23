import Canon.HigherCat.CompositionFunctor
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.HigherFusion.Condensation.Proofs.Calculus.Action

/-!
# Maps out of products on spaces of arrows and of composition witnesses

A map `a : A ⊗ B ⟶ C` of (n+1)-uple simplicial spaces gives maps out of the products of the
spaces of arrows of `A` and `B`, and of their spaces of composition witnesses, compatible with
the three edges of a witness and natural in the map. Evaluated at an identity arrow, the map on
arrows is the map induced by the evaluation of `a` at an object.

## Main definitions

* `HigherFusion.Condensation.homAct`, `HigherFusion.Condensation.compAct`

## Main results

* `HigherFusion.Condensation.homSpaceMapOfEq_actionAt`
* `HigherFusion.Condensation.compAct_comp_compFirst`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {A B B' C C' X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The object of a product with the two given components. -/
def objPair (x : A.Obj) (p : B.Obj) : (A ⊗ B).Obj :=
  (x, p)

/-- A product of two maps carries pairs of objects to pairs of objects. -/
theorem objMap_whiskerLeft_objPair (φ : B ⟶ B') (x : A.Obj) (p : B.Obj) :
    objMap (A ◁ φ) (objPair x p) = objPair x (objMap φ p) :=
  rfl

/-- The space of arrows of a product is the product of the spaces of arrows. -/
noncomputable def homPairIso (x y : A.Obj) (p q : B.Obj) :
    (A ⊗ B).homSpace (objPair x p) (objPair y q) ≅ A.homSpace x y ⊗ B.homSpace p q :=
  have : ∀ K, IsIso ((lift (homSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q)
      (x' := x) (y' := y) rfl rfl)
      (homSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (x' := p) (y' := q)
        rfl rfl)).app K) := fun K =>
    isIso_lift_homSpaceMap_app (fst A B) (snd A B) (isIso_lift_fst_snd_app A B) _ _ K
  have := NatIso.isIso_of_isIso_app (lift (homSpaceMapOfEq (fst A B) (x := objPair x p)
      (y := objPair y q) (x' := x) (y' := y) rfl rfl)
      (homSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (x' := p) (y' := q)
        rfl rfl))
  asIso (lift (homSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q) (x' := x)
      (y' := y) rfl rfl)
    (homSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (x' := p) (y' := q)
      rfl rfl))

/-- The map induced on spaces of composition witnesses, with the images of the objects given
names. -/
noncomputable def compSpaceMapOfEq (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z') :
    X.compSpace x y z ⟶ Y.compSpace x' y' z' :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋2⦌)) (𝟙 _)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)))
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      subst hx hy hz
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1 <;> simp [objPoint_comp_curryMap])

/-- The first arrow of the image of a witness is the image of its first arrow. -/
theorem compSpaceMapOfEq_comp_compFirst (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z') :
    compSpaceMapOfEq f hx hy hz ≫ Y.compFirst x' y' z' =
      X.compFirst x y z ≫ homSpaceMapOfEq f hx hy := by
  subst hx hy hz
  exact compSpaceMap_comp_compFirst f x y z

/-- The second arrow of the image of a witness is the image of its second arrow. -/
theorem compSpaceMapOfEq_comp_compSecond (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z') :
    compSpaceMapOfEq f hx hy hz ≫ Y.compSecond x' y' z' =
      X.compSecond x y z ≫ homSpaceMapOfEq f hy hz := by
  subst hx hy hz
  exact compSpaceMap_comp_compSecond f x y z

/-- The composite arrow of the image of a witness is the image of its composite arrow. -/
theorem compSpaceMapOfEq_comp_compComposite (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z') :
    compSpaceMapOfEq f hx hy hz ≫ Y.compComposite x' y' z' =
      X.compComposite x y z ≫ homSpaceMapOfEq f hx hz := by
  subst hx hy hz
  exact compSpaceMap_comp_compComposite f x y z

/-- The map induced on spaces of composition witnesses by a composite is the composite of the
induced maps. -/
theorem compSpaceMapOfEq_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x y z : X.Obj} {x' y' z' : Y.Obj}
    {x'' y'' z'' : Z.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (hz : objMap f z = z')
    (kx : objMap g x' = x'') (ky : objMap g y' = y'') (kz : objMap g z' = z'')
    (lx : objMap (f ≫ g) x = x'') (ly : objMap (f ≫ g) y = y'') (lz : objMap (f ≫ g) z = z'') :
    compSpaceMapOfEq (f ≫ g) lx ly lz =
      compSpaceMapOfEq f hx hy hz ≫ compSpaceMapOfEq g kx ky kz := by
  subst hx hy hz kx ky kz
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · exact (Category.comp_id _).symm
  · rw [curryMap_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext : 1 <;> simp

/-- The space of composition witnesses of a product is the product of those of its factors. -/
noncomputable def compPairIso (x y z : A.Obj) (p q r : B.Obj) :
    (A ⊗ B).compSpace (objPair x p) (objPair y q) (objPair z r) ≅
      A.compSpace x y z ⊗ B.compSpace p q r :=
  have : ∀ K, IsIso ((lift
      (compSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := x) (y' := y) (z' := z) rfl rfl rfl)
      (compSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := p) (y' := q) (z' := r) rfl rfl rfl)).app K) := fun K =>
    isIso_lift_compSpaceMap_app (fst A B) (snd A B) (isIso_lift_fst_snd_app A B) _ _ _ K
  have := NatIso.isIso_of_isIso_app (lift
      (compSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := x) (y' := y) (z' := z) rfl rfl rfl)
      (compSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := p) (y' := q) (z' := r) rfl rfl rfl))
  asIso (lift
      (compSpaceMapOfEq (fst A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := x) (y' := y) (z' := z) rfl rfl rfl)
      (compSpaceMapOfEq (snd A B) (x := objPair x p) (y := objPair y q) (z := objPair z r)
        (x' := p) (y' := q) (z' := r) rfl rfl rfl))

/-- A map out of a product, on spaces of arrows. -/
noncomputable def homAct (a : A ⊗ B ⟶ C) {x y : A.Obj} {p q : B.Obj} {s t : C.Obj}
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t) :
    A.homSpace x y ⊗ B.homSpace p q ⟶ C.homSpace s t :=
  (homPairIso x y p q).inv ≫ homSpaceMapOfEq a hs ht

/-- A map out of a product, on spaces of composition witnesses. -/
noncomputable def compAct (a : A ⊗ B ⟶ C) {x y z : A.Obj} {p q r : B.Obj} {s t v : C.Obj}
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hv : objMap a (objPair z r) = v) :
    A.compSpace x y z ⊗ B.compSpace p q r ⟶ C.compSpace s t v :=
  (compPairIso x y z p q r).inv ≫ compSpaceMapOfEq a hs ht hv

/-- The first arrow of the image of a pair of witnesses is the image of the first arrows. -/
theorem compAct_comp_compFirst (a : A ⊗ B ⟶ C) {x y z : A.Obj} {p q r : B.Obj} {s t v : C.Obj}
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hv : objMap a (objPair z r) = v) :
    compAct a hs ht hv ≫ C.compFirst s t v =
      (A.compFirst x y z ⊗ₘ B.compFirst p q r) ≫ homAct a hs ht := by
  have e : (A ⊗ B).compFirst (objPair x p) (objPair y q) (objPair z r) ≫
      (homPairIso x y p q).hom =
      (compPairIso x y z p q r).hom ≫ (A.compFirst x y z ⊗ₘ B.compFirst p q r) := by
    simp only [homPairIso, compPairIso, asIso_hom, comp_lift, lift_map]
    congr 1
    · exact (compSpaceMapOfEq_comp_compFirst (fst A B) _ _ _).symm
    · exact (compSpaceMapOfEq_comp_compFirst (snd A B) _ _ _).symm
  rw [compAct, homAct, Category.assoc, compSpaceMapOfEq_comp_compFirst, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]

/-- The second arrow of the image of a pair of witnesses is the image of the second arrows. -/
theorem compAct_comp_compSecond (a : A ⊗ B ⟶ C) {x y z : A.Obj} {p q r : B.Obj} {s t v : C.Obj}
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hv : objMap a (objPair z r) = v) :
    compAct a hs ht hv ≫ C.compSecond s t v =
      (A.compSecond x y z ⊗ₘ B.compSecond p q r) ≫ homAct a ht hv := by
  have e : (A ⊗ B).compSecond (objPair x p) (objPair y q) (objPair z r) ≫
      (homPairIso y z q r).hom =
      (compPairIso x y z p q r).hom ≫ (A.compSecond x y z ⊗ₘ B.compSecond p q r) := by
    simp only [homPairIso, compPairIso, asIso_hom, comp_lift, lift_map]
    congr 1
    · exact (compSpaceMapOfEq_comp_compSecond (fst A B) _ _ _).symm
    · exact (compSpaceMapOfEq_comp_compSecond (snd A B) _ _ _).symm
  rw [compAct, homAct, Category.assoc, compSpaceMapOfEq_comp_compSecond, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]

/-- The composite arrow of the image of a pair of witnesses is the image of the composites. -/
theorem compAct_comp_compComposite (a : A ⊗ B ⟶ C) {x y z : A.Obj} {p q r : B.Obj}
    {s t v : C.Obj} (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hv : objMap a (objPair z r) = v) :
    compAct a hs ht hv ≫ C.compComposite s t v =
      (A.compComposite x y z ⊗ₘ B.compComposite p q r) ≫ homAct a hs hv := by
  have e : (A ⊗ B).compComposite (objPair x p) (objPair y q) (objPair z r) ≫
      (homPairIso x z p r).hom =
      (compPairIso x y z p q r).hom ≫ (A.compComposite x y z ⊗ₘ B.compComposite p q r) := by
    simp only [homPairIso, compPairIso, asIso_hom, comp_lift, lift_map]
    congr 1
    · exact (compSpaceMapOfEq_comp_compComposite (fst A B) _ _ _).symm
    · exact (compSpaceMapOfEq_comp_compComposite (snd A B) _ _ _).symm
  rw [compAct, homAct, Category.assoc, compSpaceMapOfEq_comp_compComposite, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]

section Square

variable {φ : B ⟶ B'} {φ₂ : C ⟶ C'} {a : A ⊗ B ⟶ C} {a' : A ⊗ B' ⟶ C'}
  {x y z : A.Obj} {p q r : B.Obj} {p' q' r' : B'.Obj} {s t v : C.Obj} {s' t' v' : C'.Obj}

/-- The maps on spaces of arrows of the two rows of a square of maps out of products form a
square. -/
theorem homAct_square (w : a ≫ φ₂ = (A ◁ φ) ≫ a') (hp : objMap φ p = p') (hq : objMap φ q = q')
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hs₂ : objMap φ₂ s = s') (ht₂ : objMap φ₂ t = t')
    (hs' : objMap a' (objPair x p') = s') (ht' : objMap a' (objPair y q') = t') :
    homAct a hs ht ≫ homSpaceMapOfEq φ₂ hs₂ ht₂ =
      (A.homSpace x y ◁ homSpaceMapOfEq φ hp hq) ≫ homAct a' hs' ht' := by
  subst hp hq
  have e : homSpaceMapOfEq (A ◁ φ) (objMap_whiskerLeft_objPair φ x p)
        (objMap_whiskerLeft_objPair φ y q) ≫ (homPairIso x y (objMap φ p) (objMap φ q)).hom =
      (homPairIso x y p q).hom ≫ (A.homSpace x y ◁ homSpaceMapOfEq φ rfl rfl) := by
    simp only [homPairIso, asIso_hom, comp_lift, lift_whiskerLeft]
    congr 1
    · exact ((homSpaceMapOfEq_comp (A ◁ φ) (fst A B') _ _ rfl rfl rfl rfl).symm.trans
        (homSpaceMapOfEq_congr (whiskerLeft_fst A φ) _ _ rfl rfl))
    · exact ((homSpaceMapOfEq_comp (A ◁ φ) (snd A B') _ _ rfl rfl rfl rfl).symm.trans
        (homSpaceMapOfEq_congr (whiskerLeft_snd A φ) rfl rfl rfl rfl)).trans
          (homSpaceMapOfEq_comp (snd A B) φ rfl rfl rfl rfl rfl rfl)
  rw [homAct, homAct, Category.assoc, homSpaceMapOfEq_square w hs ht
    (objMap_whiskerLeft_objPair φ x p) (objMap_whiskerLeft_objPair φ y q) hs₂ ht₂ hs' ht',
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]

/-- The maps on spaces of composition witnesses of the two rows of a square of maps out of
products form a square. -/
theorem compAct_square (w : a ≫ φ₂ = (A ◁ φ) ≫ a') (hp : objMap φ p = p') (hq : objMap φ q = q')
    (hr : objMap φ r = r') (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair y q) = t)
    (hv : objMap a (objPair z r) = v) (hs₂ : objMap φ₂ s = s') (ht₂ : objMap φ₂ t = t')
    (hv₂ : objMap φ₂ v = v') (hs' : objMap a' (objPair x p') = s')
    (ht' : objMap a' (objPair y q') = t') (hv' : objMap a' (objPair z r') = v') :
    compAct a hs ht hv ≫ compSpaceMapOfEq φ₂ hs₂ ht₂ hv₂ =
      (A.compSpace x y z ◁ compSpaceMapOfEq φ hp hq hr) ≫ compAct a' hs' ht' hv' := by
  subst hp hq hr
  have congr' : ∀ {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f g : X ⟶ Y} (_ : f = g)
      {i j k : X.Obj} {i' j' k' : Y.Obj} (hi : objMap f i = i') (hj : objMap f j = j')
      (hk : objMap f k = k') (gi : objMap g i = i') (gj : objMap g j = j')
      (gk : objMap g k = k'), compSpaceMapOfEq f hi hj hk = compSpaceMapOfEq g gi gj gk := by
    intro X Y f g e i j k i' j' k' _ _ _ _ _ _
    subst e
    rfl
  have e : compSpaceMapOfEq (A ◁ φ) (objMap_whiskerLeft_objPair φ x p)
        (objMap_whiskerLeft_objPair φ y q) (objMap_whiskerLeft_objPair φ z r) ≫
        (compPairIso x y z (objMap φ p) (objMap φ q) (objMap φ r)).hom =
      (compPairIso x y z p q r).hom ≫ (A.compSpace x y z ◁ compSpaceMapOfEq φ rfl rfl rfl) := by
    simp only [compPairIso, asIso_hom, comp_lift, lift_whiskerLeft]
    congr 1
    · exact ((compSpaceMapOfEq_comp (A ◁ φ) (fst A B') _ _ _ rfl rfl rfl rfl rfl rfl).symm.trans
        (congr' (whiskerLeft_fst A φ) _ _ _ rfl rfl rfl))
    · exact ((compSpaceMapOfEq_comp (A ◁ φ) (snd A B') _ _ _ rfl rfl rfl rfl rfl rfl).symm.trans
        (congr' (whiskerLeft_snd A φ) rfl rfl rfl rfl rfl rfl)).trans
          (compSpaceMapOfEq_comp (snd A B) φ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have l : objMap (a ≫ φ₂) (objPair x p) = s' := (congrArg (objMap φ₂) hs).trans hs₂
  have m : objMap (a ≫ φ₂) (objPair y q) = t' := (congrArg (objMap φ₂) ht).trans ht₂
  have o : objMap (a ≫ φ₂) (objPair z r) = v' := (congrArg (objMap φ₂) hv).trans hv₂
  rw [compAct, compAct, Category.assoc,
    ← compSpaceMapOfEq_comp a φ₂ hs ht hv hs₂ ht₂ hv₂ l m o,
    congr' w l m o hs' ht' hv',
    compSpaceMapOfEq_comp (A ◁ φ) a' (objMap_whiskerLeft_objPair φ x p)
      (objMap_whiskerLeft_objPair φ y q) (objMap_whiskerLeft_objPair φ z r) hs' ht' hv' hs' ht'
      hv', ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]

end Square

/-- A map out of an n-uple simplicial space with terminal levels is constant. -/
theorem eq_toObj_of_isTerminal {m : ℕ} {T S : NUpleSimplicialSpace.{u} m}
    (hT : ∀ K, Nonempty (IsTerminal (T.obj K))) (g : T ⟶ S) (τ : T.Obj) :
    g = toObj T (objMap g τ) := by
  ext K : 2
  have hc : 𝟙 (T.obj K) = SSet.const ((T.map (toZero K.unop).op).app (op ⦋0⦌) τ) :=
    (hT K).some.hom_ext _ _
  rw [← Category.id_comp (g.app K), hc, SSet.const_comp]
  refine congrArg SSet.const ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) τ) (g.naturality (toZero K.unop).op)

/-- A constant map induces on spaces of arrows the constant map at the identity arrow. -/
theorem homSpaceMapOfEq_toObj {x : A.Obj} {p q : B.Obj} (hp : objMap (toObj B x) p = x)
    (hq : objMap (toObj B x) q = x) :
    homSpaceMapOfEq (toObj B x) hp hq = toObj (B.homSpace p q) (A.idHom x) := by
  let T : NUpleSimplicialSpace.{u} (n + 1) := (Functor.const _).obj Δ[0]
  have hT : ∀ K, Nonempty (IsTerminal (T.obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  obtain ⟨τ⟩ := nonempty_obj_of_isTerminal T hT
  have hu : ∀ b : B.Obj, objMap (toObj B τ) b = τ := objMap_toObj τ
  have e : toObj B τ ≫ toObj T x = toObj B x := comp_toObj _ _
  have hx : objMap (toObj T x) τ = x := objMap_toObj x τ
  refine (homSpaceMapOfEq_congr e ((congrArg (objMap (toObj T x)) (hu p)).trans hx)
      ((congrArg (objMap (toObj T x)) (hu q)).trans hx) hp hq).symm.trans
    ((homSpaceMapOfEq_comp (toObj B τ) (toObj T x) (hu p) (hu q) hx hx _ _).trans ?_)
  rw [eq_toObj_of_isTerminal (nonempty_isTerminal_homSpace_obj T hT τ τ)
      (homSpaceMapOfEq (toObj T x) hx hx) (T.idHom τ),
    objMap_homSpaceMapOfEq_idHom, comp_toObj]

/-- The evaluation at an object, on spaces of arrows, is the evaluation at its identity arrow. -/
theorem homSpaceMapOfEq_actionAt (a : A ⊗ B ⟶ C) {x : A.Obj} {p q : B.Obj} {s t : C.Obj}
    (hs : objMap a (objPair x p) = s) (ht : objMap a (objPair x q) = t)
    (hs' : objMap (actionAt a x) p = s) (ht' : objMap (actionAt a x) q = t) :
    homSpaceMapOfEq (actionAt a x) hs' ht' = actionAt (homAct a hs ht) (A.idHom x) := by
  have h₁ : ∀ b : B.Obj, objMap (lift (toObj B x) (𝟙 B)) b = objPair x b := fun b =>
    congrArg (fun c => objPair c b) (objMap_toObj x b)
  refine (homSpaceMapOfEq_comp (lift (toObj B x) (𝟙 B)) a (h₁ p) (h₁ q) hs ht hs' ht').trans
    (Eq.trans ?_ (Category.assoc _ _ _))
  congr 1
  rw [Iso.eq_comp_inv, homPairIso, asIso_hom, comp_lift]
  congr 1
  · rw [← homSpaceMapOfEq_toObj (objMap_toObj x p) (objMap_toObj x q)]
    exact (homSpaceMapOfEq_comp (lift (toObj B x) (𝟙 B)) (fst A B) (h₁ p) (h₁ q) rfl rfl
      (objMap_toObj x p) (objMap_toObj x q)).symm.trans
        (homSpaceMapOfEq_congr (lift_fst _ _) _ _ _ _)
  · exact ((homSpaceMapOfEq_comp (lift (toObj B x) (𝟙 B)) (snd A B) (h₁ p) (h₁ q) rfl rfl
      rfl rfl).symm.trans (homSpaceMapOfEq_congr (lift_snd _ _) _ _ rfl rfl)).trans
        (homSpaceMapOfEq_id p q rfl rfl)

end HigherFusion.Condensation
