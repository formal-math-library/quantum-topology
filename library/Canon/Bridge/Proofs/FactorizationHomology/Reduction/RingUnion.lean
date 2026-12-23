/-
The image in the ring of a union of two pieces, as a product of rings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingLayers

/-!
# Unions carried to the ring

A pair of objects glued to a union and carried to the ring by a morphism which on the pair is a
morphism of pairs of rings followed by their gluing is the product of the two objects carried, and
this follows paths of the morphisms.

* `Elements.pathCompare_carry`: moving a carried object is the comparison along the path.
* `RingLayers.UnionPiece`: a pair glued to a union; `UnionPiece.productIso`, `product_move`.
-/

universe w vC uC

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}

namespace Elements

/-- Moving a carried object is the comparison along the path. -/
theorem pathCompare_carry {X Y : {D : C // P D}} {f f' : X.1 ⟶ Y.1} (γ : Path f f')
    (x : F.obj X) : (pathCompare (carry f x) (carry f' x) γ).hom =
      ((F.map X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ)).app x := by
  simp only [pathCompare, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Iso.app_hom,
    Functor.mapIso_hom]
  refine (IsIso.inv_comp_eq _).2 ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A carried object moved is the second carried object. -/
theorem move_carry {X Y : {D : C // P D}} {f f' : X.1 ⟶ Y.1} (γ : Path f f') (x : F.obj X) :
    move (carry f x) γ ≫ lift (((F.map X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩)
      (Path.Homotopic.Quotient.mk γ)).app x) = carry f' x := by
  rw [← pathCompare_carry]
  exact move_comp_lift_pathCompare (n := carry f x) (n' := carry f' x) γ

end Elements

namespace RingLayers

variable {G : RingOverlap F} (L : RingLayers G) {U V : {D : C // P D}}

/-- A pair glued to a union. -/
structure UnionPiece where
  /-- The pair. -/
  both : {D : C // P D}
  /-- It stands for pairs. -/
  pairing : F.Pairing U V both
  /-- The union. -/
  union : {D : C // P D}
  /-- The pair glued. -/
  join : both.1 ⟶ union.1

namespace UnionPiece

variable (S : UnionPiece (F := F) (U := U) (V := V))

/-- The object of the union. -/
abbrev value (x : F.obj U) (y : F.obj V) : F.obj S.union :=
  ((S.pairing.along S.join).obj x).obj y

variable {u : U.1 ⟶ G.ring.1} {v : V.1 ⟶ G.ring.1} (pm : S.both.1 ⟶ L.rings.1)
  (h₁ : pm ≫ L.pairRings.fst = S.pairing.fst ≫ u) (h₂ : pm ≫ L.pairRings.snd = S.pairing.snd ≫ v)
  (e : S.union.1 ⟶ G.ring.1) (x : F.obj U) (y : F.obj V)

/-- The pair carried to the pair of rings. -/
abbrev toPairRings : S.pairing.pt x y ⟶ L.pairRings.pt ((F.app u).obj x) ((F.app v).obj y) :=
  L.pairRings.toPair _ _ (S.pairing.proj₁ x y ≫ carry u x) (S.pairing.proj₂ x y ≫ carry v y)
    pm h₁ h₂

/-- The pair carried to the product of the rings. -/
abbrev toProduct : S.pairing.pt x y ⟶
    ⟨G.ring, (L.mul.obj ((F.app u).obj x)).obj ((F.app v).obj y)⟩ :=
  toPairRings L S pm h₁ h₂ x y ≫ L.pairRings.toAlong _ _ L.glueRings

/-- The pair carried through the union. -/
abbrev toUnion : S.pairing.pt x y ⟶ ⟨G.ring, (F.app e).obj (S.value x y)⟩ :=
  S.pairing.toAlong x y S.join ≫ carry e (S.value x y)

instance isIso_toPairRings : IsIso (Hom.fibre (toPairRings L S pm h₁ h₂ x y)) :=
  L.pairRings.isIso_toPair _ _ _ _ _ _ _

instance isIso_toProduct : IsIso (Hom.fibre (toProduct L S pm h₁ h₂ x y)) :=
  isIso_fibre_comp' _ _

instance isIso_toUnion : IsIso (Hom.fibre (toUnion S e x y)) :=
  isIso_fibre_comp' _ _

/-- **The union carried is the product.** -/
def productIso (he : S.join ≫ e = pm ≫ L.glueRings) :
    (L.mul.obj ((F.app u).obj x)).obj ((F.app v).obj y) ≅ (F.app e).obj (S.value x y) :=
  baseCompare (toProduct L S pm h₁ h₂ x y) (toUnion S e x y) he

/-- The comparison follows paths. -/
theorem product_move {u' : U.1 ⟶ G.ring.1} {v' : V.1 ⟶ G.ring.1}
    {pm' : S.both.1 ⟶ L.rings.1} (h₁' : pm' ≫ L.pairRings.fst = S.pairing.fst ≫ u')
    (h₂' : pm' ≫ L.pairRings.snd = S.pairing.snd ≫ v')
    {e' : S.union.1 ⟶ G.ring.1} (γ : Path u u') (δ : Path v v') (ε : Path e e')
    (Γ : Path pm pm') (hΓ₁ : ∀ t, Γ t ≫ L.pairRings.fst = S.pairing.fst ≫ γ t)
    (hΓ₂ : ∀ t, Γ t ≫ L.pairRings.snd = S.pairing.snd ≫ δ t)
    (he : S.join ≫ e = pm ≫ L.glueRings) (he' : S.join ≫ e' = pm' ≫ L.glueRings)
    (hε : ∀ t, S.join ≫ ε t = Γ t ≫ L.glueRings) :
    ((F.map S.union G.ring).map (X := ⟨e⟩) (Y := ⟨e'⟩)
        (Path.Homotopic.Quotient.mk ε)).app (S.value x y) ≫
        (productIso L S pm' h₁' h₂' e' x y he').inv =
      (productIso L S pm h₁ h₂ e x y he).inv ≫
        (L.mul.map (((F.map U G.ring).map (X := ⟨u⟩) (Y := ⟨u'⟩)
          (Path.Homotopic.Quotient.mk γ)).app x)).app _ ≫
          (L.mul.obj _).map (((F.map V G.ring).map (X := ⟨v⟩) (Y := ⟨v'⟩)
            (Path.Homotopic.Quotient.mk δ)).app y) := by
  have hK : ((F.map S.union G.ring).map (X := ⟨e⟩) (Y := ⟨e'⟩)
      (Path.Homotopic.Quotient.mk ε)).app (S.value x y) =
        (pathCompare (S.toUnion e x y) (S.toUnion e' x y)
          (pathPrecomp hC S.join ε rfl rfl)).hom :=
    (pathCompare_carry ε (S.value x y)).symm.trans (congrArg Iso.hom (pathCompare_precomp
      (n := S.toUnion e x y) (n' := S.toUnion e' x y) (m := carry e (S.value x y))
      (m' := carry e' (S.value x y)) (S.pairing.toAlong x y S.join)
      (pathPrecomp hC S.join ε rfl rfl) ε rfl rfl
      fun t => pathPrecomp_apply hC _ _ _ _ t).symm)
  have hP := L.pairRings.pathCompare_toAlong (n := toPairRings L S pm h₁ h₂ x y)
    (n' := toPairRings L S pm' h₁' h₂' x y) Γ L.glueRings
    (pathPostcomp hC Γ L.glueRings rfl rfl) (fun t => pathPostcomp_apply hC _ _ _ _ t)
    (f := ((F.map U G.ring).map (X := ⟨u⟩) (Y := ⟨u'⟩) (Path.Homotopic.Quotient.mk γ)).app x)
    (g := ((F.map V G.ring).map (X := ⟨v⟩) (Y := ⟨v'⟩) (Path.Homotopic.Quotient.mk δ)).app y)
    ?_ ?_
  · rw [hK, ← hP, productIso, productIso]
    exact square (m := S.toUnion e x y) (m' := S.toUnion e' x y) (n := toProduct L S pm h₁ h₂ x y)
      (n' := toProduct L S pm' h₁' h₂' x y) (pathPrecomp hC S.join ε rfl rfl)
      (pathPostcomp hC Γ L.glueRings rfl rfl) he he'
      fun t => (pathPrecomp_apply hC _ _ _ _ t).trans
        ((hε t).trans (pathPostcomp_apply hC _ _ _ _ t).symm)
  · exact moved (q := toPairRings L S pm h₁ h₂ x y) (q' := toPairRings L S pm' h₁' h₂' x y)
      (L.pairRings.proj₁ _ _) (r := L.pairRings.proj₁ _ _) (S.pairing.proj₁ x y) Γ γ
      (L.pairRings.toPair_proj₁ _ _ _ _ _ _ _) (L.pairRings.toPair_proj₁ _ _ _ _ _ _ _) hΓ₁
  · exact moved (q := toPairRings L S pm h₁ h₂ x y) (q' := toPairRings L S pm' h₁' h₂' x y)
      (L.pairRings.proj₂ _ _) (r := L.pairRings.proj₂ _ _) (S.pairing.proj₂ x y) Γ δ
      (L.pairRings.toPair_proj₂ _ _ _ _ _ _ _) (L.pairRings.toPair_proj₂ _ _ _ _ _ _ _) hΓ₂
where
  moved {W : F.Elements} {X Y Z : {D : C // P D}} {a b : F.obj Z} {f f' : X.1 ⟶ Y.1}
      {x : F.obj X} {q : W ⟶ ⟨Z, a⟩} {q' : W ⟶ ⟨Z, b⟩}
      (p : (⟨Z, a⟩ : F.Elements) ⟶ ⟨Y, (F.app f).obj x⟩)
      {r : (⟨Z, b⟩ : F.Elements) ⟶ ⟨Y, (F.app f').obj x⟩} (l : W ⟶ ⟨X, x⟩)
      (Γ : Path (Hom.base (Y := ⟨Z, a⟩) q) (Hom.base (Y := ⟨Z, b⟩) q')) (γ : Path f f')
      (h : q ≫ p = l ≫ carry f x) (h' : q' ≫ r = l ≫ carry f' x)
      (hΓ : ∀ t, Γ t ≫ Hom.base p = Hom.base l ≫ γ t) :
      move q Γ ≫ p ≫ lift (((F.map X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩)
        (Path.Homotopic.Quotient.mk γ)).app x) = q' ≫ r := by
    rw [← Category.assoc, move_comp_of_eq p l h Γ γ hΓ, Category.assoc, move_carry, h']
  square {W : F.Elements} {X : {D : C // P D}} {a b a' b' : F.obj X} {m : W ⟶ ⟨X, a⟩}
      {m' : W ⟶ ⟨X, b⟩} {n : W ⟶ ⟨X, a'⟩} {n' : W ⟶ ⟨X, b'⟩}
      [IsIso (Hom.fibre (Y := ⟨X, a⟩) m)] [IsIso (Hom.fibre (Y := ⟨X, b⟩) m')]
      [IsIso (Hom.fibre (Y := ⟨X, a'⟩) n)] [IsIso (Hom.fibre (Y := ⟨X, b'⟩) n')]
      (p : Path (Hom.base (Y := ⟨X, a⟩) m) (Hom.base (Y := ⟨X, b⟩) m'))
      (q : Path (Hom.base (Y := ⟨X, a'⟩) n) (Hom.base (Y := ⟨X, b'⟩) n'))
      (h : Hom.base (Y := ⟨X, a⟩) m = Hom.base (Y := ⟨X, a'⟩) n)
      (h' : Hom.base (Y := ⟨X, b⟩) m' = Hom.base (Y := ⟨X, b'⟩) n') (ht : ∀ t, p t = q t) :
      (pathCompare m m' p).hom ≫ (baseCompare n' m' h').inv =
        (baseCompare n m h).inv ≫ (pathCompare n n' q).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, pathCompare_trans, pathCompare_trans]
    exact congrArg Iso.hom (pathCompare_homotopic (constHomotopic p q h h' ht))
  constHomotopic {X : Type vC} [TopologicalSpace X] {x y x' y' : X} (p : Path x y) (q : Path x' y')
      (hx : x = x') (hy : y = y') (ht : ∀ t, p t = q t) :
      (((Path.refl x').cast rfl hx).trans p).Homotopic (q.trans ((Path.refl y').cast rfl hy)) := by
    subst hx hy
    obtain rfl : p = q := Path.ext (funext ht)
    exact ⟨(Path.Homotopy.reflTrans p).trans (Path.Homotopy.transRefl p).symm⟩

end UnionPiece

end RingLayers

end FactorizationHomology.Bridge.DiskFunctor

end
