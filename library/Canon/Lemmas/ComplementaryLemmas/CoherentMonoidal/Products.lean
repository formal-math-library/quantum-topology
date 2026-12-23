import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Coherence for chosen tensor products

Let objects `X p` of a monoidal category be given with isomorphisms `X p ⊗ X q ≅ X (p * q)` and
`𝟙_ ≅ X o`.  The associator, the unitors and the braiding give isomorphisms between the objects of
bracketed products, and these satisfy the pentagon, the triangle and the hexagon.  Monoidal functors
carry them to those of the images.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.assocOf`, `ComplementaryLemmas.CoherentMonoidal.leftOf`,
  `ComplementaryLemmas.CoherentMonoidal.rightOf`, `ComplementaryLemmas.CoherentMonoidal.braidOf`: the associator,
  the unitors and the braiding, read in chosen products.
* `ComplementaryLemmas.CoherentMonoidal.mapHom_assocOf`: monoidal functors keep associators.
* `ComplementaryLemmas.CoherentMonoidal.ChosenProducts.pentagon`,
  `ComplementaryLemmas.CoherentMonoidal.ChosenProducts.triangle`,
  `ComplementaryLemmas.CoherentMonoidal.ChosenProducts.hexagon`: the laws.
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.CoherentMonoidal

section MapHom

variable {A B : Type*} [Category A] [Category B]

/-- The image of a morphism under a functor, between named objects. -/
def mapHom (F : A ⥤ B) {p q : A} (f : p ⟶ q) {x y : B} (hx : F.obj p = x) (hy : F.obj q = y) :
    x ⟶ y :=
  eqToHom hx.symm ≫ F.map f ≫ eqToHom hy

theorem mapHom_id (F : A ⥤ B) (p : A) {x : B} (hx : F.obj p = x) :
    mapHom F (𝟙 p) hx hx = 𝟙 x := by
  subst hx
  simp [mapHom]

theorem mapHom_comp (F : A ⥤ B) {p q r : A} (f : p ⟶ q) (g : q ⟶ r) {x y z : B}
    (hx : F.obj p = x) (hy : F.obj q = y) (hz : F.obj r = z) :
    mapHom F (f ≫ g) hx hz = mapHom F f hx hy ≫ mapHom F g hy hz := by
  subst hx hy hz
  simp [mapHom]

end MapHom

variable {A B E : Type*} [Category A] [Category B] [Category E] [MonoidalCategory A]
  [MonoidalCategory B] [MonoidalCategory E]

/-- The associator read in the chosen products `xy`, `yz`, `l` and `r`. -/
def assocOf {x y z xy yz l r : A} (i : x ⊗ y ≅ xy) (j : xy ⊗ z ≅ l) (k : y ⊗ z ≅ yz)
    (m : x ⊗ yz ≅ r) : l ≅ r :=
  j.symm ≪≫ whiskerRightIso i.symm z ≪≫ α_ x y z ≪≫ whiskerLeftIso x k ≪≫ m

/-- The left unitor read in the chosen product `l` and the chosen unit `e`. -/
def leftOf {e x l : A} (ε : 𝟙_ A ≅ e) (i : e ⊗ x ≅ l) : l ≅ x :=
  i.symm ≪≫ whiskerRightIso ε.symm x ≪≫ λ_ x

/-- The right unitor read in the chosen product `r` and the chosen unit `e`. -/
def rightOf {e x r : A} (ε : 𝟙_ A ≅ e) (i : x ⊗ e ≅ r) : r ≅ x :=
  i.symm ≪≫ whiskerLeftIso x ε.symm ≪≫ ρ_ x

/-- The braiding read in the chosen products `l` and `r`. -/
def braidOf [BraidedCategory A] {x y l r : A} (i : x ⊗ y ≅ l) (j : y ⊗ x ≅ r) : l ≅ r :=
  i.symm ≪≫ β_ x y ≪≫ j

/-- The image of a chosen product under a monoidal functor, between named objects. -/
def mapProduct (F : A ⥤ B) [F.Monoidal] {p q r : A} (i : p ⊗ q ≅ r) {x y w : B}
    (hx : F.obj p = x) (hy : F.obj q = y) (hw : F.obj r = w) : x ⊗ y ≅ w :=
  (eqToIso hx.symm ⊗ᵢ eqToIso hy.symm) ≪≫ Functor.Monoidal.μIso F p q ≪≫ F.mapIso i ≪≫ eqToIso hw

/-- The image of a chosen unit under a monoidal functor, with a named object. -/
def mapUnit (F : A ⥤ B) [F.Monoidal] {e : A} (ε : 𝟙_ A ≅ e) {x : B} (hx : F.obj e = x) :
    𝟙_ B ≅ x :=
  Functor.Monoidal.εIso F ≪≫ F.mapIso ε ≪≫ eqToIso hx

/-- Monoidal functors keep associators. -/
theorem mapHom_assocOf (F : A ⥤ B) [F.Monoidal] {x y z xy yz l r : A} (i : x ⊗ y ≅ xy)
    (j : xy ⊗ z ≅ l) (k : y ⊗ z ≅ yz) (m : x ⊗ yz ≅ r) {x' y' z' xy' yz' l' r' : B}
    (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z') (hxy : F.obj xy = xy')
    (hyz : F.obj yz = yz') (hl : F.obj l = l') (hr : F.obj r = r') :
    mapHom F (assocOf i j k m).hom hl hr =
      (assocOf (mapProduct F i hx hy hxy) (mapProduct F j hxy hz hl) (mapProduct F k hy hz hyz)
        (mapProduct F m hx hyz hr)).hom := by
  subst hx hy hz hxy hyz hl hr
  simp [mapHom, assocOf, mapProduct]

/-- Monoidal functors keep left unitors. -/
theorem mapHom_leftOf (F : A ⥤ B) [F.Monoidal] {e x l : A} (ε : 𝟙_ A ≅ e) (i : e ⊗ x ≅ l)
    {e' x' l' : B} (he : F.obj e = e') (hx : F.obj x = x') (hl : F.obj l = l') :
    mapHom F (leftOf ε i).hom hl hx = (leftOf (mapUnit F ε he) (mapProduct F i he hx hl)).hom := by
  subst he hx hl
  simp [mapHom, leftOf, mapProduct, mapUnit]

/-- Monoidal functors keep right unitors. -/
theorem mapHom_rightOf (F : A ⥤ B) [F.Monoidal] {e x r : A} (ε : 𝟙_ A ≅ e) (i : x ⊗ e ≅ r)
    {e' x' r' : B} (he : F.obj e = e') (hx : F.obj x = x') (hr : F.obj r = r') :
    mapHom F (rightOf ε i).hom hr hx =
      (rightOf (mapUnit F ε he) (mapProduct F i hx he hr)).hom := by
  subst he hx hr
  simp [mapHom, rightOf, mapProduct, mapUnit]

/-- Braided monoidal functors keep braidings. -/
theorem mapHom_braidOf [BraidedCategory A] [BraidedCategory B] (F : A ⥤ B) [F.Braided]
    {x y l r : A} (i : x ⊗ y ≅ l) (j : y ⊗ x ≅ r) {x' y' l' r' : B} (hx : F.obj x = x')
    (hy : F.obj y = y') (hl : F.obj l = l') (hr : F.obj r = r') :
    mapHom F (braidOf i j).hom hl hr =
      (braidOf (mapProduct F i hx hy hl) (mapProduct F j hy hx hr)).hom := by
  subst hx hy hl hr
  simp [mapHom, braidOf, mapProduct]

/-- The image of a product under a composite of monoidal functors. -/
theorem mapProduct_mapProduct (F : A ⥤ B) [F.Monoidal] (G : B ⥤ E) [G.Monoidal] {p q r : A}
    (i : p ⊗ q ≅ r) {x y w : B} (hx : F.obj p = x) (hy : F.obj q = y) (hw : F.obj r = w)
    {x' y' w' : E} (hx' : G.obj x = x') (hy' : G.obj y = y') (hw' : G.obj w = w') :
    mapProduct G (mapProduct F i hx hy hw) hx' hy' hw' =
      mapProduct (F ⋙ G) i ((congrArg G.obj hx).trans hx') ((congrArg G.obj hy).trans hy')
        ((congrArg G.obj hw).trans hw') := by
  subst hx hy hw hx' hy' hw'
  ext
  simp [mapProduct]

/-- The image of a unit under a composite of monoidal functors. -/
theorem mapUnit_mapUnit (F : A ⥤ B) [F.Monoidal] (G : B ⥤ E) [G.Monoidal] {e : A}
    (ε : 𝟙_ A ≅ e) {x : B} (hx : F.obj e = x) {x' : E} (hx' : G.obj x = x') :
    mapUnit G (mapUnit F ε hx) hx' = mapUnit (F ⋙ G) ε ((congrArg G.obj hx).trans hx') := by
  subst hx hx'
  ext
  simp [mapUnit]

/-- The image of a product is natural in the functor. -/
theorem mapProduct_natural {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] {p q r : A} (i : p ⊗ q ≅ r) {x x' y y' w w' : B} (hx : F.obj p = x)
    (hx' : G.obj p = x') (hy : F.obj q = y) (hy' : G.obj q = y') (hw : F.obj r = w)
    (hw' : G.obj r = w') {f : x ⟶ x'} {g : y ⟶ y'} {h : w ⟶ w'}
    (hf : τ.app p = eqToHom hx ≫ f ≫ eqToHom hx'.symm)
    (hg : τ.app q = eqToHom hy ≫ g ≫ eqToHom hy'.symm)
    (hh : τ.app r = eqToHom hw ≫ h ≫ eqToHom hw'.symm) :
    (f ⊗ₘ g) ≫ (mapProduct G i hx' hy' hw').hom = (mapProduct F i hx hy hw).hom ≫ h := by
  subst hx hx' hy hy' hw hw'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg hh
  subst hf hg hh
  have hμ := NatTrans.IsMonoidal.tensor (τ := τ) p q
  have hn := τ.naturality i.hom
  simp [mapProduct, hn, reassoc_of% hμ]

/-- Functors with a monoidal transformation made of identifications give the same images of
products. -/
theorem mapProduct_congr {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (hτ : ∀ p, ∃ h, τ.app p = eqToHom h) {p q r : A} (i : p ⊗ q ≅ r)
    {x y w : B} (hx : F.obj p = x) (hy : F.obj q = y) (hw : F.obj r = w) (hx' : G.obj p = x)
    (hy' : G.obj q = y) (hw' : G.obj r = w) :
    mapProduct F i hx hy hw = mapProduct G i hx' hy' hw' := by
  obtain ⟨_, hp⟩ := hτ p
  obtain ⟨_, hq⟩ := hτ q
  obtain ⟨_, hr⟩ := hτ r
  have := mapProduct_natural τ i hx hx' hy hy' hw hw' (f := 𝟙 _) (g := 𝟙 _) (h := 𝟙 _)
    (by simp [hp]) (by simp [hq]) (by simp [hr])
  ext
  simpa using this.symm

/-- Functors with a monoidal transformation made of identifications give the same images of
units. -/
theorem mapUnit_congr {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (hτ : ∀ p, ∃ h, τ.app p = eqToHom h) {e : A} (ε : 𝟙_ A ≅ e) {x : B}
    (hx : F.obj e = x) (hx' : G.obj e = x) : mapUnit F ε hx = mapUnit G ε hx' := by
  obtain ⟨_, he⟩ := hτ e
  have hε := NatTrans.IsMonoidal.unit (τ := τ)
  have hn := τ.naturality ε.hom
  subst hx
  ext
  simp only [mapUnit, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom, eqToIso.hom,
    ← hε, Category.assoc, ← reassoc_of% hn, he, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Objects `X p` of a monoidal category with chosen products among them. -/
structure ChosenProducts (A : Type*) [Category A] [MonoidalCategory A] (D : Type*) where
  /-- The objects. -/
  obj : D → A
  /-- The names of the products. -/
  mul : D → D → D
  /-- The products. -/
  iso : ∀ p q, obj p ⊗ obj q ≅ obj (mul p q)

namespace ChosenProducts

variable {D : Type*} (X : ChosenProducts A D)

/-- The product of two morphisms, between chosen products. -/
def mulHom {p p' q q' : D} (f : X.obj p ⟶ X.obj p') (g : X.obj q ⟶ X.obj q') :
    X.obj (X.mul p q) ⟶ X.obj (X.mul p' q') :=
  (X.iso p q).inv ≫ (f ⊗ₘ g) ≫ (X.iso p' q').hom

/-- The associator between chosen products. -/
def assoc (p q r : D) : X.obj (X.mul (X.mul p q) r) ≅ X.obj (X.mul p (X.mul q r)) :=
  assocOf (X.iso p q) (X.iso (X.mul p q) r) (X.iso q r) (X.iso p (X.mul q r))

/-- The left unitor between chosen products, for a chosen unit. -/
def left {o : D} (ε : 𝟙_ A ≅ X.obj o) (p : D) : X.obj (X.mul o p) ≅ X.obj p :=
  leftOf ε (X.iso o p)

/-- The right unitor between chosen products, for a chosen unit. -/
def right {o : D} (ε : 𝟙_ A ≅ X.obj o) (p : D) : X.obj (X.mul p o) ≅ X.obj p :=
  rightOf ε (X.iso p o)

/-- The braiding between chosen products. -/
def braid [BraidedCategory A] (p q : D) : X.obj (X.mul p q) ≅ X.obj (X.mul q p) :=
  braidOf (X.iso p q) (X.iso q p)

/-- **The pentagon.** -/
theorem pentagon (p q r s : D) :
    X.mulHom (X.assoc p q r).hom (𝟙 (X.obj s)) ≫ (X.assoc p (X.mul q r) s).hom ≫
        X.mulHom (𝟙 (X.obj p)) (X.assoc q r s).hom =
      (X.assoc (X.mul p q) r s).hom ≫ (X.assoc p q (X.mul r s)).hom := by
  simp [mulHom, assoc, assocOf, whisker_exchange_assoc]

/-- **The triangle.** -/
theorem triangle {o : D} (ε : 𝟙_ A ≅ X.obj o) (p q : D) :
    (X.assoc p o q).hom ≫ X.mulHom (𝟙 (X.obj p)) (X.left ε q).hom =
      X.mulHom (X.right ε p).hom (𝟙 (X.obj q)) := by
  simp [mulHom, assoc, assocOf, left, right, leftOf, rightOf]

/-- **The hexagon.** -/
theorem hexagon [BraidedCategory A] (p q r : D) :
    (X.assoc p q r).hom ≫ (X.braid p (X.mul q r)).hom ≫ (X.assoc q r p).hom =
      X.mulHom (X.braid p q).hom (𝟙 (X.obj r)) ≫ (X.assoc q p r).hom ≫
        X.mulHom (𝟙 (X.obj q)) (X.braid p r).hom := by
  simp [mulHom, assoc, assocOf, braid, braidOf]

/-- In a symmetric monoidal category two exchanges cancel. -/
theorem symmetry [SymmetricCategory A] (p q : D) :
    (X.braid p q).hom ≫ (X.braid q p).hom = 𝟙 _ := by
  simp [braid, braidOf]

end ChosenProducts

end ComplementaryLemmas.CoherentMonoidal
