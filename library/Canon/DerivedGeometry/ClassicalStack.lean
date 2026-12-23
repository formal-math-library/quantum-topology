import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Prestacks in groupoids on ordinary algebras

A prestack in groupoids on commutative `k`-algebras is the category of its points: an object is
an algebra `R` with an `R`-point, a morphism is a map of algebras `R ⟶ R'` with an isomorphism
from the pushed forward point to the given one.  Moduli stacks such as the stack of bundles on a
curve come in this form, without a choice of pullbacks and without coherence data.

## Main definitions

* `DerivedGeometry.ClassicalPrestack`: categories cofibred in groupoids over algebras.
* `DerivedGeometry.ClassicalPrestack.ofFunctor`: a functor to sets as a prestack in groupoids.
* `DerivedGeometry.ClassicalPrestack.fiberProduct`: the 2-fibre product; `prod`: the product.
* `DerivedGeometry.ClassicalPrestack.points`: the nerve of the category of points, a simplicial
  set over the nerve of the category of algebras.
-/

universe u v v' w

open CategoryTheory

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- A prestack in groupoids on commutative `k`-algebras: a category over the category of algebras
in which every map of algebras lifts with any given source and every morphism is strongly
cocartesian.  An object over `R` is an `R`-point, and the lifts are the pullbacks of points along
`Spec R' ⟶ Spec R`.  A morphism of prestacks is a functor over algebras, and a 2-morphism is a
natural transformation over the identity.

See more: Stacks Project, Tag 003T
See more: lurie-htt p.74 (a category cofibred in groupoids, here over commutative algebras)
Convention: the points over algebras form the opposite of the category fibred in groupoids over affine schemes, so the lifts go covariantly in the algebra; no descent is required. -/
structure ClassicalPrestack extends BasedCategory.{u, u + 1} (CommAlgCat.{u} k) where
  /-- A point over `R` pushes forward along every map `R ⟶ S`. -/
  exists_lift : ∀ (a : obj) {S : CommAlgCat.{u} k} (f : p.obj a ⟶ S),
    ∃ (b : obj) (φ : a ⟶ b), p.IsHomLift f φ
  /-- Every morphism of points is a pushforward, so the fibres are groupoids. -/
  isStronglyCocartesian : ∀ {a b : obj} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ

namespace ClassicalPrestack

variable {k}

/-- A morphism over `p.map φ` is strongly cocartesian when morphisms out of its source over
`p.map φ ≫ g` factor uniquely through it by a morphism over `g`. -/
theorem isStronglyCocartesian_of_unique {C : Type w} [Category.{v} C] {D : Type w}
    [Category.{v'} D] (p : C ⥤ D) {a b : C} (φ : a ⟶ b)
    (h : ∀ {c : C} (g : p.obj b ⟶ p.obj c) (φ' : a ⟶ c), p.map φ' = p.map φ ≫ g →
      ∃! χ : b ⟶ c, p.map χ = g ∧ φ ≫ χ = φ') :
    p.IsStronglyCocartesian (p.map φ) φ where
  toIsHomLift := IsHomLift.map p φ
  universal_property' g φ' _ := by
    obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := h g φ' (IsHomLift.eq_of_isHomLift p _ φ').symm
    refine ⟨χ, ⟨hχ ▸ IsHomLift.map p χ, hc⟩, fun χ' ⟨hχ', hc'⟩ => hu χ' ⟨?_, hc'⟩⟩
    exact (IsHomLift.eq_of_isHomLift p g χ').symm

/-- A functor of sets as a prestack in groupoids: its category of elements. -/
def ofFunctor (F : CommAlgCat.{u} k ⥤ Type u) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (CategoryOfElements.π F)
  exists_lift a S f := by
    refine ⟨⟨S, F.map f a.2⟩, ⟨f, rfl⟩, ?_⟩
    exact IsHomLift.map (CategoryOfElements.π F)
      (CategoryOfElements.homMk a ⟨S, F.map f a.2⟩ f rfl)
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique _ φ fun {c} g φ' h => by
    have h' : φ'.val = φ.val ≫ g := h
    refine ⟨CategoryOfElements.homMk b c g ?_, ⟨rfl, ?_⟩, fun χ hχ => ?_⟩
    · rw [← φ.2, ← φ'.2, h']
      exact (Functor.map_comp_apply F φ.val g a.2).symm
    · exact CategoryOfElements.ext F _ _ h'.symm
    · exact CategoryOfElements.ext F _ _ hχ.1

variable {X Y Z : ClassicalPrestack k}

/-- In a prestack in groupoids a morphism is strongly cocartesian over any map that it lifts. -/
theorem isStronglyCocartesian_of_isHomLift (X : ClassicalPrestack k) {R S : CommAlgCat.{u} k}
    {a b : X.obj} (f : R ⟶ S) (φ : a ⟶ b) [X.p.IsHomLift f φ] :
    X.p.IsStronglyCocartesian f φ := by
  subst_hom_lift X.p f φ
  exact X.isStronglyCocartesian φ

/-- An `R`-point of the 2-fibre product of two morphisms of prestacks in groupoids: an `R`-point
of each source and an isomorphism between their images over the identity of `R`. -/
structure FiberProductPoint (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) where
  /-- The point of the first prestack. -/
  fst : X.obj
  /-- The point of the second prestack. -/
  snd : Y.obj
  /-- The isomorphism between the two images. -/
  iso : F.obj fst ≅ G.obj snd
  /-- The isomorphism lies over the identity of the algebra. -/
  isHomLift : Z.p.IsHomLift (𝟙 (X.p.obj fst)) iso.hom

namespace FiberProductPoint

variable {F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- The two points of a point of the fibre product lie over the same algebra. -/
theorem base_eq (P : FiberProductPoint F G) : Y.p.obj P.snd = X.p.obj P.fst := by
  have := P.isHomLift
  rw [← G.w_obj P.snd]
  exact IsHomLift.codomain_eq Z.p (𝟙 (X.p.obj P.fst)) P.iso.hom

/-- A morphism of points of the fibre product: morphisms of the two components which commute with
the isomorphisms. -/
@[ext]
structure Hom (P Q : FiberProductPoint F G) where
  /-- The morphism of the first components. -/
  fst : P.fst ⟶ Q.fst
  /-- The morphism of the second components. -/
  snd : P.snd ⟶ Q.snd
  /-- The images commute with the isomorphisms. -/
  w : F.map fst ≫ Q.iso.hom = P.iso.hom ≫ G.map snd

instance category : Category.{u} (FiberProductPoint F G) where
  Hom := Hom
  id P := { fst := 𝟙 _, snd := 𝟙 _, w := by simp }
  comp f g :=
    { fst := f.fst ≫ g.fst
      snd := f.snd ≫ g.snd
      w := by simp only [Functor.map_comp, Category.assoc, g.w, reassoc_of% f.w] }
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The second component of a morphism lifts the map of algebras under the first. -/
theorem isHomLift_snd {P Q : FiberProductPoint F G} (m : P ⟶ Q) :
    Y.p.IsHomLift (X.p.map m.fst) m.snd := by
  have := P.isHomLift
  have := Q.isHomLift
  rw [← G.isHomLift_iff]
  have h : Z.p.IsHomLift (X.p.map m.fst) (P.iso.hom ≫ G.map m.snd) := by
    rw [← m.w]
    exact IsHomLift.comp_lift_id_right' _ _ _ (X.p.obj Q.fst) _
  have hinv := IsHomLift.lift_id_inv Z.p (X.p.obj P.fst) P.iso
  simpa using IsHomLift.comp_lift_id_left' Z.p (X.p.obj P.fst) P.iso.inv (X.p.map m.fst)
    (P.iso.hom ≫ G.map m.snd)

variable (F G)

/-- The algebra under a point of the fibre product. -/
def base : FiberProductPoint F G ⥤ CommAlgCat.{u} k where
  obj P := X.p.obj P.fst
  map m := X.p.map m.fst
  map_id _ := X.p.map_id _
  map_comp f g := X.p.map_comp f.fst g.fst

theorem exists_lift (P : FiberProductPoint F G) {S : CommAlgCat.{u} k}
    (f : X.p.obj P.fst ⟶ S) :
    ∃ (Q : FiberProductPoint F G) (m : P ⟶ Q), (base F G).IsHomLift f m := by
  obtain ⟨a, φ, hφ⟩ := X.exists_lift P.fst f
  obtain ⟨b, ψ, hψ⟩ := Y.exists_lift P.snd (eqToHom P.base_eq ≫ f)
  have hψ' : Y.p.IsHomLift f ψ := by
    have h : Y.p.IsHomLift (eqToHom P.base_eq.symm ≫ eqToHom P.base_eq ≫ f) ψ := inferInstance
    simpa using h
  have := P.isHomLift
  have hd : Z.p.IsHomLift f (P.iso.hom ≫ G.map ψ) :=
    IsHomLift.comp_lift_id_left' Z.p (X.p.obj P.fst) P.iso.hom f (G.map ψ)
  have := Z.isStronglyCocartesian_of_isHomLift f (F.map φ)
  let χ := Functor.IsCocartesian.map Z.p f (F.map φ) (P.iso.hom ≫ G.map ψ)
  have := Z.isStronglyCocartesian_of_isHomLift (𝟙 S) χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (𝟙 S) χ
  have ha : X.p.obj a = S := IsHomLift.codomain_eq X.p f φ
  refine ⟨⟨a, b, asIso χ, ha ▸ (inferInstance : Z.p.IsHomLift (𝟙 S) χ)⟩,
    { fst := φ, snd := ψ, w := Functor.IsCocartesian.fac Z.p f (F.map φ) _ }, ?_⟩
  exact IsHomLift.of_fac' (base F G) f _ rfl ha (IsHomLift.fac' X.p f φ)

theorem isStronglyCocartesian {P Q : FiberProductPoint F G} (m : P ⟶ Q) :
    (base F G).IsStronglyCocartesian ((base F G).map m) m :=
  isStronglyCocartesian_of_unique _ m fun {T} (g : X.p.obj Q.fst ⟶ X.p.obj T.fst) n h => by
    replace h : X.p.map n.fst = X.p.map m.fst ≫ g := h
    have := Q.isHomLift
    have := T.isHomLift
    have hn := isHomLift_snd n
    rw [h] at hn
    have := hn
    have : X.p.IsHomLift (X.p.map m.fst ≫ g) n.fst := h ▸ IsHomLift.map X.p n.fst
    have := isHomLift_snd m
    have := X.isStronglyCocartesian m.fst
    have := Y.isStronglyCocartesian_of_isHomLift (X.p.map m.fst) m.snd
    have := Z.isStronglyCocartesian_of_isHomLift (X.p.map m.fst) (F.map m.fst)
    let χ₁ := Functor.IsStronglyCocartesian.map X.p (X.p.map m.fst) m.fst (g := g) rfl n.fst
    let χ₂ := Functor.IsStronglyCocartesian.map Y.p (X.p.map m.fst) m.snd (g := g) rfl n.snd
    have e₁ : m.fst ≫ χ₁ = n.fst := Functor.IsStronglyCocartesian.fac ..
    have e₂ : m.snd ≫ χ₂ = n.snd := Functor.IsStronglyCocartesian.fac ..
    have w : F.map χ₁ ≫ T.iso.hom = Q.iso.hom ≫ G.map χ₂ := by
      have : Z.p.IsHomLift g (F.map χ₁ ≫ T.iso.hom) :=
        IsHomLift.comp_lift_id_right' Z.p g (F.map χ₁) (X.p.obj T.fst) T.iso.hom
      have : Z.p.IsHomLift g (Q.iso.hom ≫ G.map χ₂) :=
        IsHomLift.comp_lift_id_left' Z.p (X.p.obj Q.fst) Q.iso.hom g (G.map χ₂)
      refine Functor.IsStronglyCocartesian.ext Z.p (X.p.map m.fst) (F.map m.fst) g ?_
      rw [← F.map_comp_assoc, e₁, reassoc_of% m.w, ← G.map_comp, e₂, n.w]
    refine ⟨{ fst := χ₁, snd := χ₂, w := w }, ⟨?_, Hom.ext e₁ e₂⟩, ?_⟩
    · exact (IsHomLift.eq_of_isHomLift X.p g χ₁).symm
    · rintro χ ⟨hχ, hc⟩
      replace hχ : X.p.map χ.fst = g := hχ
      have : X.p.IsHomLift g χ.fst := hχ ▸ IsHomLift.map X.p χ.fst
      have : Y.p.IsHomLift g χ.snd := hχ ▸ isHomLift_snd χ
      exact Hom.ext
        (Functor.IsStronglyCocartesian.map_uniq X.p (X.p.map m.fst) m.fst rfl n.fst χ.fst
          (congrArg Hom.fst hc))
        (Functor.IsStronglyCocartesian.map_uniq Y.p (X.p.map m.fst) m.snd rfl n.snd χ.snd
          (congrArg Hom.snd hc))

end FiberProductPoint

/-- The 2-fibre product of two morphisms of prestacks in groupoids.

See more: Stacks Project, Tag 0040
Convention: it lies over algebras through its first component, whose algebra is that of the second component too. -/
def fiberProduct (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (FiberProductPoint.base F G)
  exists_lift P _ f := FiberProductPoint.exists_lift F G P f
  isStronglyCocartesian m := FiberProductPoint.isStronglyCocartesian F G m

/-- The first projection of a 2-fibre product. -/
def fiberProductFst (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (fiberProduct F G).toBasedCategory ⥤ᵇ X.toBasedCategory where
  obj P := P.fst
  map m := m.fst
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The second projection of a 2-fibre product. -/
def fiberProductSnd (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (fiberProduct F G).toBasedCategory ⥤ᵇ Y.toBasedCategory where
  obj P := P.snd
  map m := m.snd
  map_id _ := rfl
  map_comp _ _ := rfl
  w := by
    refine CategoryTheory.Functor.ext (fun P => P.base_eq) fun P Q m => ?_
    have := FiberProductPoint.isHomLift_snd m
    exact IsHomLift.fac' Y.p (X.p.map m.fst) m.snd

/-- The map of fibre products given by a morphism of the second prestacks over the third. -/
def fiberProductMap {Y' : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (fiberProduct F (H.comp G)).toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory where
  obj P := ⟨P.fst, H.obj P.snd, P.iso, P.isHomLift⟩
  map m := ⟨m.fst, H.map m.snd, m.w⟩
  map_id _ := FiberProductPoint.Hom.ext rfl (H.map_id _)
  map_comp _ _ := FiberProductPoint.Hom.ext rfl (H.map_comp _ _)
  w := rfl

variable (k) in
/-- The final prestack in groupoids, with one point over each algebra. -/
def base : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (𝟭 (CommAlgCat.{u} k))
  exists_lift _ S f := ⟨S, f, IsHomLift.map (𝟭 (CommAlgCat.{u} k)) f⟩
  isStronglyCocartesian φ :=
    isStronglyCocartesian_of_unique _ φ fun g _ h => ⟨g, ⟨rfl, h.symm⟩, fun _ h' => h'.1⟩

/-- The morphism of a prestack in groupoids to the final one. -/
def toFinal (X : ClassicalPrestack k) : X.toBasedCategory ⥤ᵇ (base k).toBasedCategory where
  toFunctor := X.p
  w := rfl

/-- The product of two prestacks in groupoids over algebras.

See more: standard notion (product of prestacks: points over an algebra are pairs of points over it) -/
abbrev prod (X Y : ClassicalPrestack k) : ClassicalPrestack k :=
  fiberProduct X.toFinal Y.toFinal

/-- The morphism to a product given by two morphisms. -/
def prodLift {W : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    W.toBasedCategory ⥤ᵇ (X.prod Y).toBasedCategory where
  obj w :=
    { fst := F.obj w
      snd := G.obj w
      iso := eqToIso ((F.w_obj w).trans (G.w_obj w).symm)
      isHomLift := by
        have h := (F.w_obj w).trans (G.w_obj w).symm
        exact IsHomLift.of_fac' (𝟭 _) _ _ rfl h.symm (by
          exact ((Category.id_comp _).trans (Category.id_comp _)).symm) }
  map φ :=
    { fst := F.map φ
      snd := G.map φ
      w := by
        have hF := Functor.congr_hom F.w φ
        have hG := Functor.congr_hom G.w φ
        simp only [Functor.comp_map] at hF hG
        change X.p.map (F.map φ) ≫ eqToHom ((F.w_obj _).trans (G.w_obj _).symm) =
          eqToHom ((F.w_obj _).trans (G.w_obj _).symm) ≫ Y.p.map (G.map φ)
        simp [hF, hG] }
  map_id _ := FiberProductPoint.Hom.ext (F.map_id _) (G.map_id _)
  map_comp _ _ := FiberProductPoint.Hom.ext (F.map_comp _ _) (G.map_comp _ _)
  w := F.w

/-- A natural transformation of functors of sets as a morphism of their prestacks. -/
def ofFunctorMap {F F' : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ F') :
    (ofFunctor F).toBasedCategory ⥤ᵇ (ofFunctor F').toBasedCategory where
  toFunctor := CategoryOfElements.map α
  w := rfl

/-- The simplicial set of points of a prestack in groupoids: the nerve of its category of
points. -/
def points (X : ClassicalPrestack k) : SSet.{u + 1} :=
  nerve X.obj

/-- The map taking a chain of points to its chain of algebras. -/
def pointsProjection (X : ClassicalPrestack k) : X.points ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap X.p

/-- The map on simplicial sets of points of a morphism of prestacks in groupoids. -/
def pointsMap (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : X.points ⟶ Y.points :=
  nerveMap F.toFunctor

end ClassicalPrestack

end DerivedGeometry
