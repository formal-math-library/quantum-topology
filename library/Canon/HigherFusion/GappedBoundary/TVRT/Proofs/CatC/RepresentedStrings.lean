/-
Strings of 1-morphisms as displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedMaps

/-!
# Strings of 1-morphisms as displayed categories

The strings of 1-morphisms of a diagram of 2-categories over Segal's category `Γ` are sent to the
displayed categories that they represent. This is strictly natural in the length of the strings and
the finite pointed set.

## Main definitions

* `FurtherProofs.CatC.Images.lift`: an object with its images.
* `FurtherProofs.CatC.Skeleton.stringFunctor`: the vertices, edges and triangles of strings.
* `FurtherProofs.CatC.stringCell`: strings of 1-morphisms as cells.
-/

open CategoryTheory HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} {m k l : SegalGamma} {n n' : ℕ}

namespace Images

variable {F G : SegalGamma ⥤ Cat.{0, 0}}

variable (F m) in
/-- An object with its images. -/
@[simps]
def lift : F.obj m ⥤ Images F m where
  obj x := ⟨fun r => (F.map r).toFunctor.obj x, fun r g =>
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp r g)) x).symm⟩
  map f := ⟨fun r => (F.map r).toFunctor.map f, fun r g =>
    (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (F.map_comp r g)) f).symm⟩
  map_id x := Hom.ext (by
    funext l r
    exact (F.map r).toFunctor.map_id x)
  map_comp f g := Hom.ext (by
    funext l r
    exact (F.map r).toFunctor.map_comp f g)

theorem hom_heq {x y x' y' : Images F m} {φ : x ⟶ y} {ψ : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : ∀ {l : SegalGamma} (r : m ⟶ l), HEq (Hom.val φ r) (Hom.val ψ r)) : HEq φ ψ := by
  subst hx hy
  refine heq_of_eq (Hom.ext (by
    funext l r
    exact eq_of_heq (h r)))

end Images

/-- The images of a string and its faces. -/
theorem map_lift {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p') :
    (Q.map f).toFunctor ⋙ Images.lift p'.1 ((Functor.curry.obj Q).flip.obj p'.2) =
      Images.lift p.1 ((Functor.curry.obj Q).flip.obj p.2) ⋙ Images.push f.1 ⋙
        Images.change ((Functor.curry.obj Q).flip.map f.2) := by
  have key {l : SegalGamma} (r : p'.1 ⟶ l) : (Q.map f).toFunctor ⋙
      (((Functor.curry.obj Q).flip.obj p'.2).map r).toFunctor =
        (((Functor.curry.obj Q).flip.obj p.2).map (f.1 ≫ r)).toFunctor ⋙
          (((Functor.curry.obj Q).flip.map f.2).app l).toFunctor :=
    congrArg Cat.Hom.toFunctor ((Q.map_comp (Z := (l, p'.2)) f (r, 𝟙 p'.2)).symm.trans
      ((congrArg Q.map (Prod.ext (Category.comp_id _).symm ((Category.comp_id _).trans
        (Category.id_comp _).symm) : (f ≫ ((r, 𝟙 p'.2) : p' ⟶ (l, p'.2)) : p ⟶ (l, p'.2)) =
          ((f.1 ≫ r, 𝟙 p.2) : p ⟶ (l, p.2)) ≫ ((𝟙 l, f.2) : (l, p.2) ⟶ (l, p'.2)))).trans
            (Q.map_comp (Y := (l, p.2)) (Z := (l, p'.2)) (f.1 ≫ r, 𝟙 p.2) (𝟙 l, f.2))))
  have h (x : Q.obj p) : (Images.lift p'.1 ((Functor.curry.obj Q).flip.obj p'.2)).obj
      ((Q.map f).toFunctor.obj x) = (Images.change ((Functor.curry.obj Q).flip.map f.2)).obj
        ((Images.push f.1).obj ((Images.lift p.1 ((Functor.curry.obj Q).flip.obj p.2)).obj x)) :=
    Images.ext (by
      funext l r
      exact Functor.congr_obj (key r) x)
  exact Functor.hext h fun x y φ => Images.hom_heq (h x) (h y) fun r =>
    Functor.hcongr_hom (key r) φ

variable [IsStringGamma Q]

namespace Skeleton

/-- The vertices, edges and triangles of a string. -/
def ofString (X : Simplices Q n m) : Skeleton Q m (Fin (n + 1)) where
  pt i := (vertex i).obj X
  edge h := (CatC.edge h).obj X
  tri h h' := (face (SimplexCategory.mkOfLeComp _ _ _ h h')).obj X
  vertex_zero h := vertex_face _ X 0
  vertex_one h := vertex_face _ X 1
  side₀₁_tri h h' := edge_face _ X _
  side₁₂_tri h h' := edge_face _ X _
  side₀₂_tri h h' := edge_face _ X _
  edge_refl i := Triangle.edge_refl X rfl
  tri_refl i := (Triangle.face_eq (by ext k; match k with | 0 | 1 | 2 => rfl) X).trans
    (Functor.congr_obj (face_comp (s := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (t := SimplexCategory.const ⦋0⦌ ⦋n⦌ i) rfl) X).symm
  map_left h := Triangle.ofString_map_left h _ (𝟙 _) _
  map_right h := Triangle.ofString_map_right h _ (𝟙 _) _
  isTetra h h' h'' := ⟨n, X, _, _, _, _, h, h', h'', Iso.refl _, Iso.refl _, Iso.refl _,
    Triangle.map_map_ofString h h' h'' h h' h'' (𝟙 _) (𝟙 _) (𝟙 _)⟩

variable (Q m n) in
/-- The vertices, edges and triangles of strings. -/
def stringFunctor : Simplices Q n m ⥤ Skeleton Q m (Fin (n + 1)) where
  obj X := ofString X
  map {X Y} φ :=
    { edge := fun h => (CatC.edge h).map φ
      pt_eq := fun i => IsDiscrete.eq_of_hom ((vertex i).map φ)
      edge_refl := fun i => by
        have e : (vertex i).map φ = eqToHom (IsDiscrete.eq_of_hom ((vertex i).map φ)) :=
          Subsingleton.elim _ _
        have e' := congrArg one.map e
        rw [eqToHom_map] at e'
        exact eq_of_heq ((Functor.hcongr_hom (face_comp (s := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (SimplexCategory.Hom.ext_one_left _ _)) φ).symm.trans
            ((heq_of_eq e').trans (eqToHom_heq _ _ (Triangle.edge_refl X rfl).symm)))
      map_edge := fun h h' => by
        have key {i j : Fin 3} (h₀ : i ≤ j) := Functor.hcongr_hom (face_comp (Q := Q) (m := m)
          (mkOfLe_comp (SimplexCategory.mkOfLeComp _ _ _ h h') h₀)) φ
        exact Triangle.map_eq ((face (SimplexCategory.mkOfLeComp _ _ _ h h')).map φ)
          (eq_of_heq ((Triangle.comp_hom_heq _ _).trans
            ((key _).trans (Triangle.hom_comp_heq _ _).symm)))
          (eq_of_heq ((Triangle.comp_hom_heq _ _).trans
            ((key _).trans (Triangle.hom_comp_heq _ _).symm)))
          (eq_of_heq ((Triangle.comp_hom_heq _ _).trans
            ((key _).trans (Triangle.hom_comp_heq _ _).symm))) }
  map_id X := Hom.ext (by
    funext i j h
    exact (CatC.edge h).map_id X)
  map_comp φ ψ := Hom.ext (by
    funext i j h
    exact (CatC.edge h).map_comp φ ψ)

theorem hom_heq {P : Type} [Preorder P] {x y x' y' : Skeleton Q m P} {φ : x ⟶ y} {ψ : x' ⟶ y'}
    (hx : x = x') (hy : y = y')
    (h : ∀ {i j : P} (h : i ≤ j), HEq (Hom.edge φ h) (Hom.edge ψ h)) : HEq φ ψ := by
  subst hx hy
  refine heq_of_eq (Hom.ext (by
    funext i j h'
    exact eq_of_heq (h h')))

/-- The vertices, edges and triangles of the restrictions of a string. -/
theorem stringFunctor_comp (f : m ⟶ k) (s : (⦋n'⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    Images.push f ⋙ face s ⋙ stringFunctor Q k n' =
      stringFunctor Q m n ⋙ restrictFunctor f s.toOrderHom := by
  have key (X : Simplices Q n m) : ofString ((face s).obj ((Images.push f).obj X)) =
      (ofString X).restrict f s.toOrderHom := Skeleton.ext
    (funext fun i => vertex_face s ((Images.push f).obj X) i)
    (by
      funext i j h
      exact edge_face s ((Images.push f).obj X) h)
    (by
      funext i j l h h'
      exact Functor.congr_obj (face_comp (mkOfLeComp_comp s h h')) ((Images.push f).obj X))
  exact Functor.hext key fun X Y φ => hom_heq (key X) (key Y) fun h =>
    Functor.hcongr_hom (face_comp (mkOfLe_comp s h)) ((Images.push f).map φ)

variable (C : Condition) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

/-- Strings as cells, for a condition that holds for the displayed categories they represent. -/
def cellFunctor {P : Type} [Preorder P] (h : ∀ x : Skeleton Q m P, C.prop (x.represented b sc)) :
    Skeleton Q m P ⥤ C.Cell m P where
  obj x := ⟨x.represented b sc, h x⟩
  map φ := ⟨representedMap b sc φ, isVertical_representedMap b sc φ⟩
  map_id x := Subtype.ext (representedMap_id b sc x)
  map_comp φ ψ := Subtype.ext (representedMap_comp b sc φ ψ)

theorem restrictFunctor_cellFunctor {P P' : Type} [Preorder P] [Preorder P'] (f : m ⟶ k)
    (t : P' →o P) (h : ∀ x : Skeleton Q m P, C.prop (x.represented b sc))
    (h' : ∀ x : Skeleton Q k P', C.prop (x.represented b sc)) :
    restrictFunctor f t ⋙ cellFunctor C b sc h' = cellFunctor C b sc h ⋙ C.restrictCell f t := by
  have cell_ext {W W' : C.Cell k P'} (h : W.val = W'.val) : W = W' := by
    cases W
    cases W'
    cases h
    rfl
  have hom_heq {W₁ W₂ W₁' W₂' : C.Cell k P'} {F : W₁ ⟶ W₂} {G : W₁' ⟶ W₂'} (h₁ : W₁.val = W₁'.val)
      (h₂ : W₂.val = W₂'.val) (h : HEq F.1 G.1) : HEq F G := by
    obtain rfl := cell_ext h₁
    obtain rfl := cell_ext h₂
    exact heq_of_eq (Subtype.ext (eq_of_heq h))
  exact Functor.hext (fun x => cell_ext (x.represented_restrict b sc f t)) fun x y φ =>
    hom_heq (x.represented_restrict b sc f t) (y.represented_restrict b sc f t)
      (representedMap_restrict b sc φ f t)

end Skeleton

/-- Two commutative squares of functors, pasted. -/
theorem comp_eq_of_squares {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* D] [Category* D'] {F : A ⥤ A'} {S : A ⥤ B} {S' : A' ⥤ B'}
    {G : B ⥤ B'} {T : B ⥤ D} {T' : B' ⥤ D'} {H : D ⥤ D'} (h : F ⋙ S' = S ⋙ G)
    (h' : G ⋙ T' = T ⋙ H) : F ⋙ S' ⋙ T' = (S ⋙ T) ⋙ H :=
  (congrArg (· ⋙ T') h).trans (congrArg (S ⋙ ·) h')

section

variable (C : Condition) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))
  (h : ∀ {m : SegalGamma} {P : Type} [Preorder P] (x : Skeleton Q m P), C.prop (x.represented b sc))

/-- Strings of 1-morphisms as cells. -/
def stringCell (p : SegalGamma × SimplexCategoryᵒᵖ) : Q.obj p ⥤ C.cellDiagram.obj p :=
  Images.lift p.1 ((Functor.curry.obj Q).flip.obj p.2) ⋙
    Skeleton.stringFunctor Q p.1 p.2.unop.len ⋙ Skeleton.cellFunctor C b sc h

theorem map_stringCell {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p') :
    (Q.map f).toFunctor ⋙ stringCell C b sc h p' =
      stringCell C b sc h p ⋙ (C.cellDiagram.map f).toFunctor :=
  comp_eq_of_squares (map_lift f) (comp_eq_of_squares (Skeleton.stringFunctor_comp f.1 f.2.unop)
    (Skeleton.restrictFunctor_cellFunctor C b sc f.1 f.2.unop.toOrderHom h h))

end

end FurtherProofs.CatC

end
