import Canon.HigherFusion.Ribbon.Proofs.LevelFunctors
import Canon.Lemmas.HigherFusion.Ribbon.AlongInvariance

/-!
# Comparisons of products given at vertices

A simplicial object of simplicial spaces presents a simplicial object of Segal spaces `X` if it
maps to it by weak equivalences of all levels.  When a functor out of the homotopy category of
the level `1` is read through level data, comparisons of the tensor product with the composite
edge are given by isomorphisms at the vertices of the level `2` that commute with the values of
the data at arrows and edges, and their equations hold as soon as they hold at vertices.

## Main definitions

* `HigherFusion.Ribbon.VertexProduct`, `HigherFusion.Ribbon.VertexUnit`: the isomorphisms at
  vertices.
* `HigherFusion.Ribbon.Presented`: the functor with its reading.

## Main results

* `HigherFusion.Ribbon.Presented.exists_productAlong`, `exists_unitAlong`: the comparisons.
* `HigherFusion.Ribbon.Presented.isAssociator`, `isLeftUnitor`, `isRightUnitor`: their equations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion.Ribbon

variable {C : Type} [SmallCategory C] [MonoidalCategory C]
  {P : SimplicialObject (SimplicialObject SSet.{0})}

/-- The image of a vertex under an operator. -/
abbrev vertexMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : ((P.obj n) _⦋0⦌) _⦋0⦌) :
    ((P.obj m) _⦋0⦌) _⦋0⦌ :=
  ((P.map θ).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The image of an arrow under an operator. -/
abbrev arrowMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a : ((P.obj n) _⦋1⦌) _⦋0⦌) :
    ((P.obj m) _⦋1⦌) _⦋0⦌ :=
  ((P.map θ).app (op ⦋1⦌)).app (op ⦋0⦌) a

/-- The morphism of level data at the image of an arrow. -/
abbrev arrowValue {n m : SimplexCategoryᵒᵖ} (D : LevelData (P.obj m) C) (θ : n ⟶ m)
    (a : ((P.obj n) _⦋1⦌) _⦋0⦌) :
    D.obj (vertexMap θ (edgeSource (P.obj n) a)) ⟶ D.obj (vertexMap θ (edgeTarget (P.obj n) a)) :=
  D.hom (arrowMap θ a) (edgeSource_map (P.map θ) a) (edgeTarget_map (P.map θ) a)

/-- The isomorphism of level data at the image of an edge. -/
abbrev edgeValue {n m : SimplexCategoryᵒᵖ} (D : LevelData (P.obj m) C) (θ : n ⟶ m)
    {x y : ((P.obj n) _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    D.obj (vertexMap θ x) ⟶ D.obj (vertexMap θ y) :=
  (D.iso (g.map ((P.map θ).app (op ⦋0⦌)))).hom

/-- The operator selecting a face. -/
abbrev faceOp {n : ℕ} (i : Fin (n + 2)) :
    op (SimplexCategory.mk (n + 1)) ⟶ op (SimplexCategory.mk n) :=
  (SimplexCategory.δ i).op

/-- The operator selecting a degeneracy. -/
abbrev degenOp {n : ℕ} (i : Fin (n + 1)) :
    op (SimplexCategory.mk n) ⟶ op (SimplexCategory.mk (n + 1)) :=
  (SimplexCategory.σ i).op

/-- A square of products conjugated by isomorphisms at its corners. -/
theorem product_square {A A' B B' T T' a a' b b' c c' : C} (ra : A ≅ a) (ra' : A' ≅ a')
    (rb : B ≅ b) (rb' : B' ≅ b') (rc : T ≅ c) (rc' : T' ≅ c') (p : a ⊗ b ≅ c) (p' : a' ⊗ b' ≅ c')
    {ga : a ⟶ a'} {gb : b ⟶ b'} {gc : c ⟶ c'} (h : (ga ⊗ₘ gb) ≫ p'.hom = p.hom ≫ gc)
    {u : A ⟶ A'} {v : B ⟶ B'} {w : T ⟶ T'} (hu : u = ra.hom ≫ ga ≫ ra'.inv)
    (hv : v = rb.hom ≫ gb ≫ rb'.inv) (hw : w = rc.hom ≫ gc ≫ rc'.inv) :
    (u ⊗ₘ v) ≫ ((ra' ⊗ᵢ rb') ≪≫ p' ≪≫ rc'.symm).hom =
      ((ra ⊗ᵢ rb) ≪≫ p ≪≫ rc.symm).hom ≫ w := by
  subst hu hv hw
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A triangle of units conjugated by isomorphisms at its corners. -/
theorem unit_square {T T' c c' : C} (rc : T ≅ c) (rc' : T' ≅ c') (p : 𝟙_ C ≅ c) (p' : 𝟙_ C ≅ c')
    {gc : c ⟶ c'} (h : p.hom ≫ gc = p'.hom) {w : T ⟶ T'} (hw : w = rc.hom ≫ gc ≫ rc'.inv) :
    𝟙 (𝟙_ C) ≫ (p' ≪≫ rc'.symm).hom = (p ≪≫ rc.symm).hom ≫ w := by
  subst hw
  simp [← h]

/-- A comparison read at its three corners. -/
theorem product_value {A B T a b c : C} (ra : A ≅ a) (rb : B ≅ b) (rc : T ≅ c) (p : a ⊗ b ≅ c) :
    (ra.hom ⊗ₘ rb.hom) ≫ p.hom = ((ra ⊗ᵢ rb) ≪≫ p ≪≫ rc.symm).hom ≫ rc.hom := by
  simp

variable (D : LevelData (P _⦋1⦌) C)

/-- **A product at vertices**: at the vertices of the level `2`, isomorphisms from the tensor
product of the values at two faces to that at the third, commuting with the values at arrows and
at edges. -/
structure VertexProduct where
  /-- The isomorphism at a vertex. -/
  iso : ∀ x : ((P _⦋2⦌) _⦋0⦌) _⦋0⦌,
    D.obj (vertexMap (faceOp 2) x) ⊗ D.obj (vertexMap (faceOp 0) x) ≅
      D.obj (vertexMap (faceOp 1) x)
  /-- They commute with the values at arrows. -/
  arrow_natural : ∀ a : ((P _⦋2⦌) _⦋1⦌) _⦋0⦌,
    (arrowValue D (faceOp 2) a ⊗ₘ arrowValue D (faceOp 0) a) ≫
        (iso (edgeTarget (P _⦋2⦌) a)).hom =
      (iso (edgeSource (P _⦋2⦌) a)).hom ≫ arrowValue D (faceOp 1) a
  /-- They commute with the values at edges. -/
  edge_natural : ∀ {x y : ((P _⦋2⦌) _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y),
    (edgeValue D (faceOp 2) g ⊗ₘ edgeValue D (faceOp 0) g) ≫ (iso y).hom =
      (iso x).hom ≫ edgeValue D (faceOp 1) g

/-- **A unit at vertices**: at the vertices of the level `0`, isomorphisms from the unit to the
value at the degenerate vertex, commuting with the values at arrows and at edges. -/
structure VertexUnit where
  /-- The isomorphism at a vertex. -/
  iso : ∀ x : ((P _⦋0⦌) _⦋0⦌) _⦋0⦌, 𝟙_ C ≅ D.obj (vertexMap (degenOp 0) x)
  /-- They commute with the values at arrows. -/
  arrow_natural : ∀ a : ((P _⦋0⦌) _⦋1⦌) _⦋0⦌,
    (iso (edgeSource (P _⦋0⦌) a)).hom ≫ arrowValue D (degenOp 0) a =
      (iso (edgeTarget (P _⦋0⦌) a)).hom
  /-- They commute with the values at edges. -/
  edge_natural : ∀ {x y : ((P _⦋0⦌) _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y),
    (iso x).hom ≫ edgeValue D (degenOp 0) g = (iso y).hom

variable {D}

/-- Equal composites of operators agree on vertices. -/
theorem vertexMap_vertexMap {a b b' c : SimplexCategory} {f : b ⟶ a} {g : c ⟶ b} {f' : b' ⟶ a}
    {g' : c ⟶ b'} (h : g ≫ f = g' ≫ f') (x : ((P.obj (op a)) _⦋0⦌) _⦋0⦌) :
    vertexMap g.op (vertexMap f.op x) = vertexMap g'.op (vertexMap f'.op x) := by
  change ((P.map f.op ≫ P.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌) x = _
  rw [← P.map_comp, ← op_comp, h, op_comp, P.map_comp]
  rfl

/-- A composite of operators that is the identity fixes every vertex. -/
theorem vertexMap_id {a b : SimplexCategory} {f : b ⟶ a} {g : a ⟶ b} (h : g ≫ f = 𝟙 a)
    (x : ((P.obj (op a)) _⦋0⦌) _⦋0⦌) : vertexMap g.op (vertexMap f.op x) = x := by
  change ((P.map f.op ≫ P.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌) x = _
  rw [← P.map_comp, ← op_comp, h, op_id, P.map_id]
  rfl

/-- The isomorphism at a vertex, between the values at named vertices. -/
def VertexProduct.at (ψ : VertexProduct D) (x : ((P _⦋2⦌) _⦋0⦌) _⦋0⦌)
    {xa xb xc : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌} (ha : vertexMap (faceOp 2) x = xa)
    (hb : vertexMap (faceOp 0) x = xb) (hc : vertexMap (faceOp 1) x = xc) :
    D.obj xa ⊗ D.obj xb ≅ D.obj xc :=
  (eqToIso (congrArg D.obj ha.symm) ⊗ᵢ eqToIso (congrArg D.obj hb.symm)) ≪≫ ψ.iso x ≪≫
    eqToIso (congrArg D.obj hc)

/-- The isomorphism of a unit at a vertex, to the value at a named vertex. -/
def VertexUnit.at (η : VertexUnit D) (x : ((P _⦋0⦌) _⦋0⦌) _⦋0⦌) {xd : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hd : vertexMap (degenOp 0) x = xd) : 𝟙_ C ≅ D.obj xd :=
  η.iso x ≪≫ eqToIso (congrArg D.obj hd)

/-- The associator at a vertex of the level `3`: the isomorphisms at its four faces. -/
def VertexProduct.AssociatorAt (ψ : VertexProduct D) (x : ((P _⦋3⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  let face : Fin 4 → ((P _⦋2⦌) _⦋0⦌) _⦋0⦌ := fun i => vertexMap (faceOp i) x
  (α_ (D.obj (vertexMap (faceOp 2) (face 3))) (D.obj (vertexMap (faceOp 0) (face 3)))
        (D.obj (vertexMap (faceOp 0) (face 1)))).hom ≫
      (D.obj (vertexMap (faceOp 2) (face 3)) ◁
        (ψ.at (face 0) (xa := vertexMap (faceOp 0) (face 3)) (xb := vertexMap (faceOp 0) (face 1))
          (xc := vertexMap (faceOp 0) (face 2)) (vertexMap_vertexMap (by decide) x)
          (vertexMap_vertexMap (by decide) x) (vertexMap_vertexMap (by decide) x)).hom) ≫
      (ψ.at (face 2) (xa := vertexMap (faceOp 2) (face 3)) (vertexMap_vertexMap (by decide) x)
        rfl rfl).hom =
    ((ψ.at (face 3) rfl rfl rfl).hom ▷ D.obj (vertexMap (faceOp 0) (face 1))) ≫
      (ψ.at (face 1) (xa := vertexMap (faceOp 1) (face 3)) (xc := vertexMap (faceOp 1) (face 2))
        (vertexMap_vertexMap (by decide) x) rfl (vertexMap_vertexMap (by decide) x)).hom

/-- The left unit law at a vertex of the level `1`. -/
def VertexProduct.LeftUnitorAt (ψ : VertexProduct D) (η : VertexUnit D)
    (x : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  (λ_ (D.obj x)).hom = ((η.at (vertexMap (faceOp 1) x) rfl).hom ⊗ₘ 𝟙 (D.obj x)) ≫
    (ψ.at (vertexMap (degenOp 0) x) (vertexMap_vertexMap (by decide) x)
      (vertexMap_id (by decide) x) (vertexMap_id (by decide) x)).hom

/-- The right unit law at a vertex of the level `1`. -/
def VertexProduct.RightUnitorAt (ψ : VertexProduct D) (η : VertexUnit D)
    (x : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  (ρ_ (D.obj x)).hom = (𝟙 (D.obj x) ⊗ₘ (η.at (vertexMap (faceOp 0) x) rfl).hom) ≫
    (ψ.at (vertexMap (degenOp 1) x) (vertexMap_id (by decide) x)
      (vertexMap_vertexMap (by decide) x) (vertexMap_id (by decide) x)).hom

/-- The image of the morphism at an edge of objects under a map is that at the image edge. -/
theorem map_pathMor {X X' : SimplicialObject SSet.{0}} (φ : X ⟶ X') {x y : (X _⦋0⦌) _⦋0⦌}
    (g : SSet.Edge x y) :
    (hoCat.map (NUpleSimplicialSpace.ofSimplicial.map φ)).map (LevelData.pathMor g) =
      LevelData.pathMor (g.map (φ.app (op ⦋0⦌))) := by
  obtain ⟨_, _, h⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq
    (X := NUpleSimplicialSpace.ofSimplicial.obj X) (x := x) (y := y)
    (NUpleSimplicialSpace.ofSimplicial.map φ) (edgePath g)
    ((edgePath_zero g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm))
    ((edgePath_one g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm))
  exact h.trans ((LevelData.homOfPath_congr rfl rfl (SSet.yonedaEquiv_symm_comp _ _) _ _ _ _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

variable {X : SimplicialObject (NUpleSimplicialSpace.{0} (0 + 1))}
  (ι : P ⋙ NUpleSimplicialSpace.ofSimplicial ⟶ X)

/-- The maps out of the levels commute with the operators, on homotopy categories. -/
theorem hoCat_map_presentation {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    hoCat.map (ι.app n) ⋙ hoCat.map (X.map θ) =
      hoCat.map (NUpleSimplicialSpace.ofSimplicial.map (P.map θ)) ⋙ hoCat.map (ι.app m) :=
  (hoCat.map_comp _ _).symm.trans
    ((congrArg hoCat.map (ι.naturality θ).symm).trans (hoCat.map_comp _ _))

/-- An operator sends the image of a vertex to the image of its image. -/
theorem map_imageObj {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : ((P.obj n) _⦋0⦌) _⦋0⦌) :
    (hoCat.map (X.map θ)).obj (imageObj (ι.app n) x) = imageObj (ι.app m) (vertexMap θ x) :=
  Functor.congr_obj (hoCat_map_presentation ι θ)
    (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj (P.obj n)) x)

/-- A functor out of the homotopy category of the level `1` read through level data. -/
structure Presented (D : LevelData (P _⦋1⦌) C) (G : hoCat (X _⦋1⦌) ⥤ C) where
  /-- The reading at the images of vertices. -/
  reading : ∀ x, G.obj (imageObj (ι.app (op ⦋1⦌)) x) ≅ D.obj x
  /-- The reading at arrows. -/
  map_arrowMor : ∀ {x y} (a : ((P _⦋1⦌) _⦋1⦌) _⦋0⦌) (hs : edgeSource (P _⦋1⦌) a = x)
    (ht : edgeTarget (P _⦋1⦌) a = y),
    G.map ((hoCat.map (ι.app (op ⦋1⦌))).map (LevelData.arrowMor a hs ht)) =
      (reading x).hom ≫ D.hom a hs ht ≫ (reading y).inv
  /-- The reading at edges. -/
  map_pathMor : ∀ {x y : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y),
    G.map ((hoCat.map (ι.app (op ⦋1⦌))).map (LevelData.pathMor g)) =
      (reading x).hom ≫ (D.iso g).hom ≫ (reading y).inv

namespace Presented

variable {ι} {G : hoCat (X _⦋1⦌) ⥤ C} (R : Presented ι D G)

/-- The reading at an object named as the image of a vertex. -/
def value {w : hoCat (X _⦋1⦌)} {y : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : w = imageObj (ι.app (op ⦋1⦌)) y) :
    G.obj w ≅ D.obj y :=
  G.mapIso (eqToIso h) ≪≫ R.reading y

omit [MonoidalCategory C] in
/-- The reading of the image of an arrow under an operator. -/
theorem map_map_arrowMor {n : SimplexCategoryᵒᵖ} (θ : n ⟶ op ⦋1⦌)
    (a : ((P.obj n) _⦋1⦌) _⦋0⦌) :
    G.map ((hoCat.map (X.map θ)).map
        ((hoCat.map (ι.app n)).map (LevelData.arrowMor a rfl rfl))) =
      (R.value (map_imageObj ι θ _)).hom ≫ arrowValue D θ a ≫
        (R.value (map_imageObj ι θ _)).inv := by
  have h := Functor.congr_hom (hoCat_map_presentation ι θ)
    (LevelData.arrowMor (X := P.obj n) a rfl rfl)
  simp only [Functor.comp_map] at h
  rw [h, LevelData.map_arrowMor (P.map θ) a rfl rfl rfl rfl rfl (edgeSource_map (P.map θ) a)
    (edgeTarget_map (P.map θ) a)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp, eqToHom_map]
  erw [R.map_arrowMor]
  simp only [value, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    eqToIso.hom, eqToIso.inv, eqToHom_map, Category.assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

omit [MonoidalCategory C] in
/-- The reading of the image of an edge under an operator. -/
theorem map_map_pathMor {n : SimplexCategoryᵒᵖ} (θ : n ⟶ op ⦋1⦌)
    {x y : ((P.obj n) _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    G.map ((hoCat.map (X.map θ)).map ((hoCat.map (ι.app n)).map (LevelData.pathMor g))) =
      (R.value (map_imageObj ι θ x)).hom ≫ edgeValue D θ g ≫
        (R.value (map_imageObj ι θ y)).inv := by
  have h := Functor.congr_hom (hoCat_map_presentation ι θ) (LevelData.pathMor (X := P.obj n) g)
  simp only [Functor.comp_map] at h
  rw [h, Ribbon.map_pathMor (P.map θ) g]
  simp only [Functor.map_comp, eqToHom_map]
  erw [R.map_pathMor]
  simp only [value, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    eqToIso.hom, eqToIso.inv, eqToHom_map, Category.assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The comparison at the images of vertices given by a product at vertices. -/
def productIso (ψ : VertexProduct D) (x : ((P _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    ((hoCat.map (X.δ 2)).prod' (hoCat.map (X.δ 0)) ⋙ G.prod G ⋙ tensor C).obj
        (imageObj (ι.app (op ⦋2⦌)) x) ≅
      (hoCat.map (X.δ 1) ⋙ G).obj (imageObj (ι.app (op ⦋2⦌)) x) :=
  (R.value (map_imageObj ι (faceOp 2) x) ⊗ᵢ R.value (map_imageObj ι (faceOp 0) x)) ≪≫ ψ.iso x ≪≫
    (R.value (map_imageObj ι (faceOp 1) x)).symm

/-- The comparison at the images of vertices given by a unit at vertices. -/
def unitIso (η : VertexUnit D) (x : ((P _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    ((Functor.const (hoCat (X _⦋0⦌))).obj (𝟙_ C)).obj (imageObj (ι.app (op ⦋0⦌)) x) ≅
      (hoCat.map (X.σ (0 : Fin 1)) ⋙ G).obj (imageObj (ι.app (op ⦋0⦌)) x) :=
  η.iso x ≪≫ (R.value (map_imageObj ι (degenOp 0) x)).symm

section Existence

variable [∀ n K, SSet.KanComplex ((X.obj n).obj K)]
  (hι : ∀ n K, IsWeakEquivalence ((ι.app n).app K))
  (hX : ∀ n, IsSegalSpace (X.obj n).zeroSlice)

include hι hX in
/-- **A product at vertices gives a comparison along the functor.** -/
theorem exists_productAlong (ψ : VertexProduct D) :
    ∃ τ : ProductAlong G, ∀ x, τ.app (imageObj (ι.app (op ⦋2⦌)) x) = R.productIso ψ x :=
  (existsUnique_natIso (ι.app (op ⦋2⦌)) (hι _) (hX _) (R.productIso ψ)
    (fun {x y} a hs ht => by
      subst hs ht
      exact product_square _ _ _ _ _ _ _ _ (ψ.arrow_natural a)
        (R.map_map_arrowMor (faceOp 2) a) (R.map_map_arrowMor (faceOp 0) a)
        (R.map_map_arrowMor (faceOp 1) a))
    fun {x y} g => product_square _ _ _ _ _ _ _ _ (ψ.edge_natural g)
      (R.map_map_pathMor (faceOp 2) g) (R.map_map_pathMor (faceOp 0) g)
      (R.map_map_pathMor (faceOp 1) g)).exists

include hι hX in
/-- **A unit at vertices gives a comparison along the functor.** -/
theorem exists_unitAlong (η : VertexUnit D) :
    ∃ ε : UnitAlong G, ∀ x, ε.app (imageObj (ι.app (op ⦋0⦌)) x) = R.unitIso η x :=
  (existsUnique_natIso (ι.app (op ⦋0⦌)) (hι _) (hX _) (R.unitIso η)
    (fun {x y} a hs ht => by
      subst hs ht
      exact unit_square _ _ _ _ (η.arrow_natural a) (R.map_map_arrowMor (degenOp 0) a))
    fun {x y} g => unit_square _ _ _ _ (η.edge_natural g)
      (R.map_map_pathMor (degenOp 0) g)).exists

end Existence

variable {τ : ProductAlong G} {ψ : VertexProduct D}
  (hτ : ∀ x, τ.app (imageObj (ι.app (op ⦋2⦌)) x) = R.productIso ψ x)

include hτ in
/-- **The value of the comparison at the image of a vertex.** -/
theorem at_image {t : hoCat (X _⦋2⦌)} {x : ((P _⦋2⦌) _⦋0⦌) _⦋0⦌}
    (ht : t = imageObj (ι.app (op ⦋2⦌)) x) {a b c : hoCat (X _⦋1⦌)}
    {ha : a = (hoCat.map (X.δ 2)).obj t} {hb : b = (hoCat.map (X.δ 0)).obj t}
    {hc : (hoCat.map (X.δ 1)).obj t = c} {xa xb xc : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hxa : vertexMap (faceOp 2) x = xa) (hxb : vertexMap (faceOp 0) x = xb)
    (hxc : vertexMap (faceOp 1) x = xc) (ea : a = imageObj (ι.app (op ⦋1⦌)) xa)
    (eb : b = imageObj (ι.app (op ⦋1⦌)) xb) (ec : c = imageObj (ι.app (op ⦋1⦌)) xc) :
    ((R.value ea).hom ⊗ₘ (R.value eb).hom) ≫ (ψ.at x hxa hxb hxc).hom =
      τ.at t ha hb hc ≫ (R.value ec).hom := by
  subst ht hxa hxb hxc ha hb hc
  have h : τ.hom.app (imageObj (ι.app (op ⦋2⦌)) x) = (R.productIso ψ x).hom :=
    congrArg Iso.hom (hτ x)
  simp only [ProductAlong.at, VertexProduct.at, h, eqToHom_refl, eqToIso_refl,
    CategoryTheory.Functor.map_id, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom_id,
    Category.id_comp, Category.comp_id]
  refine (product_value (R.value ea) (R.value eb) (R.value ec) (ψ.iso x)).trans ?_
  exact congrArg (· ≫ (R.value ec).hom) (Category.comp_id (R.productIso ψ x).hom).symm

variable {ε : UnitAlong G} {η : VertexUnit D}
  (hε : ∀ x, ε.app (imageObj (ι.app (op ⦋0⦌)) x) = R.unitIso η x)

include hε in
/-- **The value of the unit at the image of a vertex.** -/
theorem app_image {t : hoCat (X _⦋0⦌)} {x : ((P _⦋0⦌) _⦋0⦌) _⦋0⦌}
    (ht : t = imageObj (ι.app (op ⦋0⦌)) x) {xd : ((P _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hxd : vertexMap (degenOp 0) x = xd)
    (ed : (hoCat.map (X.σ (0 : Fin 1))).obj t = imageObj (ι.app (op ⦋1⦌)) xd) :
    (η.at x hxd).hom = ε.hom.app t ≫ (R.value ed).hom := by
  subst ht hxd
  have h : ε.hom.app (imageObj (ι.app (op ⦋0⦌)) x) = (R.unitIso η x).hom :=
    congrArg Iso.hom (hε x)
  simp only [VertexUnit.at, h, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))).symm

/-- Composite operators on images of vertices. -/
theorem map_map_imageObj {n m k : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (θ' : m ⟶ k)
    (x : ((P.obj n) _⦋0⦌) _⦋0⦌) :
    (hoCat.map (X.map θ')).obj ((hoCat.map (X.map θ)).obj (imageObj (ι.app n) x)) =
      imageObj (ι.app k) (vertexMap θ' (vertexMap θ x)) :=
  (congrArg (hoCat.map (X.map θ')).obj (map_imageObj ι θ x)).trans (map_imageObj ι θ' _)

variable [∀ n K, SSet.KanComplex ((X.obj n).obj K)]
  (hι : ∀ n K, IsWeakEquivalence ((ι.app n).app K))

include hι hτ in
/-- **The associator holds when it does at vertices.** -/
theorem isAssociator (h : ∀ x, ψ.AssociatorAt x) : τ.IsAssociator :=
  τ.isAssociator_of_iso fun t => by
    obtain ⟨x, hx⟩ := exists_obj_iso (ι.app (op ⦋3⦌)) (hι _) t
    have m : ∀ i j, (hoCat.map (X.δ j)).obj ((hoCat.map (X.δ i)).obj
        (imageObj (ι.app (op ⦋3⦌)) x)) = _ := fun i j => map_map_imageObj (faceOp i) (faceOp j) x
    exact ⟨_, hx, associativity_of_squares (gx := (R.value (m 2 1)).hom)
      (R.at_image hτ (map_imageObj ι (faceOp 0) x) _ _ _ (m 3 0) (m 1 0) (m 2 0))
      (R.at_image hτ (map_imageObj ι (faceOp 2) x) _ _ _ (m 3 2) (m 2 0) (m 2 1))
      (R.at_image hτ (map_imageObj ι (faceOp 3) x) _ _ _ (m 3 2) (m 3 0) (m 3 1))
      (R.at_image hτ (map_imageObj ι (faceOp 1) x) _ _ _ (m 3 1) (m 1 0) (m 2 1))
      (h x)⟩

include hι hτ hε in
/-- **The left unit law holds when it does at vertices.** -/
theorem isLeftUnitor (h : ∀ x, ψ.LeftUnitorAt η x) : τ.IsLeftUnitor ε :=
  τ.isLeftUnitor_of_iso fun w => by
    obtain ⟨x, hx⟩ := exists_obj_iso (ι.app (op ⦋1⦌)) (hι _) w
    exact ⟨_, hx, left_unit_of_squares
      (R.app_image hε (map_imageObj ι (faceOp 1) x) _
        (map_map_imageObj (faceOp 1) (degenOp 0) x))
      (R.at_image hτ (map_imageObj ι (degenOp 0) x) _ _ _
        (map_map_imageObj (faceOp 1) (degenOp 0) x) rfl rfl)
      (h x)⟩

include hι hτ hε in
/-- **The right unit law holds when it does at vertices.** -/
theorem isRightUnitor (h : ∀ x, ψ.RightUnitorAt η x) : τ.IsRightUnitor ε :=
  τ.isRightUnitor_of_iso fun w => by
    obtain ⟨x, hx⟩ := exists_obj_iso (ι.app (op ⦋1⦌)) (hι _) w
    exact ⟨_, hx, right_unit_of_squares
      (R.app_image hε (map_imageObj ι (faceOp 0) x) _
        (map_map_imageObj (faceOp 0) (degenOp 0) x))
      (R.at_image hτ (map_imageObj ι (degenOp 1) x) _ _ _ rfl
        (map_map_imageObj (faceOp 0) (degenOp 0) x) rfl)
      (h x)⟩

end Presented

end HigherFusion.Ribbon

end
