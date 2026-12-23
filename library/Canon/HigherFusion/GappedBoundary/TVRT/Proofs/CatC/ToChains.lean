/-
The map of a 1-uple simplicial space to the nerve of its homotopy category.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.CellChain

/-!
# The map to the nerve of the homotopy category

Every 1-uple simplicial space maps naturally to the nerve of its homotopy category, and on homotopy
categories this is the equivalence of a category with the homotopy category of its nerve.

## Main definitions

* `FurtherProofs.CatC.toChains`: the map.

## Main results

* `FurtherProofs.CatC.hoCat_map_toChains`: its functor of homotopy categories.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  FusionFieldTheory.RotationSphere BraidedDualizability.BrTensModel.Universe

universe u

noncomputable section

namespace FurtherProofs.CatC

section Iso

variable {A : Cat.{u, u}} {a b : A} (i : a ≅ b)

/-- The path of objects of an isomorphism. -/
def isoPath : Δ[1] ⟶ (chainNerve.obj A).zeroSlice _⦋0⦌ :=
  (SSet.yonedaEquiv (X := nerve (Core (ComposableArrows A 0)))).symm (ComposableArrows.mk₁
    (Core.isoMk (x := ⟨ComposableArrows.mk₀ a⟩) (y := ⟨ComposableArrows.mk₀ b⟩)
      (ComposableArrows.isoMk₀ i)).hom)

theorem isoPath_ends :
    intervalVertex 0 ≫ isoPath i = SSet.const ((chainNerve.obj A).objZero (chainVertex a)) ∧
      intervalVertex 1 ≫ isoPath i = SSet.const ((chainNerve.obj A).objZero (chainVertex b)) :=
  ⟨intervalVertex_comp_symm (S := (chainNerve.obj A).zeroSlice _⦋0⦌) _ 0
      (ComposableArrows.ext₀ rfl),
    intervalVertex_comp_symm (S := (chainNerve.obj A).zeroSlice _⦋0⦌) _ 1
      (ComposableArrows.ext₀ rfl)⟩

/-- The morphism of the path of an isomorphism is the class of the isomorphism. -/
theorem homOfPath_isoPath (h₀ h₁) :
    hoCat.homOfPath (X := chainNerve.obj A) (x := chainVertex a) (y := chainVertex b)
      (isoPath i) h₀ h₁ = (toHoCat A).map i.hom := by
  let N := chainNerve.obj A
  let τ : ComposableArrows (Core (ComposableArrows A 1)) 1 := ComposableArrows.mk₁
    (Core.isoMk (x := ⟨ComposableArrows.mk₁ (𝟙 a)⟩) (y := ⟨ComposableArrows.mk₁ i.hom⟩)
      (ComposableArrows.isoMk₁ (Iso.refl a) i)).hom
  let η : Δ[1] ⟶ N.zeroSlice _⦋1⦌ :=
    (SSet.yonedaEquiv (X := nerve (Core (ComposableArrows A 1)))).symm τ
  let e : ComposableArrows (Core (ComposableArrows A 1)) 0 :=
    ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ (𝟙 a)⟩
  let e' : ComposableArrows (Core (ComposableArrows A 1)) 0 :=
    ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ i.hom⟩
  have hη₀ : intervalVertex 0 ≫ η = SSet.const (X := Δ[0]) (Y := N.zeroSlice _⦋1⦌) e :=
    intervalVertex_comp_symm (S := N.zeroSlice _⦋1⦌) τ 0 (ComposableArrows.ext₀ rfl)
  have hη₁ : intervalVertex 1 ≫ η = SSet.const (X := Δ[0]) (Y := N.zeroSlice _⦋1⦌) e' :=
    intervalVertex_comp_symm (S := N.zeroSlice _⦋1⦌) τ 1 (ComposableArrows.ext₀ rfl)
  have hp : η ≫ N.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (N.objZero (chainVertex a)) := by
    have h : (N.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) τ =
        (N.zeroSlice _⦋0⦌).σ 0 (N.objZero (chainVertex a)) := path_ext rfl rfl HEq.rfl
    refine (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
      ((SSet.stdSimplex.σ_comp_yonedaEquiv_symm _ 0).symm.trans ?_))
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hq : η ≫ N.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = isoPath i := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact path_ext rfl rfl HEq.rfl
  have k := homOfPath_comp_homOfEdge η hη₀ hη₁ hp hq (s := chainVertex a) (t := chainVertex a)
    (x := chainVertex a) (y := chainVertex b) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    (SSet.comp_const _ _) (SSet.comp_const _ _) h₀ h₁
  rw [homOfPath_const_eq, Category.id_comp] at k
  exact (((homOfEdge_eq (f := i.hom) _ _ rfl).symm.trans k).trans ((congrArg (· ≫ _)
    ((homOfEdge_eq (f := 𝟙 a) _ _ rfl).trans ((toHoCat A).map_id a))).trans
      (Category.id_comp _))).symm

end Iso

variable (X : NUpleSimplicialSpace.{u} 1)

/-- The levels of a 1-uple simplicial space as chains in its homotopy category. -/
def levelChains (a : SimplexCategory) :
    X.zeroSlice.obj (op a) ⟶ nerve (Core (ComposableArrows (hoCat X) a.len)) where
  app b := ↾fun σ => cellChain (b := b.unop) σ
  naturality b b' g := by
    ext σ
    have h : cell X.zeroSlice (b := b.unop) σ (𝟙 a) g.unop = (X.zeroSlice.obj (op a)).map g σ := by
      rw [cell, op_id, X.zeroSlice.map_id]
      rfl
    exact (congrArg cellChain h).symm.trans (cellChain_cell σ (𝟙 a) g.unop)

theorem levelChains_naturality {a a' : SimplexCategory} (f : a' ⟶ a) :
    X.zeroSlice.map f.op ≫ levelChains X a' =
      levelChains X a ≫ nerveMap (restrictChains (Cat.of (hoCat X)) f).core := by
  ext b σ
  have h : cell X.zeroSlice (b := b.unop) σ f (𝟙 b.unop) = (X.zeroSlice.map f.op).app b σ := by
    rw [cell, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg cellChain h).symm.trans (cellChain_cell σ f (𝟙 b.unop))

/-- A multi-index of length one is the list of its entry. -/
def firstEntry (K : Fin 1 → SimplexCategory) : (consFunctor 0).obj (K 0, zeroIndex 0) ⟶ K :=
  fun j => Fin.cases (motive := fun j => (consFunctor 0).obj (K 0, zeroIndex 0) j ⟶ K j)
    (𝟙 (K 0)) (fun j => j.elim0) j

theorem comp_firstEntry {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (θ : K ⟶ K') :
    X.map θ ≫ X.map (firstEntry K'.unop).op =
      X.map (firstEntry K.unop).op ≫ X.zeroSlice.map (θ.unop 0).op := by
  have h : firstEntry K'.unop ≫ θ.unop = (consFunctor 0).map ((θ.unop 0, 𝟙 _) :
      ((K'.unop 0, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
        (K.unop 0, zeroIndex 0)) ≫ firstEntry K.unop := by
    funext j
    refine Fin.cases ?_ (fun j => j.elim0) j
    exact (Category.id_comp (θ.unop 0)).trans (Category.comp_id (θ.unop 0)).symm
  exact (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj h)).trans
    (X.map_comp (firstEntry K.unop).op _))

/-- The map of a 1-uple simplicial space to the nerve of its homotopy category. -/
def toChains : 𝟭 (NUpleSimplicialSpace.{u} 1) ⟶ hoCatFunctor 0 ⋙ chainNerve where
  app X :=
    { app := fun K => X.map (firstEntry K.unop).op ≫ levelChains X (K.unop 0)
      naturality := fun K K' θ => by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_firstEntry X θ)).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (levelChains_naturality X (θ.unop 0))).trans (Category.assoc _ _ _).symm) }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun K => ?_)
    have h : levelChains X (K.unop 0) ≫ nerveMap (chainsFunctor ((hoCatFunctor 0).map φ)
        (𝟙 (K.unop 0))).core = (levelsMap φ).app (op (K.unop 0)) ≫ levelChains Y (K.unop 0) := by
      ext b σ
      exact (cellChain_levelsMap (b := b.unop) σ φ).symm
    refine Eq.trans ?_ ((congrArg (X.map (firstEntry K.unop).op ≫ ·) h).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ levelChains Y (K.unop 0)) (φ.naturality (firstEntry K.unop).op).symm

variable {X}

/-- The levels of the map to the nerve of the homotopy category. -/
theorem levelsMap_toChains (a : SimplexCategory) :
    (levelsMap (toChains.app X)).app (op a) = levelChains X a := by
  have h : firstEntry ((consFunctor 0).obj (a, zeroIndex 0)) = 𝟙 _ :=
    funext fun j => Fin.cases (motive := fun j => firstEntry ((consFunctor 0).obj
      (a, zeroIndex 0)) j = 𝟙 ((consFunctor 0).obj (a, zeroIndex 0) j)) rfl (fun j => j.elim0) j
  exact (congrArg (· ≫ levelChains X a) ((congrArg (fun f => X.map (Quiver.Hom.op f)) h).trans
    (X.map_id _))).trans (Category.id_comp _)

theorem cellObj_eq {a b : SimplexCategory} {σ : (X.zeroSlice.obj (op a)).obj (op b)}
    {j : Fin (b.len + 1)} {i : Fin (a.len + 1)} {x : X.Obj}
    (h : cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i) (SimplexCategory.const ⦋0⦌ b j) =
      X.objZero x) : cellObj σ j i = x :=
  (congrArg (objOf X) h).trans (objOf_objZero X x)

/-- A simplex as its own cell. -/
private theorem cell_eq_self {a b : SimplexCategory} (σ : (X.zeroSlice.obj (op a)).obj (op b))
    {f : a ⟶ a} {g : b ⟶ b} (hf : f = 𝟙 a) (hg : g = 𝟙 b) : cell X.zeroSlice σ f g = σ := by
  subst hf hg
  rw [cell, op_id, op_id, X.zeroSlice.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Cells of points. -/
private theorem cell_const {a p : SimplexCategory} (σ : (X.zeroSlice.obj (op a)).obj (op ⦋0⦌))
    (f : p ⟶ a) : cell X.zeroSlice σ f (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) =
      (X.zeroSlice.map f.op).app (op ⦋0⦌) σ := by
  rw [cell, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- Cells of simplices of objects. -/
private theorem const_cell {b q : SimplexCategory} (σ : (X.zeroSlice.obj (op ⦋0⦌)).obj (op b))
    (g : q ⟶ b) : cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) g =
      (X.zeroSlice.obj (op ⦋0⦌)).map g.op σ := by
  rw [cell, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id, X.zeroSlice.map_id]
  rfl

/-- The value at an object. -/
theorem objMap_toChains (x : X.Obj) :
    objMap (toChains.app X) x = chainVertex (A := Cat.of (hoCat X)) (hoCat.mk x) := by
  refine ComposableArrows.ext₀ (F := cellChain ((X.map (firstEntry (zeroIndex 1)).op).app
    (op ⦋0⦌) x)) (congrArg Core.mk (ComposableArrows.ext₀ (congrArg hoCat.mk (cellObj_eq ?_))))
  exact (cell_eq_self _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)).trans
    (congrArg (fun f => (X.map (Quiver.Hom.op f)).app (op ⦋0⦌) x) (hom_zeroIndex_ext _ _))

/-- The value at an edge. -/
theorem cellChain_edge {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ e = X.objZero x) (ht : edgeTarget _ e = X.objZero y) :
    cellChain e = (ComposableArrows.mk₀ (⟨ComposableArrows.mk₁ (hoCat.homOfEdge e hs ht)⟩ :
      Core (ComposableArrows (hoCat X) 1))) := by
  have h₀ : cellObj e 0 0 = x := cellObj_eq ((cell_const _ _).trans hs)
  have h₁ : cellObj e 0 1 = y := cellObj_eq ((cell_const _ _).trans ht)
  exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ (congrArg hoCat.mk h₀)
    (congrArg hoCat.mk h₁) ((conj_eqToHom_iff_heq _ _ (congrArg hoCat.mk h₀)
      (congrArg hoCat.mk h₁)).2 (homOfEdge_heq h₀ h₁ (cell_eq_self e
        (SimplexCategory.Hom.ext_one_left _ _) (Subsingleton.elim _ _))
          (cellEdge_ends e 0 zero_le_one).1 (cellEdge_ends e 0 zero_le_one).2 hs ht))))

/-- The value at a path. -/
theorem comp_levelChains {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
    p ≫ levelChains X ⦋0⦌ = isoPath (A := Cat.of (hoCat X)) (a := hoCat.mk x) (b := hoCat.mk y)
      (@asIso _ _ _ _ (hoCat.homOfPath p h₀ h₁) (isIso_homOfPath p h₀ h₁)) := by
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective p
  have hw (k : Fin 2) {w : X.Obj} (h : intervalVertex k ≫ SSet.yonedaEquiv.symm g =
      SSet.const (X.objZero w)) : cellObj g k 0 = w := by
    have e := congrArg SSet.yonedaEquiv ((intervalVertex_comp_symm g k rfl).symm.trans h)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
    exact cellObj_eq ((const_cell _ _).trans e)
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact path_ext (congrArg hoCat.mk (hw 0 h₀)) (congrArg hoCat.mk (hw 1 h₁))
    (homOfPath_heq (hw 0 h₀) (hw 1 h₁) (congrArg SSet.yonedaEquiv.symm (cell_eq_self g
      (Subsingleton.elim _ _) (SimplexCategory.Hom.ext_one_left _ _)))
        (cellPath_ends g 0 zero_le_one).1 (cellPath_ends g 0 zero_le_one).2 h₀ h₁)

/-- Morphisms after equal epimorphisms agree when the composites do. -/
private theorem heq_of_comp {D : Type*} [Category D] {x y z x' y' z' : D} (hx : x = x')
    (hy : y = y') (hz : z = z') {p : x ⟶ y} {p' : x' ⟶ y'} [Epi p] (hp : p ≍ p') {f : y ⟶ z}
    {f' : y' ⟶ z'} (h : p ≫ f ≍ p' ≫ f') : f ≍ f' := by
  subst hx hy hz
  obtain rfl := eq_of_heq hp
  exact heq_of_eq ((cancel_epi p).1 (eq_of_heq h))

/-- Functors out of the homotopy category agree when they agree on objects, edges and paths. -/
theorem hoCat_ext {D : Type*} [Category D] {F G : hoCat X ⥤ D}
    (hobj : ∀ x : X.Obj, F.obj (hoCat.mk x) = G.obj (hoCat.mk x))
    (hedge : ∀ {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource _ e = X.objZero x)
      (ht : edgeTarget _ e = X.objZero y),
      F.map (hoCat.homOfEdge e hs ht) ≍ G.map (hoCat.homOfEdge e hs ht))
    (hpath : ∀ {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
      (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)),
      F.map (hoCat.homOfPath p h₀ h₁) ≍ G.map (hoCat.homOfPath p h₀ h₁)) : F = G := by
  refine hoCat.functor_ext hobj fun x y a => ?_
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ := exists_homWithPaths_eq a
  have hs := (objZero_objOf X (edgeSource _ e)).symm
  have ht := (objZero_objOf X (edgeTarget _ e)).symm
  have hp := hp₀.trans (congrArg SSet.const hs)
  have hq := hq₀.trans (congrArg SSet.const ht)
  have := isIso_homOfPath p hp hp₁
  refine heq_of_comp (hobj _) (hobj x) (hobj y) (hpath p hp hp₁) ?_
  rw [h, ← F.map_comp, ← G.map_comp, homOfPath_comp_homWithPaths e hs ht hp hp₁ hq hq₁ hp₀ hq₀,
    F.map_comp, G.map_comp]
  exact heq_comp (hobj _) (hobj _) (hobj _) (hedge e hs ht) (hpath q hq hq₁)

variable (X) in
/-- On homotopy categories the map to the nerve of the homotopy category is the equivalence. -/
theorem hoCat_map_toChains : hoCat.map (toChains.app X) = toHoCat (Cat.of (hoCat X)) := by
  have hobj (x : X.Obj) : hoCat.mk (objMap (toChains.app X) x) =
      hoCat.mk (chainVertex (A := Cat.of (hoCat X)) (hoCat.mk x)) :=
    congrArg hoCat.mk (objMap_toChains x)
  have hedge {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource _ e = X.objZero x)
      (ht : edgeTarget _ e = X.objZero y) :
      (hoCat.map (toChains.app X)).map (hoCat.homOfEdge e hs ht) ≍
        (toHoCat (Cat.of (hoCat X))).map (hoCat.homOfEdge e hs ht) := by
    obtain ⟨hs', ht', h⟩ := exists_map_homOfEdge_eq (toChains.app X) e hs ht
    have h' := (congrArg (fun f => f.app (op ⦋0⦌) e) (levelsMap_toChains (X := X) ⦋1⦌)).trans
      (cellChain_edge e hs ht)
    exact (heq_of_eq h).trans ((homOfEdge_heq (objMap_toChains x) (objMap_toChains y) h' hs' ht'
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)).trans (heq_of_eq (homOfEdge_eq
        (A := Cat.of (hoCat X)) (f := hoCat.homOfEdge e hs ht) _ _ rfl)))
  have hpath {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
      (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
      (hoCat.map (toChains.app X)).map (hoCat.homOfPath p h₀ h₁) ≍
        (toHoCat (Cat.of (hoCat X))).map (hoCat.homOfPath p h₀ h₁) := by
    obtain ⟨g₀, g₁, h⟩ := exists_map_homOfPath_eq (toChains.app X) p h₀ h₁
    have h' := (congrArg (p ≫ ·) (levelsMap_toChains (X := X) ⦋0⦌)).trans
      (comp_levelChains p h₀ h₁)
    refine (heq_of_eq h).trans ((homOfPath_heq (objMap_toChains x) (objMap_toChains y) h' g₀ g₁
      (isoPath_ends _).1 (isoPath_ends _).2).trans (heq_of_eq (homOfPath_isoPath _ _ _)))
  exact hoCat_ext hobj hedge hpath

/-- Every 1-uple simplicial space maps naturally to the nerve of its homotopy category. -/
theorem exists_toChains :
    ∃ η : 𝟭 (NUpleSimplicialSpace.{u} 1) ⟶ hoCatFunctor 0 ⋙ chainNerve,
      ∀ W, Nonempty (hoCat.map (η.app W) ≅ toHoCat (Cat.of (hoCat W))) :=
  ⟨toChains, fun W => ⟨eqToIso (hoCat_map_toChains W)⟩⟩

end FurtherProofs.CatC
