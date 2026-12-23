import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements

/-!
# The first vertex map

A chain in the category of elements of a simplicial set `X` starts at a simplex and goes on through
simplices pulled back from it, so their first vertices are vertices of the starting simplex in
increasing order: the first vertex map sends the chain to the simplex that they span. A map out of
the nerve of the category of elements, times a fixed simplicial set, is the same as a compatible
family of maps for the simplices of `X`. Over a standard simplex the first vertex map has a
section by the final faces, and the comparison with the identity fixes first vertices.

## Main definitions and results

* `CobordismGeneral.FirstVertex.firstVertex X : nerve X.Elements ⟶ X`
* `CobordismGeneral.FirstVertex.existsUnique_desc`
* `CobordismGeneral.FirstVertex.sectionMap`, `CobordismGeneral.FirstVertex.counit`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace CobordismGeneral.FirstVertex

variable {X Y : SSet.{u}}

/-- The first vertices of a chain of simplices, as vertices of the first of them. -/
def vertexMap {l : SimplexCategory} (c : ComposableArrows X.Elements l.len) :
    l ⟶ (c.obj 0).1.unop :=
  SimplexCategory.Hom.mk
    { toFun := fun i => (c.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom 0
      monotone' := fun i j hij => by
        dsimp only
        rw [show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ homOfLE hij from rfl,
          c.map_comp]
        exact (c.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom.monotone (Fin.zero_le _) }

/-- A simplex operator sends the first vertices of the restricted chain to those of the chain. -/
theorem vertexMap_whiskerLeft {l l' : SimplexCategory} (h : l' ⟶ l)
    (c : ComposableArrows X.Elements l.len) :
    vertexMap (l := l') (c.whiskerLeft h.toOrderHom.monotone.functor) ≫
        (c.map (homOfLE (Fin.zero_le (h.toOrderHom 0)))).1.unop =
      h ≫ vertexMap c := by
  ext i : 3
  change (c.map (homOfLE _)).1.unop.toOrderHom ((c.map _).1.unop.toOrderHom 0) =
    (c.map (homOfLE _)).1.unop.toOrderHom 0
  rw [show homOfLE (Fin.zero_le (h.toOrderHom i)) = homOfLE (Fin.zero_le (h.toOrderHom 0)) ≫
      homOfLE (h.toOrderHom.monotone (Fin.zero_le i)) from rfl, c.map_comp]
  rfl

/-- The first vertex map: a chain of simplices goes to the simplex spanned by their first
vertices in the first of them. -/
def firstVertex (X : SSet.{u}) : nerve X.Elements ⟶ X where
  app l := ↾fun c => X.map (vertexMap (l := l.unop) c).op (c.obj 0).2
  naturality l l' h := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change X.map (vertexMap (l := l'.unop) (c.whiskerLeft h.unop.toOrderHom.monotone.functor)).op
        (c.obj (h.unop.toOrderHom 0)).2 = X.map h (X.map (vertexMap (l := l.unop) c).op (c.obj 0).2)
    rw [← (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom 0)))).2]
    refine (X.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (X.map_comp_apply _ _ _))
    exact congrArg (fun f => X.map f (c.obj 0).2)
      (congrArg Quiver.Hom.op (vertexMap_whiskerLeft h.unop c))

/-- The map of nerves of categories of elements of a map. -/
def elementsMap (f : X ⟶ Y) : nerve X.Elements ⟶ nerve Y.Elements :=
  nerveMap (CategoryOfElements.map f)

/-- The first vertex map is natural. -/
theorem firstVertex_naturality (f : X ⟶ Y) :
    elementsMap f ≫ firstVertex Y = firstVertex X ≫ f :=
  SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c =>
    (NatTrans.naturality_apply f (vertexMap (l := l.unop) c).op (c.obj 0).2).symm

/-- An edge of the nerve of the category of elements fixes first vertices when the simplex
operator of its morphism sends `0` to `0`. -/
def FixesFirst (X : SSet.{u}) (e : (nerve X.Elements) _⦋1⦌) : Prop :=
  (ComposableArrows.hom e).1.unop.toOrderHom 0 = 0

/-- A map of simplicial sets keeps the edges that fix first vertices. -/
theorem FixesFirst.map (f : X ⟶ Y) {e : (nerve X.Elements) _⦋1⦌} (he : FixesFirst X e) :
    FixesFirst Y ((elementsMap f).app _ e) :=
  he

/-- The first vertex map sends an edge that fixes first vertices to a degenerate edge. -/
theorem firstVertex_app_of_fixesFirst {e : (nerve X.Elements) _⦋1⦌} (he : FixesFirst X e) :
    ∃ x : X _⦋0⦌, (firstVertex X).app _ e = X.σ 0 x := by
  refine ⟨X.map (SimplexCategory.const ⦋0⦌ (e.obj 0).1.unop 0).op (e.obj 0).2, ?_⟩
  change X.map (vertexMap (l := ⦋1⦌) e).op (e.obj 0).2 =
    X.map (SimplexCategory.σ 0).op (X.map _ (e.obj 0).2)
  rw [← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun f => X.map (Quiver.Hom.op f) (e.obj 0).2) ?_
  ext i : 3
  change (e.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom 0 = 0
  fin_cases i
  · exact (congrArg (fun f => f.1.unop.toOrderHom 0) (e.map_id (0 : Fin 2))).trans rfl
  · exact he

/-- Two chains of simplices agree when their dimensions and simplices do and so do the operators
of their morphisms. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ X.Elements}
    (h₁ : ∀ i, (F.obj i).1 = (G.obj i).1)
    (h₂ : ∀ i, X.map (eqToHom (h₁ i)) (F.obj i).2 = (G.obj i).2)
    (h₃ : ∀ {i j} (f : i ⟶ j), (F.map f).1 ≫ eqToHom (h₁ j) = eqToHom (h₁ i) ≫ (G.map f).1) :
    F = G := by
  have ext' : ∀ {a b : X.Elements} (p : a.1 = b.1), X.map (eqToHom p) a.2 = b.2 → a = b := by
    rintro ⟨a, x⟩ ⟨b, y⟩ p hp
    obtain rfl : a = b := p
    rw [eqToHom_refl, Functor.map_id_apply] at hp
    rw [show x = y from hp]
  have key : ∀ {a b : X.Elements} (p : a = b), (eqToHom p).1 = eqToHom (congrArg Sigma.fst p) := by
    rintro a b rfl
    rfl
  refine CategoryTheory.Functor.ext (fun i => ext' (h₁ i) (h₂ i)) fun i j f => Subtype.ext ?_
  rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, key, key, ← Category.assoc, ← h₃,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A chain of simplices as a chain of faces and degeneracies of the first of them. -/
def liftChain {l : ℕ} (c : ComposableArrows X.Elements l) :
    ComposableArrows (SSet.stdSimplex.obj (c.obj 0).1.unop : SSet.{u}).Elements l where
  obj i := ⟨(c.obj i).1, SSet.stdSimplex.objEquiv.symm (c.map (homOfLE (Fin.zero_le i))).1.unop⟩
  map {i j} f := ⟨(c.map f).1, by
    refine SSet.stdSimplex.objEquiv.injective ?_
    change (c.map f).1.unop ≫ (c.map (homOfLE (Fin.zero_le i))).1.unop =
      (c.map (homOfLE (Fin.zero_le j))).1.unop
    rw [show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ f from rfl, c.map_comp]
    rfl⟩
  map_id i := Subtype.ext (congrArg Subtype.val (c.map_id i) :)
  map_comp f g := Subtype.ext (congrArg Subtype.val (c.map_comp f g) :)

/-- The lifted chain lies over the chain. -/
theorem elementsMap_liftChain {l : SimplexCategoryᵒᵖ} (c : (nerve X.Elements).obj l) :
    (elementsMap (SSet.yonedaEquiv.symm (c.obj 0).2 : stdSimplex.obj (c.obj 0).1.unop ⟶ X)).app l
      (liftChain c) = c := by
  refine functor_ext (fun i => rfl) (fun i => ?_) fun {i j} f => ?_
  · exact (X.map_id_apply _ _).trans (c.map (homOfLE (Fin.zero_le i))).2
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The lifts of a chain and of its restriction along a simplex operator agree. -/
theorem liftChain_whiskerLeft {l l' : SimplexCategoryᵒᵖ} (h : l ⟶ l')
    (c : (nerve X.Elements).obj l) :
    (elementsMap (SSet.stdSimplex.map
        (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom 0)))).1.unop)).app l'
        (liftChain ((nerve X.Elements).map h c)) =
      (nerve _).map h (liftChain c) := by
  refine functor_ext (fun i => rfl) (fun i => ?_) fun {i j} f => ?_
  · refine (Functor.map_id_apply _ _ _).trans ?_
    refine SSet.stdSimplex.objEquiv.injective ?_
    change (c.map _).1.unop ≫ (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom 0)))).1.unop =
      (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom i)))).1.unop
    rw [show homOfLE (Fin.zero_le (h.unop.toOrderHom i)) =
        homOfLE (Fin.zero_le (h.unop.toOrderHom 0)) ≫
          homOfLE (h.unop.toOrderHom.monotone (Fin.zero_le i)) from rfl, c.map_comp]
    rfl
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The lift of a chain pushed forward along a map is the lift of the chain. -/
theorem liftChain_elementsMap (f : X ⟶ Y) {l : SimplexCategoryᵒᵖ}
    (c : (nerve X.Elements).obj l) : liftChain ((elementsMap f).app l c) = liftChain c :=
  rfl

/-- Maps out of the nerve of the category of elements, times a fixed simplicial set, are the
compatible families of maps at the simplices. -/
theorem existsUnique_desc {K E : SSet.{u}}
    (φ : ∀ {m : SimplexCategory}, X.obj (op m) →
      (nerve (SSet.stdSimplex.obj m : SSet.{u}).Elements ⊗ K ⟶ E))
    (hφ : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m) (s : X.obj (op m)),
      φ (X.map θ.op s) = elementsMap (SSet.stdSimplex.map θ) ▷ K ≫ φ s) :
    ∃! F : nerve X.Elements ⊗ K ⟶ E, ∀ (m : SimplexCategory) (s : X.obj (op m)),
      elementsMap (SSet.yonedaEquiv.symm s : stdSimplex.obj m ⟶ X) ▷ K ≫ F = φ s := by
  refine ⟨{ app := fun l => ↾fun ct => (φ (ct.1.obj 0).2).app l (liftChain ct.1, ct.2)
            naturality := fun l l' h => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_ },
    fun m s => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨d, t⟩ => ?_,
    fun F hF => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_⟩
  · change (φ (c.obj (h.unop.toOrderHom 0)).2).app l'
        (liftChain ((nerve X.Elements).map h c), K.map h t) =
      E.map h ((φ (c.obj 0).2).app l (liftChain c, t))
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ (c.obj 0).2) h
      ((liftChain c, t) : (nerve (SSet.stdSimplex.obj (c.obj 0).1.unop : SSet.{u}).Elements).obj l ×
        K.obj l))
    rw [← (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom 0)))).2]
    refine (congrArg (fun g => g.app l' (liftChain ((nerve X.Elements).map h c), K.map h t))
      (hφ (c.map (homOfLE (Fin.zero_le (h.unop.toOrderHom 0)))).1.unop (c.obj 0).2)).trans ?_
    exact congrArg (fun z => (φ (c.obj 0).2).app l' (z, K.map h t)) (liftChain_whiskerLeft h c)
  · change (φ (X.map (stdSimplex.objEquiv (d.obj 0).2).op s)).app l
        (liftChain ((elementsMap (SSet.yonedaEquiv.symm s)).app l d), t) = (φ s).app l (d, t)
    rw [hφ, liftChain_elementsMap]
    refine congrArg (fun z => (φ s).app l (z, t)) ?_
    refine Eq.trans ?_ (elementsMap_liftChain d)
    refine congrArg (fun g : stdSimplex.obj (d.obj 0).1.unop ⟶ stdSimplex.obj m =>
      (elementsMap g).app l (liftChain d)) (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)
  · refine Eq.trans ?_ (congrArg (fun g => g.app l (liftChain c, t)) (hF _ (c.obj 0).2))
    exact congrArg (fun z => F.app l (z, t)) (elementsMap_liftChain c).symm

section StdSimplex

variable (m : ℕ)

/-- The element of `Δ[m]` given by the final face at `i`. -/
def finalFace (i : Fin (m + 1)) : (Δ[m] : SSet.{u}).Elements :=
  ⟨op ⦋m - i.val⦌, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun k => ⟨i.val + k.val, by simp only [SimplexCategory.len_mk] at k ⊢; omega⟩
      monotone' := fun a b hab => by
        simp only [Fin.le_def] at hab ⊢
        omega })⟩

/-- The value of the operator of a morphism out of a final face. -/
theorem finalFace_hom_apply {i : Fin (m + 1)} {x : (Δ[m] : SSet.{u}).Elements}
    (f : finalFace m i ⟶ x) (k : Fin (x.1.unop.len + 1)) :
    i.val + (f.1.unop.toOrderHom k).val = (SSet.stdSimplex.asOrderHom x.2 k).val :=
  congrArg (fun y : (Δ[m] : SSet.{u}).obj x.1 => (SSet.stdSimplex.asOrderHom y k).val) f.2

/-- A morphism out of a final face is determined by its target. -/
instance subsingleton_finalFace_hom (i : Fin (m + 1)) (x : (Δ[m] : SSet.{u}).Elements) :
    Subsingleton (finalFace m i ⟶ x) := by
  refine ⟨fun f g => Subtype.ext (Quiver.Hom.unop_inj ?_)⟩
  ext k : 3
  exact Fin.ext (Nat.add_left_cancel
    ((finalFace_hom_apply m f k).trans (finalFace_hom_apply m g k).symm))

/-- The morphism from a final face to a simplex whose vertices it contains. -/
def fromFinalFace (i : Fin (m + 1)) (x : (Δ[m] : SSet.{u}).Elements)
    (h : i ≤ SSet.stdSimplex.asOrderHom x.2 0) : finalFace m i ⟶ x :=
  ⟨Quiver.Hom.op (V := SimplexCategory) (X := x.1.unop) (Y := ⦋m - i.val⦌)
    (SimplexCategory.Hom.mk
    { toFun := fun k => ⟨(SSet.stdSimplex.asOrderHom x.2 k).val - i.val, by
        have h₁ := (SSet.stdSimplex.asOrderHom x.2 k).isLt
        have h₂ : i.val ≤ (SSet.stdSimplex.asOrderHom x.2 k).val :=
          le_trans h ((SSet.stdSimplex.asOrderHom x.2).monotone (Fin.zero_le k))
        change _ < m - i.val + 1
        omega⟩
      monotone' := fun a b hab => by
        have := (SSet.stdSimplex.asOrderHom x.2).monotone hab
        simp only [Fin.le_def] at *
        omega }), by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext k : 3
    refine Fin.ext ?_
    have := (SSet.stdSimplex.asOrderHom x.2).monotone (Fin.zero_le k)
    have h' : i.val ≤ (SSet.stdSimplex.asOrderHom x.2 0).val := h
    change i.val + ((SSet.stdSimplex.asOrderHom x.2 k).val - i.val) =
      (SSet.stdSimplex.asOrderHom x.2 k).val
    simp only [Fin.le_def] at this
    omega⟩

/-- The first vertex of a final face. -/
theorem asOrderHom_finalFace_zero (i : Fin (m + 1)) :
    SSet.stdSimplex.asOrderHom (finalFace.{u} m i).2 0 = i :=
  Fin.ext (Nat.add_zero _)

/-- The final faces, as a functor of their first vertex. -/
def finalFaceFunctor : Fin (m + 1) ⥤ (Δ[m] : SSet.{u}).Elements where
  obj := finalFace m
  map {i j} f := fromFinalFace m i (finalFace m j)
    ((leOfHom f).trans (asOrderHom_finalFace_zero.{u} m j).symm.le)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The first vertex of a simplex of `Δ[m]`, as a functor. -/
def firstVertexFunctor : (Δ[m] : SSet.{u}).Elements ⥤ Fin (m + 1) where
  obj x := SSet.stdSimplex.asOrderHom x.2 0
  map {x y} f := homOfLE <| by
    rw [← f.2]
    exact (SSet.stdSimplex.asOrderHom x.2).monotone (Fin.zero_le _)

/-- The section of the first vertex map by final faces. -/
def sectionMap : (Δ[m] : SSet.{u}) ⟶ nerve (Δ[m] : SSet.{u}).Elements where
  app _ := ↾fun x => (SSet.stdSimplex.asOrderHom x).monotone.functor ⋙ finalFaceFunctor m
  naturality _ _ _ := rfl

/-- The section is a section. -/
theorem sectionMap_firstVertex :
    sectionMap.{u} m ≫ firstVertex (Δ[m] : SSet.{u}) = 𝟙 _ := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine SSet.stdSimplex.objEquiv.injective ?_
  ext i : 3
  refine Fin.ext ?_
  have := finalFace_hom_apply m ((finalFaceFunctor.{u} m).map
    (homOfLE ((SSet.stdSimplex.asOrderHom x).monotone (Fin.zero_le i)))) 0
  exact this.trans (congrArg Fin.val (asOrderHom_finalFace_zero m _))

/-- The first vertex map followed by the section is the nerve of the composite functor. -/
theorem firstVertex_sectionMap :
    firstVertex (Δ[m] : SSet.{u}) ≫ sectionMap m =
      nerveMap (firstVertexFunctor m ⋙ finalFaceFunctor m) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  have key : ∀ i, (SSet.stdSimplex.asOrderHom ((firstVertex Δ[m]).app l c)) i =
      (firstVertexFunctor m).obj (c.obj i) := fun i => by
    refine (congrArg (fun y => SSet.stdSimplex.asOrderHom y 0)
      (c.map (homOfLE (Fin.zero_le i))).2)
  change (SSet.stdSimplex.asOrderHom _).monotone.functor ⋙ finalFaceFunctor m =
    c ⋙ firstVertexFunctor m ⋙ finalFaceFunctor m
  refine congrArg (· ⋙ finalFaceFunctor m) (?_ : _ = c ⋙ firstVertexFunctor m)
  exact CategoryTheory.Functor.ext key (fun _ _ _ => Subsingleton.elim _ _)

/-- The comparison of a final face with a simplex of the same first vertex. -/
def counit : firstVertexFunctor.{u} m ⋙ finalFaceFunctor m ⟶ 𝟭 _ where
  app x := fromFinalFace m _ x le_rfl
  naturality _ _ _ := Subsingleton.elim (α := finalFace m _ ⟶ _) _ _

/-- The comparison fixes first vertices. -/
theorem counit_app_zero (x : (Δ[m] : SSet.{u}).Elements) :
    ((counit.{u} m).app x).1.unop.toOrderHom 0 = 0 := by
  refine Fin.ext (Nat.add_left_cancel (n := ((firstVertexFunctor.{u} m).obj x).val) ?_)
  exact (finalFace_hom_apply m ((counit.{u} m).app x) 0).trans (Nat.add_zero _).symm

end StdSimplex

end CobordismGeneral.FirstVertex
