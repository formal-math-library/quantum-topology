import Canon.CobordismLurie.LabelledSimplex.Triangle
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Composition in a diagram of categories over labelled simplices

A contravariant functor `P` from the simplices with vertices labelled in a set `O` to categories
satisfies the Segal condition when restriction to the edges of the spine is always an equivalence.
The categories at the 1-simplices are then composed:
the composition is the inverse of the spine functor of a 2-simplex followed by its long edge, the
units are images of the values at the 0-simplices, and the coherence isomorphisms compare the
ways to fold an object over a 2-, 3- or 4-simplex.

## Main definitions and results

* `CobordismLurie.IsSegalDiagram P`: the Segal condition.
* `CobordismLurie.IsSegalDiagram.compFunctor`, `assocIso`, `leftIso`, `rightIso`: the structure.
* `CobordismLurie.IsSegalDiagram.assocIso_fold`: the associator compares any two foldings.
* `CobordismLurie.IsSegalDiagram.pentagon`, `triangle`: coherence.
* `CobordismLurie.IsSegalDiagram.map_unit_left`, `map_assoc_left`: whiskering.
-/

universe v u w

open CategoryTheory CategoryTheory.Prod Simplicial Opposite

namespace CobordismLurie

open LabelledSimplex

variable {O : Type w}

/-! ### Triangles of a labelled simplex -/

namespace TriangleOn

variable {t : LabelledSimplex O} {a b c : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
  {ec : pair a c ⟶ t}

/-- The 2-simplex with edges `ea`, `eb`, `ec` that have the vertices of a triangle. -/
def ofValues (h₀ : pos ec 0 = pos ea 0) (h₁ : pos eb 0 = pos ea 1) (h₂ : pos ec 1 = pos eb 1) :
    TriangleOn ea eb ec :=
  ⟨⟨SimplexCategory.mkOfLeComp (pos ea 0) (pos ea 1) (pos eb 1)
      (ea.1.toOrderHom.monotone (Fin.zero_le _))
      (h₁ ▸ eb.1.toOrderHom.monotone (Fin.zero_le _)),
    fun i => match i with
      | ⟨0, _⟩ => ea.2 0
      | ⟨1, _⟩ => ea.2 1
      | ⟨2, _⟩ => eb.2 1⟩,
  ext_pos fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl,
  ext_pos fun i => match i with
    | ⟨0, _⟩ => h₁.symm
    | ⟨1, _⟩ => rfl,
  ext_pos fun i => match i with
    | ⟨0, _⟩ => h₀.symm
    | ⟨1, _⟩ => h₂.symm⟩

/-- The degenerate 2-simplex on an edge `e` with the degenerate edge on its source first. -/
def unitLeft {a b : O} (w : point a ⟶ t) (e : pair a b ⟶ t) (h : pos w 0 = pos e 0) :
    TriangleOn (degen a ≫ w) e e :=
  ofValues h.symm h.symm rfl

/-- The degenerate 2-simplex on an edge `e` with the degenerate edge on its target last. -/
def unitRight {a b : O} (e : pair a b ⟶ t) (w : point b ⟶ t) (h : pos w 0 = pos e 1) :
    TriangleOn e (degen b ≫ w) e :=
  ofValues rfl h h.symm

end TriangleOn

/-- A 3-simplex with three prescribed consecutive edges, and the edges of four 2-simplices under
it. -/
theorem exists_quadruple {t : LabelledSimplex O} {a b c d : O} {ea : pair a b ⟶ t}
    {eb : pair b c ⟶ t} {ec : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t}
    {eabc : pair a d ⟶ t} (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ec ebc)
    (s₃ : TriangleOn eab ec eabc) (s₄ : TriangleOn ea ebc eabc) :
    ∃ g : quadruple a b c d ⟶ t, quadEdge₀₁ a b c d ≫ g = ea ∧
      quadEdge₁₂ a b c d ≫ g = eb ∧ quadEdge₂₃ a b c d ≫ g = ec ∧
      quadEdge₀₂ a b c d ≫ g = eab ∧ quadEdge₁₃ a b c d ≫ g = ebc ∧
      quadEdge₀₃ a b c d ≫ g = eabc := by
  obtain ⟨k₁, k₁', k₁''⟩ := s₁.values
  obtain ⟨k₂, k₂', k₂''⟩ := s₂.values
  obtain ⟨k₃, k₃', k₃''⟩ := s₃.values
  obtain ⟨k₄, k₄', -⟩ := s₄.values
  let val : Fin 4 → Fin (t.len + 1) := ![pos ea 0, pos ea 1, pos eb 1, pos ec 1]
  have mono : Monotone val := Fin.monotone_iff_le_succ.2 fun i => match i with
    | ⟨0, _⟩ => ea.1.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
    | ⟨1, _⟩ => show pos ea 1 ≤ pos eb 1 from
        k₁' ▸ eb.1.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
    | ⟨2, _⟩ => show pos eb 1 ≤ pos ec 1 from
        k₂' ▸ ec.1.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  let g : quadruple a b c d ⟶ t := ⟨SimplexCategory.Hom.mk ⟨val, mono⟩, fun i => match i with
    | ⟨0, _⟩ => ea.2 0
    | ⟨1, _⟩ => ea.2 1
    | ⟨2, _⟩ => eb.2 1
    | ⟨3, _⟩ => ec.2 1⟩
  refine ⟨g, ext_pos ?_, ext_pos ?_, ext_pos ?_, ext_pos ?_, ext_pos ?_, ext_pos ?_⟩
  · exact fun i => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  · exact fun i => match i with
      | ⟨0, _⟩ => k₁'.symm
      | ⟨1, _⟩ => rfl
  · exact fun i => match i with
      | ⟨0, _⟩ => k₂'.symm
      | ⟨1, _⟩ => rfl
  · exact fun i => match i with
      | ⟨0, _⟩ => k₁.symm
      | ⟨1, _⟩ => k₁''.symm
  · exact fun i => match i with
      | ⟨0, _⟩ => k₄'.symm
      | ⟨1, _⟩ => k₂''.symm
  · exact fun i => match i with
      | ⟨0, _⟩ => k₄.symm
      | ⟨1, _⟩ => k₃''.symm

/-! ### Diagrams with invertible spine functors -/

variable (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u})

/-- The category at a labelled simplex. -/
abbrev level (s : LabelledSimplex O) : Type u := ↥(P.obj (op s))

/-- The functor of a map of labelled simplices. -/
abbrev pr {s t : LabelledSimplex O} (f : s ⟶ t) : level P t ⥤ level P s :=
  (P.map f.op).toFunctor

/-- The functor to the edges of the spine. -/
abbrev spine (s : LabelledSimplex O) :
    level P s ⥤ ∀ i : Fin s.len, level P (pair (s.vert i.castSucc) (s.vert i.succ)) :=
  Functor.pi' fun i => pr P (s.spineEdge i)

/-- All spine functors are equivalences. -/
def IsSegalDiagram : Prop :=
  ∀ s : LabelledSimplex O, (spine P s).IsEquivalence

namespace IsSegalDiagram

variable {P}

/-- The spine functors of a diagram with the Segal condition are equivalences. -/
theorem isEquivalence_spine (hP : IsSegalDiagram P) (s : LabelledSimplex O) :
    (spine P s).IsEquivalence :=
  hP s

/-- A composite of maps gives the composite functor. -/
theorem pr_comp {s t r : LabelledSimplex O} (f : s ⟶ t) (g : t ⟶ r) {c : s ⟶ r}
    (h : f ≫ g = c) : pr P c = pr P g ⋙ pr P f := by
  subst h
  exact congrArg Cat.Hom.toFunctor (P.map_comp g.op f.op)

/-- The identification of the functor of a composite with the composite functor. -/
def cmp {s t r : LabelledSimplex O} (f : s ⟶ t) (g : t ⟶ r) {c : s ⟶ r} (h : f ≫ g = c) :
    pr P c ≅ pr P g ⋙ pr P f :=
  eqToIso (pr_comp f g h)

/-- An identity gives the identity functor. -/
def idIso {s : LabelledSimplex O} : 𝟭 (level P s) ≅ pr P (𝟙 s) :=
  eqToIso (congrArg Cat.Hom.toFunctor (P.map_id (op s))).symm

/-- The functor to pairs given by the two short edges of a 2-simplex. -/
abbrev pairFunctor (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}) (a b c : O) :
    level P (triple a b c) ⥤ level P (pair a b) × level P (pair b c) :=
  (pr P (edge₀₁ a b c)).prod' (pr P (edge₁₂ a b c))

variable (hP : IsSegalDiagram P)
include hP

/-- The pairs functor is an equivalence. -/
theorem isEquivalence_pairFunctor (a b c : O) : (pairFunctor P a b c).IsEquivalence := by
  have := hP.isEquivalence_spine (triple a b c)
  refine { faithful := ⟨fun {S S' f g} h => ?_⟩, full := ⟨fun {S S'} u => ?_⟩, essSurj :=
    ⟨fun X => ?_⟩ }
  · exact (spine P (triple a b c)).map_injective
      (funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
  · obtain ⟨f, hf⟩ := (spine P (triple a b c)).map_surjective
      (Fin.cons u.1 (Fin.cons u.2 fun i => i.elim0) :
        ∀ i, (spine P (triple a b c)).obj S i ⟶ (spine P (triple a b c)).obj S' i)
    exact ⟨f, CategoryTheory.Prod.hom_ext (congrFun hf 0) (congrFun hf 1)⟩
  · obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := spine P (triple a b c))
      (Fin.cons X.1 (Fin.cons X.2 fun i => i.elim0))
    exact ⟨S, ⟨Iso.prod (Pi.isoApp e 0) (Pi.isoApp e 1)⟩⟩

/-- The composition functor: the inverse of the pairs functor followed by the long edge. -/
noncomputable def compFunctor (a b c : O) :
    level P (pair a b) × level P (pair b c) ⥤ level P (pair a c) :=
  have := hP.isEquivalence_pairFunctor a b c
  (pairFunctor P a b c).asEquivalence.inverse ⋙ pr P (edge₀₂ a b c)

/-- The comparison of the composite of the two short edges with the long edge. -/
noncomputable def pairIso (a b c : O) :
    pairFunctor P a b c ⋙ hP.compFunctor a b c ≅ pr P (edge₀₂ a b c) :=
  have := hP.isEquivalence_pairFunctor a b c
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pairFunctor P a b c).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

variable {t t' : LabelledSimplex O} {a b c d e : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
  {ec : pair a c ⟶ t}

/-- The comparison of a 2-simplex of a labelled simplex, on the whole category at it. -/
noncomputable def splitIso (s : TriangleOn ea eb ec) :
    (pr P ea).prod' (pr P eb) ⋙ hP.compFunctor a b c ≅ pr P ec :=
  eqToIso (by rw [pr_comp _ _ s.fst_eq, pr_comp _ _ s.snd_eq]; rfl) ≪≫
    Functor.isoWhiskerLeft (pr P s.map) (hP.pairIso a b c) ≪≫ (cmp _ _ s.long_eq).symm

/-- The composite of two morphisms into the short edges of one object, folded to its long
edge. -/
noncomputable def fold (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) :
    (hP.compFunctor a b c).obj (x, y) ⟶ (pr P ec).obj W :=
  (hP.compFunctor a b c).map (ix ×ₘ iy) ≫ (hP.splitIso s).hom.app W

instance isIso_fold (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) [IsIso ix]
    [IsIso iy] : IsIso (hP.fold s ix iy) := by
  have : IsIso (ix ×ₘ iy) := (asIso ix).prod (asIso iy) |>.isIso_hom
  unfold fold
  infer_instance

/-- The folded morphism as an isomorphism. -/
noncomputable def foldIso (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ≅ (pr P ea).obj W) (iy : y ≅ (pr P eb).obj W) :
    (hP.compFunctor a b c).obj (x, y) ≅ (pr P ec).obj W :=
  asIso (hP.fold s ix.hom iy.hom)

/-- Folding commutes with morphisms into the two sides. -/
theorem map_comp_fold (s : TriangleOn ea eb ec) {W : level P t} {x x' : level P (pair a b)}
    {y y' : level P (pair b c)} (f : x ⟶ x') (g : y ⟶ y') (ix : x' ⟶ (pr P ea).obj W)
    (iy : y' ⟶ (pr P eb).obj W) :
    (hP.compFunctor a b c).map (f ×ₘ g) ≫ hP.fold s ix iy = hP.fold s (f ≫ ix) (g ≫ iy) := by
  rw [fold, fold, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Folding is natural in the object over the simplex. -/
theorem fold_comp_map (s : TriangleOn ea eb ec) {W W' : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W)
    (φ : W ⟶ W') :
    hP.fold s ix iy ≫ (pr P ec).map φ =
      hP.fold s (ix ≫ (pr P ea).map φ) (iy ≫ (pr P eb).map φ) := by
  rw [fold, fold, Category.assoc, ← (hP.splitIso s).hom.naturality φ, ← Category.assoc]
  congr 1
  exact (Functor.map_comp _ _ _).symm

/-- Folding at an image is folding at the object along the pushed forward 2-simplex. -/
theorem fold_comp (s : TriangleOn ea eb ec) (h : t ⟶ t') {ea' : pair a b ⟶ t'} {eb' : pair b c ⟶ t'}
    {ec' : pair a c ⟶ t'} (ha : ea ≫ h = ea') (hb : eb ≫ h = eb') (hc : ec ≫ h = ec')
    (s' : TriangleOn ea' eb' ec') {W : level P t'} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea').obj W) (iy : y ⟶ (pr P eb').obj W) :
    hP.fold s' ix iy ≫ ((cmp ec h hc).app W).hom =
      hP.fold s (ix ≫ ((cmp ea h ha).app W).hom) (iy ≫ ((cmp eb h hb).app W).hom) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  obtain ⟨f', hfa, hfb, hfc⟩ := s'
  obtain rfl : f ≫ h = f' :=
    TriangleOn.map_eq ⟨f ≫ h, by rw [← Category.assoc]; exact ha,
      by rw [← Category.assoc]; exact hb,
      by rw [← Category.assoc]; exact hc⟩ ⟨f', hfa, hfb, hfc⟩
  subst ha hb hc
  have hS : (pr P (f ≫ h)).obj W = (pr P f).obj ((pr P h).obj W) :=
    Functor.congr_obj (pr_comp f h rfl) W
  simp only [fold, splitIso, cmp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.assoc, eqToHom_trans]
  have e : ∀ {X X' : level P (pair a b)} {Y Y' : level P (pair b c)} (h₁ : X = X') (h₂ : Y = Y'),
      (hP.compFunctor a b c).map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun p q => (hP.compFunctor a b c).obj (p, q)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact (hP.compFunctor a b c).map_id _
  rw [NatTrans.congr (hP.pairIso a b c).hom hS]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, Category.assoc]
  have hm : ∀ {X X' X'' : level P (pair a b)} {Y Y' Y'' : level P (pair b c)} (p : X ⟶ X')
      (q : X' ⟶ X'') (r : Y ⟶ Y') (s : Y' ⟶ Y''),
      (hP.compFunctor a b c).map ((p ≫ q) ×ₘ (r ≫ s)) =
        (hP.compFunctor a b c).map (p ×ₘ r) ≫ (hP.compFunctor a b c).map (q ×ₘ s) :=
    fun p q r s => (hP.compFunctor a b c).map_comp (p ×ₘ r) (q ×ₘ s)
  rw [hm, e]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-! ### Lifts, units and coherence isomorphisms -/

/-- A tuple of consecutive objects is, up to isomorphism, the spine of one object. -/
noncomputable def lift {s : LabelledSimplex O}
    (x : ∀ i : Fin s.len, level P (pair (s.vert i.castSucc) (s.vert i.succ))) : level P s :=
  have := hP.isEquivalence_spine s
  (spine P s).objPreimage x

/-- The spine of the chosen object. -/
noncomputable def liftIso {s : LabelledSimplex O}
    (x : ∀ i : Fin s.len, level P (pair (s.vert i.castSucc) (s.vert i.succ))) (i : Fin s.len) :
    x i ≅ (pr P (s.spineEdge i)).obj (hP.lift x) :=
  have := hP.isEquivalence_spine s
  (Pi.isoApp ((spine P s).objObjPreimageIso x) i).symm

/-- There is one morphism between two objects with given morphisms on the spine. -/
theorem existsUnique_map {s : LabelledSimplex O} {W W' : level P s}
    (u : ∀ i, (pr P (s.spineEdge i)).obj W ⟶ (pr P (s.spineEdge i)).obj W') :
    ∃! φ : W ⟶ W', ∀ i, (pr P (s.spineEdge i)).map φ = u i := by
  have := hP.isEquivalence_spine s
  obtain ⟨φ, hφ⟩ := (spine P s).map_surjective (X := W) (Y := W') u
  exact ⟨φ, congrFun hφ, fun ψ hψ => (spine P s).map_injective
    ((funext hψ : (spine P s).map ψ = u).trans hφ.symm)⟩

/-- Two objects at a 0-simplex are isomorphic in exactly one way. -/
noncomputable def zeroIso (W W' : level P (point a)) : W ≅ W' :=
  have := hP.isEquivalence_spine (point a)
  (spine P (point a)).preimageIso (Pi.isoMk fun i => i.elim0)

/-- Two morphisms between objects at a 0-simplex are equal. -/
theorem zero_hom_ext {W W' : level P (point a)} (f g : W ⟶ W') : f = g :=
  have := hP.isEquivalence_spine (point a)
  (spine P (point a)).map_injective (funext fun i => i.elim0)

variable (base : ∀ a : O, level P (point a))

omit hP in
/-- The unit at `a`: the image of the object chosen at the 0-simplex. -/
abbrev unitObj (a : O) : level P (pair a a) :=
  (pr P (degen a)).obj (base a)

/-- The unit is the image of every object along a degenerate edge. -/
noncomputable def baseIso (w : point a ⟶ t) (W : level P t) :
    unitObj base a ≅ (pr P (degen a ≫ w)).obj W :=
  (pr P (degen a)).mapIso (hP.zeroIso _ ((pr P w).obj W)) ≪≫
    ((cmp (degen a) w rfl).app W).symm

/-- The comparison of the unit is natural. -/
theorem baseIso_naturality (w : point a ⟶ t) {W W' : level P t} (φ : W ⟶ W') :
    (hP.baseIso base w W).hom ≫ (pr P (degen a ≫ w)).map φ = (hP.baseIso base w W').hom := by
  simp only [baseIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← (cmp (degen a) w rfl).inv.naturality φ, ← Category.assoc]
  congr 1
  rw [Functor.comp_map, ← Functor.map_comp]
  exact congrArg _ (hP.zero_hom_ext _ _)

/-- The comparison of the unit at an image is that at the object. -/
theorem baseIso_comp (w : point a ⟶ t) (h : t ⟶ t') {w' : point a ⟶ t'} (hw : w ≫ h = w')
    (W : level P t') :
    (hP.baseIso base w' W).hom ≫
        ((cmp (degen a ≫ w) h ((Category.assoc _ _ _).trans (congrArg (degen a ≫ ·) hw))).app
          W).hom =
      (hP.baseIso base w ((pr P h).obj W)).hom := by
  subst hw
  have hW : (pr P (w ≫ h)).obj W = (pr P w).obj ((pr P h).obj W) :=
    Functor.congr_obj (pr_comp w h rfl) W
  simp only [baseIso, cmp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, eqToIso.hom, eqToIso.inv, eqToHom_app, Category.assoc, eqToHom_trans]
  rw [show (hP.zeroIso (base a) ((pr P w).obj ((pr P h).obj W))).hom =
    (hP.zeroIso (base a) ((pr P (w ≫ h)).obj W)).hom ≫ eqToHom hW from hP.zero_hom_ext _ _,
    Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

variable (x : level P (pair a b)) (y : level P (pair b c)) (z : level P (pair c d))

/-- The three consecutive objects, as a tuple on the spine of a 3-simplex. -/
abbrev spineTriple : ∀ i : Fin (quadruple a b c d).len,
    level P (pair ((quadruple a b c d).vert i.castSucc) ((quadruple a b c d).vert i.succ)) :=
  Fin.cons x (Fin.cons y (Fin.cons z fun i => i.elim0))

/-- The first image of the lift of three objects. -/
noncomputable abbrev tripleIso₁ :
    x ≅ (pr P (quadEdge₀₁ a b c d)).obj (hP.lift (spineTriple x y z)) :=
  hP.liftIso (spineTriple x y z) 0

/-- The second image of the lift of three objects. -/
noncomputable abbrev tripleIso₂ :
    y ≅ (pr P (quadEdge₁₂ a b c d)).obj (hP.lift (spineTriple x y z)) :=
  hP.liftIso (spineTriple x y z) 1

/-- The third image of the lift of three objects. -/
noncomputable abbrev tripleIso₃ :
    z ≅ (pr P (quadEdge₂₃ a b c d)).obj (hP.lift (spineTriple x y z)) :=
  hP.liftIso (spineTriple x y z) 2

omit hP in
/-- The face `012` of a 3-simplex. -/
def face₀₁₂ (a b c d : O) : TriangleOn (quadEdge₀₁ a b c d)
    (quadEdge₁₂ a b c d) (quadEdge₀₂ a b c d) :=
  TriangleOn.ofValues rfl rfl rfl

omit hP in
/-- The face `123` of a 3-simplex. -/
def face₁₂₃ (a b c d : O) : TriangleOn (quadEdge₁₂ a b c d)
    (quadEdge₂₃ a b c d) (quadEdge₁₃ a b c d) :=
  TriangleOn.ofValues rfl rfl rfl

omit hP in
/-- The face `023` of a 3-simplex. -/
def face₀₂₃ (a b c d : O) : TriangleOn (quadEdge₀₂ a b c d)
    (quadEdge₂₃ a b c d) (quadEdge₀₃ a b c d) :=
  TriangleOn.ofValues rfl rfl rfl

omit hP in
/-- The face `013` of a 3-simplex. -/
def face₀₁₃ (a b c d : O) : TriangleOn (quadEdge₀₁ a b c d)
    (quadEdge₁₃ a b c d) (quadEdge₀₃ a b c d) :=
  TriangleOn.ofValues rfl rfl rfl

/-- The associator: the two ways to fold the lift of three objects to a 3-simplex. -/
noncomputable def assocIso :
    (hP.compFunctor a c d).obj ((hP.compFunctor a b c).obj (x, y), z) ≅
      (hP.compFunctor a b d).obj (x, (hP.compFunctor b c d).obj (y, z)) :=
  let q := quadruple a b c d
  let v : ∀ i : Fin q.len, level P (pair (q.vert i.castSucc) (q.vert i.succ)) :=
    Fin.cons x (Fin.cons y (Fin.cons z fun i => i.elim0))
  let e₀₁ : pair a b ⟶ q := q.edge 0 1
  let e₁₂ : pair b c ⟶ q := q.edge 1 2
  let e₂₃ : pair c d ⟶ q := q.edge 2 3
  let e₀₂ : pair a c ⟶ q := q.edge 0 2
  let e₁₃ : pair b d ⟶ q := q.edge 1 3
  let e₀₃ : pair a d ⟶ q := q.edge 0 3
  let ix : x ≅ (pr P e₀₁).obj (hP.lift v) := hP.liftIso v 0
  let iy : y ≅ (pr P e₁₂).obj (hP.lift v) := hP.liftIso v 1
  let iz : z ≅ (pr P e₂₃).obj (hP.lift v) := hP.liftIso v 2
  hP.foldIso (TriangleOn.ofValues rfl rfl rfl : TriangleOn e₀₂ e₂₃ e₀₃)
      (hP.foldIso (TriangleOn.ofValues rfl rfl rfl : TriangleOn e₀₁ e₁₂ e₀₂) ix iy) iz ≪≫
    (hP.foldIso (TriangleOn.ofValues rfl rfl rfl : TriangleOn e₀₁ e₁₃ e₀₃) ix
      (hP.foldIso (TriangleOn.ofValues rfl rfl rfl : TriangleOn e₁₂ e₂₃ e₁₃) iy iz)).symm

/-- The associator in terms of the faces of the 3-simplex and the images of the lift. -/
theorem assocIso_eq :
    hP.assocIso x y z = hP.foldIso (face₀₂₃ a b c d)
        (hP.foldIso (face₀₁₂ a b c d) (hP.tripleIso₁ x y z) (hP.tripleIso₂ x y z))
        (hP.tripleIso₃ x y z) ≪≫
      (hP.foldIso (face₀₁₃ a b c d) (hP.tripleIso₁ x y z)
        (hP.foldIso (face₁₂₃ a b c d) (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).symm :=
  rfl

/-- The left unitor: the degeneracy on the source of an edge. -/
noncomputable def leftIso : (hP.compFunctor a a b).obj (unitObj base a, x) ≅ x :=
  hP.foldIso (TriangleOn.unitLeft ((pair a b).vertex 0) (𝟙 _) rfl)
      (hP.baseIso base ((pair a b).vertex 0) x) ((idIso).app x) ≪≫ ((idIso).app x).symm

/-- The right unitor: the degeneracy on the target of an edge. -/
noncomputable def rightIso : (hP.compFunctor a b b).obj (x, unitObj base b) ≅ x :=
  hP.foldIso (TriangleOn.unitRight (𝟙 _) ((pair a b).vertex 1) rfl) ((idIso).app x)
      (hP.baseIso base ((pair a b).vertex 1) x) ≪≫ ((idIso).app x).symm

variable {x y z}

/-- The associator compares the two foldings of any three morphisms into images of one
object. -/
theorem assocIso_fold {ea : pair a b ⟶ t} {eb : pair b c ⟶ t} {ez : pair c d ⟶ t}
    {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t} {eabc : pair a d ⟶ t} (s₁ : TriangleOn ea eb eab)
    (s₂ : TriangleOn eb ez ebc) (s₃ : TriangleOn eab ez eabc) (s₄ : TriangleOn ea ebc eabc)
    {W : level P t}
    (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) (iz : z ⟶ (pr P ez).obj W) :
    (hP.assocIso x y z).hom ≫ hP.fold s₄ ix (hP.fold s₂ iy iz) =
      hP.fold s₃ (hP.fold s₁ ix iy) iz := by
  obtain ⟨g, ha, hb, hc, hab, hbc, habc⟩ := exists_quadruple s₁ s₂ s₃ s₄
  rw [← cancel_mono ((cmp _ g habc).app W).hom, Category.assoc,
    hP.fold_comp (face₀₁₃ a b c d) g ha hbc habc, hP.fold_comp (face₁₂₃ a b c d) g hb hc hbc,
    hP.fold_comp (face₀₂₃ a b c d) g hab hc habc, hP.fold_comp (face₀₁₂ a b c d) g ha hb hab]
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift (spineTriple x y z))
    (W' := (pr P g).obj W)
    (Fin.cons ((hP.tripleIso₁ x y z).inv ≫ ix ≫ ((cmp _ g ha).app W).hom)
      (Fin.cons ((hP.tripleIso₂ x y z).inv ≫ iy ≫ ((cmp _ g hb).app W).hom)
        (Fin.cons ((hP.tripleIso₃ x y z).inv ≫ iz ≫ ((cmp _ g hc).app W).hom)
          fun i => i.elim0)))
  let jx := hP.tripleIso₁ x y z
  let jy := hP.tripleIso₂ x y z
  let jz := hP.tripleIso₃ x y z
  have h₀ : jx.hom ≫ (pr P (quadEdge₀₁ a b c d)).map φ =
      ix ≫ ((cmp _ g ha).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  have h₁ : jy.hom ≫ (pr P (quadEdge₁₂ a b c d)).map φ =
      iy ≫ ((cmp _ g hb).app W).hom :=
    (congrArg (jy.hom ≫ ·) (hφ 1)).trans (jy.hom_inv_id_assoc _)
  have h₂ : jz.hom ≫ (pr P (quadEdge₂₃ a b c d)).map φ =
      iz ≫ ((cmp _ g hc).app W).hom :=
    (congrArg (jz.hom ≫ ·) (hφ 2)).trans (jz.hom_inv_id_assoc _)
  rw [← h₀, ← h₁, ← h₂, ← hP.fold_comp_map (face₁₂₃ a b c d) _ _ φ,
    ← hP.fold_comp_map (face₀₁₂ a b c d) _ _ φ, ← hP.fold_comp_map (face₀₁₃ a b c d) _ _ φ,
    ← hP.fold_comp_map (face₀₂₃ a b c d) _ _ φ, ← Category.assoc]
  congr 1
  simp [assocIso_eq, foldIso, jx, jy, jz]

/-- The left unitor at any morphism into an image. -/
theorem leftIso_fold {e : pair a b ⟶ t} (w : point a ⟶ t) (hw : pos w 0 = pos e 0)
    (s : TriangleOn (degen a ≫ w) e e) {W : level P t} (ix : x ⟶ (pr P e).obj W) :
    (hP.leftIso base x).hom ≫ ix = hP.fold s (hP.baseIso base w W).hom ix := by
  have hv : (pair a b).vertex 0 ≫ e = w := ext_pos fun i => match i with
    | ⟨0, _⟩ => hw.symm
  have hd : 𝟙 (pair a b) ≫ e = e := Category.id_comp e
  rw [← cancel_mono ((cmp (𝟙 _) e hd).app W).hom, Category.assoc,
    hP.fold_comp (TriangleOn.unitLeft ((pair a b).vertex 0) (𝟙 _) rfl) e
      ((Category.assoc _ _ _).trans (congrArg (degen a ≫ ·) hv)) hd hd,
    hP.baseIso_comp base _ e hv]
  have h₀ : ix ≫ ((cmp (𝟙 _) e hd).app W).hom =
      ((idIso).app x).hom ≫ (pr P (𝟙 (pair a b))).map ix := by
    refine Eq.trans ?_ ((idIso (P := P)).hom.naturality ix)
    simp [cmp, idIso, eqToHom_app]
  rw [h₀, ← hP.baseIso_naturality base _ ix, ← hP.fold_comp_map _ _ _ ix, ← Category.assoc]
  congr 1
  simp [leftIso, foldIso]

/-- The right unitor at any morphism into an image. -/
theorem rightIso_fold {e : pair a b ⟶ t} (w : point b ⟶ t) (hw : pos w 0 = pos e 1)
    (s : TriangleOn e (degen b ≫ w) e) {W : level P t} (ix : x ⟶ (pr P e).obj W) :
    (hP.rightIso base x).hom ≫ ix = hP.fold s ix (hP.baseIso base w W).hom := by
  have hv : (pair a b).vertex 1 ≫ e = w := ext_pos fun i => match i with
    | ⟨0, _⟩ => hw.symm
  have hd : 𝟙 (pair a b) ≫ e = e := Category.id_comp e
  rw [← cancel_mono ((cmp (𝟙 _) e hd).app W).hom, Category.assoc,
    hP.fold_comp (TriangleOn.unitRight (𝟙 _) ((pair a b).vertex 1) rfl) e hd
      ((Category.assoc _ _ _).trans (congrArg (degen b ≫ ·) hv)) hd,
    hP.baseIso_comp base _ e hv]
  have h₀ : ix ≫ ((cmp (𝟙 _) e hd).app W).hom =
      ((idIso).app x).hom ≫ (pr P (𝟙 (pair a b))).map ix := by
    refine Eq.trans ?_ ((idIso (P := P)).hom.naturality ix)
    simp [cmp, idIso, eqToHom_app]
  rw [h₀, ← hP.baseIso_naturality base _ ix, ← hP.fold_comp_map _ _ _ ix, ← Category.assoc]
  congr 1
  simp [rightIso, foldIso]

/-! ### The laws -/

variable {x' : level P (pair a b)} {y' : level P (pair b c)} {z' : level P (pair c d)}

/-- The associator is natural. -/
theorem assocIso_naturality (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (hP.compFunctor a c d).map ((hP.compFunctor a b c).map (f ×ₘ g) ×ₘ h) ≫
        (hP.assocIso x' y' z').hom =
      (hP.assocIso x y z).hom ≫
        (hP.compFunctor a b d).map (f ×ₘ (hP.compFunctor b c d).map (g ×ₘ h)) := by
  let ix := hP.tripleIso₁ x' y' z'
  let iy := hP.tripleIso₂ x' y' z'
  let iz := hP.tripleIso₃ x' y' z'
  rw [← cancel_mono (hP.foldIso (face₀₁₃ a b c d) ix (hP.foldIso (face₁₂₃ a b c d) iy iz)).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.assocIso_fold (face₀₁₂ a b c d) (face₁₂₃ a b c d) (face₀₂₃ a b c d) (face₀₁₃ a b c d),
    hP.map_comp_fold, hP.map_comp_fold, hP.map_comp_fold, hP.map_comp_fold,
    hP.assocIso_fold (face₀₁₂ a b c d) (face₁₂₃ a b c d) (face₀₂₃ a b c d) (face₀₁₃ a b c d)]

/-- The left unitor is natural. -/
theorem leftIso_naturality (f : x ⟶ x') :
    (hP.compFunctor a a b).map (𝟙 (unitObj base a) ×ₘ f) ≫ (hP.leftIso base x').hom =
      (hP.leftIso base x).hom ≫ f := by
  rw [← cancel_mono ((idIso).app x').hom, Category.assoc, Category.assoc,
    hP.leftIso_fold (x := x') base ((pair a b).vertex 0) rfl (TriangleOn.unitLeft _ _ rfl),
    hP.map_comp_fold,
    Category.id_comp, hP.leftIso_fold base ((pair a b).vertex 0) rfl (TriangleOn.unitLeft _ _ rfl)]

/-- The right unitor is natural. -/
theorem rightIso_naturality (f : x ⟶ x') :
    (hP.compFunctor a b b).map (f ×ₘ 𝟙 (unitObj base b)) ≫ (hP.rightIso base x').hom =
      (hP.rightIso base x).hom ≫ f := by
  rw [← cancel_mono ((idIso).app x').hom, Category.assoc, Category.assoc,
    hP.rightIso_fold (x := x') base ((pair a b).vertex 1) rfl (TriangleOn.unitRight _ _ rfl),
    hP.map_comp_fold,
    Category.id_comp,
    hP.rightIso_fold base ((pair a b).vertex 1) rfl (TriangleOn.unitRight _ _ rfl)]

/-- The pentagon identity. -/
theorem pentagon (w : level P (pair a b)) (x : level P (pair b c)) (y : level P (pair c d))
    (z : level P (pair d e)) :
    (hP.compFunctor a d e).map ((hP.assocIso w x y).hom ×ₘ 𝟙 z) ≫
        (hP.assocIso w ((hP.compFunctor b c d).obj (x, y)) z).hom ≫
          (hP.compFunctor a b e).map (𝟙 w ×ₘ (hP.assocIso x y z).hom) =
      (hP.assocIso ((hP.compFunctor a b c).obj (w, x)) y z).hom ≫
        (hP.assocIso w x ((hP.compFunctor c d e).obj (y, z))).hom := by
  let q := quintuple a b c d e
  let e₀₁ : pair a b ⟶ q := q.edge 0 1
  let e₀₂ : pair a c ⟶ q := q.edge 0 2
  let e₀₃ : pair a d ⟶ q := q.edge 0 3
  let e₀₄ : pair a e ⟶ q := q.edge 0 4
  let e₁₂ : pair b c ⟶ q := q.edge 1 2
  let e₁₃ : pair b d ⟶ q := q.edge 1 3
  let e₁₄ : pair b e ⟶ q := q.edge 1 4
  let e₂₃ : pair c d ⟶ q := q.edge 2 3
  let e₂₄ : pair c e ⟶ q := q.edge 2 4
  let e₃₄ : pair d e ⟶ q := q.edge 3 4
  let s₀₁₂ : TriangleOn e₀₁ e₁₂ e₀₂ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₁₂₃ : TriangleOn e₁₂ e₂₃ e₁₃ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₂₃₄ : TriangleOn e₂₃ e₃₄ e₂₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₀₂₃ : TriangleOn e₀₂ e₂₃ e₀₃ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₀₁₃ : TriangleOn e₀₁ e₁₃ e₀₃ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₁₃₄ : TriangleOn e₁₃ e₃₄ e₁₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₁₂₄ : TriangleOn e₁₂ e₂₄ e₁₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₀₃₄ : TriangleOn e₀₃ e₃₄ e₀₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₀₁₄ : TriangleOn e₀₁ e₁₄ e₀₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let s₀₂₄ : TriangleOn e₀₂ e₂₄ e₀₄ :=
    TriangleOn.ofValues rfl rfl rfl
  let v : ∀ i : Fin q.len, level P (pair (q.vert i.castSucc) (q.vert i.succ)) :=
    Fin.cons w (Fin.cons x (Fin.cons y (Fin.cons z fun i => i.elim0)))
  let iw : w ≅ (pr P e₀₁).obj (hP.lift v) := hP.liftIso v 0
  let ix : x ≅ (pr P e₁₂).obj (hP.lift v) := hP.liftIso v 1
  let iy : y ≅ (pr P e₂₃).obj (hP.lift v) := hP.liftIso v 2
  let iz : z ≅ (pr P e₃₄).obj (hP.lift v) := hP.liftIso v 3
  rw [← cancel_mono (hP.foldIso s₀₁₄ iw (hP.foldIso s₁₂₄ ix (hP.foldIso s₂₃₄ iy iz))).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.map_comp_fold, Category.id_comp, hP.assocIso_fold s₁₂₃ s₂₃₄ s₁₃₄ s₁₂₄,
    hP.assocIso_fold s₀₁₃ s₁₃₄ s₀₃₄ s₀₁₄, hP.map_comp_fold, Category.id_comp,
    hP.assocIso_fold s₀₁₂ s₁₂₃ s₀₂₃ s₀₁₃, hP.assocIso_fold s₀₁₂ s₁₂₄ s₀₂₄ s₀₁₄,
    hP.assocIso_fold s₀₂₃ s₂₃₄ s₀₃₄ s₀₂₄]

/-- The triangle identity. -/
theorem triangle (x : level P (pair a b)) (y : level P (pair b c)) :
    (hP.assocIso x (unitObj base b) y).hom ≫
        (hP.compFunctor a b c).map (𝟙 x ×ₘ (hP.leftIso base y).hom) =
      (hP.compFunctor a b c).map ((hP.rightIso base x).hom ×ₘ 𝟙 y) := by
  let q := triple a b c
  let s : TriangleOn (edge₀₁ a b c) (edge₁₂ a b c) (edge₀₂ a b c) :=
    TriangleOn.ofValues rfl rfl rfl
  let v : ∀ i : Fin q.len, level P (pair (q.vert i.castSucc) (q.vert i.succ)) :=
    Fin.cons x (Fin.cons y fun i => i.elim0)
  let ix : x ≅ (pr P (edge₀₁ a b c)).obj (hP.lift v) := hP.liftIso v 0
  let iy : y ≅ (pr P (edge₁₂ a b c)).obj (hP.lift v) := hP.liftIso v 1
  let w : point b ⟶ q := q.vertex 1
  rw [← cancel_mono (hP.foldIso s ix iy).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.map_comp_fold, hP.map_comp_fold, Category.id_comp, Category.id_comp,
    hP.leftIso_fold base w rfl (TriangleOn.unitLeft w _ rfl),
    hP.rightIso_fold base w rfl (TriangleOn.unitRight _ w rfl),
    hP.assocIso_fold (TriangleOn.unitRight _ w rfl) (TriangleOn.unitLeft w _ rfl) s s]

/-! ### Whiskering -/

omit base in
/-- The composition functor on identities. -/
theorem map_id_prod (x : level P (pair a b)) (y : level P (pair b c)) :
    (hP.compFunctor a b c).map (𝟙 x ×ₘ 𝟙 y) = 𝟙 _ :=
  (hP.compFunctor a b c).map_id (x, y)

/-- Composing with a unit on the left is conjugation by the left unitors. -/
theorem map_unit_left (f : x ⟶ x') :
    (hP.compFunctor a a b).map (𝟙 (unitObj base a) ×ₘ f) =
      (hP.leftIso base x).hom ≫ f ≫ (hP.leftIso base x').inv := by
  rw [← Category.assoc, ← leftIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Composing with a unit on the right is conjugation by the right unitors. -/
theorem map_unit_right (f : x ⟶ x') :
    (hP.compFunctor a b b).map (f ×ₘ 𝟙 (unitObj base b)) =
      (hP.rightIso base x).hom ≫ f ≫ (hP.rightIso base x').inv := by
  rw [← Category.assoc, ← rightIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit base in
/-- Composing on the left with a composite is composing twice, up to associators. -/
theorem map_assoc_left (h : z ⟶ z') :
    (hP.compFunctor a c d).map (𝟙 ((hP.compFunctor a b c).obj (x, y)) ×ₘ h) =
      (hP.assocIso x y z).hom ≫
        (hP.compFunctor a b d).map (𝟙 x ×ₘ (hP.compFunctor b c d).map (𝟙 y ×ₘ h)) ≫
          (hP.assocIso x y z').inv := by
  rw [← Category.assoc, ← assocIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    map_id_prod]

omit base in
/-- Composing on the right with a composite is composing twice, up to associators. -/
theorem map_assoc_right (f : x ⟶ x') :
    (hP.compFunctor a b d).map (f ×ₘ 𝟙 ((hP.compFunctor b c d).obj (y, z))) =
      (hP.assocIso x y z).inv ≫
        (hP.compFunctor a c d).map ((hP.compFunctor a b c).map (f ×ₘ 𝟙 y) ×ₘ 𝟙 z) ≫
          (hP.assocIso x' y z).hom := by
  rw [assocIso_naturality, Iso.inv_hom_id_assoc, map_id_prod]

omit base in
/-- Composing on both sides is associative. -/
theorem map_assoc_middle (g : y ⟶ y') :
    (hP.compFunctor a c d).map ((hP.compFunctor a b c).map (𝟙 x ×ₘ g) ×ₘ 𝟙 z) =
      (hP.assocIso x y z).hom ≫
        (hP.compFunctor a b d).map (𝟙 x ×ₘ (hP.compFunctor b c d).map (g ×ₘ 𝟙 z)) ≫
          (hP.assocIso x y' z).inv := by
  rw [← Category.assoc, ← assocIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end IsSegalDiagram

end CobordismLurie
