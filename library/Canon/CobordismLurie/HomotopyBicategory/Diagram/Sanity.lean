import Canon.CobordismLurie.HomotopyBicategory
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.OrderArrows
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces

/-!
# Tests of the diagram of homotopy categories of the spaces of simplices over given objects

Over two objects it is the homotopy category of the mapping object, in a complete space of any
number of directions the inductively defined one, over three that of the composition witnesses, and
the faces act as the two arrows and the composite of a witness. It is formed with homotopy fibres:
on a constant space there is an object over two points exactly when they lie in one component. It
tells parallel arrows apart. Over one object all objects are uniquely isomorphic and degenerate to
the identity arrow. Along an order there are objects over a pair in the direction of the order only.
The two sides of a witness give an equivalence, and the composition of the homotopy 2-category is
read through it; it is that of h₁ of the witnesses, and the degeneracies and higher simplices give
the units, unitors and associators. The horizontal composition of the diagram is that of the
bicategory, sends the short sides of a witness to its long side, is that of every quasi-inverse up
to exactly one compatible isomorphism, and multiplies in the double nerve of an ordered monoid,
where the morphisms follow the order. A map of nerves gives the functor it comes from.
-/

namespace CobordismLurie.simplexDiagram

namespace Tests

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat
    HigherCat.NUpleSimplicialSpace LabelledSimplex

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}

/-- The simplices over two objects are the mapping object, those over three the witnesses. -/
theorem simplexSpace_pair_triple (a b c : X.Obj) :
    simplexSpace X ![a, b] = X.homSpace a b ∧ simplexSpace X ![a, b, c] = X.compSpace a b c :=
  ⟨rfl, rfl⟩

/-- The objects over two objects are the objects of the mapping object, each once, and the
morphisms between two of them the path components of their space of arrows. -/
theorem level_pair (a b : X.Obj) :
    Function.Bijective (fun p : level (simplexDiagram hX).toFunctor (pair a b) =>
        (show (X.homSpace a b).Obj from FirstHoCat.obj p)) ∧
      ∀ p q : level (simplexDiagram hX).toFunctor (pair a b),
        (p ⟶ q) = SSet.π₀ (((X.homSpace a b).homSpace (FirstHoCat.obj p)
          (FirstHoCat.obj q)).obj (op (zeroIndex n))) :=
  ⟨⟨fun _ _ e => congrArg FirstHoCat.mk e, fun x => ⟨⟨x⟩, rfl⟩⟩, fun _ _ => rfl⟩

/-- A map of labelled simplices acts by the operator of the first direction. -/
theorem obj_pr {s t : LabelledSimplex X.Obj} (e : s ⟶ t)
    (w : level (simplexDiagram hX).toFunctor t) :
    FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor e).obj w) = objMap (simplexMap X e) w.obj :=
  rfl

/-- The faces of a witness are its first arrow, its second arrow and its composite. -/
theorem faces (a b c : X.Obj) (w : level (simplexDiagram hX).toFunctor (triple a b c)) :
    FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj w) =
        objMap (X.compFirst a b c) w.obj ∧
      FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj w) =
        objMap (X.compSecond a b c) w.obj ∧
      FirstHoCat.obj ((pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).obj w) =
        objMap (X.compComposite a b c) w.obj :=
  ⟨congrArg (fun φ => objMap φ w.obj) (simplexMap_edge₀₁ X a b c),
    congrArg (fun φ => objMap φ w.obj) (simplexMap_edge₁₂ X a b c),
    congrArg (fun φ => objMap φ w.obj) (simplexMap_edge₀₂ X a b c)⟩

/-- For a 2-fold space the category over two objects is the homotopy category of the mapping
object. -/
theorem nonempty_equivalence_hoCat {X : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X)
    (a b : X.Obj) :
    Nonempty (level (simplexDiagram hX).toFunctor (pair a b) ≌ hoCat (X.homSpace a b)) :=
  have := FirstHoCat.isEquivalence_toHoCat (Y := simplexSpace X ![a, b])
    (h := isSegalSpace_simplexSpace hX ![a, b])
  ⟨((FirstHoCat.toHoCat (Y := simplexSpace X ![a, b])
    (h := isSegalSpace_simplexSpace hX ![a, b])).asEquivalence :)⟩

/-- In a complete space of any number of directions the category over two objects is the homotopy
category of the mapping object as defined by induction, arrows being identified when they are
isomorphic in their space of arrows: there path components and isomorphism classes agree. -/
theorem nonempty_equivalence_hoCat_of_complete (hc : IsCompleteNFoldSegal X) (a b : X.Obj) :
    Nonempty (level (simplexDiagram hX).toFunctor (pair a b) ≌ hoCat (X.homSpace a b)) := by
  have hY : IsCompleteNFoldSegal (simplexSpace X ![a, b]) := isCompleteNFoldSegal_homSpace hc a b
  let F := FirstHoCat.toHoCat (Y := simplexSpace X ![a, b])
    (h := isSegalSpace_simplexSpace hX ![a, b])
  have : F.IsEquivalence :=
    { faithful := ⟨fun {p q} u v e => by
        obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
        obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective v
        exact HigherCat.π₀_mk_eq_of_homMk_eq hY e⟩
      full := FirstHoCat.full_toHoCat
      essSurj := ⟨fun p => by
        obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
        exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨(F.asEquivalence :)⟩

/-- The comparison with the homotopy category by generators and relations commutes with the
functors of maps. -/
theorem map_comp_toHoCat {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}
    {h' : IsSegalSpace Y'.zeroSlice} (φ : Y ⟶ Y') :
    FirstHoCat.map (h := h) (h' := h') φ ⋙ FirstHoCat.toHoCat =
      FirstHoCat.toHoCat ⋙ hoCat.map φ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun p q u => heq_of_eq ?_
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  let c' : (Y.homSpace p.obj q.obj).Obj := c
  have e₁ : (FirstHoCat.map (h := h) (h' := h') φ).map (show p ⟶ q from SSet.π₀.mk c') =
      SSet.π₀.mk (objMap (homSpaceMap φ p.obj q.obj) c') := SSet.mapπ₀_mk _ _
  have e₂ := hoCat.map_map_homMk φ c'
  rw [Functor.comp_map, Functor.comp_map]
  erw [e₁]
  exact e₂.symm

/-- The horizontal composition is that of Definition 2.6, read in the homotopy categories: the two
short edges are h₁ of the first and the second arrow of a witness, and the composite of these two,
naturally, h₁ of its composite arrow. -/
theorem hoCat_span (a b c : X.Obj) :
    let T : ∀ {N : ℕ} (v : Fin (N + 1) → X.Obj),
        FirstHoCat (simplexSpace X v) (isSegalSpace_simplexSpace hX v) ⥤
          hoCat (simplexSpace X v) := fun _ => FirstHoCat.toHoCat
    pr (simplexDiagram hX).toFunctor (edge₀₁ a b c) ⋙ T ![a, b] =
        T ![a, b, c] ⋙ hoCat.map (X.compFirst a b c) ∧
      pr (simplexDiagram hX).toFunctor (edge₁₂ a b c) ⋙ T ![b, c] =
        T ![a, b, c] ⋙ hoCat.map (X.compSecond a b c) ∧
      Nonempty (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c ⋙
          (simplexDiagram hX).comp a b c ⋙ T ![a, c] ≅
        T ![a, b, c] ⋙ hoCat.map (X.compComposite a b c)) := by
  intro T
  refine ⟨?_, ?_, ⟨?_⟩⟩
  · rw [← simplexMap_edge₀₁]
    exact map_comp_toHoCat _
  · rw [← simplexMap_edge₁₂]
    exact map_comp_toHoCat _
  · refine (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((isSegalDiagram_simplexDiagram hX).pairIso a b c) _ ≪≫ eqToIso ?_
    rw [← simplexMap_edge₀₂]
    exact map_comp_toHoCat _

/-- Two arrows in one path component of a complete space are isomorphic objects of its homotopy
category, and conversely. -/
theorem π₀_eq_iff_nonempty_iso_hoCat {Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hZ : IsCompleteNFoldSegal Z) (φ ψ : Z.Obj) :
    SSet.π₀.mk φ = SSet.π₀.mk ψ ↔ Nonempty (hoCat.mk φ ≅ hoCat.mk ψ) := by
  have := hZ.2.1 (zeroIndex (n + 1))
  exact ⟨fun h => (nonempty_edge_of_π₀_mk_eq _ h).elim fun e => hoCat.nonempty_iso_of_edge e,
    fun ⟨i⟩ => (isEquivalentObj_iff_of_isCompleteNFoldSegal hZ φ ψ).1
      (isEquivalentObj_of_hoCat_iso hZ i)⟩

/-- The spaces of arrows between 1-morphisms of a complete space are complete. -/
theorem isCompleteNFoldSegal_twoArrows {Y : NUpleSimplicialSpace.{u} ((n + 1) + 2)}
    (hc : IsCompleteNFoldSegal Y) {a b : Y.Obj} (p q : (Y.homSpace a b).Obj) :
    IsCompleteNFoldSegal ((Y.homSpace a b).homSpace p q) :=
  isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc a b) p q

/-- In a complete space of three or more directions the 2-morphisms, which are path components of
spaces of arrows, are the isomorphism classes of objects of h₁ of those spaces, as in the
inductive Definition 2.11. -/
theorem twoMorphism_eq_iff_of_complete {Y : NUpleSimplicialSpace.{u} ((n + 1) + 2)}
    (hc : IsCompleteNFoldSegal Y) {a b : Y.Obj} {p q : (Y.homSpace a b).Obj}
    (φ ψ : ((Y.homSpace a b).homSpace p q).Obj) :
    (SSet.π₀.mk φ : SSet.π₀ (((Y.homSpace a b).homSpace p q).obj
        (op (zeroIndex (n + 1))))) = SSet.π₀.mk ψ ↔ Nonempty (hoCat.mk φ ≅ hoCat.mk ψ) :=
  π₀_eq_iff_nonempty_iso_hoCat (isCompleteNFoldSegal_twoArrows hc p q) φ ψ

/-- The units of the bicategory of the diagram are degeneracies: the identity of `a` is isomorphic
to the degenerate edge of every object over every simplex through `a`. -/
theorem nonempty_iso_id_degen (a : X.Obj) {t : LabelledSimplex X.Obj} (w : point a ⟶ t)
    (W : level (simplexDiagram hX).toFunctor t) :
    Nonempty ((IsSegalDiagram.bicategory hX).id a ≅
      (pr (simplexDiagram hX).toFunctor (degen a ≫ w)).obj W) :=
  ⟨(isSegalDiagram_simplexDiagram hX).baseIso (HomotopyBicategory.basePoint hX) w W⟩

/-- The associator and the unitors of the bicategory come from the simplices of the diagram: over
every object at a simplex the associator compares the two ways to fold three consecutive edges,
and the unitors fold an edge with a degenerate one. -/
theorem associator_unitors_fold {a b c d : X.Obj} {t : LabelledSimplex X.Obj} {ea : pair a b ⟶ t}
    {eb : pair b c ⟶ t} {ez : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t}
    {eabc : pair a d ⟶ t} (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ez ebc)
    (s₃ : TriangleOn eab ez eabc) (s₄ : TriangleOn ea ebc eabc)
    (w : point a ⟶ t) (w' : point b ⟶ t) (hw : pos w 0 = pos ea 0) (hw' : pos w' 0 = pos ea 1)
    (s : TriangleOn (degen a ≫ w) ea ea) (s' : TriangleOn ea (degen b ≫ w') ea)
    {W : level (simplexDiagram hX).toFunctor t}
    {x : level (simplexDiagram hX).toFunctor (pair a b)}
    {y : level (simplexDiagram hX).toFunctor (pair b c)}
    {z : level (simplexDiagram hX).toFunctor (pair c d)}
    (ix : x ⟶ (pr (simplexDiagram hX).toFunctor ea).obj W)
    (iy : y ⟶ (pr (simplexDiagram hX).toFunctor eb).obj W)
    (iz : z ⟶ (pr (simplexDiagram hX).toFunctor ez).obj W) :
    let hP := isSegalDiagram_simplexDiagram hX
    ((IsSegalDiagram.bicategory hX).associator x y z).hom ≫ hP.fold s₄ ix (hP.fold s₂ iy iz) =
        hP.fold s₃ (hP.fold s₁ ix iy) iz ∧
      ((IsSegalDiagram.bicategory hX).leftUnitor x).hom ≫ ix =
          hP.fold s (hP.baseIso (HomotopyBicategory.basePoint hX) w W).hom ix ∧
        ((IsSegalDiagram.bicategory hX).rightUnitor x).hom ≫ ix =
          hP.fold s' ix (hP.baseIso (HomotopyBicategory.basePoint hX) w' W).hom :=
  let hP := isSegalDiagram_simplexDiagram hX
  ⟨hP.assocIso_fold s₁ s₂ s₃ s₄ ix iy iz, hP.leftIso_fold _ w hw s ix,
    hP.rightIso_fold _ w' hw' s' ix⟩

/-- On a constant space there is an object over `x` and `y` exactly when they lie in one path
component. -/
theorem nonempty_level_pair_const_iff (K : SSet.{u}) [SSet.KanComplex K]
    (hX : IsNFoldSegal (NUpleSimplicialSpace.const (0 + 2) K)) (x y : K _⦋0⦌) :
    Nonempty (level (simplexDiagram hX).toFunctor (pair x y)) ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  Iff.trans ⟨fun ⟨f⟩ => ⟨FirstHoCat.obj f⟩, fun ⟨f⟩ => ⟨⟨f⟩⟩⟩
    (nonempty_obj_homSpace_const_iff_π₀_mk_eq 1 K x y)

/-- Morphisms over two objects compose by the witnesses of the mapping object, the first arrow
first. -/
theorem comp_eq_of_witness {a b : X.Obj} {p q r : level (simplexDiagram hX).toFunctor (pair a b)}
    (t : (HigherCat.compSpace (X.homSpace a b).zeroSlice
      ((X.homSpace a b).objZero (FirstHoCat.obj p)) ((X.homSpace a b).objZero (FirstHoCat.obj q))
      ((X.homSpace a b).objZero (FirstHoCat.obj r))) _⦋0⦌) :
    (show p ⟶ q from SSet.π₀.mk ((HigherCat.compSpace.first _ _ _ _).app (op ⦋0⦌) t)) ≫
        (show q ⟶ r from SSet.π₀.mk ((HigherCat.compSpace.second _ _ _ _).app (op ⦋0⦌) t)) =
      (show p ⟶ r from SSet.π₀.mk ((HigherCat.compSpace.composite _ _ _ _).app (op ⦋0⦌) t)) :=
  FirstHoCat.comp_eq (a := p) (b := q) (c := r) ⟨t, rfl, rfl, rfl⟩

/-- A map of labelled simplices acts on morphisms by the induced map of spaces of arrows. -/
theorem map_pr {s t : LabelledSimplex X.Obj} (e : s ⟶ t)
    {p q : level (simplexDiagram hX).toFunctor t}
    (u : p ⟶ q) :
    (pr (simplexDiagram hX).toFunctor e).map u =
      SSet.mapπ₀ (FirstHoCat.arrowMap (simplexMap X e) p.obj q.obj) u :=
  rfl

/-- Over one object there is an object and exactly one morphism between any two, and each
degenerates to an object isomorphic to the identity arrow. -/
theorem level_point (a : X.Obj) :
    Nonempty (level (simplexDiagram hX).toFunctor (point a)) ∧
      ∀ p q : level (simplexDiagram hX).toFunctor (point a), Nonempty (Unique (p ⟶ q)) ∧
        ∃ i : level (simplexDiagram hX).toFunctor (pair a a), FirstHoCat.obj i = X.idHom a ∧
          Nonempty ((pr (simplexDiagram hX).toFunctor (degen a)).obj p ≅ i) :=
  have hP := isSegalDiagram_simplexDiagram hX
  ⟨⟨HomotopyBicategory.basePoint hX a⟩, fun p q =>
    ⟨⟨{ default := (hP.zeroIso p q).hom
        uniq := fun f => hP.zero_hom_ext f _ }⟩,
      (pr (simplexDiagram hX).toFunctor (degen a)).obj (HomotopyBicategory.basePoint hX a),
      HomotopyBicategory.arrow_id (X := X) (hX := hX) ⟨a⟩,
      ⟨(pr (simplexDiagram hX).toFunctor (degen a)).mapIso
        (hP.zeroIso p (HomotopyBicategory.basePoint hX a))⟩⟩⟩

/-- Along the order `0 < 1` in the first of two directions there is an object over `(0, 1)` and
none over `(1, 0)`. -/
theorem level_pair_order :
    IsNFoldSegal orderTwo ∧ ∀ hY : IsNFoldSegal orderTwo,
      Nonempty (level (simplexDiagram (n := 0) hY).toFunctor
          (pair (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2)))) ∧
        IsEmpty (level (simplexDiagram (n := 0) hY).toFunctor
          (pair (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2)))) :=
  ⟨isNFoldSegal_orderTwo, fun hY =>
    ⟨nonempty_orderTwo_arrows.map fun x => (⟨x⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hY _)),
      ⟨fun p => isEmpty_orderTwo_arrows.false (FirstHoCat.obj p)⟩⟩⟩

/-- Its labels carry the Segal condition: the two sides of a witness identify the category over
three objects with the product of the two categories over pairs. -/
theorem isEquivalence_sides (a b c : X.Obj) :
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c).IsEquivalence :=
  (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a b c

/-- The categories of 1-morphisms of the homotopy 2-category are the values at pairs. -/
theorem homCategory_eq (a b : HomotopyBicategory X hX) :
    (a ⟶ b) = level (simplexDiagram hX).toFunctor (pair a.obj b.obj) ∧
      ∀ f g : a ⟶ b, (f ⟶ g) =
        ((show level (simplexDiagram hX).toFunctor (pair a.obj b.obj) from f) ⟶
          (show level (simplexDiagram hX).toFunctor (pair a.obj b.obj) from g)) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The composition of the homotopy 2-category is read through the span at a triple: an inverse of
the two short sides, followed by the long side, the first 1-morphism on the first side. -/
theorem comp_eq_span {a b c : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ c) :
    haveI := isEquivalence_sides (hX := hX) a.obj b.obj c.obj
    f ≫ g = (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).obj
      ((IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj
        c.obj).asEquivalence.inverse.obj
        (f, g)) :=
  rfl

/-- The span at a triple determines the composition of the bicategory of the space: `h` is
isomorphic to the composite of `f` and `g` exactly when some object over the triple has short sides
isomorphic to `f` and `g` and long side isomorphic to `h`. -/
theorem nonempty_iso_comp_iff {a b c : X.Obj} (f : level (simplexDiagram hX).toFunctor (pair a b))
    (g : level (simplexDiagram hX).toFunctor (pair b c))
    (h : level (simplexDiagram hX).toFunctor (pair a c)) :
    Nonempty ((IsSegalDiagram.bicategory hX).comp f g ≅ h) ↔
      ∃ W : level (simplexDiagram hX).toFunctor (triple a b c),
        Nonempty ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj W ≅ f) ∧
          Nonempty ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj W ≅ g) ∧
            Nonempty ((pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).obj W ≅ h) := by
  have hP := isSegalDiagram_simplexDiagram hX
  have := hP.isEquivalence_pairFunctor a b c
  let E := (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c).asEquivalence
  refine ⟨fun ⟨e⟩ => ⟨E.inverse.obj (f, g), ?_⟩, fun ⟨W, ⟨ef⟩, ⟨eg⟩, ⟨eh⟩⟩ => ?_⟩
  · let ε := E.counitIso.app (f, g)
    exact ⟨⟨(CategoryTheory.Prod.fst _ _).mapIso ε⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso ε⟩,
      ⟨e⟩⟩
  · exact ⟨((hP.compFunctor a b c).mapIso (ef.prod eg)).symm ≪≫ (hP.pairIso a b c).app W ≪≫ eh⟩

/-- Two components of a space of arrows are two morphisms. -/
theorem exists_two_morphisms_of_cells (a b : X.Obj)
    (h : ∃ W : (X.homSpace a b).Obj, ∃ u v : SSet.π₀
      (((X.homSpace a b).homSpace W W).obj (op (zeroIndex n))), u ≠ v) :
    ∃ (p : level (simplexDiagram hX).toFunctor (pair a b)) (u v : p ⟶ p), u ≠ v := by
  obtain ⟨W, u, v, h⟩ := h
  exact ⟨⟨W⟩, u, v, h⟩

/-- In the twofold bar construction of the natural numbers some object over the one point has two
endomorphisms. -/
theorem exists_two_morphisms (hX : IsNFoldSegal (bar (0 + 2) ℕ)) (x : (bar (0 + 2) ℕ).Obj) :
    ∃ (p : level (simplexDiagram hX).toFunctor (pair x x)) (u v : p ⟶ p), u ≠ v :=
  exists_two_morphisms_of_cells (n := 0) (X := bar (0 + 2) ℕ) (hX := hX) x x
    (exists_two_cells_bar x)

/-- The horizontal composition of the diagram is that of the bicategory of the space, on
1-morphisms and on 2-morphisms. -/
theorem comp_eq_bicategory {a b c : X.Obj} (f f' : level (simplexDiagram hX).toFunctor (pair a b))
    (g g' : level (simplexDiagram hX).toFunctor (pair b c)) (φ : f ⟶ f') (ψ : g ⟶ g') :
    ((simplexDiagram hX).comp a b c).obj (f, g) = (IsSegalDiagram.bicategory hX).comp f g ∧
      ((simplexDiagram hX).comp a b c).map (φ ×ₘ CategoryStruct.id g) =
          (IsSegalDiagram.bicategory hX).whiskerRight φ g ∧
        ((simplexDiagram hX).comp a b c).map (CategoryStruct.id f ×ₘ ψ) =
          (IsSegalDiagram.bicategory hX).whiskerLeft f ψ :=
  ⟨rfl, rfl, rfl⟩

/-- The horizontal composition of the diagram is composition in the homotopy 2-category. -/
theorem comp_eq_homotopyBicategory {a b c : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = ((simplexDiagram hX).comp a.obj b.obj c.obj).obj (f, g) :=
  rfl

/-- The two short sides of every witness compose to its long side, naturally. -/
theorem nonempty_comp_sides (a b c : X.Obj) :
    Nonempty (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c ⋙
        (simplexDiagram hX).comp a b c ≅
      pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)) :=
  ⟨(isSegalDiagram_simplexDiagram hX).pairIso a b c⟩

/-- Any quasi-inverse gives the same horizontal composition, up to exactly one isomorphism
compatible with the long side. -/
theorem existsUnique_iso_comp (a b c : X.Obj)
    (H : level (simplexDiagram hX).toFunctor (pair a b) ×
        level (simplexDiagram hX).toFunctor (pair b c) ⥤
      level (simplexDiagram hX).toFunctor (pair a c))
    (e : IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c ⋙ H ≅
      pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)) :
    ∃! θ : (simplexDiagram hX).comp a b c ≅ H,
      Functor.isoWhiskerLeft (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c) θ =
        (isSegalDiagram_simplexDiagram hX).pairIso a b c ≪≫ e.symm :=
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a b c
  let F := (Functor.whiskeringLeft _ _ (level (simplexDiagram hX).toFunctor (pair a c))).obj
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c)
  let χ := (isSegalDiagram_simplexDiagram hX).pairIso a b c ≪≫ e.symm
  ⟨F.preimageIso χ, Iso.ext (F.map_preimage χ.hom), fun _ h =>
    Iso.ext (F.map_injective ((congrArg Iso.hom h).trans (F.map_preimage χ.hom).symm))⟩

/-- In the double nerve of a partially ordered monoid a composite is the product, the first factor
on the left. -/
theorem nerveElement_comp_obj (M : Type u) [Monoid M] [PartialOrder M]
    (hX : IsNFoldSegal (doubleNerveSpace M)) (a b c : (doubleNerveSpace M).Obj)
    (f : level (simplexDiagram hX).toFunctor (pair a b))
    (g : level (simplexDiagram hX).toFunctor (pair b c)) :
    nerveElement (M := M) (FirstHoCat.obj (((simplexDiagram hX).comp a b c).obj (f, g))) =
      nerveElement (M := M) (FirstHoCat.obj f) * nerveElement (M := M) (FirstHoCat.obj g) :=
  nerveElement_comp (a := (⟨a⟩ : HomotopyBicategory (doubleNerveSpace M) hX)) (b := ⟨b⟩)
    (c := ⟨c⟩) (fun _ _ => le_antisymm) f g

/-- In the double nerve of the natural numbers under addition, in their order, there is a morphism
over two objects from `f` to `g` exactly when the number of `f` is at most that of `g`. -/
theorem nonempty_hom_iff_le :
    ∃ hX : IsNFoldSegal (doubleNerveSpace (Multiplicative ℕ)),
      ∀ (a b : (doubleNerveSpace (Multiplicative ℕ)).Obj)
        (f g : level (simplexDiagram hX).toFunctor (pair a b)),
        Nonempty (f ⟶ g) ↔
          nerveElement (M := Multiplicative ℕ) (FirstHoCat.obj f) ≤
            nerveElement (M := Multiplicative ℕ) (FirstHoCat.obj g) :=
  ⟨(isCompleteNFoldSegal_monoidNerveSet_comp_discrete (Multiplicative ℕ)
      (fun _ _ => le_antisymm) (fun _ ha => ha.eq_one)).1, fun a b _ _ =>
    ⟨fun ⟨φ⟩ => nerveElement_le_of_hom (a := (⟨a⟩ : HomotopyBicategory _ _)) (b := ⟨b⟩) φ,
      nonempty_hom_of_nerveElement_le (a := (⟨a⟩ : HomotopyBicategory _ _)) (b := ⟨b⟩)⟩⟩

section Map

open FirstHoCat

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  {hC : IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice}
  {hD : IsSegalSpace (discreteSpace.obj (nerve D)).zeroSlice}

/-- The map of nerves of a functor sends an object to its image. -/
theorem firstHoCatMap_ofObj (F : C ⥤ D) (x : C) :
    (FirstHoCat.map (h := hC) (h' := hD) (discreteSpace.map (nerveMap F))).obj (ofObj hC x) =
      ofObj hD (F.obj x) :=
  congrArg FirstHoCat.mk (ComposableArrows.ext₀ rfl)

/-- The map of nerves of a functor sends the class of a morphism to the class of the arrow of
its image. -/
theorem firstHoCatMap_ofHom (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    ∃ c, (FirstHoCat.map (h := hC) (h' := hD) (discreteSpace.map (nerveMap F))).map (ofHom hC f) =
        SSet.π₀.mk c ∧
      (discreteSpace.homObjEquiv (nerve D) _ _ c).edge = (nerve.edgeMk (F.map f)).edge := by
  refine ⟨objMap (homSpaceMap (discreteSpace.map (nerveMap F)) (nerveEquiv.symm x)
    (nerveEquiv.symm y)) ((discreteSpace.nerveHomEquiv x y).symm f), SSet.mapπ₀_mk _ _, ?_⟩
  refine (congrArg SSet.Edge.edge
    (discreteSpace.homObjEquiv_homSpaceMap (φ := nerveMap F) _ _ _)).trans ?_
  rw [discreteSpace.homObjEquiv_eq_edgeMk, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl
    ((show ComposableArrows.hom ((nerve.edgeMk f).map (nerveMap F)).edge = F.map f from rfl).trans
      ((Category.comp_id (F.map f)).symm.trans (Category.id_comp _).symm))

end Map

end Tests

end CobordismLurie.simplexDiagram
