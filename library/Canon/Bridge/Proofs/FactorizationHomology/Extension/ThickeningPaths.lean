/-
Path classes read off the simplices of an operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SingularPaths
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Simplices of an operadic nerve as morphisms and paths

A simplicial functor from the simplicial thickening of a linear order to the families of objects
of a topological category gives a morphism for every path in the order and a class of paths of
morphisms for every inclusion of paths, functorially and compatibly with composition.

* `pointHom`, `thickClass`: these morphisms and classes.
* `thickClass_trans`, `thickClass_comp`: functoriality and compatibility with composition.
* `pointHom_comp_functor`, `thickClass_comp_functor`: compatibility with monotone maps.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {J : Type u} [LinearOrder J]
  (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (OperadicNerve.Fam U hC))

/-- The morphism of families of a path in the order. -/
abbrev pointHom {i j : SimplicialThickening J} (p : i ⟶ j) : S.obj i ⟶ S.obj j :=
  (CoherentNerve.underlying S).map p

/-- The singular simplex of a chain of inclusions of paths. -/
def chainSimplex {i j : SimplicialThickening J} {n : ℕ} (x : (nerve (i ⟶ j)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of (S.obj i ⟶ S.obj j))) _⦋n⦌ :=
  (S.map i j).app _ x

theorem chainSimplex_map {i j : SimplicialThickening J} {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (x : (nerve (i ⟶ j)) _⦋n⦌) :
    chainSimplex S ((nerve (i ⟶ j)).map g.op x) =
      (TopCat.toSSet.obj (TopCat.of (S.obj i ⟶ S.obj j))).map g.op (chainSimplex S x) :=
  NatTrans.naturality_apply (S.map i j) g.op x

/-- The singular edge of an inclusion of paths. -/
def pathSimplex {i j : SimplicialThickening J} {p q : i ⟶ j} (v : p ⟶ q) :
    (TopCat.toSSet.obj (TopCat.of (S.obj i ⟶ S.obj j))) _⦋1⦌ :=
  chainSimplex S (ComposableArrows.mk₁ v)

theorem homEquiv'_path {i j : SimplicialThickening J} (p : i ⟶ j) :
    (SimplicialCategory.homEquiv' i j p : (nerve (i ⟶ j)) _⦋0⦌) = ComposableArrows.mk₀ p :=
  ComposableArrows.ext₀ rfl

theorem pointHom_eq {i j : SimplicialThickening J} (p : i ⟶ j) :
    pointHom S p = TopCat.toSSetObj₀Equiv (chainSimplex S (ComposableArrows.mk₀ p)) := by
  refine (CoherentNerve.underlying_map S p).trans ?_
  refine (OperadicNerve.Fam.homEquiv'_symm_eq _).trans ?_
  rw [← homEquiv'_path p]
  rfl

theorem vertex_of_chain {i j : SimplicialThickening J} {n : ℕ}
    (x : (nerve (i ⟶ j)) _⦋n⦌) (l : Fin (n + 1)) (p : i ⟶ j)
    (h : (show ComposableArrows (i ⟶ j) n from x).obj l = p) :
    singularVertex (chainSimplex S x) l = pointHom S p := by
  refine Eq.trans ?_ (pointHom_eq S p).symm
  have e : (nerve (i ⟶ j)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ l).op x =
      ComposableArrows.mk₀ p := ComposableArrows.ext₀ h
  have h' := chainSimplex_map S (SimplexCategory.const ⦋0⦌ ⦋n⦌ l) x
  rw [e] at h'
  exact congrArg (fun z => TopCat.toSSetObj₀Equiv (X := TopCat.of (S.obj i ⟶ S.obj j)) z) h'.symm

/-- The class of paths of morphisms of an inclusion of paths. -/
def thickClass {i j : SimplicialThickening J} {p q : i ⟶ j} (v : p ⟶ q) :
    Path.Homotopic.Quotient (pointHom S p) (pointHom S q) :=
  .mk ((edgeOfSimplex (pathSimplex S v) 0 1).cast
    (vertex_of_chain S (ComposableArrows.mk₁ v) 0 p rfl).symm
    (vertex_of_chain S (ComposableArrows.mk₁ v) 1 q rfl).symm)

/-- The class of an inclusion is read in every chain that contains it. -/
theorem thickClass_eq_edgeOfSimplex {i j : SimplicialThickening J} {n : ℕ}
    (x : (nerve (i ⟶ j)) _⦋n⦌) {a b : Fin (n + 1)} (hab : a ≤ b) {p q : i ⟶ j}
    (ha : (show ComposableArrows (i ⟶ j) n from x).obj a = p)
    (hb : (show ComposableArrows (i ⟶ j) n from x).obj b = q) (v : p ⟶ q) :
    thickClass S v = .mk ((edgeOfSimplex (X := TopCat.of (S.obj i ⟶ S.obj j))
      (chainSimplex S x) a b).cast (vertex_of_chain S x a p ha).symm
        (vertex_of_chain S x b q hb).symm) := by
  have hx : (nerve (i ⟶ j)).map (SimplexCategory.mkOfLe a b hab).op x =
      ComposableArrows.mk₁ v := by
    subst ha hb
    refine ComposableArrows.ext₁ rfl rfl ?_
    apply InducedCategory.hom_ext
    exact Subsingleton.elim _ _
  have hs : pathSimplex S v =
      (TopCat.toSSet.obj (TopCat.of (S.obj i ⟶ S.obj j))).map
        (SimplexCategory.mkOfLe a b hab).op (chainSimplex S x) :=
    (congrArg (chainSimplex S) hx).symm.trans (chainSimplex_map S _ x)
  exact Path.Homotopic.Quotient.eq.2
    (edgeOfSimplex_face (X := TopCat.of (S.obj i ⟶ S.obj j)) (SimplexCategory.mkOfLe a b hab)
      (chainSimplex S x) (s₁ := pathSimplex S v) hs (a := a) (b := b) rfl rfl
      (vertex_of_chain S (ComposableArrows.mk₁ v) 0 p rfl).symm
      (vertex_of_chain S (ComposableArrows.mk₁ v) 1 q rfl).symm
      (vertex_of_chain S x a p ha).symm (vertex_of_chain S x b q hb).symm)

/-- The classes are functorial. -/
theorem thickClass_trans {i j : SimplicialThickening J} {p q r : i ⟶ j} (v : p ⟶ q) (v' : q ⟶ r) :
    thickClass S (v ≫ v') = (thickClass S v).trans (thickClass S v') := by
  refine (thickClass_eq_edgeOfSimplex S (ComposableArrows.mk₂ v v') (a := 0) (b := 2) (by decide)
    rfl rfl (v ≫ v')).trans (Eq.trans ?_ (congrArg₂ Path.Homotopic.Quotient.trans
      (thickClass_eq_edgeOfSimplex S (ComposableArrows.mk₂ v v') (a := 0) (b := 1) (by decide)
        rfl rfl v).symm
      (thickClass_eq_edgeOfSimplex S (ComposableArrows.mk₂ v v') (a := 1) (b := 2) (by decide)
        rfl rfl v').symm))
  refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_trans _ _)
  refine Eq.trans (Path.Homotopic.Quotient.eq.2 ((edgeOfSimplex_trans _ 0 1 2).pathCast _ _))
    (congrArg Path.Homotopic.Quotient.mk (trans_cast _ _ _
      (vertex_of_chain S (ComposableArrows.mk₂ v v') 1 q rfl).symm _))

/-- The identity has the constant class. -/
theorem thickClass_id {i j : SimplicialThickening J} (p : i ⟶ j) :
    thickClass S (𝟙 p) = .refl _ := by
  refine (thickClass_eq_edgeOfSimplex S (ComposableArrows.mk₀ p) (a := 0) (b := 0) le_rfl rfl rfl
    (𝟙 p)).trans (Eq.trans ?_ (Path.Homotopic.Quotient.mk_refl _))
  refine Path.Homotopic.Quotient.eq.2 (((edgeOfSimplex_self _ 0).pathCast _ _).trans ?_)
  exact homotopic_of_forall_eq fun t => (vertex_of_chain S (ComposableArrows.mk₀ p) 0 p rfl)

theorem singularMap_eComp {X Y Z : OperadicNerve.Fam U hC}
    (s : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))) _⦋1⦌)
    (s' : (TopCat.toSSet.obj (TopCat.of (Y ⟶ Z))) _⦋1⦌) (x : stdSimplex ℝ (Fin 2)) :
    singularMap (X := TopCat.of (X ⟶ Z)) ((eComp SSet X Y Z).app (op ⦋1⦌) (s, s')) x =
      singularMap s x ≫ singularMap s' x :=
  OperadicNerve.Fam.simplexMap_sComp (d := op ⦋1⦌) s s' x

/-- Composition of morphisms of families on classes of paths. -/
def classComp {X Y Z : OperadicNerve.Fam U hC} {a a' : X ⟶ Y} {b b' : Y ⟶ Z}
    (α : Path.Homotopic.Quotient a a') (β : Path.Homotopic.Quotient b b') :
    Path.Homotopic.Quotient (a ≫ b) (a' ≫ b') :=
  (Path.Homotopic.prod α β).map
    ⟨fun z => z.1 ≫ z.2, OperadicNerve.Fam.continuous_comp_hom X Y Z⟩

theorem pointHom_comp {i j l : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ l) :
    pointHom S (p ≫ q) = pointHom S p ≫ pointHom S q :=
  (CoherentNerve.underlying S).map_comp p q

/-- The classes are compatible with composition. -/
theorem thickClass_comp {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l}
    (v : p ⟶ p') (v' : q ⟶ q') (vv : p ≫ q ⟶ p' ≫ q') :
    thickClass S vv = (classComp (thickClass S v) (thickClass S v')).cast (pointHom_comp S p q)
      (pointHom_comp S p' q') := by
  have hvv : ComposableArrows.mk₁ vv = (eComp SSet i j l).app (op ⦋1⦌)
      (ComposableArrows.mk₁ v, ComposableArrows.mk₁ v') :=
    ComposableArrows.ext₁ rfl rfl (by apply InducedCategory.hom_ext; exact Subsingleton.elim _ _)
  have h : (S.map i l).app (op ⦋1⦌) ((eComp SSet i j l).app (op ⦋1⦌)
      (ComposableArrows.mk₁ v, ComposableArrows.mk₁ v')) =
        (eComp SSet (S.obj i) (S.obj j) (S.obj l)).app (op ⦋1⦌)
          (pathSimplex S v, pathSimplex S v') :=
    by
      have h₀ := NatTrans.congr_app (S.map_comp i j l) (op ⦋1⦌)
      exact ConcreteCategory.congr_hom h₀
        ((ComposableArrows.mk₁ v, ComposableArrows.mk₁ v') :
          ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{u}).obj (op ⦋1⦌))
  have hs : pathSimplex S vv = (eComp SSet (S.obj i) (S.obj j) (S.obj l)).app (op ⦋1⦌)
      (pathSimplex S v, pathSimplex S v') :=
    (congrArg (fun z => (S.map i l).app (op ⦋1⦌) z) hvv).trans h
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  exact (congrArg (fun z => singularMap (X := TopCat.of (S.obj i ⟶ S.obj l)) z _) hs).trans
    (singularMap_eComp _ _ _)

/-! ### Monotone maps -/

variable {J' : Type u} [LinearOrder J'] (f : J' →o J)

theorem pointHom_comp_functor {i j : SimplicialThickening J'} (p : i ⟶ j) :
    pointHom ((SimplicialThickening.functor f).comp SSet S) p =
      pointHom S ((SimplicialThickening.functorMap f i j).obj p) := by
  rw [pointHom_eq, pointHom_eq]
  exact congrArg (fun z => TopCat.toSSetObj₀Equiv (X := TopCat.of (_ ⟶ _))
    ((S.map _ _).app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)

/-- The classes of a restricted functor are those of the images. -/
theorem thickClass_comp_functor {i j : SimplicialThickening J'} {p q : i ⟶ j} (v : p ⟶ q) :
    thickClass ((SimplicialThickening.functor f).comp SSet S) v =
      (thickClass S ((SimplicialThickening.functorMap f i j).map v)).cast
        (pointHom_comp_functor S f p) (pointHom_comp_functor S f q) := by
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  exact congrArg (fun z => singularMap (X := TopCat.of (_ ⟶ _)) ((S.map _ _).app (op ⦋1⦌) z) _)
    (ComposableArrows.ext₁ rfl rfl (by apply InducedCategory.hom_ext; exact Subsingleton.elim _ _))

end FactorizationHomology.Bridge

end
