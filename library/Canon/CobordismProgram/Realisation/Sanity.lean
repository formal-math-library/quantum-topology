import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.CobordismProgram.Realisation
import Canon.HigherCat.NUple
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the realisation of an n-uple simplicial space

* A constant diagram realises to its space, naturally in the space.
* A simplicial set, read as a diagram of discrete spaces in one direction, realises to itself: the
  operators act in the directions of the index, not only in the space.
* In two directions an external product of two simplicial sets realises to their product.
* The realisation of two points is two points, not one.
* In one direction it is the diagonal of the bisimplicial set, and takes levelwise weak
  equivalences to weak equivalences.
* It is the coequaliser by which the realisation is defined: its maps to a simplicial set are the
  compatible families of maps from the products of a level with its simplex.
-/

namespace CobordismProgram

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory

namespace RealisationSanity

variable {n : ℕ}

/-- A constant diagram realises to its space. -/
def constIso (n : ℕ) (K : SSet.{0}) :
    (realisation n).obj (NUpleSimplicialSpace.const n K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [realisation, NUpleSimplicialSpace.const]

/-- Every constant diagram has a realisation isomorphic to its space. -/
theorem nonempty_const_iso (n : ℕ) (K : SSet.{0}) :
    Nonempty ((realisation n).obj (NUpleSimplicialSpace.const n K) ≅ K) :=
  ⟨constIso n K⟩

/-- The identification of constant diagrams is natural in the space. -/
theorem constIso_natural {K L : SSet.{0}} (f : K ⟶ L) :
    (realisation n).map ((Functor.const _).map f) ≫ (constIso n L).hom =
      (constIso n K).hom ≫ f := by
  ext q x
  rfl

/-- A simplicial set as a diagram of discrete spaces in one direction. -/
def discreteLevels (K : SSet.{0}) : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ K ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A diagram of discrete spaces in one direction realises to the simplicial set of its
points. -/
def discreteLevelsIso (K : SSet.{0}) : (realisation 1).obj (discreteLevels K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    ext x
    rfl

/-- The index matters: every simplicial set is the realisation of a diagram of discrete spaces. -/
theorem nonempty_discreteLevels_iso (K : SSet.{0}) :
    Nonempty ((realisation 1).obj (discreteLevels K) ≅ K) :=
  ⟨discreteLevelsIso K⟩

/-- Two simplicial sets as a diagram of discrete spaces in two directions. -/
def externalProduct (K L : SSet.{0}) : NUpleSimplicialSpace.{0} 2 where
  obj k := (Functor.const _).obj (K.obj (op (k.unop 0)) × L.obj (op (k.unop 1)))
  map g := (Functor.const _).map
    (TypeCat.ofHom fun p => (K.map (g.unop 0).op p.1, L.map (g.unop 1).op p.2))
  map_id k := by
    ext q p
    exact Prod.ext (congrArg (fun h => h p.1) (K.map_id _)) (congrArg (fun h => h p.2) (L.map_id _))
  map_comp g h := by
    ext q p
    exact Prod.ext (congrArg (fun φ => φ p.1) (K.map_comp (g.unop 0).op (h.unop 0).op))
      (congrArg (fun φ => φ p.2) (L.map_comp (g.unop 1).op (h.unop 1).op))

/-- An operator acts in both directions at once: the realisation of an external product is the
product. -/
theorem realisation_externalProduct_map (K L : SSet.{0}) {q q' : SimplexCategoryᵒᵖ} (f : q ⟶ q')
    (p : K.obj q × L.obj q) :
    ((realisation 2).obj (externalProduct K L)).map f p = (K.map f p.1, L.map f p.2) :=
  rfl

/-- The edges of the realisation of an external product are the pairs of edges, so every direction
takes part in the diagonal. -/
theorem card_edges_externalProduct (K L : SSet.{0}) :
    Nat.card (((realisation 2).obj (externalProduct K L)) _⦋1⦌) =
      Nat.card (K _⦋1⦌) * Nat.card (L _⦋1⦌) :=
  Nat.card_prod (K _⦋1⦌) (L _⦋1⦌)

/-- The realisation of two points has exactly two vertices. -/
theorem card_vertices_two_points :
    Nat.card (((realisation n).obj
      (NUpleSimplicialSpace.const n ((Functor.const SimplexCategoryᵒᵖ).obj Bool : SSet.{0}))) _⦋0⦌) = 2 :=
  (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool

/-- In one direction the realisation is the diagonal of the bisimplicial set. -/
def diagonalIso (X : NUpleSimplicialSpace.{0} 1) :
    (realisation 1).obj X ≅
      BisSet.diagonal.obj (Functor.uncurry.obj ((diagonalIndex 1).op ⋙ X)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (X.map ((diagonalIndex 1).op.map f)).naturality f

/-- Every bisimplicial set read in one direction realises to its diagonal. -/
theorem nonempty_iso_diagonal (X : NUpleSimplicialSpace.{0} 1) :
    Nonempty ((realisation 1).obj X ≅
      BisSet.diagonal.obj (Functor.uncurry.obj ((diagonalIndex 1).op ⋙ X))) :=
  ⟨diagonalIso X⟩

/-- In one direction the realisation takes levelwise weak equivalences to weak equivalences, as
geometric realisation does. -/
theorem isWeakEquivalence_realisation_one_map {X Y : NUpleSimplicialSpace.{0} 1} (α : X ⟶ Y)
    (h : ∀ k, IsWeakEquivalence (α.app k)) : IsWeakEquivalence ((realisation 1).map α) := by
  have e : (realisation 1).map α ≫ (diagonalIso Y).hom =
      (diagonalIso X).hom ≫ Bisimplicial.diag.map (Functor.whiskerLeft (diagonalIndex 1).op α) :=
    SSet.hom_ext fun _ => rfl
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (diagonalIso Y).hom) ?_
  rw [e]
  exact (isWeakEquivalence_of_isIso (diagonalIso X).hom).comp
    (Bisimplicial.isWeakEquivalence_diag_map (Functor.whiskerLeft (diagonalIndex 1).op α)
      fun _ => h _)

/-! ### The coequaliser -/

/-- The simplex of a multi-index `k`: the product of the standard simplices of its entries. -/
def multiSimplex (n : ℕ) : (Fin n → SimplexCategory) ⥤ SSet.{0} :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (diagonalIndex n).op

/-- Moving a point of the level `k` to the diagonal commutes with the operators. -/
theorem map_map_app (X : NUpleSimplicialSpace.{0} n) {k : Fin n → SimplexCategory}
    {q q' : SimplexCategoryᵒᵖ} (f : q ⟶ q') (x : (X.obj (op k)).obj q)
    (s : (diagonalIndex n).obj q.unop ⟶ k) :
    (X.map ((diagonalIndex n).map f.unop ≫ s).op).app q' ((X.obj (op k)).map f x) =
      ((realisation n).obj X).map f ((X.map s.op).app q x) := by
  have h := congrArg (fun φ => φ x) ((X.map s.op).naturality f)
  rw [op_comp, Functor.map_comp]
  exact congrArg ((X.map ((diagonalIndex n).op.map f)).app q') h

/-- The map to the realisation from the product of a level with its simplex. -/
def simplexMap (X : NUpleSimplicialSpace.{0} n) (k : Fin n → SimplexCategory) :
    X.obj (op k) ⊗ (multiSimplex n).obj k ⟶ (realisation n).obj X where
  app q := TypeCat.ofHom fun p => (X.map (Quiver.Hom.op p.2)).app q p.1
  naturality _ _ f := by
    ext p
    exact map_map_app X f p.1 p.2

/-- The maps to the realisation agree along every operator `k ⟶ l` of the index. -/
theorem simplexMap_compatible (X : NUpleSimplicialSpace.{0} n) {k l : Fin n → SimplexCategory}
    (h : k ⟶ l) :
    X.obj (op l) ◁ (multiSimplex n).map h ≫ simplexMap X l =
      X.map h.op ▷ (multiSimplex n).obj k ≫ simplexMap X k := by
  ext q p
  exact congrArg (fun φ => φ.app q p.1) (X.map_comp h.op (Quiver.Hom.op p.2))

/-- The realisation is the coequaliser that defines it: a family of maps from the products of a
level with its simplex that agree along every operator comes from exactly one map from the
realisation. -/
theorem existsUnique_desc (X : NUpleSimplicialSpace.{0} n) (K : SSet.{0})
    (g : ∀ k : Fin n → SimplexCategory, X.obj (op k) ⊗ (multiSimplex n).obj k ⟶ K)
    (hg : ∀ {k l : Fin n → SimplexCategory} (h : k ⟶ l),
      X.obj (op l) ◁ (multiSimplex n).map h ≫ g l = X.map h.op ▷ (multiSimplex n).obj k ≫ g k) :
    ∃! φ : (realisation n).obj X ⟶ K, ∀ k, simplexMap X k ≫ φ = g k := by
  have key {k l : Fin n → SimplexCategory} (h : k ⟶ l) (q : SimplexCategoryᵒᵖ)
      (x : (X.obj (op l)).obj q) (s : (diagonalIndex n).obj q.unop ⟶ k) :
      (g l).app q (x, s ≫ h) = (g k).app q ((X.map h.op).app q x, s) :=
    congrArg (fun φ => φ.app q (x, s)) (hg h)
  refine ⟨{ app := fun q => TypeCat.ofHom fun x =>
              (g ((diagonalIndex n).obj q.unop)).app q (x, 𝟙 _)
            naturality := fun q q' f => ?_ }, fun k => ?_, fun φ hφ => ?_⟩
  · ext x
    have h := congrArg (fun φ => φ (x, 𝟙 _)) ((g ((diagonalIndex n).obj q.unop)).naturality f)
    refine Eq.trans ?_ h
    refine (key ((diagonalIndex n).map f.unop) q' _ (𝟙 _)).symm.trans ?_
    exact congrArg (fun s => (g ((diagonalIndex n).obj q.unop)).app q' (_, s))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · ext q p
    exact (key p.2 q p.1 (𝟙 _)).symm.trans
      (congrArg (fun s => (g k).app q (p.1, s)) (Category.id_comp _))
  · ext q x
    have h := congrArg (fun φ => φ.app q (x, 𝟙 _)) (hφ ((diagonalIndex n).obj q.unop))
    refine Eq.trans (congrArg (φ.app q) ?_) h
    exact (congrArg (fun φ => φ.app q x) (X.map_id _)).symm

end RealisationSanity

end CobordismProgram
