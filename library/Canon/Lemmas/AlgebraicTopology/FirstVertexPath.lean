import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Paths starting at zero in a simplicial object

For a simplicial object `X` of an abelian category, `X.pathObject` has as `n`-simplices the
`(n + 1)`-simplices whose first vertex is zero; the omitted face gives a map to `X`.  A map whose
normalised chain map is null homotopic lifts to the path object.

## Main definitions

* `SimplexCategory.consVertex`: adjoining a first vertex.
* `CategoryTheory.SimplicialObject.pathObject`, `CategoryTheory.SimplicialObject.pathEnd`

## Main results

* `CategoryTheory.SimplicialObject.exists_pathEnd_eq`
-/

universe v u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SimplexCategory

/-- The map that fixes a new first vertex. -/
def consVertexMap {m n : SimplexCategory} (θ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  Hom.mk ⟨Fin.cases 0 fun j => (θ.toOrderHom j).succ, fun a b h => by
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      induction b using Fin.cases with
      | zero => simp at h
      | succ b => simpa using θ.toOrderHom.monotone (by simpa using h)⟩

/-- Adjoining a first vertex. -/
def consVertex : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map := consVertexMap
  map_id _ := Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl)))
  map_comp _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl)))

/-- The inclusion of the old vertices. -/
def consVertexIncl : 𝟭 SimplexCategory ⟶ consVertex where
  app n := δ (n := n.len) 0
  naturality _ _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The first vertex. -/
def consVertexPoint : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ consVertex where
  app n := const ⦋0⦌ ⦋n.len + 1⦌ 0
  naturality _ _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- Adjoining a vertex to a face map gives the next face map. -/
theorem consVertex_δ {n : ℕ} (i : Fin (n + 2)) :
    consVertex.map (δ i) = δ i.succ := by
  refine Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases ?_ fun j => ?_)))
  · exact (Fin.succ_succAbove_zero i).symm
  · exact (Fin.succ_succAbove_succ i j).symm

end SimplexCategory

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SimplicialObject C)

/-- The décalage that adjoins a first vertex. -/
abbrev consObject : SimplicialObject C :=
  SimplexCategory.consVertex.op ⋙ X

/-- The first vertex of a simplex of the décalage. -/
def consObjectVertex : consObject X ⟶ (Functor.const _).obj (X _⦋0⦌) where
  app n := X.map (SimplexCategory.consVertexPoint.app n.unop).op
  naturality n m f := by
    change X.map _ ≫ X.map _ = X.map _ ≫ 𝟙 _
    rw [Category.comp_id, ← X.map_comp]
    exact congrArg X.map (congrArg Quiver.Hom.op
      ((SimplexCategory.consVertexPoint.naturality f.unop).symm.trans (Category.id_comp _)))

/-- The paths with first vertex zero. -/
def pathObject : SimplicialObject C :=
  kernel (consObjectVertex X)

/-- A path as a simplex of one dimension more. -/
def pathIncl : pathObject X ⟶ consObject X :=
  kernel.ι _

instance : Mono (pathIncl X) :=
  inferInstanceAs (Mono (kernel.ι _))

instance (n : SimplexCategoryᵒᵖ) : Mono ((pathIncl X).app n) :=
  inferInstance

/-- The first vertex of a path is zero. -/
@[reassoc]
theorem pathIncl_vertex (n : SimplexCategoryᵒᵖ) :
    (pathIncl X).app n ≫ X.map (SimplexCategory.consVertexPoint.app n.unop).op = 0 :=
  NatTrans.congr_app (kernel.condition (consObjectVertex X)) n

/-- The end of a path: the face opposite to its first vertex. -/
def pathEnd : pathObject X ⟶ X where
  app n := (pathIncl X).app n ≫ X.map (SimplexCategory.consVertexIncl.app n.unop).op
  naturality n m f := by
    rw [← Category.assoc, (pathIncl X).naturality f, Category.assoc, Category.assoc,
      Functor.comp_map, ← X.map_comp, ← X.map_comp]
    exact congrArg (fun g => (pathIncl X).app n ≫ X.map g) (congrArg Quiver.Hom.op
      (SimplexCategory.consVertexIncl.naturality f.unop).symm)

/-- A path as a simplex of one dimension more, in a fixed degree. -/
def pathSimplex (n : ℕ) : (pathObject X) _⦋n⦌ ⟶ X _⦋n + 1⦌ :=
  (pathIncl X).app (op ⦋n⦌)

instance (n : ℕ) : Mono (pathSimplex X n) :=
  inferInstanceAs (Mono ((pathIncl X).app (op ⦋n⦌)))

/-- The first vertex of a path is zero, in a fixed degree. -/
@[reassoc]
theorem pathSimplex_vertex (n : ℕ) :
    pathSimplex X n ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0 :=
  pathIncl_vertex X (op ⦋n⦌)

/-- A map to the paths. -/
def liftPath {T : C} {n : ℕ} (g : T ⟶ X _⦋n + 1⦌)
    (hg : g ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0) :
    T ⟶ (pathObject X) _⦋n⦌ :=
  ((KernelFork.mapIsLimit _ (kernelIsKernel (consObjectVertex X))
    ((evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌))).lift (KernelFork.ofι g hg) :)

/-- A lifted map, as a simplex of one dimension more. -/
@[reassoc (attr := simp)]
theorem liftPath_simplex {T : C} {n : ℕ} (g : T ⟶ X _⦋n + 1⦌)
    (hg : g ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0) :
    liftPath X g hg ≫ pathSimplex X n = g :=
  (KernelFork.mapIsLimit _ (kernelIsKernel (consObjectVertex X))
    ((evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌))).fac _ WalkingParallelPair.zero

/-- The faces of a path. -/
@[reassoc]
theorem pathObject_δ {n : ℕ} (i : Fin (n + 2)) :
    (pathObject X).δ i ≫ pathSimplex X n = pathSimplex X (n + 1) ≫ X.δ i.succ := by
  refine ((pathIncl X).naturality (SimplexCategory.δ i).op).trans ?_
  exact congrArg (fun g => pathSimplex X (n + 1) ≫ X.map g)
    (congrArg Quiver.Hom.op (SimplexCategory.consVertex_δ i))

/-- The end of a path is its zeroth face. -/
theorem pathEnd_app (n : ℕ) : (pathEnd X).app (op ⦋n⦌) = pathSimplex X n ≫ X.δ 0 :=
  rfl

omit [Abelian C] in
/-- The first vertex of a face. -/
theorem δ_succ_vertex {n : ℕ} (i : Fin (n + 2)) :
    X.δ i.succ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op := by
  rw [δ_def, ← X.map_comp, ← op_comp, SimplexCategory.const_comp]
  exact congrArg (fun j => X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op)
    (Fin.succ_succAbove_zero i)

/-- A simplex whose last face vanishes has first vertex zero. -/
theorem vertex_eq_zero {T : C} {n : ℕ} (g : T ⟶ X _⦋n + 1⦌)
    (hg : g ≫ X.δ (Fin.last (n + 1)) = 0) :
    g ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0 := by
  have : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ (Fin.last (n + 1)) := by
    rw [SimplexCategory.const_comp]
    exact congrArg _ (by simp [SimplexCategory.δ])
  rw [this, op_comp, X.map_comp, ← δ_def, reassoc_of% hg, zero_comp]

section Moore

open AlgebraicTopology

variable {T : C}

/-- A normalised chain as a simplex. -/
def mooreSimplex (n : ℕ) : ((normalizedMooreComplex C).obj X).X n ⟶ X _⦋n⦌ :=
  (inclusionOfMooreComplexMap X).f n

instance (n : ℕ) : Mono (mooreSimplex X n) :=
  inferInstanceAs (Mono (NormalizedMooreComplex.objX X n).arrow)

/-- A map to the normalised chains. -/
def toMoore {n : ℕ} (g : T ⟶ X _⦋n⦌) (hg : (NormalizedMooreComplex.objX X n).Factors g) :
    T ⟶ ((normalizedMooreComplex C).obj X).X n :=
  Subobject.factorThru _ g hg

/-- A map to the normalised chains, as simplices. -/
@[reassoc (attr := simp)]
theorem toMoore_simplex {n : ℕ} (g : T ⟶ X _⦋n⦌)
    (hg : (NormalizedMooreComplex.objX X n).Factors g) : toMoore X g hg ≫ mooreSimplex X n = g :=
  Subobject.factorThru_arrow _ g hg

/-- A map killed by all faces but the zeroth lies in the normalised complex. -/
theorem factors_objX {n : ℕ} (g : T ⟶ X _⦋n + 1⦌) (hg : ∀ i : Fin (n + 1), g ≫ X.δ i.succ = 0) :
    (NormalizedMooreComplex.objX X (n + 1)).Factors g :=
  (Subobject.finset_inf_factors _).2 fun i _ => kernelSubobject_factors _ _ (hg i)

/-- The normalised chains are killed by all faces but the zeroth. -/
@[reassoc]
theorem mooreSimplex_δ_succ {n : ℕ} (i : Fin (n + 1)) :
    mooreSimplex X (n + 1) ≫ X.δ i.succ = 0 :=
  AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap n i (by omega)

/-- The differential of the normalised complex is the zeroth face. -/
@[reassoc]
theorem d_mooreSimplex (n : ℕ) :
    ((normalizedMooreComplex C).obj X).d (n + 1) n ≫ mooreSimplex X n =
      mooreSimplex X (n + 1) ≫ X.δ 0 :=
  ((inclusionOfMooreComplexMap X).comm (n + 1) n).symm.trans <| by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.comp_sum,
      Fin.sum_univ_succ]
    simp only [Preadditive.comp_zsmul, Fin.val_zero, pow_zero, one_smul]
    refine (add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_))
    change _ • (mooreSimplex X (n + 1) ≫ X.δ i.succ) = 0
    rw [mooreSimplex_δ_succ, smul_zero]

/-- The chain map of a simplicial map, on normalised chains. -/
@[reassoc]
theorem map_mooreSimplex {Y : SimplicialObject C} (f : Y ⟶ X) (n : ℕ) :
    ((normalizedMooreComplex C).map f).f n ≫ mooreSimplex X n =
      mooreSimplex Y n ≫ f.app (op ⦋n⦌) :=
  congr($((inclusionOfMooreComplex C).naturality f).f n)

/-- A map whose normalised chain map is null homotopic lifts to the paths that start at zero. -/
theorem exists_pathEnd_eq {P : SimplicialObject C} (f : P ⟶ X)
    (h : Homotopy ((normalizedMooreComplex C).map f) 0) :
    ∃ g : P ⟶ pathObject X, g ≫ pathEnd X = f := by
  let N := normalizedMooreComplex C
  let a (n : ℕ) : (N.obj P).X n ⟶ X _⦋n + 1⦌ :=
    h.hom n (n + 1) ≫ mooreSimplex X (n + 1)
  have ha (n : ℕ) (i : Fin (n + 1)) : a n ≫ X.δ i.succ = 0 := by
    rw [Category.assoc, mooreSimplex_δ_succ, comp_zero]
  -- the lift in degree `n`: `h`, corrected by a degeneracy of `d ≫ h`
  let b : ∀ n, (N.obj P).X n ⟶ X _⦋n + 1⦌
    | 0 => a 0
    | n + 1 => a (n + 1) + (N.obj P).d (n + 1) n ≫ a n ≫ X.σ 0
  have hb (n : ℕ) : b n ≫ X.δ 0 =
      mooreSimplex P n ≫ f.app (op ⦋n⦌) := by
    rw [← map_mooreSimplex X f n, h.comm n, HomologicalComplex.zero_f, add_zero]
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      refine Eq.trans ?_ (congrArg (· ≫ _) (zero_add _)).symm
      exact (Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans
        (congrArg (h.hom 0 1 ≫ ·) (d_mooreSimplex X 0))).symm)
    | succ n =>
      have hσ : X.σ (n := n + 1) 0 ≫ X.δ 0 = 𝟙 _ := X.δ_comp_σ_self (i := 0)
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, hσ, Category.comp_id]
      refine (add_comm _ _).trans (congrArg₂ (· + ·) (Category.assoc _ _ _).symm ?_)
      exact ((Category.assoc _ _ _).trans (congrArg (h.hom (n + 1) (n + 2) ≫ ·)
        (d_mooreSimplex X (n + 1)))).symm
  have hone (n : ℕ) : b (n + 1) ≫ X.δ 1 = (N.obj P).d (n + 1) n ≫ a n := by
    have hσ : X.σ (n := n + 1) 0 ≫ X.δ 1 = 𝟙 _ := X.δ_comp_σ_succ (i := 0)
    rw [Preadditive.add_comp, show (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl, ha,
      zero_add, Category.assoc, Category.assoc]
    exact congrArg (fun g => (N.obj P).d (n + 1) n ≫ a n ≫ g) hσ |>.trans (by simp)
  have hhigh (n : ℕ) (i : Fin (n + 1)) : b (n + 1) ≫ X.δ i.succ.succ = 0 := by
    have hσ : X.σ (n := n + 1) 0 ≫ X.δ i.succ.succ = X.δ i.succ ≫ X.σ 0 :=
      X.δ_comp_σ_of_gt (i := i.succ) (j := 0) (Fin.succ_pos i)
    rw [Preadditive.add_comp, ha, zero_add, Category.assoc, Category.assoc, hσ,
      reassoc_of% ha n i, zero_comp, comp_zero]
  have hvertex : ∀ n, b n ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0
    | 0 => vertex_eq_zero X _ (ha 0 0)
    | n + 1 => vertex_eq_zero X _ (hhigh n (Fin.last n))
  let y (n : ℕ) : (N.obj P).X n ⟶ (pathObject X) _⦋n⦌ := liftPath X (b n) (hvertex n)
  have hy : ∀ n, (NormalizedMooreComplex.objX (pathObject X) n).Factors (y n)
    | 0 => Subobject.top_factors _
    | n + 1 => factors_objX _ _ fun i => by
      rw [← cancel_mono (pathSimplex X n), Category.assoc, pathObject_δ,
        liftPath_simplex_assoc, hhigh, zero_comp]
  let φ : N.obj P ⟶ N.obj (pathObject X) :=
    { f := fun n => toMoore _ (y n) (hy n)
      comm' := fun i j hij => by
        obtain rfl : j + 1 = i := hij
        rw [← cancel_mono (mooreSimplex (pathObject X) j), Category.assoc, Category.assoc,
          d_mooreSimplex, toMoore_simplex_assoc, toMoore_simplex,
          ← cancel_mono (pathSimplex X j), Category.assoc, Category.assoc, pathObject_δ,
          liftPath_simplex_assoc, liftPath_simplex]
        refine (hone j).trans ?_
        cases j with
        | zero => rfl
        | succ j =>
          rw [show b (j + 1) = a (j + 1) + (N.obj P).d (j + 1) j ≫ a j ≫ X.σ 0 from rfl,
            Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp, add_zero] }
  let E := (Abelian.DoldKan.equivalence (A := C)).functor
  refine ⟨E.preimage φ, E.map_injective ?_⟩
  rw [E.map_comp]
  refine (congrArg (· ≫ E.map (pathEnd X)) (E.map_preimage φ)).trans ?_
  change φ ≫ N.map (pathEnd X) = N.map f
  ext n
  rw [← cancel_mono (mooreSimplex X n), HomologicalComplex.comp_f, Category.assoc,
    map_mooreSimplex, map_mooreSimplex, toMoore_simplex_assoc, pathEnd_app,
    liftPath_simplex_assoc]
  exact hb n

end Moore

end CategoryTheory.SimplicialObject
