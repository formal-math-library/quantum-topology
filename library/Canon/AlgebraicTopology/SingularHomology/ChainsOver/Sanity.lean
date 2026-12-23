import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.AlgebraicTopology.SingularHomology.Chains
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for singular chains with coefficients in a commutative ring

* The chains: in each degree the singular simplices are a basis; over the one-point space
  `S_q(pt; R) ≅ R`, over the empty space `S_q(∅; R) = 0`.
* The boundary: the formula on a simplex; `∂ ∘ ∂ = 0`; the boundary of a `1`-simplex is its end
  minus its start, computed for the straight path from `0` to `1` in the line, which is not a
  cycle; over a point `∂ : S_1 → S_0` is zero and `∂ : S_2 → S_1` is not.
* The induced maps: `f_* σ = f ∘ σ`, functoriality, `f_*` commutes with `∂`, and the swap of the
  two-point space exchanges the two vertices.
* For `R = ℤ` the pieces are `TopCat.SingularChain`, `TopCat.singularBoundary` and
  `TopCat.pushChain`.
-/

noncomputable section

universe v u

namespace TopCat.ChainsOverSanity

open CategoryTheory Simplicial Opposite

variable (R : Type v) [CommRing R]

section Chains

/-- The singular `q`-simplices of `X` form a basis of `S_q(X; R)`, the module in degree `q` of the
complex of `X`: it is a free module on them. -/
def simplexBasis (X : TopCat.{u}) (q : ℕ) :
    Module.Basis ((toSSet.obj X) _⦋q⦌) R (((singularChainComplexOver R).obj X).X q) :=
  (Finsupp.basisSingleOne : Module.Basis _ R ((toSSet.obj X) _⦋q⦌ →₀ R))

/-- `S_q(X; R)` is free on the singular `q`-simplices: it has a basis indexed by them. -/
theorem nonempty_simplexBasis (X : TopCat.{u}) (q : ℕ) :
    Nonempty (Module.Basis ((toSSet.obj X) _⦋q⦌) R
      (((singularChainComplexOver R).obj X).X q)) :=
  ⟨simplexBasis R X q⟩

/-- The basis vector of a singular simplex `σ` is the chain `1 • σ`. -/
theorem simplexBasis_apply (X : TopCat.{u}) (q : ℕ) (σ : (toSSet.obj X) _⦋q⦌) :
    simplexBasis R X q σ = Finsupp.single σ 1 :=
  congrFun Finsupp.coe_basisSingleOne σ

/-- The coefficient of the chain `c` at the simplex `σ` is its coordinate in the basis. -/
theorem simplexBasis_repr (X : TopCat.{u}) (q : ℕ) (c : (toSSet.obj X) _⦋q⦌ →₀ R)
    (σ : (toSSet.obj X) _⦋q⦌) : (simplexBasis R X q).repr c σ = c σ :=
  rfl

/-- The free module functor used here is Mathlib's `ModuleCat.free` when the ring and the sets
are in the same universe. -/
theorem freeModuleFunctor_eq_free (R : Type u) [CommRing R] :
    freeModuleFunctor.{u, u} R = ModuleCat.free R :=
  rfl

/-- For `R = ℤ` the chains are those of `TopCat.SingularChain`. -/
theorem chains_int (X : TopCat.{u}) (q : ℕ) :
    (((singularChainComplexOver ℤ).obj X).X q : Type u) = X.SingularChain q :=
  rfl

end Chains

section Boundary

/-- The boundary `∂ : S_{q+1}(X; R) → S_q(X; R)` of the complex of `X`, as a linear map between
the modules of finitely supported functions on the singular simplices. -/
def bd (X : TopCat.{u}) (q : ℕ) :
    ((toSSet.obj X) _⦋q + 1⦌ →₀ R) →ₗ[R] ((toSSet.obj X) _⦋q⦌ →₀ R) :=
  (((singularChainComplexOver R).obj X).d (q + 1) q).hom

/-- The boundary of `r • σ` is `∑ (-1)^m r • (σ ∘ f_m)`. -/
theorem bd_single (X : TopCat.{u}) (q : ℕ) (σ : (toSSet.obj X) _⦋q + 1⦌) (r : R) :
    bd R X q (Finsupp.single σ r) =
      ∑ m : Fin (q + 2), Finsupp.single ((toSSet.obj X).δ m σ) ((-1 : R) ^ (m : ℕ) * r) := by
  have h : ((singularChainComplexOver R).obj X).d (q + 1) q =
      AlgebraicTopology.AlternatingFaceMapComplex.objD (toSSet.obj X ⋙ freeModuleFunctor R) q :=
    ChainComplex.of_d (fun n => (toSSet.obj X ⋙ freeModuleFunctor R) _⦋n⦌)
      (AlgebraicTopology.AlternatingFaceMapComplex.objD (toSSet.obj X ⋙ freeModuleFunctor R)) q
  rw [bd, h]
  change (AlgebraicTopology.AlternatingFaceMapComplex.objD
    (toSSet.obj X ⋙ freeModuleFunctor R) q).hom (Finsupp.single σ r) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.hom_zsmul]
  change (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
  simp [Finsupp.smul_single, SimplicialObject.δ]

/-- The boundary of a singular `1`-simplex is its end `σ ∘ f_0` minus its start `σ ∘ f_1`. -/
theorem bd_single_one (X : TopCat.{u}) (σ : (toSSet.obj X) _⦋1⦌) :
    bd R X 0 (Finsupp.single σ 1) =
      Finsupp.single ((toSSet.obj X).δ 0 σ) 1 - Finsupp.single ((toSSet.obj X).δ 1 σ) 1 := by
  rw [bd_single, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- `∂ ∘ ∂ = 0`. -/
theorem bd_comp_bd (X : TopCat.{u}) (q : ℕ) : (bd R X q).comp (bd R X (q + 1)) = 0 :=
  congrArg ModuleCat.Hom.hom
    (((singularChainComplexOver R).obj X).d_comp_d (q + 2) (q + 1) q)

/-- For `R = ℤ` the boundary is `TopCat.singularBoundary`. -/
theorem bd_int (X : TopCat.{u}) (q : ℕ) : bd ℤ X q = X.singularBoundary q := by
  refine Finsupp.lhom_ext fun σ r => ?_
  rw [bd_single]
  simp only [singularBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm r]

end Boundary

section Push

/-- The map `f_* : S_q(X; R) → S_q(Y; R)` of the chain map of `f`, as a linear map between the
modules of finitely supported functions on the singular simplices. -/
def push {X Y : TopCat.{u}} (f : X ⟶ Y) (q : ℕ) :
    ((toSSet.obj X) _⦋q⦌ →₀ R) →ₗ[R] ((toSSet.obj Y) _⦋q⦌ →₀ R) :=
  (((singularChainComplexOver R).map f).f q).hom

/-- `f_*` of `r • σ` is `r • (f ∘ σ)`. -/
theorem push_single {X Y : TopCat.{u}} (f : X ⟶ Y) (q : ℕ) (σ : (toSSet.obj X) _⦋q⦌) (r : R) :
    push R f q (Finsupp.single σ r) = Finsupp.single ((toSSet.map f).app (op ⦋q⦌) σ) r := by
  change Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The identity induces the identity on chains. -/
theorem push_id (X : TopCat.{u}) (q : ℕ) : push R (𝟙 X) q = LinearMap.id := by
  rw [push, CategoryTheory.Functor.map_id]
  rfl

/-- `(ψ ∘ φ)_* = ψ_* ∘ φ_*` on chains. -/
theorem push_comp {X Y Z : TopCat.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : ℕ) :
    push R (φ ≫ ψ) q = (push R ψ q).comp (push R φ q) := by
  rw [push, CategoryTheory.Functor.map_comp]
  rfl

/-- `f_*` commutes with the boundary. -/
theorem bd_comp_push {X Y : TopCat.{u}} (φ : X ⟶ Y) (q : ℕ) :
    (bd R Y q).comp (push R φ (q + 1)) = (push R φ q).comp (bd R X q) :=
  congrArg ModuleCat.Hom.hom (((singularChainComplexOver R).map φ).comm (q + 1) q)

/-- For `R = ℤ` the induced map is `TopCat.pushChain`. -/
theorem push_int {X Y : TopCat.{u}} (f : X ⟶ Y) (q : ℕ) : push ℤ f q = pushChain f q :=
  rfl

end Push

section Point

/-- The one-point space. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- The singular `q`-simplices of the point. -/
abbrev PtSimplex (q : ℕ) : Type u := (toSSet.obj pt.{u}) _⦋q⦌

/-- The singular `q`-simplex of the point. -/
def ptSimplex (q : ℕ) : PtSimplex.{u} q :=
  ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit)⟩

/-- The point has exactly one singular simplex in each dimension. -/
theorem ptSimplex_unique {q : ℕ} (σ : PtSimplex.{u} q) : σ = ptSimplex q := by
  rcases σ with ⟨σ⟩
  congr 1

/-- `S_q(pt; R) ≅ R`: a chain of the point is its coordinate on the one simplex. -/
theorem repr_pt_bijective (q : ℕ) :
    Function.Bijective fun c : ((singularChainComplexOver R).obj pt.{u}).X q =>
      (simplexBasis R pt.{u} q).repr c (ptSimplex q) :=
  letI : Unique (PtSimplex.{u} q) := ⟨⟨ptSimplex q⟩, ptSimplex_unique⟩
  (Finsupp.uniqueLinearEquiv R R (ptSimplex.{u} q)).bijective

/-- The empty space has no nonzero chain. -/
theorem subsingleton_chains_empty (q : ℕ) :
    Subsingleton (((singularChainComplexOver R).obj (TopCat.of PEmpty.{u + 1})).X q) := by
  have : IsEmpty ((toSSet.obj (TopCat.of PEmpty.{u + 1})).obj (op ⟨q⟩)) := by
    constructor
    intro σ
    dsimp [toSSet] at σ
    obtain ⟨p⟩ : Nonempty (SimplexCategory.toTop.{u}.obj (SimplexCategory.mk q)) :=
      inferInstance
    exact (σ.down.hom p).elim
  exact inferInstanceAs (Subsingleton ((toSSet.obj (TopCat.of PEmpty.{u + 1})).obj (op ⟨q⟩) →₀ R))

/-- Over a point `∂ : S_1 → S_0` vanishes: the two faces of the `1`-simplex cancel. -/
theorem bd_pt_zero : bd R pt.{u} 0 = 0 := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [bd_single_one, sub_eq_zero, ptSimplex_unique ((toSSet.obj pt).δ 0 σ),
    ptSimplex_unique ((toSSet.obj pt).δ 1 σ)]

/-- Over a point `∂` sends the `2`-simplex to the `1`-simplex: three faces with signs `+ - +`. -/
theorem bd_pt_single :
    bd R pt.{u} 1 (Finsupp.single (ptSimplex.{u} 2) 1) = Finsupp.single (ptSimplex.{u} 1) 1 := by
  rw [bd_single, Fin.sum_univ_three,
    ptSimplex_unique ((toSSet.obj pt).δ 0 (ptSimplex 2)),
    ptSimplex_unique ((toSSet.obj pt).δ 1 (ptSimplex 2)),
    ptSimplex_unique ((toSSet.obj pt).δ 2 (ptSimplex 2)), ← Finsupp.single_add,
    ← Finsupp.single_add]
  norm_num

/-- Over a nonzero ring, `∂ : S_2(pt) → S_1(pt)` is not zero. -/
theorem bd_pt_one_ne_zero [Nontrivial R] : bd R pt.{u} 1 ≠ 0 := by
  intro h
  have := bd_pt_single.{v, u} R
  rw [h, LinearMap.zero_apply] at this
  exact one_ne_zero (Finsupp.single_eq_zero.mp this.symm)

/-- Every singular simplex is sent to the one simplex of the point by the map to the point. -/
theorem push_toPt_single (X : TopCat.{u}) (q : ℕ) (σ : (toSSet.obj X) _⦋q⦌) :
    push R (TopCat.ofHom (ContinuousMap.const X PUnit.unit) : X ⟶ pt.{u}) q
        (Finsupp.single σ 1) =
      Finsupp.single (ptSimplex.{u} q) 1 := by
  rw [push_single, ptSimplex_unique ((toSSet.map _).app _ σ)]

end Point

section Line

/-- The real line. -/
abbrev line : TopCat.{0} := TopCat.of ℝ

/-- The singular `0`-simplex of the line at the point `a`. -/
def point (a : ℝ) : (toSSet.obj line) _⦋0⦌ :=
  ⟨TopCat.ofHom (ContinuousMap.const _ a)⟩

/-- The singular `1`-simplex `(t_0, t_1) ↦ t_1` of the line: the straight path from `0` to `1`. -/
def unitPath : (toSSet.obj line) _⦋1⦌ :=
  ⟨TopCat.ofHom ⟨fun t : ULift (stdSimplex ℝ (Fin 2)) => t.down.1 1,
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_uliftDown)⟩⟩

theorem point_injective : Function.Injective point := by
  intro a b h
  exact congrArg (fun σ : (toSSet.obj line) _⦋0⦌ => σ.down.hom ⟨stdSimplex.vertex 0⟩) h

/-- The faces of the path: `σ ∘ f_0` is its end `1` and `σ ∘ f_1` its start `0`, as `f_0` puts a
zero in position `0` and `f_1` in position `1`. -/
theorem δ_unitPath (i : Fin 2) :
    (toSSet.obj line).δ i unitPath = point (if i = 0 then 1 else 0) := by
  refine ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun x => ?_))
  have hx : x = ⟨(stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1))⟩ :=
    Subsingleton.elim (α := ULift (stdSimplex ℝ (Fin 1))) _ _
  subst hx
  change (stdSimplex.map (SimplexCategory.δ i).toOrderHom
    (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1))).1 1 = _
  rw [stdSimplex.map_vertex]
  have h0 : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = 1 := by decide
  have h1 : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = 0 := by decide
  fin_cases i
  · change (Pi.single (Fin.succAbove (0 : Fin 2) (0 : Fin 1)) 1 : Fin 2 → ℝ) 1 = 1
    rw [h0, Pi.single_eq_same]
  · change (Pi.single (Fin.succAbove (1 : Fin 2) (0 : Fin 1)) 1 : Fin 2 → ℝ) 1 = 0
    rw [h1, Pi.single_eq_of_ne (by decide)]

/-- The boundary of the straight path from `0` to `1` is its end minus its start. -/
theorem bd_unitPath :
    bd R line 0 (Finsupp.single unitPath 1) =
      Finsupp.single (point 1) 1 - Finsupp.single (point 0) 1 := by
  rw [bd_single_one, δ_unitPath, δ_unitPath]
  simp

/-- The path is not a cycle over a nonzero ring: its two ends are different simplices. -/
theorem bd_unitPath_ne_zero [Nontrivial R] : bd R line 0 (Finsupp.single unitPath 1) ≠ 0 := by
  rw [bd_unitPath]
  intro h
  have h1 := DFunLike.congr_fun h (point 1)
  have hne : point 0 ≠ point 1 := fun h => zero_ne_one (point_injective h)
  simp [hne] at h1

end Line

section TwoPoints

/-- The vertex of the two-point space at `b`. -/
def vertex (b : Bool) : (toSSet.obj (TopCat.of Bool)) _⦋0⦌ :=
  ⟨TopCat.ofHom (ContinuousMap.const _ b)⟩

theorem vertex_injective : Function.Injective vertex := by
  intro a b h
  obtain ⟨p⟩ : Nonempty (SimplexCategory.toTop.{0}.obj ⦋0⦌) := inferInstance
  exact congrArg (fun σ : (toSSet.obj (TopCat.of Bool)) _⦋0⦌ => σ.down.hom p) h

/-- The swap of the two-point space. -/
def swap : TopCat.of Bool ⟶ TopCat.of Bool :=
  TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩

/-- The swap sends the vertex at `true` to the vertex at `false`: `f_* σ = f ∘ σ`. -/
theorem push_swap_vertex (r : R) :
    push R swap 0 (Finsupp.single (vertex true) r) = Finsupp.single (vertex false) r := by
  rw [push_single]
  rfl

/-- A chain has independent coefficients on distinct simplices: `2 • [true] + 3 • [false]` over
`ℤ` has coefficient `2` at `true` and `3` at `false`, and its image under the swap has them
exchanged. -/
theorem push_swap_apply :
    push ℤ swap 0 (Finsupp.single (vertex true) 2 + Finsupp.single (vertex false) 3)
      (vertex true) = 3 ∧
    push ℤ swap 0 (Finsupp.single (vertex true) 2 + Finsupp.single (vertex false) 3)
      (vertex false) = 2 := by
  have h : push ℤ swap 0 (Finsupp.single (vertex false) 3) = Finsupp.single (vertex true) 3 := by
    rw [push_single]
    rfl
  have hne : vertex true ≠ vertex false := fun h => Bool.noConfusion (vertex_injective h)
  rw [map_add, push_swap_vertex, h]
  simp [hne, hne.symm]

end TwoPoints

end TopCat.ChainsOverSanity

end
