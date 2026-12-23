import Canon.Lemmas.AlgebraicTopology.KanRealization.Product
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CellPoints
import Mathlib.Topology.Constructions

/-!
# Families of cubes in a realisation

The realisation of the product of a simplicial set `K` with `j` intervals is the product of the
realisation of `K` with the cube of dimension `j`. So a simplicial map out of such a product gives
a family of cubes in the realisation of its target, parametrised by the realisation of `K`.

## Main definitions

* `CobordismGeneral.cubeOver K j`: the product of `K` with `j` intervals, with its projections
  `cubeBase` and `cubeCoord`.
* `CobordismGeneral.cubeHomeomorph K j`: the product decomposition of its realisation.
* `CobordismGeneral.cubeMap φ`: the family of cubes of a simplicial map `φ` out of the product.

## Main results

* `CobordismGeneral.cubeMap_vertex`: the corners of the cubes of a vertex of `K`.
* `CobordismGeneral.cubeMap_eq_of_facet`: a facet on which `φ` is constant goes to one point.
* `CobordismGeneral.cubeMap_mem_range_of_facet`: a facet on which `φ` factors through a map goes
  into the image of its realisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open SSet (simplexMap simplexMap_map toTopVertex toTop_map_simplexMap exists_simplexMap_eq
  prodHomeomorph prodCoords_simplexMap yonedaEquiv)

noncomputable section

namespace CobordismGeneral

variable {K D : SSet.{u}}

/-- The product of a simplicial set with `j` intervals. -/
def cubeOver (K : SSet.{u}) : ℕ → SSet.{u}
  | 0 => K
  | j + 1 => cubeOver K j ⊗ (SSet.stdSimplex.obj (SimplexCategory.mk 1))

/-- The projection of the product with intervals to its first factor. -/
def cubeBase (K : SSet.{u}) : ∀ j, cubeOver K j ⟶ K
  | 0 => 𝟙 K
  | j + 1 => fst (cubeOver K j) (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≫ cubeBase K j

/-- The projections of the product with intervals to the intervals. -/
def cubeCoord (K : SSet.{u}) :
    ∀ j, Fin j → (cubeOver K j ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1))
  | 0 => fun i => i.elim0
  | j + 1 => Fin.snoc
      (fun i => fst (cubeOver K j) (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≫ cubeCoord K j i)
      (snd (cubeOver K j) (SSet.stdSimplex.obj (SimplexCategory.mk 1)))

/-- A tuple with one more entry is a tuple and that entry. -/
def snocHomeomorph (T : Type*) [TopologicalSpace T] (j : ℕ) :
    (Fin j → T) × T ≃ₜ (Fin (j + 1) → T) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last j))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => T) p.2 p.1)
    (Fin.snoc_last (α := fun _ => T) p.2 p.1)
  right_inv f := Fin.snoc_init_self f
  continuous_toFun := continuous_pi fun i => by
    induction i using Fin.lastCases with
    | last => simpa using continuous_snd
    | cast i =>
      simpa only [Fin.snoc_castSucc] using (continuous_apply i).comp' continuous_fst
  continuous_invFun :=
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply _)

/-- The realisation of the product with `j` intervals is the product of the realisation with the
cube of dimension `j`. -/
def cubeHomeomorph (K : SSet.{u}) : ∀ j, SSet.toTop.obj (cubeOver K j) ≃ₜ
    SSet.toTop.obj K × (Fin j → _root_.stdSimplex ℝ (Fin 2))
  | 0 => (Homeomorph.prodUnique (SSet.toTop.obj K)
      (Fin 0 → _root_.stdSimplex ℝ (Fin 2))).symm
  | j + 1 => ((prodHomeomorph (cubeOver K j) 1).trans
      ((cubeHomeomorph K j).prodCongr
        (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk 1)))).trans
      ((Homeomorph.prodAssoc _ _ _).trans
        ((Homeomorph.refl _).prodCongr (snocHomeomorph _ j)))

end CobordismGeneral

open scoped Simplicial

namespace CobordismGeneral

variable {K D : SSet.{u}}

/-- The last coordinate is the last projection. -/
theorem cubeCoord_last (K : SSet.{u}) (j : ℕ) :
    cubeCoord K (j + 1) (Fin.last j) = snd (cubeOver K j) Δ[1] :=
  Fin.snoc_last (α := fun _ => cubeOver K (j + 1) ⟶ Δ[1]) _ _

/-- The earlier coordinates are those of the smaller product. -/
theorem cubeCoord_castSucc (K : SSet.{u}) (j : ℕ) (i : Fin j) :
    cubeCoord K (j + 1) i.castSucc = fst (cubeOver K j) Δ[1] ≫ cubeCoord K j i :=
  Fin.snoc_castSucc (α := fun _ => cubeOver K (j + 1) ⟶ Δ[1]) _ _ _

/-- A simplex of the product with intervals with given components. -/
theorem exists_cubeOver_simplex {m : ℕ} (k : K _⦋m⦌) :
    ∀ j (θ : Fin j → (Δ[1] : SSet.{u}) _⦋m⦌), ∃ z : (cubeOver K j) _⦋m⦌,
      (cubeBase K j).app _ z = k ∧ ∀ i, (cubeCoord K j i).app _ z = θ i := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨k, rfl, fun i => i.elim0⟩
  | succ j ih =>
    intro θ
    obtain ⟨z, hz, hθ⟩ := ih fun i => θ i.castSucc
    refine ⟨(z, θ (Fin.last j)), hz, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [cubeCoord_last]
      rfl
    | cast i =>
      rw [cubeCoord_castSucc]
      exact hθ i

/-- The coordinates of a point of a simplex of the product with intervals. -/
theorem cubeHomeomorph_simplexMap : ∀ (j : ℕ) {m : ℕ} (z : (cubeOver K j) _⦋m⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))),
    cubeHomeomorph K j (simplexMap z t) = (simplexMap ((cubeBase K j).app _ z) t,
      fun i => _root_.stdSimplex.map (SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z)) t) := by
  intro j
  induction j with
  | zero => exact fun z t => Prod.ext rfl (funext fun i => i.elim0)
  | succ j ih =>
    intro m z t
    have h : prodHomeomorph (cubeOver K j) 1 (simplexMap z t) =
        (simplexMap z.1 t, (SimplexCategory.toTopHomeo.{u} ⦋1⦌).symm
          (_root_.stdSimplex.map (SSet.stdSimplex.objEquiv z.2) t)) :=
      congrArg (fun q : SSet.toTop.obj (cubeOver K j) × _root_.stdSimplex ℝ (Fin 2) =>
        (q.1, (SimplexCategory.toTopHomeo.{u} ⦋1⦌).symm q.2))
        (prodCoords_simplexMap (X := cubeOver K j) z t)
    refine (congrArg (fun q : SSet.toTop.obj (cubeOver K j) × SSet.toTop.obj (Δ[1] : SSet.{u}) =>
      ((cubeHomeomorph K j q.1).1,
        (Fin.snoc (cubeHomeomorph K j q.1).2 (SimplexCategory.toTopHomeo.{u} ⦋1⦌ q.2) :
          Fin (j + 1) → _root_.stdSimplex ℝ (Fin 2)))) h).trans ?_
    simp only [ih, Homeomorph.apply_symm_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      dsimp only
      rw [Fin.snoc_last, cubeCoord_last]
      rfl
    | cast i =>
      dsimp only
      rw [Fin.snoc_castSucc, cubeCoord_castSucc]
      rfl

/-- The family of cubes of a simplicial map out of the product with intervals. -/
def cubeMap {j : ℕ} (φ : cubeOver K j ⟶ D) :
    C(SSet.toTop.obj K × (Fin j → _root_.stdSimplex ℝ (Fin 2)), SSet.toTop.obj D) :=
  ⟨fun p => SSet.toTop.map φ ((cubeHomeomorph K j).symm p),
    (SSet.toTop.map φ).hom.continuous.comp (cubeHomeomorph K j).symm.continuous⟩

/-- The family of cubes on the point of a simplex of the product. -/
theorem cubeMap_simplexMap {j m : ℕ} (φ : cubeOver K j ⟶ D) (z : (cubeOver K j) _⦋m⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    cubeMap φ (cubeHomeomorph K j (simplexMap z t)) = simplexMap (φ.app _ z) t :=
  (congrArg (SSet.toTop.map φ) ((cubeHomeomorph K j).symm_apply_apply _)).trans
    (toTop_map_simplexMap φ z t)

/-- The point of a vertex, as the value of its characteristic map. -/
theorem toTopVertex_eq_simplexMap (x : D _⦋0⦌) : D.toTopVertex x = simplexMap x default :=
  congrArg (SSet.toTop.map (yonedaEquiv.symm x))
    ((SimplexCategory.toTopHomeo.{u} ⦋0⦌).injective (Subsingleton.elim _ _))

/-- The corners of the cube over a vertex `k`: at the corner with coordinates `v` the value is
the point of the image of the vertex with components `k` and `v`. -/
theorem cubeMap_vertex {j : ℕ} (φ : cubeOver K j ⟶ D) (k : K _⦋0⦌) (v : Fin j → Fin 2)
    (x : D _⦋0⦌) (h : ∀ z, (cubeBase K j).app _ z = k →
      (∀ i, (cubeCoord K j i).app _ z = SSet.stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ (v i))) →
        φ.app _ z = x) :
    cubeMap φ (K.toTopVertex k, fun i => _root_.stdSimplex.vertex (v i)) = D.toTopVertex x := by
  obtain ⟨z, hk, hv⟩ := exists_cubeOver_simplex k j
    fun i => SSet.stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ (v i))
  rw [toTopVertex_eq_simplexMap x, ← h z hk hv, ← cubeMap_simplexMap φ z default,
    cubeHomeomorph_simplexMap, hk, toTopVertex_eq_simplexMap]
  refine congrArg (cubeMap φ) (Prod.ext rfl (funext fun i => ?_))
  dsimp only
  rw [hv i, Equiv.apply_symm_apply,
    Subsingleton.elim (default : _root_.stdSimplex ℝ (Fin 1)) (_root_.stdSimplex.vertex 0)]
  exact (_root_.stdSimplex.map_vertex (⦋0⦌.const ⦋1⦌ (v i)).toOrderHom (0 : Fin 1)).symm

/-- A point of a facet of the cube comes from a simplex of the product whose component in that
direction is constant. -/
theorem exists_simplex_of_facet {j : ℕ} (φ : cubeOver K j ⟶ D) (i : Fin j) (ε : Fin 2)
    (p : SSet.toTop.obj K) (y : Fin j → _root_.stdSimplex ℝ (Fin 2))
    (hy : y i = _root_.stdSimplex.vertex ε) :
    ∃ (k : ℕ) (z : (cubeOver K j) _⦋k⦌) (w : _root_.stdSimplex ℝ (Fin (k + 1))),
      SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z) = ⦋k⦌.const ⦋1⦌ ε ∧
        cubeMap φ (p, y) = simplexMap (φ.app _ z) w := by
  obtain ⟨m, z, t, hzt⟩ := exists_simplexMap_eq ((cubeHomeomorph K j).symm (p, y))
  obtain ⟨k, δ, w, -, hw, hwt⟩ := exists_mono_interior (n := ⦋m⦌) t
  let z' : (cubeOver K j) _⦋k⦌ := (cubeOver K j).map δ.op z
  have hpy : cubeHomeomorph K j (simplexMap z' w) = (p, y) := by
    have : simplexMap z' w = simplexMap z t := (simplexMap_map δ z w).trans (congrArg _ hwt)
    rw [this, hzt, Homeomorph.apply_symm_apply]
  have hθ : SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z') = ⦋k⦌.const ⦋1⦌ ε := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    have hi := congrFun (congrArg Prod.snd (cubeHomeomorph_simplexMap j z' w)) i
    rw [hpy] at hi
    dsimp only at hi
    rw [hy] at hi
    by_contra hne
    have hpos := (pos_map_iff (SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z')) w
      (SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z') a)).2 ⟨a, rfl, hw a⟩
    rw [← hi] at hpos
    rw [_root_.stdSimplex.vertex_coe, Pi.single_eq_of_ne] at hpos
    · exact lt_irrefl 0 hpos
    · exact hne
  exact ⟨k, z', w, hθ, by rw [← hpy, cubeMap_simplexMap]⟩

/-- When a simplicial map sends every simplex whose `i`-th component is constant at `ε` to the
degenerate simplex on the vertex `x`, all cubes send their facet at `ε` in the direction `i` to
the point of `x`. -/
theorem cubeMap_eq_of_facet {j : ℕ} (φ : cubeOver K j ⟶ D) (x : D _⦋0⦌) (i : Fin j) (ε : Fin 2)
    (h : ∀ (m : ℕ) (z : (cubeOver K j) _⦋m⦌),
      SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z) = ⦋m⦌.const ⦋1⦌ ε →
        φ.app _ z = D.map (⦋m⦌.const ⦋0⦌ 0).op x)
    (p : SSet.toTop.obj K) (y : Fin j → _root_.stdSimplex ℝ (Fin 2))
    (hy : y i = _root_.stdSimplex.vertex ε) :
    cubeMap φ (p, y) = D.toTopVertex x := by
  obtain ⟨k, z, w, hz, hw⟩ := exists_simplex_of_facet φ i ε p y hy
  rw [hw, h k z hz, simplexMap_map, toTopVertex_eq_simplexMap]
  exact congrArg _ (Subsingleton.elim _ _)

/-- When a simplicial map sends every simplex whose `i`-th component is constant at `ε` into the
image of another one, all cubes send their facet at `ε` in the direction `i` into the image of
its realisation. -/
theorem cubeMap_mem_range_of_facet {E : SSet.{u}} {j : ℕ} (φ : cubeOver K j ⟶ D) (ι : E ⟶ D)
    (i : Fin j) (ε : Fin 2)
    (h : ∀ (m : ℕ) (z : (cubeOver K j) _⦋m⦌),
      SSet.stdSimplex.objEquiv ((cubeCoord K j i).app _ z) = ⦋m⦌.const ⦋1⦌ ε →
        ∃ e, ι.app _ e = φ.app _ z)
    (p : SSet.toTop.obj K) (y : Fin j → _root_.stdSimplex ℝ (Fin 2))
    (hy : y i = _root_.stdSimplex.vertex ε) :
    cubeMap φ (p, y) ∈ Set.range (SSet.toTop.map ι) := by
  obtain ⟨k, z, w, hz, hw⟩ := exists_simplex_of_facet φ i ε p y hy
  obtain ⟨e, he⟩ := h k z hz
  exact ⟨simplexMap e w, by rw [hw, toTop_map_simplexMap, he]⟩

end CobordismGeneral
