import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.LinearAction
import Canon.HigherCat.Core
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.LinearAction
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for the general linear group acting on framed bordisms and framed field theories

* The map from the simplicial group of `O(n)` to that of `GL(n, ℝ)` keeps the matrices of a
  simplex; it is injective, it preserves products, units and inverses, and its image consists
  of the simplices all of whose matrices are orthogonal, so that the scalar matrix `2` is not
  in the image in positive dimension, while for `n = 0` the map is bijective. On the linear
  maps of `ℝ^n` it is Mathlib's embedding of the unitary group.
* The action of the simplicial group of `GL(n, ℝ)` on tuples of framed bordisms is computed on
  graphs: the bordisms are kept and every value of a framing is multiplied by the matrix at the
  parameter. On the point a matrix `g` gives the unit cube whose framing is `g`; different
  matrices give different objects; the scalar matrix `2` gives the cube with the doubled
  framing, and the shear of the plane the square whose framing sends the second basis vector
  to the sum of the two. A path of invertible matrices moves the point along an edge of the
  space of objects. On the simplices of orthogonal matrices the action is the action of the
  orthogonal group, and it commutes with the maps of finite pointed sets and with the
  simplicial operators.
* The action on framed field theories, restricted along the inclusion of the orthogonal group,
  is the action of the orthogonal group. The translate of a framed field theory by an
  invertible matrix `g` takes at the point the value at the point with its framing changed by
  `g⁻¹`; on the identity field theory this is the unit cube with framing `g⁻¹`, so that every
  matrix other than the unit matrix moves the identity field theory, and the scalar matrix `2`
  sends it to a field theory with the halved framing at the point. A field theory that does
  not depend on the framings is fixed. The value of a translate at a cell of any multi-index is
  the value at the cell with its framings changed by the inverse; different matrices translate
  the identity field theory differently; translation commutes with composition with a map of
  targets; a path of matrices joins the translates by its ends with an edge, so that a positive
  rescaling of the framings keeps every field theory up to equivalence.
-/

namespace HigherBord

namespace LinearActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle

open HigherCat

/-- The vertex of the simplicial group of the general linear group at a matrix. -/
def vertexAt {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)) _⦋0⦌ :=
  ContinuousMap.const (ExtSimplex 0) g

/-- The scalar matrix `2`, an invertible matrix that is not orthogonal in positive
dimension. -/
noncomputable def two (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 (2 : ℝ) two_ne_zero)

/-- The entries of the scalar matrix `2`. -/
theorem two_apply (n : ℕ) (i j : Fin n) :
    (two n : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 2 else 0 := by
  simp [two, Matrix.diagonal_apply]

/-- In positive dimension the scalar matrix `2` is not the unit matrix. -/
theorem two_ne_one {n : ℕ} (hn : 1 ≤ n) : two n ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ =>
    (g : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) h
  simp only [two_apply, if_true, Units.val_one, Matrix.one_apply_eq] at h1
  norm_num at h1

/-! ### The map from the orthogonal to the general linear group -/

/-- A simplex of orthogonal matrices goes to the simplex of the same matrices. -/
theorem orthogonalToGL_app_apply (n : ℕ) (L : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (s : ExtSimplex L.unop.len) :
    ((show C(ExtSimplex L.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ) from
      (orthogonalToGL n).app L γ) s : Matrix (Fin n) (Fin n) ℝ) = (γ s : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- The map is injective on the simplices of every dimension. -/
theorem orthogonalToGL_app_injective (n : ℕ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((orthogonalToGL n).app L) := by
  intro γ γ' h
  refine ContinuousMap.ext fun s => Subtype.ext ?_
  exact congrArg (fun δ : C(ExtSimplex L.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ) =>
    (δ s : Matrix (Fin n) (Fin n) ℝ)) h

/-- The image of the map consists of the simplices of invertible matrices all of whose matrices
are orthogonal. -/
theorem mem_range_orthogonalToGL_iff (n : ℕ) (L : SimplexCategoryᵒᵖ)
    (δ : C(ExtSimplex L.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    δ ∈ Set.range ((orthogonalToGL n).app L) ↔
      ∀ s, (δ s : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  constructor
  · rintro ⟨γ, rfl⟩ s
    exact ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) from γ) s).2
  · intro h
    refine ⟨⟨fun s => ⟨(δ s : Matrix (Fin n) (Fin n) ℝ), h s⟩,
      Continuous.subtype_mk (Units.continuous_val.comp δ.continuous) _⟩, ?_⟩
    exact ContinuousMap.ext fun s => Units.ext rfl

/-- In positive dimension the map is not surjective: the vertex at the scalar matrix `2` is not
in its image. -/
theorem two_notMem_range_orthogonalToGL {n : ℕ} (hn : 1 ≤ n) :
    vertexAt (two n) ∉ Set.range ((orthogonalToGL n).app (op ⦋0⦌)) := by
  intro h
  have h1 := (mem_range_orthogonalToGL_iff n (op ⦋0⦌) (vertexAt (two n))).1 h
    (ExtSimplex.vertex 0)
  have h2 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 h1) ⟨0, hn⟩)
    ⟨0, hn⟩
  change ((two n : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.transpose (two n : Matrix (Fin n) (Fin n) ℝ)) ⟨0, hn⟩ ⟨0, hn⟩ =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩ at h2
  simp [Matrix.mul_apply, two_apply] at h2
  norm_num at h2

/-- In dimension zero both groups are trivial and the map is bijective. -/
theorem orthogonalToGL_zero_bijective (L : SimplexCategoryᵒᵖ) :
    Function.Bijective ((orthogonalToGL 0).app L) := by
  refine ⟨orthogonalToGL_app_injective 0 L, fun δ => ?_⟩
  refine (mem_range_orthogonalToGL_iff 0 L δ).2 fun s => ?_
  rw [Matrix.mem_orthogonalGroup_iff]
  exact Subsingleton.elim _ _

/-- The map preserves the products of simplices. -/
theorem orthogonalToGL_mulApp (n : ℕ) (L : SimplexCategoryᵒᵖ)
    (γ γ' : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    (orthogonalToGL n).app L (mulApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) γ γ') =
      mulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        ((orthogonalToGL n).app L γ) ((orthogonalToGL n).app L γ') :=
  ContinuousMap.ext fun s => map_mul (orthogonalToGLHom n) (γ s) (γ' s)

/-- The map preserves the unit simplices. -/
theorem orthogonalToGL_oneApp (n : ℕ) (L : SimplexCategoryᵒᵖ) :
    (orthogonalToGL n).app L (oneApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) L) =
      oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        L :=
  ContinuousMap.ext fun _ => map_one (orthogonalToGLHom n)

/-- The map preserves the inverses of simplices. -/
theorem orthogonalToGL_invApp (n : ℕ) (L : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    (orthogonalToGL n).app L (invApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) γ) =
      invApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        ((orthogonalToGL n).app L γ) :=
  HigherBord.orthogonalToGL_invApp n γ

/-- On the linear maps of `ℝ^n` the inclusion of the orthogonal group is Mathlib's embedding of
the unitary group into the general linear group of the module. -/
theorem toLin_orthogonalToGLHom (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.GeneralLinearGroup.toLin (orthogonalToGLHom n g) = Matrix.UnitaryGroup.toGL g :=
  Units.ext (LinearMap.ext fun _ => rfl)

/-! ### The action on framed bordisms -/

/-- Forgetting the action gives back the `Γ`-object of framed bordisms. -/
theorem glMod_comp_forget (n d : ℕ) :
    PBordFrGamma.glMod n d ⋙ (Functor.whiskeringRight _ _ _).obj
        (Mod.forget (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.GeneralLinearGroup (Fin n) ℝ))) =
      PBordFrGamma n d :=
  rfl

/-- The module structures of the values are the instances through which the action is used. -/
theorem glMod_obj_mod (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (((PBordFrGamma.glMod n d).obj m).obj K).mod = PBordFrGamma.glModObj n d m K :=
  rfl

/-- A simplex `γ` of the simplicial group acts on a simplex of tuples of framed bordisms entry by
entry and point by point: the graph of the framing of each entry is moved by multiplying the
value of the framing at a point over the parameter `s` with the matrix `γ s`. -/
theorem mem_smul_graph (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d L.unop.len) :
    z ∈ ((((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 β ↔
      ∃ z' ∈ p.1.2 β, z.1 = z'.1 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2
          (((show C(ExtSimplex L.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ) from γ)
            z'.1.1.2.2 : Matrix (Fin n) (Fin n) ℝ).mulVec (WithLp.ofLp z'.2.snd))⟩ := by
  constructor
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z', hz', rfl, rfl⟩
  · rintro ⟨z', hz', h1, h2⟩
    exact ⟨z', hz', Prod.ext h1.symm h2.symm⟩

/-- The vertex at an invertible matrix `g` sends the point to the unit cube whose framing is
`g`: over each point of the open unit cube every vector `w` of `ℝ^n` is a tangent vector, and
the framing sends it to the product of `g` with `w`. -/
theorem mem_smul_point_graph (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ ((((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt g, PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit,
          WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec z.1.2.2)⟩ :=
  PBordFrGamma.mem_reframe_point_graph n g z

/-- The scalar matrix `2` sends the point to the unit cube with the doubled framing: over the
centre of the cube a tangent vector `w` is sent to `2 w`. -/
theorem two_smul_point (n : ℕ) (w : Fin n → ℝ) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)),
        ⟨PUnit.unit, WithLp.toLp 2 (fun i => 2 * w i)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          n 0) ∈
      ((((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
          (op ⦋0⦌) (vertexAt (two n), PBordFrGamma.point n)).1.2 0 := by
  rw [mem_smul_point_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (fun i => 2 * w i) = (two n : Matrix (Fin n) (Fin n) ℝ).mulVec w := by
    funext i
    simp [Matrix.mulVec, dotProduct, two_apply]
  rw [← h]

/-- The shear of the plane sends the point to the unit square whose framing sends the second
vector of the standard basis to the sum of the two: over the centre of the square the tangent
vector `(0, 1)` is sent to `(1, 1)`. -/
theorem shear_smul_point :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single 1 1)),
        ⟨PUnit.unit, WithLp.toLp 2 (fun _ => 1)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          2 0) ∈
      ((((PBordFrGamma.glMod 2 2).obj (1 : ℕ)).obj (op (zeroIndex 2))).mod.smul.app
          (op ⦋0⦌) (vertexAt (Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)),
            PBordFrGamma.point 2)).1.2 0 := by
  rw [mem_smul_point_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (fun _ => 1 : Fin 2 → ℝ) =
      ((Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).mulVec (Pi.single 1 1) := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← h]

/-- The general linear group acts freely on the orbit of the point: two invertible matrices
that send the point to the same object are equal. -/
theorem smul_point_injective (n : ℕ) (g h : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hgh : (((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt g, PBordFrGamma.point n) =
      (((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt h, PBordFrGamma.point n)) : g = h :=
  PBordFrGamma.reframe_point_injective n hgh

/-- The scalar matrix `2`, which is not orthogonal, sends the point to another object in
positive dimension. -/
theorem two_smul_point_ne (n : ℕ) (hn : 1 ≤ n) :
    (((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt (two n), PBordFrGamma.point n) ≠ PBordFrGamma.point n :=
  PBordFrGamma.reframe_point_ne n (two_ne_one hn)

/-- On the simplices of orthogonal matrices the action is the action of the orthogonal group
on the framed bordisms, which rotates the framings. -/
theorem smul_orthogonalToGL (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L ((orthogonalToGL n).app L γ, p) =
      (((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p) :=
  rfl

/-- The action is compatible with the maps of finite pointed sets: taking unions of entries
commutes with changing the framings, so that the general linear group acts on the symmetric
monoidal structure of the framed bordisms. -/
theorem map_smul (n d : ℕ) {m m' : SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.glMod n d).map f).app K).hom.app L
        ((((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordFrGamma.glMod n d).obj m').obj K).mod.smul.app L
        (γ, (((PBordFrGamma.glMod n d).map f).app K).hom.app L p) :=
  StableStrTuple.reframe_gamma γ f.hom.toFun p

/-- The action is compatible with the simplicial operators in the directions of the bordisms:
restricting to a box of selected intervals commutes with changing the framings. -/
theorem obj_map_smul (n d : ℕ) (m : SegalGamma) {K K' : (Fin d → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.glMod n d).obj m).map g).hom.app L
        ((((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordFrGamma.glMod n d).obj m).obj K').mod.smul.app L
        (γ, (((PBordFrGamma.glMod n d).obj m).map g).hom.app L p) :=
  StableStrTuple.reframe_reindex γ (fun i => (g.unop i).toOrderHom) p

/-- The action changes the framings only: a simplex of tuples of framed bordisms and its image
under a simplex of the simplicial group have the same underlying bordisms. -/
theorem forget_smul (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d).app m).app K).app L
        ((((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d).app m).app K).app L p :=
  StableStrTuple.forget_reframe _ p

/-- A path of invertible matrices moves the point along an edge of the space of objects: the
path acts on the degenerate edge at the point, and the two ends of the edge so obtained are the
images of the point under the matrices at the two ends of the path. Matrices in one path
component of the general linear group therefore send the point to objects in one path
component. -/
theorem exists_edge_smul_point (n : ℕ)
    (γ : C(ExtSimplex 1, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    ∃ e : (NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))) _⦋1⦌,
      (NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 1 e =
          (((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
            (op ⦋0⦌) (vertexAt (γ (ExtSimplex.vertex 0)), PBordFrGamma.point n) ∧
        (NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 0 e =
          (((PBordFrGamma.glMod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app
            (op ⦋0⦌) (vertexAt (γ (ExtSimplex.vertex 1)), PBordFrGamma.point n) := by
  have hface : ∀ i : Fin 2,
      γ.comp ⟨ExtSimplex.map (SimplexCategory.δ i).toOrderHom,
          ExtSimplex.continuous_map (SimplexCategory.δ i).toOrderHom⟩ =
        ContinuousMap.const (ExtSimplex 0) (γ (ExtSimplex.vertex (Fin.succAbove i 0))) := by
    intro i
    ext1 s
    show γ (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s) = _
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    rfl
  have hpoint : ∀ (i : Fin 2) (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 0) 0),
      StableStrTuple.spatial (SimplexCategory.δ i).toOrderHom
          (StableStrTuple.spatial (SimplexCategory.σ (0 : Fin 1)).toOrderHom p) = p := by
    intro i p
    rw [← StableStrTuple.spatial_comp]
    have hid : (SimplexCategory.σ (0 : Fin 1)).toOrderHom ∘ (SimplexCategory.δ i).toOrderHom
        = id := by
      funext j
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hid]
    exact StableStrTuple.spatial_id _
  let p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 0) 0 :=
    PBordFrGamma.point n
  let e : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 0) 1 :=
    StableStrTuple.reframe γ (StableStrTuple.spatial (SimplexCategory.σ (0 : Fin 1)).toOrderHom p)
  refine ⟨e, ?_, ?_⟩
  · refine (StableStrTuple.reframe_spatial γ (SimplexCategory.δ (1 : Fin 2)).toOrderHom _).trans ?_
    rw [hpoint 1 p, hface 1]
    rfl
  · refine (StableStrTuple.reframe_spatial γ (SimplexCategory.δ (0 : Fin 2)).toOrderHom _).trans ?_
    rw [hpoint 0 p, hface 0]
    rfl

/-! ### The action on framed field theories -/

/-- The action on the space of framed field theories is the action that a simplicial group
acting on a source induces on the symmetric monoidal functors out of it, for the general
linear group acting on the framed bordisms. -/
theorem glSymmMonoidalFunModObj_eq (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordFrGamma.glSymmMonoidalFunModObj n C =
      symmMonoidalFun.modObj.instCore
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (PBordFrGamma n n) C :=
  rfl

/-- Restricted along the inclusion of the orthogonal group, the action of the general linear
group on the space of framed field theories is the action of the orthogonal group. -/
theorem scalarRestriction_orthogonalToGL (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Mod.scalarRestriction (orthogonalToGL n) (symmMonoidalFun (PBordFrGamma n n) C).core =
      PBordFrGamma.symmMonoidalFunModObj n C :=
  PBordFrGamma.scalarRestriction_orthogonalToGL n C

/-- A simplex of orthogonal matrices, regarded as a simplex of invertible matrices, acts on a
simplex of framed field theories as the simplex of orthogonal matrices does. -/
theorem smulApp_orthogonalToGL (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (Δ : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj Δ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C).core ((orthogonalToGL n).app Δ γ) Z =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C).core γ Z :=
  congrArg (fun φ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) (symmMonoidalFun (PBordFrGamma n n) C).core =>
    φ.smul.app Δ (γ, Z)) (PBordFrGamma.scalarRestriction_orthogonalToGL n C)

/-- The translate of a framed field theory `Z` by an invertible matrix `g` takes at the point
the value of `Z` at the point with its framing changed by `g⁻¹`. -/
theorem evalObj_point_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (symmMonoidalFun.evalObj C (PBordFrGamma.point n)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core (ContinuousMap.const _ g) Z) =
      (symmMonoidalFun.evalObj C
        (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ g) (PBordFrGamma.point n) Δ Z

/-- The translate of the identity field theory by an invertible matrix `g` takes at the point
the value the point with its framing changed by `g⁻¹`, the unit cube whose framing is `g⁻¹`. -/
theorem evalObj_point_smul_id (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (symmMonoidalFun.evalObj (PBordFrGamma n n) (PBordFrGamma.point n)).app (op ⦋0⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
          (ContinuousMap.const _ g) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))) =
      StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹) (PBordFrGamma.point n) := by
  refine (symmMonoidalFun.evalObj_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) (PBordFrGamma n n) (ContinuousMap.const _ g) (PBordFrGamma.point n)
    (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).trans ?_
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The translate of the identity field theory by the scalar matrix `2` takes at the point the
value the unit cube with the halved framing: over the centre of the cube a tangent vector `w`
is sent to `w / 2`. The matrix acts on field theories through its inverse on framings. -/
theorem two_smul_id_point (n : ℕ) (w : Fin n → ℝ) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)),
        ⟨PUnit.unit, WithLp.toLp 2 (fun i => w i / 2)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          n 0) ∈
      ((symmMonoidalFun.evalObj (PBordFrGamma n n) (PBordFrGamma.point n)).app (op ⦋0⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
          (ContinuousMap.const _ (two n))
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))))).1.2 0 := by
  rw [evalObj_point_smul_id, PBordFrGamma.mem_reframe_point_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (fun i => w i / 2) =
      (((two n)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec w := by
    have h2 : (two n : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i => w i / 2) = w := by
      funext i
      simp [Matrix.mulVec, dotProduct, two_apply]
      ring
    have h3 := congrArg (((two n)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).mulVec h2
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h3
    exact h3
  rw [← h]

/-- The general linear group moves the identity field theory: an invertible matrix other than
the unit matrix sends the identity functor of the framed bordisms to another framed field
theory. -/
theorem smul_ofNatTrans_id_ne (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (hg : g ≠ 1) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
        (ContinuousMap.const _ g) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)) := by
  intro h
  have h1 := evalObj_point_smul_id n g
  rw [h, symmMonoidalFun.evalObj_eq] at h1
  exact PBordFrGamma.reframe_point_ne n (inv_ne_one.2 hg)
    (h1.symm.trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- A simplex `γ` of the general linear group, such as a path of invertible matrices, acts on
the degenerate simplex on the field theory of a natural transformation `F`, and the result
takes at the point the value: the image under `F` of the family of points whose framing is
changed at each parameter `s` by `(γ s)⁻¹`. -/
theorem evalObj_point_smul_ofNatTrans (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : PBordFrGamma n n ⟶ C) (Δ : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex Δ.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    (symmMonoidalFun.evalObj C (PBordFrGamma.point n)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core γ
          ((symmMonoidalFun (PBordFrGamma n n) C).core.map (Δ.unop.const ⦋0⦌ 0).op
            (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
        (StableStrTuple.reframe (extSing.invSimplex _ γ)
          ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map
            (Δ.unop.const ⦋0⦌ 0).op (PBordFrGamma.point n))) :=
  symmMonoidalFun.evalObj_smul_ofNatTrans
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) C F (PBordFrGamma.point n) Δ γ

/-- A field theory that does not depend on the framings is fixed by the general linear group:
the restriction to the framed bordisms of a natural transformation out of the bordisms without
framing is fixed by every invertible matrix. -/
theorem smul_ofNatTrans_forget (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : PBordGamma n n ⟶ C) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C).core (ContinuousMap.const _ g)
        (symmMonoidalFun.ofNatTrans
          ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F)) =
      symmMonoidalFun.ofNatTrans
        ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F) :=
  symmMonoidalFun.smul_ofNatTrans
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) C _
    (fun m k c γ x => congrArg (((F.app m).app k).app c)
      (StableStrTuple.forget_reframe γ x)) (ContinuousMap.const _ g)

/-- The structure maps of the n-uple simplicial space of framed field theories commute with the
action of the general linear group. -/
theorem framed_map_equivariant (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
      ((symmMonoidalFun (PBordFrGamma n n) C).map f) :=
  symmMonoidalFun.isModHom_map
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) C f

/-- The translate of a framed field theory `Z` by an invertible matrix `g` takes at a cell of
framed bordisms of any multi-index, such as a bordism of top dimension, the value of `Z` at that
cell with its framings changed by `g⁻¹`. -/
theorem evalAt_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj k) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (symmMonoidalFun.evalAt C k p).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core (ContinuousMap.const _ g) Z) =
      (symmMonoidalFun.evalAt C k
        (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹) p)).app Δ Z :=
  symmMonoidalFun.evalAt_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ g) k p Δ Z

/-- Different invertible matrices send the identity field theory to different field theories:
the action on framed field theories is faithful. -/
theorem smul_ofNatTrans_id_injective (n : ℕ) (g h : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hgh : smulApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
        (ContinuousMap.const _ g) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) (PBordFrGamma n n)).core
        (ContinuousMap.const _ h) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))) :
    g = h :=
  inv_injective (PBordFrGamma.reframe_point_injective n
    (((evalObj_point_smul_id n g).symm.trans (congrArg _ hgh)).trans (evalObj_point_smul_id n h)))

/-- The action changes the source only: composing field theories with a map of target categories
commutes with the action. -/
theorem smul_postcomp (n : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (β : C ⟶ C')
    (Δ : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj Δ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (coherentNat.postcomp _ (Functor.uncurry.map β)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          (symmMonoidalFun (PBordFrGamma n n) C).core γ Z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C').core γ
        ((coherentNat.postcomp _ (Functor.uncurry.map β)).app Δ Z) :=
  Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- A path of invertible matrices gives, for every framed field theory `Z`, an edge between the
translates of `Z` by the two ends of the path: matrices in one path component send `Z` to
equivalent field theories. -/
theorem exists_edge_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (γ : C(ExtSimplex 1, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋0⦌) :
    ∃ e : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋1⦌,
      (symmMonoidalFun (PBordFrGamma n n) C).core.δ 1 e =
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
            (symmMonoidalFun (PBordFrGamma n n) C).core
            (ContinuousMap.const _ (γ (ExtSimplex.vertex 0))) Z ∧
        (symmMonoidalFun (PBordFrGamma n n) C).core.δ 0 e =
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
            (symmMonoidalFun (PBordFrGamma n n) C).core
            (ContinuousMap.const _ (γ (ExtSimplex.vertex 1))) Z := by
  have hface : ∀ i : Fin 2,
      γ.comp ⟨ExtSimplex.map (SimplexCategory.δ i).toOrderHom,
          ExtSimplex.continuous_map (SimplexCategory.δ i).toOrderHom⟩ =
        ContinuousMap.const (ExtSimplex 0) (γ (ExtSimplex.vertex (Fin.succAbove i 0))) := by
    intro i
    ext1 s
    show γ (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s) = _
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    rfl
  let g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)) _⦋1⦌ := γ
  refine ⟨smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)) _ g
      ((symmMonoidalFun (PBordFrGamma n n) C).core.σ 0 Z), ?_, ?_⟩
  · refine (map_smulApp _ _ (SimplexCategory.δ (1 : Fin 2)).op g _).trans ?_
    exact congrArg₂ (smulApp _ _) (hface 1)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ
        (symmMonoidalFun (PBordFrGamma n n) C).core (i := 0)) Z)
  · refine (map_smulApp _ _ (SimplexCategory.δ (0 : Fin 2)).op g _).trans ?_
    exact congrArg₂ (smulApp _ _) (hface 0)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self
        (symmMonoidalFun (PBordFrGamma n n) C).core (i := 0)) Z)

/-- Rescaling the framings by a positive number does not change a field theory up to
equivalence: for every nonzero `c` and positive `r` an edge joins the translates of `Z` by the
scalar matrices `c` and `c r`. In dimension one every invertible matrix is such a scalar, so
that the group acts up to equivalence through the signs, the orthogonal group. -/
theorem exists_edge_smul_scalar (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : ℝˣ) (r : ℝ) (hr : 0 < r) (Z : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋0⦌) :
    ∃ e : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋1⦌,
      (symmMonoidalFun (PBordFrGamma n n) C).core.δ 1 e =
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
            (symmMonoidalFun (PBordFrGamma n n) C).core
            (ContinuousMap.const _ (Matrix.GeneralLinearGroup.scalar (Fin n) c)) Z ∧
        (symmMonoidalFun (PBordFrGamma n n) C).core.δ 0 e =
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
            (symmMonoidalFun (PBordFrGamma n n) C).core
            (ContinuousMap.const _
              (Matrix.GeneralLinearGroup.scalar (Fin n) (c * Units.mk0 r hr.ne'))) Z := by
  let u : ExtSimplex 1 → ℝˣ := fun s =>
    c * Units.mk0 (Real.exp (s.1 1 * Real.log r)) (Real.exp_ne_zero _)
  have hu : Continuous u := by
    refine continuous_const.mul (Units.isEmbedding_val₀.continuous_iff.2 ?_)
    exact Real.continuous_exp.comp
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)
  have hs : Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) : ℝˣ → _) :=
    Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
  obtain ⟨e, h1, h0⟩ := exists_edge_smul n C
    ⟨fun s => Matrix.GeneralLinearGroup.scalar (Fin n) (u s), hs.comp hu⟩ Z
  have u0 : u (ExtSimplex.vertex 0) = c := by
    refine Units.ext ?_
    simp [u, ExtSimplex.vertex]
  have u1 : u (ExtSimplex.vertex 1) = c * Units.mk0 r hr.ne' := by
    refine Units.ext ?_
    simp [u, ExtSimplex.vertex, Real.exp_log hr]
  exact ⟨e, by simpa [u0] using h1, by simpa [u1] using h0⟩

end LinearActionSanity

end HigherBord
