import Canon.Bordism.Higher.FramedAction
import Canon.HigherCat.Core
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.FramedAction

/-!
# Tests for the orthogonal group acting on framed bordisms

The action of the simplicial group of `O(n)` on tuples of framed bordisms is computed on graphs:
the bordisms are kept and every value of a framing is multiplied by the matrix at the parameter.
On the point, the unit cube with its standard framing, a matrix `g` gives the cube whose framing
is `g` itself; different matrices give different objects, so that the group acts freely on the
orbit of the point, and the matrix `-1` gives the point with the opposite framing.  A path of
matrices acts on the degenerate edge at the point, which gives an edge of the space of objects
between the images of the point under the two ends of the path; in dimension two the half turn
of the plane is such a path from the unit matrix to `-1`, so that the point and the point with
the opposite framing, two different objects, lie in one path component, and the quarter turn
sends the point to the square whose framing turns the first vector of the standard basis into
the second.  The underlying bordisms are not changed by the action.  Forgetting the action gives back the `Γ`-object of
framed bordisms, and the action commutes with the maps of finite pointed sets and with the
simplicial operators.
-/

namespace HigherBord

namespace FramedActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle

/-- The vertex of the simplicial group of the orthogonal group at a matrix. -/
def vertexAt {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        _⦋0⦌ :=
  ContinuousMap.const (ExtSimplex 0) g

/-- Forgetting the action gives back the `Γ`-object of framed bordisms. -/
theorem mod_comp_forget (n d : ℕ) :
    PBordFrGamma.mod n d ⋙ (Functor.whiskeringRight _ _ _).obj
        (Mod.forget (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) =
      PBordFrGamma n d :=
  rfl

/-- The module structures of the values are the instances through which the action is used. -/
theorem mod_obj_mod (n d : ℕ) (m : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (((PBordFrGamma.mod n d).obj m).obj K).mod = PBordFrGamma.modObj n d m K :=
  rfl

/-- The action rotates the framings: a simplex `γ` of the simplicial group sends a simplex `p` of
tuples of framed bordisms to `p` with its framings rotated by `γ`. -/
theorem smul_apply (n d : ℕ) (m : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p) = StableStrTuple.rotate γ p :=
  rfl

/-- The action is compatible with the maps of finite pointed sets: taking unions of entries
commutes with rotating the framings, so that the orthogonal group acts on the symmetric monoidal
structure of the framed bordisms. -/
theorem map_smul (n d : ℕ) {m m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.mod n d).map f).app K).hom.app L
        ((((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordFrGamma.mod n d).obj m').obj K).mod.smul.app L
        (γ, (((PBordFrGamma.mod n d).map f).app K).hom.app L p) :=
  StableStrTuple.rotate_gamma γ f.hom.toFun p

/-- The action is compatible with the simplicial operators in the directions of the bordisms:
restricting to a box of selected intervals commutes with rotating the framings. -/
theorem obj_map_smul (n d : ℕ) (m : HigherCat.SegalGamma) {K K' : (Fin d → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.mod n d).obj m).map g).hom.app L
        ((((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordFrGamma.mod n d).obj m).obj K').mod.smul.app L
        (γ, (((PBordFrGamma.mod n d).obj m).map g).hom.app L p) :=
  StableStrTuple.rotate_reindex γ (fun i => (g.unop i).toOrderHom) p

/-- A simplex `γ` of the simplicial group acts on a simplex of tuples of framed bordisms entry by
entry and point by point: the graph of the framing of each entry is moved by multiplying the
value of the framing at a point over the parameter `s` with the matrix `γ s`. -/
theorem mem_smul_graph (n d : ℕ) (m : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d L.unop.len) :
    z ∈ ((((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 β ↔
      ∃ z' ∈ p.1.2 β, z.1 = z'.1 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2
          (((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) from γ)
            z'.1.1.2.2 : Matrix (Fin n) (Fin n) ℝ).mulVec (WithLp.ofLp z'.2.snd))⟩ := by
  constructor
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z', hz', rfl, rfl⟩
  · rintro ⟨z', hz', h1, h2⟩
    exact ⟨z', hz', Prod.ext h1.symm h2.symm⟩

/-- The vertex at a matrix `g` sends the point to the unit cube whose framing is `g`: over each
point of the open unit cube every vector `w` of `ℝ^n` is a tangent vector, and the framing sends
it to the product of `g` with `w`. -/
theorem mem_smul_point_graph (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ ((((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt g, PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit,
          WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec z.1.2.2)⟩ :=
  PBordFrGamma.mem_rotate_point_graph n g z

/-- The orthogonal group acts freely on the orbit of the point: two matrices that send the point
to the same object are equal. -/
theorem smul_point_injective (n : ℕ) (g h : Matrix.orthogonalGroup (Fin n) ℝ)
    (hgh : (((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt g, PBordFrGamma.point n) =
      (((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt h, PBordFrGamma.point n)) : g = h :=
  PBordFrGamma.rotate_point_injective n hgh

/-- The matrix `-1` sends the point to the point with the opposite framing, which is another
object in positive dimension. -/
theorem neg_one_smul_point_ne (n : ℕ) (hn : 1 ≤ n) :
    (((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
        (op ⦋0⦌) (vertexAt (-1), PBordFrGamma.point n) ≠ PBordFrGamma.point n :=
  PBordFrGamma.rotate_point_ne n (neg_one_ne_one_orthogonalGroup hn)

/-- A path of orthogonal matrices moves the point along an edge of the space of objects: the
path acts on the degenerate edge at the point, and the two ends of the edge so obtained are the
images of the point under the matrices at the two ends of the path.  Matrices in one path
component of the orthogonal group therefore send the point to objects in one path component. -/
theorem exists_edge_smul_point (n : ℕ) (γ : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin n) ℝ)) :
    ∃ e : (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))) _⦋1⦌,
      (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 1 e =
          (((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
            (op ⦋0⦌) (vertexAt (γ (ExtSimplex.vertex 0)), PBordFrGamma.point n) ∧
        (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 0 e =
          (((PBordFrGamma.mod n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).mod.smul.app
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
    StableStrTuple.rotate γ (StableStrTuple.spatial (SimplexCategory.σ (0 : Fin 1)).toOrderHom p)
  refine ⟨e, ?_, ?_⟩
  · refine (StableStrTuple.rotate_spatial γ (SimplexCategory.δ (1 : Fin 2)).toOrderHom _).trans ?_
    rw [hpoint 1 p, hface 1]
    rfl
  · refine (StableStrTuple.rotate_spatial γ (SimplexCategory.δ (0 : Fin 2)).toOrderHom _).trans ?_
    rw [hpoint 0 p, hface 0]
    rfl

/-- The rotation of the plane by the angle `θ`, an orthogonal matrix. -/
noncomputable def planeRotation (θ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- The rotation of the plane by the angle zero is the unit matrix. -/
theorem planeRotation_zero : planeRotation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRotation]

/-- The rotation of the plane by the angle `π` is the matrix `-1`. -/
theorem planeRotation_pi : planeRotation Real.pi = -1 := by
  apply Subtype.ext
  show _ = -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRotation]

/-- The rotations of the plane depend continuously on the angle. -/
theorem continuous_planeRotation : Continuous planeRotation := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The half turn of the plane, a path of orthogonal matrices: the point of the extended
`1`-simplex with second coordinate `t` goes to the rotation by the angle `π t`. -/
noncomputable def halfTurnPath : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ) :=
  ⟨fun s => planeRotation (Real.pi * s.1 1),
    continuous_planeRotation.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The half turn starts at the unit matrix. -/
theorem halfTurnPath_vertex_zero : halfTurnPath (ExtSimplex.vertex 0) = 1 := by
  show planeRotation (Real.pi * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) = 1
  simp [planeRotation_zero]

/-- The half turn ends at the matrix `-1`. -/
theorem halfTurnPath_vertex_one : halfTurnPath (ExtSimplex.vertex 1) = -1 := by
  show planeRotation (Real.pi * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) = -1
  simp [planeRotation_pi]

/-- In dimension two the point and the point with the opposite framing, which are different
objects, are the two ends of an edge of the space of objects: the half turn of the plane joins
the unit matrix to the matrix `-1` in the orthogonal group, and acts on the degenerate edge at
the point. -/
theorem exists_edge_point_neg_one_smul_point :
    ∃ e : (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))) _⦋1⦌,
      (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))).δ 1 e =
          PBordFrGamma.point 2 ∧
        (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))).δ 0 e =
          (((PBordFrGamma.mod 2 2).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex 2))).mod.smul.app
            (op ⦋0⦌) (vertexAt (-1), PBordFrGamma.point 2) := by
  obtain ⟨e, h1, h0⟩ := exists_edge_smul_point 2 halfTurnPath
  refine ⟨e, ?_, ?_⟩
  · rw [h1, halfTurnPath_vertex_zero]
    exact StableStrTuple.rotate_one _
  · rw [h0, halfTurnPath_vertex_one]

/-- The quarter turn of the plane sends the point to the unit square whose framing turns the
first vector of the standard basis into the second: over the centre of the square the tangent
vector `(1, 0)` is sent to `(0, 1)`. -/
theorem quarterTurn_smul_point :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single 0 1)),
        ⟨PUnit.unit, WithLp.toLp 2 (Pi.single 1 1)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          2 0) ∈
      ((((PBordFrGamma.mod 2 2).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex 2))).mod.smul.app
          (op ⦋0⦌) (vertexAt (planeRotation (Real.pi / 2)), PBordFrGamma.point 2)).1.2 0 := by
  rw [mem_smul_point_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (Pi.single 1 1 : Fin 2 → ℝ) =
      ((planeRotation (Real.pi / 2) : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).mulVec (Pi.single 0 1) := by
    funext i
    fin_cases i <;> simp [planeRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← h]

/-- The action changes the framings only: a simplex of tuples of framed bordisms and its image
under a simplex of the simplicial group have the same underlying bordisms. -/
theorem forget_smul (n d : ℕ) (m : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d).app m).app K).app L
        ((((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d).app m).app K).app L p :=
  StableStrTuple.forget_rotate _ p

end FramedActionSanity

end HigherBord
