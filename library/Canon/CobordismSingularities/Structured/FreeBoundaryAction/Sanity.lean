import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.LinkEvaluation
import Canon.Bordism.Higher.FramedAction.Sanity
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Tests for the orthogonal group acting on framed bordisms with free boundary

Both spaces of labels are points: the manifolds are framed, with framed free boundary.
Forgetting the action gives back the bordisms with free boundary and the framed bordisms, and the
inclusion is the one of the datum; it keeps the framed point, with its framing, off the free
boundary.  The action is computed on the values of the framings: on the
boundary a matrix multiplies, on the manifold it multiplies the tangential coordinates and keeps
the inward one.  On the vertex of the cone of the half-interval's end, a point of free boundary,
all matrices act differently, the unit matrix fixes it, and on the framed point the action is the
one of the matrices `diag(g, 1)`.

The action is compatible with the one on objects: a rotated cone is still an arrow out of the unit,
and it ends at the rotated link.  For the plane the reflection of the boundary takes the framed
point to the point with the opposite framing, its dual.
-/

namespace CobordismSingularities.FreeBoundaryActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

variable {d : ℕ}

/-- The vertex of the simplicial group at a matrix. -/
def vertexAt (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin d) ℝ)) _⦋0⦌ :=
  ContinuousMap.const (ExtSimplex 0) g

/-- **The variation of Example 4.3.22 with points for the classifying spaces.** Each of the two
strata, the manifold and its free boundary, has exactly one label. -/
theorem existsUnique_label (d : ℕ) (j : Fin 2) :
    ∃! _ : (halfIntervalEnd d).datum.Label j, True := by
  refine ⟨Link.Label.ofEq (show (j : ℕ) = 0 ∨ (j : ℕ) = ((0 : Fin (d + 1)) : ℕ) + 1 by simp; omega),
    trivial, fun _ _ => ?_⟩
  exact rfl

/-- Forgetting the action gives back the bordisms with free boundary. -/
theorem halfIntervalEndMod_comp_forget (d : ℕ) :
    halfIntervalEndMod d ⋙ (Functor.whiskeringRight _ _ _).obj
        (Mod.forget (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin d) ℝ))) =
      (halfIntervalEnd d).datum.bord :=
  rfl

/-- Forgetting the action gives back the framed bordisms. -/
theorem framedBlockMod_comp_forget (d : ℕ) :
    framedBlockMod d ⋙ (Functor.whiskeringRight _ _ _).obj
        (Mod.forget (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin d) ℝ))) =
      PBordFrGamma (d + 1) (d + 1) :=
  rfl

/-- The equivariant inclusion is the inclusion of the datum. -/
theorem inclusion_hom (d : ℕ) (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    (((halfIntervalEndModInclusion d).app m).app K).hom =
      ((halfIntervalEnd d).frInclusion.app m).app K :=
  rfl

/-- A bordism without free boundary keeps an empty one. -/
theorem inclusion_free_empty (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (p : (((framedBlockMod d).obj m).obj K).X.obj L) (β : Fin m) :
    ((((halfIntervalEndModInclusion d).app m).app K).hom.app L p).1.2 (Fin.last 1) β = ∅ :=
  rfl

/-- The included framed point is not empty: it keeps every vector with its framing, off the free
boundary at the radial coordinate `1`. -/
theorem inclusion_point (d : ℕ) (v : Fin (d + 1) → ℝ) :
    ∃ z ∈ ((((halfIntervalEndModInclusion d).app (1 : ℕ)).app (op (zeroIndex (d + 1)))).hom.app
        (op ⦋0⦌) (PBordFrGamma.point (d + 1))).1.2 0 (0 : Fin 1),
      z.1.1.1 0 = 1 ∧ z.1.2.2 = v ∧
        (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) = WithLp.toLp 2 v := by
  let X := (halfIntervalEnd d).datum
  let y : GraphInf (EuclideanSpace ℝ (Fin (d + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (d + 1)))) (d + 1) 0 :=
    (((0, ((fun _ => 1 / 2), ExtSimplex.vertex 0)), (0, v)), ⟨PUnit.unit, WithLp.toLp 2 v⟩)
  have hy : y ∈ (PBordFrGamma.point (d + 1)).1.2 0 := by
    refine (PBordFrGamma.mem_point_graph (d + 1) y).2 ⟨rfl, fun i => ?_, rfl, rfl⟩
    norm_num [y]
  exact ⟨_, (congrFun (X.baseInclusion_graphs (Link.regularLabel 0) (op (zeroIndex (d + 1)))
    (PBordFrGamma.point (d + 1))).2.1 0).symm.subset ⟨y, hy, rfl⟩, rfl, rfl, rfl⟩

/-- Rotating does not move the manifolds or the intervals, and multiplies the framing of the
boundary by the matrix at the parameter. -/
theorem smul_boundary (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin d) ℝ)).obj L)
    (p : (((halfIntervalEnd d).datum.bord.obj m).obj K).obj L) (β : Fin m) :
    ((((halfIntervalEndMod d).obj m).obj K).mod.smul.app L (γ, p)).1.1 = p.1.1 ∧
    ∀ z ∈ ((((halfIntervalEndMod d).obj m).obj K).mod.smul.app L (γ, p)).1.2 1 β,
      ∃ z' ∈ p.1.2 1 β, z.1 = z'.1 ∧ z.2.proj = z'.2.proj ∧
        WithLp.ofLp (show EuclideanSpace ℝ (Fin d) from z.2.snd) =
          ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin d) ℝ) from γ)
            z'.1.1.2.2 : Matrix (Fin d) (Fin d) ℝ).mulVec
              (WithLp.ofLp (show EuclideanSpace ℝ (Fin d) from z'.2.snd)) := by
  refine ⟨rfl, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  exact ⟨z', hz', rfl, rfl, rfl⟩

/-- The framing of the manifold changes in the coordinates tangent to the boundary alone: the
inward coordinate, the last one, stays. -/
theorem smul_interior (m : SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin d) ℝ)).obj L)
    (p : (((halfIntervalEnd d).datum.bord.obj m).obj K).obj L) (β : Fin m) :
    ∀ z ∈ ((((halfIntervalEndMod d).obj m).obj K).mod.smul.app L (γ, p)).1.2 0 β,
      ∃ z' ∈ p.1.2 0 β, z.1 = z'.1 ∧
        (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) (Fin.last d) =
          (show EuclideanSpace ℝ (Fin (d + 1)) from z'.2.snd) (Fin.last d) ∧
        ∀ q : Fin d, (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) q.castSucc =
          ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin d) ℝ) from γ)
            z'.1.1.2.2 : Matrix (Fin d) (Fin d) ℝ).mulVec
              (fun e => (show EuclideanSpace ℝ (Fin (d + 1)) from z'.2.snd) e.castSucc) q := by
  rintro _ ⟨z', hz', rfl⟩
  obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion
    ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin d) ℝ) from γ) z'.1.1.2.2)
    (show EuclideanSpace ℝ (Fin (d + 1)) from z'.2.snd)
  exact ⟨z', hz', rfl, hl, hc⟩

/-- The cone on the end of the half-interval with its framings rotated by a matrix. -/
noncomputable def rotatedCone (g : Matrix.orthogonalGroup (Fin d) ℝ) :=
  (((halfIntervalEndMod d).obj (1 : ℕ)).obj (op (morphismIndex (d + 1) 1))).mod.smul.app (op ⦋0⦌)
    (vertexAt g, (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel)

/-- On the free boundary of the rotated cone the framing is the matrix. -/
theorem rotatedCone_vertex (g : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0}
    (hz : z ∈ (rotatedCone g).1.2 (Fin.last 1) (0 : Fin 1)) :
    WithLp.ofLp (show EuclideanSpace ℝ (Fin d) from z.2.snd) =
      (g : Matrix (Fin d) (Fin d) ℝ).mulVec fun e => z.1.2.2 e.succ := by
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨-, -, -, -, -, h6⟩ := ((halfIntervalEnd d).datum.coneGraphs_last
    (halfIntervalEnd d).singularLabel (0 : Fin 1)).subset hz'
  show (g : Matrix (Fin d) (Fin d) ℝ).mulVec
    (WithLp.ofLp (show EuclideanSpace ℝ (Fin d) from z'.2.snd)) = _
  refine congrArg _ (funext fun e => ?_)
  rw [h6]
  exact congrArg z'.1.2.2 (Fin.ext (Nat.add_comm 1 e.val))

/-- Every vector is tangent to the free boundary of the rotated cone at its middle point. -/
theorem exists_mem_rotatedCone (g : Matrix.orthogonalGroup (Fin d) ℝ) (w : Fin d → ℝ) :
    ∃ z ∈ (rotatedCone g).1.2 (Fin.last 1) (0 : Fin 1), (fun e => z.1.2.2 e.succ) = w := by
  let z : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (Fin.cons 0 w : Fin (d + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd d).singularLabel,
        vertexFrame (halfIntervalEnd d).datum.length_le (Fin.cons 0 w)⟩)
  have hz : z ∈ ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel).1.2
      (Fin.last 1) (0 : Fin 1) := by
    refine ((halfIntervalEnd d).datum.coneGraphs_last
      (halfIntervalEnd d).singularLabel (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun q hq => ?_, rfl⟩
    · rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
      norm_num [z]
    · rw [show q = 0 from Fin.ext (Nat.lt_one_iff.1 hq)]
      rfl
  exact ⟨_, ⟨z, hz, rfl⟩, funext fun _ => rfl⟩

/-- Different matrices give different manifolds with free boundary: the action on the cone is
free. -/
theorem rotatedCone_injective : Function.Injective (rotatedCone (d := d)) := by
  intro g h hgh
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  obtain ⟨z, hz, hw⟩ := exists_mem_rotatedCone g (Pi.single b 1)
  have h1 := rotatedCone_vertex g hz
  rw [hgh] at hz
  have h2 := congrFun (h1.symm.trans (rotatedCone_vertex h hz)) a
  rw [hw] at h2
  simpa using h2

/-- The unit matrix fixes the cone. -/
theorem rotatedCone_one :
    rotatedCone (1 : Matrix.orthogonalGroup (Fin d) ℝ) =
      (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel :=
  rotateTuple_one _

/-- The reflection of the boundary of a surface changes the cone. -/
theorem rotatedCone_neg_one_ne (hd : 1 ≤ d) :
    rotatedCone (-1 : Matrix.orthogonalGroup (Fin d) ℝ) ≠
      (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel := fun h =>
  neg_one_ne_one_orthogonalGroup hd (rotatedCone_injective (h.trans rotatedCone_one.symm))

/-- The action on the framed bordisms is the one of `diag(g, 1)`: on the framed point the last
vector is fixed and the others are multiplied by `g`. -/
theorem framedBlockMod_smul_point (g : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : GraphInf (EuclideanSpace ℝ (Fin (d + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (d + 1)))) (d + 1) 0}
    (hz : z ∈ ((((framedBlockMod d).obj (1 : ℕ)).obj
      (op (zeroIndex (d + 1)))).mod.smul.app (op ⦋0⦌)
        (vertexAt g, PBordFrGamma.point (d + 1))).1.2 0) :
    (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) (Fin.last d) = z.1.2.2 (Fin.last d) ∧
      ∀ q : Fin d, (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) q.castSucc =
        (g : Matrix (Fin d) (Fin d) ℝ).mulVec (fun e => z.1.2.2 e.castSucc) q := by
  have hz' : z ∈ (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (blockInclusion d g))
      (PBordFrGamma.point (d + 1))).1.2 0 := hz
  obtain ⟨-, -, -, h4⟩ := (PBordFrGamma.mem_rotate_point_graph _ _ _).1 hz'
  obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion g (WithLp.toLp 2 z.1.2.2)
  rw [h4]
  exact ⟨hl, hc⟩

/-- With no tangential direction there is nothing to rotate. -/
theorem smul_zero_dim (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin 0) ℝ))
    (p : (((halfIntervalEnd 0).datum.bord.obj m).obj K).obj L) :
    (((halfIntervalEndMod 0).obj m).obj K).mod.smul.app L (γ, p) = p := by
  obtain rfl : γ = ContinuousMap.const _ 1 :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  exact rotateTuple_one p

/-- Rotating commutes with passing to a face, so with sources and targets. -/
theorem smul_map (m : SegalGamma) {K K' : (Fin (d + 1) → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin d) ℝ)).obj L)
    (p : (((halfIntervalEnd d).datum.bord.obj m).obj K).obj L) :
    (((halfIntervalEnd d).datum.bord.obj m).map f).app L
        ((((halfIntervalEndMod d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((halfIntervalEndMod d).obj m).obj K').mod.smul.app L
        (γ, (((halfIntervalEnd d).datum.bord.obj m).map f).app L p) :=
  rotateTuple_reindex _ (fun i => (f.unop i).toOrderHom) p

/-- **The end of the half-interval depends equivariantly on the frame of the boundary**, and the
actions on 1-morphisms and on objects are compatible: the target of the cone rotated by `g` is the
end rotated by `diag(g, 1)`, with empty free boundary. -/
theorem target_rotatedCone (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map (targetHom (0 : Fin (d + 1))).op).app _
        (rotatedCone g) =
      (((halfIntervalEndModInclusion d).app (1 : ℕ)).app
          (op (morphismIndex (d + 1) (0 : Fin (d + 1)).val))).hom.app _
        ((((framedBlockMod d).obj (1 : ℕ)).obj
            (op (morphismIndex (d + 1) (0 : Fin (d + 1)).val))).mod.smul.app (op ⦋0⦌)
          (vertexAt g, (halfIntervalEnd d).object)) := by
  refine (smul_map (1 : ℕ) _ _ _ _).trans ?_
  refine Eq.trans ?_ (toLonger_rotate _ _).symm
  exact congrArg (rotateTuple _) (halfIntervalEnd d).target_cone

/-- **No matrix of size `d` turns the arrow round**: unlike the dual of a morphism, every rotated
half-interval still starts at the unit. -/
theorem isTrivialOn_rotatedCone (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := (halfIntervalEnd d).datum.bord) (rotatedCone g) := by
  intro l φ hφ
  rw [show (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map φ.op).app _ (rotatedCone g) = _
    from smul_map (1 : ℕ) φ.op (op ⦋0⦌) (vertexAt g) _]
  refine (rotateTuple_gamma _ _ _).trans ?_
  exact congrArg (rotateTuple _)
    ((halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel φ hφ)

/-- The reflection of the second coordinate of the plane. -/
noncomputable def secondReflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- **On objects the element `-1` of `O(1)` is duality**: the framed point reflected along the
boundary is joined by an edge to the point framed by `(dx, -dy)`, which is its dual in the
coevaluations. -/
theorem exists_edge_reflected_point_dual :
    ∃ e : (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))) _⦋1⦌,
      (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))).δ 1 e =
          (((framedBlockMod 1).obj (1 : ℕ)).obj (op (zeroIndex 2))).mod.smul.app (op ⦋0⦌)
            (vertexAt (-1), PBordFrGamma.point 2) ∧
        (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma 2 2).obj (1 : ℕ))).δ 0 e =
          (((PBordFrGamma.mod 2 2).obj (1 : ℕ)).obj (op (zeroIndex 2))).mod.smul.app (op ⦋0⦌)
            (vertexAt secondReflection, PBordFrGamma.point 2) := by
  let γ : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ) :=
    ⟨fun s => FramedActionSanity.halfTurnPath s * blockInclusion 1 (-1),
      FramedActionSanity.halfTurnPath.continuous.mul continuous_const⟩
  have h0 : γ (ExtSimplex.vertex 0) = blockInclusion 1 (-1) := by
    show FramedActionSanity.halfTurnPath (ExtSimplex.vertex 0) * _ = _
    rw [FramedActionSanity.halfTurnPath_vertex_zero, one_mul]
  have h1 : γ (ExtSimplex.vertex 1) = secondReflection := by
    show FramedActionSanity.halfTurnPath (ExtSimplex.vertex 1) * _ = _
    rw [FramedActionSanity.halfTurnPath_vertex_one]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show ((-1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.blockOne (Nat.le_succ 1)
      (-1 : Matrix (Fin 1) (Fin 1) ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [Matrix.blockOne_apply, secondReflection]
  obtain ⟨e, he1, he0⟩ := FramedActionSanity.exists_edge_smul_point 2 γ
  rw [h0] at he1
  rw [h1] at he0
  exact ⟨e, he1, he0⟩

end CobordismSingularities.FreeBoundaryActionSanity
