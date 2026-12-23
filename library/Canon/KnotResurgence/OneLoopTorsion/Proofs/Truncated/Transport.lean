/-
The coefficients of the twisted complex of the subdivided truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.LoopHolonomy
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.Homeomorph
import Canon.Torsion.Adjoint

/-!
# Transport of coefficients on the subdivided truncated triangulation

A chain of cells seen at a flag lies in the tetrahedron of the flag, so it has a class of paths
from the base point through the centre, and with it coefficients at the flag.  These are carried
to the coefficients of the chosen lifts by one matrix, which does not change with the order of
the vertices and changes by the matrix of the side when the flag crosses a face.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.lifts`: classes of paths to all points.
* `SpineCalculus.OneLoop.Truncated.corr`: the matrix from a flag to the lift of a vertex.
* `SpineCalculus.OneLoop.Truncated.chainAt`: a simplex at a flag with a coefficient.

## Main results

* `SpineCalculus.OneLoop.Truncated.twistedBoundary_mulVec_chainAt`: the boundary.
* `SpineCalculus.OneLoop.Truncated.chainAt_crossFlag`: crossing a face.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Flags with the same cells in `D` have the same coordinates there, in one tetrahedron. -/
theorem ofDrops_comp_symm_eq {D : Finset (Fin 4)} {a : Fin 4 → ℝ} (hD : ∀ d, a d ≠ 0 → d ∈ D)
    {π π' : Perm (Fin 4)} (h : ∀ d ∈ D, ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) :
    ofDrops a ∘ π'.symm = ofDrops a ∘ π.symm := by
  have := ofDrops_comp_eq (a := a) (σ := π.symm * π') fun d hd i => h d (hD d hd) i
  funext i
  simpa [Perm.mul_apply] using (congrFun this (π'.symm i)).symm

/-- The shape of one set. -/
def pointShape (D : Dims) : Shape 0 :=
  ⟨fun _ => D, fun i j h => absurd h (by omega)⟩

/-- The weights of a vertex. -/
def vertexWeights {n : ℕ} (i : Fin (n + 1)) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

/-- The point of a simplex in the tetrahedron of its flag. -/
def truncPoint {n : ℕ} (c : Shape n) (x : Flag T) (l : stdSimplex ℝ (Fin (n + 1))) :
    TuraevViro.truncatedTetrahedron (T.ideal x.1) :=
  ⟨ofDrops (drop (dimWeight (shapeWeight c l.1)) (heightWeight (shapeWeight c l.1))) ∘ x.2.symm,
    (isPrismWeight_shapeWeight c l.2).mem_truncatedTetrahedron x.2 _⟩

/-- The point of a simplex is the image of that in the tetrahedron. -/
theorem tetMap_truncPoint {n : ℕ} (c : Shape n) (x : Flag T) (l : stdSimplex ℝ (Fin (n + 1))) :
    tetMap T x.1 (truncPoint c x l) = shapePoint c x l :=
  rfl

/-- The point in the tetrahedron depends continuously on the weights. -/
theorem continuous_truncPoint {n : ℕ} (c : Shape n) (x : Flag T) :
    Continuous (truncPoint c x) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  have hl : ∀ k, Continuous fun l : stdSimplex ℝ (Fin (n + 1)) => l.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  simp only [Function.comp_apply, ofDrops, drop, layer, dimWeight_shapeWeight,
    heightWeight_shapeWeight]
  refine continuous_finsetSum _ fun d _ => ?_
  split_ifs
  · refine (continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)).mul
      (continuous_const.sub (continuous_finsetSum _ fun e _ => Continuous.div_const ?_ _))
    · split_ifs <;> first | exact continuous_const | exact hl k
    · refine continuous_finsetSum _ fun k _ => ?_
      split_ifs <;> first | exact continuous_const | exact (hl k).div_const _
  · refine Continuous.mul (continuous_finsetSum _ fun k _ => ?_) ((Continuous.div_const ?_ _).add
      ((continuous_const.sub ?_).div_const _))
    · split_ifs <;> first | exact continuous_const | exact (hl k).div_const _
    all_goals
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs <;> first | exact continuous_const | exact hl k
  · exact continuous_const

/-- The corner of a simplex in the tetrahedron of its flag. -/
def cornerPoint (D : Dims) (x : Flag T) : TuraevViro.truncatedTetrahedron (T.ideal x.1) :=
  truncPoint (pointShape D) x (vertexWeights 0)

/-- The weights of a vertex of a shape are those of its set alone. -/
theorem shapeWeight_single {n : ℕ} (c : Shape n) (i : Fin (n + 1)) :
    shapeWeight c (Pi.single i 1) = shapeWeight (pointShape (c.1 i)) (Pi.single 0 1) := by
  funext D
  simp only [shapeWeight, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp [pointShape]

/-- A vertex of a simplex is the corner of its set. -/
theorem truncPoint_vertexWeights {n : ℕ} (c : Shape n) (x : Flag T) (i : Fin (n + 1)) :
    truncPoint c x (vertexWeights i) = cornerPoint (c.1 i) x :=
  Subtype.ext <| by
    show ofDrops (drop (dimWeight (shapeWeight c (Pi.single i 1)))
        (heightWeight (shapeWeight c (Pi.single i 1)))) ∘ x.2.symm = _
    rw [shapeWeight_single]
    rfl

/-- The steps at a corner lie in its set. -/
theorem drop_cornerPoint {D : Dims} {d : Fin 4}
    (h : drop (dimWeight (shapeWeight (pointShape D) (Pi.single 0 1)))
      (heightWeight (shapeWeight (pointShape D) (Pi.single 0 1))) d ≠ 0) : d ∈ D.1 := by
  obtain ⟨i, -, hd⟩ :=
    (drop_shapeWeight_ne_zero_iff (pointShape D) (single_mem_stdSimplex ℝ 0) d).1 h
  exact hd

/-- The corner at another order of the vertices. -/
theorem coe_cornerPoint_eq {D : Dims} {t : T.Tet} {π π' : Perm (Fin 4)}
    (h : ∀ d ∈ D.1, ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) :
    (cornerPoint D (t, π') : Fin 4 → ℝ) = cornerPoint D ((t, π) : Flag T) :=
  ofDrops_comp_symm_eq (fun _ hd => drop_cornerPoint hd) h

/-- A corner off the last dimension lies on the side opposite to the last vertex. -/
theorem cornerPoint_apply_three {D : Dims} (h : 3 ∉ D.1) (x : Flag T) :
    (cornerPoint D x : Fin 4 → ℝ) (x.2 3) = 0 := by
  show ofDrops _ (x.2.symm (x.2 3)) = 0
  rw [Equiv.symm_apply_apply, ofDrops_eq]
  exact not_ne_iff.1 fun h' => h (drop_cornerPoint h')

/-- The corner at the crossed flag is the glued point. -/
theorem coe_cornerPoint_crossFlag (D : Dims) (x : Flag T) :
    (cornerPoint D (crossFlag x) : Fin 4 → ℝ) =
      (cornerPoint D x : Fin 4 → ℝ) ∘ (T.gluingPerm x.1 (x.2 3)).symm := by
  funext i
  simp [cornerPoint, truncPoint, crossFlag, Perm.mul_def]

variable (hI : ∀ t a, T.ideal t a)

/-- A vertex of the triangulation is the corner at any of its flags. -/
theorem vertex_eq_tetMap (D : Dims) (x : Flag T) :
    (triangulation hI).vertex (number T ⟨D, cls D.1 x⟩) = tetMap T x.1 (cornerPoint D x) := by
  classical
  have h : cellVec (cellAt (pointShape D) x) (vertexWeights 0).1 =
      Pi.single (number T ⟨D, cls D.1 x⟩) 1 := by
    funext j
    simp [cellVec, vertexWeights, vertex_cellAt, pointShape, Pi.single_apply, eq_comm]
  rw [cornerPoint, tetMap_truncPoint,
    ← toHomeomorph_cellVec hI (pointShape D) x (vertexWeights 0)
      (Set.mem_biUnion ⟨0, cellAt (pointShape D) x, rfl⟩
        (cellVec_mem_closedFace _ (vertexWeights 0).2))]
  exact congrArg (triangulation hI).toHomeomorph
    (Subtype.ext ((AbstractSimplicialComplex.coe_vertex _ _).trans h.symm))

variable {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- Classes of paths to all points, through some tetrahedron. -/
def lifts (m : M) : Path.Homotopic.Quotient x₀ m :=
  (toPoint T γ (Peripheral.exists_tetMap_eq T m).choose
    (Peripheral.exists_tetMap_eq T m).choose_spec.choose).cast rfl
    (Peripheral.exists_tetMap_eq T m).choose_spec.choose_spec.symm

/-- The loop from the class at a flag to the chosen class. -/
def corrLoop (D : Dims) (x : Flag T) : FundamentalGroup M x₀ :=
  loopBetween (toPoint T γ x.1 (cornerPoint D x))
    (lifts γ ((triangulation hI).vertex (number T ⟨D, cls D.1 x⟩)))
    (vertex_eq_tetMap hI D x).symm

variable (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The matrix that carries coefficients at a flag to those at the chosen class. -/
def corr (D : Dims) (x : Flag T) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Hyperbolic.adjointPSL (ρ (corrLoop hI γ D x)) : Matrix (Fin 3) (Fin 3) ℂ)

/-- The matrices are invertible. -/
theorem isUnit_det_corr (D : Dims) (x : Flag T) : IsUnit (corr hI γ ρ D x).det :=
  (Matrix.isUnit_iff_isUnit_det _).1
    (Units.isUnit (Hyperbolic.adjointPSL (ρ (corrLoop hI γ D x))))

/-- Loops between classes carried to equal points compose with a loop in between. -/
theorem corrLoop_eq_mul {D : Dims} {x y : Flag T} (he : cls D.1 x = cls D.1 y)
    (h : tetMap T x.1 (cornerPoint D x) = tetMap T y.1 (cornerPoint D y)) :
    corrLoop hI γ D x = corrLoop hI γ D y *
      loopBetween (toPoint T γ x.1 (cornerPoint D x)) (toPoint T γ y.1 (cornerPoint D y)) h := by
  refine Eq.trans ?_ (loopBetween_mul (toPoint T γ x.1 (cornerPoint D x))
    (toPoint T γ y.1 (cornerPoint D y)) _ h (vertex_eq_tetMap hI D y).symm).symm
  have hm : ∀ {v v' : M} (e : v = v') (h₁ : tetMap T x.1 (cornerPoint D x) = v)
      (h₂ : tetMap T x.1 (cornerPoint D x) = v'),
      loopBetween (toPoint T γ x.1 (cornerPoint D x)) (lifts γ v) h₁ =
        loopBetween (toPoint T γ x.1 (cornerPoint D x)) (lifts γ v') h₂ := by
    rintro v v' rfl h₁ h₂
    rfl
  exact hm (by rw [he]) _ _

/-- The matrices only see the cells, in one tetrahedron. -/
theorem corr_eq_of_sameTet {D : Dims} {t : T.Tet} {π π' : Perm (Fin 4)}
    (h : ∀ d ∈ D.1, ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) :
    corr hI γ ρ D (t, π') = corr hI γ ρ D (t, π) := by
  have hp : cornerPoint D ((t, π') : Flag T) = cornerPoint D ((t, π) : Flag T) :=
    Subtype.ext (coe_cornerPoint_eq h)
  have key : ∀ (p q : TuraevViro.truncatedTetrahedron (T.ideal t)) (e : p = q),
      loopBetween (toPoint T γ t p) (toPoint T γ t q) (by rw [e]) = 1 := by
    rintro p q rfl
    exact loopBetween_self _
  rw [corr, corr, corrLoop_eq_mul hI γ (cls_eq_of_step
      (Or.inl ⟨rfl, h⟩ : Step D.1 ((t, π) : Flag T) (t, π'))).symm (by rw [hp]),
    key _ _ hp, mul_one]

variable {γ ρ} {V : VertexLift T}
  (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

include hρ in
/-- Crossing a face changes the matrix by that of the side. -/
theorem corr_crossFlag {D : Dims} (h : 3 ∉ D.1) (x : Flag T) :
    corr hI γ ρ D x =
      corr hI γ ρ D (crossFlag x) * Hyperbolic.adjointMatrixHom (V.sideMat x.1 (x.2 3)) := by
  have hglue : tetMap T x.1 (cornerPoint D x) =
      tetMap T (crossFlag x).1 (cornerPoint D (crossFlag x)) :=
    tetMap_eq_of_glued T rfl (cornerPoint D x) (cornerPoint_apply_three h x)
      (cornerPoint D (crossFlag x)) (coe_cornerPoint_crossFlag D x)
  rw [corr, corr, corrLoop_eq_mul hI γ (cls_crossFlag h x).symm hglue, map_mul, map_mul,
    Units.val_mul, map_loopBetween_glue hρ (cornerPoint_apply_three h x)
      (t' := (crossFlag x).1) rfl _ (coe_cornerPoint_crossFlag D x) hglue]
  rfl

variable (γ ρ)

open Classical in
/-- The simplex of a shape at a flag, with a coefficient at the flag. -/
def chainAt {n : ℕ} (c : Shape n) (x : Flag T) (u : Fin 3 → ℂ) :
    (triangulation hI).Simplex n × Fin 3 → ℂ :=
  fun p => if p.1.1 = (cellAt c x).support then (corr hI γ ρ (c.1 0) x *ᵥ u) p.2 else 0

/-- Chains are additive. -/
theorem chainAt_add {n : ℕ} (c : Shape n) (x : Flag T) (u v : Fin 3 → ℂ) :
    chainAt hI γ ρ c x (u + v) = chainAt hI γ ρ c x u + chainAt hI γ ρ c x v := by
  funext p
  by_cases h : p.1.1 = (cellAt c x).support <;> simp [chainAt, h, mulVec_add]

/-- Chains commute with multiples. -/
theorem chainAt_smul {n : ℕ} (c : Shape n) (x : Flag T) (r : ℂ) (u : Fin 3 → ℂ) :
    chainAt hI γ ρ c x (r • u) = r • chainAt hI γ ρ c x u := by
  funext p
  by_cases h : p.1.1 = (cellAt c x).support <;> simp [chainAt, h, mulVec_smul]

/-- Flags of one tetrahedron with the same cells give the same chain. -/
theorem chainAt_sameTet {n : ℕ} (c : Shape n) {t : T.Tet} {π π' : Perm (Fin 4)}
    (h : ∀ d ∈ (c.1 0).1, ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) (u : Fin 3 → ℂ) :
    chainAt hI γ ρ c (t, π') u = chainAt hI γ ρ c (t, π) u := by
  have hcell : cellAt c ((t, π') : Flag T) = cellAt c ((t, π) : Flag T) :=
    Sigma.ext rfl (heq_of_eq (cls_eq_of_step
      (Or.inl ⟨rfl, h⟩ : Step (c.1 0).1 ((t, π) : Flag T) (t, π'))).symm)
  funext p
  rw [chainAt, chainAt, hcell, corr_eq_of_sameTet hI γ ρ h]

include hρ in
/-- **Crossing a face** carries the coefficient by the matrix of the side. -/
theorem chainAt_crossFlag {n : ℕ} (c : Shape n) (h : 3 ∉ (c.1 0).1) (x : Flag T)
    (u : Fin 3 → ℂ) :
    chainAt hI γ ρ c x u = chainAt hI γ ρ c (crossFlag x)
      (Hyperbolic.adjointMatrixHom (V.sideMat x.1 (x.2 3)) *ᵥ u) := by
  have hcell : cellAt c (crossFlag x) = cellAt c x :=
    Sigma.ext rfl (heq_of_eq (cls_crossFlag h x))
  funext p
  rw [chainAt, chainAt, hcell, mulVec_mulVec, ← corr_crossFlag hI hρ h x]

/-- The loop along an edge of a simplex, in terms of the flag. -/
theorem edgeLoop_eq {n : ℕ} (c : Shape n) (x : Flag T) (i j : Fin (n + 1)) :
    (triangulation hI).edgeLoop (lifts γ) (number T ((cellAt c x).vertex i))
        (number T ((cellAt c x).vertex j)) =
      corrLoop hI γ (c.1 j) x * (corrLoop hI γ (c.1 i) x)⁻¹ := by
  classical
  set a := cellAt c x
  have hmem : ({number T (a.vertex i), number T (a.vertex j)} : Finset _) ∈ faces T :=
    mem_faces_of_subset _ ⟨n, a, rfl⟩ _ (Finset.insert_subset
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      (Finset.insert_nonempty _ _)
  let seg : Path (truncPoint c x (vertexWeights i)) (truncPoint c x (vertexWeights j)) :=
    { toFun := fun s => truncPoint c x
        ⟨(1 - (s : ℝ)) • (vertexWeights i).1 + (s : ℝ) • (vertexWeights j).1,
          convex_stdSimplex ℝ _ (vertexWeights i).2 (vertexWeights j).2 (sub_nonneg.2 s.2.2) s.2.1
            (sub_add_cancel _ _)⟩
      continuous_toFun :=
        (continuous_truncPoint c x).comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by congr 1; exact Subtype.ext (by simp)
      target' := by congr 1; exact Subtype.ext (by simp) }
  have hi := (vertex_eq_tetMap hI (c.1 i) x).trans
    (congrArg (tetMap T x.1) (truncPoint_vertexWeights c x i).symm)
  have hj := (vertex_eq_tetMap hI (c.1 j) x).trans
    (congrArg (tetMap T x.1) (truncPoint_vertexWeights c x j).symm)
  have hedge : Path.Homotopic.Quotient.mk ((triangulation hI).edgePath hmem) =
      (tetSeg T x.1 (truncPoint c x (vertexWeights i)) (truncPoint c x (vertexWeights j))).cast
        hi hj := by
    rw [← map_eq_tetSeg T seg]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
    show (triangulation hI).toHomeomorph _ = shapePoint c x _
    rw [← toHomeomorph_cellVec hI c x _ (Set.mem_biUnion ⟨n, a, rfl⟩
      (cellVec_mem_closedFace a (convex_stdSimplex ℝ _ (vertexWeights i).2 (vertexWeights j).2
        (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _))))]
    refine congrArg (triangulation hI).toHomeomorph (Subtype.ext ?_)
    show (1 - (s : ℝ)) • ((triangulation hI).complex.vertex _ : _ → ℝ) +
      (s : ℝ) • ((triangulation hI).complex.vertex _ : _ → ℝ) = cellVec a _
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
    funext k
    have hsingle : ∀ (r : ℝ) (i : Fin (n + 1)),
        r * (Pi.single (number T (a.vertex i)) (1 : ℝ) : _ → ℝ) k =
          ∑ y, if number T (a.vertex y) = k then r * (Pi.single i (1 : ℝ) : _ → ℝ) y else 0 := by
      intro r i
      rw [Fintype.sum_eq_single i fun y hy => by simp [Pi.single_eq_of_ne hy], Pi.single_apply]
      by_cases h : number T (a.vertex i) = k <;> simp [h, Ne.symm]
    show (1 - (s : ℝ)) * _ + (s : ℝ) * _ = _
    rw [hsingle, hsingle, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      split_ifs <;> simp [vertexWeights]
  rw [TriangulationB.edgeLoop, dif_pos hmem, hedge]
  -- both sides run out along one class, through the tetrahedron and back along the other
  have key : ∀ {p q : TuraevViro.truncatedTetrahedron (T.ideal x.1)} {u v : M}
      (hu : u = tetMap T x.1 p)
      (hv : v = tetMap T x.1 q) (A : Path.Homotopic.Quotient x₀ u)
      (B : Path.Homotopic.Quotient x₀ v),
      FundamentalGroup.fromPath ((A.trans ((tetSeg T x.1 p q).cast hu hv)).trans B.symm) =
        loopBetween (toPoint T γ x.1 q) B hv.symm *
          (loopBetween (toPoint T γ x.1 p) A hu.symm)⁻¹ := by
    intro p q u v hu hv A B
    subst hu hv
    rw [← loopBetween_symm, ← toPoint_trans_tetSeg T γ x.1 p q]
    simp only [loopBetween, Path.Homotopic.Quotient.cast_rfl_rfl, FundamentalGroup.mul_def]
    show (A.trans _).trans B.symm =
      (A.trans (toPoint T γ x.1 p).symm).trans
        (((toPoint T γ x.1 p).trans (tetSeg T x.1 p q)).trans B.symm)
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (toPoint T γ x.1 p).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hcong : ∀ {p p' : TuraevViro.truncatedTetrahedron (T.ideal x.1)} (e : p = p') {v : M}
      (h : tetMap T x.1 p = v) (h' : tetMap T x.1 p' = v) (A : Path.Homotopic.Quotient x₀ v),
      loopBetween (toPoint T γ x.1 p) A h = loopBetween (toPoint T γ x.1 p') A h' := by
    rintro p p' rfl v h h' A
    rfl
  exact (key hi hj _ _).trans (congrArg₂ (fun g g' => g * g'⁻¹)
    (hcong (truncPoint_vertexWeights c x j) _ (vertex_eq_tetMap hI (c.1 j) x).symm _)
    (hcong (truncPoint_vertexWeights c x i) _ (vertex_eq_tetMap hI (c.1 i) x).symm _))

/-- **The boundary of a simplex at a flag** is the alternating sum of its sides at the flag. -/
theorem twistedBoundary_mulVec_chainAt {n : ℕ} (c : Shape (n + 1)) (x : Flag T) (u : Fin 3 → ℂ) :
    (triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) n *ᵥ
        chainAt hI γ ρ c x u =
      ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) •
        chainAt hI γ ρ (c.select i.succAbove (Fin.strictMono_succAbove i)) x u := by
  classical
  set a := cellAt c x with ha
  have hmono := strictMono_number_vertex a
  let q₀ : (triangulation hI).Simplex n.succ := ⟨a.support, ⟨n + 1, a, rfl⟩, card_support a⟩
  funext p
  obtain ⟨p, k⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Fintype.sum_eq_single q₀ fun q hq => Finset.sum_eq_zero fun j _ => by
    simp [chainAt, show q.1 ≠ a.support from fun e => hq (Subtype.ext e), ← ha]]
  have htop : q₀.vertex 0 = number T (a.vertex 0) := orderEmbOfFin_support a 0
  simp only [TriangulationB.twistedBoundary, chainAt, q₀, ← ha, if_true]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  erw [htop]
  refine (Finset.sum_image hmono.injective.injOn).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have herase : (Finset.univ.image fun i => number T (a.vertex i)).erase (number T (a.vertex i)) =
      (cellAt (c.select i.succAbove (Fin.strictMono_succAbove i)) x).support := by
    ext v
    simp only [Cell.support, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, j, rfl⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) fun e => hv (by rw [e])
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨hmono.injective.ne (Fin.succAbove_ne i j), i.succAbove j, rfl⟩
  simp only [show a.support = Finset.univ.image fun i => number T (a.vertex i) from rfl, herase]
  by_cases hp : (cellAt (c.select i.succAbove (Fin.strictMono_succAbove i)) x).support = p.1
  · have hcount : ((Finset.univ.image fun i => number T (a.vertex i)).filter
        (· < number T (a.vertex i))).card = (i : ℕ) := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hmono.injective]
      convert Fin.card_Iio i using 2
      ext j
      simp [hmono.lt_iff_lt]
    have hbot : p.vertex 0 = number T (a.vertex (i.succAbove 0)) := by
      have : ∀ (s : Finset (Fin (numVertex T))) (h : s.card = n + 1),
          (cellAt (c.select i.succAbove (Fin.strictMono_succAbove i)) x).support = s →
            s.orderEmbOfFin h 0 = number T (a.vertex (i.succAbove 0)) := by
        rintro s h rfl
        exact orderEmbOfFin_support _ 0
      exact this _ p.2.2 hp
    simp only [if_pos hp, if_pos hp.symm, hcount]
    erw [hbot, edgeLoop_eq hI γ c x 0 (i.succAbove 0)]
    simp only [MonoidHom.comp_apply, map_mul, map_inv, Units.val_mul, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    show ((_ * _ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ (_ *ᵥ u)) k = _
    rw [mulVec_mulVec, mul_assoc, corr]
    simp [Shape.select, corr]
  · simp [if_neg hp, if_neg (Ne.symm hp)]

end SpineCalculus.OneLoop.Truncated

end
