/-
The dual graph of the tetrahedral sphere as a drawing in the cube and a graph in the 3-sphere.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.DefectTQFT.RTDefect.EquatorPush
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.DefectTQFT.RTDefect.TetrahedralDualGraph
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.SpaceChart

/-!
# The tetrahedral sphere's dual graph in the 3-sphere

An affine image of the unit sphere stands in the cube so that the four squares of the dual graph
of the tetrahedral sphere go upwards, and the inverse stereographic projection, which fixes the
unit sphere, takes it to the equator with its outward normal to the north.

## Main definitions

* `DefectTQFT.RTDefect.TetrahedralGraph.diagram`: the drawing in the cube, coloured by a
  Frobenius object.
* `DefectTQFT.RTDefect.TetrahedralGraph.cobordismGraph`: its image in the 3-sphere.

## Main results

* `DefectTQFT.RTDefect.TetrahedralGraph.figure_cobordismGraph`: the figure of that graph is the
  dual graph on the equator, framed along the normal, with the coproduct on positive triangles and
  the product on negative ones.
-/

open CategoryTheory MonoidalCategory Manifold Module Set RibbonGraphB
open scoped Manifold ContDiff MonObj ComonObj

noncomputable section

universe v u

namespace DefectTQFT.RTDefect.TetrahedralGraph

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The differential of the inclusion of the sphere in space. -/
abbrev spaceDifferential (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TangentSpace (𝓡 2) p →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    EuclideanSpace ℝ (Fin 3)) p

/-- The linear part of the placement of space in the cube. -/
def cubeLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (1 / 8 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).prod ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod
    (-EuclideanSpace.proj (𝕜 := ℝ) 0 - (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2))

/-- Its values. -/
theorem cubeLinear_apply (u : EuclideanSpace ℝ (Fin 3)) :
    cubeLinear u = (u 1 / 8, u 0 / 8, (-u 0 - 2 * u 2) / 8) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [cubeLinear] <;> ring

/-- The centre of the cube. -/
abbrev cubeCentre : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2)

/-- The placement of space in the cube. -/
def toCube (u : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  cubeCentre + cubeLinear u

/-- It is smooth. -/
theorem contDiff_toCube : ContDiff ℝ ∞ toCube :=
  contDiff_const.add cubeLinear.contDiff

/-- The inverse of its linear part. -/
def spaceLinear : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((8 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-4 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

/-- The way back from the cube to space. -/
def ofCube (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (spaceLinear (p - cubeCentre))

/-- The values of the inverse. -/
theorem spaceLinear_apply (p : ℝ × ℝ × ℝ) :
    spaceLinear p = (8 * p.2.1, 8 * p.1, -4 * (p.2.2 + p.2.1)) := by
  simp [spaceLinear]
  ring

/-- It undoes the placement. -/
theorem ofCube_toCube (u : EuclideanSpace ℝ (Fin 3)) : ofCube (toCube u) = u := by
  rw [ofCube, toCube, add_sub_cancel_left, cubeLinear_apply, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [spaceLinear] <;> ring

/-- The placement is injective. -/
theorem injective_toCube : Function.Injective toCube := fun u v h => by
  rw [← ofCube_toCube u, h, ofCube_toCube]

/-- The linear part is injective. -/
theorem injective_cubeLinear : Function.Injective cubeLinear := fun _ _ h =>
  injective_toCube (congrArg (cubeCentre + ·) h)

/-- The unit sphere goes into the open cube. -/
theorem toCube_mem_openCube (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    toCube p.1 ∈ openCube := by
  have hn : (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
    rw [← Knot.norm_sq_eq_sum_three, mem_sphere_zero_iff_norm.1 p.2, one_pow]
  simp only [toCube, cubeLinear_apply, openCube, openSquare, cubeCentre, Prod.mk_add_mk,
    Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2), sq_nonneg (p.1 0 + 1),
      sq_nonneg (p.1 0 - 1), sq_nonneg (p.1 2 + 1), sq_nonneg (p.1 2 - 1), sq_nonneg (p.1 1 + 1),
      sq_nonneg (p.1 1 - 1)]

/-- The triangle of a coupon. -/
def triangleOf : Fin 4 → Fin 4 × Fin 4 × Fin 4 :=
  ![(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]

/-- The edge of a ribbon. -/
def edgeOf : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The square of a coupon on the sphere. -/
def squareOf (c : Fin 4) : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2

/-- The segment of a ribbon on the sphere. -/
def coreOf (r : Fin 6) : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  core (edgeOf r).1 (edgeOf r).2

/-- The vertices of a triangle are in order. -/
theorem triangleOf_lt : ∀ c, (triangleOf c).1 < (triangleOf c).2.1 ∧
    (triangleOf c).2.1 < (triangleOf c).2.2 := by decide

/-- The ends of an edge are in order. -/
theorem edgeOf_lt : ∀ r, (edgeOf r).1 < (edgeOf r).2 := by decide

/-- Different ribbons cross different edges. -/
theorem edgeOf_injective : Function.Injective edgeOf := by decide

/-- Every edge has its ribbon. -/
theorem exists_edgeOf : ∀ i j : Fin 4, i < j → ∃ r, edgeOf r = (i, j) := by decide

/-- Different coupons have different triangles. -/
theorem triangleOf_faces_injective : ∀ c c' : Fin 4,
    ({(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2} : Finset (Fin 4)) =
      {(triangleOf c').1, (triangleOf c').2.1, (triangleOf c').2.2} → c = c' := by decide

/-- The combinatorics of the dual graph: at a positive triangle one ribbon comes in and two go
out, at a negative one two come in and one goes out. -/
abbrev graph : RibbonGraphB where
  ribbons := 6
  coupons := 4
  dir _ := true
  annular _ := false
  legs c top := ![![[(4, true)], [(5, false), (3, false)]],
    ![[(5, true), (1, true)], [(2, false)]],
    ![[(2, true)], [(4, false), (0, false)]],
    ![[(3, true), (0, true)], [(1, false)]]] c (if top then 1 else 0)
  legs_nodup := by decide
  legs_disjoint c top c' top' h a := by
    revert h
    revert a
    revert c top c' top'
    decide
  annular_not_leg _ _ _ _ h := Bool.noConfusion h

/-- The positions of the legs along the bases. -/
def legPosition (c : Fin 4) (top : Bool) : List ℝ :=
  ![![[1 / 2], [1 / 5, 4 / 5]], ![[1 / 2, 4 / 5], [2 / 7]], ![[5 / 7], [1 / 5, 1 / 2]],
    ![[1 / 5, 4 / 5], [1 / 2]]] c (if top then 1 else 0)

/-- Each end of a ribbon is attached to a base of a square, crossing it upwards. -/
theorem legs_attachedTo (c : Fin 4) (top : Bool) :
    List.Forall₂ (fun b x => b.2 = !top ∧ x ∈ Ioo (0 : ℝ) 1 ∧
        Attached (edgeOf b.1).1 (edgeOf b.1).2 (triangleOf c).1 (triangleOf c).2.1
          (triangleOf c).2.2 (level b.2) x (level top))
      (graph.legs c top) (legPosition c top) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := attached
  have two : ∀ {R : Fin 6 × Bool → ℝ → Prop} {b b' : Fin 6 × Bool} {x x' : ℝ}, R b x → R b' x' →
      List.Forall₂ R [b, b'] [x, x'] := fun h h' => .cons h (.cons h' .nil)
  fin_cases c <;> cases top
  · exact .cons ⟨rfl, by norm_num, h1⟩ .nil
  · exact two ⟨rfl, by norm_num, h2⟩ ⟨rfl, by norm_num, h3⟩
  · exact two ⟨rfl, by norm_num, h5⟩ ⟨rfl, by norm_num, h6⟩
  · exact .cons ⟨rfl, by norm_num, h4⟩ .nil
  · exact .cons ⟨rfl, by norm_num, h7⟩ .nil
  · exact two ⟨rfl, by norm_num, h8⟩ ⟨rfl, by norm_num, h9⟩
  · exact two ⟨rfl, by norm_num, h11⟩ ⟨rfl, by norm_num, h12⟩
  · exact .cons ⟨rfl, by norm_num, h10⟩ .nil

/-- The ends are all attached. -/
theorem exists_leg : ∀ b : Fin 6 × Bool, ∃ c top, b ∈ graph.legs c top := by decide

/-- Equal points of two squares belong to one coupon. -/
theorem eq_of_squareOf_eq {c c' : Fin 4} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : squareOf c q = squareOf c' q') : c = c' := by
  obtain ⟨y, hy, e⟩ := square_mem_face (triangleOf_lt c).1 (triangleOf_lt c).2 hq.1 hq.2
  obtain ⟨y', hy', e'⟩ := square_mem_face (triangleOf_lt c').1 (triangleOf_lt c').2 hq'.1 hq'.2
  obtain rfl := (sphereTriangulation 2).toHomeomorph.injective (e.trans (h.trans e'.symm))
  exact triangleOf_faces_injective c c' (Finset.ext fun i => (hy i).symm.trans (hy' i))

/-- A member of the first of two related lists has a partner. -/
theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {a : α} (ha : a ∈ l) : ∃ b, b ∈ m ∧ R a b := by
  induction h with
  | nil => exact absurd ha List.not_mem_nil
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · exact (ih ha).imp fun _ hb => ⟨List.mem_cons_of_mem _ hb.1, hb.2⟩

/-- The position in space of a segment. -/
def spaceCore (r : Fin 6) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (coreOf r s : EuclideanSpace ℝ (Fin 3))

/-- The position in space of a square. -/
def spaceSquare (c : Fin 4) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (squareOf c q : EuclideanSpace ℝ (Fin 3))

/-- A segment in space is smooth. -/
theorem contDiff_spaceCore (r : Fin 6) : ContDiff ℝ ∞ (spaceCore r) :=
  (contMDiff_coe_sphere.comp (contMDiff_core (edgeOf r).1 (edgeOf r).2)).contDiff

/-- A square in space is smooth. -/
theorem contDiff_spaceSquare (c : Fin 4) : ContDiff ℝ ∞ (spaceSquare c) :=
  (contMDiff_coe_sphere.comp (contMDiff_square (triangleOf c).1 (triangleOf c).2.1
    (triangleOf c).2.2)).contDiff

/-- The velocity of a segment in space. -/
theorem deriv_spaceCore (r : Fin 6) (s : ℝ) :
    deriv (spaceCore r) s =
      spaceDifferential (coreOf r s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (coreOf r) s (1 : ℝ)) :=
  fderiv_apply_one_eq_deriv.symm.trans (fderiv_coe_sphere_comp_apply 2
    (((contMDiff_core (edgeOf r).1 (edgeOf r).2) s).mdifferentiableAt (by simp)) _)

/-- The partial derivatives of a square in space. -/
theorem fderiv_spaceSquare (c : Fin 4) (q v : ℝ × ℝ) :
    fderiv ℝ (spaceSquare c) q v =
      spaceDifferential (squareOf c q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (squareOf c) q v) :=
  fderiv_coe_sphere_comp_apply 2
    (((contMDiff_square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2)
      q).mdifferentiableAt (by simp)) _

/-- The velocity in the cube of a segment. -/
theorem deriv_strand (r : Fin 6) (s : ℝ) :
    deriv (fun s => toCube (spaceCore r s)) s = cubeLinear (deriv (spaceCore r) s) :=
  ((cubeLinear.hasFDerivAt.comp_hasDerivAt s
    ((contDiff_spaceCore r).differentiable (by simp) s).hasDerivAt).const_add cubeCentre).deriv

/-- The partial derivatives in the cube of a square. -/
theorem fderiv_plaque (c : Fin 4) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => toCube (spaceSquare c q)) q v =
      cubeLinear (fderiv ℝ (spaceSquare c) q v) := by
  have h : HasFDerivAt (fun q => toCube (spaceSquare c q)) _ q :=
    (cubeLinear.hasFDerivAt.comp q
      ((contDiff_spaceSquare c).differentiable (by simp) q).hasFDerivAt).const_add cubeCentre
  rw [h.fderiv]
  rfl

/-- The differential in space at equal points. -/
theorem spaceDifferential_congr {p p' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : p = p')
    {z z' : EuclideanSpace ℝ (Fin 2)} (hz : z = z') :
    spaceDifferential p z = spaceDifferential p' z' := by
  subst h hz
  rfl

/-- A differential in space is orthogonal to the point. -/
theorem inner_spaceDifferential (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) p) : inner ℝ p.1 (spaceDifferential p v) = (0 : ℝ) := by
  have h : (spaceDifferential p v : EuclideanSpace ℝ (Fin 3)) ∈
      (spaceDifferential p).toLinearMap.range := ⟨v, rfl⟩
  rw [spaceDifferential, range_mvfderiv_subtypeVal] at h
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

/-- The square of a coupon, read in space, as the normalised point. -/
theorem spaceSquare_eq (c : Fin 4) (q : ℝ × ℝ) :
    spaceSquare c q =
      ‖simplexPoint 2 (squareCoord (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q)‖⁻¹ •
        simplexPoint 2 (squareCoord (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q) :=
  coe_sphereTriangulationMap (simplexPoint_squareCoord_ne_zero _ _ _ q)

/-- The upward derivative of a square in space. -/
theorem exists_fderiv_spaceSquare (c : Fin 4) (q v : ℝ × ℝ) :
    let y := squareCoord (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q
    let w := simplexPoint 2 (v.1 • (squareFrame (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2).2.1 + v.2 • (squareFrame (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2).2.2)
    ∃ ν : ℝ, ν * inner ℝ (simplexPoint 2 y) (simplexPoint 2 y) = inner ℝ (simplexPoint 2 y) w ∧
      fderiv ℝ (spaceSquare c) q v = ‖simplexPoint 2 y‖⁻¹ • (w - ν • simplexPoint 2 y) := by
  intro y w
  have hy : simplexPoint 2 y ≠ 0 := simplexPoint_squareCoord_ne_zero _ _ _ q
  obtain ⟨ν, hν⟩ := exists_fderiv_coe hy (v.1 • (squareFrame (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2).2.1 + v.2 • (squareFrame (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2).2.2)
  have hd : fderiv ℝ (spaceSquare c) q v = ‖simplexPoint 2 y‖⁻¹ • (w - ν • simplexPoint 2 y) := by
    refine Eq.trans ?_ hν
    have hout := ((contMDiff_coe_sphere.contMDiffAt.comp y
      ((contMDiffOn_sphereTriangulationMap (n := 2)).contMDiffAt
        ((isOpen_ne.preimage (simplexPoint 2).continuous).mem_nhds hy))).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).differentiableAt.hasFDerivAt
    exact congrArg (fun L => L v)
      (hout.comp q (hasFDerivAt_squareCoord _ _ _ q)).fderiv
  refine ⟨ν, ?_, hd⟩
  have hzero : inner ℝ (spaceSquare c q) (fderiv ℝ (spaceSquare c) q v) = (0 : ℝ) := by
    rw [fderiv_spaceSquare]
    exact inner_spaceDifferential _ _
  rw [hd, spaceSquare_eq, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right] at hzero
  have hn : ‖simplexPoint 2 y‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hy)
  have := (mul_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hn)).resolve_left hn
  linarith

/-- A square goes upwards in the cube. -/
theorem plaque_upward (c : Fin 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => toCube (spaceSquare c q)) q (0, 1)).2.2 := by
  obtain ⟨ν, hν, hd⟩ := exists_fderiv_spaceSquare c q (0, 1)
  rw [fderiv_plaque]
  rw [hd, map_smul, cubeLinear_apply]
  have hy : simplexPoint 2 (squareCoord (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q)
      ≠ 0 := simplexPoint_squareCoord_ne_zero _ _ _ q
  refine mul_pos (inv_pos.2 (norm_pos_iff.2 hy)) (div_pos ?_ (by norm_num))
  refine (mul_pos_iff_of_pos_right (real_inner_self_pos.2 hy)).1 ?_
  set y := simplexPoint 2 (squareCoord (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q)
    with hydef
  set w := simplexPoint 2 (((0, 1) : ℝ × ℝ).1 • (squareFrame (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2).2.1 + ((0, 1) : ℝ × ℝ).2 • (squareFrame (triangleOf c).1
        (triangleOf c).2.1
      (triangleOf c).2.2).2.2) with hwdef
  have e : (-(w - ν • y) 0 - 2 * (w - ν • y) 2) * inner ℝ y y =
      (-w 0 - 2 * w 2) * inner ℝ y y - inner ℝ y w * (-y 0 - 2 * y 2) := by
    rw [← hν]
    simp
    ring
  rw [e]
  clear e hd hν ν hy
  obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hq
  simp only [hydef, hwdef, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, simplexPoint_coord]
  fin_cases c <;>
    simp [triangleOf, squareCoord, squareFrame] <;>
    nlinarith [mul_nonneg h10 h20, mul_nonneg (sub_nonneg.2 h11) (sub_nonneg.2 h21),
      mul_nonneg h10 (sub_nonneg.2 h21), mul_nonneg (sub_nonneg.2 h11) h20,
      sq_nonneg q.1, sq_nonneg q.2, sq_nonneg (q.1 - 1), sq_nonneg (q.2 - 1)]

/-- The front of a square is outside the sphere. -/
theorem det3_plaque_pos (c : Fin 4) (q : ℝ × ℝ) :
    0 < det3 (fderiv ℝ (fun q => toCube (spaceSquare c q)) q (1, 0))
      (fderiv ℝ (fun q => toCube (spaceSquare c q)) q (0, 1)) (cubeLinear (spaceSquare c q)) := by
  rw [fderiv_plaque, fderiv_plaque]
  obtain ⟨ν₀, -, h0⟩ := exists_fderiv_spaceSquare c q (1, 0)
  obtain ⟨ν₁, -, h1⟩ := exists_fderiv_spaceSquare c q (0, 1)
  rw [h0, h1, spaceSquare_eq]
  have e : ∀ (a s t : ℝ) (u v y : EuclideanSpace ℝ (Fin 3)),
      det3 (cubeLinear (a • (u - s • y))) (cubeLinear (a • (v - t • y))) (cubeLinear (a • y)) =
        a ^ 3 * det3 (cubeLinear u) (cubeLinear v) (cubeLinear y) := fun a s t u v y => by
    simp [det3, cubeLinear_apply]
    ring
  rw [e]
  refine mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (simplexPoint_squareCoord_ne_zero
    (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q))) 3) ?_
  fin_cases c <;>
    simp [det3, cubeLinear_apply, triangleOf, simplexPoint_coord, squareCoord, squareFrame] <;>
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours: `A` on the ribbons, the coproduct on the squares of positive triangles and the
product on those of negative ones. -/
def colouring (A : C) [FrobeniusObj A] : graph.Colouring C where
  ribbon _ := A
  coupon c :=
    match c with
    | 0 => Δ[A]
    | 1 => μ[A]
    | 2 => Δ[A]
    | 3 => μ[A]

/-- The dual graph of the tetrahedral sphere, drawn in the cube. -/
def diagram (A : C) [FrobeniusObj A] :
    Diagram (Boundary.empty : Boundary C) (Boundary.empty : Boundary C) where
  graph := graph
  colouring := colouring A
  strand r s := toCube (spaceCore r s)
  framing r s := cubeLinear (spaceCore r s)
  plaque c q := toCube (spaceSquare c q)
  boundary_covered top a ha := by cases top <;> exact (Set.notMem_empty a ha).elim
  plaque_upward c q hq := plaque_upward c hq
  strand_contDiff r := contDiff_toCube.comp (contDiff_spaceCore r)
  framing_contDiff r := cubeLinear.contDiff.comp (contDiff_spaceCore r)
  plaque_contDiff c := contDiff_toCube.comp (contDiff_spaceSquare c)
  framing_independent r s _ := by
    rw [deriv_strand]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have h0 := injective_cubeLinear (hab.trans (map_zero cubeLinear).symm)
    have hb : b = 0 := by
      have h1 := congrArg (inner ℝ (spaceCore r s)) h0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, deriv_spaceCore, spaceCore,
        inner_spaceDifferential, mem_sphere_zero_iff_norm.1 (coreOf r s).2] at h1
      simpa using h1
    subst hb
    rw [zero_smul, add_zero] at h0
    refine ⟨(smul_eq_zero.1 h0).resolve_right fun h => (core_regular (edgeOf_lt r)).2 s
      (injective_mvfderiv_subtypeVal_sphere (coreOf r s)
        (((deriv_spaceCore r s).symm.trans h).trans (map_zero _).symm)), rfl⟩
  plaque_immersion c q _ := by
    intro v w h
    rw [fderiv_plaque, fderiv_plaque] at h
    replace h := (fderiv_spaceSquare c q v).symm.trans
      ((injective_cubeLinear h).trans (fderiv_spaceSquare c q w))
    obtain ⟨Aq, hA, -⟩ := preservesAt_square (triangleOf_lt c).1 (triangleOf_lt c).2 q
      (by simp [Module.finrank_prod])
    exact Aq.injective ((hA v).trans
      ((injective_mvfderiv_subtypeVal_sphere _ h).trans (hA w).symm))
  annular_periodic r hr := Bool.noConfusion hr
  strand_injective r r' s s' hs hs' h := by
    have h' : coreOf r s = coreOf r' s' := Subtype.ext (injective_toCube h)
    obtain ⟨e1, e2⟩ := edge_eq_of_core_eq (edgeOf_lt r) (edgeOf_lt r') hs hs' h'
    obtain rfl := edgeOf_injective (Prod.ext e1 e2)
    exact ⟨rfl, Or.inl ((core_regular (edgeOf_lt r)).1 h')⟩
  plaque_injective c c' q q' hq hq' h := by
    have h' : squareOf c q = squareOf c' q' := Subtype.ext (injective_toCube h)
    obtain rfl := eq_of_squareOf_eq hq hq' h'
    exact ⟨rfl, square_injective (triangleOf_lt c).1 (triangleOf_lt c).2 h'⟩
  strand_plaque r c s q hs hq h := by
    have h' : coreOf r s = squareOf c q := Subtype.ext (injective_toCube h)
    obtain ⟨e, rfl⟩ : ∃ e, s = level e := by
      rcases eq_end_of_core_eq_square (edgeOf_lt r) (triangleOf_lt c).1 (triangleOf_lt c).2 hs
        hq.1 hq.2 h' with rfl | rfl
      · exact ⟨false, by simp [level]⟩
      · exact ⟨true, by simp [level]⟩
    obtain ⟨c', top, hb⟩ := exists_leg (r, e)
    obtain ⟨x, -, hx⟩ := forall₂_exists_of_mem (legs_attachedTo c' top) hb
    obtain ⟨-, hxI, hpt, -⟩ := hx
    have hq' : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
      ⟨⟨hxI.1.le, hxI.2.le⟩, by cases top <;> simp [level]⟩
    have e2 : squareOf c q = squareOf c' (x, level top) := h'.symm.trans hpt
    obtain rfl := eq_of_squareOf_eq hq hq' e2
    exact ⟨e, top, hb, rfl,
      congrArg Prod.snd (square_injective (triangleOf_lt c).1 (triangleOf_lt c).2 e2)⟩
  legs_attached c top := by
    refine ⟨legPosition c top, ?_, ?_, (legs_attachedTo c top).imp fun b x ⟨he, _, hb⟩ => ?_⟩
    · fin_cases c <;> cases top <;> simp [legPosition, List.sortedLT_iff_pairwise] <;> norm_num
    · fin_cases c <;> cases top <;> simp [legPosition] <;> norm_num
    · obtain ⟨hpt, u, w, hw, hv⟩ := hb
      refine ⟨congrArg (fun p => toCube (Subtype.val p)) hpt, ?_, ?_⟩
      · have hd : deriv (spaceCore b.1) (level b.2) =
            u • fderiv ℝ (spaceSquare c) (x, level top) (1, 0) +
              w • fderiv ℝ (spaceSquare c) (x, level top) (0, 1) := by
          rw [deriv_spaceCore, fderiv_spaceSquare, fderiv_spaceSquare]
          refine (spaceDifferential_congr hpt hv).trans ?_
          rw [map_add, map_smul, map_smul]
          rfl
        refine ⟨-outward b.2 * u, w, hw, ?_⟩
        rw [deriv_strand, fderiv_plaque, fderiv_plaque, hd, map_add, map_smul, map_smul, he]
        cases top <;> simp [outward]
      · dsimp only
        rw [show spaceCore b.1 (level b.2) = spaceSquare c (x, level top) from
          congrArg Subtype.val hpt]
        exact det3_plaque_pos c _
  strand_mem_openCube r s _ _ := toCube_mem_openCube _
  plaque_mem_openCube c q _ := toCube_mem_openCube _
  free_end b hb := by
    obtain ⟨c, top, h⟩ := exists_leg b
    exact absurd h (hb.2 c top)

/-- The placement of the cube in the 3-sphere: back to space and up by the inverse stereographic
projection. -/
def placement (p : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  ModelChange.equiv (EuclideanHalfSpace.expChart 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (chartAt_mem_source_expChart 3 _) (Knot.stereoInv (ofCube p))

/-- The return to space is smooth. -/
theorem contDiff_spaceLinear : ContDiff ℝ ∞ fun p => spaceLinear (p - cubeCentre) :=
  spaceLinear.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The way back to space is injective. -/
theorem injective_ofCube : Function.Injective ofCube := fun p q h => by
  have h1 := injective_ofCoords3 h
  simp [spaceLinear, Prod.ext_iff] at h1
  obtain ⟨a, b, c⟩ := h1
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- The linear way back to space preserves orientation. -/
theorem preserves_spaceLinear :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      fun p => spaceLinear (p - cubeCentre) := fun x => by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Basis.ofEquivFun spaceCoord) (Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hd : HasFDerivAt (fun p => spaceLinear (p - cubeCentre)) spaceLinear x :=
    spaceLinear.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const cubeCentre)
  have hv : ∀ v : ℝ × ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun p => spaceLinear (p - cubeCentre)) x v = spaceLinear v := fun v => by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  refine lt_of_lt_of_eq (show (0 : ℝ) < 256 by norm_num) (Eq.symm ?_)
  refine (congrArg (Basis.ofEquivFun spaceCoord).det (funext fun i => hv _)).trans ?_
  have hb : ∀ i, Basis.ofEquivFun spaceCoord i =
      (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] : Fin 3 → ℝ × ℝ × ℝ) i := fun i => by
    rw [Basis.coe_ofEquivFun]
    fin_cases i <;> simp [spaceCoord]
  have hc : (fun i => spaceLinear (Basis.ofEquivFun spaceCoord i)) =
      (![(0, 8, 0), (8, 0, -4), (0, 0, -4)] : Fin 3 → ℝ × ℝ × ℝ) := funext fun i => by
    rw [hb, spaceLinear_apply]
    fin_cases i <;> simp
  refine (congrArg (Basis.ofEquivFun spaceCoord).det hc).trans ?_
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, spaceCoord]
  norm_num

/-- The placement is smooth. -/
theorem contMDiff_placement :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ placement := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact (OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).contMDiff.comp
    (contMDiff_stereoInv_ofCoords3.comp contDiff_spaceLinear.contMDiff)

/-- The placement is injective. -/
theorem injective_placement : Function.Injective placement :=
  (ModelChange.equiv _ _ _).injective.comp (Knot.stereoInv_injective.comp injective_ofCube)

/-- The placement preserves orientation. -/
theorem preservesAt_placement (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.sphere 2).orientation placement p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact (ModelChange.preservesAt_equiv_comp_iff _ _
    ((contMDiff_stereoInv_ofCoords3.comp contDiff_spaceLinear.contMDiff) p |>.mdifferentiableAt
      (by simp))).2
    ((preserves_stereoInv_ofCoords3 _).comp (preserves_spaceLinear p)
      (contMDiff_stereoInv_ofCoords3.mdifferentiableAt (by simp))
      (contDiff_spaceLinear.contMDiff.mdifferentiableAt (by simp)))

/-- The growth of the radius along the normal of the equator. -/
def radius (t : ℝ) : ℝ :=
  t + √(1 + t ^ 2)

/-- It starts at `1` with velocity `1`. -/
theorem hasDerivAt_radius : radius 0 = 1 ∧ HasDerivAt radius 1 0 := by
  refine ⟨by simp [radius], ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) 0 0 := by
    simpa using h1.sqrt (by norm_num)
  have h3 : HasDerivAt (fun t : ℝ => t + √(1 + t ^ 2)) (1 + 0) 0 := (hasDerivAt_id' (0 : ℝ)).add h2
  rw [add_zero] at h3
  exact h3

/-- The radius of a push is the stereographic one. -/
theorem stereoInv_radius_smul (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    Knot.stereoInv (radius t • u.1) = equatorPush (u, t) := by
  have hS : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hs : ‖radius t • u.1‖ ^ 2 = radius t ^ 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hn : ‖equatorInclusion u.1 + t • northPole‖ = √(1 + t ^ 2) := by
    obtain ⟨a, b, c, d⟩ := equatorInclusion_apply u.1
    rw [← Real.sqrt_sq (norm_nonneg (equatorInclusion u.1 + t • northPole)),
      Knot.norm_sq_eq_sum_four]
    congr 1
    have h1 := Knot.norm_sq_eq_sum_three u.1
    rw [hu, one_pow] at h1
    simp [a, b, c, d]
    linarith
  refine Subtype.ext ?_
  rw [coe_equatorPush, hn, Knot.stereoInv_apply, hs]
  obtain ⟨a, b, c, d⟩ := equatorInclusion_apply u.1
  have hr : radius t ^ 2 + 1 = 2 * √(1 + t ^ 2) * radius t := by
    rw [radius]; ring_nf; rw [hS2]; ring
  have hr' : radius t ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
  have hr2 : radius t ^ 2 - 1 = 2 * t * radius t := by
    rw [radius]; ring_nf; rw [hS2]; ring
  ext i
  fin_cases i <;> simp [a, b, c, d, hr, hr2] <;> field_simp

/-- The push of the equator is the placement of a ray in the cube. -/
theorem equatorThickening_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    equatorThickening (u, t) = placement (toCube (radius t • u.1)) := by
  rw [placement, ofCube_toCube, stereoInv_radius_smul]
  rfl

/-- A curve in the placed cube. -/
theorem mfderiv_placement_comp {g : ℝ → ℝ × ℝ × ℝ} {x : ℝ} {g' : ℝ × ℝ × ℝ}
    (hg : HasDerivAt g g' x) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => placement (g r)) x (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (g x) g' := by
  have h := ((contMDiff_placement (g x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    hg.hasFDerivAt.hasMFDerivAt
  exact ((congrArg (fun L => L (1 : ℝ)) h.mfderiv).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (g x)) (one_smul ℝ g')))

/-- The segments on the equator in the placed cube. -/
theorem equatorThickening_core (r : Fin 6) :
    (fun s => equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, 0)) =
      fun s => placement (toCube (spaceCore r s)) := by
  funext s
  rw [equatorThickening_eq, hasDerivAt_radius.1, one_smul]
  rfl

/-- The squares on the equator in the placed cube. -/
theorem equatorThickening_square (c : Fin 4) :
    (fun q : unitSquare => equatorThickening
        (square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q, 0)) =
      placement ∘ unitSquare.domRestrict fun q => toCube (spaceSquare c q) := by
  funext q
  rw [equatorThickening_eq, hasDerivAt_radius.1, one_smul]
  rfl

/-- The velocity of a segment on the equator. -/
theorem mfderiv_equatorThickening_core (r : Fin 6) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, 0)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (toCube (spaceCore r s))
        (deriv (fun s => toCube (spaceCore r s)) s) := by
  rw [equatorThickening_core]
  exact mfderiv_placement_comp
    (((contDiff_toCube.comp (contDiff_spaceCore r)).differentiable (by simp)) s).hasDerivAt

/-- The normal of the equator. -/
theorem mfderiv_equatorThickening_normal (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => equatorThickening (u, t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (toCube u.1) (cubeLinear u.1) := by
  have h0 : toCube (radius 0 • u.1) = toCube u.1 := by rw [hasDerivAt_radius.1, one_smul]
  have hg : HasDerivAt (fun t => toCube (radius t • u.1)) (cubeLinear u.1) 0 := by
    have h1 := (cubeLinear.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_radius.2.smul_const u.1)).const_add cubeCentre
    simpa [toCube, Function.comp_def] using h1
  rw [funext (equatorThickening_eq u)]
  refine (mfderiv_placement_comp hg).trans ?_
  rw [h0]

/-- The sign of the triangle of a coupon, from its determinant. -/
theorem hasSimplexSign_triangleOf (c : Fin 4) :
    ∃ σ : ℤˣ, HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2)
        ![(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2] σ ∧
      (σ = 1 ↔ c = 0 ∨ c = 2) := by
  have hdet : ∀ c : Fin 4,
      if c = 0 ∨ c = 2 then
        0 < facetDet ![(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2]
      else facetDet ![(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2] < 0 := by
    simp only [facetDet]
    decide +kernel
  have hinj : Function.Injective ![(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2] := by
    revert c; decide
  by_cases h : c = 0 ∨ c = 2
  · refine ⟨1, ?_, by simp [h]⟩
    have hd := hdet c
    rw [if_pos h] at hd
    exact (Set.ext_iff.1 (setOf_isPositiveOrdering_sphereTriangulation (sphereOrientation 2)
      (π := id) Function.injective_id (Φ := id) (fun _ _ => Iff.rfl) (Homeomorph.refl _)
      fun _ => rfl) _).2 ⟨hinj, hd⟩
  · refine ⟨-1, ?_, by simp [h]⟩
    have hd := hdet c
    rw [if_neg h] at hd
    unfold HasSimplexSign
    rw [if_neg (by decide)]
    exact isPositiveOrdering_neg_sphere hinj hd

/-- The colour of a coupon is fixed by the sign. -/
theorem colouring_coupon (A : C) [FrobeniusObj A] (c : Fin 4) :
    Arrow.mk ((colouring A).coupon c) =
      if c = 0 ∨ c = 2 then Arrow.mk Δ[A] else Arrow.mk μ[A] := by
  fin_cases c <;> rfl

/-- The image of the drawing as a graph in the 3-sphere. -/
def cobordismGraph (A : C) [FrobeniusObj A] :
    DGGPR.CobordismGraph (C := C) (S := DGGPR.DecoratedSurface.empty)
      (S' := DGGPR.DecoratedSurface.empty)
      (BordismB.sphere 2) where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := diagram A
  nhd := univ
  chart _ := placement
  isOpen_nhd := isOpen_univ
  support_subset_nhd := subset_univ _
  contMDiffOn_chart _ := contMDiff_placement.contMDiffOn
  injOn_chart _ := injective_placement.injOn
  preservesAt_chart _ p _ := preservesAt_placement p
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := (Set.notMem_empty p hp).elim

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of a ribbon of the drawing, placed, with its tangent and framing. -/
theorem placed_point (A : C) (r : Fin 6) (s a b c : ℝ) :
    (⟨placement (toCube (spaceCore r s)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (toCube (spaceCore r s))
        ((a * 1) • deriv (fun s => toCube (spaceCore r s)) s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (toCube (spaceCore r s))
        (b • cubeLinear (spaceCore r s) + c • deriv (fun s => toCube (spaceCore r s)) s), A⟩ :
      Σ x : (BordismB.sphere 2).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
    ⟨equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, 0),
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 t, 0)) s 1,
      b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, t)) 0 1 +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 t, 0)) s 1, A⟩ := by
  refine sigma_tangent_ext (congrFun (equatorThickening_core r) s).symm ?_
  set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) placement (toCube (spaceCore r s))
  have e1 := mfderiv_equatorThickening_core r s
  have e2 := mfderiv_equatorThickening_normal (core (edgeOf r).1 (edgeOf r).2 s)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact (congrArg (fun t : ℝ => L (t • _)) (mul_one a)).trans
      ((map_smul L a _).trans (congrArg (a • ·) e1.symm))
  · exact (map_add L _ _).trans (congrArg₂ (· + ·)
      ((map_smul L b _).trans (congrArg (b • ·) e2.symm))
      ((map_smul L c _).trans (congrArg (c • ·) e1.symm)))

/-- A placed square of the drawing is that of the equator. -/
theorem sameCoupon_square (c : Fin 4) {w : unitSquare → (BordismB.sphere 2).carrier} :
    IsSameCoupon (placement ∘ unitSquare.domRestrict fun q => toCube (spaceSquare c q)) w ↔
      IsSameCoupon (fun q : unitSquare => equatorThickening
        (square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q, 0)) w := by
  rw [equatorThickening_square]

/-- Its figure: the dual graph of the tetrahedral sphere on the equator, framed along the normal,
with the coproduct on the positive triangles and the product on the negative ones. -/
theorem figure_cobordismGraph (A : C) [FrobeniusObj A] :
    (cobordismGraph A).figure.1 =
      {z | ∃ i j : Fin 4, i < j ∧ ({i, j} : Finset (Fin 4)) ∈ (sphereTriangulation 2).faces ∧
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ⟨equatorThickening (core i j s, 0),
            a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => equatorThickening (core i j r, 0)) s 1,
            b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => equatorThickening (core i j s, r)) 0 1 +
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => equatorThickening (core i j r, 0)) s 1,
            A⟩} ∧
    (cobordismGraph A).figure.2 =
      {w | ∃ i j l : Fin 4, ∃ σ, (i < j ∧ j < l ∧
          HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) ![i, j, l] σ) ∧
        IsSameCoupon (fun q : unitSquare => equatorThickening (square i j l q, 0)) w.1 ∧
          w.2 = if σ = 1 then Arrow.mk Δ[A] else Arrow.mk μ[A]} := by
  have e : (cobordismGraph A).figure = Figure.image (𝓡∂ (2 + 1)) placement
      ({z ∈ (diagram A).figure.1 | z.1 ∈ openCube}, (diagram A).figure.2) :=
    iSup_pos (f := fun _ => _) univ_nonempty
  rw [e]
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, -⟩, rfl⟩
      refine ⟨_, _, edgeOf_lt r, ?_, s, hs, a, ha, b, hb, c, ?_⟩
      · exact ⟨Finset.insert_nonempty _ _, (by decide : ∀ r : Fin 6,
          ({(edgeOf r).1, (edgeOf r).2} : Finset (Fin 4)) ≠ Finset.univ) r⟩
      exact placed_point A r s a b c
    · rintro ⟨i, j, hij, -, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, hr⟩ := exists_edgeOf i j hij
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hr
      refine ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, toCube_mem_openCube _⟩, ?_⟩
      exact placed_point A r s a b c
  · ext w
    constructor
    · rintro ⟨_, ⟨(c : Fin 4), rfl⟩, hw, hs⟩
      obtain ⟨σ, hσ, hiff⟩ := hasSimplexSign_triangleOf c
      refine ⟨_, _, _, σ, ⟨(triangleOf_lt c).1, (triangleOf_lt c).2, hσ⟩, ?_, ?_⟩
      · exact (sameCoupon_square c).1 hs
      · exact hw.trans ((colouring_coupon A c).trans (if_congr hiff rfl rfl).symm)
    · rintro ⟨i, j, l, σ, ⟨hij, hjl, hσ⟩, hs, hw⟩
      obtain ⟨c, hc⟩ : ∃ c, triangleOf c = (i, j, l) :=
        (by decide : ∀ i j l : Fin 4, i < j → j < l → ∃ c, triangleOf c = (i, j, l)) i j l hij hjl
      obtain ⟨rfl, rfl, rfl⟩ : (triangleOf c).1 = i ∧ (triangleOf c).2.1 = j ∧
          (triangleOf c).2.2 = l := by rw [hc]; exact ⟨rfl, rfl, rfl⟩
      refine ⟨_, ⟨c, rfl⟩, ?_, ?_⟩
      · rw [hw]
        refine Eq.trans ?_ (colouring_coupon A c).symm
        refine if_congr ?_ rfl rfl
        rcases signedTriangle_cases hij hjl hσ with ⟨rfl, e | e⟩ | ⟨rfl, e | e⟩ <;>
          revert e <;> fin_cases c <;> simp [triangleOf]
      · exact (sameCoupon_square c).2 hs

end DefectTQFT.RTDefect.TetrahedralGraph

end
