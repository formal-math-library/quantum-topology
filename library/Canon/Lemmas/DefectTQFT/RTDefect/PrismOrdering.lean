/-
The signs of the staircases over a triangle in a cylinder.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.EulerStructure.Canonical
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.DefectTQFT.RTDefect.TwoLayerPrism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The signs of staircases

In the cylinder over a triangulated oriented surface the staircase over a triangle of sign `ε`,
whose step is at the vertex `p` of the triangle, has the sign `ε * (-1) ^ p`.

## Main results

* `DefectTQFT.RTDefect.hasSimplexSign_staircase`: this statement, in either half of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Module AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT.RTDefect

/-- The staircase with the step at `p` over a listed triangle: its vertices up to `p` below, those
from `p` above. -/
def staircase {n : ℕ} (p : Fin 3) (b : Fin 3 → Fin n) : Fin 4 → Fin (n + n) :=
  match p with
  | 0 => ![Fin.castAdd n (b 0), Fin.natAdd n (b 0), Fin.natAdd n (b 1), Fin.natAdd n (b 2)]
  | 1 => ![Fin.castAdd n (b 0), Fin.castAdd n (b 1), Fin.natAdd n (b 1), Fin.natAdd n (b 2)]
  | 2 => ![Fin.castAdd n (b 0), Fin.castAdd n (b 1), Fin.castAdd n (b 2), Fin.natAdd n (b 2)]

/-- The three steps. -/
theorem fin_three_cases : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide

/-- The height in its layer, halved, and the point below, on the staircase with the step at `p`. -/
def stairLinear (p : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => ((∑ j, if p ≤ j then t j else 0) / 2,
        WithLp.toLp 2 fun l : Fin 2 =>
          (if l.castSucc < p then t l.castSucc else 0) + if p ≤ l.succ then t l.succ else 0)
      map_add' := fun s t => by
        refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun l => ?_))
        · simp only [PiLp.add_apply, Prod.fst_add, ← add_div, ← Finset.sum_add_distrib]
          exact congrArg (· / 2) (Finset.sum_congr rfl fun j _ => by split_ifs <;> simp)
        · simp only [PiLp.add_apply, Prod.snd_add]
          split_ifs <;> ring
      map_smul' := fun a t => by
        refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun l => ?_))
        · simp only [PiLp.smul_apply, Prod.smul_fst, smul_eq_mul, mul_div_assoc', Finset.mul_sum,
            mul_ite, mul_zero, RingHom.id_apply]
        · simp only [PiLp.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }

/-- The value of the linear map of a staircase. -/
theorem stairLinear_apply (p : Fin 3) (t : EuclideanSpace ℝ (Fin 3)) :
    stairLinear p t = ((∑ j, if p ≤ j then t j else 0) / 2,
      WithLp.toLp 2 fun l : Fin 2 =>
        (if l.castSucc < p then t l.castSucc else 0) + if p ≤ l.succ then t l.succ else 0) :=
  rfl

/-- Its determinant in the standard bases is `(-1) ^ p / 2`. -/
theorem det_stairLinear (p : Fin 3) :
    CGP.linePlaneBasis.det
        (fun i => stairLinear p ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      (-1) ^ (p : ℕ) / 2 := by
  have hrepr : ∀ (z : ℝ × EuclideanSpace ℝ (Fin 2)) (i : Fin (1 + 2)),
      CGP.linePlaneBasis.repr z i = (![z.1, z.2 0, z.2 1] : Fin 3 → ℝ) i := fun z i => by
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 2)) = (Sum.inl 0 : Fin 1 ⊕ Fin 2) := by decide
    have h1 : finSumFinEquiv.symm (1 : Fin (1 + 2)) = (Sum.inr 0 : Fin 1 ⊕ Fin 2) := by decide
    have h2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = (Sum.inr 1 : Fin 1 ⊕ Fin 2) := by decide
    rw [CGP.linePlaneBasis, Basis.repr_reindex_apply]
    obtain rfl | rfl | rfl := fin_three_cases i
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2]; simp
  rw [Basis.det_apply]
  refine (Matrix.det_fin_three _).trans ?_
  simp only [Basis.toMatrix_apply, hrepr, stairLinear_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, Fin.sum_univ_three, PiLp.single_apply]
  obtain rfl | rfl | rfl := fin_three_cases p
  all_goals simp +decide
  all_goals norm_num

/-- The sum of the layers of a push-forward is the push-forward to the base. -/
theorem prismBase_map {m n : ℕ} (f : Fin m → Fin (n + n)) (w : stdSimplex ℝ (Fin m)) :
    prismBase (stdSimplex.map f w : Fin (n + n) → ℝ) =
      (stdSimplex.map (prismProj n ∘ f) w : Fin n → ℝ) := by
  funext i
  simp only [prismBase, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    ← Finset.sum_add_distrib, Function.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  generalize f a = j
  induction j using Fin.addCases with
  | left c => simp only [prismProj_castAdd, Fin.castAdd_inj, castAdd_ne_natAdd, if_false, add_zero]
  | right c =>
    simp only [prismProj_natAdd, Fin.natAdd_inj, (castAdd_ne_natAdd _ _).symm, if_false, zero_add]

/-- The height of a push-forward is the weight of the vertices sent to the top layer. -/
theorem prismHeight_map {m n : ℕ} (f : Fin m → Fin (n + n)) (w : stdSimplex ℝ (Fin m)) :
    prismHeight (stdSimplex.map f w : Fin (n + n) → ℝ) =
      ∑ a, if n ≤ (f a : ℕ) then (w : Fin m → ℝ) a else 0 := by
  simp only [prismHeight, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  generalize f a = j
  induction j using Fin.addCases with
  | left c =>
    rw [if_neg (show ¬ n ≤ ((Fin.castAdd n c : Fin (n + n)) : ℕ) from not_le.2 c.isLt)]
    exact Finset.sum_eq_zero fun x _ => if_neg (castAdd_ne_natAdd c x)
  | right c =>
    rw [if_pos (show n ≤ ((Fin.natAdd n c : Fin (n + n)) : ℕ) from Nat.le_add_right n c)]
    simp only [Fin.natAdd_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The vertex of the triangle under each vertex of the staircase. -/
def stairProj (p : Fin 3) : Fin 4 → Fin 3 :=
  match p with
  | 0 => ![0, 0, 1, 2]
  | 1 => ![0, 1, 1, 2]
  | 2 => ![0, 1, 2, 2]

/-- A staircase lies over its triangle. -/
theorem prismProj_comp_staircase {n : ℕ} (p : Fin 3) (b : Fin 3 → Fin n) :
    prismProj n ∘ staircase p b = b ∘ stairProj p := by
  funext i
  fin_cases p <;> fin_cases i <;>
    first | exact prismProj_castAdd _ _ | exact prismProj_natAdd _ _

/-- The vertices of the upper layer of a staircase are those after the step. -/
theorem le_staircase_iff {n : ℕ} (p : Fin 3) (b : Fin 3 → Fin n) (i : Fin 4) :
    n ≤ (staircase p b i : ℕ) ↔ (p : ℕ) < i := by
  fin_cases p <;> fin_cases i <;> simp [staircase, -Fin.natAdd_eq_addNat, (b _).isLt]

/-- The barycentric coordinates of the base of a point of a staircase and its height. -/
theorem prismBase_staircase {n : ℕ} (p : Fin 3) (b : Fin 3 → Fin n) (t : openSimplex 3)
    (u : openSimplex 2) (hu : u.1 = (stairLinear p t.1).2) :
    prismBase (stdSimplex.map (staircase p b) (barycentric t) : Fin (n + n) → ℝ) =
        (stdSimplex.map b (barycentric u) : Fin n → ℝ) ∧
      prismHeight (stdSimplex.map (staircase p b) (barycentric t) : Fin (n + n) → ℝ) =
        2 * (stairLinear p t.1).1 := by
  have hb : ∀ i : Fin 3, (barycentric u : Fin 3 → ℝ) i =
      (![1 - ∑ l, u.1 l, u.1 0, u.1 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> rfl
  have ht : ∀ i : Fin 4, (barycentric t : Fin 4 → ℝ) i =
      (![1 - ∑ l, t.1 l, t.1 0, t.1 1, t.1 2] : Fin 4 → ℝ) i := fun i => by fin_cases i <;> rfl
  constructor
  · rw [prismBase_map, prismProj_comp_staircase, ← stdSimplex.map_comp_apply]
    refine congrArg (fun w => (stdSimplex.map b w : Fin n → ℝ))
      (stdSimplex.ext (funext fun i => ?_))
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_four, hb, ht, hu, stairLinear_apply]
    obtain rfl | rfl | rfl := fin_three_cases p
    all_goals obtain rfl | rfl | rfl := fin_three_cases i
    all_goals simp +decide [Fin.sum_univ_two, Fin.sum_univ_three]
    all_goals ring
  · simp only [prismHeight_map, le_staircase_iff, Fin.sum_univ_four, ht, stairLinear_apply]
    obtain rfl | rfl | rfl := fin_three_cases p
    all_goals simp +decide [Fin.sum_univ_three]
    all_goals ring

/-- The point below a point of the open staircase lies in the open triangle, and its height in the
layer is positive and less than one half. -/
theorem stairLinear_mem (p : Fin 3) (t : openSimplex 3) :
    (stairLinear p t.1).2 ∈ openSimplex 2 ∧ (stairLinear p t.1).1 ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := t.2
  rw [Fin.sum_univ_three] at h1
  have a := h0 0
  have b := h0 1
  have c := h0 2
  refine ⟨⟨fun l => ?_, ?_⟩, ?_⟩
  · fin_cases p <;> fin_cases l <;> simp [stairLinear_apply] <;> linarith
  · fin_cases p <;> simp [stairLinear_apply, Fin.sum_univ_two] <;> linarith
  · fin_cases p <;> simp [stairLinear_apply, Fin.sum_univ_three] <;> constructor <;> linarith

/-- A positive ordering of a `C¹` triangulation has an extension of its parametrisation that is
differentiable and preserves orientation at the points of the open simplex. -/
theorem exists_extension_of_isPositiveOrdering {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) 1 Y] {S : TriangulationB Y}
    (hS : S.IsOfClass (𝓡 d) 1) {o : Manifold.Orientation (𝓡 d) Y}
    {b : Fin (d + 1) → Fin S.numVertices} (h : S.IsPositiveOrdering o b) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Y, ∀ u : openSimplex d,
      MDifferentiableAt (𝓡 d) (𝓡 d) c u.1 ∧
      (Manifold.Orientation.euclidean d).PreservesAt o c u.1 ∧
      ∀ hm, c u.1 = S.toHomeomorph ⟨stdSimplex.map b (barycentric u), hm⟩ := by
  classical
  obtain ⟨-, hmem, F, hF, hpres⟩ := h
  obtain ⟨g, hg, hgc, -⟩ := hS.2 _ hmem
  let A : EuclideanSpace ℝ (Fin d) → (Fin S.numVertices → ℝ) := fun u =>
    FunOnFinite.linearMap ℝ ℝ b (Fin.cons (1 - ∑ l, u l) fun l => u l)
  have hA : ContMDiff (𝓡 d) 𝓘(ℝ, Fin S.numVertices → ℝ) 1 A := by
    refine ContDiff.contMDiff (contDiff_pi.2 fun i => ?_)
    simp only [A, FunOnFinite.linearMap_apply_apply]
    refine ContDiff.sum fun j _ => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun l _ => contDiff_piLp_apply 2 (i := l))
    · simp only [Fin.cons_succ]
      exact contDiff_piLp_apply 2 (i := l)
  have hAe : ∀ u : openSimplex d,
      A u.1 = (stdSimplex.map b (barycentric u) : Fin S.numVertices → ℝ) := fun u => rfl
  have hface : ∀ u : openSimplex d, A u.1 ∈ closedFace (Finset.univ.image b) := fun u => by
    refine ⟨hAe u ▸ (stdSimplex.map b (barycentric u)).2, fun i hi => ?_⟩
    rw [hAe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    refine absurd ?_ hi
    rw [← (Finset.mem_filter.1 hj).2]
    exact Finset.mem_image_of_mem b (Finset.mem_univ j)
  refine ⟨g ∘ A, fun u => ?_⟩
  have hd : MDifferentiableAt (𝓡 d) (𝓡 d) (g ∘ A) u.1 :=
    ((hgc.comp (s := (openSimplex d : Set (EuclideanSpace ℝ (Fin d)))) hA.contMDiffOn
      fun v hv => hface ⟨v, hv⟩).contMDiffAt ((openSimplex d).2.mem_nhds u.2)).mdifferentiableAt
        one_ne_zero
  have hval : ∀ v : openSimplex d, ∀ hm, g (A v.1) =
      S.toHomeomorph ⟨stdSimplex.map b (barycentric v), hm⟩ := fun v hm => by
    refine (congrArg g (hAe v)).trans (hg ⟨_, hm⟩ ?_)
    show (stdSimplex.map b (barycentric v) : Fin S.numVertices → ℝ) ∈ _
    rw [← hAe v]
    exact hface v
  have he : F = (g ∘ A) ∘ Subtype.val := funext fun v => (hF v).trans (hval v _).symm
  refine ⟨hd, ?_, hval u⟩
  have hp := hpres u
  rw [he] at hp
  exact Manifold.Orientation.PreservesAt.of_comp_right
    ((Manifold.Orientation.euclidean d).restrictOpens_preserves _ u) hp hd
    ((contMDiff_subtype_val (n := 1) u).mdifferentiableAt one_ne_zero)

/-- An orientation, reversed for the sign `-1`. -/
theorem ite_neg_orientation {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (o : Manifold.Orientation I X) (ε : ℤˣ) :
    (if -ε = 1 then o else -o) = -(if ε = 1 then o else -o) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_neg (by decide), if_pos rfl]
  · rw [if_pos (by decide), if_neg (by decide), Manifold.Orientation.neg_neg]

/-- **The sign of a staircase.**  Over a triangle of sign `ε` the staircase with the step at `p`
has the sign `ε * (-1) ^ p` in the cylinder. -/
theorem hasSimplexSign_staircase (M : BordismB.ClosedOrientedManifold 2)
    {S : TriangulationB M.carrier} (hS : S.IsOfClass (𝓡 2) 1)
    {T : TriangulationB (BordismB.cylinder M).carrier} (k : Fin 2)
    {g : Fin (S.numVertices + S.numVertices) → Fin T.numVertices} (hg : Function.Injective g)
    (hmem : ∀ s ∈ (prismCylinder (m := 2) S).faces, s.image g ∈ T.faces)
    (happly : ∀ (y : (prismCylinder (m := 2) S).complex.stdRealization)
      (y' : T.complex.stdRealization), (∀ v, y'.1 (g v) = y.1 v) →
        T.toHomeomorph y' = halfMap k ((prismCylinder (m := 2) S).toHomeomorph y))
    (p : Fin 3) {b : Fin 3 → Fin S.numVertices} (hb : StrictMono b) {ε : ℤˣ}
    (h : HasSimplexSign S M.orientation b ε) :
    HasSimplexSign T (BordismB.cylinder M).orientation (g ∘ staircase p b)
      (ε * (-1) ^ (p : ℕ)) := by
  unfold HasSimplexSign at h ⊢
  set o := if ε = 1 then M.orientation else -M.orientation with ho
  have hface : Finset.univ.image (staircase p b) ∈ (prismCylinder (m := 2) S).faces := by
    have hproj : (Finset.univ.image (staircase p b)).image (prismProj S.numVertices) =
        Finset.univ.image b := by
      rw [Finset.image_image, prismProj_comp_staircase, ← Finset.image_image]
      exact congrArg (Finset.image b) (by revert p; decide)
    refine ⟨by rw [hproj]; exact h.2.1, fun a c ha hc => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hc
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hc
    have hi' : (p : ℕ) < i := (le_staircase_iff p b i).1 (by rw [hi]; exact Nat.le_add_right _ _)
    have hj' : ¬ (p : ℕ) < j := fun h' =>
      (not_le.2 c.isLt) (by simpa [hj] using (le_staircase_iff p b j).2 h')
    have ha := congrFun (prismProj_comp_staircase p b) i
    have hc := congrFun (prismProj_comp_staircase p b) j
    simp only [Function.comp_apply, hi, hj, prismProj_castAdd, prismProj_natAdd] at ha hc
    rw [ha, hc]
    refine hb.monotone ?_
    revert hi' hj'
    clear * - i j p
    revert p i j
    decide
  have hinj : Function.Injective (staircase p b) := by
    intro i j hij
    have h1 : (p : ℕ) < i ↔ (p : ℕ) < j := by
      rw [← le_staircase_iff p b i, ← le_staircase_iff p b j, hij]
    have h2 := congrArg (prismProj S.numVertices) hij
    simp only [← Function.comp_apply (f := prismProj S.numVertices),
      prismProj_comp_staircase] at h2
    have h3 := hb.injective h2
    revert h1 h3
    clear * - i j p
    revert p i j
    decide
  obtain ⟨c, hc⟩ := exists_extension_of_isPositiveOrdering hS h
  set D := (BordismB.cylinderDiffeomorph M).symm
  let A : EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun t => (((k : ℕ) : ℝ) / 2, 0) + stairLinear p t
  let F : openSimplex 3 → (BordismB.cylinder M).carrier :=
    fun t => D (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c (A t.1))
  have hFeq : ∀ t, id (F t) = T.toHomeomorph ⟨stdSimplex.map (g ∘ staircase p b) (barycentric t),
      T.complex.map_mem_realization (g ∘ staircase p b)
        (s := (Finset.univ.image (staircase p b)).image g) (hmem _ hface)
        (fun j => Finset.mem_image_of_mem g (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        (barycentric t)⟩ := fun t => by
    have hy : (stdSimplex.map (staircase p b) (barycentric t) :
        Fin (S.numVertices + S.numVertices) → ℝ) ∈
          (prismCylinder (m := 2) S).complex.stdRealization :=
      (prismCylinder (m := 2) S).complex.map_mem_realization (staircase p b) hface
        (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) (barycentric t)
    refine Eq.trans ?_ (happly ⟨_, hy⟩ _ fun v => ?_).symm
    · obtain ⟨hbase, hheight⟩ := prismBase_staircase p b t ⟨_, (stairLinear_mem p t).1⟩ rfl
      rw [prismCylinder_apply, halfMap_apply]
      refine congrArg D (Prod.ext (congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_) ?_)
      · show ((k : ℕ) : ℝ) / 2 + (stairLinear p t.1).1 = ((k : ℕ) + prismHeight _) / 2
        rw [hheight]
        ring
      · show c ((0 : EuclideanSpace ℝ (Fin 2)) + (stairLinear p t.1).2) = _
        rw [zero_add]
        refine ((hc ⟨_, (stairLinear_mem p t).1⟩).2.2 ?_).trans
          (congrArg S.toHomeomorph (Subtype.ext hbase.symm))
        exact S.complex.map_mem_realization b h.2.1
          (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) _
    · show (stdSimplex.map (g ∘ staircase p b) (barycentric t) : Fin T.numVertices → ℝ) (g v) = _
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_congr (Finset.filter_congr fun a _ => hg.eq_iff) fun _ _ => rfl
  refine ⟨hg.comp hinj, ?_, F, fun t => hFeq t, fun t => ?_⟩
  · rw [← Finset.image_image]
    exact hmem _ hface
  have hA' : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) A t.1 (stairLinear p) := by
    have h1 := (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
      (stairLinear p)).hasFDerivAt (x := t.1).const_add (((k : ℕ) : ℝ) / 2)).hasMFDerivAt
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
      (stairLinear p)).hasFDerivAt (x := t.1).const_add (0 : EuclideanSpace ℝ (Fin 2))).hasMFDerivAt
    exact h1.prodMk h2
  obtain ⟨hu, hh⟩ := stairLinear_mem p t
  have hA1 : (A t.1).1 ∈ Ioo (0 : ℝ) 1 := by
    have : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    show ((k : ℕ) : ℝ) / 2 + _ ∈ Ioo (0 : ℝ) 1
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hA2 : (A t.1).2 = (stairLinear p t.1).2 := zero_add _
  obtain ⟨hcd, hcp, -⟩ := hc ⟨_, hu⟩
  replace hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (A t.1).2 := hA2.symm ▸ hcd
  replace hcp : (Manifold.Orientation.euclidean 2).PreservesAt o c (A t.1).2 := hA2.symm ▸ hcp
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (A t.1).1 :=
    ((contMDiffOn_projIcc (n := 1) _ (Ioo_subset_Icc_self hA1)).contMDiffAt
      (Icc_mem_nhds hA1.1 hA1.2)).mdifferentiableAt one_ne_zero
  have h2 : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod o) (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c)
      (A t.1) :=
    Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_projIcc hA1.1 hA1.2) hcp hproj hcd
  have hFd : MDifferentiableAt (𝓡 3) (𝓡∂ 3)
      (fun x => D (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c (A x))) t.1 :=
    (D.mdifferentiable (by simp) _).comp _ ((hproj.prodMap hcd).comp t.1 hA'.mdifferentiableAt)
  have h3 : ((Manifold.Orientation.icc 0 1).prod o).PreservesAt
      (if ε = 1 then (BordismB.cylinder M).orientation else -(BordismB.cylinder M).orientation) D
      (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c (A t.1)) := by
    rw [ho]
    split_ifs
    · exact BordismB.preserves_cylinderDiffeomorph_symm M _
    · rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.preservesAt_neg_neg_iff.2
        (BordismB.preserves_cylinderDiffeomorph_symm M _)
  have hb' : (Manifold.Orientation.euclidean 3).toFun t.1 =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  refine Manifold.Orientation.PreservesAt.comp
    (g := fun x => D (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c (A x))) ?_
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ t) hFd
    ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero)
  have hdet := det_stairLinear p
  rcases neg_one_pow_eq_or ℤˣ (p : ℕ) with hp | hp
  · rw [hp, mul_one]
    have hp' : ((-1 : ℝ) ^ (p : ℕ)) = 1 := by
      fin_cases p <;> simp at hp ⊢
    refine (Manifold.Orientation.PreservesAt.comp
      (f := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c ∘ A) h3
      (Manifold.Orientation.PreservesAt.comp h2 ?_ (hproj.prodMap hcd) hA'.mdifferentiableAt)
      (D.mdifferentiable (by simp) _) ((hproj.prodMap hcd).comp t.1 hA'.mdifferentiableAt) :)
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (finrank_euclideanSpace_fin)
      CGP.finrank_linePlane (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis CGP.linePlaneBasis hb'
      (CGP.lineOrientation_prod_euclidean_toFun _) ?_
    rw [hA'.mfderiv]
    refine lt_of_lt_of_eq ?_ hdet.symm
    rw [hp']
    norm_num
  · rw [hp, mul_neg_one, ite_neg_orientation]
    have hp' : ((-1 : ℝ) ^ (p : ℕ)) = -1 := by
      fin_cases p <;> simp at hp ⊢
    refine (Manifold.Orientation.PreservesAt.comp
      (f := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) c ∘ A)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 h3)
      (Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preservesAt_neg_neg_iff.2 h2) ?_
        (hproj.prodMap hcd) hA'.mdifferentiableAt)
      (D.mdifferentiable (by simp) _) ((hproj.prodMap hcd).comp t.1 hA'.mdifferentiableAt) :)
    refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (finrank_euclideanSpace_fin)
      CGP.finrank_linePlane (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis CGP.linePlaneBasis hb'
      (CGP.lineOrientation_prod_euclidean_toFun _) ?_
    rw [hA'.mfderiv]
    refine lt_of_eq_of_lt hdet ?_
    rw [hp']
    norm_num

end DefectTQFT.RTDefect

end
