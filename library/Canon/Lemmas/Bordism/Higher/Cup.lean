import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.Box
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cup: a bordism from the empty set to two points

The arc of the parabola `t = 1/2 + 2 v^2` below the level `t = 1`, in the plane with coordinates
`(v, t)`, is a one-dimensional bordism embedded in `ℝ × (0, 1)`: with the two intervals
`[0, 1/4] ≤ [3/4, 1]` it is a point of the level `1` of the space of embedded bordisms, a
bordism from the empty set to two points.  At its lowest point, where `t = 1/2`, the height
function is critical, so that no interval of a bordism with this manifold contains `1/2`.

## Main definitions

* `HigherBord.cupIntervals`, `HigherBord.cupSet`: the intervals and the manifold of the cup.
* `HigherBord.cupEquation`: the equations of the cup in the ambient vector space.
* `HigherBord.PBordSimplex.cup`: the cup as a simplex of the space of embedded bordisms.
-/

open scoped ContDiff Topology

namespace HigherBord

/-- The constant pair of intervals `[0, 1/4] ≤ [3/4, 1]`. -/
noncomputable def cupIntervals : IntSimplex 1 0 :=
  IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The cup: the points `(v, t)` of the plane with `t = 1/2 + 2 v^2` and `t < 1`, over the
extended `0`-simplex. -/
def cupSet : Set (Total 1 1 0) :=
  {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1}

/-- The two equations of the cup in the ambient vector space: the equation of the parabola, and
the equation of the extended `0`-simplex. -/
noncomputable def cupEquation (e : Ambient 1 1 0) : Fin 2 → ℝ :=
  ![e.2.1 0 - 1 / 2 - 2 * e.1 0 ^ 2, e.2.2 0 - 1]

/-- The left end points of the intervals of the cup. -/
@[simp]
theorem cupIntervals_a (j : Fin 2) (s : ExtSimplex 0) : cupIntervals.a j s = ![0, 3 / 4] j :=
  rfl

/-- The right end points of the intervals of the cup. -/
@[simp]
theorem cupIntervals_b (j : Fin 2) (s : ExtSimplex 0) : cupIntervals.b j s = ![1 / 4, 1] j :=
  rfl

/-- The box spanned by the intervals of the cup is the open unit interval. -/
theorem mem_boxFamily_cupIntervals (q : (Fin 1 → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily (fun _ : Fin 1 => cupIntervals) ↔ 0 < q.1 0 ∧ q.1 0 < 1 := by
  constructor
  · intro h
    exact h 0
  · intro h i
    rw [Fin.fin_one_eq_zero i]
    exact h

/-- The cup lies in the box spanned by its intervals. -/
theorem cupSet_subset_box {x : Total 1 1 0} (hx : x ∈ cupSet) :
    x.2 ∈ boxFamily (fun _ : Fin 1 => cupIntervals) := by
  rw [mem_boxFamily_cupIntervals]
  obtain ⟨h1, h2⟩ := hx
  exact ⟨by nlinarith [sq_nonneg (x.1 0)], h2⟩

/-- The cup is bounded in the direction of `v`. -/
theorem isBounded_fst_cupSet : Bornology.IsBounded (Prod.fst '' cupSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨h1, h2⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (x.1 0 - 1), sq_nonneg (x.1 0 + 1)]

/-- The cup is closed in the plane over the open unit interval. -/
theorem mem_cupSet_of_mem_closure {x : Total 1 1 0} (hx : x ∈ closure cupSet)
    (hbox : x.2 ∈ boxFamily (fun _ : Fin 1 => cupIntervals)) : x ∈ cupSet := by
  have hcl : IsClosed {y : Total 1 1 0 | y.2.1 0 = 1 / 2 + 2 * y.1 0 ^ 2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h1 : x ∈ {y : Total 1 1 0 | y.2.1 0 = 1 / 2 + 2 * y.1 0 ^ 2} :=
    hcl.closure_subset_iff.2 (fun y hy => hy.1) hx
  exact ⟨h1, ((mem_boxFamily_cupIntervals x.2).1 hbox).2⟩

/-- The image of the cup in the ambient vector space. -/
theorem image_cupSet :
    Total.toAmbient '' cupSet =
      {e : Ambient 1 1 0 | e.2.1 0 = 1 / 2 + 2 * e.1 0 ^ 2 ∧ e.2.1 0 < 1 ∧ e.2.2 0 = 1} := by
  ext e
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1, h2, ?_⟩
    have h := x.2.2.2
    rwa [Fin.sum_univ_one] at h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h3⟩), ⟨h1, h2⟩, rfl⟩

/-- The equations of the cup are smooth. -/
theorem contDiff_cupEquation : ContDiff ℝ ∞ cupEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.2.1 0 - 1 / 2 - 2 * e.1 0 ^ 2
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the cup. -/
theorem fderiv_cupEquation (x e : Ambient 1 1 0) :
    fderiv ℝ cupEquation x e = ![e.2.1 0 - 4 * x.1 0 * e.1 0, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_cupEquation.differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => x.2.1 0 + s * e.2.1 0 - 1 / 2 - 2 * (x.1 0 + s * e.1 0) ^ 2)
        (e.2.1 0 - 4 * x.1 0 * e.1 0) 0 :=
      ((ht.sub_const (1 / 2)).sub ((hv.pow 2).const_mul 2)).congr_deriv (by norm_num; ring)
    simpa [cupEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := hs.sub_const 1
    simpa [cupEquation] using h

/-- The derivative of the equations of the cup is onto at every point. -/
theorem surjective_fderiv_cupEquation (x : Ambient 1 1 0) :
    Function.Surjective (fderiv ℝ cupEquation x) := by
  intro y
  refine ⟨(0, fun _ => y 0, fun _ => y 1), ?_⟩
  rw [fderiv_cupEquation]
  funext i
  fin_cases i <;> simp

/-- The equations of the cup are a local equation of the cup at each of its points. -/
theorem isLocalEquation_cup {x : Total 1 1 0} (hx : x ∈ cupSet) :
    IsLocalEquation (Total.toAmbient '' cupSet) x.toAmbient cupEquation := by
  refine ⟨contDiff_cupEquation, surjective_fderiv_cupEquation _,
    {e : Ambient 1 1 0 | e.2.1 0 < 1}, ?_, hx.2, ?_⟩
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · rw [image_cupSet]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, -⟩
      refine ⟨?_, h2⟩
      funext i
      fin_cases i
      · show e.2.1 0 - 1 / 2 - 2 * e.1 0 ^ 2 = 0
        linarith
      · show e.2.2 0 - 1 = 0
        linarith
    · rintro ⟨h, h2⟩
      have h0 : e.2.1 0 - 1 / 2 - 2 * e.1 0 ^ 2 = 0 := congrFun h 0
      have h1 : e.2.2 0 - 1 = 0 := congrFun h 1
      exact ⟨⟨by linarith, h2, by linarith⟩, h2⟩

/-- A direction of the extended `0`-simplex is zero. -/
theorem eq_zero_of_mem_simplexDirection_zero {h : Fin (0 + 1) → ℝ}
    (hh : h ∈ simplexDirection 0) : h = 0 := by
  rw [mem_simplexDirection, Fin.sum_univ_one] at hh
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact hh

/-- The cup, a bordism from the empty set to two points: the arc `t = 1/2 + 2 v^2`, `t < 1` of
a parabola in the plane, with the intervals `[0, 1/4] ≤ [3/4, 1]`. -/
noncomputable def PBordSimplex.cup : PBordSimplex 1 1 1 (fun _ => 1) 0 where
  I := fun _ => cupIntervals
  M := cupSet
  subset_box _ hx := cupSet_subset_box hx
  isBounded := isBounded_fst_cupSet
  isClosed _ hx hbox := mem_cupSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_cupSet
      (fun _ hx hbox => mem_cupSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, cupEquation, ?_, isLocalEquation_cup hx,
      fun e he => (isLocalEquation_cup hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have ht : (3 : ℝ) / 4 ≤ x.2.1 0 := by
      fin_cases j
      · have h2' : x.2.1 0 ≤ 1 / 4 := h2
        have := hx.1
        nlinarith [sq_nonneg (x.1 0)]
      · exact h1
    have hv : x.1 0 ≠ 0 := by
      intro h0
      have := hx.1
      rw [h0] at this
      norm_num at this
      linarith
    refine ⟨⟨x, hx, rfl⟩, 2, cupEquation, ?_, isLocalEquation_cup hx,
      fun e he => (isLocalEquation_cup hx).cutProj_mem hx 0 he, fun w hw => ?_⟩
    · rw [finrank_ambient]
    · refine ⟨(fun _ => w.1 ⟨0, le_rfl⟩ / (4 * x.1 0), fun _ => w.1 ⟨0, le_rfl⟩, 0), ?_, ?_⟩
      · rw [fderiv_cupEquation]
        funext m
        fin_cases m
        · show w.1 ⟨0, le_rfl⟩ - 4 * x.1 0 * (w.1 ⟨0, le_rfl⟩ / (4 * x.1 0)) = 0
          field_simp
          ring
        · rfl
      · refine Prod.ext (funext fun m => ?_) ?_
        · exact congrArg w.1 (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))
        · exact (eq_zero_of_mem_simplexDirection_zero hw.2).symm

/-- The intervals of the cup. -/
@[simp]
theorem PBordSimplex.cup_I : PBordSimplex.cup.I = fun _ => cupIntervals :=
  rfl

/-- The manifold of the cup. -/
@[simp]
theorem PBordSimplex.cup_M : PBordSimplex.cup.M = cupSet :=
  rfl

/-- The lowest point of the cup, where `v = 0` and `t = 1/2`. -/
theorem cupSet_critical_mem :
    ((0 : Fin 1 → ℝ), (fun _ : Fin 1 => (1 / 2 : ℝ)), ExtSimplex.vertex (0 : Fin 1)) ∈ cupSet := by
  constructor
  · show (1 / 2 : ℝ) = 1 / 2 + 2 * (0 : ℝ) ^ 2
    norm_num
  · show (1 / 2 : ℝ) < 1
    norm_num

/-- At the lowest point of the cup the height function is critical: the projection to the box
coordinate and the extended simplex is not submersive there. -/
theorem not_isSubmersiveOnAt_cupSet_critical {d : ℕ} :
    ¬ IsSubmersiveOnAt d (Total.toAmbient '' cupSet) (cutProj 1 1 0 0)
      (Submodule.prod ⊤ (simplexDirection 0))
      (Total.toAmbient ((0 : Fin 1 → ℝ), (fun _ => 1 / 2), ExtSimplex.vertex 0)) := by
  rintro ⟨-, c, F, -, hF, -, hT⟩
  obtain ⟨e, he, hpe⟩ := hT ((fun _ => 1), 0) ⟨trivial, Submodule.zero_mem _⟩
  have hker := hF.ker_fderiv_eq (isLocalEquation_cup cupSet_critical_mem)
    ⟨_, cupSet_critical_mem, rfl⟩
  have he' : fderiv ℝ cupEquation
      (Total.toAmbient ((0 : Fin 1 → ℝ), (fun _ : Fin 1 => (1 / 2 : ℝ)),
        ExtSimplex.vertex (0 : Fin 1))) e = 0 := by
    have : e ∈ LinearMap.ker (fderiv ℝ F (Total.toAmbient ((0 : Fin 1 → ℝ),
        (fun _ : Fin 1 => (1 / 2 : ℝ)), ExtSimplex.vertex (0 : Fin 1))) :
        Ambient 1 1 0 →ₗ[ℝ] Fin c → ℝ) := by
      simpa using he
    rw [hker] at this
    simpa using this
  rw [fderiv_cupEquation] at he'
  have h0 : e.2.1 0 - 4 * (0 : ℝ) * e.1 0 = 0 := congrFun he' 0
  have h1 : e.2.1 0 = 1 := congrFun (congrArg Prod.fst hpe) ⟨0, le_rfl⟩
  rw [h1] at h0
  norm_num at h0

/-- No interval of a family of bordisms whose manifold is the cup contains the critical value
`1/2` of the height function. -/
theorem PBordSimplex.not_mem_interval_of_M_eq_cupSet {n : ℕ} {k : Fin 1 → ℕ}
    (σ : PBordSimplex 1 n 1 k 0) (h : σ.M = cupSet) (j : Fin (k 0 + 1)) :
    ¬ ((σ.I 0).a j (ExtSimplex.vertex 0) ≤ 1 / 2 ∧ 1 / 2 ≤ (σ.I 0).b j (ExtSimplex.vertex 0)) := by
  rintro ⟨h1, h2⟩
  have hs := σ.cut_submersive 0 j
    ((0 : Fin 1 → ℝ), (fun _ : Fin 1 => (1 / 2 : ℝ)), ExtSimplex.vertex (0 : Fin 1))
    (h ▸ cupSet_critical_mem) h1 h2
  rw [h] at hs
  exact not_isSubmersiveOnAt_cupSet_critical hs

/-- A point at a level `c` in the gap between the intervals `[0, 1/4] ≤ [3/4, 1]` of the cup is
a `0`-dimensional bordism in the box `(0, 1)`, with no ambient coordinates. -/
theorem PBordSimplex.exists_gapPoint (c : ℝ) (h1 : 1 / 4 < c) (h2 : c < 3 / 4) :
    ∃ σ : PBordSimplex 0 0 1 (fun _ => 1) 0,
      σ.I = (fun _ => cupIntervals) ∧ σ.M = {x | x.2.1 0 = c} := by
  have hM : IsClosed {x : Total 0 1 0 | x.2.1 0 = c} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hbdd : Bornology.IsBounded (Prod.fst '' {x : Total 0 1 0 | x.2.1 0 = c}) :=
    (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded
  let L : Ambient 0 1 0 →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![coordT 0 1 0 0, coordS 0 1 0 0]
  have hL : Function.Surjective L := fun y =>
    ⟨(0, fun _ => y 0, fun _ => y 1), by ext i; fin_cases i <;> simp [L]⟩
  have hlevel : Total.toAmbient '' {x : Total 0 1 0 | x.2.1 0 = c} ∩ Set.univ =
      {e | L e = ![c, 1]} ∩ Set.univ := by
    have himage : Total.toAmbient '' {x : Total 0 1 0 | x.2.1 0 = c} =
        {e | e.2.1 0 = c ∧ ∑ i, e.2.2 i = 1} := image_coords_setOf fun e => e.2.1 0 = c
    rw [himage]
    ext e
    simp [L, funext_iff, Fin.forall_fin_two]
  refine ⟨{ I := fun _ => cupIntervals
            M := {x | x.2.1 0 = c}
            subset_box := ?_
            isBounded := hbdd
            isClosed := fun x hx _ => hM.closure_subset hx
            proper := fun K hK hKc =>
              isCompact_inter_preimage_of_isBounded hbdd (fun x hx _ => hM.closure_subset hx) hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx i
    have hx' : x.2.1 0 = c := hx
    rw [Fin.fin_one_eq_zero i]
    simp only [cupIntervals_a, cupIntervals_b, hx']
    constructor
    · simp
      linarith
    · simp [Fin.last]
      linarith
  · intro x hx
    refine isSubmersiveOnAt_affine L ![c, 1] hL (by rw [finrank_coords]) isOpen_univ trivial
      hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, trivial⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        simpa [L, simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero L, ?_⟩
    have hw0 : ∑ i, w i = 0 := (mem_simplexDirection w).1 hw
    rw [map_zero]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa using hw0.symm
  · intro i j x hx h1' h2'
    exfalso
    have hx' : x.2.1 0 = c := hx
    rw [Fin.fin_one_eq_zero i, hx'] at h1' h2'
    fin_cases j
    · simp at h2'
      linarith
    · simp at h1'
      linarith

/-- At a point of a family of `n`-dimensional bordisms that lies over an interval of the box
direction `i`, the manifold is submersed onto the box directions from `i` on; so there are at
most `n` of these. -/
theorem PBordSimplex.card_le_of_mem_interval {r n d l : ℕ} {k : Fin d → ℕ}
    (σ : PBordSimplex r n d k l) (i : Fin d) (j : Fin (k i + 1)) (x : Total r d l) (hx : x ∈ σ.M)
    (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i) (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    Fintype.card {m : Fin d // i ≤ m} ≤ n := by
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive i j x hx h1 h2
  have hK := hF.finrank_ker_add
  rw [finrank_ambient] at hK hc
  let g : LinearMap.ker (fderiv ℝ F x.toAmbient : Ambient r d l →ₗ[ℝ] Fin c → ℝ) →ₗ[ℝ]
      ({m : Fin d // i ≤ m} → ℝ) × (Fin l → ℝ) :=
    (LinearMap.prodMap LinearMap.id (LinearMap.funLeft ℝ ℝ Fin.succ)) ∘ₗ (cutProj r d l i) ∘ₗ
      (Submodule.subtype _)
  have hg : Function.Surjective g := by
    rintro ⟨u, v⟩
    obtain ⟨e, he, hpe⟩ := hT (u, Fin.cons (-∑ m, v m) v)
      ⟨Submodule.mem_top, (mem_simplexDirection _).2 (by simp [Fin.sum_univ_succ])⟩
    refine ⟨⟨e, by simpa using he⟩, ?_⟩
    change (LinearMap.prodMap LinearMap.id (LinearMap.funLeft ℝ ℝ Fin.succ))
      (cutProj r d l i e) = (u, v)
    rw [hpe]
    exact Prod.ext rfl (funext fun m => by simp [LinearMap.funLeft])
  have hle := LinearMap.finrank_range_le g
  rw [LinearMap.range_eq_top.2 hg, finrank_top, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  omega

/-- With one interval in each box direction, the manifold of a family of `n`-dimensional
bordisms in `d > n` box directions is empty: it lies over the interiors of the intervals, where
its projection to the box is a submersion. -/
theorem PBordSimplex.eq_empty_of_lt {r n d l : ℕ} (σ : PBordSimplex r n d (fun _ => 0) l)
    (h : n < d) : σ.M = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  let i0 : Fin d := ⟨0, by omega⟩
  have hbox := σ.subset_box x hx i0
  have hle := σ.card_le_of_mem_interval i0 0 x hx hbox.1.le hbox.2.le
  have hcard : Fintype.card {m : Fin d // i0 ≤ m} = d :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv fun m : Fin d => (Nat.zero_le m : i0 ≤ m))).trans
      (Fintype.card_fin d)
  omega

/-- With one interval in a box direction `i` such that the directions from `i` on outnumber the
dimension `n`, the manifold of a family of `n`-dimensional bordisms is empty, whatever the
intervals in the other directions: it lies over the interior of that interval, where its
projection to the box directions from `i` on is a submersion. -/
theorem PBordSimplex.eq_empty_of_lt_of_eq_zero {r n d l : ℕ} {k : Fin d → ℕ}
    (σ : PBordSimplex r n d k l) (i : Fin d) (h : n + i < d) (hk : k i = 0) : σ.M = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hbox : (σ.I i).a 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b (Fin.last (k i)) x.2.2 :=
    σ.subset_box x hx i
  have hlast : Fin.last (k i) = 0 := Fin.ext (by simp [hk])
  rw [hlast] at hbox
  have hle := σ.card_le_of_mem_interval i 0 x hx hbox.1.le hbox.2.le
  have hcard : Fintype.card {m : Fin d // i ≤ m} = d - i := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun m : Fin d => i ≤ m) = Finset.Ici i := by
      ext m
      simp
    rw [this, Fin.card_Ici]
  omega

/-- The vertical line `{c} × (0, 1)` in the plane `ℝ × (0, 1)`, with the intervals of the cup,
is a `1`-dimensional bordism: the point `c` of the line `V = ℝ`, not moving. -/
theorem PBordSimplex.exists_vline (c : ℝ) :
    ∃ σ : PBordSimplex 1 1 1 (fun _ => 1) 0,
      σ.I = (fun _ => cupIntervals) ∧ σ.M = {x | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  have hC : IsClosed {x : Total 1 1 0 | x.1 0 = c} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hbdd : Bornology.IsBounded
      (Prod.fst '' {x : Total 1 1 0 | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}) := by
    refine (Metric.isBounded_closedBall (x := (fun _ => c : Fin 1 → ℝ)) (r := 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have : x.1 = fun _ => c := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hx.1
    simp [this]
  have hclosed : ∀ x ∈ closure {x : Total 1 1 0 | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1},
      x.2 ∈ boxFamily (fun _ : Fin 1 => cupIntervals) →
        x ∈ {x : Total 1 1 0 | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
    intro x hx hbox
    have h1 : x.1 0 = c := closure_minimal (fun y hy => hy.1) hC hx
    have h2 := hbox 0
    exact ⟨h1, by simpa using h2⟩
  let L : Ambient 1 1 0 →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![coordV 1 1 0 0, coordS 1 1 0 0]
  have hL : Function.Surjective L := fun y =>
    ⟨(fun _ => y 0, 0, fun _ => y 1), by ext i; fin_cases i <;> simp [L]⟩
  have hU : IsOpen {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  have hlevel : Total.toAmbient ''
      {x : Total 1 1 0 | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} ∩
        {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} =
      {e | L e = ![c, 1]} ∩ {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} := by
    have himage : Total.toAmbient ''
        {x : Total 1 1 0 | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} =
        {e | (e.1 0 = c ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1) ∧ ∑ i, e.2.2 i = 1} :=
      image_coords_setOf fun e => e.1 0 = c ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1
    rw [himage]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, L, funext_iff, Fin.forall_fin_two]
    simp
    tauto
  refine ⟨{ I := fun _ => cupIntervals
            M := {x | x.1 0 = c ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}
            subset_box := ?_
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx i
    rw [Fin.fin_one_eq_zero i]
    simpa using hx.2
  · intro x hx
    refine isSubmersiveOnAt_affine L ![c, 1] hL (by rw [finrank_coords]) hU hx.2
      hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        simpa [L, simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero L, ?_⟩
    have hw0 : ∑ i, w i = 0 := (mem_simplexDirection w).1 hw
    rw [map_zero]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa using hw0.symm
  · intro i j x hx _ _
    refine isSubmersiveOnAt_affine L ![c, 1] hL (by rw [finrank_coords]) hU hx.2
      hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => ⟨trivial, (mem_simplexDirection _).2 (by
        simpa [L, cutProj, Fin.sum_univ_one] using congrFun he 1)⟩)
      fun w hw => ⟨(0, fun _ => w.1 ⟨i, le_rfl⟩, 0), ?_, ?_⟩
    · ext m
      fin_cases m <;> simp [L]
    · have hw0 : ∑ m, w.2 m = 0 := (mem_simplexDirection w.2).1 hw.2
      refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
      · have hm : m = ⟨i, le_rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
        rw [hm]
        simp [cutProj]
      · rw [Fin.fin_one_eq_zero m]
        simpa [cutProj] using hw0.symm

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cutting by a level of a linear functional that does not vanish on the tangent space: a local
equation of `M` at `x`, together with the functional, is a local equation of the part of `M` on
the level through `x`. -/
theorem IsLocalEquation.inter_level {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) (φ : E →L[ℝ] ℝ) {u : E} (hu : fderiv ℝ F x u = 0)
    (hφu : φ u ≠ 0) :
    IsLocalEquation (M ∩ {e | φ e = φ x}) x
      (fun e => (Fin.cons (φ e - φ x) (F e) : Fin (c + 1) → ℝ)) := by
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := h
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e - φ x) (F e) : Fin (c + 1) → ℝ))
      (φ.finCons (fderiv ℝ F x)) x :=
    HasFDerivAt.finCons (φ.hasFDerivAt.sub_const (φ x)) (hF.differentiable (by simp) _).hasFDerivAt
  refine ⟨?_, ?_, U, hU, hxU, ?_⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using φ.contDiff.sub contDiff_const
    · simpa using (contDiff_pi.1 hF) i
  · rw [hd.fderiv]
    intro y
    obtain ⟨e, he⟩ := hs (Fin.tail y)
    refine ⟨e + ((y 0 - φ e) / φ u) • u, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [div_mul_cancel₀ _ hφu]
    · simp [hu, he, Fin.tail]
  · ext z
    have := Set.ext_iff.mp hMU z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at this ⊢
    have hcons : (Fin.cons (φ z - φ x) (F z) : Fin (c + 1) → ℝ) = 0 ↔ φ z = φ x ∧ F z = 0 := by
      constructor
      · intro h0
        exact ⟨sub_eq_zero.1 (by simpa using congrFun h0 0),
          funext fun i => by simpa using congrFun h0 i.succ⟩
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using sub_eq_zero.2 h1
        · simpa using congrFun h2 i
    rw [hcons]
    tauto
end

/-- The part of a family of `(n + 1)`-dimensional bordisms on a level of the box direction `i`
that lies in one of the intervals of that direction is a family of `n`-dimensional manifolds:
the level is a regular value. -/
theorem PBordSimplex.isSubmanifold_level {r n d l : ℕ} {k : Fin d → ℕ}
    (σ : PBordSimplex r (n + 1) d k l) (i : Fin d) (j : Fin (k i + 1)) (c : ℝ)
    (hc : ∀ s, (σ.I i).a j s ≤ c ∧ c ≤ (σ.I i).b j s) :
    IsSubmanifold (n + l) (Total.toAmbient '' {x | x ∈ σ.M ∧ x.2.1 i = c}) := by
  rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
  obtain ⟨-, c', F, hc', hF, -, hT⟩ := σ.cut_submersive i j x hx (hxc ▸ (hc _).1) (hxc ▸ (hc _).2)
  obtain ⟨u, hu, hpu⟩ := hT (Pi.single ⟨i, le_rfl⟩ 1, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hφu : coordT r d l i u ≠ 0 := by
    have h1 : u.2.1 i = 1 := by
      have := congrFun (congrArg Prod.fst hpu) ⟨i, le_rfl⟩
      simpa [cutProj] using this
    rw [coordT_apply, h1]
    exact one_ne_zero
  have hset : Total.toAmbient '' {x | x ∈ σ.M ∧ x.2.1 i = c} =
      Total.toAmbient '' σ.M ∩ {e | coordT r d l i e = coordT r d l i x.toAmbient} := by
    ext e
    constructor
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hyc.trans hxc.symm⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyc⟩
      exact ⟨y, ⟨hy, (show y.2.1 i = x.2.1 i from hyc).trans hxc⟩, rfl⟩
  rw [hset]
  exact ⟨c' + 1, _, by omega, hF.inter_level (coordT r d l i) hu hφu⟩

/-! ### The fibres of a family -/

section Fibre

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The inclusion of the total space over the extended `0`-simplex as the part of the total
space over a point `s` of the extended `l`-simplex. -/
def Total.atPoint (s : ExtSimplex l) (y : Total r d 0) : Total r d l := (y.1, y.2.1, s)

/-- The linear map of ambient spaces that is the identity on `ℝ^r × ℝ^d` and sends the last
coordinate `c` to `c • s`. -/
def Ambient.atPoint (r d : ℕ) (s : ExtSimplex l) : Ambient r d 0 →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prodMap
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (0 + 1) => ℝ) 0).smulRight s.1))

/-- The components of the image under the linear map over a point. -/
theorem Ambient.atPoint_apply (s : ExtSimplex l) (e : Ambient r d 0) :
    Ambient.atPoint r d s e = (e.1, e.2.1, e.2.2 0 • s.1) := rfl

/-- A vector whose image over a point of the extended simplex is vertical is itself vertical: the
coordinates of the point sum to one. -/
theorem mem_simplexDirection_of_atPoint {s : ExtSimplex l} {e : Ambient r d 0}
    (he : (Ambient.atPoint r d s e).2.2 ∈ simplexDirection l) :
    e.2.2 ∈ simplexDirection 0 := by
  rw [mem_simplexDirection] at he ⊢
  rw [Ambient.atPoint_apply] at he
  simpa [← Finset.mul_sum, s.2] using he

/-- The inclusion into the ambient space intertwines the two maps over a point. -/
theorem Total.toAmbient_atPoint (s : ExtSimplex l) (y : Total r d 0) :
    (Total.atPoint s y).toAmbient = Ambient.atPoint r d s y.toAmbient := by
  have h1 : y.2.2.1 0 = 1 := by
    have := y.2.2.2
    rwa [Fin.sum_univ_one] at this
  rw [Ambient.atPoint_apply]
  change (y.1, y.2.1, s.1) = (y.1, y.2.1, y.2.2.1 0 • s.1)
  rw [h1, one_smul]

/-- The preimage, under the linear map over a point `s`, of the image of a set of the total
space is the image of its part over `s`. -/
theorem Ambient.atPoint_preimage_image (s : ExtSimplex l) (M : Set (Total r d l)) :
    Ambient.atPoint r d s ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' (Total.atPoint s ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [Ambient.atPoint_apply] at hxe
    have h3 : x.2.2.1 = e.2.2 0 • s.1 := congrArg (fun y => y.2.2) hxe
    have hc : e.2.2 0 = 1 := by
      have hsum := x.2.2.2
      rw [h3] at hsum
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s.2, mul_one] at hsum
      exact hsum
    have hsum : ∑ i, e.2.2 i = 1 := by rw [Fin.sum_univ_one, hc]
    refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), ?_, rfl⟩
    have : Total.atPoint s (e.1, e.2.1, ⟨e.2.2, hsum⟩) = x := by
      apply Total.toAmbient_injective
      rw [Total.toAmbient_atPoint]
      exact hxe.symm
    simpa [Set.mem_preimage, this] using hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Total.atPoint s x, hx, Total.toAmbient_atPoint s x⟩

/-- A subspace of the ambient space whose simplex components fill the directions of the simplex
spans the ambient space together with the range of the linear map over a point. -/
theorem Ambient.exists_atPoint_add (s : ExtSimplex l) (K : Submodule ℝ (Ambient r d l))
    (hK : ∀ h ∈ simplexDirection l, ∃ e ∈ K, e.2.2 = h) (y : Ambient r d l) :
    ∃ e' : Ambient r d 0, ∃ e ∈ K, y = Ambient.atPoint r d s e' + e := by
  set c : ℝ := ∑ i, y.2.2 i with hc
  have hw : y.2.2 - c • s.1 ∈ simplexDirection l := by
    rw [mem_simplexDirection]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, s.2, hc]
  obtain ⟨e, heK, he⟩ := hK _ hw
  refine ⟨(y.1 - e.1, y.2.1 - e.2.1, fun _ => c), e, heK, ?_⟩
  rw [Ambient.atPoint_apply]
  ext : 1
  · simp
  · ext : 1
    · simp
    · simp [he]

/-- The member of a family of bordisms over any point `s` of the extended simplex is a bordism:
a `0`-simplex, with the intervals at `s`. -/
theorem PBordSimplex.exists_fibre (σ : PBordSimplex r n d k l) (s : ExtSimplex l) :
    ∃ τ : PBordSimplex r n d k 0,
      (∀ i j t, (τ.I i).a j t = (σ.I i).a j s ∧ (τ.I i).b j t = (σ.I i).b j s) ∧
        τ.M = {y | (y.1, y.2.1, s) ∈ σ.M} := by
  let I : ∀ i : Fin d, IntSimplex (k i) 0 := fun i =>
    { a := fun j _ => (σ.I i).a j s
      b := fun j _ => (σ.I i).b j s
      smooth_a := fun j => ExtSimplex.isSmooth_const _
      smooth_b := fun j => ExtSimplex.isSmooth_const _
      lt := fun j _ => (σ.I i).lt j s
      a_mono := fun i' j h _ => (σ.I i).a_mono i' j h s
      b_mono := fun i' j h _ => (σ.I i).b_mono i' j h s }
  have hcont : Continuous (Total.atPoint (r := r) (d := d) s) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hbdd : Bornology.IsBounded (Prod.fst '' (Total.atPoint s ⁻¹' σ.M)) := by
    refine σ.isBounded.subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨Total.atPoint s x, hx, rfl⟩
  have hclosed : ∀ x ∈ closure (Total.atPoint s ⁻¹' σ.M), x.2 ∈ boxFamily I →
      x ∈ Total.atPoint s ⁻¹' σ.M :=
    fun x hx hbox => σ.isClosed _ (hcont.closure_preimage_subset _ hx) hbox
  refine ⟨{ I := I
            M := Total.atPoint s ⁻¹' σ.M
            subset_box := fun x hx => σ.subset_box _ hx
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, fun i j t => ⟨rfl, rfl⟩, rfl⟩
  · intro x hx
    rw [← Ambient.atPoint_preimage_image]
    have h := σ.submersion _ hx
    rw [Total.toAmbient_atPoint] at h
    refine h.preimage_linear (Ambient.atPoint r d s) ?_ ?_ ?_ fun e he =>
      mem_simplexDirection_of_atPoint he
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      exact Ambient.exists_atPoint_add s K (fun h hh => hK h hh) y
    · intro K hK w' hw'
      refine ⟨0, ?_, ?_⟩
      · rw [map_zero]
        exact K.zero_mem
      · rw [map_zero, eq_zero_of_mem_simplexDirection_zero hw']
  · intro i j x hx h1 h2
    rw [← Ambient.atPoint_preimage_image]
    have h := σ.cut_submersive i j _ hx h1 h2
    rw [Total.toAmbient_atPoint] at h
    refine h.preimage_linear (Ambient.atPoint r d s) ?_ ?_ ?_ fun e he =>
      ⟨trivial, mem_simplexDirection_of_atPoint he.2⟩
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      refine Ambient.exists_atPoint_add s K (fun h hh => ?_) y
      obtain ⟨e, heK, he⟩ := hK (0, h) ⟨Submodule.mem_top, hh⟩
      exact ⟨e, heK, congrArg Prod.snd he⟩
    · rintro K hK ⟨u, h'⟩ ⟨-, hh'⟩
      obtain ⟨e, heK, he⟩ := hK (u, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) = u := congrArg Prod.fst he
      have he2 : e.2.2 = 0 := congrArg Prod.snd he
      refine ⟨(e.1, e.2.1, 0), ?_, ?_⟩
      · have : Ambient.atPoint r d s (e.1, e.2.1, 0) = e := by
          rw [Ambient.atPoint_apply]
          simp [← he2]
        rw [this]
        exact heK
      · change ((fun j : {j : Fin d // i ≤ j} => e.2.1 j.1), (0 : Fin (0 + 1) → ℝ)) = (u, h')
        have hh0 : h' = 0 := eq_zero_of_mem_simplexDirection_zero hh'
        rw [he1, hh0]

end Fibre

/-! ### Gluing -/

section Glue

variable {r n d l : ℕ} {k k₁ k₂ : Fin d → ℕ}

/-- The part of the total space over a family of boxes is open. -/
theorem isOpen_preimage_boxFamily (r : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    IsOpen (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  have h : (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) = Total.toAmbient ⁻¹' W :=
    Set.ext fun x => (hW x).symm
  rw [h]
  exact hWo.preimage Total.continuous_toAmbient

/-- If two families of bordisms agree over the overlap of their families of boxes, then near
each point of the first the union of the two manifolds is the first manifold. -/
theorem PBordSimplex.exists_isOpen_union_inter (σ₁ : PBordSimplex r n d k₁ l)
    (σ₂ : PBordSimplex r n d k₂ l)
    (hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (x : Total r d l) (hx : x ∈ σ₁.M) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' σ₁.M ∩ W = Total.toAmbient '' (σ₁.M ∪ σ₂.M) ∩ W := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r σ₁.I
  refine ⟨W, hWo, (hW x).2 (σ₁.subset_box x hx), ?_⟩
  ext e
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, heW⟩
    exact ⟨⟨y, Or.inl hy, rfl⟩, heW⟩
  · rintro ⟨⟨y, hy | hy, rfl⟩, heW⟩
    · exact ⟨⟨y, hy, rfl⟩, heW⟩
    · have h2 : y ∈ σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := ⟨hy, (hW y).1 heW⟩
      rw [← hM] at h2
      exact ⟨⟨y, h2.1, rfl⟩, heW⟩

/-- If two families of bordisms agree over the overlap of their families of boxes, then a
limit point of the second manifold over the boxes of the first lies in the first manifold. -/
theorem PBordSimplex.mem_of_mem_closure_of_inter_eq (σ₁ : PBordSimplex r n d k₁ l)
    (σ₂ : PBordSimplex r n d k₂ l)
    (hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (x : Total r d l) (hx : x ∈ closure σ₂.M) (hbox : x.2 ∈ boxFamily σ₁.I) : x ∈ σ₁.M := by
  have h := (isOpen_preimage_boxFamily r σ₁.I).inter_closure (t := σ₂.M) ⟨hbox, hx⟩
  rw [Set.inter_comm, ← hM] at h
  exact σ₁.isClosed x (closure_mono Set.inter_subset_left h) hbox

/-- Gluing.  Two families of bordisms whose families of boxes cover the boxes of a family `I`
of intervals, and whose manifolds agree over the overlap of their boxes, glue to a family of
bordisms with the intervals `I`, provided that every point of the union over an interval of `I`
lies in one of the two manifolds over one of its own intervals. -/
theorem PBordSimplex.exists_glue (I : ∀ i : Fin d, IntSimplex (k i) l)
    (σ₁ : PBordSimplex r n d k₁ l) (σ₂ : PBordSimplex r n d k₂ l)
    (h₁ : boxFamily σ₁.I ⊆ boxFamily I) (h₂ : boxFamily σ₂.I ⊆ boxFamily I)
    (hcover : boxFamily I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I)
    (hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (hcut : ∀ (i : Fin d) (j : Fin (k i + 1)) (x : Total r d l), x ∈ σ₁.M ∪ σ₂.M →
      (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
        (x ∈ σ₁.M ∧ ∃ j₁, (σ₁.I i).a j₁ x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ₁.I i).b j₁ x.2.2) ∨
        (x ∈ σ₂.M ∧ ∃ j₂, (σ₂.I i).a j₂ x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ₂.I i).b j₂ x.2.2)) :
    ∃ σ : PBordSimplex r n d k l, σ.I = I ∧ σ.M = σ₁.M ∪ σ₂.M := by
  have hM' : σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I = σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I := hM.symm
  have hbdd : Bornology.IsBounded (Prod.fst '' (σ₁.M ∪ σ₂.M)) := by
    rw [Set.image_union]
    exact σ₁.isBounded.union σ₂.isBounded
  have hclosed : ∀ x ∈ closure (σ₁.M ∪ σ₂.M), x.2 ∈ boxFamily I → x ∈ σ₁.M ∪ σ₂.M := by
    intro x hx hbox
    rw [closure_union] at hx
    rcases hcover hbox with hb | hb
    · rcases hx with hx | hx
      · exact Or.inl (σ₁.isClosed x hx hb)
      · exact Or.inl (σ₁.mem_of_mem_closure_of_inter_eq σ₂ hM x hx hb)
    · rcases hx with hx | hx
      · exact Or.inr (σ₂.mem_of_mem_closure_of_inter_eq σ₁ hM' x hx hb)
      · exact Or.inr (σ₂.isClosed x hx hb)
  have hloc₂ : ∀ x ∈ σ₂.M, ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' σ₂.M ∩ W = Total.toAmbient '' (σ₁.M ∪ σ₂.M) ∩ W := by
    intro x hx
    rw [Set.union_comm]
    exact σ₂.exists_isOpen_union_inter σ₁ hM' x hx
  refine ⟨{ I := I
            M := σ₁.M ∪ σ₂.M
            subset_box := ?_
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · rintro x (hx | hx)
    · exact h₁ (σ₁.subset_box x hx)
    · exact h₂ (σ₂.subset_box x hx)
  · rintro x (hx | hx)
    · obtain ⟨W, hW, hxW, hWeq⟩ := σ₁.exists_isOpen_union_inter σ₂ hM x hx
      exact (σ₁.submersion x hx).congr_inter hW hxW hWeq
    · obtain ⟨W, hW, hxW, hWeq⟩ := hloc₂ x hx
      exact (σ₂.submersion x hx).congr_inter hW hxW hWeq
  · intro i j x hx h1 h2
    rcases hcut i j x hx h1 h2 with ⟨hx₁, j₁, ha, hb⟩ | ⟨hx₂, j₂, ha, hb⟩
    · obtain ⟨W, hW, hxW, hWeq⟩ := σ₁.exists_isOpen_union_inter σ₂ hM x hx₁
      exact (σ₁.cut_submersive i j₁ x hx₁ ha hb).congr_inter hW hxW hWeq
    · obtain ⟨W, hW, hxW, hWeq⟩ := hloc₂ x hx₂
      exact (σ₂.cut_submersive i j₂ x hx₂ ha hb).congr_inter hW hxW hWeq

end Glue

/-! ### Concatenation of intervals and the strict Segal condition -/

section Concat

variable {p q l : ℕ}

/-- Concatenation of two families of ordered intervals, the last interval of the first family
being the first interval of the second: the intervals of the first family, followed by the
remaining intervals of the second. -/
def IntSimplex.concat (I₁ : IntSimplex p l) (I₂ : IntSimplex q l)
    (ha : I₁.a (Fin.last p) = I₂.a 0) (hb : I₁.b (Fin.last p) = I₂.b 0) :
    IntSimplex (p + q) l where
  a j := if h : (j : ℕ) ≤ p then I₁.a ⟨j, Nat.lt_succ_of_le h⟩ else I₂.a ⟨j - p, by omega⟩
  b j := if h : (j : ℕ) ≤ p then I₁.b ⟨j, Nat.lt_succ_of_le h⟩ else I₂.b ⟨j - p, by omega⟩
  smooth_a j := by
    split
    · exact I₁.smooth_a _
    · exact I₂.smooth_a _
  smooth_b j := by
    split
    · exact I₁.smooth_b _
    · exact I₂.smooth_b _
  lt j s := by
    by_cases h : (j : ℕ) ≤ p
    · simp only [dif_pos h]
      exact I₁.lt _ s
    · simp only [dif_neg h]
      exact I₂.lt _ s
  a_mono i j hij s := by
    by_cases hi : (i : ℕ) ≤ p <;> by_cases hj : (j : ℕ) ≤ p
    · simp only [dif_pos hi, dif_pos hj]
      exact I₁.a_mono _ _ (Fin.mk_le_mk.2 hij) s
    · simp only [dif_pos hi, dif_neg hj]
      calc I₁.a ⟨i, Nat.lt_succ_of_le hi⟩ s ≤ I₁.a (Fin.last p) s :=
            I₁.a_mono _ _ (Fin.le_last _) s
        _ = I₂.a 0 s := by rw [ha]
        _ ≤ _ := I₂.a_mono _ _ (Fin.zero_le _) s
    · exact absurd (le_trans (Fin.le_def.1 hij) hj) hi
    · simp only [dif_neg hi, dif_neg hj]
      exact I₂.a_mono _ _ (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hij p)) s
  b_mono i j hij s := by
    by_cases hi : (i : ℕ) ≤ p <;> by_cases hj : (j : ℕ) ≤ p
    · simp only [dif_pos hi, dif_pos hj]
      exact I₁.b_mono _ _ (Fin.mk_le_mk.2 hij) s
    · simp only [dif_pos hi, dif_neg hj]
      calc I₁.b ⟨i, Nat.lt_succ_of_le hi⟩ s ≤ I₁.b (Fin.last p) s :=
            I₁.b_mono _ _ (Fin.le_last _) s
        _ = I₂.b 0 s := by rw [hb]
        _ ≤ _ := I₂.b_mono _ _ (Fin.zero_le _) s
    · exact absurd (le_trans (Fin.le_def.1 hij) hj) hi
    · simp only [dif_neg hi, dif_neg hj]
      exact I₂.b_mono _ _ (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hij p)) s

variable (I₁ : IntSimplex p l) (I₂ : IntSimplex q l)
  (ha : I₁.a (Fin.last p) = I₂.a 0) (hb : I₁.b (Fin.last p) = I₂.b 0)

/-- The end points of the `j`-th interval of a concatenation, `j ≤ p`. -/
theorem IntSimplex.concat_of_le (j : Fin (p + q + 1)) (h : (j : ℕ) ≤ p) :
    (I₁.concat I₂ ha hb).a j = I₁.a ⟨j, Nat.lt_succ_of_le h⟩ ∧
      (I₁.concat I₂ ha hb).b j = I₁.b ⟨j, Nat.lt_succ_of_le h⟩ :=
  ⟨dif_pos h, dif_pos h⟩

/-- The end points of the `j`-th interval of a concatenation, `p ≤ j`. -/
theorem IntSimplex.concat_of_ge (j : Fin (p + q + 1)) (h : p ≤ (j : ℕ)) :
    (I₁.concat I₂ ha hb).a j = I₂.a ⟨j - p, by omega⟩ ∧
      (I₁.concat I₂ ha hb).b j = I₂.b ⟨j - p, by omega⟩ := by
  rcases h.eq_or_lt with h | h
  · have hle : (j : ℕ) ≤ p := h ▸ le_rfl
    have h0 : (⟨j - p, by omega⟩ : Fin (q + 1)) = 0 := Fin.ext (by simp [← h])
    have hl : (⟨j, Nat.lt_succ_of_le hle⟩ : Fin (p + 1)) = Fin.last p := Fin.ext h.symm
    rw [h0]
    refine ⟨(dif_pos hle).trans ?_, (dif_pos hle).trans ?_⟩
    · rw [hl, ha]
    · rw [hl, hb]
  · exact ⟨dif_neg (not_le.2 h), dif_neg (not_le.2 h)⟩

/-- The first `p + 1` intervals of a concatenation form the first family. -/
theorem IntSimplex.reindex_concat_front (g : Fin (p + 1) →o Fin (p + q + 1))
    (hg : ∀ j, (g j : ℕ) = j) : (I₁.concat I₂ ha hb).reindex g = I₁ := by
  have h : ∀ j, (g j : ℕ) ≤ p := fun j => by
    rw [hg]
    exact Nat.le_of_lt_succ j.2
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact ((I₁.concat_of_le I₂ ha hb (g j) (h j)).1).trans (congrArg I₁.a (Fin.ext (hg j)))
  · exact ((I₁.concat_of_le I₂ ha hb (g j) (h j)).2).trans (congrArg I₁.b (Fin.ext (hg j)))

/-- The last `q + 1` intervals of a concatenation form the second family. -/
theorem IntSimplex.reindex_concat_back (g : Fin (q + 1) →o Fin (p + q + 1))
    (hg : ∀ j, (g j : ℕ) = j + p) : (I₁.concat I₂ ha hb).reindex g = I₂ := by
  have h : ∀ j, p ≤ (g j : ℕ) := fun j => by
    rw [hg]
    exact Nat.le_add_left _ _
  have hsub : ∀ j, (g j : ℕ) - p = j := fun j => by
    rw [hg]
    exact Nat.add_sub_cancel _ _
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact ((I₁.concat_of_ge I₂ ha hb (g j) (h j)).1).trans (congrArg I₂.a (Fin.ext (hsub j)))
  · exact ((I₁.concat_of_ge I₂ ha hb (g j) (h j)).2).trans (congrArg I₂.b (Fin.ext (hsub j)))

/-- A family of `p + q + 1` ordered intervals is the concatenation of its first `p + 1` and its
last `q + 1` intervals. -/
theorem IntSimplex.eq_concat_of_reindex (I : IntSimplex (p + q) l)
    (g₁ : Fin (p + 1) →o Fin (p + q + 1)) (g₂ : Fin (q + 1) →o Fin (p + q + 1))
    (hg₁ : ∀ j, (g₁ j : ℕ) = j) (hg₂ : ∀ j, (g₂ j : ℕ) = j + p)
    (h₁ : I.reindex g₁ = I₁) (h₂ : I.reindex g₂ = I₂) : I = I₁.concat I₂ ha hb := by
  subst h₁ h₂
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : (j : ℕ) ≤ p
    · refine Eq.trans ?_ ((IntSimplex.concat_of_le _ _ ha hb j h).1).symm
      exact congrArg I.a (Fin.ext ((hg₁ ⟨j, Nat.lt_succ_of_le h⟩).symm))
    · refine Eq.trans ?_ ((IntSimplex.concat_of_ge _ _ ha hb j (le_of_not_ge h)).1).symm
      exact congrArg I.a (Fin.ext (by rw [hg₂]; simp only; omega))
  · by_cases h : (j : ℕ) ≤ p
    · refine Eq.trans ?_ ((IntSimplex.concat_of_le _ _ ha hb j h).2).symm
      exact congrArg I.b (Fin.ext ((hg₁ ⟨j, Nat.lt_succ_of_le h⟩).symm))
    · refine Eq.trans ?_ ((IntSimplex.concat_of_ge _ _ ha hb j (le_of_not_ge h)).2).symm
      exact congrArg I.b (Fin.ext (by rw [hg₂]; simp only; omega))

/-- A family of `p + q + 1` ordered intervals is determined by its first `p + 1` and its last
`q + 1` intervals. -/
theorem IntSimplex.eq_of_reindex_eq (I I' : IntSimplex (p + q) l)
    (g₁ : Fin (p + 1) →o Fin (p + q + 1)) (g₂ : Fin (q + 1) →o Fin (p + q + 1))
    (hg₁ : ∀ j, (g₁ j : ℕ) = j) (hg₂ : ∀ j, (g₂ j : ℕ) = j + p)
    (h₁ : I.reindex g₁ = I'.reindex g₁) (h₂ : I.reindex g₂ = I'.reindex g₂) : I = I' := by
  have hg : g₁ (Fin.last p) = g₂ 0 := Fin.ext (by rw [hg₁, hg₂]; simp)
  have ha : (I'.reindex g₁).a (Fin.last p) = (I'.reindex g₂).a 0 :=
    funext fun s => congrArg (fun j => I'.a j s) hg
  have hb : (I'.reindex g₁).b (Fin.last p) = (I'.reindex g₂).b 0 :=
    funext fun s => congrArg (fun j => I'.b j s) hg
  exact (IntSimplex.eq_concat_of_reindex _ _ ha hb I g₁ g₂ hg₁ hg₂ h₁ h₂).trans
    (IntSimplex.eq_concat_of_reindex _ _ ha hb I' g₁ g₂ hg₁ hg₂ rfl rfl).symm

/-- In one cutting direction, the boxes of a family of `p + q + 1` ordered intervals are covered
by the boxes of its first `p + 1` and of its last `q + 1` intervals. -/
theorem boxFamily_subset_union_reindex (I : ∀ _ : Fin 1, IntSimplex (p + q) l)
    (g₁ : Fin (p + 1) →o Fin (p + q + 1)) (g₂ : Fin (q + 1) →o Fin (p + q + 1))
    (hg₁ : ∀ j, (g₁ j : ℕ) = j) (hg₂ : ∀ j, (g₂ j : ℕ) = j + p) :
    boxFamily I ⊆ boxFamily (fun i => (I i).reindex g₁) ∪
      boxFamily fun i => (I i).reindex g₂ := by
  have h0 : g₁ 0 = 0 := Fin.ext (by rw [hg₁]; rfl)
  have hl : g₂ (Fin.last q) = Fin.last (p + q) := Fin.ext (by rw [hg₂]; simp [add_comm])
  have hg : g₂ 0 = g₁ (Fin.last p) := Fin.ext (by rw [hg₁, hg₂]; simp)
  intro x hx
  by_cases hlt : x.1 0 < (I 0).b (g₁ (Fin.last p)) x.2
  · refine Or.inl fun i => ?_
    rw [Subsingleton.elim i 0]
    refine ⟨?_, hlt⟩
    change (I 0).a (g₁ 0) x.2 < x.1 0
    rw [h0]
    exact (hx 0).1
  · refine Or.inr fun i => ?_
    rw [Subsingleton.elim i 0]
    constructor
    · change (I 0).a (g₂ 0) x.2 < x.1 0
      rw [hg]
      exact lt_of_lt_of_le ((I 0).lt _ _) (not_lt.1 hlt)
    · change x.1 0 < (I 0).b (g₂ (Fin.last q)) x.2
      rw [hl]
      exact (hx 0).2

end Concat

section GlueConcat

variable {r n p q l : ℕ}

/-- The strict Segal condition in one cutting direction.  Let `σ₁` and `σ₂` be families of
bordisms with `p + 1` and `q + 1` intervals such that the last interval of `σ₁` is the first
interval of `σ₂` and the two manifolds agree over it.  Then there is exactly one family with
`p + q + 1` intervals whose part over the first `p + 1` intervals is `σ₁` and whose part over the
last `q + 1` intervals is `σ₂`: the union of the two manifolds, with the concatenated
intervals. -/
theorem PBordSimplex.existsUnique_glue
    (c₁ : Fin (0 + 1) →o Fin (p + 1)) (c₂ : Fin (0 + 1) →o Fin (q + 1))
    (g₁ : Fin (p + 1) →o Fin (p + q + 1)) (g₂ : Fin (q + 1) →o Fin (p + q + 1))
    (hc₁ : c₁ 0 = Fin.last p) (hc₂ : c₂ 0 = 0)
    (hg₁ : ∀ j, (g₁ j : ℕ) = j) (hg₂ : ∀ j, (g₂ j : ℕ) = j + p)
    (σ₁ : PBordSimplex r n 1 (fun _ => p) l) (σ₂ : PBordSimplex r n 1 (fun _ => q) l)
    (hI : (fun i => (σ₁.I i).reindex c₁) = fun i => (σ₂.I i).reindex c₂)
    (hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₁.I i).reindex c₁) =
      σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₂.I i).reindex c₂)) :
    ∃! σ : PBordSimplex r n 1 (fun _ => p + q) l,
      ((fun i => (σ.I i).reindex g₁) = σ₁.I ∧
        σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex g₁) = σ₁.M) ∧
      ((fun i => (σ.I i).reindex g₂) = σ₂.I ∧
        σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex g₂) = σ₂.M) := by
  have ha : ∀ i, (σ₁.I i).a (Fin.last p) = (σ₂.I i).a 0 := fun i => by
    have h := congrArg (fun J : IntSimplex 0 l => J.a 0) (congrFun hI i)
    rw [← hc₁, ← hc₂]
    exact h
  have hb : ∀ i, (σ₁.I i).b (Fin.last p) = (σ₂.I i).b 0 := fun i => by
    have h := congrArg (fun J : IntSimplex 0 l => J.b 0) (congrFun hI i)
    rw [← hc₁, ← hc₂]
    exact h
  set I : ∀ _ : Fin 1, IntSimplex (p + q) l :=
    fun i => (σ₁.I i).concat (σ₂.I i) (ha i) (hb i) with hIdef
  have hA0 : ∀ i, (I i).a 0 = (σ₁.I i).a 0 := fun i =>
    ((σ₁.I i).concat_of_le (σ₂.I i) (ha i) (hb i) 0 (Nat.zero_le p)).1
  have hBl : ∀ i, (I i).b (Fin.last (p + q)) = (σ₂.I i).b (Fin.last q) := fun i =>
    (((σ₁.I i).concat_of_ge (σ₂.I i) (ha i) (hb i) (Fin.last (p + q))
      (Nat.le_add_right p q)).2).trans
      (congrArg (σ₂.I i).b (Fin.ext (Nat.add_sub_cancel_left p q)))
  have h₁ : boxFamily σ₁.I ⊆ boxFamily I := by
    intro x hx i
    obtain ⟨h1, h2⟩ := hx i
    refine ⟨by rw [hA0]; exact h1, ?_⟩
    rw [hBl]
    calc x.1 i < (σ₁.I i).b (Fin.last p) x.2 := h2
      _ = (σ₂.I i).b 0 x.2 := by rw [hb i]
      _ ≤ (σ₂.I i).b (Fin.last q) x.2 := (σ₂.I i).b_mono _ _ (Fin.zero_le _) _
  have h₂ : boxFamily σ₂.I ⊆ boxFamily I := by
    intro x hx i
    obtain ⟨h1, h2⟩ := hx i
    refine ⟨?_, by rw [hBl]; exact h2⟩
    rw [hA0]
    calc (σ₁.I i).a 0 x.2 ≤ (σ₁.I i).a (Fin.last p) x.2 :=
          (σ₁.I i).a_mono _ _ (Fin.zero_le _) _
      _ = (σ₂.I i).a 0 x.2 := by rw [ha i]
      _ < x.1 i := h1
  have hcover : boxFamily I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I := by
    intro x hx
    by_cases hlt : x.1 0 < (σ₁.I 0).b (Fin.last p) x.2
    · refine Or.inl fun i => ?_
      rw [Subsingleton.elim i 0]
      exact ⟨by rw [← hA0]; exact (hx 0).1, hlt⟩
    · refine Or.inr fun i => ?_
      rw [Subsingleton.elim i 0]
      refine ⟨?_, by rw [← hBl]; exact (hx 0).2⟩
      calc (σ₂.I 0).a 0 x.2 = (σ₁.I 0).a (Fin.last p) x.2 := by rw [ha 0]
        _ < (σ₁.I 0).b (Fin.last p) x.2 := (σ₁.I 0).lt _ _
        _ ≤ x.1 0 := not_lt.1 hlt
  have hMM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    ext x
    constructor
    · rintro ⟨hx₁, hxb₂⟩
      have hJ : x.2 ∈ boxFamily (fun i => (σ₁.I i).reindex c₁) := fun i => by
        constructor
        · change (σ₁.I i).a (c₁ 0) x.2.2 < x.2.1 i
          rw [hc₁, ha i]
          exact (hxb₂ i).1
        · change x.2.1 i < (σ₁.I i).b (c₁ (Fin.last 0)) x.2.2
          rw [show c₁ (Fin.last 0) = Fin.last p from hc₁]
          exact (σ₁.subset_box x hx₁ i).2
      have h2 : x ∈ σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₂.I i).reindex c₂) :=
        hM.subset ⟨hx₁, hJ⟩
      exact ⟨h2.1, σ₁.subset_box x hx₁⟩
    · rintro ⟨hx₂, hxb₁⟩
      have hJ : x.2 ∈ boxFamily (fun i => (σ₂.I i).reindex c₂) := fun i => by
        constructor
        · change (σ₂.I i).a (c₂ 0) x.2.2 < x.2.1 i
          rw [hc₂]
          exact (σ₂.subset_box x hx₂ i).1
        · change x.2.1 i < (σ₂.I i).b (c₂ (Fin.last 0)) x.2.2
          rw [show c₂ (Fin.last 0) = 0 from hc₂, ← hb i]
          exact (hxb₁ i).2
      have h2 : x ∈ σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₁.I i).reindex c₁) :=
        hM.symm.subset ⟨hx₂, hJ⟩
      exact ⟨h2.1, σ₂.subset_box x hx₂⟩
  have hcut : ∀ (i : Fin 1) (j : Fin (p + q + 1)) (x : Total r 1 l), x ∈ σ₁.M ∪ σ₂.M →
      (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
        (x ∈ σ₁.M ∧ ∃ j₁, (σ₁.I i).a j₁ x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ₁.I i).b j₁ x.2.2) ∨
        (x ∈ σ₂.M ∧ ∃ j₂, (σ₂.I i).a j₂ x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ₂.I i).b j₂ x.2.2) := by
    intro i j x hx h1 h2
    by_cases hj : (j : ℕ) ≤ p
    · obtain ⟨e1, e2⟩ := (σ₁.I i).concat_of_le (σ₂.I i) (ha i) (hb i) j hj
      rw [e1] at h1
      rw [e2] at h2
      rcases hx with hx₁ | hx₂
      · exact Or.inl ⟨hx₁, _, h1, h2⟩
      · refine Or.inr ⟨hx₂, 0, ((σ₂.subset_box x hx₂ i).1).le, ?_⟩
        calc x.2.1 i ≤ (σ₁.I i).b ⟨j, Nat.lt_succ_of_le hj⟩ x.2.2 := h2
          _ ≤ (σ₁.I i).b (Fin.last p) x.2.2 := (σ₁.I i).b_mono _ _ (Fin.le_last _) _
          _ = (σ₂.I i).b 0 x.2.2 := by rw [hb i]
    · obtain ⟨e1, e2⟩ := (σ₁.I i).concat_of_ge (σ₂.I i) (ha i) (hb i) j (le_of_not_ge hj)
      rw [e1] at h1
      rw [e2] at h2
      rcases hx with hx₁ | hx₂
      · refine Or.inl ⟨hx₁, Fin.last p, ?_, ((σ₁.subset_box x hx₁ i).2).le⟩
        calc (σ₁.I i).a (Fin.last p) x.2.2 = (σ₂.I i).a 0 x.2.2 := by rw [ha i]
          _ ≤ (σ₂.I i).a ⟨j - p, by omega⟩ x.2.2 := (σ₂.I i).a_mono _ _ (Fin.zero_le _) _
          _ ≤ x.2.1 i := h1
      · exact Or.inr ⟨hx₂, _, h1, h2⟩
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_glue I σ₁ σ₂ h₁ h₂ hcover hMM hcut
  have hfront : (fun i => (σ.I i).reindex g₁) = σ₁.I := by
    rw [hσI]
    exact funext fun i => (σ₁.I i).reindex_concat_front (σ₂.I i) (ha i) (hb i) g₁ hg₁
  have hback : (fun i => (σ.I i).reindex g₂) = σ₂.I := by
    rw [hσI]
    exact funext fun i => (σ₁.I i).reindex_concat_back (σ₂.I i) (ha i) (hb i) g₂ hg₂
  refine ⟨σ, ⟨⟨hfront, ?_⟩, ⟨hback, ?_⟩⟩, ?_⟩
  · rw [hfront, hσM]
    ext x
    constructor
    · rintro ⟨hx | hx, hbx⟩
      · exact hx
      · exact (hMM.symm.subset ⟨hx, hbx⟩).1
    · exact fun hx => ⟨Or.inl hx, σ₁.subset_box x hx⟩
  · rw [hback, hσM]
    ext x
    constructor
    · rintro ⟨hx | hx, hbx⟩
      · exact (hMM.subset ⟨hx, hbx⟩).1
      · exact hx
    · exact fun hx => ⟨Or.inr hx, σ₂.subset_box x hx⟩
  · rintro τ ⟨⟨hτ₁, hτM₁⟩, ⟨hτ₂, hτM₂⟩⟩
    have hτI : τ.I = I := funext fun i =>
      IntSimplex.eq_concat_of_reindex (σ₁.I i) (σ₂.I i) (ha i) (hb i) (τ.I i) g₁ g₂ hg₁ hg₂
        (congrFun hτ₁ i) (congrFun hτ₂ i)
    refine PBordSimplex.ext (hτI.trans hσI.symm) ?_
    rw [hσM]
    rw [hτ₁] at hτM₁
    rw [hτ₂] at hτM₂
    ext x
    constructor
    · intro hx
      have hbx := τ.subset_box x hx
      rw [hτI] at hbx
      rcases hcover hbx with h | h
      · exact Or.inl (hτM₁.subset ⟨hx, h⟩)
      · exact Or.inr (hτM₂.subset ⟨hx, h⟩)
    · rintro (hx | hx)
      · exact (hτM₁.symm.subset hx).1
      · exact (hτM₂.symm.subset hx).1

end GlueConcat

/-! ### Linear changes of coordinates of `V` -/

section Linear

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The map of total spaces induced by a linear map of `V = ℝ^r`. -/
def Total.mapV (A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) (x : Total r d l) : Total r d l :=
  (A x.1, x.2)

/-- The linear map of ambient spaces induced by a linear map of `V = ℝ^r`. -/
def Ambient.mapV (A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) (d l : ℕ) :
    Ambient r d l →L[ℝ] Ambient r d l :=
  A.prodMap (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))

/-- The preimage, under the linear map induced by an automorphism of `V`, of the image of a set
of the total space is the image of its preimage. -/
theorem Ambient.mapV_preimage_image (A : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ))
    (M : Set (Total r d l)) :
    Ambient.mapV (A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) d l ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' (Total.mapV (A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨y, hy, hye⟩
    have h1 : y.1 = A e.1 := congrArg Prod.fst hye
    have h2 : y.2.1 = e.2.1 := congrArg (fun z => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
    refine ⟨(e.1, y.2), ?_, Prod.ext rfl (Prod.ext h2 h3)⟩
    have : Total.mapV (A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) (e.1, y.2) = y :=
      Prod.ext h1.symm rfl
    exact this ▸ hy
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- A family of bordisms embedded in `V × ℝ^d` does not depend on the linear coordinates of
`V = ℝ^r`: its image under a linear automorphism of `V` is a family of bordisms with the same
intervals. -/
theorem PBordSimplex.exists_image_linearEquiv (σ : PBordSimplex r n d k l)
    (A : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = {x | (A.symm x.1, x.2) ∈ σ.M} := by
  set B : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := (A.symm : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) with hB
  have hcont : Continuous (Total.mapV (d := d) (l := l) B) :=
    (B.continuous.comp continuous_fst).prodMk continuous_snd
  have hbdd : Bornology.IsBounded (Prod.fst '' (Total.mapV B ⁻¹' σ.M)) := by
    refine ((A : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)).lipschitz.isBounded_image σ.isBounded).subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨A.symm x.1, ⟨_, hx, rfl⟩, A.apply_symm_apply x.1⟩
  have hclosed : ∀ x ∈ closure (Total.mapV B ⁻¹' σ.M), x.2 ∈ boxFamily σ.I →
      x ∈ Total.mapV B ⁻¹' σ.M :=
    fun x hx hbox => σ.isClosed (Total.mapV B x) (hcont.closure_preimage_subset _ hx) hbox
  have hL1 : ∀ (K : Submodule ℝ (Ambient r d l)) (y : Ambient r d l),
      ∃ e' : Ambient r d l, ∃ e ∈ K, y = Ambient.mapV B d l e' + e := fun K y =>
    ⟨(A y.1, y.2), 0, K.zero_mem, by
      rw [add_zero]
      exact Prod.ext (A.symm_apply_apply y.1).symm rfl⟩
  have hL2 : ∀ e : Ambient r d l, Ambient.mapV B d l (A e.1, e.2) = e := fun e =>
    Prod.ext (A.symm_apply_apply e.1) rfl
  refine ⟨{ I := σ.I
            M := Total.mapV B ⁻¹' σ.M
            subset_box := fun x hx => σ.subset_box (Total.mapV B x) hx
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx
    rw [hB, ← Ambient.mapV_preimage_image A.symm]
    refine (σ.submersion (Total.mapV B x) hx).preimage_linear (Ambient.mapV B d l) rfl
      (fun K _ y => hL1 K y) (fun K hK w' hw' => ?_) fun _ he => he
    obtain ⟨e, heK, he⟩ := hK w' hw'
    exact ⟨(A e.1, e.2), (hL2 e).symm ▸ heK, he⟩
  · intro i j x hx h1 h2
    rw [hB, ← Ambient.mapV_preimage_image A.symm]
    refine (σ.cut_submersive i j (Total.mapV B x) hx h1 h2).preimage_linear (Ambient.mapV B d l) rfl
      (fun K _ y => hL1 K y) (fun K hK w' hw' => ?_) fun _ he => he
    obtain ⟨e, heK, he⟩ := hK w' hw'
    exact ⟨(A e.1, e.2), (hL2 e).symm ▸ heK, he⟩

end Linear

/-! ### Cutting down to smaller boxes -/

section Restrict

variable {r n d l : ℕ} {k k' : Fin d → ℕ}

/-- Cutting a family of bordisms down to a smaller family of boxes.  If the boxes spanned by
intervals `I'` lie in the boxes of the family and each interval of `I'` lies, for all parameters,
in one of the intervals of the family, then the part of the family over the boxes of `I'` is a
family of bordisms with the intervals `I'`. -/
theorem PBordSimplex.exists_restrict (σ : PBordSimplex r n d k l)
    (I' : ∀ i : Fin d, IntSimplex (k' i) l) (hbox : boxFamily I' ⊆ boxFamily σ.I)
    (hint : ∀ (i : Fin d) (j : Fin (k' i + 1)), ∃ j' : Fin (k i + 1), ∀ s,
      (σ.I i).a j' s ≤ (I' i).a j s ∧ (I' i).b j s ≤ (σ.I i).b j' s) :
    ∃ τ : PBordSimplex r n d k' l, τ.I = I' ∧ τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily I' := by
  refine ⟨{ I := I'
            M := σ.M ∩ Prod.snd ⁻¹' boxFamily I'
            subset_box := fun _ hx => hx.2
            isBounded := σ.simplicial_isBounded _
            isClosed := fun x hx hb =>
              ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (hbox hb), hb⟩
            proper := fun K hK hKc => ?_
            submersion := fun x hx => σ.simplicial_submersion I' x hx.1 hx.2
            cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  · have h : σ.M ∩ Prod.snd ⁻¹' boxFamily I' ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hK hx.2⟩, hx.2⟩⟩
    rw [h]
    exact σ.proper K (hK.trans hbox) hKc
  · obtain ⟨j', hj'⟩ := hint i j
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I'
    rw [Total.image_inter_box σ.M I' hW]
    exact (σ.cut_submersive i j' x hx.1 ((hj' _).1.trans h1) (h2.trans (hj' _).2)).inter_open hWo
      ((hW x).2 hx.2)

/-- Cutting off.  For a bordism `(M, I)` and a smooth family `I'`, over the extended
`l`-simplex, of intervals that each lie in one of the intervals `I` and span boxes inside the box
of `I`, the parts of `M` over the boxes of `I'` form an `l`-simplex. -/
theorem PBordSimplex.exists_cutoff (σ : PBordSimplex r n d k 0)
    (I' : ∀ i : Fin d, IntSimplex (k' i) l)
    (hbox : ∀ q ∈ boxFamily I', (q.1, ExtSimplex.vertex 0) ∈ boxFamily σ.I)
    (hint : ∀ (i : Fin d) (j : Fin (k' i + 1)), ∃ j' : Fin (k i + 1), ∀ s,
      (σ.I i).a j' (ExtSimplex.vertex 0) ≤ (I' i).a j s ∧
        (I' i).b j s ≤ (σ.I i).b j' (ExtSimplex.vertex 0)) :
    ∃ τ : PBordSimplex r n d k' l, τ.I = I' ∧
      τ.M = {x | (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M ∧ x.2 ∈ boxFamily I'} := by
  let f : Fin (l + 1) → Fin (0 + 1) := fun _ => 0
  have hv : ∀ s : ExtSimplex l, ExtSimplex.map f s = ExtSimplex.vertex 0 :=
    fun s => ExtSimplex.eq_vertex_zero _
  let σ' : PBordSimplex r n d k l :=
    { I := fun i => (σ.I i).spatial f
      M := Total.map f ⁻¹' σ.M
      subset_box := fun x hx => σ.spatial_subset_box f x hx
      isBounded := σ.spatial_isBounded f
      isClosed := fun x hx hb => σ.spatial_isClosed f x hx hb
      proper := fun K hK hKc => σ.spatial_proper f K hK hKc
      submersion := fun x hx => σ.spatial_submersion f x hx
      cut_submersive := fun i j x hx h1 h2 => σ.spatial_cut_submersive f i j x hx h1 h2 }
  obtain ⟨τ, hτI, hτM⟩ := σ'.exists_restrict I'
    (fun q hq i => by
      have h := hbox q hq i
      rw [← hv q.2] at h
      exact h)
    (fun i j => by
      obtain ⟨j', hj'⟩ := hint i j
      refine ⟨j', fun s => ?_⟩
      have h := hj' s
      rw [← hv s] at h
      exact h)
  refine ⟨τ, hτI, hτM.trans ?_⟩
  ext x
  change (Total.map f x ∈ σ.M ∧ _) ↔ _
  rw [show Total.map f x = (x.1, x.2.1, ExtSimplex.vertex 0) from
    Prod.ext rfl (Prod.ext rfl (hv x.2.2))]
  rfl

end Restrict

/-! ### Bordisms without parameters -/

section Object

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Submersivity is invariant under translations. -/
theorem IsSubmersiveOnAt.preimage_add_const {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E} (v : E)
    (h : IsSubmersiveOnAt d M p T (x + v)) :
    IsSubmersiveOnAt d ((fun e => e + v) ⁻¹' M) p T x := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hfd : fderiv ℝ (fun e => F (e + v)) x = fderiv ℝ F (x + v) := fderiv_comp_add_right v
  refine ⟨hxM, c, fun e => F (e + v), hc, ⟨hF.comp (contDiff_id.add contDiff_const), ?_,
    (fun e => e + v) ⁻¹' U, hU.preimage (continuous_id.add continuous_const), hxU, ?_⟩,
    fun e he => hmaps e (hfd ▸ he), ?_⟩
  · rw [hfd]
    exact hs
  · rw [← Set.preimage_inter, hMU]
    rfl
  · intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    exact ⟨e, by rw [hfd]; exact he, hpe⟩

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The projection `ℝ^r × ℝ^d × ℝ → ℝ^r × ℝ^d` that forgets the coordinate of the extended
`0`-simplex. -/
def Ambient.toBase (r d : ℕ) : Ambient r d 0 →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The components of the projection. -/
theorem Ambient.toBase_apply (e : Ambient r d 0) : Ambient.toBase r d e = (e.1, e.2.1) := rfl

/-- The image in the ambient space of the set of points over the extended `0`-simplex whose
components in `ℝ^r × ℝ^d` lie in `N`: a translate of the part of the preimage of `N` where the
simplex coordinate vanishes. -/
theorem Total.image_toAmbient_setOf_mem (N : Set ((Fin r → ℝ) × (Fin d → ℝ))) :
    Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ N} =
      (fun e : Ambient r d 0 => e + (0, 0, fun _ => -1)) ⁻¹'
        (Ambient.toBase r d ⁻¹' N ∩ {e | coordS r d 0 0 e = 0}) := by
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
    Ambient.toBase_apply, coordS_apply, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    have h := x.2.2.2
    rw [Fin.sum_univ_one] at h
    change x.2.2.1 0 + -1 = 0
    rw [h]
    norm_num
  · rintro ⟨h1, h2⟩
    have h3 : ∑ i, e.2.2 i = 1 := by
      rw [Fin.sum_univ_one]
      linarith
    exact ⟨(e.1, e.2.1, ⟨e.2.2, h3⟩), h1, rfl⟩

/-- A submersive situation in `ℝ^r × ℝ^d` gives one, of the same dimension, for the set of points
over the extended `0`-simplex. -/
theorem IsSubmersiveOnAt.toAmbient_zero {N : Set ((Fin r → ℝ) × (Fin d → ℝ))} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : Total r d 0} (h : IsSubmersiveOnAt n N p T (x.1, x.2.1)) :
    IsSubmersiveOnAt n (Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ N})
      (p.comp (Ambient.toBase r d : Ambient r d 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ))) T
      x.toAmbient := by
  rw [Total.image_toAmbient_setOf_mem]
  refine IsSubmersiveOnAt.preimage_add_const _ ?_
  refine IsSubmersiveOnAt.preimage_inter_ker (Ambient.toBase r d) (coordS r d 0 0)
    (fun y => (y.1, y.2, 0)) (fun y => rfl) (fun y => rfl) (u := (0, 0, fun _ => 1)) rfl rfl ?_ ?_
    (by
      have h1 := x.2.2.2
      rw [Fin.sum_univ_one] at h1
      simp [coordS_apply, Total.toAmbient, h1])
  · rw [finrank_ambient, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  · have : Ambient.toBase r d (x.toAmbient + (0, 0, fun _ => -1)) = (x.1, x.2.1) := by
      simp [Ambient.toBase_apply, Total.toAmbient]
    rw [this]
    exact h

/-- Definition 6.1 of Calaque and Scheimbauer gives `0`-simplices: intervals `I` and a subset
`N` of `V × ℝ^d`, `V = ℝ^r`, that lies in `V` times the open box spanned by the intervals, is
bounded in the direction of `V`, closed in `V` times the box, and an `n`-dimensional submanifold
on which, for each direction `i`, the projection to the box coordinates `i, …, d` is submersive
at the points over the intervals of that direction, form a `0`-simplex of the space of
bordisms. -/
theorem PBordSimplex.exists_of_isSubmanifold (I : ∀ i : Fin d, IntSimplex (k i) 0)
    (N : Set ((Fin r → ℝ) × (Fin d → ℝ)))
    (hbox : ∀ y ∈ N, ∀ i, (I i).a 0 (ExtSimplex.vertex 0) < y.2 i ∧
      y.2 i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0))
    (hbdd : Bornology.IsBounded (Prod.fst '' N))
    (hclosed : ∀ y ∈ closure N, (∀ i, (I i).a 0 (ExtSimplex.vertex 0) < y.2 i ∧
      y.2 i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0)) → y ∈ N)
    (hsub : IsSubmanifold n N)
    (hcut : ∀ i j, ∀ y ∈ N, (I i).a j (ExtSimplex.vertex 0) ≤ y.2 i →
      y.2 i ≤ (I i).b j (ExtSimplex.vertex 0) →
      IsSubmersiveOnAt n N
        ((LinearMap.pi fun m : {m : Fin d // i ≤ m} => LinearMap.proj (m : Fin d)) ∘ₗ
          LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)) ⊤ y) :
    ∃ σ : PBordSimplex r n d k 0, σ.I = I ∧ σ.M = {x | (x.1, x.2.1) ∈ N} := by
  have hq : Continuous fun x : Total r d 0 => (x.1, x.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hbox' : ∀ x ∈ {x : Total r d 0 | (x.1, x.2.1) ∈ N}, x.2 ∈ boxFamily I := by
    intro x hx i
    rw [ExtSimplex.eq_vertex_zero x.2.2]
    exact hbox _ hx i
  have hbdd' : Bornology.IsBounded (Prod.fst '' {x : Total r d 0 | (x.1, x.2.1) ∈ N}) := by
    refine hbdd.subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  have hclosed' : ∀ x ∈ closure {x : Total r d 0 | (x.1, x.2.1) ∈ N}, x.2 ∈ boxFamily I →
      x ∈ {x : Total r d 0 | (x.1, x.2.1) ∈ N} := by
    intro x hx hb
    refine hclosed _ (hq.closure_preimage_subset N hx) fun i => ?_
    have := hb i
    rwa [ExtSimplex.eq_vertex_zero x.2.2] at this
  have hlevel : ∀ y ∈ Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ N},
      coordS r d 0 0 y = 1 := by
    rintro _ ⟨x, -, rfl⟩
    have h := x.2.2.2
    rwa [Fin.sum_univ_one] at h
  refine ⟨{ I := I
            M := {x | (x.1, x.2.1) ∈ N}
            subset_box := hbox'
            isBounded := hbdd'
            isClosed := hclosed'
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd' hclosed' hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx
    obtain ⟨c, F, hc, hF⟩ := hsub _ hx
    have h0 : IsSubmersiveOnAt n N (0 : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] ℝ) ⊥ (x.1, x.2.1) :=
      ⟨hx, c, F, hc, hF, fun e _ => Submodule.zero_mem _,
        fun w hw => ⟨0, map_zero _, ((Submodule.mem_bot ℝ).1 hw).symm ▸ rfl⟩⟩
    obtain ⟨-, c', F', hc', hF', -⟩ := h0.toAmbient_zero
    refine ⟨⟨x, hx, rfl⟩, c', F', by omega, hF', fun e he => hF'.simplexProj_mem hx he,
      fun w hw => ⟨0, map_zero _, ?_⟩⟩
    rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  · intro i j x hx h1 h2
    rw [ExtSimplex.eq_vertex_zero x.2.2] at h1 h2
    obtain ⟨-, c', F', hc', hF', -, hT⟩ := (hcut i j _ hx h1 h2).toAmbient_zero
    refine ⟨⟨x, hx, rfl⟩, c', F', by omega, hF', fun e he => hF'.cutProj_mem hx i he, ?_⟩
    rintro ⟨u, h'⟩ ⟨-, hh'⟩
    obtain ⟨e, he, hpe⟩ := hT u Submodule.mem_top
    refine ⟨e, he, Prod.ext hpe ?_⟩
    have : CompleteSpace (Ambient r d 0) := FiniteDimensional.complete ℝ _
    have he0 : coordS r d 0 0 e = 0 :=
      hF'.clm_apply_eq_zero_of_subset_level ⟨x, hx, rfl⟩ (coordS r d 0 0) 1 hlevel he
    rw [eq_zero_of_mem_simplexDirection_zero hh']
    funext m
    rw [Fin.fin_one_eq_zero m]
    exact he0

end Object

/-! ### Removing a coordinate: the implicit function theorem -/

section Remove

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Removing a coordinate.  Let `L : E' → E` be a continuous linear map with a continuous linear
section `J`, and `φ` a continuous linear functional on `E'` that vanishes on the image of `J`,
such that `E'` is spanned by the image of `J` and a vector `u` with `φ u = 1`.  If a map `p ∘ L`
is submersive at `J x` on the image under `J` of a set `M`, a set of the same dimension, then
`p` is submersive on `M` at `x`. -/
theorem IsSubmersiveOnAt.of_preimage_inter_ker [FiniteDimensional ℝ E'] {d : ℕ} {M : Set E}
    (L : E' →L[ℝ] E) (φ : E' →L[ℝ] ℝ) (J : E →L[ℝ] E') (hJ : ∀ e, L (J e) = e)
    (hφJ : ∀ e, φ (J e) = 0) {u : E'} (hφu : φ u = 1)
    (hdec : ∀ e', e' = J (L e') + φ e' • u)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1) {x : E} (hx : x ∈ M)
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : IsSubmersiveOnAt d (L ⁻¹' M ∩ {e | φ e = 0}) (p.comp (L : E' →ₗ[ℝ] E)) T (J x)) :
    IsSubmersiveOnAt d M p T x := by
  classical
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨-, c', F, hc', hF, hmaps, hT⟩ := h
  have hxN : J x ∈ L ⁻¹' M ∩ {e | φ e = 0} := ⟨by simpa [hJ] using hx, hφJ x⟩
  have hF0 : F (J x) = 0 := hF.apply_eq_zero hxN
  set A : E' →L[ℝ] (Fin c' → ℝ) := fderiv ℝ F (J x) with hA
  have hAsurj : Function.Surjective A := hF.2.1
  have htan : ∀ e, A e = 0 → φ e = 0 := fun e he =>
    hF.clm_apply_eq_zero_of_subset_level hxN φ 0 (fun y hy => hy.2) he
  obtain ⟨g, hg⟩ := (A : E' →ₗ[ℝ] Fin c' → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hAsurj)
  let lam : (Fin c' → ℝ) →ₗ[ℝ] ℝ := (φ : E' →ₗ[ℝ] ℝ) ∘ₗ g
  have hlam : ∀ e, φ e = lam (A e) := by
    intro e
    have h1 : A (e - g (A e)) = 0 := by
      have h2 : A (g (A e)) = A e := LinearMap.congr_fun hg (A e)
      rw [map_sub, h2, sub_self]
    have h3 := htan _ h1
    rw [map_sub, sub_eq_zero] at h3
    exact h3
  set w₀ : Fin c' → ℝ := A u with hw₀
  have hlamw : lam w₀ = 1 := by rw [hw₀, ← hlam, hφu]
  obtain ⟨c, rfl⟩ : ∃ c, c' = c + 1 := by
    rcases c' with _ | c
    · exfalso
      have hw0 : w₀ = 0 := Subsingleton.elim _ _
      rw [hw0, map_zero] at hlamw
      exact zero_ne_one hlamw
    · exact ⟨c, rfl⟩
  have hker : Module.finrank ℝ (LinearMap.ker lam) = c := by
    have hr := LinearMap.finrank_range_add_finrank_ker lam
    have hrange : LinearMap.range lam = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro t
      exact ⟨t • w₀, by rw [map_smul, hlamw, smul_eq_mul, mul_one]⟩
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr
    omega
  let ε : LinearMap.ker lam ≃ₗ[ℝ] (Fin c → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, Module.finrank_fin_fun])
  let pr : (Fin (c + 1) → ℝ) →ₗ[ℝ] LinearMap.ker lam :=
    LinearMap.codRestrict (LinearMap.ker lam) (LinearMap.id - lam.smulRight w₀) (fun v => by
      simp [LinearMap.mem_ker, hlamw])
  let Q : (Fin (c + 1) → ℝ) →L[ℝ] (Fin c → ℝ) :=
    LinearMap.toContinuousLinearMap (ε.toLinearMap ∘ₗ pr)
  have hprv : ∀ v, (pr v : Fin (c + 1) → ℝ) = v - lam v • w₀ := fun v => rfl
  have hQ1 : ∀ w : Fin c → ℝ, ∃ v, lam v = 0 ∧ Q v = w := by
    intro w
    have hv0 : lam (ε.symm w : Fin (c + 1) → ℝ) = 0 := LinearMap.mem_ker.1 (ε.symm w).2
    refine ⟨(ε.symm w : Fin (c + 1) → ℝ), hv0, ?_⟩
    have hpr : pr (ε.symm w : Fin (c + 1) → ℝ) = ε.symm w := by
      apply Subtype.ext
      rw [hprv, hv0, zero_smul, sub_zero]
    change ε (pr _) = w
    rw [hpr, LinearEquiv.apply_symm_apply]
  have hQ2 : ∀ v, Q v = 0 → v = lam v • w₀ := by
    intro v hv
    have h1 : pr v = 0 := by
      apply ε.injective
      rw [map_zero]
      exact hv
    have h2 : v - lam v • w₀ = 0 := by
      rw [← hprv, h1]
      rfl
    exact sub_eq_zero.1 h2
  let G : E → Fin c → ℝ := fun y => Q (F (J y))
  have hG1 : HasFDerivAt (fun y => F (J y)) (A.comp J) x :=
    (hF.differentiableAt (J x)).hasFDerivAt.comp x J.hasFDerivAt
  have hG2 : HasFDerivAt G (Q.comp (A.comp J)) x := Q.hasFDerivAt.comp x hG1
  have hGd : fderiv ℝ G x = Q.comp (A.comp J) := hG2.fderiv
  have hkerφ : ∀ e', φ e' = 0 → J (L e') = e' := by
    intro e' he'
    have h1 := hdec e'
    rw [he', zero_smul, add_zero] at h1
    exact h1.symm
  have hGsurj : Function.Surjective (fderiv ℝ G x) := by
    intro w
    obtain ⟨v, hv0, hvw⟩ := hQ1 w
    obtain ⟨e', he'⟩ := hAsurj v
    have hφe' : φ e' = 0 := by rw [hlam, he', hv0]
    refine ⟨L e', ?_⟩
    rw [hGd]
    change Q (A (J (L e'))) = w
    rw [hkerφ e' hφe', he', hvw]
  have hTG : ∀ w ∈ T, ∃ e, fderiv ℝ G x e = 0 ∧ p e = w := by
    intro w hw
    obtain ⟨e', he', hpe'⟩ := hT w hw
    refine ⟨L e', ?_, hpe'⟩
    rw [hGd]
    change Q (A (J (L e'))) = 0
    rw [hkerφ e' (htan e' he'), he', map_zero]
  have hmapsG : ∀ e, fderiv ℝ G x e = 0 → p e ∈ T := by
    intro e he
    rw [hGd] at he
    have h1 : A (J e) = lam (A (J e)) • w₀ := hQ2 _ he
    rw [← hlam, hφJ, zero_smul] at h1
    have h2 := hmaps _ h1
    change p (L (J e)) ∈ T at h2
    rwa [hJ] at h2
  -- the implicit function theorem for `F` at `J x`
  have hstrict : HasStrictFDerivAt F A (J x) := (hF.1.contDiffAt).hasStrictFDerivAt (by simp)
  have hrange : A.range = ⊤ := LinearMap.range_eq_top.2 hAsurj
  let Φ := hstrict.implicitFunctionDataOfComplemented F A hrange
    A.ker_closedComplemented_of_finiteDimensional_range
  have hP := Φ.hasStrictFDerivAt
  set e := Φ.leftDeriv.equivProdOfSurjectiveOfIsCompl Φ.rightDeriv Φ.range_leftDeriv
    Φ.range_rightDeriv Φ.isCompl_ker with he
  let inv := hP.localInverse Φ.prodFun e (J x)
  have hinv : HasStrictFDerivAt inv e.symm.toContinuousLinearMap (Φ.prodFun (J x)) :=
    hP.to_localInverse
  have hp₀ : Φ.prodFun (J x) = (0, 0) := by
    simp [Φ, hF0]
  have hinv0 : inv (Φ.prodFun (J x)) = J x := hP.localInverse_apply_image
  have hψ : HasStrictFDerivAt (fun q => φ (inv q)) (φ.comp e.symm.toContinuousLinearMap)
      (Φ.prodFun (J x)) := φ.hasStrictFDerivAt.comp _ hinv
  have hψ' : ∀ q, φ.comp e.symm.toContinuousLinearMap q = lam q.1 := by
    intro q
    change φ (e.symm q) = lam q.1
    rw [hlam]
    have h1 : (e (e.symm q)).1 = A (e.symm q) := rfl
    rw [← h1, e.apply_symm_apply]
  obtain ⟨U, hU, hxU, hMU⟩ := hF.2.2
  have hc₀ : (0 : ℝ) < 1 / (2 * (‖w₀‖ + 1)) := by positivity
  have hlittle := (hasStrictFDerivAt_iff_isLittleO.1 hψ).bound hc₀
  have hJc : Filter.Tendsto (fun y => J y) (𝓝 x) (𝓝 (J x)) := J.continuous.tendsto x
  have hPc : Filter.Tendsto (fun y => Φ.prodFun (J y)) (𝓝 x) (𝓝 (Φ.prodFun (J x))) :=
    hP.hasFDerivAt.continuousAt.tendsto.comp hJc
  have hqc : Filter.Tendsto
      (fun y => ((0 : Fin (c + 1) → ℝ), (Φ.prodFun (J y)).2)) (𝓝 x) (𝓝 (Φ.prodFun (J x))) := by
    have h1 := hPc
    rw [hp₀] at h1 ⊢
    exact tendsto_const_nhds.prodMk_nhds ((continuous_snd.tendsto _).comp h1)
  have hev1 := (hPc.prodMk_nhds hqc).eventually hlittle
  have hev2 : ∀ᶠ y in 𝓝 x, inv (Φ.prodFun (J y)) = J y :=
    hJc.eventually hP.eventually_left_inverse
  have hev3 : ∀ᶠ y in 𝓝 x, Φ.prodFun (inv (0, (Φ.prodFun (J y)).2)) =
      (0, (Φ.prodFun (J y)).2) := hqc.eventually hP.eventually_right_inverse
  have hev4 : ∀ᶠ y in 𝓝 x, inv (0, (Φ.prodFun (J y)).2) ∈ U := by
    have hcont : Filter.Tendsto inv (𝓝 (Φ.prodFun (J x))) (𝓝 (J x)) := by
      have h1 := hinv.hasFDerivAt.continuousAt.tendsto
      rwa [hinv0] at h1
    exact (hcont.comp hqc).eventually (hU.mem_nhds hxU)
  have hev5 : ∀ᶠ y in 𝓝 x, J y ∈ U := hJc.eventually (hU.mem_nhds hxU)
  have hkey : ∀ᶠ y in 𝓝 x, J y ∈ U ∧ (G y = 0 → F (J y) = 0) := by
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with y h1 h2 h3 h4 h5
    refine ⟨h5, fun hGy => ?_⟩
    have hFz : F (J y) = lam (F (J y)) • w₀ := hQ2 _ hGy
    have hψp : φ (inv (Φ.prodFun (J y))) = 0 := by rw [h2, hφJ]
    have hψq : φ (inv (0, (Φ.prodFun (J y)).2)) = 0 := by
      have hFz0 : F (inv (0, (Φ.prodFun (J y)).2)) = 0 := congrArg Prod.fst h3
      have hmem : inv (0, (Φ.prodFun (J y)).2) ∈ F ⁻¹' {0} ∩ U := ⟨hFz0, h4⟩
      rw [← hMU] at hmem
      exact hmem.1.2
    have hdiff : Φ.prodFun (J y) - (0, (Φ.prodFun (J y)).2) = (F (J y), 0) := by
      ext : 1
      · simp [Φ]
      · simp
    rw [hψp, hψq, hdiff, hψ'] at h1
    have hnorm : ‖((F (J y), 0) : (Fin (c + 1) → ℝ) × A.ker)‖ = ‖F (J y)‖ := by
      simp [Prod.norm_def]
    rw [hnorm, sub_self, zero_sub, norm_neg] at h1
    have h6 : ‖F (J y)‖ = |lam (F (J y))| * ‖w₀‖ := by
      conv_lhs => rw [hFz]
      rw [norm_smul, Real.norm_eq_abs]
    rw [h6, Real.norm_eq_abs] at h1
    have h7 : |lam (F (J y))| = 0 := by
      by_contra hne
      have hpos : 0 < |lam (F (J y))| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hw : ‖w₀‖ / (2 * (‖w₀‖ + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [norm_nonneg w₀]
      have h8 : 1 / (2 * (‖w₀‖ + 1)) * (|lam (F (J y))| * ‖w₀‖) =
          |lam (F (J y))| * (‖w₀‖ / (2 * (‖w₀‖ + 1))) := by ring
      have h9 : |lam (F (J y))| * (‖w₀‖ / (2 * (‖w₀‖ + 1))) < |lam (F (J y))| * 1 :=
        mul_lt_mul_of_pos_left hw hpos
      linarith
    rw [hFz, abs_eq_zero.1 h7, zero_smul]
  obtain ⟨U₀, hU₀sub, hU₀, hxU₀⟩ := mem_nhds_iff.1 hkey
  refine ⟨hx, c, G, by omega,
    ⟨Q.contDiff.comp (hF.1.comp J.contDiff), hGsurj, U₀, hU₀, hxU₀, ?_⟩, hmapsG, hTG⟩
  ext y
  constructor
  · rintro ⟨hyM, hyU⟩
    obtain ⟨hJU, -⟩ := hU₀sub hyU
    have hmem : J y ∈ F ⁻¹' {0} ∩ U := by
      rw [← hMU]
      exact ⟨⟨by simpa [hJ] using hyM, hφJ y⟩, hJU⟩
    refine ⟨?_, hyU⟩
    have h0 : F (J y) = 0 := hmem.1
    change Q (F (J y)) = 0
    rw [h0, map_zero]
  · rintro ⟨hy0, hyU⟩
    obtain ⟨hJU, hFJ⟩ := hU₀sub hyU
    have hmem : J y ∈ F ⁻¹' {0} ∩ U := ⟨hFJ hy0, hJU⟩
    rw [← hMU] at hmem
    have hLM : L (J y) ∈ M := hmem.1.1
    rw [hJ] at hLM
    exact ⟨hLM, hyU⟩

end Remove

/-! ### Bordisms without parameters as submanifolds of `V × ℝ^d` -/

section Base

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The inclusion `ℝ^r × ℝ^d → ℝ^r × ℝ^d × ℝ` as the vectors whose last coordinate vanishes. -/
def Ambient.ofBase (r d : ℕ) : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] Ambient r d 0 :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)

/-- The components of the inclusion. -/
theorem Ambient.ofBase_apply (y : (Fin r → ℝ) × (Fin d → ℝ)) :
    Ambient.ofBase r d y = (y.1, y.2, 0) := rfl

/-- A submersive situation for the set of points over the extended `0`-simplex gives one, of the
same dimension, in `ℝ^r × ℝ^d`. -/
theorem IsSubmersiveOnAt.of_toAmbient_zero {N : Set ((Fin r → ℝ) × (Fin d → ℝ))} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : Total r d 0} (hx : (x.1, x.2.1) ∈ N)
    (h : IsSubmersiveOnAt n (Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ N})
      (p.comp (Ambient.toBase r d : Ambient r d 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ))) T
      x.toAmbient) :
    IsSubmersiveOnAt n N p T (x.1, x.2.1) := by
  have hx1 : x.2.2.1 = fun _ => 1 := by
    funext i
    have h1 := x.2.2.2
    rw [Fin.sum_univ_one] at h1
    rw [Fin.fin_one_eq_zero i, h1]
  have hpt : Ambient.ofBase r d (x.1, x.2.1) + (0, 0, fun _ => 1) = x.toAmbient := by
    rw [Ambient.ofBase_apply]
    refine Prod.ext (by simp [Total.toAmbient]) (Prod.ext (by simp [Total.toAmbient]) ?_)
    simp [Total.toAmbient, hx1]
  rw [← hpt] at h
  have h' := IsSubmersiveOnAt.preimage_add_const _ h
  have hset : (fun e : Ambient r d 0 => e + (0, 0, fun _ => 1)) ⁻¹'
      (Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ N}) =
        Ambient.toBase r d ⁻¹' N ∩ {e | coordS r d 0 0 e = 0} := by
    rw [Total.image_toAmbient_setOf_mem]
    ext e
    simp only [Set.mem_preimage, Set.mem_inter_iff, Ambient.toBase_apply, Set.mem_ofPred_eq,
      coordS_apply, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
  rw [hset] at h'
  refine IsSubmersiveOnAt.of_preimage_inter_ker (Ambient.toBase r d) (coordS r d 0 0)
    (Ambient.ofBase r d) (fun y => rfl) (fun y => rfl) (u := (0, 0, fun _ => 1)) rfl (fun e' => ?_)
    ?_ hx h'
  · refine Prod.ext (by simp [Ambient.ofBase_apply, Ambient.toBase_apply])
      (Prod.ext (by simp [Ambient.ofBase_apply, Ambient.toBase_apply]) ?_)
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [Ambient.ofBase_apply, Ambient.toBase_apply]
  · rw [finrank_ambient, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- A bordism without parameters is an `n`-dimensional submanifold of `ℝ^r × ℝ^d`. -/
theorem PBordSimplex.isSubmanifold_base (σ : PBordSimplex r n d k 0) :
    IsSubmanifold n {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} := by
  intro y hy
  have hM : σ.M = {x : Total r d 0 | (x.1, x.2.1) ∈
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}} := by
    ext x
    change x ∈ σ.M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M
    rw [← ExtSimplex.eq_vertex_zero x.2.2]
  have h := (σ.submersion _ hy).mono (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ) (T' := ⊥)
    (fun w' hw' => ⟨0, Submodule.zero_mem _, ((Submodule.mem_bot ℝ).1 hw').symm ▸ rfl⟩)
    (fun _ _ => Submodule.zero_mem _)
  have hcomp : (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ).comp (simplexProj r d 0) =
      (0 : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] ℝ).comp
        (Ambient.toBase r d : Ambient r d 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ)) :=
    LinearMap.ext fun e => rfl
  rw [hcomp, hM] at h
  obtain ⟨-, c, F, hc, hF, -⟩ := IsSubmersiveOnAt.of_toAmbient_zero
    (x := (y.1, y.2, ExtSimplex.vertex 0)) hy h
  exact ⟨c, F, by omega, hF⟩

/-- On a bordism without parameters, the projection to the box coordinates `i, …, d` is
submersive at the points over the intervals of the direction `i`. -/
theorem PBordSimplex.isSubmersiveOnAt_base (σ : PBordSimplex r n d k 0) (i : Fin d)
    (j : Fin (k i + 1)) (y : (Fin r → ℝ) × (Fin d → ℝ))
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M)
    (h1 : (σ.I i).a j (ExtSimplex.vertex 0) ≤ y.2 i)
    (h2 : y.2 i ≤ (σ.I i).b j (ExtSimplex.vertex 0)) :
    IsSubmersiveOnAt n {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}
      ((LinearMap.pi fun m : {m : Fin d // i ≤ m} => LinearMap.proj (m : Fin d)) ∘ₗ
        LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)) ⊤ y := by
  have hM : σ.M = {x : Total r d 0 | (x.1, x.2.1) ∈
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}} := by
    ext x
    change x ∈ σ.M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M
    rw [← ExtSimplex.eq_vertex_zero x.2.2]
  have h := (σ.cut_submersive i j _ hy h1 h2).mono
    (LinearMap.fst ℝ ({m : Fin d // i ≤ m} → ℝ) (Fin (0 + 1) → ℝ)) (T' := ⊤)
    (fun w' _ => ⟨(w', 0), ⟨Submodule.mem_top, Submodule.zero_mem _⟩, rfl⟩)
    (fun _ _ => Submodule.mem_top)
  have hcomp : (LinearMap.fst ℝ ({m : Fin d // i ≤ m} → ℝ) (Fin (0 + 1) → ℝ)).comp
      (cutProj r d 0 i) =
      ((LinearMap.pi fun m : {m : Fin d // i ≤ m} => LinearMap.proj (m : Fin d)) ∘ₗ
        LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).comp
        (Ambient.toBase r d : Ambient r d 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ)) :=
    LinearMap.ext fun e => rfl
  rw [hcomp, hM] at h
  exact IsSubmersiveOnAt.of_toAmbient_zero (x := (y.1, y.2, ExtSimplex.vertex 0)) hy h

end Base

/-! ### Constancy outside the standard simplex

The source asks in clause (2b) of its Definition 5.6 for a family that is trivial outside the
standard simplex, and makes the paths of its Example 5.13 constant there.  Such a condition is
not preserved by the degeneracies, which pull a family back along a map of extended simplices
that sends points outside the standard simplex into it. -/

section Outside

variable {r d : ℕ}

/-- The point `(-1, 2 - u, u)` of the extended `2`-simplex; it lies outside the standard simplex
for every `u`. -/
def ExtSimplex.outsideLine (u : ℝ) : ExtSimplex 2 :=
  ⟨![-1, 2 - u, u], by simp [Fin.sum_univ_three]; ring⟩

theorem ExtSimplex.continuous_outsideLine : Continuous ExtSimplex.outsideLine := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const
  · exact continuous_const.sub continuous_id
  · exact continuous_id

theorem ExtSimplex.map_outsideLine (s : ExtSimplex 1) :
    ExtSimplex.map ![0, 0, 1] (ExtSimplex.outsideLine (s.1 1)) = s := by
  apply Subtype.ext
  funext j
  have hs := s.2
  rw [Fin.sum_univ_two] at hs
  fin_cases j
  · simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.outsideLine, Finset.sum_filter,
      Fin.sum_univ_three]
    linarith
  · simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.outsideLine, Finset.sum_filter,
      Fin.sum_univ_three]

/-- Constancy outside the standard simplex is not preserved by degeneracies.  Let `M` be a family
of sets over the extended `1`-simplex.  If the members of its pullback along the map
`|Δ^2|_e → |Δ^1|_e` that identifies the vertices `0` and `1` are constant near every point
outside the standard simplex `|Δ^2|`, then all members of `M` are equal. -/
theorem Total.fibre_eq_of_pullback_eventually_const (M : Set (Total r d 1))
    (h : ∀ s : ExtSimplex 2, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.map ![0, 0, 1] s') ∈ M} =
        {y | (y.1, y.2, ExtSimplex.map ![0, 0, 1] s) ∈ M})
    (s s' : ExtSimplex 1) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ M} = {y | (y.1, y.2, s') ∈ M} := by
  let F : ℝ → Set ((Fin r → ℝ) × (Fin d → ℝ)) := fun u =>
    {y | (y.1, y.2, ExtSimplex.map ![0, 0, 1] (ExtSimplex.outsideLine u)) ∈ M}
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    exact ExtSimplex.continuous_outsideLine.continuousAt.eventually
      (h (ExtSimplex.outsideLine u) ⟨0, by simp [ExtSimplex.outsideLine]⟩)
  have hc := hF.apply_eq_of_preconnectedSpace (s.1 1) (s'.1 1)
  simp only [F, ExtSimplex.map_outsideLine] at hc
  exact hc

/-- A family of one interval over the extended `1`-simplex with a smooth step as right end point:
the interval `[0, 1 + ε(s)]`, where `ε` vanishes for `s ≤ 0` and is `1` for `s ≥ 1`. -/
noncomputable def IntSimplex.step : IntSimplex 0 1 where
  a _ _ := 0
  b _ s := 1 + Real.smoothTransition (s.1 1)
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ⟨fun x => 1 + Real.smoothTransition (x 1),
    contDiff_const.add (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
  lt _ s := by
    have := Real.smoothTransition.nonneg (s.1 1)
    linarith
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The path of the intervals `(0, 1 + ε(s))` for a smooth step `ε`, as in Example 5.13 of
Calaque and Scheimbauer: a `1`-simplex `σ` whose members are constant near every point outside
the standard simplex `|Δ^1|`, which joins the interval `(0, 1)` to the interval `(0, 2)`.  Its
pullback `τ` along the map `|Δ^2|_e → |Δ^1|_e` that identifies the vertices `0` and `1`, a
degenerate `2`-simplex, is not constant near every point outside the standard simplex
`|Δ^2|`. -/
theorem PBordSimplex.exists_step :
    ∃ (σ : PBordSimplex 0 1 1 (fun _ => 0) 1) (τ : PBordSimplex 0 1 1 (fun _ => 0) 2),
      τ.M = {x | (x.1, x.2.1, ExtSimplex.map ![0, 0, 1] x.2.2) ∈ σ.M} ∧
      (∀ s : ExtSimplex 1, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ σ.M} = {y | (y.1, y.2, s) ∈ σ.M}) ∧
      {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} =
        {y | 0 < y.2 0 ∧ y.2 0 < 1} ∧
      {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, ExtSimplex.vertex 1) ∈ σ.M} =
        {y | 0 < y.2 0 ∧ y.2 0 < 2} ∧
      ¬ ∀ s : ExtSimplex 2, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M} := by
  let I : ∀ _ : Fin 1, IntSimplex 0 1 := fun _ => IntSimplex.step
  have hmem : ∀ (y : (Fin 0 → ℝ) × (Fin 1 → ℝ)) (s : ExtSimplex 1),
      (y.1, y.2, s) ∈ (PBordSimplex.box I).M ↔
        0 < y.2 0 ∧ y.2 0 < 1 + Real.smoothTransition (s.1 1) := by
    intro y s
    rw [PBordSimplex.box_M]
    exact ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hconst : ∀ s s' : ExtSimplex 1,
      Real.smoothTransition (s'.1 1) = Real.smoothTransition (s.1 1) →
      {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ (PBordSimplex.box I).M} =
        {y | (y.1, y.2, s) ∈ (PBordSimplex.box I).M} := by
    intro s s' h
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem, hmem, h]
  have h0 : {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) |
      (y.1, y.2, ExtSimplex.vertex 0) ∈ (PBordSimplex.box I).M} = {y | 0 < y.2 0 ∧ y.2 0 < 1} := by
    ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp [ExtSimplex.vertex, Real.smoothTransition.zero]
  have h1 : {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) |
      (y.1, y.2, ExtSimplex.vertex 1) ∈ (PBordSimplex.box I).M} = {y | 0 < y.2 0 ∧ y.2 0 < 2} := by
    ext y
    rw [Set.mem_ofPred_eq, hmem]
    simp only [ExtSimplex.vertex, Pi.single_eq_same, Real.smoothTransition.one, Set.mem_ofPred_eq]
    norm_num
  refine ⟨PBordSimplex.box I, PBordSimplex.box fun i => (I i).spatial ![0, 0, 1], rfl, ?_, h0, h1,
    fun h => ?_⟩
  · rintro s ⟨i, hi⟩
    have hs := s.2
    rw [Fin.sum_univ_two] at hs
    have hcont : Continuous fun s' : ExtSimplex 1 => s'.1 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    fin_cases i
    · have hlt : 1 < s.1 1 := by
        have : s.1 0 < 0 := hi
        linarith
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hlt] with s' hs'
      exact hconst s s' (by
        rw [Real.smoothTransition.one_of_one_le (le_of_lt hs'),
          Real.smoothTransition.one_of_one_le hlt.le])
    · have hlt : s.1 1 < 0 := hi
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with s' hs'
      exact hconst s s' (by
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hs'),
          Real.smoothTransition.zero_of_nonpos hlt.le])
  · have heq := Total.fibre_eq_of_pullback_eventually_const (PBordSimplex.box I).M h
      (ExtSimplex.vertex 0) (ExtSimplex.vertex 1)
    rw [h0, h1] at heq
    have hmem2 : ((fun i => i.elim0, fun _ => 3 / 2) : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∈
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < y.2 0 ∧ y.2 0 < 2} := by
      constructor <;> norm_num
    rw [← heq] at hmem2
    have := hmem2.2
    norm_num at this

end Outside

end HigherBord
