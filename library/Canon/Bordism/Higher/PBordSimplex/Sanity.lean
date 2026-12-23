import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.Outside
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.Tangle.Higher.Moving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the simplices of the spaces of embedded bordisms

Examples: the family of boxes itself, the empty family, a point in the gap between two intervals,
a segment across a square, the cup, a bordism from the empty set to two points, and the same
arc as a tangle in `ℝ^2 × ℝ`, and a swinging point.
Non-examples: a point inside one of the intervals, where the manifold cannot be cut; the cup with
an interval over its lowest point, where the height function is critical; the whole line, which
leaves the box; a point that runs off to infinity along the extended simplex.  Properties: the
total space is a submanifold of dimension `n + l` and a trivial family over the extended simplex
(clause (2b) of Definition 5.6, by Remark 5.9), the fibres are bordisms and are bounded, the
pullback of a family along the affine map of extended simplices induced by any map of vertices
is a family (the simplicial operators of Definition 5.10 of the source), two families sharing
an interval glue to the union of their manifolds (Remark 5.20 of the source), the
`0`-simplices are exactly the tuples of Definition 6.1 of the source, in `V × ℝ^d` with no
simplex coordinate, the parts of a bordism over a smooth family of smaller boxes form a simplex
(cutting off a collar gives a path), linear automorphisms of `V` carry families to families, the
levels inside the intervals are regular, over an interval of a direction the manifold is
submersed onto all later directions, with one interval in a direction followed by at least `n`
further directions the manifold is empty, and with no box directions and no parameters the
manifold is compact.  Constancy of a family outside the standard simplex is not preserved by the
degeneracies: a path that is constant there has a degenerate `2`-simplex that is not.  Every
simplex has a version with the same vertices that is pulled back from the standard simplex, and
every path has a version with the same end points that is constant outside the standard simplex.
In dimension at least `2` a simplex that is constant near every point outside the standard
simplex has a single member over all these points, the same before the start and after the end
of each of its edges.
-/

namespace HigherBord

namespace PBordSimplexSanity

open Topology
open scoped ContDiff

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-! ### Examples -/

/-- The family of boxes spanned by any intervals is a family of `d`-dimensional bordisms
embedded in `ℝ^0 × ℝ^d`. -/
theorem exists_box (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ σ : PBordSimplex 0 d d k l, σ.I = I ∧ σ.M = Prod.snd ⁻¹' boxFamily I :=
  ⟨PBordSimplex.box I, PBordSimplex.box_I I, PBordSimplex.box_M I⟩

/-- The empty family of manifolds is a family of bordisms of every dimension, with any
intervals. -/
theorem exists_empty (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ σ : PBordSimplex r n d k l, σ.I = I ∧ σ.M = ∅ :=
  ⟨PBordSimplex.empty r n I, PBordSimplex.empty_I r n I, PBordSimplex.empty_M r n I⟩

/-- A point in the gap between the two intervals `[0, 1/4] ≤ [3/4, 1]` is a `0`-dimensional
bordism in the box `(0, 1)`. -/
theorem exists_point :
    ∃ σ : PBordSimplex 0 0 1 (fun _ => 1) 0, σ.M = {x | x.2.1 0 = 1 / 2} ∧
      ∀ s, (σ.I 0).b 0 s = 1 / 4 ∧ (σ.I 0).a 1 s = 3 / 4 := by
  have hM : IsClosed {x : Total 0 1 0 | x.2.1 0 = 1 / 2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hbdd : Bornology.IsBounded (Prod.fst '' {x : Total 0 1 0 | x.2.1 0 = 1 / 2}) :=
    (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded
  let L : Ambient 0 1 0 →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![coordT 0 1 0 0, coordS 0 1 0 0]
  have hL : Function.Surjective L := fun y =>
    ⟨(0, fun _ => y 0, fun _ => y 1), by ext i; fin_cases i <;> simp [L]⟩
  have hlevel : Total.toAmbient '' {x : Total 0 1 0 | x.2.1 0 = 1 / 2} ∩ Set.univ =
      {e | L e = ![1 / 2, 1]} ∩ Set.univ := by
    have himage : Total.toAmbient '' {x : Total 0 1 0 | x.2.1 0 = 1 / 2} =
        {e | e.2.1 0 = 1 / 2 ∧ ∑ i, e.2.2 i = 1} := image_coords_setOf fun e => e.2.1 0 = 1 / 2
    rw [himage]
    ext e
    simp [L, funext_iff, Fin.forall_fin_two]
  refine ⟨{ I := fun _ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
              (by norm_num) (by norm_num)
            M := {x | x.2.1 0 = 1 / 2}
            subset_box := ?_
            isBounded := hbdd
            isClosed := fun x hx _ => hM.closure_subset hx
            proper := fun K hK hKc =>
              isCompact_inter_preimage_of_isBounded hbdd (fun x hx _ => hM.closure_subset hx) hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, fun s => ⟨rfl, rfl⟩⟩
  · intro x hx i
    have hx' : x.2.1 0 = 1 / 2 := hx
    rw [Fin.fin_one_eq_zero i]
    simp [hx']
    norm_num
  · intro x hx
    refine isSubmersiveOnAt_affine L ![1 / 2, 1] hL (by rw [finrank_coords]) isOpen_univ trivial
      hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, trivial⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        simpa [L, simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero L, ?_⟩
    have hw0 : ∑ i, w i = 0 := (mem_simplexDirection w).1 hw
    rw [map_zero]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa using hw0.symm
  · intro i j x hx h1 h2
    exfalso
    have hx' : x.2.1 0 = 1 / 2 := hx
    rw [Fin.fin_one_eq_zero i, hx'] at h1 h2
    fin_cases j
    · simp at h2
      norm_num at h2
    · simp at h1
      norm_num at h1

/-- The segment `{1/2} × (0, 1)` across the square is a `1`-dimensional bordism in the second
direction: in the first direction it lies in the gap between the intervals `[0, 1/4] ≤ [3/4, 1]`,
and it is cut transversally by every level of the second coordinate. -/
theorem exists_segment :
    ∃ σ : PBordSimplex 0 1 2 (fun _ => 1) 0,
      σ.M = {x | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1} ∧
      ∀ s, (σ.I 1).a 0 s = 0 ∧ (σ.I 1).b 0 s = 1 := by
  have hC : IsClosed {x : Total 0 2 0 | x.2.1 0 = 1 / 2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hbdd : Bornology.IsBounded
      (Prod.fst '' {x : Total 0 2 0 | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1}) :=
    (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded
  let I : ∀ _ : Fin 2, IntSimplex 1 0 := ![IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), IntSimplex.const 1 0 0 1 one_pos]
  have hclosed : ∀ x ∈ closure {x : Total 0 2 0 | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1},
      x.2 ∈ boxFamily I → x ∈ {x : Total 0 2 0 | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1} := by
    intro x hx hbox
    have h1 : x.2.1 0 = 1 / 2 := closure_minimal (fun y hy => hy.1) hC hx
    have h2 := hbox 1
    exact ⟨h1, by simpa [I] using h2⟩
  let L : Ambient 0 2 0 →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![coordT 0 2 0 0, coordS 0 2 0 0]
  have hL : Function.Surjective L := fun y =>
    ⟨(0, fun _ => y 0, fun _ => y 1), by ext i; fin_cases i <;> simp [L]⟩
  have hU : IsOpen {e : Ambient 0 2 0 | 0 < e.2.1 1 ∧ e.2.1 1 < 1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  have hlevel : Total.toAmbient ''
      {x : Total 0 2 0 | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1} ∩
        {e : Ambient 0 2 0 | 0 < e.2.1 1 ∧ e.2.1 1 < 1} =
      {e | L e = ![1 / 2, 1]} ∩ {e : Ambient 0 2 0 | 0 < e.2.1 1 ∧ e.2.1 1 < 1} := by
    have himage : Total.toAmbient ''
        {x : Total 0 2 0 | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1} =
        {e | (e.2.1 0 = 1 / 2 ∧ 0 < e.2.1 1 ∧ e.2.1 1 < 1) ∧ ∑ i, e.2.2 i = 1} :=
      image_coords_setOf fun e => e.2.1 0 = 1 / 2 ∧ 0 < e.2.1 1 ∧ e.2.1 1 < 1
    rw [himage]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, L, funext_iff, Fin.forall_fin_two]
    simp
    tauto
  refine ⟨{ I := I
            M := {x | x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1}
            subset_box := ?_
            isBounded := hbdd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl, fun s => ⟨rfl, rfl⟩⟩
  · intro x hx i
    obtain ⟨h1, h2, h3⟩ : x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1 := hx
    fin_cases i
    · simp [I, h1]
      norm_num
    · simpa [I] using ⟨h2, h3⟩
  · intro x hx
    refine isSubmersiveOnAt_affine L ![1 / 2, 1] hL (by rw [finrank_coords]) hU hx.2
      hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        simpa [L, simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero L, ?_⟩
    have hw0 : ∑ i, w i = 0 := (mem_simplexDirection w).1 hw
    rw [map_zero]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa using hw0.symm
  · intro i j x hx h1 h2
    obtain ⟨hx1, hx2, hx3⟩ : x.2.1 0 = 1 / 2 ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1 := hx
    fin_cases i
    · exfalso
      fin_cases j
      · simp [I, hx1] at h2
        norm_num at h2
      · simp [I, hx1] at h1
        norm_num at h1
    · refine isSubmersiveOnAt_affine L ![1 / 2, 1] hL (by rw [finrank_coords]) hU ⟨hx2, hx3⟩
        hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩, ⟨hx2, hx3⟩⟩).1
        (fun e he => ⟨trivial, (mem_simplexDirection _).2 (by
          simpa [L, cutProj, Fin.sum_univ_one] using congrFun he 1)⟩)
        fun w hw => ⟨(0, fun m => if m = 1 then w.1 ⟨1, le_rfl⟩ else 0, 0), ?_, ?_⟩
      · ext m
        fin_cases m <;> simp [L]
      · have hw0 : ∑ m, w.2 m = 0 := (mem_simplexDirection w.2).1 hw.2
        refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
        · obtain ⟨m, hm⟩ := m
          have hm1 : m = 1 := le_antisymm (Fin.le_last m) hm
          subst hm1
          simp [cutProj]
        · rw [Fin.fin_one_eq_zero m]
          simpa [cutProj] using hw0.symm

/-- The cup, the arc `t = 1/2 + 2 v^2`, `t < 1` of a parabola in the plane `ℝ × (0, 1)`, is a
`1`-dimensional bordism with the intervals `[0, 1/4] ≤ [3/4, 1]`: a bordism from the empty set,
its part over the first interval, to two points, its part over a level in the second interval. -/
theorem exists_cup :
    ∃ σ : PBordSimplex 1 1 1 (fun _ => 1) 0,
      σ.M = {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1} ∧
      (∀ s, (σ.I 0).a 0 s = 0 ∧ (σ.I 0).b 0 s = 1 / 4 ∧ (σ.I 0).a 1 s = 3 / 4 ∧
        (σ.I 0).b 1 s = 1) ∧
      (∀ x ∈ σ.M, 1 / 4 < x.2.1 0) ∧
      ∀ s, {v : Fin 1 → ℝ | (v, fun _ => 7 / 8, s) ∈ σ.M}.ncard = 2 := by
  refine ⟨PBordSimplex.cup, rfl, fun s => by simp, fun x hx => ?_, fun s => ?_⟩
  · have h : x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 := hx.1
    nlinarith [sq_nonneg (x.1 0)]
  · rw [Set.ncard_eq_two]
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨fun _ => Real.sqrt 3 / 4, fun _ => -(Real.sqrt 3 / 4), fun h => ?_, ?_⟩
    · have h0 : Real.sqrt 3 / 4 = -(Real.sqrt 3 / 4) := congrFun h 0
      linarith
    · ext v
      simp only [PBordSimplex.cup_M, cupSet, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, -⟩
        have hv : (v 0 - Real.sqrt 3 / 4) * (v 0 + Real.sqrt 3 / 4) = 0 := by nlinarith
        rcases mul_eq_zero.1 hv with h0 | h0
        · left
          funext i
          rw [Fin.fin_one_eq_zero i]
          linarith
        · right
          funext i
          rw [Fin.fin_one_eq_zero i]
          linarith
      · rintro (rfl | rfl)
        · constructor
          · nlinarith
          · norm_num
        · constructor
          · nlinarith
          · norm_num

/-- A tangle (Remark 5.23 of the source: for `n = 1` and `r = 2` the bordisms are tangles in
`ℝ^2 × ℝ`).  The arc `t = 1/2 + 2 v_0^2`, `v_1 = 0`, `t < 1` of a parabola is a `1`-dimensional
bordism embedded in `ℝ^2 × ℝ`, with the intervals `[0, 1/4] ≤ [3/4, 1]`. -/
theorem exists_tangle :
    ∃ σ : PBordSimplex 2 1 1 (fun _ => 1) 0,
      σ.M = {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.1 1 = 0 ∧ x.2.1 0 < 1} ∧
      ∀ s, (σ.I 0).a 0 s = 0 ∧ (σ.I 0).b 0 s = 1 / 4 ∧ (σ.I 0).a 1 s = 3 / 4 ∧
        (σ.I 0).b 1 s = 1 := by
  refine ⟨PBordSimplex.cup.stabilize, ?_, fun s => ?_⟩
  · ext x
    change (x.dropLast ∈ PBordSimplex.cup.M ∧ x.1 (Fin.last 1) = 0) ↔ _
    rw [PBordSimplex.cup_M]
    change ((x.2.1 0 = 1 / 2 + 2 * x.1 (Fin.castSucc 0) ^ 2 ∧ x.2.1 0 < 1) ∧
      x.1 (Fin.last 1) = 0) ↔ _
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  · change cupIntervals.a 0 s = 0 ∧ cupIntervals.b 0 s = 1 / 4 ∧ cupIntervals.a 1 s = 3 / 4 ∧
      cupIntervals.b 1 s = 1
    simp

/-- A point that swings in the line `V = ℝ` is a family of `0`-dimensional bordisms over the
extended `1`-simplex: the members of a family may differ. -/
theorem exists_moving_point {k : Fin 0 → ℕ} :
    ∃ σ : PBordSimplex 1 0 0 k 1, σ.M = {x | x.1 0 = Real.sin (x.2.2.1 1)} :=
  ⟨(PBordSimplex.box fun i => i.elim0).stabilize.translateAlong (fun s _ => Real.sin (s 1))
    (contDiff_pi.2 fun _ => by fun_prop)
    ⟨1, fun s => (pi_norm_const_le _).trans (Real.abs_sin_le_one _)⟩,
    Set.ext fun _ => ⟨fun h => sub_eq_zero.1 h.2, fun h => ⟨fun i => i.elim0, sub_eq_zero.2 h⟩⟩⟩

/-! ### Non-examples -/

/-- A point cannot lie in one of the intervals: a family of `0`-dimensional bordisms whose
manifold is the point `1/2` has no interval containing `1/2`, since a point is not cut
transversally by a level. -/
theorem not_point_in_interval {k : Fin 1 → ℕ} (σ : PBordSimplex 0 0 1 k 0)
    (hM : σ.M = {x | x.2.1 0 = 1 / 2}) (j : Fin (k 0 + 1)) (s : ExtSimplex 0) :
    ¬ ((σ.I 0).a j s ≤ 1 / 2 ∧ 1 / 2 ≤ (σ.I 0).b j s) := by
  rintro ⟨h1, h2⟩
  have hx : ((0, fun _ => 1 / 2, s) : Total 0 1 0) ∈ σ.M := by
    rw [hM]
    rfl
  obtain ⟨-, c, F, -, hF, -, hT⟩ := σ.cut_submersive 0 j (0, fun _ => 1 / 2, s) hx h1 h2
  obtain ⟨e, he, hpe⟩ := hT (fun _ => 1, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hφ : coordT 0 1 0 0 e = 0 :=
    hF.clm_apply_eq_zero_of_subset_level ⟨_, hx, rfl⟩ (coordT 0 1 0 0) (1 / 2) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [hM] at hy
      exact hy) he
  have h1' : e.2.1 0 = 1 := congrFun (congrArg Prod.fst hpe) ⟨0, le_rfl⟩
  rw [coordT_apply] at hφ
  linarith

/-- The height function of the cup is critical at its lowest point, so the cup cannot be cut
there: no interval of a bordism whose manifold is the cup contains the critical value `1/2`. -/
theorem not_cup_critical_in_interval {n : ℕ} {k : Fin 1 → ℕ} (σ : PBordSimplex 1 n 1 k 0)
    (hM : σ.M = {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1}) (j : Fin (k 0 + 1)) :
    ¬ ((σ.I 0).a j (ExtSimplex.vertex 0) ≤ 1 / 2 ∧ 1 / 2 ≤ (σ.I 0).b j (ExtSimplex.vertex 0)) :=
  σ.not_mem_interval_of_M_eq_cupSet hM j

/-- The manifold of a family of bordisms lies in the box: it is never the whole space when
there is a box direction. -/
theorem ne_univ {k : Fin (d + 1) → ℕ} (σ : PBordSimplex r n (d + 1) k l) : σ.M ≠ Set.univ := by
  intro h
  have hx : ((0, fun _ => (σ.I 0).b (Fin.last (k 0)) (ExtSimplex.vertex 0), ExtSimplex.vertex 0) :
      Total r (d + 1) l) ∈ σ.M := h ▸ Set.mem_univ _
  exact lt_irrefl _ (σ.subset_box _ hx 0).2

/-- A point of the line `V = ℝ` that runs off to infinity along the extended `1`-simplex is not
a family of `0`-dimensional bordisms: the manifolds of a family stay in a bounded part of `V`. -/
theorem not_exists_runaway {k : Fin 0 → ℕ} :
    ¬ ∃ σ : PBordSimplex 1 0 0 k 1, σ.M = {x | x.1 0 = x.2.2.1 1} := by
  rintro ⟨σ, hM⟩
  have hb := σ.isBounded
  rw [hM] at hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hmem : (fun _ => |R| + 1 : Fin 1 → ℝ) ∈
      Prod.fst '' {x : Total 1 0 1 | x.1 0 = x.2.2.1 1} :=
    ⟨(fun _ => |R| + 1, 0, ExtSimplex.segment (|R| + 1)), by
      simp [ExtSimplex.segment_val], rfl⟩
  have h := hR _ hmem
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  linarith [le_abs_self R]

/-! ### Properties -/

/-- The total space of a family of `n`-dimensional bordisms over the extended `l`-simplex is a
submanifold of dimension `n + l`. -/
theorem isSubmanifold_image (σ : PBordSimplex r n d k l) :
    IsSubmanifold (n + l) (Total.toAmbient '' σ.M) :=
  IsSubmanifold.of_isSubmersiveOnAt (by
    rintro _ ⟨x, hx, rfl⟩
    exact σ.submersion x hx)

/-- The member of a family over any point `s` of the extended simplex is itself a bordism, a
family over the extended `0`-simplex, with the intervals at `s`. -/
theorem exists_fibre (σ : PBordSimplex r n d k l) (s : ExtSimplex l) :
    ∃ τ : PBordSimplex r n d k 0,
      (∀ i j t, (τ.I i).a j t = (σ.I i).a j s ∧ (τ.I i).b j t = (σ.I i).b j s) ∧
        τ.M = {y | (y.1, y.2.1, s) ∈ σ.M} :=
  σ.exists_fibre s

/-- The simplicial operators of Definition 5.10 of the source are defined on all simplices: for
every map `f` of the vertices of the `m`-simplex to those of the `l`-simplex, the pullback of an
`l`-simplex `σ` along the affine map `|f|` of extended simplices, with the intervals and the
member of `σ` at `|f| s` placed over `s`, is an `m`-simplex. -/
theorem exists_pullback {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (σ : PBordSimplex r n d k l) :
    ∃ τ : PBordSimplex r n d k m,
      (∀ i j s, (τ.I i).a j s = (σ.I i).a j (ExtSimplex.map f s) ∧
        (τ.I i).b j s = (σ.I i).b j (ExtSimplex.map f s)) ∧
      τ.M = {x | (x.1, x.2.1, ExtSimplex.map f x.2.2) ∈ σ.M} :=
  ⟨{ I := fun i => (σ.I i).spatial f
     M := Total.map f ⁻¹' σ.M
     subset_box := fun x hx => σ.spatial_subset_box f x hx
     isBounded := σ.spatial_isBounded f
     isClosed := fun x hx hbox => σ.spatial_isClosed f x hx hbox
     proper := fun K hK hKc => σ.spatial_proper f K hK hKc
     submersion := fun x hx => σ.spatial_submersion f x hx
     cut_submersive := fun i j x hx h1 h2 => σ.spatial_cut_submersive f i j x hx h1 h2 },
    fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- Gluing (Remark 5.20 of the source).  Let `σ₁` and `σ₂` be families of bordisms with one
cutting direction whose intervals are the first `p + 1` and the last `q + 1` of a family `I` of
`p + q + 1` ordered intervals, so that the last interval of `σ₁` is the first interval of `σ₂`,
and let the two manifolds agree over this common interval.  Then the union of the two manifolds
is the manifold of a family of bordisms with the intervals `I`. -/
theorem exists_union {p q : ℕ} (σ₁ : PBordSimplex r n 1 (fun _ => p) l)
    (σ₂ : PBordSimplex r n 1 (fun _ => q) l) (I : IntSimplex (p + q) l)
    (h₁ : ∀ j : Fin (p + 1), I.a (Fin.castLE (by omega) j) = (σ₁.I 0).a j ∧
      I.b (Fin.castLE (by omega) j) = (σ₁.I 0).b j)
    (h₂ : ∀ j : Fin (q + 1), I.a (Fin.natAdd p j) = (σ₂.I 0).a j ∧
      I.b (Fin.natAdd p j) = (σ₂.I 0).b j)
    (hM : ∀ x : Total r 1 l, (σ₂.I 0).a 0 x.2.2 < x.2.1 0 →
      x.2.1 0 < (σ₁.I 0).b (Fin.last p) x.2.2 → (x ∈ σ₁.M ↔ x ∈ σ₂.M)) :
    ∃ σ : PBordSimplex r n 1 (fun _ => p + q) l, σ.I 0 = I ∧ σ.M = σ₁.M ∪ σ₂.M := by
  let c₁ : Fin (0 + 1) →o Fin (p + 1) := ⟨fun _ => Fin.last p, fun _ _ _ => le_rfl⟩
  let c₂ : Fin (0 + 1) →o Fin (q + 1) := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let g₁ : Fin (p + 1) →o Fin (p + q + 1) :=
    ⟨Fin.castLE (by omega), fun _ _ h => (Fin.castLE_le_castLE_iff _).2 h⟩
  let g₂ : Fin (q + 1) →o Fin (p + q + 1) :=
    ⟨Fin.natAdd p, fun _ _ h => (Fin.natAdd_le_natAdd_iff p).2 h⟩
  have hg₁ : ∀ j, (g₁ j : ℕ) = j := fun j => rfl
  have hg₂ : ∀ j, (g₂ j : ℕ) = j + p := fun j => Nat.add_comm _ _
  have hg : g₁ (Fin.last p) = g₂ 0 := Fin.ext (by rw [hg₁, hg₂]; simp)
  have ha : (σ₁.I 0).a (Fin.last p) = (σ₂.I 0).a 0 :=
    ((h₁ (Fin.last p)).1.symm.trans (congrArg I.a hg)).trans (h₂ 0).1
  have hb : (σ₁.I 0).b (Fin.last p) = (σ₂.I 0).b 0 :=
    ((h₁ (Fin.last p)).2.symm.trans (congrArg I.b hg)).trans (h₂ 0).2
  have hI : (fun i => (σ₁.I i).reindex c₁) = fun i => (σ₂.I i).reindex c₂ := by
    funext i
    rw [Subsingleton.elim i 0]
    exact IntSimplex.ext (funext fun _ => ha) (funext fun _ => hb)
  have hbox₁ : ∀ x : Total r 1 l, x.2 ∈ boxFamily (fun i => (σ₁.I i).reindex c₁) →
      (σ₂.I 0).a 0 x.2.2 < x.2.1 0 ∧ x.2.1 0 < (σ₁.I 0).b (Fin.last p) x.2.2 := by
    intro x h
    have h0 := h 0
    refine ⟨?_, h0.2⟩
    rw [← ha]
    exact h0.1
  have hM' : σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₁.I i).reindex c₁) =
      σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ₂.I i).reindex c₂) := by
    rw [← hI]
    ext x
    constructor
    · rintro ⟨hx, hbx⟩
      obtain ⟨h1, h2⟩ := hbox₁ x hbx
      exact ⟨(hM x h1 h2).1 hx, hbx⟩
    · rintro ⟨hx, hbx⟩
      obtain ⟨h1, h2⟩ := hbox₁ x hbx
      exact ⟨(hM x h1 h2).2 hx, hbx⟩
  obtain ⟨σ, ⟨⟨hf, hfM⟩, ⟨hbk, hbM⟩⟩, -⟩ := PBordSimplex.existsUnique_glue c₁ c₂ g₁ g₂
    rfl rfl hg₁ hg₂ σ₁ σ₂ hI hM'
  have hI₁ : I.reindex g₁ = σ₁.I 0 :=
    IntSimplex.ext (funext fun j => (h₁ j).1) (funext fun j => (h₁ j).2)
  have hI₂ : I.reindex g₂ = σ₂.I 0 :=
    IntSimplex.ext (funext fun j => (h₂ j).1) (funext fun j => (h₂ j).2)
  refine ⟨σ, IntSimplex.eq_of_reindex_eq (σ.I 0) I g₁ g₂ hg₁ hg₂
    ((congrFun hf 0).trans hI₁.symm) ((congrFun hbk 0).trans hI₂.symm), ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    rcases boxFamily_subset_union_reindex σ.I g₁ g₂ hg₁ hg₂ (σ.subset_box x hx) with h | h
    · exact Or.inl (hfM ▸ ⟨hx, h⟩)
    · exact Or.inr (hbM ▸ ⟨hx, h⟩)
  · rintro x (hx | hx)
    · rw [← hfM] at hx
      exact hx.1
    · rw [← hbM] at hx
      exact hx.1

/-- Without parameters the notion is that of Definition 6.1 of the source: intervals `I`, with
open box `B`, and a subset `N` of `V × ℝ^d`, `V = ℝ^r`, form a `0`-simplex exactly when `N` lies
in `V × B`, is bounded in the direction of `V`, is closed in `V × B`, is an `n`-dimensional
submanifold, and, for each direction `i`, the projection to the box coordinates `i, …, d` is
submersive on `N` at the points over the intervals of that direction. -/
theorem exists_iff_isSubmanifold (I : ∀ i : Fin d, IntSimplex (k i) 0)
    (N : Set ((Fin r → ℝ) × (Fin d → ℝ))) (B : Set (Fin d → ℝ))
    (hB : B = Set.univ.pi fun i => Set.Ioo ((I i).a 0 (ExtSimplex.vertex 0))
      ((I i).b (Fin.last (k i)) (ExtSimplex.vertex 0))) :
    (∃ σ : PBordSimplex r n d k 0, σ.I = I ∧ σ.M = {x | (x.1, x.2.1) ∈ N}) ↔
      N ⊆ Set.univ ×ˢ B ∧ Bornology.IsBounded (Prod.fst '' N) ∧
      closure N ∩ Set.univ ×ˢ B ⊆ N ∧ IsSubmanifold n N ∧
      ∀ i j, ∀ y ∈ N, (I i).a j (ExtSimplex.vertex 0) ≤ y.2 i →
        y.2 i ≤ (I i).b j (ExtSimplex.vertex 0) →
        IsSubmersiveOnAt n N
          ((LinearMap.pi fun m : {m : Fin d // i ≤ m} => LinearMap.proj (m : Fin d)) ∘ₗ
            LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)) ⊤ y := by
  have hmemB : ∀ t : Fin d → ℝ, t ∈ B ↔ ∀ i, (I i).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0) := by
    intro t
    rw [hB]
    simp
  constructor
  · rintro ⟨σ, rfl, hM⟩
    have hN : N = {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} := by
      ext y
      rw [hM]
      rfl
    have hι : Continuous fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
        ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    refine ⟨fun y hy => ⟨Set.mem_univ _, (hmemB _).2 ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hN] at hy
      exact σ.subset_box _ hy
    · refine σ.isBounded.subset ?_
      rintro v ⟨y, hy, rfl⟩
      rw [hN] at hy
      exact ⟨_, hy, rfl⟩
    · rintro y ⟨hy, -, hyB⟩
      have h1 : ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0) ∈ closure σ.M := by
        rw [hN] at hy
        exact hι.closure_preimage_subset σ.M hy
      have h2 := σ.isClosed _ h1 ((hmemB _).1 hyB)
      rw [hN]
      exact h2
    · rw [hN]
      exact σ.isSubmanifold_base
    · intro i j y hy h1 h2
      rw [hN] at hy ⊢
      exact σ.isSubmersiveOnAt_base i j y hy h1 h2
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact PBordSimplex.exists_of_isSubmanifold I N (fun y hy => (hmemB _).1 (h1 hy).2) h2
      (fun y hy hb => h3 ⟨hy, Set.mem_univ _, (hmemB _).2 hb⟩) h4 h5

/-- Cutting off: for a bordism `(M, I)` and a smooth family `I'`, over the extended `l`-simplex,
of intervals that each lie in one of the intervals `I` and span boxes inside the box of `I`, the
parts of `M` over the boxes `B(I'(s))` form an `l`-simplex.  For `l = 1` this is a path from a
bordism to the same bordism with a piece of its collar cut off. -/
theorem exists_cutoff {k' : Fin d → ℕ} (σ : PBordSimplex r n d k 0)
    (I' : ∀ i : Fin d, IntSimplex (k' i) l)
    (hbox : ∀ q ∈ boxFamily I', (q.1, ExtSimplex.vertex 0) ∈ boxFamily σ.I)
    (hint : ∀ (i : Fin d) (j : Fin (k' i + 1)), ∃ j' : Fin (k i + 1), ∀ s,
      (σ.I i).a j' (ExtSimplex.vertex 0) ≤ (I' i).a j s ∧
        (I' i).b j s ≤ (σ.I i).b j' (ExtSimplex.vertex 0)) :
    ∃ τ : PBordSimplex r n d k' l, τ.I = I' ∧
      τ.M = {x | (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M ∧ x.2 ∈ boxFamily I'} :=
  σ.exists_cutoff I' hbox hint

/-- The notion does not depend on the linear coordinates of `V = ℝ^r`: the image of a family of
bordisms under a linear automorphism of `V` is a family of bordisms with the same intervals. -/
theorem exists_image_linearEquiv (σ : PBordSimplex r n d k l)
    (A : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = {x | (A.symm x.1, x.2) ∈ σ.M} :=
  σ.exists_image_linearEquiv A

/-- Each manifold of a family is bounded: it lies in a ball of `V` times the closure of its
box. -/
theorem isBounded_fibre (σ : PBordSimplex r n d k l) (s : ExtSimplex l) :
    Bornology.IsBounded {p : (Fin r → ℝ) × (Fin d → ℝ) | (p.1, p.2, s) ∈ σ.M} := by
  refine ((σ.isBounded).prod (Bornology.IsBounded.pi fun i =>
    Metric.isBounded_Icc ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))).subset ?_
  intro p hp
  exact ⟨⟨_, hp, rfl⟩, fun i _ => ⟨(σ.subset_box _ hp i).1.le, (σ.subset_box _ hp i).2.le⟩⟩

/-- Cutting at a level inside an interval: the part of a family of `(n + 1)`-dimensional
bordisms on a level of a box direction that lies in one of the intervals of that direction is a
family of `n`-dimensional manifolds, one of the manifolds between which the bordisms run. -/
theorem isSubmanifold_level (σ : PBordSimplex r (n + 1) d k l) (i : Fin d) (j : Fin (k i + 1))
    (c : ℝ) (hc : ∀ s, (σ.I i).a j s ≤ c ∧ c ≤ (σ.I i).b j s) :
    IsSubmanifold (n + l) (Total.toAmbient '' {x | x ∈ σ.M ∧ x.2.1 i = c}) :=
  σ.isSubmanifold_level i j c hc

/-- At a point of the manifold over an interval of the box direction `i`, the manifold is
submersed onto all box directions from `i` on, not only onto the direction `i`: there are at
most `n` of them. -/
theorem card_le_of_mem_interval (σ : PBordSimplex r n d k l) (i : Fin d) (j : Fin (k i + 1))
    (x : Total r d l) (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) : Fintype.card {m : Fin d // i ≤ m} ≤ n :=
  σ.card_le_of_mem_interval i j x hx h1 h2

/-- A curve in two box directions never lies over an interval of the first direction: there it
would have to be submersed onto both directions. -/
theorem not_mem_interval_of_curve {k : Fin 2 → ℕ} (σ : PBordSimplex r 1 2 k l)
    (j : Fin (k 0 + 1)) (x : Total r 2 l) (hx : x ∈ σ.M) :
    ¬ ((σ.I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  have h := σ.card_le_of_mem_interval 0 j x hx h1 h2
  have hcard : Fintype.card {m : Fin 2 // (0 : Fin 2) ≤ m} = 2 := by decide
  omega

/-- With one interval in each box direction, a family of `n`-dimensional bordisms in `d > n`
box directions is empty: over the interiors of the intervals the manifold is submersed onto the
box, which has too many dimensions. -/
theorem eq_empty_of_lt (σ : PBordSimplex r n d (fun _ => 0) l) (h : n < d) : σ.M = ∅ :=
  σ.eq_empty_of_lt h

/-- With one interval in a box direction `i` such that more than `n` directions come from `i`
on, a family of `n`-dimensional bordisms is empty, whatever the intervals in the other
directions. -/
theorem eq_empty_of_lt_of_eq_zero (σ : PBordSimplex r n d k l) (i : Fin d) (h : n + i < d)
    (hk : k i = 0) : σ.M = ∅ :=
  σ.eq_empty_of_lt_of_eq_zero i h hk

/-- With more box directions than dimensions and one interval in each direction, the families
of bordisms are the families of intervals, each with the empty manifold. -/
theorem bijective_I_of_lt (h : n < d) :
    Function.Bijective (fun σ : PBordSimplex r n d (fun _ => 0) l => σ.I) :=
  ⟨fun σ τ hI => PBordSimplex.ext hI ((σ.eq_empty_of_lt h).trans (τ.eq_empty_of_lt h).symm),
    fun I => ⟨PBordSimplex.empty r n I, PBordSimplex.empty_I r n I⟩⟩

/-- With no box directions and no parameters, the manifold is compact: the objects are closed
manifolds embedded in `V`. -/
theorem isCompact_of_zero {k : Fin 0 → ℕ} (σ : PBordSimplex r n 0 k 0) : IsCompact σ.M := by
  have hsub : Subsingleton ((Fin 0 → ℝ) × ExtSimplex 0) :=
    ⟨fun p q => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => by
      have hp := p.2.2
      have hq := q.2.2
      rw [Fin.sum_univ_one] at hp hq
      rw [Fin.fin_one_eq_zero i, hp, hq]))⟩
  have h := σ.proper Set.univ (fun q _ i => i.elim0)
    (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isCompact
  simpa using h

/-! ### Constancy outside the standard simplex -/

/-- Constancy outside the standard simplex, the reading of the phrase of clause (2b) that the
source uses for its paths, is not preserved by the degeneracies: if the pullback `τ` of a
`1`-simplex `σ` along the map `|Δ^2|_e → |Δ^1|_e` that identifies the vertices `0` and `1` has
members that are constant near every point outside the standard simplex `|Δ^2|`, then all members
of `σ` are equal. -/
theorem fibre_eq_of_pullback_eventually_const (σ : PBordSimplex r n d k 1)
    (τ : PBordSimplex r n d k 2)
    (hτ : τ.M = {x | (x.1, x.2.1, ExtSimplex.map ![0, 0, 1] x.2.2) ∈ σ.M})
    (h : ∀ s : ExtSimplex 2, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M})
    (s s' : ExtSimplex 1) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ σ.M} = {y | (y.1, y.2, s') ∈ σ.M} := by
  rw [hτ] at h
  exact Total.fibre_eq_of_pullback_eventually_const σ.M h s s'

/-- A path as in Example 5.13 of the source: the intervals `(0, 1 + ε(s))`, for a smooth step
`ε`, form a `1`-simplex whose members are constant near every point outside the standard simplex
`|Δ^1|`, a path from the interval `(0, 1)` to the interval `(0, 2)`. -/
theorem exists_step :
    ∃ σ : PBordSimplex 0 1 1 (fun _ => 0) 1,
      (∀ s : ExtSimplex 1, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ σ.M} = {y | (y.1, y.2, s) ∈ σ.M}) ∧
      {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} =
        {y | 0 < y.2 0 ∧ y.2 0 < 1} ∧
      {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, ExtSimplex.vertex 1) ∈ σ.M} =
        {y | 0 < y.2 0 ∧ y.2 0 < 2} := by
  obtain ⟨σ, -, -, h, h0, h1, -⟩ := PBordSimplex.exists_step
  exact ⟨σ, h, h0, h1⟩

/-- Constancy outside the standard simplex is not a law of a simplicial set with the degeneracy
maps of Definition 5.10 of the source: there is a `1`-simplex `σ` whose members are constant near
every point outside the standard simplex `|Δ^1|`, while the members of its degeneracy `τ`, the
pullback of `σ` along the map `|Δ^2|_e → |Δ^1|_e` that identifies the vertices `0` and `1`, are
not constant near every point outside the standard simplex `|Δ^2|`. -/
theorem exists_step_pullback :
    ∃ (σ : PBordSimplex 0 1 1 (fun _ => 0) 1) (τ : PBordSimplex 0 1 1 (fun _ => 0) 2),
      τ.M = {x | (x.1, x.2.1, ExtSimplex.map ![0, 0, 1] x.2.2) ∈ σ.M} ∧
      (∀ s : ExtSimplex 1, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ σ.M} = {y | (y.1, y.2, s) ∈ σ.M}) ∧
      ¬ ∀ s : ExtSimplex 2, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        {y : (Fin 0 → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M} := by
  obtain ⟨σ, τ, hτ, h, -, -, hn⟩ := PBordSimplex.exists_step
  exact ⟨σ, τ, hτ, h, hn⟩

/-- Every simplex can be pulled back from the standard simplex: for an `l`-simplex `σ` there are
an `l`-simplex `τ` and a map `ρ` of the extended simplex `|Δ^l|_e` into the standard simplex
`|Δ^l|`, which fixes the vertices and sends the points beyond the `i`-th face, those with
`s_i ≤ 0`, into that face, such that the intervals and the member of `τ` over `s` are those of
`σ` over `ρ s`.  So `τ` has the vertices of `σ`, and outside `|Δ^l|` its members are those of `σ`
over the faces. -/
theorem exists_collared (σ : PBordSimplex r n d k l) :
    ∃ (τ : PBordSimplex r n d k l) (ρ : ExtSimplex l → ExtSimplex l),
      (∀ s i, 0 ≤ (ρ s).1 i) ∧ (∀ s i, s.1 i ≤ 0 → (ρ s).1 i = 0) ∧
      (∀ v, ρ (ExtSimplex.vertex v) = ExtSimplex.vertex v) ∧
      (∀ i j s, (τ.I i).a j s = (σ.I i).a j (ρ s) ∧ (τ.I i).b j s = (σ.I i).b j (ρ s)) ∧
      τ.M = {x | (x.1, x.2.1, ρ x.2.2) ∈ σ.M} :=
  σ.exists_collared

/-- Paths that are constant outside the standard simplex, as those of Example 5.13 of the source
are, join the same bordisms as all paths: for a `1`-simplex `σ` there is a `1`-simplex `τ` with
the same intervals and the same member at each of the two vertices, whose intervals and members
are constant near every point of `|Δ^1|_e` outside `|Δ^1|`. -/
theorem exists_const_outside (σ : PBordSimplex r n d k 1) :
    ∃ τ : PBordSimplex r n d k 1,
      (∀ s : ExtSimplex 1, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        (∀ i j, (τ.I i).a j s' = (τ.I i).a j s ∧ (τ.I i).b j s' = (τ.I i).b j s) ∧
        {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M}) ∧
      ∀ v : Fin 2,
        (∀ i j, (τ.I i).a j (ExtSimplex.vertex v) = (σ.I i).a j (ExtSimplex.vertex v) ∧
          (τ.I i).b j (ExtSimplex.vertex v) = (σ.I i).b j (ExtSimplex.vertex v)) ∧
        {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex v) ∈ τ.M} =
          {y | (y.1, y.2, ExtSimplex.vertex v) ∈ σ.M} :=
  σ.exists_const_outside

/-- In dimension at least `2` constancy outside the standard simplex leaves a single member
there: the part of the extended simplex outside the standard simplex is then connected, so a
simplex `σ` of dimension `l + 2` whose members are constant near every point outside the
standard simplex has the same member over any two points outside the standard simplex. -/
theorem fibre_eq_of_eventually_const (σ : PBordSimplex r n d k (l + 2))
    (h : ∀ s : ExtSimplex (l + 2), (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ σ.M} = {y | (y.1, y.2, s) ∈ σ.M})
    {s s' : ExtSimplex (l + 2)} (hs : ∃ i, s.1 i < 0) (hs' : ∃ i, s'.1 i < 0) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ σ.M} = {y | (y.1, y.2, s') ∈ σ.M} :=
  Total.fibre_eq_of_eventually_const_outside σ.M h hs hs'

/-- A path that changes, such as the path of `exists_step`, is not an edge of a simplex of
dimension at least `2` that is constant outside the standard simplex.  Let `τ` be a simplex of
dimension `l + 2` whose members are constant near every point outside the standard simplex, and
let the `1`-simplex `σ` be its edge from the vertex `a` to a different vertex `b`, the pullback
of `τ` along the affine map `|Δ^1|_e → |Δ^(l+2)|_e` induced by `0 ↦ a`, `1 ↦ b`.  Then `σ` has
the same member over any two points outside the standard simplex `|Δ^1|`, before its start and
after its end. -/
theorem fibre_eq_of_edge_eventually_const (τ : PBordSimplex r n d k (l + 2))
    (h : ∀ s : ExtSimplex (l + 2), (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M})
    {a b : Fin (l + 3)} (hab : a ≠ b) (σ : PBordSimplex r n d k 1)
    (hσ : σ.M = {x | (x.1, x.2.1, ExtSimplex.map ![a, b] x.2.2) ∈ τ.M})
    {s s' : ExtSimplex 1} (hs : ∃ i, s.1 i < 0) (hs' : ∃ i, s'.1 i < 0) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ σ.M} = {y | (y.1, y.2, s') ∈ σ.M} := by
  rw [hσ]
  exact Total.fibre_edge_eq_of_eventually_const_outside τ.M h hab hs hs'

/-- Every simplex is a trivial family, as clause (2b) of Definition 5.6 of the source asks and
Remark 5.9 records: for every point `s₀` of the extended simplex the family is diffeomorphic,
over the extended simplex, to the product of its fibre at `s₀` with the extended simplex. -/
theorem isTrivialFamily (σ : PBordSimplex r n d k l) (s₀ : ExtSimplex l) :
    ∃ Θ Ψ : Ambient r d l → Ambient r d l,
      let P : Set (Ambient r d l) :=
        Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}
      Set.MapsTo Θ (Total.toAmbient '' σ.M) P ∧ Set.MapsTo Ψ P (Total.toAmbient '' σ.M) ∧
        Set.InvOn Ψ Θ (Total.toAmbient '' σ.M) P ∧
        (∀ e ∈ Total.toAmbient '' σ.M, ContDiffAt ℝ ∞ Θ e ∧ (Θ e).2.2 = e.2.2) ∧
        ∀ e ∈ P, ContDiffAt ℝ ∞ Ψ e ∧ (Ψ e).2.2 = e.2.2 :=
  σ.exists_trivialization s₀

end PBordSimplexSanity

end HigherBord
