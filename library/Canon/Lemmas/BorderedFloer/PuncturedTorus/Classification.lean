import Canon.Lemmas.BorderedFloer.PuncturedTorus.Moves
import Canon.Lemmas.QuantumTrace.SLn.Classical.ConjugateWords
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Free homotopy classes of closed curves in the punctured torus

Every closed curve is freely homotopic to a polygon, and two polygons are freely homotopic when the
products of their letters are conjugate.  So free homotopy classes of closed curves are the
conjugacy classes of the free group on two generators.

## Main definitions

* `BorderedFloer.PuncturedTorus.wordPolygon`: the polygon of a word in the free group.

## Main results

* `BorderedFloer.PuncturedTorus.exists_polygon`: every closed curve is homotopic to a polygon.
* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_iff_holonomy_eq`: the classification.
-/

open Set

noncomputable section

namespace BorderedFloer.PuncturedTorus

/-- The polygon of a word, ended by one rest so that the empty word gives a constant curve. -/
def wordPolygon (L : List (Fin 2 × Bool)) : ℝ → ℝ × ℝ :=
  polygon (L.map some ++ [none])

/-- The polygon of a word is a closed curve. -/
theorem isClosedCurve_wordPolygon (L : List (Fin 2 × Bool)) : IsClosedCurve (wordPolygon L) :=
  isClosedCurve_polygon (by simp)

/-- The holonomy of the polygon of a word is the class of the word. -/
theorem holonomy_wordPolygon (L : List (Fin 2 × Bool)) :
    holonomy (wordPolygon L) = ConjClasses.mk (FreeGroup.mk L) := by
  rw [wordPolygon, holonomy_polygon (by simp)]
  simp [List.reduceOption, List.filterMap_append]

/-- Every list of steps gives the polygon of its word. -/
theorem polygon_homotopic_wordPolygon {l : List (Option (Fin 2 × Bool))} (hl : l ≠ []) :
    IsFreelyHomotopic (polygon l) (wordPolygon l.reduceOption) := by
  refine isFreelyHomotopic_trans (polygon_concat_none hl) ?_
  suffices h : ∀ a : List (Option (Fin 2 × Bool)), IsFreelyHomotopic (polygon (a ++ l ++ [none]))
      (polygon (a ++ l.reduceOption.map some ++ [none])) by simpa [wordPolygon] using h []
  clear hl
  induction l with
  | nil => intro a; simpa [List.reduceOption] using
      isFreelyHomotopic_refl (isClosedCurve_polygon (l := a ++ [none]) (by simp))
  | cons x l ih =>
    intro a
    obtain _ | x := x
    · refine isFreelyHomotopic_trans ?_ (by simpa [List.reduceOption] using ih a)
      simpa using polygon_remove_rest a (l ++ [none]) (by simp)
    · simpa [List.reduceOption] using ih (a ++ [some x])

/-- A word may be rotated. -/
theorem wordPolygon_of_isRotated {L L' : List (Fin 2 × Bool)} (h : List.IsRotated L L') :
    IsFreelyHomotopic (wordPolygon L) (wordPolygon L') := by
  obtain rfl | hne := eq_or_ne L []
  · obtain rfl := List.isRotated_nil_iff'.1 h
    exact isFreelyHomotopic_refl (isClosedCurve_wordPolygon [])
  have hL : L.map some ≠ ([] : List (Option (Fin 2 × Bool))) := by simpa using hne
  exact isFreelyHomotopic_trans (isFreelyHomotopic_symm (polygon_concat_none hL))
    (isFreelyHomotopic_trans (polygon_of_isRotated hL (h.map some))
      (polygon_concat_none (by simpa using fun e => hne (by simpa [e] using h))))

/-- A step of reduction in the free group does not change the homotopy class. -/
theorem wordPolygon_step {L L' : List (Fin 2 × Bool)} (h : FreeGroup.Red.Step L L') :
    IsFreelyHomotopic (wordPolygon L) (wordPolygon L') := by
  obtain @⟨u, v, x, b⟩ := h
  have r1 : IsFreelyHomotopic (wordPolygon (u ++ (x, b) :: (x, !b) :: v))
      (wordPolygon ((x, b) :: (x, !b) :: (v ++ u))) :=
    wordPolygon_of_isRotated (by
      rw [← List.cons_append, ← List.cons_append]
      exact List.isRotated_append)
  have r2 : IsFreelyHomotopic (wordPolygon ((x, b) :: (x, !b) :: (v ++ u)))
      (wordPolygon (v ++ u)) := by
    have c := polygon_cancel (x, b) ((v ++ u).map some ++ [none])
    have d := polygon_homotopic_wordPolygon
      (l := none :: none :: ((v ++ u).map some ++ [none])) (by simp)
    have e : (none :: none :: ((v ++ u).map some ++ [none])).reduceOption = v ++ u := by
      simp [List.reduceOption, List.filterMap_append]
    rw [e] at d
    exact isFreelyHomotopic_trans c d
  exact isFreelyHomotopic_trans r1
    (isFreelyHomotopic_trans r2 (wordPolygon_of_isRotated List.isRotated_append))

/-- Reduction in the free group does not change the homotopy class. -/
theorem wordPolygon_red {L L' : List (Fin 2 × Bool)} (h : FreeGroup.Red L L') :
    IsFreelyHomotopic (wordPolygon L) (wordPolygon L') := by
  induction h with
  | refl => exact isFreelyHomotopic_refl (isClosedCurve_wordPolygon L)
  | tail _ hs ih => exact isFreelyHomotopic_trans ih (wordPolygon_step hs)

/-- Words for one element of the free group give homotopic polygons. -/
theorem wordPolygon_of_mk_eq {L L' : List (Fin 2 × Bool)}
    (h : FreeGroup.mk L = FreeGroup.mk L') :
    IsFreelyHomotopic (wordPolygon L) (wordPolygon L') :=
  isFreelyHomotopic_trans (wordPolygon_red (FreeGroup.reduce.red (L := L)))
    (FreeGroup.reduce.sound h ▸ isFreelyHomotopic_symm (wordPolygon_red FreeGroup.reduce.red))

/-- Words for conjugate elements give homotopic polygons. -/
theorem wordPolygon_of_isConj {L L' : List (Fin 2 × Bool)}
    (h : IsConj (FreeGroup.mk L) (FreeGroup.mk L')) :
    IsFreelyHomotopic (wordPolygon L) (wordPolygon L') := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isFreelyHomotopic_trans (wordPolygon_of_mk_eq (L' := FreeGroup.invRev c.toWord ++
    (c.toWord ++ L)) (by simp [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]))
    (isFreelyHomotopic_trans (wordPolygon_of_isRotated List.isRotated_append)
      (wordPolygon_of_mk_eq ?_))
  rw [← hc]
  simp [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord, mul_assoc]

/-- The difference of two squares whose centres lie in the hull of one chart is a step. -/
theorem exists_step_of_hull {i : Chart} {p q : ℤ × ℤ} (hp : centre p ∈ i.hull)
    (hq : centre q ∈ i.hull) : ∃ s, q = p + stepOf s := by
  have key : ∀ a m : ℤ, (m : ℝ) < a + 1 / 2 → (a : ℝ) + 1 / 2 < m + 1 → a = m := fun a m h1 h2 => by
    have h1' : (m : ℝ) < (a : ℝ) + 1 := by linarith
    have h2' : (a : ℝ) < (m : ℝ) + 1 := by linarith
    have h1'' : m < a + 1 := by exact_mod_cast h1'
    have h2'' : a < m + 1 := by exact_mod_cast h2'
    omega
  cases i with
  | square m =>
    exact ⟨none, by
      rw [show q = p from Prod.ext ((key q.1 m.1 hq.1 hq.2.1).trans (key p.1 m.1 hp.1 hp.2.1).symm)
        ((key q.2 m.2 hq.2.2.1 hq.2.2.2).trans (key p.2 m.2 hp.2.2.1 hp.2.2.2).symm)]
      simp [stepOf]⟩
  | horiz m =>
    obtain ⟨⟨p1, p2, p3, p4⟩, p5, p6⟩ := hp
    obtain ⟨⟨q1, q2, q3, q4⟩, q5, q6⟩ := hq
    have ep := key p.1 m.1 p5 p6
    have eq := key q.1 m.1 q5 q6
    simp only [centre] at p1 p2 q1 q2
    rw [ep] at p1 p2
    rw [eq] at q1 q2
    have a1 : ((m.2 - 1 : ℤ) : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ m.2 := by push_cast; constructor <;> linarith
    have a2 : ((m.2 - 1 : ℤ) : ℝ) ≤ q.2 ∧ (q.2 : ℝ) ≤ m.2 := by push_cast; constructor <;> linarith
    norm_cast at a1 a2
    obtain h | h | h : q.2 = p.2 ∨ q.2 = p.2 + 1 ∨ q.2 = p.2 + -1 := by omega
    · exact ⟨none, Prod.ext (by simp [stepOf]; omega) (by simp [stepOf]; omega)⟩
    · exact ⟨some (1, true), by rw [stepOf_one]; exact Prod.ext (by simp; omega) (by simp [h])⟩
    · exact ⟨some (1, false), by rw [stepOf_one]; exact Prod.ext (by simp; omega) (by simp [h])⟩
  | vert m =>
    obtain ⟨⟨p1, p2, p3, p4⟩, p5, p6⟩ := hp
    obtain ⟨⟨q1, q2, q3, q4⟩, q5, q6⟩ := hq
    have ep := key p.2 m.2 p5 p6
    have eq := key q.2 m.2 q5 q6
    simp only [centre] at p1 p2 q1 q2
    rw [ep] at p1 p2
    rw [eq] at q1 q2
    have a1 : ((m.1 - 1 : ℤ) : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ m.1 := by push_cast; constructor <;> linarith
    have a2 : ((m.1 - 1 : ℤ) : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ m.1 := by push_cast; constructor <;> linarith
    norm_cast at a1 a2
    obtain h | h | h : q.1 = p.1 ∨ q.1 = p.1 + 1 ∨ q.1 = p.1 + -1 := by omega
    · exact ⟨none, Prod.ext (by simp [stepOf]; omega) (by simp [stepOf]; omega)⟩
    · exact ⟨some (0, true), by rw [stepOf_zero]; exact Prod.ext (by simp [h]) (by simp; omega)⟩
    · exact ⟨some (0, false), by rw [stepOf_zero]; exact Prod.ext (by simp [h]) (by simp; omega)⟩

/-- Every closed curve is freely homotopic to a polygon. -/
theorem exists_polygon {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    ∃ l, l ≠ [] ∧ IsFreelyHomotopic γ (polygon l) := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun i : Chart => (Chart.isOpen_domain i).preimage hc)
    fun t _ => mem_iUnion.2 ⟨chartAt (γ t), mem_chartAt_domain (ha t)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNz : (0 : ℤ) < N := by exact_mod_cast hNpos
  have hper := apply_add_intCast hp
  have hchart : ∀ k : ℤ, ∃ i : Chart, ∀ t, (k : ℝ) ≤ N * t → N * t ≤ k + 1 → γ t ∈ i.domain := by
    intro k
    have h0 := Int.emod_nonneg k hNz.ne'
    have h1 : k % N + 1 ≤ N := Int.emod_lt_of_pos k hNz
    have hk : k = k % N + N * (k / N) := (Int.emod_add_mul_ediv k N).symm
    set r := k % (N : ℤ)
    set d := k / (N : ℤ)
    have h0' : (0 : ℝ) ≤ r := by exact_mod_cast h0
    have h1' : (r : ℝ) + 1 ≤ N := by exact_mod_cast h1
    obtain ⟨i, hi⟩ := hball ((r : ℝ) / N) ⟨by positivity, by rw [div_le_one hNpos]; linarith⟩
    refine ⟨i.translate (d • p), fun t ht1 ht2 => ?_⟩
    have hkr : (k : ℝ) = r + N * d := by exact_mod_cast hk
    have hmem : t - d ∈ Metric.ball ((r : ℝ) / N) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have e1 : (N : ℝ) * ((r : ℝ) / N) = r := by field_simp
      have e2 : (N : ℝ) * |t - d - r / N| ≤ 1 := by
        rw [← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos, abs_le, mul_sub, e1, mul_sub]
        constructor <;> linarith
      have e3 : (1 : ℝ) < δ * N := by
        rw [div_lt_iff₀ hδ] at hN
        linarith
      nlinarith [abs_nonneg (t - d - r / N)]
    have e : γ t = γ (t - d) + latticePoint (d • p) := by
      rw [latticePoint_zsmul, ← hper (t - d) d, sub_add_cancel]
    rw [e, Chart.mem_domain_translate]
    exact hi hmem
  choose I hI using hchart
  set S : ℤ → ℤ × ℤ := fun k => squareOf (γ ((k : ℝ) / N))
  have hS : ∀ k, S (k + N) = S k + p := fun k => by
    simp only [S]
    rw [← squareOf_add, ← hp]
    push_cast
    rw [add_div, div_self hNpos.ne']
  have hadj : ∀ k, centre (S k) ∈ (I k).hull ∧ centre (S (k + 1)) ∈ (I k).hull := by
    intro k
    have hk : (N : ℝ) * ((k : ℝ) / N) = k := by field_simp
    have hk' : (N : ℝ) * (((k + 1 : ℤ) : ℝ) / N) = k + 1 := by push_cast; field_simp
    exact ⟨centre_squareOf_mem_hull (hI k _ (by rw [hk]) (by rw [hk]; linarith)),
      centre_squareOf_mem_hull (hI k _ (by rw [hk']; linarith) (by rw [hk']))⟩
  choose s hs using fun k => exists_step_of_hull (hadj k).1 (hadj k).2
  let l : List (Option (Fin 2 × Bool)) := List.ofFn fun k : Fin N => s (k : ℕ)
  have hlen : l.length = N := List.length_ofFn
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact_mod_cast hNpos)
  have hcorner : S = fun j => S 0 + corner l j := by
    refine eq_of_succ_sub_eq (by simp) fun j => ?_
    rw [corner_succ hl j]
    have h0 := Int.emod_nonneg j hNz.ne'
    have hst : stepAt hl j = s (j % N) := by
      simp [stepAt, l, hlen, max_eq_left h0]
    rw [hst]
    have hr : S (j % N + 1) = S (j % N) + stepOf (s (j % N)) := hs _
    have hshift : ∀ (n : ℤ) (x : ℤ), S (x + n * N) = S x + n • p := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih => rw [add_mul, one_mul, ← add_assoc, hS, ih, add_smul, one_smul, add_assoc]
      | pred n ih =>
        have := hS (x + (-(n : ℤ) - 1) * N)
        rw [show x + (-(n : ℤ) - 1) * N + N = x + -(n : ℤ) * N by ring, ih] at this
        rw [sub_smul, one_smul, ← add_sub_assoc, this, add_sub_cancel_right]
    have hj : j = j % N + j / N * N := by rw [mul_comm, Int.emod_add_mul_ediv]
    nth_rw 1 2 [hj]
    rw [add_right_comm _ (j / (N : ℤ) * N) 1, hshift, hshift, hr]
    abel
  have htot : totalStep l = p := by
    have h1 := congrFun hcorner (N : ℤ)
    have h2 := hS 0
    rw [zero_add] at h2
    rw [h2, ← hlen, corner_length hl] at h1
    exact (add_left_cancel h1).symm
  refine ⟨l, hl, isFreelyHomotopic_trans (γ' := fun t => polygon l t + latticePoint (S 0)) ?_
    (isFreelyHomotopic_symm (isFreelyHomotopic_add (isClosedCurve_polygon hl) _))⟩
  refine isFreelyHomotopic_of_segment hc
    (isClosedCurve_add (isClosedCurve_polygon hl) _).1 hp (fun t => ?_) fun t u hu q => ?_
  · simp only [polygon_add_one hl, htot]
    abel
  · set n := ⌊(N : ℝ) * t⌋
    have hn := Int.floor_le ((N : ℝ) * t)
    have hn' := (Int.lt_floor_add_one ((N : ℝ) * t)).le
    refine Chart.ne_latticePoint_of_mem_hull (Chart.convex_hull (I n)
      (Chart.domain_subset_hull _ (hI n t hn hn')) ?_ (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel _ _)) q
    have e : polygon l t + latticePoint (S 0) = interp (fun j => centre (S j)) ((N : ℝ) * t) := by
      rw [hcorner]
      simp only [polygon, hlen, interp, add_comm (S 0), centre_add, add_sub_add_right_eq_sub,
        corner_zero, zero_add]
      abel
    rw [e]
    exact interp_mem_hull hn hn' (hadj n).1 (hadj n).2

/-- Every closed curve is freely homotopic to the polygon of a word. -/
theorem exists_wordPolygon {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    ∃ L, IsFreelyHomotopic γ (wordPolygon L) := by
  obtain ⟨l, hl, hγ⟩ := exists_polygon h
  exact ⟨_, isFreelyHomotopic_trans hγ (polygon_homotopic_wordPolygon hl)⟩

/-- **Free homotopy classes in the punctured torus**: two closed curves are freely homotopic
exactly when their holonomies agree. -/
theorem isFreelyHomotopic_iff_holonomy_eq {γ γ' : ℝ → ℝ × ℝ} (h : IsClosedCurve γ)
    (h' : IsClosedCurve γ') : IsFreelyHomotopic γ γ' ↔ holonomy γ = holonomy γ' := by
  refine ⟨holonomy_eq_of_isFreelyHomotopic, fun e => ?_⟩
  obtain ⟨L, hL⟩ := exists_wordPolygon h
  obtain ⟨L', hL'⟩ := exists_wordPolygon h'
  rw [holonomy_eq_of_isFreelyHomotopic hL, holonomy_eq_of_isFreelyHomotopic hL',
    holonomy_wordPolygon, holonomy_wordPolygon, ConjClasses.mk_eq_mk_iff_isConj] at e
  exact isFreelyHomotopic_trans hL
    (isFreelyHomotopic_trans (wordPolygon_of_isConj e) (isFreelyHomotopic_symm hL'))

/-- Every conjugacy class is the holonomy of a closed curve. -/
theorem exists_holonomy_eq (c : ConjClasses (FreeGroup (Fin 2))) :
    ∃ γ, IsClosedCurve γ ∧ holonomy γ = c := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  exact ⟨wordPolygon g.toWord, isClosedCurve_wordPolygon _, by
    rw [holonomy_wordPolygon, FreeGroup.mk_toWord]⟩

end BorderedFloer.PuncturedTorus
