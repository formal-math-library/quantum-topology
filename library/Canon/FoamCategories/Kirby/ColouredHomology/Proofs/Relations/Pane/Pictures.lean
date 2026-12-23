/-
The plane pictures drawn by the equations of a pane.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.BirthDeath
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Layer

/-!
# Pictures in a pane

Two pictures of depth `2` draw the zeros of `straightFn` and `capCupFn` on a pair: the straight
pair pinched to `u² = M + χ`, and the arcs of the death below the birth in the layer of the pane,
all other parallels straight.  The birth below the death is the two arcs of a circle and a picture
of the old parallels, which are in their new places between the levels `1/8` and `15/8`.

## Main definitions and results

* `FoamCat.KirbyColour.straightPairCurve`: its map is the identity.
* `FoamCat.KirbyColour.capCupCurve`: its map is the birth after the death.
* `FoamCat.KirbyColour.circleRestCurve`, `circleArcCurve`: the first has the map identity, and a
  diagram of both has the map of the death after the birth.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {j : ℕ} {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- **Graphs of depth `2` in one order on each component**, straight near the ends, are a
picture. -/
theorem isPlanar_graphs {f : Parallel m → ℝ → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hend : ∀ a v, v ≤ 1 / 16 ∨ 31 / 16 ≤ v → f a v = copyRadius a.2)
    (hsep : ∀ a b : Parallel m, a.1 = b.1 → ∀ v, f a v = f b v → a = b) :
    IsPlanar 2 m m (Sigma.fst (β := fun i => Fin (m i))) fun a => graphCurve 2 a.2 (f a) := by
  have st := isPlanar_straight (m := m) (d := 2) two_pos
  have hd : ∀ a u, (deriv (graphCurve 2 (a : Parallel m).2 (f a)) u).1 = 2 * parallelSign a.2 :=
    fun a u => by rw [deriv_graphCurve ((hf a).differentiable (by simp))]
  have he : ∀ a : Parallel m, ∀ u : ℝ, u = 0 ∨ u = 1 →
      graphCurve 2 a.2 (f a) u = straightCurve 2 a u := fun a u hu => by
    refine Prod.ext rfl (hend a _ ?_)
    rcases orient_end a.2 hu with e | e <;> norm_num [e]
  refine ⟨⟨fun a => contDiff_graphCurve (hf a), fun a u hu => st.mem_Icc a u hu,
    fun a u hu => st.mem_Ioo a u hu, fun a u _ e => ?_, fun a u hu => ?_, fun b => ?_,
    fun b => ?_⟩, fun a b u _ v _ hc e => ?_⟩
  · have := hd a u
    rw [e] at this
    rcases parallelSign_eq_one_or a.2 with s | s <;> norm_num [s] at this
  · have hs : 0 < parallelSign a.2 * (deriv (graphCurve 2 a.2 (f a)) u).1 := by
      rw [hd, mul_left_comm, parallelSign_mul_self]
      norm_num
    rcases orient_end a.2 hu with e | e
    · exact .inl ⟨a, rfl, by rw [he a u hu, straightCurve, e, mul_zero], hs⟩
    · exact .inr ⟨a, rfl, by rw [he a u hu, straightCurve, e, mul_one], hs⟩
  · exact ⟨b, orient b.2 0, orient_end _ (.inl rfl), rfl,
      by rw [he b _ (orient_end _ (.inl rfl)), straightCurve, orient_orient, mul_zero]⟩
  · exact ⟨b, orient b.2 1, orient_end _ (.inr rfl), rfl,
      by rw [he b _ (orient_end _ (.inr rfl)), straightCurve, orient_orient, mul_one]⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2
    obtain rfl := hsep a b hc _ e2
    exact ⟨rfl, by rw [← orient_orient a.2 u, mul_left_cancel₀ two_ne_zero e1, orient_orient]⟩

/-- **The map of such a picture is the identity.** -/
theorem map_graphs {f : Parallel m → ℝ → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hend : ∀ a v, v ≤ 1 / 16 ∨ 31 / 16 ≤ v → f a v = copyRadius a.2)
    (hsep : ∀ a b : Parallel m, a.1 = b.1 → ∀ v, f a v = f b v → a = b) :
    (isPlanar_graphs hf hend hsep).map A T two_pos = LinearMap.id := by
  rw [← map_straight (m := m) A T two_pos]
  refine (PlanarHomotopic.linear (isPlanar_straight two_pos).toIsPlanarPath
    (isPlanar_graphs hf hend hsep).toIsPlanarPath (η := 1 / 32) (by norm_num)
    (fun a u _ hu => Prod.ext rfl (hend a _ ?_).symm) fun a u _ s _ =>
      graphCurve_segment_ne_zero two_ne_zero (f := fun _ => copyRadius (a.2 : ℕ))
        (differentiable_const _) ((hf a).differentiable (by simp)) u s).map_eq A T
      (isPlanar_straight two_pos) (isPlanar_graphs hf hend hsep) two_pos
  rcases orient_outside a.2 hu with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The parallels after a birth as old ones and the pair. -/
def orderedPairEquiv (hj : j ≤ m i) : Parallel m ⊕ Bool ≃ Parallel (addPair m i) where
  toFun := Sum.elim (newParallel i j) (pairParallel hj)
  invFun := splitParallel hj
  left_inv := Sum.forall.2 ⟨splitParallel_new hj, splitParallel_pair hj⟩
  right_inv b := by
    rcases exists_old_or_pair hj b with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rw [splitParallel_new]; rfl
    · rw [splitParallel_pair]; rfl

theorem fst_comp_orderedPairEquiv (hj : j ≤ m i) :
    Sigma.fst ∘ orderedPairEquiv hj = twoPairComp (m := m) i i := by
  funext α
  rcases α with a | ⟨_ | _⟩ <;> rfl

/-! ### The straight pair -/

/-- The places of the pinched straight pair `u² = M + χ`, over the levels. -/
def straightPairPlace (j : ℕ) (t : Bool) (v : ℝ) : ℝ :=
  pairMiddle j + pairHalf j * ((if t then 1 else -1) *
    Real.sqrt (bentSquare (6 * (v - 1)) + heightCutoff (6 * (v - 1)))) / 6

/-- The straight picture of the pair `j` born, with the pair pinched in the middle. -/
def straightPairCurve (i : Fin n) (j : ℕ) : Parallel m ⊕ Bool → ℝ → ℝ × ℝ
  | .inl a => straightCurve 2 (newParallel i j a)
  | .inr t => graphCurve 2 (if t then j + 1 else j) (straightPairPlace j t)

theorem straightSquare_pos (v : ℝ) : 0 < bentSquare v + heightCutoff v := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [bentSquare_eq_sq (by norm_num), heightCutoff_eq_one (by norm_num)]
    norm_num
  · exact add_pos_of_pos_of_nonneg (bentSquare_pos h) (heightCutoff_mem v).1

theorem straightSquare_le (v : ℝ) : bentSquare v + heightCutoff v ≤ 36 := by
  rcases le_or_gt (v ^ 2) 12 with h | h
  · rw [bentSquare_eq_sq (by linarith)]
    linarith [(heightCutoff_mem v).2]
  · rw [heightCutoff_eq_zero h.le, add_zero]
    exact bentSquare_le v

theorem contDiff_straightPairPlace (j : ℕ) (t : Bool) :
    ContDiff ℝ ∞ (straightPairPlace j t) := by
  have h : ContDiff ℝ ∞ fun v : ℝ => 6 * (v - 1) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.add ((contDiff_const.mul (contDiff_const.mul
    (((contDiff_bentSquare.comp h).add (contDiff_heightCutoff.comp h)).sqrt
      fun v => (straightSquare_pos _).ne'))).div_const _)

/-- Near the levels `0` and `2` the pair is straight. -/
theorem straightPairPlace_eq (j : ℕ) (t : Bool) {v : ℝ} (hv : v ≤ 1 / 12 ∨ 23 / 12 ≤ v) :
    straightPairPlace j t v = copyRadius (if t then j + 1 else j) := by
  have h : 121 / 4 ≤ (6 * (v - 1)) ^ 2 := by rcases hv with hv | hv <;> nlinarith
  rw [straightPairPlace, bentSquare_eq h, heightCutoff_eq_zero (by linarith), add_zero,
    show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), pairMiddle, pairHalf]
  cases t <;> simp <;> ring

theorem straightPairPlace_mem (j : ℕ) (t : Bool) (v : ℝ) :
    straightPairPlace j t v ∈ Icc (copyRadius j) (copyRadius (j + 1)) := by
  have hp := pairHalf_pos j
  have h0 := Real.sqrt_nonneg (bentSquare (6 * (v - 1)) + heightCutoff (6 * (v - 1)))
  have h6 := (Real.sqrt_le_left (show (0 : ℝ) ≤ 6 by norm_num)).2
    ((straightSquare_le (6 * (v - 1))).trans_eq (by norm_num))
  unfold straightPairPlace pairMiddle pairHalf at *
  cases t <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> nlinarith

/-- **The straight pair is the curve `u² = M + χ`.** -/
theorem sq_eq_straightSquare_iff (j : ℕ) (v u : ℝ) :
    u ^ 2 = bentSquare v + heightCutoff v ↔
      ∃ t, u = pairPlace j (straightPairPlace j t (1 + v / 6)) := by
  conv_lhs => rw [← Real.sq_sqrt (straightSquare_pos v).le, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [straightPairPlace, show 6 * (1 + v / 6 - 1) = v by ring, pairPlace_middle_add,
    Bool.exists_bool, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  exact or_comm

theorem straightPairCurve_eq (hj : j ≤ m i) : straightPairCurve (m := m) i j =
    (fun b : Parallel (addPair m i) => graphCurve 2 b.2
      ((splitParallel hj b).elim (fun _ _ => copyRadius b.2) (straightPairPlace j))) ∘
      orderedPairEquiv hj := by
  funext α
  rcases α with a | t
  · simp only [comp_apply, orderedPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl, splitParallel_new]
    rfl
  · simp only [comp_apply, orderedPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr, splitParallel_pair]
    rfl

section straightPair

variable (hj : j ≤ m i)

include hj

theorem straightPair_graphs :
    let f : Parallel (addPair m i) → ℝ → ℝ := fun b =>
      (splitParallel hj b).elim (fun _ _ => copyRadius b.2) (straightPairPlace j)
    (∀ b, ContDiff ℝ ∞ (f b)) ∧
    (∀ b v, v ≤ 1 / 16 ∨ 31 / 16 ≤ v → f b v = copyRadius b.2) ∧
    ∀ a b : Parallel (addPair m i), a.1 = b.1 → ∀ v, f a v = f b v → a = b := by
  refine ⟨fun b => ?_, fun b v hv => ?_, fun a b hc v e => ?_⟩
  · rcases exists_old_or_pair hj b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [splitParallel_new, Sum.elim_inl]
      exact contDiff_const
    · simp only [splitParallel_pair, Sum.elim_inr]
      exact contDiff_straightPairPlace j t
  · rcases exists_old_or_pair hj b with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp only [splitParallel_new, Sum.elim_inl]
    · simp only [splitParallel_pair, Sum.elim_inr]
      exact straightPairPlace_eq j t (hv.imp (fun h => by linarith) fun h => by linarith)
  · rcases exists_old_or_pair hj a with ⟨x, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases exists_old_or_pair hj b with ⟨y, rfl⟩ | ⟨t, rfl⟩ <;>
      simp only [splitParallel_new, splitParallel_pair, Sum.elim_inl, Sum.elim_inr] at e
    · exact parallel_ext hc (Lasagna.Strand.copyRadius_injective e)
    · exact absurd (e ▸ straightPairPlace_mem j t v)
        (copyRadius_newNumber_notMem (a := x) j hc)
    · exact absurd (e ▸ straightPairPlace_mem j s v)
        (copyRadius_newNumber_notMem (a := y) j hc.symm)
    · have := pairHalf_pos j
      have h := Real.sqrt_pos.2 (straightSquare_pos (6 * (v - 1)))
      cases s <;> cases t <;> first
        | rfl
        | (simp only [straightPairPlace, Bool.false_eq_true, if_false, if_true] at e; nlinarith)

/-- **The pinched straight pair is a picture.** -/
theorem isPlanar_straightPair : IsPlanar 2 (addPair m i) (addPair m i)
    (twoPairComp (m := m) i i) (straightPairCurve i j) := by
  obtain ⟨h1, h2, h3⟩ := straightPair_graphs hj
  rw [straightPairCurve_eq hj, ← fst_comp_orderedPairEquiv hj]
  exact (isPlanar_graphs h1 h2 h3).reindex (orderedPairEquiv hj)

/-- **Its map is the identity.** -/
theorem map_straightPair :
    (isPlanar_straightPair hj).map A T two_pos = LinearMap.id := by
  obtain ⟨h1, h2, h3⟩ := straightPair_graphs hj
  rw [← map_graphs A T h1 h2 h3, ← (isPlanar_graphs h1 h2 h3).map_reindex A T (orderedPairEquiv hj)]
  exact ((isPlanar_graphs h1 h2 h3).reindex (orderedPairEquiv hj)).map_congr A T _ two_pos
    (by rw [straightPairCurve_eq hj, fst_comp_orderedPairEquiv hj])

end straightPair

/-! ### The death below the birth -/

/-- The arcs of the death below the birth in the layer of the pane, the other parallels
straight. -/
def capCupCurve (i : Fin n) (j : ℕ) : Parallel m ⊕ Bool → ℝ → ℝ × ℝ
  | .inl a => straightCurve 2 (newParallel i j a)
  | .inr false => riseCurve j (fun w => 1 + paneArcLevel w) (paneArcPlace j)
  | .inr true => flipCurve 2 (riseCurve j (fun w => 1 + paneArcLevel w) (paneArcPlace j))

/-- Equal depths give equal maps. -/
theorem IsPlanar.map_depth {κ : Type} [Finite κ] {m m' : Fin n → ℕ} {comp : κ → Fin n}
    {c : κ → ℝ → ℝ × ℝ} {d d' : ℝ} (h : IsPlanar d m m' comp c) (h' : IsPlanar d' m m' comp c)
    (e : d = d') (hd : 0 < d) (hd' : 0 < d') : h'.map A T hd' = h.map A T hd := by
  subst e
  rfl

section capCup

variable (hj : j ≤ m i)

include hj

theorem isPlanar_deathBirth : IsPlanar 2 (addPair m i) (addPair m i) (twoPairComp (m := m) i i)
    (deathBirthCurve j j (panePath i j) paneArcLevel (paneArcPlace j) (panePath i j)
      paneArcLevel (paneArcPlace j)) := by
  have h := isLayer_pane (m := m) hj
  have := (h.isStacked_death_birth h).isPlanar h.isPlanar_flip h.isPlanar one_pos one_pos
  norm_num at this
  exact this

/-- With straight parallels the stack is unchanged near the ends. -/
theorem deathBirthCurve_eq_capCup (α : Parallel m ⊕ Bool) {u : ℝ}
    (hu : u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32)) :
    deathBirthCurve j j (panePath i j) paneArcLevel (paneArcPlace j) (panePath i j)
      paneArcLevel (paneArcPlace j) α u = capCupCurve i j α u := by
  have h := isLayer_pane (m := m) hj
  rcases α with x | ⟨_ | _⟩
  · simp only [deathBirthCurve, capCupCurve, graphCurve, straightCurve, newParallel,
      orient_congr (parallelSign_newNumber i j x)]
    refine Prod.ext rfl ?_
    rcases orient_outside x.2 hu with ho | ho
    · rw [gluePath_of_le (k := (x.2 : ℕ)) (h.path_early x) (by linarith), revPath]
      exact panePath_of_ge i j x (by linarith)
    · rw [gluePath_of_ge (k := (x.2 : ℕ)) (p := revPath (panePath i j x))
        (fun v hv => h.path_early x (1 - v) (by linarith)) (by linarith)]
      exact panePath_of_ge i j x (by linarith)
  all_goals rfl

/-- **The death below the birth with straight parallels is a picture.** -/
theorem isPlanar_capCup : IsPlanar 2 (addPair m i) (addPair m i) (twoPairComp (m := m) i i)
    (capCupCurve i j) := by
  have h0 := isPlanar_deathBirth hj
  have st := isPlanar_straight (m := addPair m i) (d := 2) two_pos
  have hend : ∀ α : Parallel m ⊕ Bool, ∀ u : ℝ, u = 0 ∨ u = 1 →
      deathBirthCurve j j (panePath i j) paneArcLevel (paneArcPlace j) (panePath i j)
        paneArcLevel (paneArcPlace j) α u = capCupCurve i j α u := fun α u hu =>
    deathBirthCurve_eq_capCup hj α (by rcases hu with rfl | rfl <;> norm_num)
  have hplace : ∀ (t : Bool) (u : ℝ),
      (capCupCurve (m := m) i j (.inr t) u).2 ∈ Icc (copyRadius j) (copyRadius (j + 1)) :=
    fun t u => by cases t <;> exact (isLayer_pane (m := m) hj).place_mem _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩, ?_⟩
  · rintro (x | ⟨_ | _⟩)
    exacts [st.contDiff _, h0.contDiff (.inr false), h0.contDiff (.inr true)]
  · rintro (x | ⟨_ | _⟩)
    exacts [st.mem_Icc _, h0.mem_Icc (.inr false), h0.mem_Icc (.inr true)]
  · rintro (x | ⟨_ | _⟩)
    exacts [st.mem_Ioo _, h0.mem_Ioo (.inr false), h0.mem_Ioo (.inr true)]
  · rintro (x | ⟨_ | _⟩)
    exacts [st.deriv_ne_zero _, h0.deriv_ne_zero (.inr false), h0.deriv_ne_zero (.inr true)]
  · rintro (x | ⟨_ | _⟩)
    exacts [st.exists_end (newParallel i j x), h0.exists_end (.inr false),
      h0.exists_end (.inr true)]
  · obtain ⟨α, u, hu, ha, e⟩ := h0.exists_inner a
    exact ⟨α, u, hu, ha, (hend α u hu).symm.trans e⟩
  · obtain ⟨α, u, hu, ha, e⟩ := h0.exists_outer a
    exact ⟨α, u, hu, ha, (hend α u hu).symm.trans e⟩
  · rintro (x | s) (y | t) u hu v hv hc e
    · obtain ⟨hxy, huv⟩ :=
        st.injective (newParallel i j x) (newParallel i j y) u hu v hv hc e
      exact ⟨congrArg Sum.inl (injective_newParallel hxy), huv⟩
    · refine absurd ?_ (copyRadius_newNumber_notMem (a := x) j
        (hc.trans (by cases t <;> rfl)))
      have h2 := hplace t v
      rwa [← e] at h2
    · refine absurd ?_ (copyRadius_newNumber_notMem (a := y) j
        (hc.symm.trans (by cases s <;> rfl)))
      have h2 := hplace s u
      rwa [e] at h2
    · cases s <;> cases t
      exacts [h0.injective (.inr false) (.inr false) u hu v hv hc e,
        h0.injective (.inr false) (.inr true) u hu v hv hc e,
        h0.injective (.inr true) (.inr false) u hu v hv hc e,
        h0.injective (.inr true) (.inr true) u hu v hv hc e]

/-- **Its map is the birth after the death.** -/
theorem map_capCup : (isPlanar_capCup hj).map A T two_pos =
    birthMap A T hj rfl ∘ₗ deathMap A T hj rfl := by
  have h := isLayer_pane (m := m) hj
  have h0 := isPlanar_deathBirth (m := m) hj
  have h1 : h.isPlanar.map A T one_pos = birthMap A T hj rfl := h.map_eq_birthMap A T rfl
  have h2 : h.isPlanar_flip.map A T one_pos = deathMap A T hj rfl :=
    h.map_flip_eq_deathMap A T rfl
  rw [← h1, ← h2, ← (h.isStacked_death_birth h).map_eq h.isPlanar_flip h.isPlanar A T one_pos
    one_pos, ← IsPlanar.map_depth A T
      ((h.isStacked_death_birth h).isPlanar h.isPlanar_flip h.isPlanar one_pos one_pos) h0
      one_add_one_eq_two _ two_pos]
  refine (PlanarHomotopic.linear h0.toIsPlanarPath (isPlanar_capCup hj).toIsPlanarPath
    (η := 1 / 32) (by norm_num) (fun α u _ hu => deathBirthCurve_eq_capCup hj α hu) ?_).map_eq
      A T h0 (isPlanar_capCup hj) two_pos
  rintro (x | ⟨_ | _⟩) u hu s -
  · rw [show capCupCurve i j (.inl x) =
      graphCurve 2 x.2 (fun _ => copyRadius (newNumber i j x)) by
        funext v
        simp [capCupCurve, straightCurve, graphCurve, newParallel,
          orient_congr (parallelSign_newNumber i j x)]]
    exact graphCurve_segment_ne_zero two_ne_zero ((contDiff_gluePath
      (contDiff_revPath (h.contDiff_path x)) (h.contDiff_path x)).differentiable (by simp))
      (differentiable_const _) u s
  · simpa [capCupCurve, deathBirthCurve, ← add_smul] using h0.deriv_ne_zero (.inr false) u hu
  · simpa [capCupCurve, deathBirthCurve, ← add_smul] using h0.deriv_ne_zero (.inr true) u hu

end capCup

/-! ### The birth below the death -/

/-- The old parallels through a birth and a death. -/
def circleRestCurve (i : Fin n) (j : ℕ) (a : Parallel m) : ℝ → ℝ × ℝ :=
  graphCurve 2 a.2 (gluePath (newNumber i j a) (panePath i j a) (revPath (panePath i j a)))

/-- The two arcs of the circle of a birth and a death. -/
def circleArcCurve (j : ℕ) : Bool → ℝ → ℝ × ℝ
  | false => riseCurve j paneArcLevel (paneArcPlace j)
  | true => flipCurve 2 (riseCurve j paneArcLevel (paneArcPlace j))

section circle

variable (hj : j ≤ m i)

include hj

/-- Through a birth and a death a path is that of the birth, turned back at the level `1`. -/
theorem circleRest_path (a : Parallel m) (v : ℝ) :
    gluePath (newNumber i j a) (panePath i j a) (revPath (panePath i j a)) v =
      panePath i j a (min v (2 - v)) := by
  have h := isLayer_pane (m := m) hj
  rcases le_total v 1 with hv | hv
  · rw [gluePath_of_le (q := revPath (panePath i j a))
      (fun w hw => h.path_late a (1 - w) (by linarith)) (by linarith), min_eq_left (by linarith)]
  · rw [gluePath_of_ge (h.path_late a) (by linarith), revPath, min_eq_right (by linarith)]
    ring_nf

/-- Between the levels `1/8` and `15/8` the old parallels are in their new places. -/
theorem circleRest_path_eq (a : Parallel m) {v : ℝ} (hv : v ∈ Icc (1 / 8 : ℝ) (15 / 8)) :
    gluePath (newNumber i j a) (panePath i j a) (revPath (panePath i j a)) v =
      copyRadius (newNumber i j a) := by
  rw [circleRest_path hj]
  exact panePath_of_ge i j a (le_min hv.1 (by linarith [hv.2]))

theorem circleRest_graphs :
    let f : Parallel m → ℝ → ℝ := fun a =>
      gluePath (newNumber i j a) (panePath i j a) (revPath (panePath i j a))
    (∀ a, ContDiff ℝ ∞ (f a)) ∧
    (∀ a v, v ≤ 1 / 16 ∨ 31 / 16 ≤ v → f a v = copyRadius a.2) ∧
    ∀ a b : Parallel m, a.1 = b.1 → ∀ v, f a v = f b v → a = b := by
  have h := isLayer_pane (m := m) hj
  refine ⟨fun a => contDiff_gluePath (h.contDiff_path a) (contDiff_revPath (h.contDiff_path a)),
    fun a v hv => ?_, fun a b hc v e => ?_⟩
  · refine (circleRest_path hj a v).trans (h.path_early a _ ?_)
    rcases hv with hv | hv
    · exact (min_le_left _ _).trans hv
    · exact (min_le_right _ _).trans (by linarith)
  · replace e := (circleRest_path hj a v).symm.trans (e.trans (circleRest_path hj b v))
    rcases lt_trichotomy (a.2 : ℕ) b.2 with h' | h' | h'
    · exact absurd e (h.path_lt a b hc h' _).ne
    · exact parallel_ext hc h'
    · exact absurd e.symm (h.path_lt b a hc.symm h' _).ne

/-- **The old parallels are a picture.** -/
theorem isPlanar_circleRest :
    IsPlanar 2 m m (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j) := by
  obtain ⟨h1, h2, h3⟩ := circleRest_graphs hj
  exact isPlanar_graphs h1 h2 h3

/-- **Their map is the identity.** -/
theorem map_circleRest : (isPlanar_circleRest hj).map A T two_pos = LinearMap.id := by
  obtain ⟨h1, h2, h3⟩ := circleRest_graphs hj
  exact map_graphs A T h1 h2 h3

end circle

variable {κ : Type} {comp : κ → Fin n}

/-- A shape scaled into a deeper shell. -/
theorem scale_planarShape {d₁ d₂ : ℝ} {P : κ → ℝ → ℝ × ℝ} (hP : ∀ α, Differentiable ℝ (P α)) :
    Lasagna.Shape.scale (levelRadius d₂ 0) (planarShape d₁ comp P) =
      planarShape (d₁ + d₂) comp P := by
  have key : ∀ α v (a : ℝ),
      ((levelRadius d₂ 0 * (stripCurve (radialCurve d₁ (P α)) 0 v).1,
          (stripCurve (radialCurve d₁ (P α)) 0 v).2) =
        stripCurve (radialCurve (d₁ + d₂) (P α)) 0 v) ∧
      (levelRadius d₂ 0 * (a • deriv (stripCurve (radialCurve d₁ (P α)) 0) v).1,
          (a • deriv (stripCurve (radialCurve d₁ (P α)) 0) v).2) =
        a • deriv (stripCurve (radialCurve (d₁ + d₂) (P α)) 0) v := fun α v a => by
    refine ⟨?_, ?_⟩
    · simp [stripCurve, radialCurve, (IsStacked.levelRadius_add d₁ d₂ _).1]
    · rw [IsStacked.deriv_strip (hP α), IsStacked.deriv_strip (hP α),
        (IsStacked.levelRadius_add d₁ d₂ _).1]
      ext <;> simp; ring
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, Lasagna.Shape.scale, mem_image,
    mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨α, v, hv, a, ha, rfl⟩, rfl⟩
    exact ⟨α, v, hv, a, ha, by simp only [key α v a]⟩
  · rintro ⟨α, v, hv, a, ha, rfl⟩
    exact ⟨_, ⟨α, v, hv, a, ha, rfl⟩, by simp only [key α v a]⟩

/-- A shape moved up into a deeper shell. -/
theorem planarShape_moveUp {d₁ d₂ : ℝ} (P : κ → ℝ → ℝ × ℝ) :
    planarShape d₂ comp P =
      planarShape (d₁ + d₂) comp fun α v => (d₁ + (P α v).1, (P α v).2) := by
  refine congrArg (Lasagna.Shape.ofCurves comp) (funext fun α => funext fun v => ?_)
  simp [stripCurve, radialCurve, (IsStacked.levelRadius_add d₁ d₂ _).2]

/-- Curves cut into two pieces each have the shape of the pieces. -/
theorem planarShape_eq_union {d : ℝ} {c P Q : κ → ℝ → ℝ × ℝ} (hc : ∀ α, Differentiable ℝ (c α))
    (hP : ∀ α, Differentiable ℝ (P α)) (hQ : ∀ α, Differentiable ℝ (Q α)) {φ ψ : κ → ℝ → ℝ}
    (hφ : ∀ α, Differentiable ℝ (φ α)) (hψ : ∀ α, Differentiable ℝ (ψ α))
    (hφ' : ∀ α v, 0 < deriv (φ α) v) (hψ' : ∀ α v, 0 < deriv (ψ α) v)
    (hφm : ∀ α, ∀ v ∈ Icc (0 : ℝ) 1, φ α v ∈ Icc (0 : ℝ) 1)
    (hψm : ∀ α, ∀ v ∈ Icc (0 : ℝ) 1, ψ α v ∈ Icc (0 : ℝ) 1)
    (eP : ∀ α, EqOn (fun v => c α (φ α v)) (P α) (Icc 0 1))
    (eQ : ∀ α, EqOn (fun v => c α (ψ α v)) (Q α) (Icc 0 1))
    (hcov : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (∃ v ∈ Icc (0 : ℝ) 1, φ α v = u) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, ψ α v = u) :
    planarShape d comp c = planarShape d comp P ∪ planarShape d comp Q := by
  have key : ∀ {φ : ℝ → ℝ} {e f : ℝ → ℝ × ℝ}, Differentiable ℝ e → Differentiable ℝ f →
      Differentiable ℝ φ → EqOn (fun v => e (φ v)) f (Icc 0 1) → ∀ v ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      stripCurve (radialCurve d f) 0 v = stripCurve (radialCurve d e) 0 (φ v) ∧
      a • deriv (stripCurve (radialCurve d f) 0) v =
        (a * deriv φ v) • deriv (stripCurve (radialCurve d e) 0) (φ v) := by
    intro φ e f he hf hφ h v hv a
    refine ⟨?_, ?_⟩
    · simp [stripCurve, radialCurve, ← h hv]
    · rw [IsStacked.deriv_strip hf, IsStacked.deriv_strip he,
        ← deriv_eq_of_eqOn_unit (he.comp hφ) hf h hv, ← h hv,
        ((he _).hasDerivAt.scomp v (hφ v).hasDerivAt).deriv]
      ext <;> simp <;> ring
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨α, u, hu, a, ha, rfl⟩
    rcases hcov α u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · obtain ⟨e1, e2⟩ := key (hc α) (hP α) (hφ α) (eP α) v hv (a / deriv (φ α) v)
      rw [div_mul_cancel₀ a (hφ' α v).ne'] at e2
      exact .inl ⟨α, v, hv, _, div_pos ha (hφ' α v), by rw [e1, e2]⟩
    · obtain ⟨e1, e2⟩ := key (hc α) (hQ α) (hψ α) (eQ α) v hv (a / deriv (ψ α) v)
      rw [div_mul_cancel₀ a (hψ' α v).ne'] at e2
      exact .inr ⟨α, v, hv, _, div_pos ha (hψ' α v), by rw [e1, e2]⟩
  · rintro (⟨α, v, hv, a, ha, rfl⟩ | ⟨α, v, hv, a, ha, rfl⟩)
    · obtain ⟨e1, e2⟩ := key (hc α) (hP α) (hφ α) (eP α) v hv a
      exact ⟨α, _, hφm α v hv, _, mul_pos ha (hφ' α v), by rw [e1, e2]⟩
    · obtain ⟨e1, e2⟩ := key (hc α) (hQ α) (hψ α) (eQ α) v hv a
      exact ⟨α, _, hψm α v hv, _, mul_pos ha (hψ' α v), by rw [e1, e2]⟩

/-- **The shape of the death above the birth**: the old parallels and the circle. -/
theorem planarShape_circle (hj : j ≤ m i) :
    planarShape 1 (layerComp i) (fun α => flipCurve 1
        (layerCurve j (panePath (m := m) i j) paneArcLevel (paneArcPlace j) α)) ∪
      Lasagna.Shape.scale (levelRadius 1 0) (planarShape 1 (layerComp i)
        (layerCurve j (panePath (m := m) i j) paneArcLevel (paneArcPlace j))) =
      planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j) ∪
        planarShape 2 (fun _ : Bool => i) (circleArcCurve j) := by
  have h := isLayer_pane (m := m) hj
  set P := layerCurve j (panePath (m := m) i j) paneArcLevel (paneArcPlace j) with hPdef
  have hP : ∀ α, Differentiable ℝ (P α) := fun α =>
    (h.isPlanar.contDiff α).differentiable (by simp)
  have hQ : ∀ α, Differentiable ℝ (flipCurve 2 (P α)) := fun α =>
    (contDiff_flipCurve (h.isPlanar.contDiff α)).differentiable (by simp)
  rw [scale_planarShape hP, planarShape_moveUp (d₁ := 1) (d₂ := 1) fun α => flipCurve 1 (P α),
    one_add_one_eq_two,
    show (fun α v => (1 + (flipCurve 1 (P α) v).1, (flipCurve 1 (P α) v).2)) =
      fun α => flipCurve 2 (P α) by funext α v; simp [flipCurve]; ring]
  have hhalf : ∀ q : ℕ, 0 < parallelSign q * ((1 / 2 : ℝ) * parallelSign q) := fun q => by
    rw [mul_left_comm, parallelSign_mul_self]; norm_num
  have hrest : planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j) =
      planarShape 2 Sigma.fst (fun a => P (some a)) ∪
        planarShape 2 Sigma.fst fun a => flipCurve 2 (P (some a)) := by
    refine planarShape_eq_union
      (fun a => ((isPlanar_circleRest hj).contDiff a).differentiable (by simp))
      (fun a => hP _) (fun a => hQ _)
      (φ := fun a => orientMap a.2 a.2 0 (1 / 2)) (ψ := fun a => orientMap a.2 a.2 (1 / 2) (1 / 2))
      (fun a v => (hasDerivAt_orientMap ..).differentiableAt)
      (fun a v => (hasDerivAt_orientMap ..).differentiableAt)
      (fun a v => deriv_orientMap_pos (hhalf _) v) (fun a v => deriv_orientMap_pos (hhalf _) v)
      (fun a v hv => orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv)
      (fun a v hv => orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv)
      (fun a v hv => ?_) (fun a v hv => ?_) fun a u hu => ?_
    · simp only [circleRestCurve, graphCurve, hPdef, layerCurve, orient_orientMap, zero_add]
      rw [show 2 * (1 / 2 * orient a.2 v) = orient a.2 v by ring, circleRest_path hj,
        min_eq_left (by linarith [(orient_mem a.2 hv).2])]
    · simp only [circleRestCurve, graphCurve, hPdef, layerCurve, flipCurve, orient_orientMap,
        orient_one_sub]
      rw [show 2 * (1 / 2 + 1 / 2 * orient a.2 v) = 1 + orient a.2 v by ring, circleRest_path hj,
        min_eq_right (by linarith [(orient_mem a.2 hv).1])]
      exact Prod.ext (by simp only; ring) (by simp only; ring_nf)
    · obtain ⟨h0, h1⟩ := orient_mem a.2 hu
      rcases le_or_gt (orient a.2 u) (1 / 2) with ho | ho
      · refine .inl ⟨orient a.2 (2 * orient a.2 u), orient_mem _ ⟨by linarith, by linarith⟩, ?_⟩
        simp only [orientMap, orient_orient]
        rw [show (0 : ℝ) + 1 / 2 * (2 * orient a.2 u) = orient a.2 u by ring, orient_orient]
      · refine .inr ⟨orient a.2 (2 * orient a.2 u - 1), orient_mem _ ⟨by linarith, by linarith⟩,
          ?_⟩
        simp only [orientMap, orient_orient]
        rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * orient a.2 u - 1) = orient a.2 u by ring,
          orient_orient]
  rw [hrest]
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, mem_union, mem_ofPred_eq,
    Option.exists, Bool.exists_bool]
  constructor
  · rintro ((h' | h') | (h' | h'))
    exacts [.inr (.inr h'), .inl (.inr h'), .inr (.inl h'), .inl (.inl h')]
  · rintro ((h' | h') | (h' | h'))
    exacts [.inr (.inr h'), .inl (.inr h'), .inr (.inl h'), .inl (.inl h')]

/-- **A diagram of the old parallels and the circle has the map of the death after the birth.** -/
theorem totalMap_circle (hj : j ≤ m i)
    (D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m))
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hD : D.surface.HasShape T.toSphere
      (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j) ∪
        planarShape 2 (fun _ : Bool => i) (circleArcCurve j))) :
    A.totalMap D = deathMap A T hj rfl ∘ₗ birthMap A T hj rfl := by
  have h := isLayer_pane (m := m) hj
  obtain ⟨hb₁, hD₁⟩ := (h.isPlanar.exists_diagram T one_pos).choose_spec
  obtain ⟨hb₂, hD₂⟩ := (h.isPlanar_flip.exists_diagram T one_pos).choose_spec
  have h1 : h.isPlanar.map A T one_pos = birthMap A T hj rfl := h.map_eq_birthMap A T rfl
  have h2 : h.isPlanar_flip.map A T one_pos = deathMap A T hj rfl :=
    h.map_flip_eq_deathMap A T rfl
  rw [← h1, ← h2]
  refine A.totalMap_comp _ _ D hb₁ hb₂ (fun x => ?_) hD₁ hD₂ hD (planarShape_circle hj).symm
  have e := (IsStacked.levelRadius_add 1 1 0).1
  rw [one_add_one_eq_two] at e
  rw [hb, e]

end FoamCat.KirbyColour

end
