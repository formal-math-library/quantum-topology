import Canon.Lemmas.CobordismGeneral.Rotation.Kink
import Canon.Lemmas.CobordismGeneral.Rotation.Levels
import Canon.Lemmas.CobordismGeneral.Rotation.StraightArc

/-!
# The kink is isotopic to a straight arc

Between the two outer intervals the kink moves to an arc of the small constant slope `1/16` with
the same angle along it: the heights in between turn only where they are at most `1/4` in absolute
value, away from the intervals.  Over either interval the moving arc is straight, with the
increasing extension of the height of the kink at the start.

## Main definitions

* `CobordismGeneral.Rotation.straightStrand`: the straight arc at the end of the isotopy.
* `CobordismGeneral.Rotation.straightenTuple n`: the isotopy, an edge of 1-morphisms.

## Main results

* `CobordismGeneral.Rotation.straightenTuple_start`, `straightenTuple_end`: its two vertices.
* `CobordismGeneral.Rotation.straightenTuple_low`, `straightenTuple_high`: its two ends.
-/

open HigherBord Filter

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n : ℕ}

/-- The height of the straightened kink. -/
def straightHeight (a : ℝ) : ℝ := (a - Real.pi) / 16

/-- The straightened kink has slope `1/16`. -/
theorem hasDerivAt_straightHeight (a : ℝ) : HasDerivAt straightHeight (1 / 16) a :=
  ((hasDerivAt_id a).sub_const Real.pi).div_const 16

/-- The straightened kink as a straight arc. -/
def straightStrand : StraightArc 2 where
  pos := arcPos 0
  height := straightHeight
  angle := kinkAngle
  contDiff_pos := (contDiff_arcPos 0)
  contDiff_height := (contDiff_id.sub contDiff_const).div_const 16
  deriv_height_pos a := by rw [(hasDerivAt_straightHeight a).deriv]; norm_num
  tendsto_atTop :=
    (tendsto_atTop_add_const_right _ (-Real.pi) tendsto_id).atTop_div_const (by norm_num)
  tendsto_atBot :=
    (tendsto_atBot_add_const_right _ (-Real.pi) tendsto_id).atBot_div_const (by norm_num)

/-- The intervals of the isotopy: those of the circle at every time. -/
def straightenIntervals (n : ℕ) : ∀ i : Fin (n + 2), IntSimplex (circleLevel n i) 1 :=
  fun i => (circleIntervals n i).spatial fun _ => 0

/-- A point of the box has its first coordinate between `-1` and `1`. -/
theorem lt_of_mem_straightenBox {c : ℝ} {s : ExtSimplex 1}
    (h : ∃ t, t 0 = c ∧ (t, s) ∈ boxFamily (straightenIntervals n)) : -1 < c ∧ c < 1 := by
  obtain ⟨t, rfl, ht⟩ := h
  have h0 := ht 0
  change (sideIntervals.a 0 (ExtSimplex.map (fun _ => 0) s) < t 0 ∧
    t 0 < sideIntervals.b (Fin.last 1) (ExtSimplex.map (fun _ => 0) s)) at h0
  simpa [sideIntervals, IntSimplex.constPair] using h0

/-- The mixture of the heights is small only at bounded parameters. -/
theorem abs_le_of_straightenHeight {a : ℝ} {s : ExtSimplex 1}
    (h₀ : -1 < mix s.1 ![kinkHeight a, straightHeight a])
    (h₁ : mix s.1 ![kinkHeight a, straightHeight a] < 1) : |a| ≤ 30 := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_le_four
  refine abs_le.2 ⟨?_, ?_⟩
  · by_contra! h
    obtain ⟨i, hi⟩ := exists_le_of_le_mix s h₀.le
    have h2 := kinkHeight_le (a := a) (by linarith)
    fin_cases i <;> simp [straightHeight] at hi <;> linarith
  · by_contra! h
    obtain ⟨i, hi⟩ := exists_le_of_mix_le s h₁.le
    have h2 := le_kinkHeight (a := a) (by linarith)
    fin_cases i <;> simp [straightHeight] at hi <;> linarith

/-- The slope of the moving height. -/
theorem hasDerivAt_straightenHeight (a : ℝ) (x : Fin 2 → ℝ) :
    HasDerivAt (fun b => mix x ![kinkHeight b, straightHeight b])
      (mix x ![deriv kinkHeight a, 1 / 16]) a := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
  fin_cases i
  · exact (contDiff_kinkHeight.differentiable (by simp) a).hasDerivAt
  · exact hasDerivAt_straightHeight a

/-- The moving height is at most `1/4` in absolute value where it turns. -/
theorem abs_le_of_deriv_straightenHeight {a : ℝ} {s : ExtSimplex 1}
    (h : deriv (fun b => mix s.1 ![kinkHeight b, straightHeight b]) a = 0) :
    |mix s.1 ![kinkHeight a, straightHeight a]| ≤ 1 / 4 := by
  rw [(hasDerivAt_straightenHeight a s.1).deriv] at h
  have hd : deriv kinkHeight a ≤ 0 := le_of_not_gt fun h' =>
    absurd h (mix_pos s fun i => by fin_cases i <;> simp [h']).ne'
  have hl : Real.pi / 2 ≤ a := le_of_not_gt fun h' =>
    absurd (deriv_kinkHeight_pos_left h') hd.not_gt
  have hr : a ≤ 3 * Real.pi / 2 := le_of_not_gt fun h' =>
    absurd (deriv_kinkHeight_pos_right h') hd.not_gt
  have hπ := Real.pi_pos
  have hπ' := Real.pi_le_four
  refine abs_mix_le s fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, kinkHeight]
    rw [kinkMix_of_mem (by linarith) (by linarith), abs_div, abs_of_pos (zero_lt_four' ℝ)]
    gcongr
    exact Real.abs_sin_le_one a
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, straightHeight]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The kink moving to the straight arc. -/
def straighten (n : ℕ) : ArcFamily (straightenIntervals n) 2 where
  window := Set.univ
  pos p := arcPos 0 p.1
  height p := mix p.2 ![kinkHeight p.1, straightHeight p.1]
  angle := kinkAngle.comp ⟨Prod.fst, continuous_fst⟩
  isOpen_window := isOpen_univ
  contDiff_pos := (contDiff_arcPos 0).comp contDiff_fst
  contDiff_height := contDiff_mix
    (c := fun (p : ℝ × (Fin 2 → ℝ)) i => ![kinkHeight p.1, straightHeight p.1] i)
    contDiff_snd fun i => by
    fin_cases i
    · exact contDiff_kinkHeight.comp contDiff_fst
    · exact (contDiff_fst.sub contDiff_const).div_const 16
  bounded_pos := ⟨30, fun a _ s hs i => by
    obtain ⟨h0, h1⟩ := lt_of_mem_straightenBox hs
    have := abs_le_of_straightenHeight h0 h1
    fin_cases i <;> simp [arcPos]
    linarith⟩
  bounded_parameter _ := ⟨30, fun a _ s _ hs => by
    obtain ⟨h0, h1⟩ := lt_of_mem_straightenBox hs
    exact abs_le_of_straightenHeight h0 h1⟩
  mem_window a _ _ _ := Set.mem_univ a
  injOn _ _ _ _ _ hp _ := by simpa [arcPos] using congrFun hp 1
  immersion a _ s h0 := by
    have h1 : HasDerivAt (fun b => arcPos 0 b) (![0, 1] : Fin 2 → ℝ) a := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [arcPos] using hasDerivAt_const a (0 : ℝ)
      · simpa [arcPos] using hasDerivAt_id' a
    have h2 := congrFun ((h1.deriv.symm.trans (congrArg Prod.fst h0))) 1
    simp at h2
  cut j a _ s h1 h2 hd := by
    have h := abs_le.1 (abs_le_of_deriv_straightenHeight hd)
    have key : ∀ (j : Fin 2) (S : ExtSimplex 0),
        sideIntervals.a j S ≤ mix s.1 ![kinkHeight a, straightHeight a] →
          mix s.1 ![kinkHeight a, straightHeight a] ≤ sideIntervals.b j S → False :=
      fun j S => by
      fin_cases j <;> simp [sideIntervals, IntSimplex.constPair] <;> intros <;>
        linarith [h.1, h.2]
    exact key j (ExtSimplex.map (fun _ => 0) s) h1 h2

/-- The isotopy as an edge of 1-morphisms. -/
def straightenTuple (n : ℕ) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 (circleLevel n) 1 :=
  ArcFamily.tuple (fun _ : Fin 1 => straighten n) (ArcFamily.areDisjoint_of_subsingleton _)

/-- A vertex of the intervals of the isotopy. -/
theorem straightenIntervals_vertex (j : Fin 2) :
    (fun i => (straightenIntervals n i).spatial fun _ : Fin 1 => j) = circleIntervals n := by
  funext i
  refine IntSimplex.ext ?_ ?_ <;> funext k s <;>
    simp only [straightenIntervals, IntSimplex.spatial_a, IntSimplex.spatial_b] <;>
    exact congrArg _ (Subsingleton.elim _ _)

/-- A vertex of a mixture. -/
theorem mix_map_vertex (j : Fin 2) (s : ExtSimplex 0) (c : Fin 2 → ℝ) :
    mix (ExtSimplex.map (fun _ : Fin 1 => j) s).1 c = c j := by
  rw [mix_map (f := fun _ : Fin 1 => j) (fun a b _ => Fin.ext (by omega)) s c]
  exact mix_zero s _

/-- An arc over the intervals of the circle with the data of a vertex of the isotopy gives that
vertex. -/
theorem straightenTuple_spatial (j : Fin 2) (A : ArcFamily (circleIntervals n) 2)
    (hw : A.window = Set.univ) (hp : ∀ a s, A.pos (a, (s : ExtSimplex 0).1) = arcPos 0 a)
    (hh : ∀ a s, A.height (a, (s : ExtSimplex 0).1) = ![kinkHeight a, straightHeight a] j)
    (hθ : ∀ a s, A.angle (a, s) = kinkAngle a) :
    (straightenTuple n).spatial (fun _ : Fin 1 => j) =
      ArcFamily.tuple (fun _ : Fin 1 => A) (ArcFamily.areDisjoint_of_subsingleton _) := by
  refine (ArcFamily.spatial_tuple _ _).trans ?_
  have key : ∀ {I : ∀ i, IntSimplex (circleLevel n i) 0} (_ : I = circleIntervals n)
      (B : ArcFamily I 2), B.window = Set.univ →
      (∀ a s, B.pos (a, (s : ExtSimplex 0).1) = arcPos 0 a) →
      (∀ a s, B.height (a, (s : ExtSimplex 0).1) = ![kinkHeight a, straightHeight a] j) →
      (∀ a s, B.angle (a, s) = kinkAngle a) →
      ArcFamily.tuple (fun _ : Fin 1 => B) (ArcFamily.areDisjoint_of_subsingleton _) =
        ArcFamily.tuple (fun _ : Fin 1 => A) (ArcFamily.areDisjoint_of_subsingleton _) := by
    rintro I rfl B bw bp bh bθ
    refine ArcFamily.tuple_congr _ _ fun _ =>
      ArcFamily.graph_eq_of_translation 0 (fun a s _ => by simp [hw, bw]) fun a _ _ s => ?_
    simp only [add_zero, bp, bh, bθ, hp, hh, hθ, EventuallyEq.refl, and_self]
  exact key (straightenIntervals_vertex j) _ rfl (fun _ _ => rfl)
    (fun a s => mix_map_vertex j s ![kinkHeight a, straightHeight a]) fun _ _ => rfl

/-- The isotopy starts at the kink. -/
theorem straightenTuple_start (A : ArcFamily (circleIntervals n) 2) (hw : A.window = Set.univ)
    (hp : ∀ a s, A.pos (a, (s : ExtSimplex 0).1) = arcPos 0 a)
    (hh : ∀ a s, A.height (a, (s : ExtSimplex 0).1) = kinkHeight a)
    (hθ : ∀ a s, A.angle (a, s) = kinkAngle a) :
    (straightenTuple n).spatial (Fin.succAbove (1 : Fin 2)) =
      ArcFamily.tuple (fun _ : Fin 1 => A) (ArcFamily.areDisjoint_of_subsingleton _) := by
  rw [show Fin.succAbove (1 : Fin 2) = fun _ => 0 from funext fun i => by fin_cases i; rfl]
  exact straightenTuple_spatial 0 A hw hp (fun a s => by simp [hh]) hθ

/-- The isotopy ends at the straight arc. -/
theorem straightenTuple_end (n : ℕ) :
    (straightenTuple n).spatial (Fin.succAbove (0 : Fin 2)) =
      straightTuple (fun _ : Fin 1 => straightStrand) fun _ => circleIntervals n := by
  rw [show Fin.succAbove (0 : Fin 2) = fun _ => 1 from funext fun i => by fin_cases i; rfl]
  refine (straightenTuple_spatial 1
    (straightFamily (fun _ => straightStrand) _ (hasBoundedCuts_zero (circleIntervals n))) rfl
    (fun a s => funext fun c => mix_const s _) (fun a s => ?_) fun a s => mix_const s _).trans
      (tuple_straightFamily_congr (l := 0) _
        (funext fun d => (mixIntervals_zero fun _ => circleIntervals n d).symm) _ _)
  simp [straightFamily, mix_zero, straightStrand]

/-- An end of the intervals of the isotopy is the constant mixture of the end of the circle. -/
theorem straightenIntervals_reindex (n : ℕ) (e : Fin 2) :
    (fun d => (straightenIntervals n d).reindex (endFace n e d)) =
      fun d => mixIntervals fun _ : Fin 2 => (circleIntervals n d).reindex (endFace n e d) := by
  funext d
  refine IntSimplex.ext ?_ ?_ <;> funext k s
  · refine Eq.trans ?_ (mix_const s _).symm
    simp only [straightenIntervals, IntSimplex.reindex_a, IntSimplex.spatial_a]
    rw [Subsingleton.elim (α := ExtSimplex 0) (ExtSimplex.map _ s) (ExtSimplex.vertex 0)]
  · refine Eq.trans ?_ (mix_const s _).symm
    simp only [straightenIntervals, IntSimplex.reindex_b, IntSimplex.spatial_b]
    rw [Subsingleton.elim (α := ExtSimplex 0) (ExtSimplex.map _ s) (ExtSimplex.vertex 0)]

/-- A point of the box at an end of the isotopy has its first coordinate in that interval. -/
theorem lt_of_mem_straightenEnd {e : Fin 2} {c : ℝ} {s : ExtSimplex 1}
    (h : ∃ t, t 0 = c ∧
      (t, s) ∈ boxFamily fun d => (straightenIntervals n d).reindex (endFace n e d)) :
    sideIntervals.a e (ExtSimplex.vertex 0) < c ∧
      c < sideIntervals.b e (ExtSimplex.vertex 0) := by
  obtain ⟨t, rfl, ht⟩ := h
  have h0 : ((straightenIntervals n 0).reindex (endFace n e 0)).a 0 s < t 0 ∧
      t 0 < ((straightenIntervals n 0).reindex (endFace n e 0)).b (Fin.last 0) s := ht 0
  simp only [straightenIntervals, IntSimplex.reindex_a, IntSimplex.reindex_b,
    IntSimplex.spatial_a, IntSimplex.spatial_b,
    Subsingleton.elim (ExtSimplex.map _ s) (ExtSimplex.vertex 0)] at h0
  exact h0

/-- An extension of the kink mixed with the straight strand has the height of the mixture and the
position and angle of the kink. -/
theorem straightFamily_straightStrand {I : ∀ d : Fin (n + 2), IntSimplex 0 1}
    (hb : HasBoundedCuts I) (X : StraightArc 2) (hp : ∀ a, X.pos a = arcPos 0 a)
    (hθ : ∀ a, X.angle a = kinkAngle a) (b : ℝ) (s : ExtSimplex 1) :
    (straightFamily ![X, straightStrand] I hb).height (b, s.1) =
        mix s.1 ![X.height b, straightHeight b] ∧
      (straightFamily ![X, straightStrand] I hb).pos (b, s.1) = arcPos 0 b ∧
      (straightFamily ![X, straightStrand] I hb).angle (b, s) = kinkAngle b := by
  refine ⟨?_, funext fun c => ?_, ?_⟩
  · change mix s.1 (fun i => (![X, straightStrand] i).height b) = _
    exact congrArg (mix s.1) (funext fun i => by fin_cases i <;> rfl)
  · change mix s.1 (fun i => (![X, straightStrand] i).pos b c) = _
    refine (congrArg (mix s.1) (funext fun i => ?_)).trans (mix_const s (arcPos 0 b c))
    fin_cases i
    · exact congrFun (hp b) c
    · rfl
  · change mix s.1 (fun i => (![X, straightStrand] i).angle b) = _
    refine (congrArg (mix s.1) (funext fun i => ?_)).trans (mix_const s (kinkAngle b))
    fin_cases i
    · exact hθ b
    · rfl

/-- Over either interval the moving kink is the straight family of an extension of the kink which
agrees with it wherever the mixture meets the interval. -/
theorem straightenTuple_reindex (e : Fin 2) (X : StraightArc 2) (W : Set ℝ) (hW : IsOpen W)
    (hp : ∀ a, X.pos a = arcPos 0 a) (hθ : ∀ a, X.angle a = kinkAngle a)
    (hh : ∀ a ∈ W, X.height a = kinkHeight a)
    (hout : ∀ a ∉ W, ∀ s : ExtSimplex 1, ∀ c ∈ ({kinkHeight a, X.height a} : Set ℝ),
      ¬(sideIntervals.a e (ExtSimplex.vertex 0) < mix s.1 ![c, straightHeight a] ∧
        mix s.1 ![c, straightHeight a] < sideIntervals.b e (ExtSimplex.vertex 0))) :
    (straightenTuple n).reindex (endFace n e) =
      straightTuple ![X, straightStrand]
        fun _ d => (circleIntervals n d).reindex (endFace n e d) := by
  have hb : HasBoundedCuts fun d => (straightenIntervals n d).reindex (endFace n e d) :=
    straightenIntervals_reindex n e ▸ hasBoundedCuts_mix fun _ d =>
      (circleIntervals n d).reindex (endFace n e d)
  refine (ArcFamily.reindex_tuple _ _).trans (Eq.trans ?_
    (tuple_straightFamily_congr ![X, straightStrand] (straightenIntervals_reindex n e) hb _))
  refine ArcFamily.tuple_congr _ _ fun _ => Set.Subset.antisymm
    (ArcFamily.graph_subset_of_translation 0 ?_) (ArcFamily.graph_subset_of_translation 0 ?_)
  all_goals
    intro a _ s hs
    have hF := fun b => straightFamily_straightStrand hb X hp hθ b s
    have ha : a ∈ W := by
      by_contra hn
      have := lt_of_mem_straightenEnd hs
      first
        | exact hout a hn s _ (Set.mem_insert _ _) this
        | exact hout a hn s (X.height a) (by simp) ((hF a).1 ▸ this)
    have hev : ∀ᶠ b in 𝓝 a, b ∈ W := hW.mem_nhds ha
    simp only [add_zero]
    refine ⟨Set.mem_univ _, .of_forall fun b => ?_, hev.mono fun b hb' => ?_,
      congrArg (planeRotation n) ?_⟩
    · first | exact (hF b).2.1.symm | exact (hF b).2.1
    · first
        | exact ((hF b).1.trans (by rw [hh b hb']; rfl)).symm
        | exact (hF b).1.trans (by rw [hh b hb']; rfl)
    · first | exact (hF a).2.2.symm | exact (hF a).2.2

/-- Over the lower interval the moving kink is straight, from the lowest piece. -/
theorem straightenTuple_low (n : ℕ) (X : StraightArc 2) (hp : ∀ a, X.pos a = arcPos 0 a)
    (hθ : ∀ a, X.angle a = kinkAngle a) (hh : ∀ a, X.height a = lowHeight a) :
    (straightenTuple n).reindex (endFace n 0) =
      straightTuple ![X, straightStrand]
        fun _ d => (circleIntervals n d).reindex (endFace n 0 d) := by
  refine straightenTuple_reindex 0 X (Set.Iio (1 / 2)) isOpen_Iio hp hθ
    (fun a ha => (hh a).trans (lowHeight_eq (le_of_lt ha))) fun a ha s c hc h => ?_
  have ha' : 1 / 2 ≤ a := not_lt.1 ha
  have hk : -(1 / 4) ≤ kinkHeight a :=
    le_trans (by linarith [Real.neg_one_le_sin a]) (le_kinkMix zero_le_one (by linarith))
  have hcq : -(1 / 4) ≤ c := by
    rcases hc with rfl | rfl
    · exact hk
    · have := ramp_nonneg (2 * (a - 1 / 2))
      simp only [hh, lowHeight, rightBend]
      linarith
  obtain ⟨i, hi⟩ := exists_le_of_mix_le s h.2.le
  fin_cases i <;> simp [sideIntervals, IntSimplex.constPair, straightHeight] at hi <;>
    linarith [Real.pi_le_four]

/-- Over the upper interval the moving kink is straight, from the highest piece. -/
theorem straightenTuple_high (n : ℕ) (X : StraightArc 2) (hp : ∀ a, X.pos a = arcPos 0 a)
    (hθ : ∀ a, X.angle a = kinkAngle a) (hh : ∀ a, X.height a = highHeight a) :
    (straightenTuple n).reindex (endFace n 1) =
      straightTuple ![X, straightStrand]
        fun _ d => (circleIntervals n d).reindex (endFace n 1 d) := by
  refine straightenTuple_reindex 1 X (Set.Ioi (2 * Real.pi - 1 / 2)) isOpen_Ioi hp hθ
    (fun a ha => (hh a).trans (highHeight_eq (le_of_lt ha))) fun a ha s c hc h => ?_
  have ha' : a ≤ 2 * Real.pi - 1 / 2 := not_lt.1 ha
  have hk : kinkHeight a ≤ 1 / 4 :=
    le_trans (kinkMix_le zero_le_one (by linarith)) (by linarith [Real.sin_le_one a])
  have hcq : c ≤ 1 / 4 := by
    rcases hc with rfl | rfl
    · exact hk
    · have := ramp_nonneg (2 * (2 * Real.pi - 1 / 2 - a))
      simp only [hh, highHeight, leftBend]
      linarith
  obtain ⟨i, hi⟩ := exists_le_of_le_mix s h.1.le
  fin_cases i <;> simp [sideIntervals, IntSimplex.constPair, straightHeight] at hi <;>
    linarith [Real.pi_pos, Real.pi_le_four]

end CobordismGeneral.Rotation

end
