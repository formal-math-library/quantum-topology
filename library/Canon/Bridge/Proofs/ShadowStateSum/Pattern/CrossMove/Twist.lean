/-
Pictures moved by exchanges of columns.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Strand
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.PlanarShadows
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Moved

/-!
# Twisting a picture at the finger `1`

A motion that keeps the cones and carries the used tubes onto those of other arcs carries a picture
of the one used part to one of the other.  For exchanges of columns at the finger `1` the new
coordinates of the face there are the old ones twisted by the motion, and only the patterns have
to be compared, whatever the directions of the arcs.

## Main definitions

* `Canon.CraneYetter.crossMove`, `pairTwist`: an exchange and what it does to the coordinates at the
  finger `1`;
* `Canon.CraneYetter.ShiftsOnto`: a motion carries one ribbon onto another up to a change of time.

## Main results

* `Canon.CraneYetter.pairTwist_slot`, `pairTwist_of_ne`: the twist on the slots and off the bottom;
* `Geometry.SimplicialComplex.ShadowPicture.exists_usedPicture_move`: the moved picture.
-/

open Set Function
open Canon.CraneYetter

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {p : Fin 3} {lay : Fin 4 → ℤ}

/-- The exchange of the column `p` with the next at the finger `1`. -/
def crossMove (hp : IsSplitPair p lay) : E ≃ₜ E :=
  (exists_crossMove hp).choose

/-- The exchange in the coordinates along the finger `1`. -/
def pairTwist (hp : IsSplitPair p lay) (x : ℂ × ℝ) : ℂ × ℝ :=
  (⟨40 / 3 * (crossMove hp (fingerPoint 1 x) 0 - 16), 40 / 3 * crossMove hp (fingerPoint 1 x) 2⟩,
    16 * (crossMove hp (fingerPoint 1 x) 1 - 24))

theorem fingerPoint_pairTwist (hp : IsSplitPair p lay) (x : ℂ × ℝ) :
    fingerPoint 1 (pairTwist hp x) = crossMove hp (fingerPoint 1 x) := by
  generalize hq : crossMove hp (fingerPoint 1 x) = q
  ext i
  fin_cases i <;> simp [fingerPoint, pairTwist, ← hq] <;> ring

theorem continuous_pairTwist (hp : IsSplitPair p lay) : Continuous (pairTwist hp) := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  set q : ℂ × ℝ → E := fun x => crossMove hp (fingerPoint 1 x)
  have hc : Continuous q := by
    refine (crossMove hp).continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi
      fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  have h : Continuous fun x => (((40 / 3 * (q x 0 - 16) : ℝ) : ℂ) +
      ((40 / 3 * q x 2 : ℝ) : ℂ) * Complex.I, 16 * (q x 1 - 24)) := by fun_prop
  exact h.congr fun x => Prod.ext (Complex.ext (by simp [pairTwist, q]) (by simp [pairTwist, q]))
    rfl

/-- The twist is a bijection of the boundary of the cone. -/
theorem bijOn_pairTwist (hp : IsSplitPair p lay) :
    BijOn (pairTwist hp) (coneBoundaryModel false) (coneBoundaryModel false) := by
  have h := ((exists_crossMove hp).choose_spec.2.2.2.1 1).2
  refine ⟨fun x hx => ?_, fun x _ y _ e => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, e⟩ := h.subset (mem_image_of_mem (crossMove hp) (mem_image_of_mem _ hx))
    rw [← fingerPoint_pairTwist] at e
    rwa [← fingerPoint_injective 1 e]
  · refine fingerPoint_injective 1 ((crossMove hp).injective ?_)
    rw [← fingerPoint_pairTwist, ← fingerPoint_pairTwist, e]
  · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h.symm.subset (mem_image_of_mem (fingerPoint 1) hy)
    exact ⟨x, hx, fingerPoint_injective 1 ((fingerPoint_pairTwist hp x).trans e)⟩

/-- Off the bottom of the cone the twist fixes its boundary. -/
theorem pairTwist_of_ne (hp : IsSplitPair p lay) {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false)
    (h : x.2 ≠ -1) : pairTwist hp x = x := by
  refine fingerPoint_injective 1 ((fingerPoint_pairTwist hp x).trans ?_)
  refine (exists_crossMove hp).choose_spec.2.2.1 _ ?_ fun hm => ?_
  · have h1 : -1 < x.2 := by
      refine lt_of_le_of_ne ?_ (Ne.symm h)
      have := hx.2.1
      simp [sideSign] at this
      linarith
    simp [fingerPoint]; linarith
  · exact ((modelConeBoundary_eq_sdiff 1).subset (mem_image_of_mem (fingerPoint 1) hx)).2 hm

/-- The twist translates the disc of a slot onto that of the exchanged one. -/
theorem pairTwist_slot (hp : IsSplitPair p lay) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    pairTwist hp (⟨40 / 3 * ((strandPlace m).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace m).2 + tubeRadius * e.im)⟩, -1) =
      (⟨40 / 3 * ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace (Equiv.swap p.castSucc p.succ m)).2 + tubeRadius * e.im)⟩, -1) := by
  obtain ⟨r1, r2⟩ := Staple.abs_tubeRadius_re he
  have h := (exists_crossMove hp).choose_spec.2.2.2.2.1 m _ _ r1 r2
  have key : ∀ n : Fin 4, fingerPoint 1 (⟨40 / 3 * ((strandPlace n).1 + tubeRadius * e.re),
      40 / 3 * ((strandPlace n).2 + tubeRadius * e.im)⟩, -1) =
      !₂[16 + ((strandPlace n).1 + tubeRadius * e.re), 383 / 16,
        (strandPlace n).2 + tubeRadius * e.im] := fun n => by
    ext i; fin_cases i <;> simp [fingerPoint] <;> ring
  refine fingerPoint_injective 1 ?_
  rw [fingerPoint_pairTwist, key, key]
  exact h

/-- A motion carries a ribbon onto another one, at other times, up to the bottoms of the cones. -/
def ShiftsOnto (G : E → E) (γ γ' : ℝ × ℂ → E) : Prop :=
  ∃ σ : ℝ → ℝ, Surjective σ ∧ ∀ t e, ‖e‖ ≤ 1 →
    γ' (σ t, e) 1 = γ (t, e) 1 ∧ (γ (t, e) 1 ≤ 383 / 16 → G (γ (t, e)) = γ' (σ t, e))

theorem ShiftsOnto.comp {G G' : E → E} {γ γ' γ'' : ℝ × ℂ → E} (h : ShiftsOnto G γ γ')
    (h' : ShiftsOnto G' γ' γ'') : ShiftsOnto (G' ∘ G) γ γ'' := by
  obtain ⟨σ, hσ, h⟩ := h
  obtain ⟨σ', hσ', h'⟩ := h'
  refine ⟨σ' ∘ σ, hσ'.comp hσ, fun t e he => ?_⟩
  obtain ⟨hy, hG⟩ := h t e he
  obtain ⟨hy', hG'⟩ := h' (σ t) e he
  exact ⟨hy'.trans hy, fun hle => by
    rw [comp_apply, comp_apply, hG hle, hG' (hy.trans_le hle)]⟩

theorem ShiftsOnto.reverse {G : E → E} {S S' : Staple} (h : ShiftsOnto G S.ribbon S'.ribbon) :
    ShiftsOnto G S.reverse.ribbon S'.reverse.ribbon :=
  Staple.exists_shift_reverse (R := fun v v' => v' 1 = v 1 ∧ (v 1 ≤ 383 / 16 → G v = v')) h

theorem ShiftsOnto.curve {G : E → E} {S S' : Staple} (h : ShiftsOnto G S.ribbon S'.ribbon) :
    ShiftsOnto G (ribbonTube S.curve) (ribbonTube S'.curve) := by
  have htime : ∀ T : Staple, Surjective T.time := fun T v => by
    have hc : Continuous T.time := continuous_iff_continuousAt.2 fun s =>
      (T.hasDerivAt_time s).continuousAt
    have h0 := T.time_of_nonpos (s := min v 0) (min_le_right _ _)
    have h1 := T.time_of_one_le (s := max v 1) (le_max_right _ _)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc
      (show min v 0 ≤ max v 1 from (min_le_left _ _).trans (le_max_left _ _)) hc.continuousOn
      (show v ∈ Icc _ _ from ⟨h0.trans_le (min_le_left _ _), by
        rw [h1]; linarith [le_max_left v 1, T.six_le_length]⟩)
    exact ⟨s, hs⟩
  obtain ⟨σ, hσ, h⟩ := h
  choose inv hinv using htime S'
  refine ⟨fun s => inv (σ (S.time s)), fun v => ?_, fun s e he => ?_⟩
  · obtain ⟨u, hu⟩ := hσ (S'.time v)
    obtain ⟨s, rfl⟩ := htime S u
    exact ⟨s, S'.strictMono_time.injective (by rw [hinv, hu])⟩
  · rw [Staple.ribbonTube_curve, Staple.ribbonTube_curve, hinv]
    exact h _ e he

/-- The exchange carries a staple into a column onto one into the exchanged column. -/
theorem shiftsOnto_crossMove (hp : IsSplitPair p lay) {S S' : Staple} {m : Fin 4}
    (h : S.EndsInColumn m (lay m)) (h' : S'.EndsInColumn (Equiv.swap p.castSucc p.succ m) (lay m))
    (hs : S'.start = S.start) (hd : S'.depth = S.depth) (hf : S'.first = S.first) :
    ShiftsOnto (crossMove hp) S.ribbon S'.ribbon :=
  (exists_crossMove hp).choose_spec.2.2.2.2.2.1 S S' m h h' hs hd hf

/-- An exchange keeps the cones and what is far from the finger `1` or above the cones. -/
theorem crossMove_keeps (hp : IsSplitPair p lay) :
    (∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| ∨ 24 ≤ w 1 → crossMove hp w = w) ∧
      ∀ k, crossMove hp '' modelCone k = modelCone k ∧
        crossMove hp '' modelConeBoundary k = modelConeBoundary k :=
  ⟨(exists_crossMove hp).choose_spec.2.1, (exists_crossMove hp).choose_spec.2.2.2.1⟩

end Canon.CraneYetter

namespace Geometry.SimplicialComplex.ShadowPicture

theorem staple_turn (P : BlockPattern) (b : Fin 10 → Bool) (j : Fin 10) :
    (P.turn b).staple j = cond (b j) (P.staple j).reverse (P.staple j) := by
  cases h : b j
  · simp [BlockPattern.staple, BlockPattern.turn, BlockPattern.right, h]
  · have hne : slotRank (P.endAt j false) ≠ slotRank (P.endAt j true) := fun e => by
      have hs : Function.Injective slotRank := by decide
      exact P.finger_ne j (congrArg Prod.fst (hs e))
    have hr : decide (slotRank (P.endAt j true) < slotRank (P.endAt j false)) =
        !decide (slotRank (P.endAt j false) < slotRank (P.endAt j true)) := by
      rcases hne.lt_or_gt with c | c <;> simp [c, c.not_gt]
    have hf := P.staple_finish j
    cases hrr : decide (slotRank (P.endAt j false) < slotRank (P.endAt j true)) <;>
      simp [Staple.reverse, BlockPattern.staple, BlockPattern.turn, BlockPattern.right, h, hr, hrr,
        Staple.finish, sideSign]

/-- The staple of an arc from the finger `0` to the finger `1` ends in its column. -/
theorem endsInColumn_staple (P : BlockPattern) {j : Fin 10} {m : Fin 4}
    (h0 : (P.endAt j false).1 = 0) (h1 : P.endAt j true = (1, m)) :
    (P.staple j).EndsInColumn m (P.layer j) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · show P.right j = true
    have := (P.endAt j false).2.isLt
    simp only [BlockPattern.right, decide_eq_true_eq, slotRank, h0, h1, Fin.val_zero, Fin.val_one]
    omega
  · rw [BlockPattern.staple_start, slotPlace, h0]
    have := (abs_le.1 (abs_strandPlace_le (P.endAt j false).2).1).2
    simp; linarith
  · rw [BlockPattern.staple_finish, h1]; simp [slotPlace]
  · simp [BlockPattern.staple, h1]

/-- **The moved picture**: a motion that keeps the cones, fixes what is far from the finger `1` or
above the cones, and carries the staples of one pattern onto those of another gives, whatever the
directions of the arcs, pictures in the second from pictures in the first. -/
theorem exists_usedPicture_move {P Q : BlockPattern} {b : Fin 10 → Bool} {K : Set (Fin 5)}
    {J : Set (Fin 10)}
    (G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hfix : ∀ w : EuclideanSpace ℝ (Fin 3),
      6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| ∨ 24 ≤ w 1 → G w = w)
    (hcone : ∀ k, G '' modelCone k = modelCone k ∧ G '' modelConeBoundary k = modelConeBoundary k)
    {f : ℂ × ℝ → ℂ × ℝ} (hf : ∀ x, fingerPoint 1 (f x) = G (fingerPoint 1 x))
    (hstaple : ∀ j ∈ J, ShiftsOnto G (P.staple j).ribbon (Q.staple j).ribbon)
    {X : Type*} [TopologicalSpace X] {R : Set X}
    {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle}
    (U : UsedPicture (P.turn b).arcs K J R face faceCoord rim angle) :
    ∃ (U' : UsedPicture (Q.turn b).arcs K J R face
        (Function.update faceCoord 1 fun y => f (faceCoord 1 y)) rim angle)
      (T : Canon.SphereThree ≃ₜ Canon.SphereThree),
      (∀ y, U'.picture y = T (U.picture y)) ∧
      T Canon.SphereThree.northPole = Canon.SphereThree.northPole ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), 9 ≤ |q 2| ∨ 24 ≤ q 1 →
          T (Canon.toSphereThree q) = Canon.toSphereThree q) ∧
        ∀ j ∈ J, ∃ σ : ℝ → ℝ, ∀ s e, ‖e‖ ≤ 1 →
          ribbonTube ((P.turn b).arcs.arc j) (s, e) 1 ≤ 383 / 16 →
            T (Canon.toSphereThree (ribbonTube ((P.turn b).arcs.arc j) (s, e))) =
              Canon.toSphereThree (ribbonTube ((Q.turn b).arcs.arc j) (σ s, e)) := by
  have htube : ∀ j ∈ J, ShiftsOnto G (ribbonTube ((P.turn b).arcs.arc j))
      (ribbonTube ((Q.turn b).arcs.arc j)) := fun j hj => by
    simp only [BlockPattern.arcs_arc, staple_turn]
    cases b j
    · exact (hstaple j hj).curve
    · exact (hstaple j hj).reverse.curve
  refine (U.exists_moved G (fun k _ => hcone k) (fun _ _ => id)
    (fun _ _ _ => ⟨bijOn_id _, bijOn_id _⟩) (B' := (Q.turn b).arcs)
    (faceCoord' := Function.update faceCoord 1 fun y => f (faceCoord 1 y)) (angle' := angle)
    (fun j hj => ?_) (fun k hk y hy hbd => ?_) fun _ _ _ _ _ _ => rfl).elim
      fun U' ⟨T, hP, hn, hT⟩ => ⟨U', T, hP, hn, fun q hq => by rw [hT, hfix q (.inr hq)],
        fun j hj => ?_⟩
  · exact htube j hj
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [Function.update_self, hf]
    · rw [Function.update_of_ne hk1]
      refine hfix _ (.inl ?_)
      obtain ⟨x, hx, e⟩ := hbd
      rw [← e]
      have hn := coneModel_bounds (Or.inr hx)
      have hre := abs_le.1 ((Complex.abs_re_le_norm x.1).trans hn.1)
      rw [le_abs]
      fin_cases k <;> simp [fingerPoint] at hk1 ⊢ <;> first | (left; linarith) | (right; linarith)
  · obtain ⟨σ, -, hσ⟩ := htube j hj
    exact ⟨σ, fun s e he hle => by rw [hT, (hσ s e he).2 hle]⟩

end Geometry.SimplicialComplex.ShadowPicture

end
