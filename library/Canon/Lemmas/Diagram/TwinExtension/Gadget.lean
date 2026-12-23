/-
Three twins of one crossing.
-/
import Canon.Lemmas.Diagram.TwinExtension.Corner

/-!
# The twins of one crossing

A crossing gets three twins: one that does nothing with its `1`-smoothing and acts as a change of
the crossing with the `0`-smoothing, and two that act as changes one after the other with their
`1`-smoothings.  In five modes, each got from the one before by changing one of the four crossings
from `0` to `1`, the four crossings have the circles of the one crossing with alternating
smoothings.

## Main results

* `Diagram.PD.exists_twins_at`: the twins of one crossing.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The smoothing that the twins show in a mode: they alternate, starting with the
`1`-smoothing. -/
def twinBit (i : Fin 5) : Bool :=
  decide (i.val % 2 = 0)

/-- A crossing that varies is separated in some state with either smoothing. -/
theorem Varies.exists_not_isSelfMeet {c : D.Crossing} (h : D.Varies c) (v : Bool) :
    ∃ s : D.State, s c = v ∧ ¬ D.IsSelfMeet s c := by
  obtain ⟨s, t, hst, hs, ht⟩ := h
  by_cases hv : t c = v
  · exact ⟨t, hv, ht⟩
  · refine ⟨toggle s c, ?_, fun e => (isSelfMeet_toggle_self s c).1 e hs⟩
    rw [toggle_self, hst]
    revert hv
    cases t c <;> cases v <;> simp

/-- A dart of a crossing lies over or under as wished. -/
theorem exists_isOver_eq (D : PD) (c : D.Crossing) (v : Bool) :
    ∃ i, D.isOver (c, i) = v := by
  by_cases h : D.isOver (c, 0) = v
  · exact ⟨0, h⟩
  · refine ⟨0 + 1, ?_⟩
    rw [D.isOver_rot]
    revert h
    cases D.isOver (c, 0) <;> cases v <;> simp

/-- **A twin depends on its crossing.** -/
theorem dependent_pinchCorner {c : D.Crossing} {i : ZMod 4} (h : D.Varies c) :
    (D.pinchCorner (c, i)).Dependent c.castSucc (Fin.last D.numCrossings) := by
  obtain ⟨s, hs, hm⟩ := h.exists_not_isSelfMeet (!D.isOver (c, i))
  refine dependent_pinch (D.rot_ne _) hm (D.dartCircle_split_pair s
    ((by decide : ∀ j : ZMod 4, j + 1 ≠ j) i) fun e => ?_)
  have h1 : D.isOver (c, i + 1) = s c := by rw [D.isOver_rot, hs]
  have h2 : D.smooth s (c, i + 1) = (c, i + 1 + 1) := if_pos h1
  exact (by decide : ∀ j : ZMod 4, j + 1 + 1 ≠ j) i (congrArg Prod.snd (h2.symm.trans e))

/-- The face of a pinched corner. -/
noncomputable abbrev cornerFace (D : PD) (y : D.Dart) : FaceMap D (D.pinchCorner y) :=
  pinchFace D (D.rot y) y (D.isPlanarPairing_pinch_rot y) (D.rot_ne y)

/-- **A twin that no mode change touches closes a circle of its own.** -/
theorem isSelfMeet_twins_at (D : PD) {c : D.Crossing} {i₁ i₂ i₃ : ZMod 4}
    (hi₁ : D.isOver (c, i₁) = false)
    (hi₂ : (D.pinchCorner (c, i₁)).isOver (Fin.last D.numCrossings, i₂) = false)
    (hi₃ : ((D.pinchCorner (c, i₁)).pinchCorner (Fin.last D.numCrossings, i₂)).isOver
      (c.castSucc.castSucc, i₃) = true)
    (u : ((((D.pinchCorner (c, i₁)).pinchCorner (Fin.last D.numCrossings, i₂)).pinchCorner
      (c.castSucc.castSucc, i₃)).crossingChange (Fin.last (D.numCrossings + 1 + 1))).State)
    (i : Fin 5)
    (hu : ∀ k : Fin 4, u (![Fin.last (D.numCrossings + 1 + 1), c.castSucc.castSucc.castSucc,
      (Fin.last D.numCrossings).castSucc.castSucc, (Fin.last (D.numCrossings + 1)).castSucc] k) =
        decide (k.castSucc < i))
    (k : Fin 4) (h4 : i ≠ 4) (hk : k.castSucc ≠ i) (hk' : k.succ ≠ i)
    (hD : i = 0 → k = 2 → D.IsSelfMeet
      (Function.update (fun e => u e.castSucc.castSucc.castSucc) c (twinBit i)) c) :
    ((((D.pinchCorner (c, i₁)).pinchCorner (Fin.last D.numCrossings, i₂)).pinchCorner
      (c.castSucc.castSucc, i₃)).crossingChange (Fin.last (D.numCrossings + 1 + 1))).IsSelfMeet u
      (![Fin.last (D.numCrossings + 1 + 1), c.castSucc.castSucc.castSucc,
        (Fin.last D.numCrossings).castSucc.castSucc,
        (Fin.last (D.numCrossings + 1)).castSucc] k) := by
  let D₁ := D.pinchCorner (c, i₁)
  let D₂ := D₁.pinchCorner (Fin.last D.numCrossings, i₂)
  let D₃ := D₂.pinchCorner (c.castSucc.castSucc, i₃)
  let v : D₃.State := toggle u (Fin.last (D.numCrossings + 1 + 1))
  have hp : u (Fin.last (D.numCrossings + 1 + 1)) = decide ((0 : Fin 4).castSucc < i) := hu 0
  have hc : u c.castSucc.castSucc.castSucc = decide ((1 : Fin 4).castSucc < i) := hu 1
  have hq₁ : u (Fin.last D.numCrossings).castSucc.castSucc =
      decide ((2 : Fin 4).castSucc < i) := hu 2
  have hq₂ : u (Fin.last (D.numCrossings + 1)).castSucc = decide ((3 : Fin 4).castSucc < i) := hu 3
  have vl : v (Fin.last (D.numCrossings + 1 + 1)) = !decide ((0 : Fin 4).castSucc < i) :=
    (toggle_self (D := D₃) u _).trans (congrArg (!·) hp)
  have ve : ∀ e : D₂.Crossing, v e.castSucc = u e.castSucc := fun e =>
    toggle_of_ne (D := D₃) u (Fin.castSucc_ne_last e)
  refine (isSelfMeet_crossingChange_iff D₃ _ u _).2 ?_
  show D₃.IsSelfMeet v _
  have hne₁ : (Fin.last D.numCrossings).castSucc ≠ c.castSucc.castSucc := fun h =>
    Fin.castSucc_ne_last c (Fin.castSucc_injective _ h).symm
  have hne₂ : Fin.last (D.numCrossings + 1) ≠ c.castSucc.castSucc := fun h =>
    Fin.castSucc_ne_last _ h.symm
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
    (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k
  · -- the first twin
    obtain rfl | rfl : i = 2 ∨ i = 3 :=
      (by decide : ∀ i : Fin 5, i ≠ 4 → (0 : Fin 4).castSucc ≠ i → (0 : Fin 4).succ ≠ i →
        i = 2 ∨ i = 3) i h4 hk hk'
    all_goals
      exact isSelfMeet_corner_last D₂ _ i₃ v (by rw [vl]; rfl) (by rw [ve, hi₃, hc]; rfl)
  · -- the crossing
    obtain rfl | rfl : i = 0 ∨ i = 3 :=
      (by decide : ∀ i : Fin 5, i ≠ 4 → (1 : Fin 4).castSucc ≠ i → (1 : Fin 4).succ ≠ i →
        i = 0 ∨ i = 3) i h4 hk hk'
    · exact isSelfMeet_corner_crossing D₂ _ i₃ v (by rw [vl]; rfl)
        (by rw [ve, hi₃, hc]; decide)
    · refine (isSelfMeet_corner_iff D₂ _ v (by rw [vl]; rfl) _).2 ?_
      refine (isSelfMeet_corner_iff D₁ _ _ (by rw [ve, hq₂]; rfl) _).2 ?_
      exact isSelfMeet_corner_crossing D c i₁ _ (by rw [ve, hq₁]; rfl)
        (by rw [ve, hi₁, hc]; decide)
  · -- the second twin
    obtain rfl | rfl : i = 0 ∨ i = 1 :=
      (by decide : ∀ i : Fin 5, i ≠ 4 → (2 : Fin 4).castSucc ≠ i → (2 : Fin 4).succ ≠ i →
        i = 0 ∨ i = 1) i h4 hk hk'
    · refine (isSelfMeet_corner_toggle_iff D₂ _ i₃ v (by rw [vl]; rfl)
        (by rw [ve, hi₃, hc]; decide) hne₁).2 ?_
      refine (isSelfMeet_corner_iff D₁ _ _ (by rw [toggle_of_ne _ hne₂, ve, hq₂]; rfl) _).2 ?_
      let z : D₁.State := fun j => toggle (fun j : D₂.Crossing => v j.castSucc)
        c.castSucc.castSucc j.castSucc
      have zl : z (Fin.last D.numCrossings) = false := by
        show toggle _ _ _ = _
        rw [toggle_of_ne _ hne₁, ve, hq₁]; rfl
      have zc : z c.castSucc = true := by
        show toggle _ _ _ = _
        rw [toggle_self, ve, hc]; rfl
      have hz : (fun j : D.Crossing => z j.castSucc) =
          Function.update (fun e => u e.castSucc.castSucc.castSucc) c (twinBit 0) :=
        funext fun e => by
          rcases eq_or_ne e c with rfl | he
          · rw [Function.update_self]; exact zc
          · rw [Function.update_of_ne he]
            show toggle _ _ _ = _
            rw [toggle_of_ne _ fun h => he (Fin.castSucc_injective _
              (Fin.castSucc_injective _ h)), ve]
      have ht := sameCircles_corner_toggle D c i₁ (toggle z (Fin.last D.numCrossings))
        (by rw [toggle_self, zl]; rfl)
        (by rw [toggle_of_ne z (Fin.castSucc_ne_last c), zc, hi₁]; decide)
      rw [show (fun j : D.Crossing => toggle z (Fin.last D.numCrossings) j.castSucc) =
        fun j => z j.castSucc from funext fun j => toggle_of_ne z (Fin.castSucc_ne_last j)] at ht
      refine ((sameCircles_corner D (c, i₁) z zl).isSelfMeet_iff ht).2 ?_
      rw [hz]
      exact hD rfl rfl
    · refine (isSelfMeet_corner_iff D₂ _ v (by rw [vl]; rfl) _).2 ?_
      refine (isSelfMeet_corner_iff D₁ _ _ (by rw [ve, hq₂]; rfl) _).2 ?_
      exact isSelfMeet_corner_last D c i₁ _ (by rw [ve, hq₁]; rfl) (by rw [ve, hi₁, hc]; rfl)
  · -- the third twin
    have key : ∀ i : Fin 5, i ≠ 4 → (3 : Fin 4).castSucc ≠ i → (3 : Fin 4).succ ≠ i →
        decide ((2 : Fin 4).castSucc < i) = false ∧ decide ((3 : Fin 4).castSucc < i) = false := by
      decide
    obtain ⟨k2, k3⟩ := key i h4 hk hk'
    rw [k2] at hq₁
    rw [k3] at hq₂
    by_cases h0 : i = 0
    · subst h0
      refine (isSelfMeet_corner_toggle_iff D₂ _ i₃ v (by rw [vl]; rfl)
        (by rw [ve, hi₃, hc]; decide) hne₂).2 ?_
      exact isSelfMeet_corner_last D₁ _ i₂ _ (by rw [toggle_of_ne _ hne₂, ve, hq₂])
        (by rw [toggle_of_ne _ hne₁, ve, hi₂, hq₁])
    · refine (isSelfMeet_corner_iff D₂ _ v (by
        rw [vl]
        exact (by decide : ∀ i : Fin 5, i ≠ 0 →
          (!decide ((0 : Fin 4).castSucc < i)) = false) i h0) _).2 ?_
      exact isSelfMeet_corner_last D₁ _ i₂ _ (by rw [ve, hq₂]) (by rw [ve, hi₂, hq₁])

/-- **The twins of one crossing.** -/
theorem exists_twins_at (D : PD) {c : D.Crossing} (hc : D.Varies c) :
    ∃ (E : PD) (g : D.Crossing → E.Crossing) (w : Fin 4 → E.Crossing)
      (pt : D.Point → E.Point),
      Function.Injective g ∧ Function.Injective w ∧ w 1 = g c ∧
      (∀ e k, g e = w k → e = c ∧ k = 1) ∧ (∀ e', (∃ e, e' = g e) ∨ ∃ k, e' = w k) ∧
      E.loops = D.loops ∧ ((∀ a b, D.Joined a b) → ∀ a b, E.Joined a b) ∧
      (∀ a b, D.Dependent a b → E.Dependent (g a) (g b)) ∧
      (∀ k, Relation.EqvGen E.Dependent (g c) (w k)) ∧
      (∀ (u : E.State) (i : Fin 5), (∀ k, u (w k) = decide (k.castSucc < i)) →
        SameCircles (Function.update (fun e => u (g e)) c (twinBit i)) u pt) ∧
      (∀ base : E.State, base (w 0) = true → base (w 2) = false → base (w 3) = false →
        SmoothsTo E D g base) ∧
      ∀ (u : E.State) (i : Fin 5), (∀ k, u (w k) = decide (k.castSucc < i)) →
        ∀ k : Fin 4, i ≠ 4 → k.castSucc ≠ i → k.succ ≠ i →
          (i = 0 → k = 2 → D.IsSelfMeet (Function.update (fun e => u (g e)) c (twinBit i)) c) →
            E.IsSelfMeet u (w k) := by
  obtain ⟨i₁, hi₁⟩ := D.exists_isOver_eq c false
  let D₁ := D.pinchCorner (c, i₁)
  let q₁ : D₁.Crossing := Fin.last D.numCrossings
  obtain ⟨i₂, hi₂⟩ := D₁.exists_isOver_eq q₁ false
  let D₂ := D₁.pinchCorner (q₁, i₂)
  let q₂ : D₂.Crossing := Fin.last D₁.numCrossings
  obtain ⟨i₃, hi₃⟩ := D₂.exists_isOver_eq c.castSucc.castSucc true
  let D₃ := D₂.pinchCorner (c.castSucc.castSucc, i₃)
  let p : D₃.Crossing := Fin.last D₂.numCrossings
  let f₁ := D.cornerFace (c, i₁)
  let f₂ := D₁.cornerFace (q₁, i₂)
  let f₃ := D₂.cornerFace (c.castSucc.castSucc, i₃)
  have d₁ : D₁.Dependent c.castSucc q₁ := dependent_pinchCorner hc
  have d₂ : D₂.Dependent q₁.castSucc q₂ := dependent_pinchCorner d₁.symm.varies
  have d₃ : D₃.Dependent c.castSucc.castSucc.castSucc p :=
    dependent_pinchCorner (d₁.varies.map f₂)
  let g : D.Crossing → (D₃.crossingChange p).Crossing := fun e => e.castSucc.castSucc.castSucc
  let w : Fin 4 → (D₃.crossingChange p).Crossing :=
    ![p, g c, q₁.castSucc.castSucc, q₂.castSucc]
  refine ⟨D₃.crossingChange p, g, w,
    D₂.cornerPoint (c.castSucc.castSucc, i₃) ∘
      D₁.cornerPoint (q₁, i₂) ∘ D.cornerPoint (c, i₁),
    fun a b h => Fin.castSucc_injective _ (Fin.castSucc_injective _
      (Fin.castSucc_injective _ h)), ?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h' := congrArg Fin.val h
    have := c.isLt
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (simp [w, g, p, q₁, q₂, D₁, D₂, D₃] at h' <;> omega)
  · intro e k h
    have h' := congrArg Fin.val h
    have := e.isLt
    fin_cases k <;> simp [w, g, p, q₁, q₂, D₁, D₂, D₃] at h' ⊢ <;>
      first | exact Fin.ext h' | omega
  · intro e'
    refine Fin.lastCases (Or.inr ⟨0, rfl⟩) (fun e₂ => ?_) e'
    refine Fin.lastCases (Or.inr ⟨3, rfl⟩) (fun e₁ => ?_) e₂
    exact Fin.lastCases (Or.inr ⟨2, rfl⟩) (fun e => Or.inl ⟨e, rfl⟩) e₁
  · intro hD a b
    exact joined_pinch_of_joined (hp := D₂.isPlanarPairing_pinch_rot _) (D₂.rot_ne _)
      (joined_pinch_of_joined (hp := D₁.isPlanarPairing_pinch_rot _) (D₁.rot_ne _)
        (joined_pinch_of_joined (hp := D.isPlanarPairing_pinch_rot _) (D.rot_ne _) hD)) a b
  · exact fun a b h => (((h.map f₁).map f₂).map f₃).crossingChange p
  · intro k
    have h1 : (D₃.crossingChange p).Dependent (g c) q₁.castSucc.castSucc :=
      ((d₁.map f₂).map f₃).crossingChange p
    have h2 : (D₃.crossingChange p).Dependent q₁.castSucc.castSucc q₂.castSucc :=
      (d₂.map f₃).crossingChange p
    have h3 : (D₃.crossingChange p).Dependent (g c) p := d₃.crossingChange p
    fin_cases k
    exacts [Relation.EqvGen.rel _ _ h3, Relation.EqvGen.refl _, Relation.EqvGen.rel _ _ h1,
      (Relation.EqvGen.rel _ _ h1).trans _ _ _ (Relation.EqvGen.rel _ _ h2)]
  rotate_left
  · intro base hb0 hb2 hb3
    have h₁ : SmoothsTo D₁ D Fin.castSucc fun e => base e.castSucc.castSucc :=
      (D.smoothsTo_pinch _ (D.rot_ne _)).congr_base fun e he => by
        rcases Fin.eq_castSucc_or_eq_last e with ⟨j, rfl⟩ | rfl
        exacts [absurd ⟨j, rfl⟩ he, hb2]
    have h₂ : SmoothsTo D₂ D₁ Fin.castSucc fun e => base e.castSucc :=
      (D₁.smoothsTo_pinch _ (D₁.rot_ne _)).congr_base fun e he => by
        rcases Fin.eq_castSucc_or_eq_last e with ⟨j, rfl⟩ | rfl
        exacts [absurd ⟨j, rfl⟩ he, hb3]
    have h₃ : SmoothsTo (D₃.crossingChange p) D₂ Fin.castSucc base :=
      (D₂.smoothsTo_pinch_crossingChange _ (D₂.rot_ne _)).congr_base fun e he => by
        rcases Fin.eq_castSucc_or_eq_last (show Fin (D₂.numCrossings + 1) from e) with
          ⟨j, rfl⟩ | rfl
        exacts [absurd ⟨j, rfl⟩ he, hb0]
    exact h₃.trans (h₂.trans h₁ fun _ _ => rfl) fun _ _ => rfl
  · intro u i hu k h4 hk hk' hD
    exact isSelfMeet_twins_at D hi₁ hi₂ hi₃ u i hu k h4 hk hk' hD
  intro u i hu
  have hp : u p = decide ((0 : Fin 4).castSucc < i) := hu 0
  have hcc : u (g c) = decide ((1 : Fin 4).castSucc < i) := hu 1
  have hq₁ : u q₁.castSucc.castSucc = decide ((2 : Fin 4).castSucc < i) := hu 2
  have hq₂ : u q₂.castSucc = decide ((3 : Fin 4).castSucc < i) := hu 3
  -- the state of the diagram with two twins
  let u₂ : D₂.State := fun k => u k.castSucc
  let s₂ : D₂.State := if i = 0 then toggle u₂ c.castSucc.castSucc else u₂
  have same₃ : SameCircles s₂ (toggle (D := D₃) u p)
      (D₂.cornerPoint (c.castSucc.castSucc, i₃)) := by
    have he : (fun k : D₂.Crossing => toggle (D := D₃) u p k.castSucc) = u₂ :=
      funext fun k => toggle_of_ne (D := D₃) u (Fin.castSucc_ne_last k)
    by_cases h0 : i = 0
    · have h := sameCircles_corner_toggle D₂ c.castSucc.castSucc i₃ (toggle (D := D₃) u p)
        (by rw [show toggle (D := D₃) u p p = !u p from toggle_self u p, hp, h0]; rfl)
        (by rw [toggle_of_ne (D := D₃) u (Fin.castSucc_ne_last _), hi₃, show
              u (g c) = false by rw [hcc, h0]; rfl]; decide)
      rw [he] at h
      simpa only [s₂, if_pos h0] using h
    · have h := sameCircles_corner D₂ (c.castSucc.castSucc, i₃) (toggle (D := D₃) u p)
        (by
          rw [show toggle (D := D₃) u p p = !u p from toggle_self (D := D₃) u p, hp]
          exact (by decide : ∀ i : Fin 5, i ≠ 0 →
            (!decide ((0 : Fin 4).castSucc < i)) = false) i h0)
      rw [he] at h
      simpa only [s₂, if_neg h0] using h
  have hne₂ : ∀ k : D₂.Crossing, k ≠ c.castSucc.castSucc → s₂ k = u k.castSucc := fun k hk => by
    show (if i = 0 then toggle u₂ c.castSucc.castSucc else u₂) k = _
    split
    exacts [toggle_of_ne u₂ hk, rfl]
  have hq₁c : q₁.castSucc ≠ c.castSucc.castSucc := fun h =>
    Fin.castSucc_ne_last c (Fin.castSucc_injective _ h).symm
  have hq₂c : q₂ ≠ c.castSucc.castSucc := fun h => Fin.castSucc_ne_last _ h.symm
  -- the state of the diagram with one twin
  let u₁ : D₁.State := fun k => s₂ k.castSucc
  let s₁ : D₁.State := if i = 4 then toggle u₁ q₁ else u₁
  have h2 : SameCircles s₁ s₂ (D₁.cornerPoint (q₁, i₂)) := by
    by_cases h4 : i = 4
    · have h := sameCircles_corner_toggle D₁ q₁ i₂ s₂ (by rw [hne₂ _ hq₂c, hq₂, h4]; rfl)
        (by rw [hne₂ _ hq₁c, hq₁, hi₂, h4]; decide)
      simpa only [s₁, if_pos h4] using h
    · have h := sameCircles_corner D₁ (q₁, i₂) s₂ (by
        rw [hne₂ _ hq₂c, hq₂]
        exact (by decide : ∀ i : Fin 5, i ≠ 4 → decide ((3 : Fin 4).castSucc < i) = false) i h4)
      simpa only [s₁, if_neg h4] using h
  have hs₁ : ∀ k : D.Crossing, s₁ k.castSucc = s₂ k.castSucc.castSucc := fun k => by
    show (if i = 4 then toggle u₁ q₁ else u₁) k.castSucc = _
    split
    exacts [toggle_of_ne u₁ (Fin.castSucc_ne_last k), rfl]
  have hs₁q : s₁ q₁ = decide (i = 3) := by
    show (if i = 4 then toggle u₁ q₁ else u₁) q₁ = _
    by_cases h4 : i = 4
    · rw [if_pos h4, toggle_self, show u₁ q₁ = true by
        show s₂ q₁.castSucc = true
        rw [hne₂ _ hq₁c, hq₁, h4]; rfl, h4]
      rfl
    · rw [if_neg h4, show u₁ q₁ = decide ((2 : Fin 4).castSucc < i) by
        show s₂ q₁.castSucc = _
        rw [hne₂ _ hq₁c, hq₁]]
      exact (by decide : ∀ i : Fin 5, i ≠ 4 →
        decide ((2 : Fin 4).castSucc < i) = decide (i = 3)) i h4
  have hsc : s₁ c.castSucc = (decide ((1 : Fin 4).castSucc < i) || decide (i = 0)) := by
    rw [hs₁]
    show (if i = 0 then toggle u₂ c.castSucc.castSucc else u₂) c.castSucc.castSucc = _
    by_cases h0 : i = 0
    · rw [if_pos h0, toggle_self, show u₂ c.castSucc.castSucc = u (g c) from rfl, hcc, h0]
      rfl
    · rw [if_neg h0, show u₂ c.castSucc.castSucc = u (g c) from rfl, hcc, decide_eq_false h0,
        Bool.or_false]
  -- the state of the diagram
  have h1 : SameCircles (Function.update (fun e => u (g e)) c (twinBit i)) s₁
      (D.cornerPoint (c, i₁)) := by
    have he : ∀ e, e ≠ c → s₁ e.castSucc = u (g e) := fun e he => by
      rw [hs₁, hne₂ _ fun h => he (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))]
    by_cases h3 : i = 3
    · have hv : Function.update (fun e => u (g e)) c (twinBit i) =
          toggle (fun k => s₁ k.castSucc) c := funext fun e => by
        rcases eq_or_ne e c with rfl | hec
        · rw [Function.update_self, toggle_self, hsc, h3]; rfl
        · rw [Function.update_of_ne hec, toggle_of_ne _ hec, he e hec]
      rw [hv]
      exact sameCircles_corner_toggle D c i₁ s₁ (by rw [hs₁q, h3]; rfl)
        (by rw [hi₁, hsc, h3]; decide)
    · have hv : Function.update (fun e => u (g e)) c (twinBit i) = fun k => s₁ k.castSucc :=
        funext fun e => by
          rcases eq_or_ne e c with rfl | hec
          · rw [Function.update_self, hsc]
            exact (by decide : ∀ i : Fin 5, i ≠ 3 →
              twinBit i = (decide ((1 : Fin 4).castSucc < i) || decide (i = 0))) i h3
          · rw [Function.update_of_ne hec, he e hec]
      rw [hv]
      exact sameCircles_corner D (c, i₁) s₁ (by rw [hs₁q, decide_eq_false h3])
  exact ((h1.trans h2).trans same₃).trans (sameCircles_crossingChange D₃ p u)

end PD

end Diagram
