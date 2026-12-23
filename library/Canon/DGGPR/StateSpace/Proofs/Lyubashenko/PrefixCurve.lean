import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.LowerArc
import Canon.Lyubashenko.Proofs.MappingClass.Induction
import Canon.Lyubashenko.Proofs.MappingClass.ReversedOrientation
import Canon.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# The twist about the curve of a prefix

Let a homomorphism from the mapping class group of the standard surface take the twists about the
upper curves across the holes, the rims and the inner ovals to the meridians, loops and joining
curves of twists along handles.  Then it takes the twist about the lower curve across a hole to the
prefix of that handle, for either orientation of the surface.

## Main results

* `StatementNotions.DGGPR.map_prefixCurve`
-/

open Lyubashenko.MappingClass (HandleData negModEquiv isDehnTwist_negModEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.DGGPR

/-- The product there and back of the inverses is the inverse. -/
theorem thereBack_eq_inv {G H : Type*} [Group G] [Group H] (f : G →* H) {T : HandleData G}
    {T' : HandleData H} (hd : T'.d 1 = (f (T.d 1))⁻¹) {m : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → T'.b j = (f (T.b j))⁻¹)
    (ha : ∀ j, 1 ≤ j → j < m → T'.a j = (f (T.a j))⁻¹) :
    T'.thereBack m = (f (T.thereBack m))⁻¹ := by
  induction m with
  | zero => simp [HandleData.thereBack]
  | succ m ih =>
    have ih := ih (fun j h h' => hb j h (by omega)) fun j h h' => ha j h (by omega)
    cases m with
    | zero =>
      simp only [HandleData.thereBack, map_mul, hd, hb 1 le_rfl le_rfl, mul_inv_rev, mul_assoc]
    | succ m =>
      simp only [HandleData.thereBack, map_mul, ih, hb (m + 2) (by omega) le_rfl,
        ha (m + 1) (by omega) (by omega), mul_inv_rev, mul_assoc]

open Canon.StandardSurface Canon.HandlebodyProfile

variable {g k : ℕ} {o : Manifold.Orientation (𝓡 2) (Surface g)}

/-- There is one twist about a curve. -/
theorem isDehnTwist_unique (hg : 1 ≤ g) {c : Set (Surface g)}
    {s t : _root_.Surface.Mod o (∅ : Set (Surface g))} (hs : _root_.Surface.IsDehnTwist o ∅ c s)
    (ht : _root_.Surface.IsDehnTwist o ∅ c t) : s = t := by
  let Sg : _root_.Surface.ClosedOriented (Surface g) g := ⟨o, (closedOriented g).isOfType⟩
  have := Sg.isOfType.compactSpace
  exact inv_injective ((Sg.bijective_toHomeoMod hg).1
    (hs.isLeftDehnTwist.eq (Sg := Sg) ht.isLeftDehnTwist))

/-- The twist about the lower curve, for the orientation of the collar. -/
theorem thereBack_mul_of_eq (ho : o = leftOrientation g) (hg : 2 ≤ g)
    {T : HandleData (_root_.Surface.Mod o (∅ : Set (Surface g)))}
    (hd : ∀ j (hj : j < g), _root_.Surface.IsDehnTwist o ∅ (arcCurve g true hj).range (T.d (j + 1)))
    (hb : ∀ j < g, _root_.Surface.IsDehnTwist o ∅ (rimCircle g j) (T.b (j + 1)))
    (ha : ∀ j, j + 1 < g → _root_.Surface.IsDehnTwist o ∅ (gapOval g (j + 1)) (T.a (j + 1)))
    (hk : k < g) {s : _root_.Surface.Mod o (∅ : Set (Surface g))}
    (hs : _root_.Surface.IsDehnTwist o ∅ (arcCurve g false hk).range s) :
    T.thereBack (k + 1) * s = T.d (k + 1) * T.thereBack (k + 1) := by
  subst ho
  have := (closedOriented g).isOfType.compactSpace
  let f := _root_.Surface.toHomeoMod (leftOrientation g)
  let T' : HandleData (_root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g))) :=
    ⟨fun j => f (T.d j)⁻¹, fun j => f (T.b j)⁻¹, 1, fun j => f (T.a j)⁻¹, 1, 1, 1, 1⟩
  have h := hs.isLeftDehnTwist.eq (Sg := closedOriented g) (isLeftDehnTwist_arcCurve_false (T := T')
    hg (fun j hj => (hd j hj).isLeftDehnTwist) (fun j hj => (hb j hj).isLeftDehnTwist)
    (fun j hj => (ha j hj).isLeftDehnTwist) hk)
  rw [thereBack_eq_inv f (map_inv f _) (fun _ _ _ => map_inv f _)
    fun _ _ _ => map_inv f _] at h
  have hf : Function.Injective f := ((closedOriented g).bijective_toHomeoMod (by omega)).1
  have h' : s⁻¹ = (T.thereBack (k + 1))⁻¹ * (T.d (k + 1))⁻¹ * T.thereBack (k + 1) := by
    refine hf (h.trans ?_)
    rw [inv_inv, map_mul, map_mul, map_inv f (T.thereBack _)]
  rw [← inv_inv s, h']
  group

/-- The twist about the lower curve, for the opposite orientation. -/
theorem mul_thereBack_of_neg_eq (ho : -o = leftOrientation g) (hg : 2 ≤ g)
    {T : HandleData (_root_.Surface.Mod o (∅ : Set (Surface g)))}
    (hd : ∀ j (hj : j < g), _root_.Surface.IsDehnTwist o ∅ (arcCurve g true hj).range (T.d (j + 1)))
    (hb : ∀ j < g, _root_.Surface.IsDehnTwist o ∅ (rimCircle g j) (T.b (j + 1)))
    (ha : ∀ j, j + 1 < g → _root_.Surface.IsDehnTwist o ∅ (gapOval g (j + 1)) (T.a (j + 1)))
    (hk : k < g) {s : _root_.Surface.Mod o (∅ : Set (Surface g))}
    (hs : _root_.Surface.IsDehnTwist o ∅ (arcCurve g false hk).range s) :
    s * T.thereBack (k + 1) = T.thereBack (k + 1) * T.d (k + 1) := by
  let f := (negModEquiv o).toMonoidHom
  let T' : HandleData (_root_.Surface.Mod (-o) (∅ : Set (Surface g))) :=
    ⟨fun j => (f (T.d j))⁻¹, fun j => (f (T.b j))⁻¹, 1, fun j => (f (T.a j))⁻¹, 1, 1, 1, 1⟩
  have h := thereBack_mul_of_eq (T := T') ho hg (fun j hj => isDehnTwist_negModEquiv o (hd j hj))
    (fun j hj => isDehnTwist_negModEquiv o (hb j hj))
    (fun j hj => isDehnTwist_negModEquiv o (ha j hj)) hk (isDehnTwist_negModEquiv o hs)
  rw [thereBack_eq_inv f rfl (fun _ _ _ => rfl) fun _ _ _ => rfl] at h
  refine (negModEquiv o).injective (inv_injective ?_)
  simp only [map_mul, mul_inv_rev]
  exact h

/-- **The twist about the curve of a prefix.**  A homomorphism from the mapping class group that
takes the twists about the upper curves, rims and inner ovals to the meridians, loops and joining
curves of twists along handles takes the twist about the curve of a prefix to the prefix. -/
theorem map_prefixCurve {Q : Type*} [Group Q]
    (f : _root_.Surface.Mod o (∅ : Set (Surface g)) →* Q) {T : HandleData Q}
    (hT : T.IsHandleTwists g)
    (hd : ∀ j (hj : j < g), ∃ s, _root_.Surface.IsDehnTwist o ∅ (arcCurve g true hj).range s ∧
      f s = T.d (j + 1))
    (hb : ∀ j < g, ∃ s, _root_.Surface.IsDehnTwist o ∅ (rimCircle g j) s ∧ f s = T.b (j + 1))
    (ha : ∀ j, j + 1 < g → ∃ s, _root_.Surface.IsDehnTwist o ∅ (gapOval g (j + 1)) s ∧
      f s = T.a (j + 1))
    (hk : k < g) {s : _root_.Surface.Mod o (∅ : Set (Surface g))}
    (hs : _root_.Surface.IsDehnTwist o ∅ (arcCurve g (decide (k = 0)) hk).range s) :
    f s = T.e (k + 1) := by
  rcases k with _ | k
  · obtain ⟨t, ht, e⟩ := hd 0 hk
    rw [hT.e_one, ← e]
    exact congrArg f (isDehnTwist_unique hk hs ht)
  · choose d hd hd' using hd
    choose b hb hb' using hb
    choose a ha ha' using ha
    let R : HandleData (_root_.Surface.Mod o (∅ : Set (Surface g))) :=
      ⟨fun j => if h : j - 1 < g then d (j - 1) h else 1,
        fun j => if h : j - 1 < g then b (j - 1) h else 1, 1,
        fun j => if h : j - 1 + 1 < g then a (j - 1) h else 1, 1, 1, 1, 1⟩
    have hRd : ∀ j (hj : j < g), R.d (j + 1) = d j hj := fun j hj => dif_pos hj
    have hRb : ∀ j (hj : j < g), R.b (j + 1) = b j hj := fun j hj => dif_pos hj
    have hRa : ∀ j (hj : j + 1 < g), R.a (j + 1) = a j hj := fun j hj => dif_pos hj
    have hf : f (R.thereBack (k + 2)) = T.thereBack (k + 2) := by
      refine map_thereBack f ?_ (fun j h1 h2 => ?_) fun j h1 h2 => ?_
      · rw [hRd 0 (by omega), hd']
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hRb j (by omega), hb']
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hRa j (by omega), ha']
    obtain ⟨h1, h2, -⟩ := hT.swap (show 1 ≤ k + 2 by omega) hk
    have hfd : f (R.d (k + 2)) = T.d (k + 2) := by rw [hRd (k + 1) hk, hd']
    have hRd' : ∀ j (hj : j < g), _root_.Surface.IsDehnTwist o ∅ (arcCurve g true hj).range
      (R.d (j + 1)) := fun j hj => hRd j hj ▸ hd j hj
    have hRb' : ∀ j < g, _root_.Surface.IsDehnTwist o ∅ (rimCircle g j) (R.b (j + 1)) :=
      fun j hj => hRb j hj ▸ hb j hj
    have hRa' : ∀ j, j + 1 < g → _root_.Surface.IsDehnTwist o ∅ (gapOval g (j + 1))
      (R.a (j + 1)) := fun j hj => hRa j hj ▸ ha j hj
    have := (closedOriented g).isOfType.connectedSpace
    rcases o.eq_or_eq_neg (leftOrientation g) with ho | ho
    · have h := congrArg f (thereBack_mul_of_eq ho (by omega) hRd' hRb' hRa' hk hs)
      rw [map_mul, map_mul, hf, hfd, ← h2] at h
      exact mul_left_cancel h
    · have h := congrArg f (mul_thereBack_of_neg_eq (by rw [ho, Manifold.Orientation.neg_neg])
        (by omega) hRd' hRb' hRa' hk hs)
      rw [map_mul, map_mul, hf, hfd, h1] at h
      exact mul_right_cancel h

end StatementNotions.DGGPR

end
