import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Parts
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Tie
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Exists

/-!
# The classes of a frame are compatible

Each class of a frame has one leg and no negative corner, and only zero has shear zero among the
vectors supported on it. Of two classes one has no shear on the edges of the other, so along the
positive words of the latter nothing moves and the two do not cross: they are compatible.

## Main results

* `compatible_of_shear_eq_zero`: compatibility with a point without shear on the support.
* `IsBand.oneLeg`, `IsFrame.oneLeg_node`: the legs of the classes.
* `IsFrame.hasNonnegCorners`, `IsFrame.eq_zero_of_shear_eq_zero`: corners and rigidity.
* `IsFrame.compatible`: the classes do not cross.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph StableChart AtomicX Stable

variable {E : Type*}

namespace Branch

variable {t : Branch E} {d : E × Bool}

/-- An edge between the vertices of a branch goes to a child of one of its nodes. -/
theorem exists_part_of_mem_stems {k : E} (hk : k ∈ t.stems) :
    ∃ (q x y : E × Bool) (tx ty : Branch E),
      (q, Branch.node x y tx ty) ∈ t.parts d ∧ (k = x.1 ∨ k = y.1) := by
  induction t generalizing d with
  | loop l => simp [stems] at hk
  | band a b h => simp [stems] at hk
  | node x y t₁ t₂ ih₁ ih₂ =>
    simp only [stems, List.mem_cons, List.mem_append] at hk
    rcases hk with rfl | rfl | hk | hk
    · exact ⟨d, x, y, t₁, t₂, List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨d, x, y, t₁, t₂, List.mem_cons_self, Or.inr rfl⟩
    · obtain ⟨q, x', y', tx, ty, h, h'⟩ := ih₁ (d := x) hk
      exact ⟨q, x', y', tx, ty, List.mem_cons_of_mem _ (List.mem_append_left _ h), h'⟩
    · obtain ⟨q, x', y', tx, ty, h, h'⟩ := ih₂ (d := y) hk
      exact ⟨q, x', y', tx, ty, List.mem_cons_of_mem _ (List.mem_append_right _ h), h'⟩

/-- The edges of a part occur once. -/
theorem nodup_part (hn : (d.1 :: t.stems).Nodup) {q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ t.parts d) : (q.1 :: s.stems).Nodup := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at hs
  | band a b h =>
    obtain ⟨rfl, rfl⟩ : q = d ∧ s = .band a b h := by simpa [Branch.parts] using hs
    exact hn
  | node x y t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · obtain ⟨rfl, rfl⟩ : q = d ∧ s = .node x y t₁ t₂ := by simpa using e
      exact hn
    all_goals
      simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
        not_or] at hn
      obtain ⟨-, ⟨-, h1, h2⟩, ⟨h3, h4⟩, n1, n2, -⟩ := hn
    · exact ih₁ (List.nodup_cons.2 ⟨h1, n1⟩) hs
    · exact ih₂ (List.nodup_cons.2 ⟨h4, n2⟩) hs

end Branch

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- A band class has no negative corner. -/
theorem _root_.ConjectureProofs.FGDuality.IsBand.hasNonnegCorners {z₀ z₁ : E}
    (hb : IsBand Γ z₀ z₁) :
    HasNonnegCorners Γ (bandClass z₀ z₁) := fun f => by
  have hne := hb.ne
  have h1 : f.1 = z₁ → (Γ.rot f).1 = z₀ := fun h => by
    rw [show f = (z₁, f.2) from Prod.ext h rfl]
    exact hb.rot_fst _
  have h0 : f.1 = z₀ → (Γ.rot (Γ.rot f)).1 = z₁ := fun h => by
    obtain ⟨j, hj⟩ := hb.exists_rot_eq f.2
    rw [show f = (z₀, f.2) from Prod.ext h rfl, ← hj, Γ.rot_rot_rot]
  simp only [bandClass, Pi.add_apply, Pi.single_apply]
  by_cases e1 : f.1 = z₁
  · rw [e1, h1 e1]
    simp only [hne, hne.symm, if_true, if_false]
    split_ifs <;> omega
  by_cases e0 : f.1 = z₀
  · rw [e0, h0 e0]
    simp only [hne, hne.symm, if_true, if_false]
    split_ifs <;> omega
  simp only [if_neg e1, if_neg e0]
  split_ifs <;> omega

/-- The class of a branch has no negative corner and one at least two at the head of the edge
above it. -/
theorem Branch.corner_le {L : List (E × E)} (hL : IsBands Γ L) {t : Branch E} {d : E × Bool}
    (ht : t.Hangs Γ d) (hb : t.OnBands L) (hd : IsOffBands L d.1) (hn : (d.1 :: t.stems).Nodup)
    (f : E × Bool) :
    t.vec f.1 + (if f = otherEnd d then 2 else 0) ≤
      t.vec (Γ.rot f).1 + t.vec (Γ.rot (Γ.rot f)).1 := by
  induction t generalizing d with
  | loop l => exact hb.elim
  | band a b h =>
    have hband := hL.2 _ hb
    obtain ⟨e1, e2, -⟩ := ht
    obtain ⟨n0, n1⟩ := hd _ hb
    split_ifs with hf
    · subst hf
      have hab : b.1 ≠ a.1 := hband.ne
      rw [e1, e2]
      simp [Branch.vec, show (otherEnd d).1 = d.1 from rfl, n0, n1, hab, hab.symm]
    · have hc := hband.hasNonnegCorners f
      simp only [bandClass, Pi.add_apply] at hc
      simp only [Branch.vec, Pi.add_apply]
      omega
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
    obtain ⟨⟨o1, o2⟩, b1, b2⟩ := hb
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
      not_or] at hn
    obtain ⟨⟨k1, k2, -, -⟩, ⟨k3, k4, -⟩, ⟨-, k5⟩, n1, n2, -⟩ := hn
    have i1 := ih₁ g1 b1 o1 (List.nodup_cons.2 ⟨k4, n1⟩)
    have i2 := ih₂ g2 b2 o2 (List.nodup_cons.2 ⟨k5, n2⟩)
    simp only [Branch.vec, two_nsmul, Pi.add_apply, Pi.single_apply]
    have o : ∀ p : E × Bool, f.1 = p.1 → f = p ∨ f = otherEnd p := by
      rintro ⟨e, i⟩ (rfl : f.1 = e)
      obtain ⟨g, j⟩ := f
      cases i <;> cases j <;> simp [otherEnd]
    by_cases hf : f = otherEnd d
    · subst hf
      have hfd : (otherEnd d).1 = d.1 := rfl
      rw [e1, e2] at i1 i2 ⊢
      rw [hfd] at i1 i2 ⊢
      simp only [if_neg k1, if_neg k2, if_true, if_neg k3, if_neg (Ne.symm k3)]
      split_ifs at i1 i2 ⊢ <;> omega
    simp only [if_neg hf]
    by_cases f1 : f.1 = p₁.1
    · rcases o p₁ f1 with rfl | rfl
      · rw [e2] at i1 i2 ⊢
        simp only [if_neg k3, if_neg (Ne.symm k3), if_true] at i1 i2 ⊢
        split_ifs at i1 i2 ⊢ <;> omega
      · simp only [show (otherEnd p₁).1 = p₁.1 from rfl, if_true, if_neg k3] at i1 i2 ⊢
        split_ifs at i1 i2 ⊢ <;> omega
    by_cases f2 : f.1 = p₂.1
    · rcases o p₂ f2 with rfl | rfl
      · rw [show Γ.rot (Γ.rot f) = p₁ by rw [e3, e1]] at i1 i2 ⊢
        simp only [if_neg k3, if_neg (Ne.symm k3), if_true] at i1 i2 ⊢
        split_ifs at i1 i2 ⊢ <;> omega
      · simp only [show (otherEnd p₂).1 = p₂.1 from rfl, if_true, if_neg (Ne.symm k3)] at i1 i2 ⊢
        split_ifs at i1 i2 ⊢ <;> omega
    simp only [if_neg f1, if_neg f2]
    split_ifs at i1 i2 ⊢ <;> omega

variable [Fintype E]

/-- The shear of a band class: twice the second edge minus the first. -/
theorem _root_.ConjectureProofs.FGDuality.IsBand.shear_bandClass_eq_sub {z₀ z₁ : E}
    (hb : IsBand Γ z₀ z₁) :
    shear Γ (bandClass z₀ z₁) = (2 : ℤ) • (Pi.single z₁ 1 - Pi.single z₀ 1) := by
  obtain ⟨i, hi⟩ : ∃ i, Γ.rot (z₁, false) = (z₀, i) := ⟨_, Prod.ext (hb.rot_fst false) rfl⟩
  have hi' : Γ.rot (z₁, true) = otherEnd (z₀, i) := by
    refine Prod.ext (hb.rot_fst true) (Bool.eq_not.2 fun e => ?_)
    have : Γ.rot (z₁, true) = Γ.rot (z₁, false) := by
      rw [hi]
      exact Prod.ext (hb.rot_fst true) e
    simpa using Γ.rot.injective this
  have s0 := Stable.shear_single (Γ := Γ) ((z₀, i) : E × Bool)
  have s1 := Stable.shear_single (Γ := Γ) ((z₁, false) : E × Bool)
  rw [show otherEnd ((z₁, false) : E × Bool) = (z₁, true) from rfl, hi, hi',
    show (otherEnd ((z₀, i) : E × Bool)).1 = z₀ from rfl] at s1
  rw [← hi', ← hi, Γ.rot_rot_rot, Γ.rot_rot_rot] at s0
  rw [show (Γ.rot (z₁, false)).1 = z₀ from hb.rot_fst false] at s0
  simp only [hi, hi'] at s0
  rw [bandClass, shear_add, s0, s1]
  module

/-- The leg of a band class. -/
theorem _root_.ConjectureProofs.FGDuality.IsBand.oneLeg {z₀ z₁ : E} (hb : IsBand Γ z₀ z₁) :
    OneLeg Γ (bandClass z₀ z₁) (z₁, false) 2 := by
  refine ⟨hb.not_isLoop, two_pos, fun e => ?_⟩
  rw [hb.shear_bandClass_eq_sub, show otherEnd ((z₁, false) : E × Bool) = (z₁, true) from rfl,
    hb.rot_fst]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **A point with one leg is compatible with every point without shear on its support.** -/
theorem compatible_of_shear_eq_zero {a b : E → ℤ} {u : E × Bool} {M : ℤ} (h : OneLeg Γ a u M)
    (ha : HasNonnegCorners Γ a) (hb : ∀ e, a e ≠ 0 → shear Γ b e = 0) : Compatible Γ a b := by
  have key : ∀ (w : List E) {Γ : TrivalentRibbonGraph E} {a x : E → ℤ}, HasNonnegCorners Γ a →
      PosWord Γ a w → (∀ e, a e ≠ 0 → x e = 0) →
      tropXChart Γ x w = x ∧ pairing (tropAChart Γ a w) x = pairing a x := by
    intro w
    induction w with
    | nil => exact fun _ _ _ => ⟨rfl, rfl⟩
    | cons k w ih =>
      intro Γ a x ha ⟨hk, hpos, hw⟩ hx
      have hxk : x k = 0 := hx k fun h0 => by
        rw [shear_eq_zero_of_apply_eq_zero ha h0] at hpos
        exact lt_irrefl _ hpos
      have hX : tropXFlip Γ k x = x := funext fun e => by
        rcases eq_or_ne e k with rfl | he
        · rw [tropXFlip_self Γ e hk, hxk, neg_zero]
        · rw [tropXFlip_apply Γ k hk x e he, hxk]
          simp
      have hpair : pairing (tropAFlip Γ k a) x = pairing a x := Finset.sum_congr rfl fun e _ => by
        rcases eq_or_ne e k with rfl | he
        · simp [hxk]
        · rw [tropAFlip_of_ne Γ k a e he]
      have hx' : ∀ e, tropAFlip Γ k a e ≠ 0 → x e = 0 := fun e he => by
        rcases eq_or_ne e k with rfl | hek
        · exact hxk
        · exact hx e (tropAFlip_of_ne Γ k a e hek ▸ he)
      obtain ⟨h1, h2⟩ := ih (ha.flip hk) hw hx'
      exact ⟨by rw [tropXChart, hX]; exact h1, h2.trans hpair⟩
  have hP : pairing a (shear Γ b) = 0 := Finset.sum_eq_zero fun e _ => by
    by_cases h0 : a e = 0
    · simp [h0]
    · simp [hb e h0]
  have hl : LeftRightNonneg Γ (shear Γ a) (shear Γ b) := h.leftRightNonneg fun w hw => by
    obtain ⟨h1, h2⟩ := key w ha hw hb
    rw [h1, h2]
  exact ⟨hl, (leftRightNonneg_iff_rightLeftNonpos Γ _ _).2
    (rightLeftNonpos_of_pairing_eq_zero (ATropicalPoint.ofCoord a : ATropicalPoint Γ) hl hP), hP⟩

namespace IsFrame

variable {L : List (E × E)} {T : List (Tree E)} {N : (E → ℤ) → Prop}

omit [Fintype E] in
/-- The edges of a part of a frame occur once. -/
theorem nodup_part (hF : IsFrame Γ L T N) {q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ parts T) : (q.1 :: s.stems).Nodup := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.1 hs
  have hn := (List.nodup_flatMap.1 hF.nodup).1 c hc
  rcases List.mem_append.1 hs with h | h
  · exact Branch.nodup_part (hn.sublist ((List.sublist_append_left _ _).cons_cons _)) h
  · exact Branch.nodup_part (d := otherEnd c.root)
      (hn.sublist ((List.sublist_append_right _ _).cons_cons _)) h

omit [Fintype E] in
/-- A class is that of a node or of a band. -/
theorem classes_cases (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) :
    (∃ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ parts T ∧
      v = (Branch.node x y tx ty).vec) ∨ ∃ p ∈ L, v = bandClass p.1 p.2 := by
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨⟨q, s⟩, hs, rfl⟩ := List.mem_map.1 hv
    obtain ⟨-, hb, -⟩ := hF.part hs
    cases s with
    | loop l => exact hb.elim
    | band a b h => exact Or.inr ⟨_, hb, add_comm _ _⟩
    | node x y tx ty => exact Or.inl ⟨q, x, y, tx, ty, hs, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact Or.inr ⟨p, hp, rfl⟩

/-- **The leg of the class of a node.** -/
theorem oneLeg_node (hF : IsFrame Γ L T N) {q x y : E × Bool} {tx ty : Branch E}
    (hs : (q, Branch.node x y tx ty) ∈ parts T) :
    OneLeg Γ (Branch.node x y tx ty).vec (otherEnd x) 2 := by
  obtain ⟨ht, ⟨⟨ox, -⟩, hbx, -⟩, -⟩ := hF.part hs
  have hn := hF.nodup_part hs
  simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨-, ⟨hxy, hxt, -⟩, -⟩ := hn
  refine ⟨fun hl => ?_, two_pos, fun e => ?_⟩
  · obtain ⟨⟨-, e2, -⟩, gx, -⟩ := ht
    rcases (Reversal.isLoop_iff_rot Γ x).1 hl with h | h
    · rw [e2] at h
      exact hxy (congrArg Prod.fst h).symm
    · cases tx with
      | loop l => exact hbx
      | band a b c =>
        obtain ⟨r, -⟩ := gx
        rw [r] at h
        exact (ox _ hbx).2 (congrArg Prod.fst h).symm
      | node a b u v =>
        obtain ⟨⟨r, -⟩, -⟩ := gx
        rw [r] at h
        exact hxt (by simp [Branch.stems, h])
  · rw [shear_vec ht, show (otherEnd x).1 = x.1 from rfl, otherEnd_otherEnd_eq, ht.1.2.1]
    simp only [tie, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Every class has a leg. -/
theorem exists_oneLeg (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) :
    ∃ u, OneLeg Γ v u 2 := by
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p, hp, rfl⟩
  exacts [⟨_, hF.oneLeg_node hs⟩, ⟨_, (hF.bands.2 p hp).oneLeg⟩]

omit [Fintype E] in
/-- **The classes have no negative corner.** -/
theorem hasNonnegCorners (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) :
    HasNonnegCorners Γ v := by
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ht, hb, hq⟩ := hF.part hs
    intro f
    have := Branch.corner_le hF.bands ht hb hq (hF.nodup_part hs) f
    split_ifs at this <;> omega
  · exact (hF.bands.2 p hp).hasNonnegCorners

/-- A vector without shear that vanishes off the bands is zero. -/
theorem eq_zero_of_isOffBands (hF : IsFrame Γ L T N) {x : E → ℤ}
    (hx : ∀ e, IsOffBands L e → x e = 0) (hs : shear Γ x = 0) : x = 0 := by
  funext e
  by_cases he : IsOffBands L e
  · exact hx e he
  simp only [IsOffBands, not_forall, not_and_or, not_not] at he
  obtain ⟨p, hp, he⟩ := he
  have hb := hF.bands.2 p hp
  obtain ⟨h1, h0⟩ := hb.shear_eq x
  have l0 : ∀ i, x (Γ.rot (Γ.rot (p.2, i))).1 = 0 := fun i => by
    have : Γ.rot (p.2, i) = (p.1, (Γ.rot (p.2, i)).2) := Prod.ext (hb.rot_fst i) rfl
    rw [this]
    exact hx _ (hF.bands.leg_isOffBands hp _)
  rw [pairing_beforeEnds, l0, l0, hs, Pi.zero_apply] at h1 h0
  rcases he with rfl | rfl <;> simp only [Pi.zero_apply] <;> omega

/-- **Only zero has shear zero among the vectors supported on a class.** -/
theorem eq_zero_of_shear_eq_zero (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T)
    {z : E → ℤ} (hz : ∀ e, v e = 0 → z e = 0) (hs : shear Γ z = 0) : z = 0 := by
  refine hF.eq_zero_of_isOffBands (fun e he => ?_) hs
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hn, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ht, hb, hq⟩ := hF.part hn
    have key : ∀ {t : Branch E} {d : E × Bool}, t.Hangs Γ d → z d.1 = 0 →
        ∀ k ∈ t.stems, z k = 0 := by
      intro t
      induction t with
      | loop l => simp [Branch.stems]
      | band a b h => simp [Branch.stems]
      | node x₁ x₂ t₁ t₂ ih₁ ih₂ =>
        intro d ht hd
        have perp : ∀ a : E → ℤ, pairing z (shear Γ a) = 0 := fun a => by
          rw [pairing_shear_comm, hs, pairing_zero_right, neg_zero]
        have hperp : ∀ {t : Branch E} {d : E × Bool}, t.Hangs Γ d → pairing z (tie t) = 0 :=
          fun {t _} ht => by
            have h := perp t.vec
            rw [shear_vec ht, pairing_smul_right] at h
            omega
        have h1 := hperp ht
        have h2 := perp (tie (Branch.node x₁ x₂ t₁ t₂))
        rw [shear_tie_node ht, two_nsmul] at h2
        simp only [pairing_add_right, pairing_sub_right, pairing_single, mul_one,
          hperp ht.2.1, hperp ht.2.2] at h2
        rw [tie, pairing_sub_right, pairing_single, pairing_single, mul_one, mul_one] at h1
        have hx1 : z x₁.1 = 0 := by omega
        have hx2 : z x₂.1 = 0 := by omega
        intro k hk
        simp only [Branch.stems, List.mem_cons, List.mem_append] at hk
        rcases hk with rfl | rfl | hk | hk
        exacts [hx1, hx2, ih₁ ht.2.1 hx1 k hk, ih₂ ht.2.2 hx2 k hk]
    have hnd := (List.nodup_cons.1 (hF.nodup_part hn)).1
    by_cases hmem : e ∈ (Branch.node x y tx ty).stems
    · exact key ht (hz _ (vec_eq_zero hb hq hnd)) e hmem
    · exact hz e (vec_eq_zero hb he hmem)
  · obtain ⟨n0, n1⟩ := he p hp
    exact hz e (by simp [bandClass, n0, n1])

/-- **The classes of a frame are compatible.** -/
theorem compatible (hF : IsFrame Γ L T N) {v w : E → ℤ} (hv : v ∈ classes L T)
    (hw : w ∈ classes L T) : Compatible Γ v w := by
  -- a band class with any class
  have hband : ∀ {p : E × E} {w : E → ℤ}, p ∈ L → w ∈ classes L T →
      Compatible Γ (bandClass p.1 p.2) w := by
    intro p w hp hw
    by_cases heq : bandClass p.1 p.2 = w
    · exact heq ▸ compatible_self Γ _
    refine compatible_of_shear_eq_zero (hF.bands.2 p hp).oneLeg
      (hF.bands.2 p hp).hasNonnegCorners fun e he => ?_
    have hep : p.1 = e ∨ p.2 = e := by
      by_contra h
      rw [not_or] at h
      exact he (by simp [bandClass, Ne.symm h.1, Ne.symm h.2])
    rcases hF.classes_cases hw with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p', hp', rfl⟩
    · obtain ⟨ht, ⟨⟨ox, oy⟩, -⟩, -⟩ := hF.part hs
      obtain ⟨x0, x1⟩ := ox p hp
      obtain ⟨y0, y1⟩ := oy p hp
      rw [shear_vec ht]
      rcases hep with rfl | rfl <;> simp [tie, Ne.symm x0, Ne.symm x1, Ne.symm y0, Ne.symm y1]
    · rw [(hF.bands.2 p' hp').shear_bandClass_eq_sub]
      have hne : ∀ k, (k = p.1 ∨ k = p.2) → k ≠ p'.1 ∧ k ≠ p'.2 := fun k hk => by
        rw [← not_or]
        intro hk'
        exact heq (by
          rw [hF.bands.eq_of_mem hp hp' (by
            rcases hk with rfl | rfl <;> rcases hk' with h | h <;> tauto)])
      obtain ⟨h0, h1⟩ := hne e (hep.imp Eq.symm Eq.symm)
      simp [h0, h1]
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p, hp, rfl⟩
  swap
  · exact hband hp hw
  rcases hF.classes_cases hw with ⟨q', x', y', tx', ty', hs', rfl⟩ | ⟨p, hp, rfl⟩
  swap
  · exact (hband hp hv).symm
  -- the shear of a node vanishes on another one unless the latter has a child edge of it
  have zero : ∀ {q x y q' x' y' : E × Bool} {tx ty tx' ty' : Branch E},
      (q, Branch.node x y tx ty) ∈ parts T → (q', Branch.node x' y' tx' ty') ∈ parts T →
      x'.1 ∉ (Branch.node x y tx ty).stems → y'.1 ∉ (Branch.node x y tx ty).stems →
      Compatible Γ (Branch.node x y tx ty).vec (Branch.node x' y' tx' ty').vec := by
    intro q x y q' x' y' tx ty tx' ty' hs hs' hx' hy'
    obtain ⟨-, hb, -⟩ := hF.part hs
    obtain ⟨ht', ⟨⟨ox, oy⟩, -⟩, -⟩ := hF.part hs'
    refine compatible_of_shear_eq_zero (hF.oneLeg_node hs)
      (hF.hasNonnegCorners (List.mem_append_left _ (List.mem_map.2 ⟨_, hs, rfl⟩))) fun e he => ?_
    have hne : e ≠ x'.1 ∧ e ≠ y'.1 := by
      by_contra hcon
      rcases not_and_or.1 hcon with h | h <;> rw [not_not] at h <;> subst h
      exacts [he (vec_eq_zero hb ox hx'), he (vec_eq_zero hb oy hy')]
    rw [shear_vec ht']
    simp [tie, hne.1, hne.2]
  by_cases hin : x'.1 ∉ (Branch.node x y tx ty).stems ∧ y'.1 ∉ (Branch.node x y tx ty).stems
  · exact zero hs hs' hin.1 hin.2
  obtain ⟨k, hk, hkm⟩ : ∃ k, (k = x'.1 ∨ k = y'.1) ∧ k ∈ (Branch.node x y tx ty).stems := by
    rcases not_and_or.1 hin with h | h
    exacts [⟨_, Or.inl rfl, not_not.1 h⟩, ⟨_, Or.inr rfl, not_not.1 h⟩]
  obtain ⟨q'', x'', y'', tx'', ty'', hs'', hk''⟩ := Branch.exists_part_of_mem_stems (d := q) hkm
  have hsub : (Branch.node x y tx ty).parts q ⊆ parts T := by
    obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.1 hs
    intro z hz
    refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
    rcases List.mem_append.1 hcs with h | h
    exacts [List.mem_append_left _ (Branch.parts_trans h hz),
      List.mem_append_right _ (Branch.parts_trans h hz)]
  rw [hF.node_unique (hsub hs'') hs' hk'' hk, Branch.parts, List.mem_cons] at hs''
  rcases hs'' with h | h
  · obtain ⟨-, h⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    exact h ▸ compatible_self Γ _
  obtain ⟨ht, ⟨-, hbx, hby⟩, -⟩ := hF.part hs
  have hn := (List.nodup_cons.1 (hF.nodup_part hs)).2
  simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨-, hx1, hx2⟩, ⟨hy1, hy2⟩, -⟩ := hn
  refine (zero hs' hs ?_ ?_).symm <;> intro hm <;> rcases List.mem_append.1 h with h | h
  · exact hx1 ((Branch.part_spec ht.2.1 hbx h).2.2.1.subset hm)
  · exact hx2 ((Branch.part_spec ht.2.2 hby h).2.2.1.subset hm)
  · exact hy1 ((Branch.part_spec ht.2.1 hbx h).2.2.1.subset hm)
  · exact hy2 ((Branch.part_spec ht.2.2 hby h).2.2.1.subset hm)

end IsFrame

end ConjectureProofs.FGDuality.Cut
