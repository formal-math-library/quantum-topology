/-
Changes of basis of bands that commute with all crossings.
-/
import Canon.Lemmas.ColoredJones.Tail.BandKernel
import Canon.Lemmas.ColoredJones.Tail.FusionStep

/-!
# Maps of bands

A matrix from the states of one band to those of another is a band map when it commutes with the
crossings under and over every band and preserves the charge.  The fusion matrices are band maps,
and so are their products with further strands on the right.

## Main definitions

* `Diagram.PD.IsBandMap`: a matrix between bands that commutes with every crossing.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

variable (η A φ) in
/-- A matrix between two bands that commutes with the crossings under and over every band and
preserves the charge. -/
structure IsBandMap (L L' : List ℕ) (F : BandState L → BandState L' → R) : Prop where
  under : ∀ pos M u v t y, ∑ x, bandKernel η A φ pos L M u v x y * F x t =
    ∑ w, F u w * bandKernel η A φ pos L' M w v t y
  over : ∀ pos M u v x t, ∑ y, bandKernel η A φ pos M L u v x y * F y t =
    ∑ w, F v w * bandKernel η A φ pos M L' u w x t
  charge : ∀ u t, bandCharge L u ≠ bandCharge L' t → F u t = 0

/-- Four sums in another order. -/
theorem sum_comm_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm,
    sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

/-- A band of one strand crosses as that strand. -/
theorem bandKernel_singleton_left (pos : Bool) (i : ℕ) (M : List ℕ) (u x : BandState [i])
    (v y : BandState M) :
    bandKernel η A φ pos [i] M u v x y = strandKernel η A φ pos i M u.1 v x.1 y := by
  cases pos <;> simp [bandKernel]

/-- Crossing the empty band changes nothing. -/
theorem bandKernel_nil_right (pos : Bool) : ∀ (L : List ℕ) (u x : BandState L) (v y : BandState []),
    bandKernel η A φ pos L [] u v x y = if u = x then 1 else 0
  | [], _, _, _, _ => by simp [bandKernel]
  | i :: L, u, x, v, y => by
    cases pos <;> simp [bandKernel, strandKernel, bandKernel_nil_right _ L, Prod.ext_iff, ite_and]
    · split_ifs <;> rfl

/-- The crossing of a band under a band, split off the left strand of the over band. -/
theorem bandKernel_cons_right (pos : Bool) (l : ℕ) (M : List ℕ) :
    ∀ (L : List ℕ) (u x : BandState L) (v y : BandState (l :: M)),
      bandKernel η A φ pos L (l :: M) u v x y = ∑ c : BandState L,
        cond pos
          (bandKernel η A φ pos L [l] u (v.1, ()) c (y.1, ()) *
            bandKernel η A φ pos L M c v.2 x y.2)
          (bandKernel η A φ pos L M u v.2 c y.2 *
            bandKernel η A φ pos L [l] c (v.1, ()) x (y.1, ()))
  | [], u, x, v, y => by
    cases pos <;> simp [bandKernel, Prod.ext_iff, ite_and]
    · split_ifs <;> rfl
  | i :: L, u, x, v, y => by
    have ih := bandKernel_cons_right pos l M L
    cases pos
    · simp only [bandKernel, strandKernel, cond_false, ih, Fintype.sum_prod_type,
        Fintype.sum_unique, mul_sum, sum_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        one_mul, sum_ite_eq, mem_univ, if_true]
      rw [sum_comm_four]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    · simp only [bandKernel, strandKernel, cond_true, ih, Fintype.sum_prod_type,
        Fintype.sum_unique, mul_sum, sum_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        one_mul, sum_ite_eq', mem_univ, if_true]
      rw [sum_comm_four]
      refine (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm).trans ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring

/-- A matrix that commutes with the crossings under and over every single strand and preserves
the charge is a band map. -/
theorem isBandMap_of_single {L L' : List ℕ} {F : BandState L → BandState L' → R}
    (hu : ∀ pos l u (v : BandState [l]) t y, ∑ x, bandKernel η A φ pos L [l] u v x y * F x t =
      ∑ w, F u w * bandKernel η A φ pos L' [l] w v t y)
    (ho : ∀ pos l (u : BandState [l]) v x t, ∑ y, bandKernel η A φ pos [l] L u v x y * F y t =
      ∑ w, F v w * bandKernel η A φ pos [l] L' u w x t)
    (hc : ∀ u t, bandCharge L u ≠ bandCharge L' t → F u t = 0) :
    IsBandMap η A φ L L' F where
  charge := hc
  under pos M := by
    induction M with
    | nil =>
      intro u v t y
      simp [bandKernel_nil_right]
    | cons l M ih =>
      intro u v t y
      simp only [bandKernel_cons_right pos l M, sum_mul, mul_sum]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      cases pos
      · simp only [cond_false, mul_assoc, ← mul_sum, hu]
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul, ih, sum_mul]
      · simp only [cond_true, mul_assoc, ← mul_sum, ih]
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul, hu, sum_mul]
  over pos M := by
    induction M with
    | nil =>
      intro u v x t
      simp [bandKernel]
    | cons i M ih =>
      intro u v x t
      have ho' : ∀ a v b t, ∑ y, strandKernel η A φ pos i L a v b y * F y t =
          ∑ w, F v w * strandKernel η A φ pos i L' a w b t := fun a v b t => by
        simpa only [bandKernel_singleton_left] using ho pos i (a, ()) v (b, ()) t
      simp only [bandKernel, sum_mul, mul_sum]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      cases pos
      · simp only [cond_false, mul_assoc, ← mul_sum, ih]
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul, ho', sum_mul]
      · simp only [cond_true, mul_assoc, ← mul_sum, ho']
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul, ih, sum_mul]

/-- A band map of two strands to one, with further strands on the right left alone. -/
def BandState.extend {a b e : ℕ} (t : List ℕ) (F : BandState [a, b] → BandState [e] → R)
    (u : BandState (a :: b :: t)) (w : BandState (e :: t)) : R :=
  if u.2.2 = w.2 then F (u.1, u.2.1, ()) (w.1, ()) else 0

/-- Crossing a band strand by strand. -/
theorem bandKernel_cons (pos : Bool) (i : ℕ) (L M : List ℕ) (u x : BandState (i :: L))
    (v y : BandState M) :
    bandKernel η A φ pos (i :: L) M u v x y = ∑ c : BandState M,
      cond pos
        (bandKernel η A φ pos L M u.2 v x.2 c *
          bandKernel η A φ pos [i] M (u.1, ()) c (x.1, ()) y)
        (bandKernel η A φ pos [i] M (u.1, ()) v (x.1, ()) c *
          bandKernel η A φ pos L M u.2 c x.2 y) := by
  simp only [bandKernel_singleton_left]
  rfl

/-- A sum over the states of one strand. -/
theorem sum_bandState_singleton {a : ℕ} (g : BandState [a] → R) :
    ∑ x, g x = ∑ x0, g (x0, ()) := by
  simp [Fintype.sum_prod_type]

/-- A sum over the states of two strands. -/
theorem sum_bandState_pair {a b : ℕ} (g : BandState [a, b] → R) :
    ∑ x, g x = ∑ x0, ∑ x1, g (x0, x1, ()) := by
  simp [Fintype.sum_prod_type]

/-- A band splits off its first two strands on the left. -/
theorem bandKernel_cons_cons (pos : Bool) (a b : ℕ) (t M : List ℕ) (u x : BandState (a :: b :: t))
    (v y : BandState M) :
    bandKernel η A φ pos (a :: b :: t) M u v x y = ∑ c : BandState M,
      cond pos
        (bandKernel η A φ pos t M u.2.2 v x.2.2 c *
          bandKernel η A φ pos [a, b] M (u.1, u.2.1, ()) c (x.1, x.2.1, ()) y)
        (bandKernel η A φ pos [a, b] M (u.1, u.2.1, ()) v (x.1, x.2.1, ()) c *
          bandKernel η A φ pos t M u.2.2 c x.2.2 y) := by
  cases pos
  · simp only [bandKernel, cond_false, mul_sum, sum_mul, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [bandKernel, cond_true, mul_sum, sum_mul, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A band splits off its first two strands on the right. -/
theorem bandKernel_cons_cons_right (pos : Bool) (a b : ℕ) (t M : List ℕ) (u x : BandState M)
    (v y : BandState (a :: b :: t)) :
    bandKernel η A φ pos M (a :: b :: t) u v x y = ∑ c : BandState M,
      cond pos
        (bandKernel η A φ pos M [a, b] u (v.1, v.2.1, ()) c (y.1, y.2.1, ()) *
          bandKernel η A φ pos M t c v.2.2 x y.2.2)
        (bandKernel η A φ pos M t u v.2.2 c y.2.2 *
          bandKernel η A φ pos M [a, b] c (v.1, v.2.1, ()) x (y.1, y.2.1, ())) := by
  rw [bandKernel_cons_right pos a (b :: t) M]
  cases pos
  · simp only [bandKernel_cons_right false b t M, bandKernel_cons_right false a [b] M, cond_false,
      mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [bandKernel_cons_right true b t M, bandKernel_cons_right true a [b] M, cond_true,
      mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A sum against an extended matrix over its source. -/
theorem sum_extend_left {a b e : ℕ} (t : List ℕ) (F : BandState [a, b] → BandState [e] → R)
    (g : BandState (a :: b :: t) → R) (w0 : Fin (e + 1)) (wt : BandState t) :
    ∑ x, g x * BandState.extend t F x (w0, wt) =
      ∑ x0, ∑ x1, g (x0, x1, wt) * F (x0, x1, ()) (w0, ()) := by
  simp [BandState.extend, Fintype.sum_prod_type, mul_ite]

/-- A sum against an extended matrix over its target. -/
theorem sum_extend_right {a b e : ℕ} (t : List ℕ) (F : BandState [a, b] → BandState [e] → R)
    (g : BandState (e :: t) → R) (u : BandState (a :: b :: t)) :
    ∑ w, BandState.extend t F u w * g w = ∑ w0, F (u.1, u.2.1, ()) (w0, ()) * g (w0, u.2.2) := by
  simp [BandState.extend, Fintype.sum_prod_type, ite_mul]

/-- Extending a band map by strands on the right gives a band map. -/
theorem IsBandMap.extend {a b e : ℕ} {F : BandState [a, b] → BandState [e] → R}
    (hF : IsBandMap η A φ [a, b] [e] F) (t : List ℕ) :
    IsBandMap η A φ (a :: b :: t) (e :: t) (BandState.extend t F) := by
  refine ⟨fun pos M u v w y => ?_, fun pos M u v x w => ?_, fun u w h => ?_⟩
  · obtain ⟨w0, wt⟩ := w
    rw [sum_extend_left]
    simp only [bandKernel_cons_cons pos a b t, sum_mul]
    rw [sum_extend_right]
    simp only [bandKernel_cons pos e t, mul_sum]
    conv_rhs => rw [sum_comm]
    conv_lhs => enter [2, x]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    cases pos
    · have h0 := hF.under false M (u.1, u.2.1, ()) v (w0, ()) c
      rw [sum_bandState_pair, sum_bandState_singleton] at h0
      simp only [cond_false]
      calc _ = (∑ x0, ∑ x1, bandKernel η A φ false [a, b] M (u.1, u.2.1, ()) v (x0, x1, ()) c *
              F (x0, x1, ()) (w0, ())) * bandKernel η A φ false t M u.2.2 c wt y := by
            simp only [sum_mul]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [h0, sum_mul]
            exact sum_congr rfl fun _ _ => by ring
    · have h0 := hF.under true M (u.1, u.2.1, ()) c (w0, ()) y
      rw [sum_bandState_pair, sum_bandState_singleton] at h0
      simp only [cond_true]
      calc _ = bandKernel η A φ true t M u.2.2 v wt c * ∑ x0, ∑ x1,
              bandKernel η A φ true [a, b] M (u.1, u.2.1, ()) c (x0, x1, ()) y *
                F (x0, x1, ()) (w0, ()) := by
            simp only [mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [h0, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨w0, wt⟩ := w
    rw [sum_extend_left]
    simp only [bandKernel_cons_cons_right pos a b t M, sum_mul]
    rw [sum_extend_right]
    simp only [bandKernel_cons_right pos e t M, mul_sum]
    conv_rhs => rw [sum_comm]
    conv_lhs => enter [2, x]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    cases pos
    · have h0 := hF.over false M c (v.1, v.2.1, ()) x (w0, ())
      rw [sum_bandState_pair, sum_bandState_singleton] at h0
      simp only [cond_false]
      calc _ = bandKernel η A φ false M t u v.2.2 c wt * ∑ y0, ∑ y1,
              bandKernel η A φ false M [a, b] c (v.1, v.2.1, ()) x (y0, y1, ()) *
                F (y0, y1, ()) (w0, ()) := by
            simp only [mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [h0, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
    · have h0 := hF.over true M u (v.1, v.2.1, ()) c (w0, ())
      rw [sum_bandState_pair, sum_bandState_singleton] at h0
      simp only [cond_true]
      calc _ = (∑ y0, ∑ y1, bandKernel η A φ true M [a, b] u (v.1, v.2.1, ()) c (y0, y1, ()) *
              F (y0, y1, ()) (w0, ())) * bandKernel η A φ true M t c v.2.2 x wt := by
            simp only [sum_mul]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [h0, sum_mul]
            exact sum_congr rfl fun _ _ => by ring
  · rw [BandState.extend]
    split_ifs with h'
    · refine hF.charge _ _ fun h2 => h ?_
      simp only [bandCharge] at h2 ⊢
      rw [h']
      linarith
    · rfl

end PD

end Diagram
