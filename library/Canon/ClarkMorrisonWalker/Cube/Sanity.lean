/-
Tests for the disoriented complex of an oriented diagram.
-/
import Canon.ClarkMorrisonWalker.Cube
import Canon.ClarkMorrisonWalker.StateSmoothing.Sanity
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.SaddleClass

/-!
# Tests for the cube of disoriented smoothings

An edge of the cube carries the saddle with the sign of the later disoriented crossings, the two
ways round a square carry opposite signs, height and quantum shift rise by one along an edge, and
the oriented state has height zero and the writhe as shift.  A diagram lives between minus its
negative and plus its positive crossings; the complexes of the two curls and of the two Hopf
links are computed, objects, shifts and signs.  Renumbering two neighbouring crossings changes the
signs by negating the states that are disoriented at both.  The differential of the curl is not
zero over a ring mapping to the field with two elements: closed by discs, its saddle is a sphere
with one dot.
-/

namespace ClarkMorrisonWalker.CubeTest

open CategoryTheory Diagram Diagram.PD Diagram.StateSmoothingTest StateSurfaceTest Sum

variable (D : PD) (o : D.Orientation) (R : Type) [CommRing R] (ω : Rˣ)

/-- On an edge the differential is the saddle with the sign of the later disoriented crossings. -/
theorem edgeMap_update (s : D.State) (c : D.Crossing) (hc : s c = false) :
    D.edgeMap o R ω s (Function.update s c true) =
      ((-1 : R) ^ D.laterDisoriented o s c) •
        DisCob.ofSurface (D.saddleSurface o s (Function.update s c true)) := by
  rw [edgeMap, Finset.sum_eq_single c]
  · rw [if_pos ⟨hc, rfl⟩]
  · intro b _ hb
    refine if_neg fun h => ?_
    have := congrFun h.2 c
    rw [Function.update_self, Function.update_of_ne (Ne.symm hb), hc] at this
    exact Bool.false_ne_true this.symm
  · simp

/-- Away from the edges the differential vanishes. -/
theorem edgeMap_eq_zero (s t : D.State)
    (h : ∀ c, s c = false → t ≠ Function.update s c true) : D.edgeMap o R ω s t = 0 := by
  rw [edgeMap]
  exact Finset.sum_eq_zero fun c _ => if_neg fun hc => h c hc.1 hc.2

/-- Along an edge the height and the quantum shift rise by one. -/
theorem height_shift_update (s : D.State) (c : D.Crossing) (hc : s c = false) :
    D.stateHeight o (Function.update s c true) = D.stateHeight o s + 1 ∧
      D.stateShift o (Function.update s c true) = D.stateShift o s + 1 := by
  constructor <;>
    · simp only [stateHeight, stateShift]
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
      · simp [hc]
      · intro b _ hb
        simp [hb]
      · simp

/-- The oriented state stands in height zero, shifted by the writhe. -/
theorem height_shift_orientedState :
    D.stateHeight o (D.orientedState o) = 0 ∧
      D.stateShift o (D.orientedState o) = ∑ c, D.sign o c := by
  have key : ∀ a v : Bool,
      ((a == v) = true ↔ ¬ ((if (a != v) = true then (1 : ℤ) else -1) = 1)) := by decide
  have hs : ∀ c, D.orientedState o c = decide (¬ D.sign o c = 1) := fun c => by
    rw [D.orientedState_apply, Bool.eq_iff_iff, decide_eq_true_iff]
    exact key _ _
  have h1 : ∀ c, D.sign o c = 1 ∨ D.sign o c = -1 := fun c => by
    unfold sign
    split <;> simp
  constructor
  · refine Finset.sum_eq_zero fun c _ => ?_
    rcases h1 c with h | h <;> simp [hs, h]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rcases h1 c with h | h <;> simp [hs, h]

/-- The disoriented crossings after `a`, once the crossing `b` has been changed. -/
theorem laterDisoriented_update (s : D.State) (a b : D.Crossing) (hb : s b = false) :
    (-1 : R) ^ D.laterDisoriented o (Function.update s b true) a =
      (if a < b then -1 else 1) * (-1) ^ D.laterDisoriented o s a := by
  have h : ∀ x, D.IsDisorientedAt o (Function.update s b true) x ↔
      (x = b ∧ ¬ D.IsDisorientedAt o s x) ∨ (x ≠ b ∧ D.IsDisorientedAt o s x) := fun x => by
    unfold IsDisorientedAt
    by_cases hx : x = b
    · subst hx
      rw [Function.update_self, hb]
      cases D.orientedState o x <;> simp
    · rw [Function.update_of_ne hx]
      simp [hx]
  unfold laterDisoriented
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => ?_)
  · by_cases hab : a < b <;> by_cases hd : D.IsDisorientedAt o s b <;> simp [h, hab, hd]
  · obtain ⟨hx, -⟩ := Finset.mem_erase.1 hx
    simp [h, hx]

/-- The two ways round a square of the cube carry opposite signs. -/
theorem square_anticommutes (s : D.State) (a b : D.Crossing) (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) :
    (-1 : R) ^ D.laterDisoriented o s b *
        (-1) ^ D.laterDisoriented o (Function.update s b true) a =
      -((-1) ^ D.laterDisoriented o s a *
        (-1) ^ D.laterDisoriented o (Function.update s a true) b) := by
  rw [laterDisoriented_update D o R s a b hb, laterDisoriented_update D o R s b a ha]
  rcases lt_or_gt_of_ne hab with h | h <;> simp [h, not_lt.2 h.le] <;> ring

/-- The curl has one state in height `0` and one in height `1`, the Hopf link with negative
crossings one, two and one in heights `-2`, `-1` and `0`. -/
theorem layers :
    (Fintype.card (curl.StateLayer curlOut 0) = 1 ∧ Fintype.card (curl.StateLayer curlOut 1) = 1 ∧
      Fintype.card (curl.StateLayer curlOut (-1)) = 0) ∧
    (Fintype.card (hopf.StateLayer hopfOut (-2)) = 1 ∧
      Fintype.card (hopf.StateLayer hopfOut (-1)) = 2 ∧
      Fintype.card (hopf.StateLayer hopfOut 0) = 1) := by
  decide +kernel

/-- In the Hopf link the first crossing follows a disoriented one and the second does not. -/
theorem hopf_laterDisoriented :
    hopf.laterDisoriented hopfOut (fun _ => false) (0 : Fin 2) = 1 ∧
      hopf.laterDisoriented hopfOut (fun _ => false) (1 : Fin 2) = 0 := by
  decide +kernel

/-- In the cube of the Hopf link the edge out of the all-`A` state at a crossing is the saddle
times `-1` to the number of later disoriented crossings, which is one at the first crossing and
none at the second. -/
theorem hopf_edgeMap_exponents :
    (∀ (R : Type) [CommRing R] (ω : Rˣ) (s : hopf.State) (c : hopf.Crossing), s c = false →
        hopf.edgeMap hopfOut R ω s (Function.update s c true) =
          ((-1 : R) ^ hopf.laterDisoriented hopfOut s c) •
            DisCob.ofSurface (hopf.saddleSurface hopfOut s (Function.update s c true))) ∧
      hopf.laterDisoriented hopfOut (fun _ => false) (0 : Fin 2) = 1 ∧
      hopf.laterDisoriented hopfOut (fun _ => false) (1 : Fin 2) = 0 :=
  ⟨fun R _ ω s c hc => edgeMap_update hopf hopfOut R ω s c hc, hopf_laterDisoriented⟩

/-- The differential of the curl from height `0` to height `1` is its one saddle. -/
theorem curl_d (s : curl.StateLayer curlOut 0) (t : curl.StateLayer curlOut (0 + 1))
    (ht : t.1 = Function.update s.1 (0 : Fin 1) true) (hs : s.1 (0 : Fin 1) = false) :
    (curl.disorientedComplex curlOut R ω).1.d 0 (0 + 1) s t =
      DisCob.ofSurface (curl.saddleSurface curlOut s.1 t.1) := by
  refine (congrFun (congrFun (CochainComplex.of_d (curl.cubeObj curlOut R ω)
    (curl.cubeDifferential curlOut R ω) 0) s) t).trans ?_
  show curl.edgeMap curlOut R ω s.1 t.1 = _
  rw [ht, edgeMap_update curl curlOut R ω s.1 _ hs]
  have h0 : ∀ s : curl.State, curl.laterDisoriented curlOut s (0 : Fin 1) = 0 := by decide +kernel
  rw [h0, pow_zero, one_smul]

/-- In every height the differential along an edge of the cube is the saddle there with the sign
of the later disoriented crossings. -/
theorem disorientedComplex_d_update (r : ℤ) (s : D.StateLayer o r) (t : D.StateLayer o (r + 1))
    (c : D.Crossing) (hc : s.1 c = false) (ht : t.1 = Function.update s.1 c true) :
    (D.disorientedComplex o R ω).1.d r (r + 1) s t =
      ((-1 : R) ^ D.laterDisoriented o s.1 c) • DisCob.ofSurface (D.saddleSurface o s.1 t.1) := by
  refine (congrFun (congrFun (CochainComplex.of_d (D.cubeObj o R ω)
    (D.cubeDifferential o R ω) r) s) t).trans ?_
  obtain ⟨t, ht'⟩ := t
  obtain rfl : t = Function.update s.1 c true := ht
  exact edgeMap_update D o R ω s.1 c hc

/-- The differential of the negative curl from height `-1` to height `0` is its one saddle. -/
theorem negCurl_d (s : negCurl.StateLayer negCurlOut (-1))
    (t : negCurl.StateLayer negCurlOut (-1 + 1))
    (ht : t.1 = Function.update s.1 (0 : Fin 1) true) (hs : s.1 (0 : Fin 1) = false) :
    (negCurl.disorientedComplex negCurlOut R ω).1.d (-1) (-1 + 1) s t =
      DisCob.ofSurface (negCurl.saddleSurface negCurlOut s.1 t.1) := by
  have h0 : ∀ s : negCurl.State, negCurl.laterDisoriented negCurlOut s (0 : Fin 1) = 0 := by
    decide +kernel
  refine (disorientedComplex_d_update negCurl negCurlOut R ω (-1) s t (0 : Fin 1) hs ht).trans ?_
  exact (congrArg (fun n => (-1 : R) ^ n • DisCob.ofSurface
    (negCurl.saddleSurface negCurlOut s.1 t.1)) (h0 s.1)).trans (by simp)

/-- In every complex the oriented state is in height zero, shifted by the writhe. -/
theorem complex_orientedState :
    ∃ s : ((D.disorientedComplex o R ω).1.X 0).ι, s.1 = D.orientedState o ∧
      (D.disorientedComplex o R ω).2 0 s = ∑ c, D.sign o c :=
  ⟨⟨D.orientedState o, (height_shift_orientedState D o).1⟩, rfl,
    (height_shift_orientedState D o).2⟩

/-- The complex of the Hopf link with negative crossings: the shift `q⁻⁴` in height `-2`, `q⁻³`
at both states of height `-1`, and `q⁻²`, the writhe, at the oriented state in height `0`. -/
theorem hopf_complex_shift :
    (∀ s, (hopf.disorientedComplex hopfOut ℤ 1).2 (-2) s = -4) ∧
      (∀ s, (hopf.disorientedComplex hopfOut ℤ 1).2 (-1) s = -3) ∧
      ∀ s, (hopf.disorientedComplex hopfOut ℤ 1).2 0 s = -2 := by
  show (∀ s : hopf.StateLayer hopfOut (-2), hopf.stateShift hopfOut s.1 = -4) ∧
    (∀ s : hopf.StateLayer hopfOut (-1), hopf.stateShift hopfOut s.1 = -3) ∧
    ∀ s : hopf.StateLayer hopfOut 0, hopf.stateShift hopfOut s.1 = -2
  decide +kernel

/-- The complex of a diagram vanishes outside the heights from minus the number of the negative
crossings to the number of the positive ones. -/
theorem isEmpty_complex_of_height (r : ℤ)
    (hr : r < -((Finset.univ.filter fun c => D.sign o c ≠ 1).card : ℤ) ∨
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < r) :
    IsEmpty ((D.disorientedComplex o R ω).1.X r).ι := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  unfold stateHeight at hs
  have h1 : ∀ c ∈ (Finset.univ : Finset D.Crossing),
      (if D.sign o c ≠ 1 then -1 else 0 : ℤ) ≤
        (if s c then 1 else 0) - (if D.sign o c = 1 then 0 else 1) ∧
      (if s c then 1 else 0) - (if D.sign o c = 1 then 0 else 1) ≤
        (if D.sign o c = 1 then 1 else 0 : ℤ) := by
    intro c _
    by_cases h : D.sign o c = 1 <;> cases s c <;> simp [h]
  have lo := Finset.sum_le_sum fun c hc => (h1 c hc).1
  have hi := Finset.sum_le_sum fun c hc => (h1 c hc).2
  rw [hs, Finset.sum_boole] at hi
  rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg_one] at lo
  omega

/-- A positive crossing is supported in heights `0` and `1` with the shifts `q` and `q²`, the
oriented resolution first. -/
theorem curl_complex :
    (∀ s, (curl.disorientedComplex curlOut ℤ 1).2 0 s = 1) ∧
    (∀ s, (curl.disorientedComplex curlOut ℤ 1).2 1 s = 2) ∧
    (∀ s : curl.StateLayer curlOut 0, ¬ curl.IsDisorientedAt curlOut s.1 (0 : Fin 1)) ∧
    (∀ s : curl.StateLayer curlOut 1, curl.IsDisorientedAt curlOut s.1 (0 : Fin 1)) ∧
    IsEmpty (curl.StateLayer curlOut (-1)) ∧ IsEmpty (curl.StateLayer curlOut 2) := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · show ∀ s : curl.StateLayer curlOut 0, curl.stateShift curlOut s.1 = 1
    decide +kernel
  · show ∀ s : curl.StateLayer curlOut 1, curl.stateShift curlOut s.1 = 2
    decide +kernel
  all_goals (rw [← Fintype.card_eq_zero_iff]; decide +kernel)

/-- A negative crossing is supported in heights `-1` and `0` with the shifts `q⁻²` and `q⁻¹`, the
disoriented resolution first. -/
theorem negCurl_complex :
    Fintype.card (negCurl.StateLayer negCurlOut (-1)) = 1 ∧
    Fintype.card (negCurl.StateLayer negCurlOut 0) = 1 ∧
    (∀ s, (negCurl.disorientedComplex negCurlOut ℤ 1).2 (-1) s = -2) ∧
    (∀ s, (negCurl.disorientedComplex negCurlOut ℤ 1).2 0 s = -1) ∧
    (∀ s : negCurl.StateLayer negCurlOut (-1),
      negCurl.IsDisorientedAt negCurlOut s.1 (0 : Fin 1)) ∧
    (∀ s : negCurl.StateLayer negCurlOut 0,
      ¬ negCurl.IsDisorientedAt negCurlOut s.1 (0 : Fin 1)) ∧
    IsEmpty (negCurl.StateLayer negCurlOut (-2)) ∧ IsEmpty (negCurl.StateLayer negCurlOut 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel,
    ?_, ?_⟩
  · show ∀ s : negCurl.StateLayer negCurlOut (-1), negCurl.stateShift negCurlOut s.1 = -2
    decide +kernel
  · show ∀ s : negCurl.StateLayer negCurlOut 0, negCurl.stateShift negCurlOut s.1 = -1
    decide +kernel
  all_goals (rw [← Fintype.card_eq_zero_iff]; decide +kernel)

/-- A crossing that is itself disoriented does not count for its own sign: the differential of
the negative curl is its saddle with coefficient one. -/
theorem negCurl_edgeMap :
    negCurl.laterDisoriented negCurlOut (fun _ => false) (0 : Fin 1) = 0 ∧
      negCurl.edgeMap negCurlOut R ω (fun _ => false)
          (Function.update (fun _ => false) (0 : Fin 1) true) =
        DisCob.ofSurface (negCurl.saddleSurface negCurlOut (fun _ => false)
          (Function.update (fun _ => false) (0 : Fin 1) true)) := by
  have h : negCurl.laterDisoriented negCurlOut (fun _ => false) (0 : Fin 1) = 0 := by
    decide +kernel
  refine ⟨h, ?_⟩
  rw [edgeMap_update negCurl negCurlOut R ω (fun _ => false) _ rfl, h, pow_zero, one_smul]

/-- The four edges of the negative Hopf link: only the edge that changes the first crossing while
the second, a later negative one, keeps its `A`-smoothing, which is disoriented, is negated. -/
theorem hopf_edgeMap :
    (hopf.edgeMap hopfOut R ω ![false, false] ![true, false] =
      (-1 : R) • DisCob.ofSurface (hopf.saddleSurface hopfOut ![false, false] ![true, false])) ∧
    (hopf.edgeMap hopfOut R ω ![false, false] ![false, true] =
      DisCob.ofSurface (hopf.saddleSurface hopfOut ![false, false] ![false, true])) ∧
    (hopf.edgeMap hopfOut R ω ![true, false] ![true, true] =
      DisCob.ofSurface (hopf.saddleSurface hopfOut ![true, false] ![true, true])) ∧
    hopf.edgeMap hopfOut R ω ![false, true] ![true, true] =
      DisCob.ofSurface (hopf.saddleSurface hopfOut ![false, true] ![true, true]) := by
  have edge : ∀ (s t : hopf.State) (c : hopf.Crossing) (n : ℕ), s c = false →
      t = Function.update s c true → hopf.laterDisoriented hopfOut s c = n →
      hopf.edgeMap hopfOut R ω s t =
        (-1 : R) ^ n • DisCob.ofSurface (hopf.saddleSurface hopfOut s t) := by
    rintro s t c n hs rfl rfl
    exact edgeMap_update hopf hopfOut R ω s c hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edge _ _ (0 : Fin 2) 1 rfl (by decide +kernel) (by decide +kernel), pow_one]
  · rw [edge _ _ (1 : Fin 2) 0 rfl (by decide +kernel) (by decide +kernel), pow_zero, one_smul]
  · rw [edge _ _ (1 : Fin 2) 0 rfl (by decide +kernel) (by decide +kernel), pow_zero, one_smul]
  · rw [edge _ _ (0 : Fin 2) 0 rfl (by decide +kernel) (by decide +kernel), pow_zero, one_smul]

/-- In the positive Hopf link it is the `B`-smoothing of the later crossing that negates. -/
theorem hopf_laterDisoriented_positive :
    hopf.laterDisoriented hopfOut' ![false, false] (0 : Fin 2) = 0 ∧
      hopf.laterDisoriented hopfOut' ![false, true] (0 : Fin 2) = 1 := by
  decide +kernel

/-- The sign by which renumbering two crossings acts on a state: `-1` if both are disoriented. -/
def reorderSign (s : D.State) (a b : D.Crossing) : R :=
  if D.IsDisorientedAt o s a ∧ D.IsDisorientedAt o s b then -1 else 1

/-- Reordering two crossings `a < b` with none between them, by negating the states in which both
are disoriented, carries the differential to the signed saddles of the new order. -/
theorem edgeMap_reorder (a b : D.Crossing) (hab : a < b) (hgap : ∀ x, a < x → ¬ x < b)
    (s : D.State) (c : D.Crossing) (hc : s c = false) :
    reorderSign D o R (Function.update s c true) a b •
        D.edgeMap o R ω s (Function.update s c true) =
      (reorderSign D o R s a b * (-1 : R) ^ (Finset.univ.filter fun x =>
        Equiv.swap a b c < Equiv.swap a b x ∧ D.IsDisorientedAt o s x).card) •
          DisCob.ofSurface (D.saddleSurface o s (Function.update s c true)) := by
  rw [edgeMap_update D o R ω s c hc, smul_smul]
  refine congrArg (· • _) ?_
  have hflip : ∀ x, D.IsDisorientedAt o (Function.update s c true) x ↔
      (x = c ∧ ¬ D.IsDisorientedAt o s x) ∨ (x ≠ c ∧ D.IsDisorientedAt o s x) := fun x => by
    unfold IsDisorientedAt
    by_cases hx : x = c
    · subst hx
      rw [Function.update_self, hc]
      cases D.orientedState o x <;> simp
    · rw [Function.update_of_ne hx]
      simp [hx]
  have hswap : ∀ x, Equiv.swap a b x = if x = a then b else if x = b then a else x := fun x =>
    Equiv.swap_apply_def a b x
  unfold laterDisoriented reorderSign
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.ne', Finset.mem_univ b⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.ne', Finset.mem_univ b⟩),
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => ?_)
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hflip]
    have hne := hab.ne
    by_cases ha : D.IsDisorientedAt o s a <;> by_cases hb : D.IsDisorientedAt o s b <;>
      by_cases hca : c = a
    all_goals first
      | (subst hca; simp [ha, hb, hne.symm, hab, not_lt.2 hab.le])
      | (by_cases hcb : c = b
         · subst hcb
           simp [ha, hb, hne, hab, not_lt.2 hab.le]
         · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
           have h1 : c < a ↔ c < b :=
             ⟨fun h => h.trans hab, fun h => (lt_or_gt_of_ne hca).resolve_right
               fun h' => hgap c h' h⟩
           simp [ha, hb, Ne.symm hca, Ne.symm hcb, h1])
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨hxb, hxa⟩ := hx
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hswap c]
    refine if_congr (and_congr_left fun _ => ?_) rfl rfl
    split_ifs with h h'
    · subst h
      exact ⟨fun h => lt_of_not_ge fun h' =>
        hgap x h (lt_of_le_of_ne h' hxb), hab.trans⟩
    · subst h'
      exact ⟨hab.trans, fun h => lt_of_not_ge fun h' =>
        hgap x h (lt_of_le_of_ne h' hxb)⟩
    · rfl

/-- With the shifts of the two states the entries of the differential have degree zero. -/
theorem edgeMap_mem_ofDegree (s t : D.State) :
    D.edgeMap o R ω s t ∈ DisCob.ofDegree R ω (D.stateShift o s - D.stateShift o t)
      (D.disorientedSmoothing o s) (D.disorientedSmoothing o t) := by
  refine Submodule.sum_mem _ fun c _ => ?_
  split_ifs with hc
  · obtain ⟨hs, rfl⟩ := hc
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [(height_shift_update D o s c hs).2, sub_add_cancel_left]
    show (D.saddleSurface o s _).eulerChar - 2 * ∑ᶠ _, (_ : ℤ) = -1
    rw [eulerChar_saddleSurface,
      Nat.card_eq_one_iff_exists.2 ⟨⟨c, by simp [hs]⟩, fun d => Subtype.ext ?_⟩]
    · refine (congrArg (fun k : ℤ => -((1 : ℕ) : ℤ) - 2 * k)
        (finsum_eq_zero_of_forall_eq_zero fun r => ?_)).trans (by norm_num)
      rfl
    · by_contra hne
      exact d.2 (Function.update_of_ne hne _ _).symm
  · exact Submodule.zero_mem _

/-- Discs over the circles of the oriented state of the curl, one of them with a dot. -/
noncomputable def curlCup :
    DisorientedSurface DisorientedSmoothing.empty (curl.disorientedSmoothing curlOut curlA) where
  Seam := PEmpty
  Region := curl.UnmarkedCircle curlOut curlA
  seamOf m := m.elim (Sum.elim PEmpty.elim PEmpty.elim) fun m =>
    isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) (m.elim id id)
  regionOf p := p.elim PEmpty.elim (Sum.elim id fun z => z.1.elim)
  regionOf_step := fun _ _ h => by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩
    · exact x.1.elim
    · exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) x.1
  euler _ := 1
  dots C := if C.1 = curl.dartCircle curlA ((0 : Fin 1), 1) then 1 else 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    have : IsEmpty (EndMark DisorientedSmoothing.empty (curl.disorientedSmoothing curlOut curlA)) :=
      ⟨fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim) fun m =>
        isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) (m.elim id id)⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl r), rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨c | c | ⟨z, -⟩, h⟩
      exacts [c.elim, Subtype.ext (congrArg (fun c => inr (inl c)) h), z.elim]

/-- Two half discs, glued along a seam arc, under the marked circle of the curl. -/
noncomputable def curlCap :
    DisorientedSurface (curl.disorientedSmoothing curlOut curlB) DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf p := p.elim (isEmptyElim (α := curl.UnmarkedCircle curlOut curlB))
    (Sum.elim PEmpty.elim Prod.snd)
  regionOf_step := fun _ _ h => by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · have hi : ∀ x : {c // curl.IsDisorientedAt curlOut curlB c} × Bool,
          (curl.stateInterval curlOut curlB x).2 = x.2 := by decide +kernel
      exact (hi x).symm
    · exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends _ := by
    refine .inr ⟨inl (inr ⟨0, disorientedB 0⟩), inl (inl ⟨0, disorientedB 0⟩), rfl, rfl,
      fun m => iff_of_true rfl ?_⟩
    rcases m with (⟨c, hc⟩ | ⟨c, hc⟩) | m
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inr rfl
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inl rfl
    · exact m.elim PEmpty.elim PEmpty.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    suffices h : Nat.card (BoundaryCurveOf _ _ r) = 1 by rw [h]; norm_num
    refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, Quot.ind ?_⟩
    rintro ⟨c | c | ⟨z, b⟩, h⟩
    · exact isEmptyElim (α := curl.UnmarkedCircle curlOut curlB) c
    · exact c.elim
    · exact congrArg (Quot.mk _) (Subtype.ext (congrArg (fun b => inr (inr ((), b))) h))

/-- The saddle of the curl, closed by discs with one dot, is a sphere with one dot. -/
theorem value_curl_closed : ClosedValue.cobordismValue
    ((DisorientedCobordism.mk curlCup).comp
      ((DisorientedCobordism.mk curlSaddle).comp (DisorientedCobordism.mk curlCap))) = 1 := by
  let Z := curlSaddle.comp curlCap
  let Y := curlCup.comp Z
  let z : curlSaddle.Seam := ⟨inr (inl ⟨(0 : Fin 1), disorientedB 0⟩), rfl⟩
  have hs : ∀ r, curlSaddle.compOf r = curlSaddle.seamComp z := fun r => by
    rw [← curlSaddle.compOf_side z (curlRegion r)]
    refine congrArg curlSaddle.compOf ?_
    exact curlRegion_bijective.1 (by rfl)
  have hc : ∀ r, curlCap.compOf r = curlCap.seamComp () := fun r => curlCap.compOf_side () r
  have hZ : ∀ p q : Quot (curlSaddle.ComponentJoined curlCap), p = q := by
    have h : ∀ p : Quot (curlSaddle.ComponentJoined curlCap),
        p = Quot.mk _ (inl (curlSaddle.seamComp z)) := by
      refine Quot.ind ?_
      rintro (c | c) <;> induction c using Quot.ind with | mk r => ?_
      · exact congrArg (fun c => Quot.mk _ (inl c)) (hs r)
      · let e : (curl.disorientedSmoothing curlOut curlB).EndCycle :=
          Quot.mk _ (inr (inl ⟨(0 : Fin 1), disorientedB 0⟩))
        have he : curlSaddle.upperComp e = curlSaddle.seamComp z :=
          Quot.inductionOn (curlSaddle.upperComp e) hs
        have hj : Quot.mk (curlSaddle.ComponentJoined curlCap) (inl (curlSaddle.upperComp e)) =
            Quot.mk _ (inr (curlCap.lowerComp e)) := Quot.sound ⟨e, rfl, rfl⟩
        rw [he] at hj
        rw [hj]
        exact congrArg (fun c => Quot.mk _ (inr c))
          ((hc r).trans (Quot.inductionOn (motive := fun c => c = curlCap.seamComp ())
            (curlCap.lowerComp e) hc).symm)
    exact fun p q => (h p).trans (h q).symm
  have : Subsingleton Z.Component :=
    ⟨fun p q => (curlSaddle.componentComp curlCap).injective (hZ _ _)⟩
  have hY : Nat.card Y.Component = 1 := by
    let c₀ : Z.Component := Z.compOf (Quot.mk _ (inr true))
    refine Nat.card_eq_one_iff_exists.2
      ⟨(curlCup.componentComp Z).symm (Quot.mk _ (inr c₀)), fun p => ?_⟩
    rw [Equiv.eq_symm_apply]
    induction (curlCup.componentComp Z) p using Quot.ind with | mk q => ?_
    rcases q with c | c
    · induction c using Quot.ind with | mk C => ?_
      exact Quot.sound ⟨Quot.mk _ (inl C), rfl, congrArg inr (Subsingleton.elim _ _)⟩
    · exact congrArg (fun c => Quot.mk _ (inr c)) (Subsingleton.elim _ _)
  have hone : ∑ C : curl.UnmarkedCircle curlOut curlA,
      (if C.1 = curl.dartCircle curlA ((0 : Fin 1), 1) then 1 else 0 : ℕ) = 1 := by decide +kernel
  have htwo : Fintype.card (curl.UnmarkedCircle curlOut curlA) = 2 := by decide +kernel
  refine if_pos ⟨?_, fun c => ?_⟩
  · show Y.eulerChar = 2 * (Nat.card Y.Component : ℤ)
    have h1 : curlCup.eulerChar = 2 := by
      rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
      show ∑ᶠ _C : curl.UnmarkedCircle curlOut curlA, (1 : ℤ) -
        ((Nat.card PEmpty + Nat.card {c // curl.IsDisorientedAt curlOut curlA c} : ℕ) : ℤ) = 2
      simp [finsum_eq_sum_of_fintype, htwo]
    have h2 : curlCap.eulerChar = 1 := by
      have hB : Fintype.card {c // curl.IsDisorientedAt curlOut curlB c} = 1 := by decide +kernel
      rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
      show ∑ᶠ _b : Bool, (1 : ℤ) -
        ((Nat.card {c // curl.IsDisorientedAt curlOut curlB c} + Nat.card PEmpty : ℕ) : ℤ) = 1
      simp [finsum_eq_sum_of_fintype, hB]
    rw [hY, DisorientedSurface.eulerChar_comp, DisorientedSurface.eulerChar_comp, curl_eulerChar,
      h1, h2]
    norm_num
  · show Y.dotsOn c = 1
    have := (Nat.card_eq_one_iff_unique.1 hY).1
    have h : Y.dotsOn c = ∑ᶠ r, Y.dots r := by
      simp only [DisorientedSurface.dotsOn, fiberSum, Subsingleton.elim _ c, if_true]
    have hZ0 : ∀ r : Z.Region, Z.dots r = 0 := fun r =>
      finsum_eq_zero_of_forall_eq_zero fun x => by
        split_ifs
        · rcases x with x | x <;> rfl
        · rfl
    rw [h]
    refine (DisorientedSurface.finsum_fiberSum (Sum.elim curlCup.dots Z.dots)
      (Quot.mk (curlCup.RegionJoined Z))).trans ?_
    have := Fintype.ofFinite Z.Region
    show ∑ᶠ x : curl.UnmarkedCircle curlOut curlA ⊕ Z.Region, Sum.elim _ Z.dots x = 1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) hone (Finset.sum_eq_zero fun r _ => hZ0 r)).trans (add_zero 1)

/-- **The differential of the curl is not zero** over a ring mapping to the field with two
elements. -/
theorem curl_d_ne_zero [Algebra R (ZMod 2)] (s : curl.StateLayer curlOut 0)
    (t : curl.StateLayer curlOut (0 + 1)) (hs : s.1 = fun _ => false) (ht : t.1 = fun _ => true) :
    (curl.disorientedComplex curlOut R ω).1.d 0 (0 + 1) s t ≠ 0 := by
  obtain ⟨s, hs'⟩ := s
  obtain ⟨t, ht'⟩ := t
  obtain rfl : s = curlA := hs
  obtain rfl : t = curlB := ht
  rw [curl_d R ω ⟨curlA, hs'⟩ ⟨curlB, ht'⟩
    (show curlB = Function.update curlA (0 : Fin 1) true by decide +kernel) rfl]
  intro h
  refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _ value_curl_closed ?_
  erw [← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
  have h' : DisCob.ofCobordism (DisorientedCobordism.mk curlSaddle) =
      (0 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) := h
  rw [h', Limits.zero_comp, Limits.comp_zero]
  exact Submodule.zero_mem _

end ClarkMorrisonWalker.CubeTest
