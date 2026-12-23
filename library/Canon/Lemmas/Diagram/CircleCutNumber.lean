/-
The winding of the circles of a state about a point off the diagram.
-/
import Canon.Lemmas.Diagram.CircleWinding
import Canon.Lemmas.Diagram.Raw.Drawing.Pieces
import Canon.Lemmas.Diagram.Raw.Marking
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.PresentsPlanar

/-!
# Cut numbers of a drawn code

For a code drawn in the complex plane off the origin, the cut number of an arc counts the signed
crossings with the cut of the principal logarithm: the integral of `dw / w` along the arc is the
difference of the principal logarithms of its ends plus `2πi` times it.  Every circle of every
state crosses the cut at most once in all, as its winding about the origin is between those of the
two sides of the circle, one of which is the outer one.

* `Diagram.PD.exists_cutNumber`: the cut numbers.
* `Diagram.PD.abs_crossingNumber_cutNumber_le_one`: a circle crosses the cut at most once.
-/

namespace Diagram

namespace PD

open RawPD RawPD.ComplexDrawing

variable {k : ℕ} {D : PD} {o : D.Orientation}

/-- The cut numbers exist. -/
theorem exists_cutNumber (A : D.toRaw.ComplexDrawing o.toRaw k) (h0 : (0 : ℂ) ∉ A.support) :
    ∃ u : D.Dart → ℤ, (∀ d, u (D.edge d) = -u d) ∧ ∀ d, o.out d = true →
      A.arcIntegral d 0 = Complex.log (A.point (D.edge d)) - Complex.log (A.point d) +
        u d * (2 * Real.pi * Complex.I) := by
  have hne : ∀ d, A.point d ≠ 0 := fun d h => h0 (h ▸ A.point_mem_support d)
  have hstep : ∀ d, ∃ n : ℤ, o.out d = true →
      A.arcIntegral d 0 = Complex.log (A.point (D.edge d)) - Complex.log (A.point d) +
        n * (2 * Real.pi * Complex.I) := fun d => by
    by_cases hd : o.out d = true
    · have h1 : Complex.exp (A.arcIntegral d 0) * (A.point d - 0) = A.point (D.edge d) - 0 :=
        A.exp_arcIntegral hd h0
      rw [sub_zero, sub_zero, ← Complex.exp_log (hne d), ← Complex.exp_log (hne (D.edge d)),
        ← Complex.exp_add] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, fun _ => by linear_combination hn⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose n hn using hstep
  refine ⟨fun d => if o.out d = true then n d else -n (D.edge d), fun d => ?_, fun d hd => ?_⟩
  · simp only [o.out_edge, D.edge_edge]
    cases o.out d <;> simp
  · simp only [hd, if_true]
    exact hn d hd

/-- A sum over one end of each arc of the sums over both ends is the sum over all darts. -/
theorem sum_half_add {M : Type*} [AddCommMonoid M] (D : PD) (f : D.Dart → Bool)
    (hf : ∀ d, f (D.edge d) = !f d) (G : D.Dart → M) :
    (∑ d, if f d = true then G d + G (D.edge d) else 0) = ∑ d, G d := by
  have h : (∑ d, if f d = true then G (D.edge d) else 0) = ∑ d, if f d = true then 0 else G d := by
    rw [← Equiv.sum_comp D.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if f (D.edge d) = true then G (D.edge (D.edge d)) else 0) = _
    rw [hf, D.edge_edge]
    cases f d <;> simp
  calc (∑ d, if f d = true then G d + G (D.edge d) else 0)
      = (∑ d, if f d = true then G d else 0) + ∑ d, if f d = true then G (D.edge d) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    _ = ∑ d, G d := by
        rw [h, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

/-- **A circle of a state crosses the cut at most once in all.** -/
theorem abs_crossingNumber_cutNumber_le_one (A : D.toRaw.ComplexDrawing o.toRaw k)
    (h0 : (0 : ℂ) ∉ A.support) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {u : D.Dart → ℤ} (hu : ∀ d, u (D.edge d) = -u d)
    (hlog : ∀ d, o.out d = true →
      A.arcIntegral d 0 = Complex.log (A.point (D.edge d)) - Complex.log (A.point d) +
        u d * (2 * Real.pi * Complex.I))
    (s : D.State) (C : D.Circle s) : |D.crossingNumber χ u s C| ≤ 1 := by
  classical
  by_cases hC : ∃ d, D.dartCircle s d = C
  swap
  · rw [crossingNumber, Finset.sum_eq_zero fun d _ => if_neg fun h => hC ⟨d, h.1⟩]
    norm_num
  obtain ⟨d₀, hd₀⟩ := hC
  obtain ⟨g, hg, hg01, hjump⟩ := D.isPlanar.exists_circle_side h1 h2 s C
  let Q := Quotient (D.pieceSetoid)
  let π : D.Crossing → Q := fun c => Quotient.mk D.pieceSetoid c
  have hπ : D.toRaw.IsPieceMap π := by
    refine ⟨fun d => Quotient.sound ?_, fun c c' h => Quotient.exact h⟩
    exact D.reflTransGen_adj_symm (Relation.ReflTransGen.single ⟨d.2, rfl⟩)
  -- the flow of the circle
  let z : D.Dart → ℤ := fun d =>
    if D.dartCircle s d = C then (if χ d = true then 1 else -1) else 0
  have hze : ∀ d, z (D.edge d) = -z d := fun d => by
    simp only [z, D.dartCircle_edge s d, h2 d]
    split_ifs <;> simp_all
  have hzs : ∀ d, z (D.smooth s d) = -z d := fun d => by
    simp only [z, D.dartCircle_smooth s d, D.checkerboard_smooth h1 h2 s d]
    split_ifs <;> simp_all
  have hzc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    have hinv : Function.Involutive fun i : ZMod 4 => (D.smooth s (c, i)).2 := by
      intro i
      have h := D.smooth_involutive s (c, i)
      rw [show D.smooth s (c, i) = (c, (D.smooth s (c, i)).2) from
        Prod.ext (D.smooth_fst s (c, i)) rfl] at h
      exact congrArg Prod.snd h
    have hneg : ∀ i : ZMod 4, z (c, (D.smooth s (c, i)).2) = -z (c, i) := fun i => by
      rw [← hzs (c, i)]
      exact congrArg z (Prod.ext (D.smooth_fst s (c, i)).symm rfl)
    have h := Equiv.sum_comp hinv.toPerm fun i : ZMod 4 => z (c, i)
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at h
    linarith
  have hon : ∀ d, D.dartCircle s d = C → π d.1 = π d₀.1 := fun d hd => by
    have hrel : StateCircles.circleSetoid D.edge (D.smooth s) d₀ d :=
      (D.dartCircle_eq_iff_circleSetoid s d₀ d).1 (hd₀.trans hd.symm)
    clear hd hd₀
    induction hrel with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact hπ.edge a
      · rw [D.smooth_fst]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih'.trans ih
  have hz : D.toRaw.IsFlowOn π (π d₀.1) z := ⟨hze, hzc, fun d hd => hon d <| by
    by_contra h
    exact hd (if_neg h)⟩
  -- the winding number at the origin is the crossing number
  have hW : A.windingNumber z 0 = D.crossingNumber χ u s C := by
    refine A.windingNumber_eq ?_
    let L : D.Dart → ℂ := fun d => Complex.log (A.point d)
    have hLc : ∀ c i, L (c, i) = L (c, 0) := fun c i => congrArg Complex.log (A.point_eq c i)
    have hsum : (∑ d, (z d : ℂ) * L d) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_congr rfl fun i _ => by rw [hLc c i], ← Finset.sum_mul, ← Int.cast_sum, hzc c,
        Int.cast_zero, zero_mul]
    have hsel : (∑ d, if o.out d = true then z d * u d else 0) = D.crossingNumber χ u s C := by
      have a := sum_half_add D o.out o.out_edge fun d => z d * u d
      have b := sum_half_add D χ h2 fun d => z d * u d
      have two : ∀ f : D.Dart → Bool,
          (∑ d, if f d = true then z d * u d + z (D.edge d) * u (D.edge d) else 0) =
            2 * ∑ d, if f d = true then z d * u d else 0 := fun f => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hze, hu]
        split_ifs <;> ring
      rw [← b, two, two] at a
      rw [mul_left_cancel₀ two_ne_zero a]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [z]
      split_ifs <;> simp_all
    have a := sum_half_add D o.out o.out_edge fun d => -((z d : ℂ) * L d)
    rw [Finset.sum_neg_distrib, hsum, neg_zero] at a
    calc A.windingSum z 0
        = ∑ d, if o.out d = true then (z d : ℂ) * A.arcIntegral d 0 else 0 := rfl
      _ = ∑ d, ((if o.out d = true then -((z d : ℂ) * L d) + -((z (D.edge d) : ℂ) * L (D.edge d))
              else 0) +
            ((if o.out d = true then z d * u d else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : o.out d = true
          · simp only [hd, if_true, hze, L]
            rw [hlog d hd]
            push_cast
            ring
          · simp [hd]
      _ = (D.crossingNumber χ u s C : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [Finset.sum_add_distrib, a, zero_add, ← Finset.sum_mul, ← Int.cast_sum, hsel]
  -- the winding numbers on the right of the darts lie in an interval of length one
  let r : D.Dart → ℤ := fun d => A.rightWinding π d z
  have hr : ∀ d, π d.1 = π d₀.1 → r (D.edge d) - r d = z d ∧ r (D.rot d) = r (D.edge d) :=
    fun d hd => rightWinding_spec hz hπ hd
  have hconst : ∀ d, π d.1 = π d₀.1 → ∀ e : D.Dart, π e.1 = π d₀.1 →
      g d + r d = g e + r e := by
    have hedge : ∀ d : D.Dart, π d.1 = π d₀.1 →
        g (D.edge d) + r (D.edge d) = g d + r d := fun d hd => by
      have a := hjump d
      have b : ((r (D.edge d) : ℤ) : ℚ) - r d = z d := by exact_mod_cast (hr d hd).1
      simp only [z] at b
      push_cast at b
      linarith
    have hrot : ∀ d : D.Dart, π d.1 = π d₀.1 →
        g (D.rot d) + r (D.rot d) = g d + r d := fun d hd => by
      rw [(hr d hd).2, show g (D.rot d) = g (D.edge d) by
        have := hg (D.edge d); rwa [D.edge_edge] at this]
      exact hedge d hd
    have hcr : ∀ c, π c = π d₀.1 → ∀ i, g (c, i) + r (c, i) = g (c, 0) + r (c, 0) := fun c hc i => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod 4) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, Nat.cast_succ]
        exact hrot (c, (n : ZMod 4)) hc
    intro d hd e he
    have hreach := hπ.joined d.1 e.1 (hd.trans he.symm)
    have key : ∀ c, Relation.ReflTransGen
        (fun a b => ∃ i : ZMod 4, (D.edge (a, i)).1 = b) d.1 c →
          π c = π d₀.1 ∧ g (c, 0) + r (c, 0) = g (d.1, 0) + r (d.1, 0) := fun c hc => by
      induction hc with
      | refl => exact ⟨hd, rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨i, rfl⟩ := hab
        have hb : π (D.edge (a, i)).1 = π d₀.1 := (hπ.edge (a, i)).trans ih.1
        refine ⟨hb, ?_⟩
        rw [← ih.2, ← hcr _ hb (D.edge (a, i)).2, ← hcr _ ih.1 i]
        exact hedge (a, i) ih.1
    exact (hcr d.1 hd d.2).trans ((key e.1 hreach).2.symm.trans (hcr e.1 he e.2).symm)
  obtain ⟨d₁, hd₁, hw₁⟩ := exists_rightWinding_eq (A := A) hπ d₀.1 (y := 0) fun h => h0 <| by
    obtain ⟨d, -, t, -, ht⟩ := Set.mem_iUnion₂.1 h
    exact ht ▸ A.curve_mem_support _ _
  have hr₁ : r d₁ = D.crossingNumber χ u s C := by
    rw [← hW]
    show A.rightWinding π d₁ z = _
    rw [← hw₁]
    exact if_pos hz
  obtain ⟨y, hy, hy'⟩ := ((eventually_pieceWinding_eq_zero (A := A) (π := π) (π d₀.1)).and
    (show ∀ᶠ y in Bornology.cobounded ℂ, y ∉ A.pieceSet π (π d₀.1) from
      (isCompact_pieceSet (A := A) _).isBounded)).exists
  obtain ⟨d₂, hd₂, hw₂⟩ := exists_rightWinding_eq (A := A) hπ d₀.1 hy'
  have hr₂ : r d₂ = 0 := by
    show A.rightWinding π d₂ z = 0
    rw [← hw₂, hy]
    rfl
  have h := hconst d₁ hd₁ d₂ hd₂
  rw [hr₁, hr₂, Int.cast_zero, add_zero] at h
  have hle : |(D.crossingNumber χ u s C : ℚ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hg01 d₁).1, (hg01 d₁).2, (hg01 d₂).1, (hg01 d₂).2]
  exact_mod_cast hle

end PD

end Diagram
