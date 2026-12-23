/-
The boundary of a holed disc with punctured tori on tubes, in the lines of the tori.
-/
import Canon.Lemmas.DiscEmbedding.Good.HoledDisc
import Canon.Lemmas.DiscEmbedding.Good.LoopWeight
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The loops of a stage

A stage is a disc less round holes with a tube and a punctured torus on each hole.  Its circle
has weight one in the horizontal lines of the tori, whatever their heights between the punctures,
and the holed disc is path connected.

## Main results

* `DiscEmbedding.isPathConnected_roundHoles`: the holed disc is path connected.
* `DiscEmbedding.LoopWeight.of_roundHoles`: its circle has weight one in the circles of the holes.
* `DiscEmbedding.LoopWeight.of_puncturedTorus`: the puncture has weight one in any horizontal
  line.
* `DiscEmbedding.LoopWeight.of_stage`: the circle of a stage has weight one in the lines.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace DiscEmbedding

variable {X : Type*} [TopologicalSpace X]

/-- A one-periodic curve is a loop of the circle. -/
theorem exists_circleMap_of_periodic {g : ℝ → X} (hg : Continuous g)
    (hp : Function.Periodic g 1) :
    ∃ γ : C(Circle, X), ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = g s := by
  have hl : Continuous hp.lift := continuous_coinduced_dom.2 hg
  refine ⟨(⟨hp.lift, hl⟩ : C(AddCircle (1 : ℝ), X)).comp
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm, fun s => ?_⟩
  have h : AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (s : AddCircle (1 : ℝ)) =
      Circle.exp (2 * Real.pi * s) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rw [ContinuousMap.comp_apply, ← h]
  simp

/-! ### The holed disc -/

section Holes

variable {P : Type*} {c : P → ℂ} {r R : ℝ}

/-- A point within `r` of one centre is beyond `r` from the others. -/
theorem le_norm_of_ne_hole (hsep : Pairwise fun i j => 2 * r ≤ ‖c i - c j‖) {i j : P}
    (hij : i ≠ j) {x : ℂ} (h : ‖x - c i‖ ≤ r) : r ≤ ‖x - c j‖ := by
  linarith [hsep hij, norm_sub_le_norm_sub_add_norm_sub (c i) x (c j), norm_sub_rev (c i) x]

/-- **The disc less the centres retracts onto the holed disc**, radially in each hole. -/
theorem exists_holeRetraction [Finite P] (hr : 0 < r) (hin : ∀ i, ‖c i‖ + r ≤ R)
    (hsep : Pairwise fun i j => 2 * r ≤ ‖c i - c j‖) :
    ∃ ρ : ℂ → ℂ, ContinuousOn ρ {x | ∀ i, x ≠ c i} ∧
      (∀ x, ‖x‖ ≤ R → (∀ i, x ≠ c i) → ‖ρ x‖ ≤ R ∧ ∀ i, r ≤ ‖ρ x - c i‖) ∧
      (∀ x, (∀ i, r ≤ ‖x - c i‖) → ρ x = x) ∧
      ∀ i z, z ≠ 0 → ‖z‖ ≤ r → ρ (c i + z) = c i + (r / ‖z‖) • z := by
  classical
  cases nonempty_fintype P
  set ρ : ℂ → ℂ := fun x => x + ∑ i, (max 0 (r / ‖x - c i‖ - 1) : ℝ) • (x - c i)
  have hterm : ∀ x i, r ≤ ‖x - c i‖ → (max 0 (r / ‖x - c i‖ - 1) : ℝ) = 0 := fun x i h =>
    max_eq_left (sub_nonpos.2 ((div_le_one (hr.trans_le h)).2 h))
  have hfix : ∀ x, (∀ i, r ≤ ‖x - c i‖) → ρ x = x := fun x hx =>
    add_eq_left.2 (Finset.sum_eq_zero fun i _ => by rw [hterm x i (hx i), zero_smul])
  have hnear : ∀ i z, z ≠ 0 → ‖z‖ ≤ r → ρ (c i + z) = c i + (r / ‖z‖) • z := fun i z hz h => by
    have hp := norm_pos_iff.2 hz
    show c i + z + _ = _
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [hterm _ j (le_norm_of_ne_hole hsep (Ne.symm hj) (by simpa using h)), zero_smul])
      (fun hn => absurd (Finset.mem_univ i) hn), add_sub_cancel_left,
      max_eq_right (sub_nonneg.2 ((one_le_div hp).2 h)), sub_smul, one_smul]
    abel
  refine ⟨ρ, ?_, fun x hx hne => ?_, hfix, hnear⟩
  · refine continuousOn_id.add (continuousOn_finsetSum _ fun i _ => ?_)
    refine ContinuousOn.smul (f := fun x : ℂ => (max 0 (r / ‖x - c i‖ - 1) : ℝ)) ?_
      (show ContinuousOn (fun x : ℂ => x - c i) _ from continuousOn_id.sub continuousOn_const)
    exact continuousOn_const.sup ((continuousOn_const.div (by fun_prop) fun x hx =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 ((hx : ∀ i, x ≠ c i) i))).sub continuousOn_const)
  · by_cases h : ∃ i, ‖x - c i‖ < r
    · obtain ⟨i, hi⟩ := h
      obtain ⟨z, rfl⟩ : ∃ z, x = c i + z := ⟨x - c i, by abel⟩
      rw [add_sub_cancel_left] at hi
      have hz : z ≠ 0 := fun h => hne i (by rw [h, add_zero])
      have hn : ‖(r / ‖z‖) • z‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
      rw [hnear i z hz hi.le]
      refine ⟨(norm_add_le _ _).trans (by rw [hn]; exact hin i), fun j => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [add_sub_cancel_left, hn]
      · exact le_norm_of_ne_hole hsep hij (by rw [add_sub_cancel_left, hn])
    · push Not at h
      rw [hfix x h]
      exact ⟨hx, h⟩

/-- **A disc less small round holes is path connected.** -/
theorem isPathConnected_roundHoles [Finite P] (hr : 0 < r) (hR : 0 < R)
    (hin : ∀ i, ‖c i‖ + r ≤ R) (hsep : Pairwise fun i j => 2 * r ≤ ‖c i - c j‖) :
    IsPathConnected {x : ℂ | ‖x‖ ≤ R ∧ ∀ i, r ≤ ‖x - c i‖} := by
  obtain ⟨ρ, hρc, hρm, hρid, -⟩ := exists_holeRetraction hr hin hsep
  set Q : ℂ → ℂ := fun x => (R / max R ‖x‖) • x with hQ
  have hQc : Continuous Q := (continuous_const.div (continuous_const.max continuous_norm) fun x =>
    (hR.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hQid : ∀ x, ‖x‖ ≤ R → Q x = x := fun x hx => by
    rw [hQ]
    simp only [max_eq_left hx, div_self hR.ne', one_smul]
  have hQle : ∀ x, ‖Q x‖ ≤ R := fun x => by
    have hm : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
    rw [hQ, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  have hQne : ∀ x, x ∈ (range c)ᶜ → ∀ i, Q x ≠ c i := fun x hx i he => by
    rcases le_or_gt ‖x‖ R with h | h
    · exact hx ⟨i, (hQid x h ▸ he).symm⟩
    · have hn : ‖Q x‖ = R := by
        rw [hQ, norm_smul, max_eq_right h.le, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (hR.trans h).ne']
      linarith [hin i, he ▸ hn]
  have hC : IsPathConnected (range c)ᶜ :=
    (finite_range c).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  convert hC.image' (f := ρ ∘ Q) (hρc.comp hQc.continuousOn fun x hx => hQne x hx) using 1
  refine Subset.antisymm (fun x hx => ⟨x, ?_, ?_⟩) ?_
  · rintro ⟨i, rfl⟩
    simpa [hr.not_ge] using hx.2 i
  · rw [Function.comp_apply, hQid x hx.1, hρid x hx.2]
  · rintro _ ⟨x, hx, rfl⟩
    exact hρm _ (hQle x) (hQne x hx)

/-- **The circle of a holed disc has weight one in the circles of the holes.** -/
theorem LoopWeight.of_roundHoles [Finite P] (hr : 0 < r) (hR : 0 < R)
    (hin : ∀ i, ‖c i‖ + r ≤ R) (hsep : Pairwise fun i j => 2 * r ≤ ‖c i - c j‖) {F : ℂ → X}
    (hF : ContinuousOn F {x | ‖x‖ ≤ R ∧ ∀ i, r ≤ ‖x - c i‖}) {bd : C(Circle, X)}
    (hbd : ∀ z : Circle, bd z = F (R * z)) (hole : P → C(Circle, X))
    (hhole : ∀ i (z : Circle), hole i z = F (c i + r * z)) :
    LoopWeight (range hole) 1 bd := by
  obtain ⟨ρ, hρc, hρm, hρid, hρnear⟩ := exists_holeRetraction hr hin hsep
  have hs : 0 < r / 4 := by linarith
  have hnorm : ∀ i x, squareNorm (x - c i) ≤ r / 4 → ‖x - c i‖ ≤ r / 2 := fun i x h =>
    (norm_le_two_mul_squareNorm _).trans (by linarith)
  have hne : ∀ x, (∀ i, r / 4 ≤ squareNorm (x - c i)) → ∀ i, x ≠ c i := by
    rintro x h i rfl
    have := h i
    simp [squareNorm] at this
    linarith
  intro g hg
  rw [weightSubgroup]
  refine Subgroup.normalClosure_mono ?_ (mem_normalClosure_of_holedDisc (f := F ∘ ρ) hR
    (fun _ => hs) (fun i x h => by
      linarith [hin i, hnorm i x h, norm_le_norm_add_norm_sub' x (c i), norm_sub_rev x (c i)])
    (fun i j hij x h => by
      by_contra hj
      linarith [hsep hij, norm_sub_le_norm_sub_add_norm_sub (c i) x (c j), norm_sub_rev (c i) x,
        hnorm i x h, hnorm j x (not_lt.1 hj)])
    (hF.comp (hρc.mono fun x hx => hne x hx.2) fun x hx => hρm x hx.1 (hne x hx.2))
    (bd := bd) ?_ hole ?_ hg)
  · exact fun h ⟨i, hi⟩ => ⟨hole i, mem_range_self i, hi⟩
  · intro z
    have hn : ‖(R : ℂ) * z‖ = R := by simp [abs_of_pos hR, Circle.norm_coe]
    rw [hbd, Function.comp_apply, hρid _ fun i => by
      linarith [hin i, norm_le_norm_add_norm_sub' ((R : ℂ) * z) (c i),
        norm_sub_rev ((R : ℂ) * z) (c i)]]
  · intro i z
    have hz := squareNorm_pos z.coe_ne_zero
    have hk : 0 < r / 4 / squareNorm (z : ℂ) := by positivity
    have he : squareCircle (r / 4) z = (r / 4 / squareNorm (z : ℂ)) • (z : ℂ) := rfl
    have hn : ‖squareCircle (r / 4) z‖ = r / 4 / squareNorm (z : ℂ) := by
      rw [he, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hk.le]
    rw [hhole, Function.comp_apply, hρnear i _ (norm_pos_iff.1 (hn ▸ hk))
      (by linarith [norm_le_two_mul_squareNorm (squareCircle (r / 4) z),
        squareNorm_squareCircle hs.le z]), hn, he, smul_smul, div_mul_cancel₀ _ hk.ne',
      Complex.real_smul]

end Holes

/-! ### The punctured torus -/

section Torus

variable {f : ℂ → X} {r : ℝ}

/-- A line through a height `r` away from the integers misses the punctures. -/
theorem mem_puncturedPlane_of_le_abs_im {z : ℂ} (h : ∀ n : ℤ, r ≤ |z.im - n|) :
    z ∈ puncturedPlane r := fun l hl => by
  obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 hl
  exact (h n).trans (le_trans (by rw [Complex.sub_im, hn]) (Complex.abs_im_le_norm _))

omit [TopologicalSpace X] in
/-- Periodicity by one. -/
theorem periodic_line (hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z)
    {q d : ℂ} (hd : d ∈ gaussLattice) (hq : ∀ s : ℝ, q + s * d ∈ puncturedPlane r) :
    Function.Periodic (fun s : ℝ => f (q + s * d)) 1 := fun s => by
  show f (q + ((s + 1 : ℝ) : ℂ) * d) = f (q + s * d)
  rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, ← add_assoc]
  exact hper _ (hq s) d hd

/-- **The puncture of a torus has weight one in a horizontal line.** -/
theorem LoopWeight.of_puncturedTorus (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hf : ContinuousOn f (puncturedPlane r))
    (hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z) {q : ℂ}
    (hq : ∀ n : ℤ, r ≤ |q.im - n|) {line circ : C(Circle, X)}
    (hline : ∀ s : ℝ, line (Circle.exp (2 * Real.pi * s)) = f (q + s))
    (hcirc : ∀ z : Circle, circ z = f (r * z)) : LoopWeight {line} 1 circ := by
  set a : ℂ := -(1 + Complex.I) / 2 with ha
  have hai : a.im = -(1 / 2) := by simp [ha]; ring
  have hline' : ∀ z : ℂ, z.im = -(1 / 2) → ∀ n : ℤ, r ≤ |z.im - n| := fun z hz n => by
    rw [hz]
    rcases le_or_gt 0 n with h | h
    · have : (0 : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_pos (by linarith)]
      linarith
  have hu0 : ∀ s : ℝ, a + s ∈ puncturedPlane r := fun s =>
    mem_puncturedPlane_of_le_abs_im (hline' _ (by simp [hai]))
  have hv0 : ∀ s : ℝ, a + s * Complex.I ∈ puncturedPlane r := fun s l hl => by
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have h := hline' ((m : ℂ) + a.im * Complex.I) (by simp [hai]) m
    simpa [hai, hm, ha, neg_div, abs_sub_comm] using h
  have hu1 := periodic_line hper (q := a) (d := 1)
    (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩) fun s => by simpa using hu0 s
  simp only [mul_one] at hu1
  obtain ⟨u, hu⟩ := exists_circleMap_of_periodic
    (hf.comp_continuous (f := fun s : ℝ => a + s) (by fun_prop) hu0) hu1
  obtain ⟨v, hv⟩ := exists_circleMap_of_periodic
    (hf.comp_continuous (f := fun s : ℝ => a + s * Complex.I) (by fun_prop) hv0)
    (periodic_line hper (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) hv0)
  have hsub : {z : ℂ | ∀ l ∈ gaussLattice, r ≤ squareNorm (z - l)} ⊆ puncturedPlane r :=
    fun z hz l hl => (hz l hl).trans (squareNorm_le_norm' _)
  let hole : C(Circle, X) := ⟨fun z => f (squareCircle r z), hf.comp_continuous
    (squareCircle r).continuous fun z => mem_puncturedPlane hr'
      ((squareNorm_squareCircle hr.le z).ge.trans (squareNorm_le_norm' _))
      ((norm_le_two_mul_squareNorm _).trans (by rw [squareNorm_squareCircle hr.le]; linarith))⟩
  have hh : LoopWeight {u} 1 hole := fun g hg => by
    rw [weightSubgroup]
    refine Subgroup.normalClosure_mono (fun h hu' => (⟨u, rfl, hu'⟩ : h ∈ loopElements {u} _))
      (mem_normalClosure_of_holedTorus hr (by linarith) (hf.mono hsub)
        (fun z hz => hper z (hsub hz)) hu hv (fun _ => rfl) hg).1
  -- the square is the circle
  have hsc : hole.Homotopic circ := by
    set k : I → Circle → ℂ := fun t z =>
      (((t : ℝ) + (1 - t) / squareNorm (z : ℂ)) * r : ℝ) • (z : ℂ) with hk
    have hkc : Continuous fun x : I × Circle => k x.1 x.2 := by
      refine Continuous.smul ((((continuous_subtype_val.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
          (continuous_squareNorm.comp (continuous_subtype_val.comp continuous_snd))
          fun x : I × Circle => (squareNorm_pos (Circle.coe_ne_zero x.2)).ne')).mul
            continuous_const)) ?_
      fun_prop
    have hkm : ∀ x : I × Circle, k x.1 x.2 ∈ puncturedPlane r := by
      rintro ⟨⟨t, ht0, ht1⟩, z⟩
      have hz := squareNorm_pos z.coe_ne_zero
      have h1 : squareNorm (z : ℂ) ≤ 1 :=
        (squareNorm_le_norm' _).trans_eq (Circle.norm_coe z)
      have h2 : 1 / 2 ≤ squareNorm (z : ℂ) := by
        linarith [norm_le_two_mul_squareNorm (z : ℂ), Circle.norm_coe z]
      have h3 : 1 - t ≤ (1 - t) / squareNorm (z : ℂ) := le_div_self (by linarith) hz h1
      have h4 : (1 - t) / squareNorm (z : ℂ) ≤ (1 - t) * 2 := by
        rw [div_le_iff₀ hz]
        nlinarith
      have hpos : 0 ≤ (t + (1 - t) / squareNorm (z : ℂ)) * r :=
        mul_nonneg (by linarith [le_trans (sub_nonneg.2 ht1) h3]) hr.le
      refine mem_puncturedPlane hr' ?_ ?_ <;>
        rw [hk, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos] <;> nlinarith
    exact ⟨{ toFun := fun x => f (k x.1 x.2)
             continuous_toFun := hf.comp_continuous hkc hkm
             map_zero_left := fun z => by
               show f _ = f _
               congr 1
               simp only [hk, Icc.coe_zero, zero_add, sub_zero, one_div_mul_eq_div]
               rfl
             map_one_left := fun z => by
               rw [hcirc]
               simp [hk] }⟩
  -- the two lines are homotopic
  have hul : LoopWeight {line} 1 u := by
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, r - 1 ≤ q.im - n ∧ q.im - n ≤ -r := by
      refine ⟨⌊q.im⌋ + 1, ?_, ?_⟩ <;>
        [skip; skip] <;> push_cast
      · have := hq ⌊q.im⌋
        rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))] at this
        linarith
      · have := hq (⌊q.im⌋ + 1)
        push_cast at this
        rw [abs_of_neg (by linarith [Int.lt_floor_add_one q.im])] at this
        linarith
    set q' : ℂ := q - n * Complex.I with hq'
    have hlat : (n : ℂ) * Complex.I ∈ gaussLattice :=
      mem_gaussLattice.2 ⟨⟨0, by simp⟩, n, by simp⟩
    have hm : ∀ (t : I) (s : ℝ), a + (t : ℝ) • (q' - a) + s ∈ puncturedPlane r := fun t s => by
      refine mem_puncturedPlane_of_le_abs_im fun m => ?_
      obtain ⟨t, ht0, ht1⟩ := t
      have hi : (a + t • (q' - a) + (s : ℂ)).im =
          (1 - t) * -(1 / 2) + t * (q.im - n) := by simp [hq', hai]; ring
      rw [hi]
      set y := (1 - t) * -(1 / 2) + t * (q.im - n) with hy
      have h1 : r - 1 ≤ y := by nlinarith
      have h2 : y ≤ -r := by nlinarith
      rcases le_or_gt 0 m with h | h
      · have : (0 : ℝ) ≤ m := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        rw [abs_of_pos (by linarith)]
        linarith
    let Φ : C(I × I, X) := ⟨fun x => f (a + (x.1 : ℝ) • (q' - a) + (x.2 : ℝ)),
      hf.comp_continuous (by fun_prop) fun x => hm _ _⟩
    have hend : ∀ s : ℝ, f (q' + s) = f (q + s) := fun s => by
      have h := hm 1 s
      rw [Icc.coe_one, one_smul, add_sub_cancel] at h
      rw [← hper _ h _ hlat]
      congr 1
      simp only [hq']
      abel
    have hhom : u.Homotopic line := by
      refine FundamentalGroup.homotopic_of_square Φ (fun t => ?_) (fun s => ?_) fun s => ?_
      · show f _ = f _
        rw [← hper _ (hm t (0 : I)) 1 (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩)]
        simp
      · show u _ = f _
        rw [hu]
        simp
      · show line _ = f _
        rw [hline, Icc.coe_one, one_smul, add_sub_cancel, hend]
    exact (LoopWeight.of_mem_set (mem_singleton line)).of_homotopic hhom.symm
  have := (hh.map_of_forall (ContinuousMap.id X) (R := {line}) (c := 1) fun s hs => by
    rw [mem_singleton_iff.1 hs, ContinuousMap.id_comp]
    exact hul).of_homotopic (by simpa using hsc)
  simpa using this

end Torus

/-- **The circle of a stage has weight one in the lines of its tori**: a disc less round holes,
with tubes and punctured tori on the holes, one horizontal line of each being in `S`. -/
theorem LoopWeight.of_stage {P : Type*} [Finite P] {c : P → ℂ} {r R h : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (hR : 0 < R) (hh : 0 ≤ h) (hin : ∀ i, ‖c i‖ + r ≤ R)
    (hsep : Pairwise fun i j => 2 * r ≤ ‖c i - c j‖)
    {F : ℂ → X} (hF : ContinuousOn F {x | ‖x‖ ≤ R ∧ ∀ i, r ≤ ‖x - c i‖})
    {G : P → ℂ × ℝ → X} (hG : ∀ i, ContinuousOn (G i) (sphere 0 r ×ˢ Icc 0 h))
    {H : P → ℂ → X} (hH : ∀ i, ContinuousOn (H i) (puncturedPlane r))
    (hper : ∀ i, ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, H i (z + l) = H i z)
    (hfoot : ∀ i, ∀ a ∈ sphere (0 : ℂ) r, G i (a, 0) = F (c i + a))
    (htop : ∀ i, ∀ a ∈ sphere (0 : ℂ) r, G i (a, h) = H i a)
    {S : Set C(Circle, X)} (hS : ∀ i, ∃ line ∈ S, ∃ q : ℂ, (∀ n : ℤ, r ≤ |q.im - n|) ∧
      ∀ s : ℝ, line (Circle.exp (2 * Real.pi * s)) = H i (q + s))
    {bd : C(Circle, X)} (hbd : ∀ z : Circle, bd z = F (R * z)) : LoopWeight S 1 bd := by
  have hmem : ∀ z : Circle, (r : ℂ) * z ∈ sphere (0 : ℂ) r := fun z => by
    simp [abs_of_pos hr, Circle.norm_coe]
  have hGc : ∀ (i : P) (t : ℝ), t ∈ Icc 0 h →
      Continuous fun z : Circle => G i ((r : ℂ) * z, t) := fun i t ht =>
    (hG i).comp_continuous (by fun_prop) fun z => ⟨hmem z, ht⟩
  let foot : P → C(Circle, X) := fun i => ⟨_, hGc i 0 (left_mem_Icc.2 hh)⟩
  have h1 := LoopWeight.of_roundHoles hr hR hin hsep hF hbd foot fun i z => hfoot i _ (hmem z)
  have h2 : ∀ i, LoopWeight S 1 (foot i) := fun i => by
    obtain ⟨line, hl, q, hq, hline⟩ := hS i
    let top : C(Circle, X) := ⟨_, hGc i h (right_mem_Icc.2 hh)⟩
    have hhom : (foot i).Homotopic top := ⟨
      { toFun := fun x => G i ((r : ℂ) * x.2, x.1 * h)
        continuous_toFun := (hG i).comp_continuous (by fun_prop) fun x => ⟨hmem _,
          mul_nonneg x.1.2.1 hh, mul_le_of_le_one_left hh x.1.2.2⟩
        map_zero_left := fun z => by simp [foot]
        map_one_left := fun z => by simp [top] }⟩
    exact ((LoopWeight.of_puncturedTorus hr hr' (hH i) (hper i) hq hline
      (circ := top) fun z => htop i _ (hmem z)).mono (singleton_subset_iff.2 hl)).of_homotopic
      hhom.symm
  have h3 := h1.map_of_forall (ContinuousMap.id X) (R := S) (c := 1) fun s hs => by
    obtain ⟨i, rfl⟩ := hs
    rw [ContinuousMap.id_comp]
    exact h2 i
  simpa using h3

end DiscEmbedding

end
