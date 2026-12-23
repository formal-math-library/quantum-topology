/-
The annuli of the frontier of the realisation.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EssentialBands
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.ChainTube
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Word
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Lemmas.TopManifold.Corner

/-!
# The annuli of the frontier of the realisation

The tube of a chain of gaps is a product neighbourhood of an annulus, which meets the middle discs
straight in one chord for each slab and leaves each ball through another side than the one it came
in by: it is normal, so essential.  Two such annuli that meet are one, and together they make the
frontier of the realisation.

## Main results

* `SkeinStructure.Guts.DiscSystem.Mating.Chain.isEssentialAnnulus_band`
* `SkeinStructure.Guts.DiscSystem.exists_annuli_realisation`
-/

open Set Metric Topology Filter Function
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

namespace Mating.Chain

variable {M : Mating D} {W : WallFamily M} (C : M.Chain) (hX : IsPared P) (hD : D.IsPrime)
include hX hD

omit hD in
private theorem isOpenEmbedding_of_boundary {c : (Circle × I) × ℝ → X} (hc : Continuous c)
    (hinj : Injective c)
    (hbd : ∀ p, c p ∈ TopManifold.boundary 3 X ↔ p.1.2 = 0 ∨ p.1.2 = 1) : IsOpenEmbedding c := by
  refine isOpenEmbedding_of_mem_boundary_iff
    ((TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval).prod_one
        TopManifold.isTopologicalManifold_real) hX.isManifold hc hinj fun p => ?_
  rw [hbd, TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
    (TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
      (TopManifold.exists_chart_circle p.1.1)
      (TopManifold.exists_halfSpaceChart_unitInterval p.1.2))
    ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, trivial⟩,
    TopManifold.boundary_circle_prod_unitInterval]
  rfl

omit hX hD in
/-- The word of a turn has a letter for each slab. -/
private theorem length_word_tube [T2Space X] (x₀ : ℝ) (hx₀ : ∀ j : ℤ, x₀ ≠ j + 3 / 4) {a : X}
    (δ : Path a a) (hδ : ∀ v : I, δ v = C.tube W (x₀ + C.period * (v : ℝ), 0, 0)) :
    (D.word δ).toWord.length = C.period := by
  have hk : (0 : ℝ) < C.period := by exact_mod_cast C.period_pos
  set j₀ : ℤ := ⌈x₀ - 3 / 4⌉
  have h0 : x₀ - 3 / 4 < j₀ :=
    (Int.le_ceil _).lt_of_ne fun e => hx₀ j₀ (by linarith [e])
  have h1 : (j₀ : ℝ) < x₀ - 3 / 4 + 1 := Int.ceil_lt_add_one _
  let num : Fin C.period → ℝ := fun n => j₀ + (n : ℕ) + 3 / 4 - x₀
  have hnum : ∀ n, 0 < num n ∧ num n < C.period := fun n => by
    have hn : ((n : ℕ) : ℝ) + 1 ≤ C.period := by exact_mod_cast n.2
    have hn0 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
    constructor <;> simp only [num] <;> linarith
  let s : Fin C.period → I := fun n => ⟨num n / C.period, div_nonneg (hnum n).1.le hk.le,
    (div_le_one hk).2 (hnum n).2.le⟩
  have hs : ∀ n, x₀ + C.period * (s n : ℝ) = (j₀ + (n : ℕ) : ℤ) + 3 / 4 := fun n => by
    show x₀ + C.period * (num n / C.period) = _
    rw [mul_div_cancel₀ _ hk.ne']
    push_cast
    simp only [num]
    ring
  let l : Fin C.period → Fin m × Bool := fun n => (C.gap (j₀ + (n : ℕ) + 1)).1.1
  have hmid : ∀ v, δ v ∈ D.middle → v ∈ range s := fun v hv => by
    obtain ⟨j, hj⟩ := (C.tube_mem_middle_iff _).1 (hδ v ▸ hv)
    dsimp only at hj
    have hv0 : 0 ≤ (C.period : ℝ) * v := mul_nonneg hk.le v.2.1
    have hv1 : (C.period : ℝ) * v ≤ C.period := by nlinarith [v.2.2]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j = j₀ + n := Int.le.dest (Int.ceil_le.2 (by linarith)) |>.imp
      fun _ h => h.symm
    have hnlt : n < C.period := by
      have : (n : ℝ) < C.period := by
        rw [hn] at hj
        push_cast at hj
        linarith
      exact_mod_cast this
    refine ⟨⟨n, hnlt⟩, Subtype.ext (mul_left_cancel₀ hk.ne' ?_)⟩
    have := hs ⟨n, hnlt⟩
    dsimp only at this
    rw [← hn] at this
    linarith
  have hl : ∀ n, D.CrossesAt δ (l n) (s n) := by
    intro n
    set j := j₀ + ((n : ℕ) : ℤ)
    have hev : ∀ᶠ v : I in 𝓝 (s n), δ v = D.slab (C.gap (j + 1)).1.1.1
        (D.gapPoint (C.gap (j + 1)) (W.width 0) (turn (C.turnAt (j + 1)) 0),
          height (C.gap (j + 1)).1.1.2 *
            ramp (π / C.period) (2 * C.period * ((v : ℝ) - s n))) := by
      have hcont : Continuous fun v : I => x₀ + C.period * (v : ℝ) - j := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_mem
        (Icc_mem_nhds (a := (1 / 2 : ℝ)) (b := 1) (by rw [hs]; linarith) (by rw [hs]; linarith))]
        with v hv
      rw [hδ, show x₀ + C.period * (v : ℝ) = j + (x₀ + C.period * (v : ℝ) - j) by ring,
        C.tube_eq_piece j ⟨by linarith [hv.1], hv.2⟩, C.piece_of_mem_slab hv,
        show 2 * (x₀ + C.period * (v : ℝ) - j) - 3 / 2 = 2 * C.period * ((v : ℝ) - s n) by
          linarith [hs n]]
    have hh : height (l n).2 * height (l n).2 = 1 := by cases (l n).2 <;> simp [height]
    have hm := strictMono_ramp C.slope_pos C.slope_lt
    have hr0 : ramp (π / C.period) 0 = 0 := by
      rw [ramp_of_abs_le (by norm_num), mul_zero]
    refine ⟨hev.self_of_nhds ▸ mem_range_self _, ?_, ?_⟩
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
        with v hv (hvs : s n < v)
      refine ⟨_, ?_, hv.symm⟩
      show 0 < height (l n).2 * (height (l n).2 * _)
      rw [← mul_assoc, hh, one_mul, ← hr0]
      exact hm (mul_pos (by positivity) (sub_pos.2 hvs))
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
        with v hv (hvs : v < s n)
      refine ⟨_, ?_, hv.symm⟩
      show height (l n).2 * (height (l n).2 * _) < 0
      rw [← mul_assoc, hh, one_mul, ← hr0]
      exact hm (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hvs))
  rw [D.word_eq_mk_of_crossesAt (γ := δ) (s := s)
    (fun a b hab => div_lt_div_of_pos_right (by
      simp only [num]
      linarith [show ((a : ℕ) : ℝ) < (b : ℕ) by exact_mod_cast hab]) hk)
    (fun n => div_pos (hnum n).1 hk) (fun n => (div_lt_one hk).2 (hnum n).2) l hmid hl]
  refine (length_word_eq_iff l).2 fun n hn hi => ?_
  simp only [l] at hi ⊢
  rw [show j₀ + ((n + 1 : ℕ) : ℤ) + 1 = j₀ + (n : ℤ) + 1 + 1 by push_cast; ring,
    C.gap_succ (j₀ + (n : ℤ) + 1)] at hi ⊢
  set q := C.gap (j₀ + (n : ℤ) + 1)
  have hne := M.mate_side_ne q
  simp only [flipGap] at hi ⊢
  by_contra hb
  refine hne (Prod.ext hi.symm ?_)
  revert hb
  cases q.1.1.2 <;> cases (M.mate q).1.1.2 <;> simp

/-- **The band of a chain is an essential annulus.** -/
theorem isEssentialAnnulus_band (hP : Manifold3.IsIncompressiblePair P) :
    Manifold3.IsEssentialAnnulus P (C.band W) := by
  have := hX.t2Space
  have htw := C.twist_eq_false hX hD W hP.2.2.1
  have hk : (0 : ℝ) < C.period := by exact_mod_cast C.period_pos
  let pos : ℝ → ℝ := fun θ => C.period * θ / (2 * π)
  have hpos : Continuous pos := by fun_prop
  let c : (Circle × I) × ℝ → X := fun p =>
    C.tube W (pos (surjInv Circle.exp_surjective p.1.1), p.1.2, p.2)
  have hexp : ∀ (θ : ℝ) (u : I) (t : ℝ),
      c ((Circle.exp θ, u), t) = C.tube W (pos θ, u, t) := fun θ u t => by
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (surjInv_eq Circle.exp_surjective (Circle.exp θ))
    have hper : Periodic (fun x => C.tube W (x, u, t)) (C.period : ℝ) := fun x => by
      simp [C.tube_add_period, htw, turn]
    show C.tube W (pos _, u, t) = _
    rw [show pos (surjInv Circle.exp_surjective (Circle.exp θ)) = pos θ + l * C.period by
      simp only [pos, hl]; field_simp]
    exact hper.int_mul l (pos θ)
  have hcont : Continuous c := by
    have hq : IsOpenQuotientMap (Circle.exp : ℝ → Circle) := ⟨Circle.exp_surjective,
      Circle.exp.continuous, Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    refine ((hq.prodMap .id).prodMap .id).continuous_comp_iff.1 ?_
    rw [show c ∘ Prod.map (Prod.map Circle.exp (id : I → I)) (id : ℝ → ℝ) =
      fun p => C.tube W (pos p.1.1, p.1.2, p.2) from funext fun p => hexp _ _ _]
    exact C.continuous_tube.comp (by fun_prop)
  have hinj : Injective c := by
    rintro ⟨⟨w, u⟩, t⟩ ⟨⟨w', u'⟩, t'⟩ h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective w'
    rw [hexp, hexp] at h
    obtain ⟨l, hl, ht, hu⟩ := C.tube_inj hX hD h
    dsimp only at hl ht hu
    obtain rfl := ht
    obtain rfl := hu (Or.inr htw)
    refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨-l, ?_⟩) rfl) rfl
    simp only [pos] at hl
    field_simp at hl
    push_cast
    nlinarith [hl, Real.pi_pos, hk]
  have hopen : IsOpenEmbedding c := isOpenEmbedding_of_boundary hX hcont hinj fun p => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1.1
    rw [show p = ((Circle.exp θ, p.1.2), p.2) by rw [hθ], hexp]
    exact C.tube_mem_boundary_iff hD _
  let β : C(Circle × I, X) := ⟨fun p => c (p, 0), hcont.comp (by fun_prop)⟩
  have hrange : range β = C.band W := by
    rw [← C.range_tube]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, u⟩, rfl⟩
      exact ⟨(pos (surjInv Circle.exp_surjective w), u), rfl⟩
    · rintro _ ⟨⟨x, u⟩, rfl⟩
      refine ⟨(Circle.exp (2 * π * x / C.period), u), ?_⟩
      show c _ = _
      rw [hexp]
      congr 2
      simp only [pos]
      field_simp
  rw [← hrange]
  -- the parameters of the crossings
  let at' : Fin C.period → Circle := fun n =>
    Circle.exp (2 * π * ((n : ℕ) + 3 / 4) / C.period)
  have hT : ∀ θ, Circle.exp θ ∈ range at' ↔ ∃ j : ℤ, pos θ = j + 3 / 4 := fun θ => by
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 hn.symm
      refine ⟨(n : ℕ) + l * C.period, ?_⟩
      simp only [pos, hl]
      push_cast
      field_simp
      ring
    · rintro ⟨j, hj⟩
      have hn : j % (C.period : ℤ) ≥ 0 ∧ j % (C.period : ℤ) < C.period :=
        ⟨Int.emod_nonneg _ (by exact_mod_cast C.period_pos.ne'),
          Int.emod_lt_of_pos _ (by exact_mod_cast C.period_pos)⟩
      refine ⟨⟨(j % (C.period : ℤ)).toNat, by omega⟩, Circle.exp_eq_exp.2 ⟨-(j / C.period), ?_⟩⟩
      have e : ((j % (C.period : ℤ)).toNat : ℝ) =
          j - C.period * ((j / (C.period : ℤ) : ℤ) : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hn.1, Int.emod_def]
        push_cast
        ring
      simp only [pos] at hj
      field_simp at hj
      rw [e]
      push_cast
      field_simp
      linarith
  have hcard : (range at').ncard = C.period := by
    rw [ncard_range_of_injective ?_, Nat.card_fin]
    intro n n' h
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h
    field_simp at hl
    have e : ((n : ℕ) : ℝ) = (n' : ℕ) + l * C.period := by nlinarith [Real.pi_pos]
    have e' : ((n : ℕ) : ℤ) = (n' : ℕ) + l * C.period := by exact_mod_cast e
    rcases lt_trichotomy l 0 with h0 | rfl | h0
    · nlinarith [n.2, n'.2]
    · exact Fin.ext (by omega)
    · nlinarith [n.2, n'.2]
  have hmid : ∀ p, β p ∈ D.middle ↔ p.1 ∈ range at' := fun p => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    rw [show p = (Circle.exp θ, p.2) by rw [hθ]]
    show c _ ∈ _ ↔ _
    rw [hexp, C.tube_mem_middle_iff, hT]
  refine isEssentialAnnulus_of_normal hD c hopen (fun z => ?_) β (fun p => rfl)
    ⟨range at', finite_range _, ⟨hmid, ?_⟩, ?_⟩
    ⟨at' ⟨0, C.period_pos⟩, 0, (hmid _).2 (mem_range_self _)⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hexp, hexp]
    exact ⟨C.tube_end_mem hD _ (Or.inl rfl), C.tube_end_mem hD _ (Or.inr rfl)⟩
  · intro z hz
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨j, hj⟩ := (hT θ).1 hz
    set q := C.gap (j + 1)
    refine ⟨q.1.1.1, ⟨fun s => D.gapPoint q 0 (turn (C.turnAt (j + 1)) s),
      continuous_gapPoint q continuous_const (continuous_turn _)⟩,
      height q.1.1.2, π / (8 * C.period), by cases q.1.1.2 <;> simp [height], by positivity, ?_,
      fun τ hτ s => ?_⟩
    · obtain ⟨h0, h1, hne⟩ := gapPoint_ends_mem_edges hD q (t := 0) (by simp)
      show D.gapPoint q 0 (turn _ 1) ∉ connectedComponentIn _ (D.gapPoint q 0 (turn _ 0))
      cases C.turnAt (j + 1)
      · exact hne
      · simp only [turn, cond_true, unitInterval.symm_zero, unitInterval.symm_one]
        intro h
        rw [← connectedComponentIn_eq h] at hne
        exact hne (mem_connectedComponentIn h1)
    · show c ((Circle.exp θ * Circle.exp τ, s), 0) = _
      have hy : |C.period * τ / π| ≤ 1 / 8 := by
        rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
        rw [le_div_iff₀ (by positivity)] at hτ
        linarith
      obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      rw [← Circle.exp_add, hexp, show pos (θ + τ) = j + (3 / 4 + C.period * τ / π / 2) by
          simp only [pos] at hj ⊢; rw [mul_add, add_div, hj]; field_simp; ring,
        C.tube_eq_piece j ⟨by linarith, by linarith⟩,
        C.piece_of_mem_slab ⟨by linarith, by linarith⟩, W.width_zero,
        show 2 * (3 / 4 + C.period * τ / π / 2) - 3 / 2 = C.period * τ / π by ring,
        ramp_of_abs_le hy]
      refine congrArg (D.slab _) (Prod.ext rfl ?_)
      show _ * _ = height q.1.1.2 * τ
      simp only [q]
      field_simp
  · intro z hz a δ hδ
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hcard]
    refine C.length_word_tube (W := W) (pos θ)
      (fun j e => hz ((hT θ).2 ⟨j, e⟩)) δ fun v => ?_
    rw [hδ]
    show c ((Circle.exp θ * Circle.exp _, 0), 0) = _
    rw [← Circle.exp_add, hexp]
    congr 2
    simp only [pos]
    field_simp

omit hX hD in
/-- A chain that has a gap, or its mate, of another covers the band of that. -/
private theorem band_subset {C' : M.Chain} {i : ℤ}
    (h : ∃ n, C'.gap n = C.gap i ∨ C'.gap n = M.mate (C.gap i)) : C.band W ⊆ C'.band W := by
  let S : Set D.gaps := {q | ∃ n, C'.gap n = q ∨ C'.gap n = M.mate q}
  have hup : ∀ j, C.gap j ∈ S → C.gap (j + 1) ∈ S := by
    rintro j ⟨n, hn | hn⟩
    · exact ⟨n + 1, Or.inl (by rw [C'.gap_succ, hn, C.gap_succ])⟩
    · refine ⟨n - 1, Or.inr ?_⟩
      have hn' := C'.gap_succ (n - 1)
      rw [sub_add_cancel, hn] at hn'
      rw [C.gap_succ, hn', flipGap_flipGap, M.mate_mate]
  have hdown : ∀ j, C.gap (j + 1) ∈ S → C.gap j ∈ S := by
    rintro j ⟨n, hn | hn⟩
    · refine ⟨n - 1, Or.inl ?_⟩
      have hn' := C'.gap_succ (n - 1)
      rw [sub_add_cancel, hn, C.gap_succ] at hn'
      simpa only [flipGap_flipGap, M.mate_mate] using
        (congrArg (fun q => M.mate (D.flipGap q)) hn').symm
    · refine ⟨n + 1, Or.inr ?_⟩
      rw [C'.gap_succ, hn, M.mate_mate, C.mate_gap_succ]
  have hall : ∀ d : ℤ, C.gap (i + d) ∈ S := fun d => by
    induction d using Int.induction_on with
    | zero => rwa [add_zero]
    | succ n ih =>
      rw [← add_assoc]
      exact hup _ ih
    | pred n ih => exact hdown _ (by rwa [add_assoc, sub_add_cancel])
  refine iUnion_subset fun j => ?_
  obtain ⟨n, hn | hn⟩ := show C.gap j ∈ S by simpa using hall (j - i)
  · refine subset_trans ?_ (C'.subset_band n)
    rw [hn]
  · refine union_subset ?_ ?_
    · rintro _ ⟨⟨a, u⟩, rfl⟩
      refine mem_iUnion.2 ⟨n, Or.inl ⟨(unitInterval.symm a, turn (M.rev (C.gap j)) u), ?_⟩⟩
      show W.wall (C'.gap n) _ = _
      rw [hn, W.wall_mate, turn_xor]
      simp [turn]
    · refine subset_trans ?_ (C'.subset_band (n + 1))
      rw [C'.gap_succ, hn, M.mate_mate]
      exact subset_union_right

/-- Two bands that meet are one. -/
theorem band_eq_of_mem {C' : M.Chain} {x : X} (h : x ∈ C.band W) (h' : x ∈ C'.band W) :
    C.band W = C'.band W := by
  suffices ∃ i n, C'.gap n = C.gap i ∨ C'.gap n = M.mate (C.gap i) by
    obtain ⟨i, n, hn⟩ := this
    refine (C.band_subset ⟨n, hn⟩).antisymm (C'.band_subset (i := n) ⟨i, ?_⟩)
    rcases hn with hn | hn
    exacts [Or.inl hn.symm, Or.inr (by rw [hn, M.mate_mate])]
  have hflip : ∀ i n, C'.gap n = D.flipGap (C.gap i) →
      ∃ i' n', C'.gap n' = C.gap i' ∨ C'.gap n' = M.mate (C.gap i') := fun i n hn => by
    refine ⟨i - 1, n, Or.inr ?_⟩
    rw [hn, ← C.mate_gap_succ, sub_add_cancel]
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- a point of a wall that is on a chord
  have hmixed : ∀ (C C' : M.Chain) (i n : ℤ) (a : I × I) (z : I) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      W.wall (C.gap i) (a, 0) = D.slab (C'.gap n).1.1.1 (D.gapPoint (C'.gap n) 0 z, t) →
      C'.gap n = C.gap i ∨ C'.gap n = M.mate (C.gap i) ∨
        C'.gap n = D.flipGap (C.gap i) ∨ C'.gap n = D.flipGap (M.mate (C.gap i)) := by
    intro C C' i n a z t ht he
    have hc := connectedComponentIn_subset _ _ (W.range_wall_subset (C.gap i)
      (mem_range_self (a, 0)))
    rw [he] at hc
    obtain ⟨b, rfl⟩ : ∃ b, t = height b := by
      have := (slab_mem_cut_iff _ _).1 hc
      rcases ht.1.lt_or_eq with h1 | rfl
      · exact ⟨true, ht.2.antisymm (not_lt.1 fun h2 => this ⟨h1, h2⟩)⟩
      · exact ⟨false, rfl⟩
    obtain ⟨a, u⟩ := a
    have key : ∀ (q : D.gaps) (v : I),
        D.gapSide q 0 v = D.side (C'.gap n).1.1.1 b (D.gapPoint (C'.gap n) 0 z) →
        C'.gap n = q ∨ C'.gap n = D.flipGap q := fun q v e => by
      obtain ⟨hs, hz⟩ := side_inj e
      exact (eq_of_gapPoint_eq hX hD (congrArg Prod.fst hs).symm h0 h0 hz).1
    rcases W.side_mem (C.gap i) ((a, u), 0) ⟨_, _, _, he⟩ with e | e <;> obtain rfl : a = _ := e
    · rw [W.wall_left, W.width_zero] at he
      rcases key _ _ he with e | e
      exacts [Or.inl e, Or.inr (Or.inr (Or.inl e))]
    · rw [W.wall_right, W.width_zero] at he
      rcases key _ _ he with e | e
      exacts [Or.inr (Or.inl e), Or.inr (Or.inr (Or.inr e))]
  obtain ⟨i, h⟩ := mem_iUnion.1 h
  obtain ⟨n, h'⟩ := mem_iUnion.1 h'
  rcases h with ⟨a, rfl⟩ | ⟨⟨z, t⟩, ⟨⟨v, rfl⟩, ht⟩, rfl⟩ <;>
    rcases h' with ⟨a', he⟩ | ⟨⟨z', t'⟩, ⟨⟨v', rfl⟩, ht'⟩, he⟩
  · refine ⟨i, n, by_contra fun hne => ?_⟩
    rw [not_or] at hne
    exact disjoint_left.1 (W.disjoint_wall _ _ hne.1 hne.2) ⟨_, rfl⟩ ⟨_, he⟩
  · rcases hmixed C C' i n a v' t' ht' he.symm with e | e | e | e
    · exact ⟨i, n, Or.inl e⟩
    · exact ⟨i, n, Or.inr e⟩
    · exact hflip _ _ e
    · exact ⟨i + 1, n, Or.inl (by rw [e, C.gap_succ])⟩
  · rcases hmixed C' C n i a' v t ht he with e | e | e | e
    · exact ⟨i, n, Or.inl e.symm⟩
    · exact ⟨i, n, Or.inr (by rw [e, M.mate_mate])⟩
    · exact hflip i n (by rw [e, flipGap_flipGap])
    · exact ⟨i, n + 1, Or.inl (by rw [C'.gap_succ, e])⟩
  · have hi : (C'.gap n).1.1.1 = (C.gap i).1.1.1 := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, he⟩ ⟨_, rfl⟩
    rw [hi] at he
    obtain ⟨hz, -⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective he.symm)
    rcases (eq_of_gapPoint_eq hX hD hi h0 h0 hz).1 with e | e
    exacts [⟨i, n, Or.inl e⟩, hflip _ _ e]

end Mating.Chain

/-- **The frontier of the realisation is made of disjoint essential annuli.** -/
theorem exists_annuli_realisation (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1)) :
    ∃ 𝒜 : Finset (Set X), (∀ A ∈ 𝒜, Manifold3.IsEssentialAnnulus P A) ∧
      (𝒜 : Set (Set X)).PairwiseDisjoint id ∧ frontier (D.realisation B.block) = ⋃ A ∈ 𝒜, A := by
  classical
  have := Fintype.ofFinite D.gaps
  choose C hC using M.exists_chain
  refine ⟨Finset.univ.image fun q => (C q).band W, fun A hA => ?_, ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hA
    exact (C q).isEssentialAnnulus_band hX hD hP
  · intro A hA A' hA' hne
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hA'
    exact disjoint_left.2 fun x hx hx' => hne ((C q).band_eq_of_mem hX hD hx hx')
  · simp only [hfr, Finset.set_biUnion_finset_image, Finset.mem_univ, iUnion_true,
      ← iUnion_union_distrib]
    refine Subset.antisymm (iUnion_mono fun q => ?_)
      (iUnion_subset fun q => iUnion_subset fun j => ?_)
    · conv_lhs => rw [← hC q]
      exact (C q).subset_band 0
    · exact subset_iUnion (fun q => range (fun a => W.wall q (a, 0)) ∪
        D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1)) ((C q).gap j)

end SkeinStructure.Guts.DiscSystem

end
