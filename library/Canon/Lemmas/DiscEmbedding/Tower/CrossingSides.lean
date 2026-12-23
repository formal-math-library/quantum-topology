/-
Discs on the sockets of one kind near the sockets of the other.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Sides at the crossings

The two sockets of a couple cross once.  A closed set which near each turned socket of one kind
leaves it in its real positive normal direction, and otherwise misses the stages, therefore meets
thin tubes of the sockets of the other kind only over their crossing points, on the nonpositive
side.

## Main results

* `DiscEmbedding.PairedDiscs.exists_crossing_side`: the sides.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [CompleteSpace EM]

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {ε δ : ℝ}

/-- **Sides at the crossings.** -/
theorem exists_crossing_side (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {A : Set M} (hAc : IsClosed A) (s : Bool)
    (hA : A ∩ ⋃ j, P.stage ε j ⊆
      ⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ (!s) k ((x : ℂ), 0))
    (j : {k // k ∈ P.couples} → ℤ)
    (hcollar : ∀ k, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      P.turnedSocket ε δ (j k) (!s) k (z, w) ∈ A → z.im = 0 ∧ 0 ≤ w.re)
    (k : {k // k ∈ P.couples}) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → P.socket ε δ s k (z, w) ∈ A →
      w.re ≤ 0 ∧ ∃ n : ℤ, z.re = (if s then 1 / 2 else 0) + n := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  set C := P.socket ε δ s k with hC_def
  have hC : IsTube J circlePeriods C := (hsock k s).1
  obtain ⟨r, hr, h⟩ := hC.exists_forall_of_eventually
    (Q := fun y _ _ => y ∈ A → ∀ z w, C (z, w) = y →
      w.re ≤ 0 ∧ ∃ n : ℤ, z.re = (if s then 1 / 2 else 0) + n) fun x => by
    by_cases hx : C ((x : ℂ), 0) ∈ A
    swap
    · filter_upwards [hC.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hAc.isOpen_compl.mem_nhds hx)] with p hp hpA
      exact absurd hpA hp
    obtain ⟨k', b, hb⟩ := mem_iUnion.1 (hA ⟨hx, ((hsock k s).2 _).2 rfl⟩)
    -- it is the crossing with the other socket of the same couple
    suffices hp' : ∀ᶠ p in 𝓝 ((x : ℂ), (0 : ℂ)), C p ∈ A →
        p.2.re ≤ 0 ∧ ∃ n : ℤ, p.1.re = (if s then 1 / 2 else 0) + n by
      filter_upwards [hp'] with p hp hpA z w he
      obtain ⟨hw, n, hn⟩ := hp hpA
      obtain ⟨h2, h1⟩ := (hC.eq_iff (z, w) p).1 he
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 h1
      refine ⟨by rw [show w = p.2 from h2]; exact hw, n - m, ?_⟩
      have := congrArg Complex.re hm
      simp at this
      push_cast
      linarith
    cases s
    · simp [socket_true, socket_false, hC_def] at hb
      obtain ⟨he, -, m, hm⟩ := P.eq_of_meridian_longitude hε hεr k'.2 k.2 hδ hδr hb
      obtain rfl : k' = k := Subtype.ext he
      simp [OpenPartialHomeomorph.univBall_apply_zero] at hm
      obtain rfl : x = m := by linarith
      obtain ⟨hT, hTline, -⟩ := P.turnedSocket_spec (hsock k' true) (j k')
      obtain ⟨r, hr, hcol⟩ := hcollar k'
      have hU : IsOpen {q : ℂ × ℂ | |q.1.im| < r ∧ ‖q.2‖ < r} :=
        (isOpen_lt (f := fun q : ℂ × ℂ => |q.1.im|) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun q : ℂ × ℂ => ‖q.2‖) (by fun_prop) continuous_const)
      have hmem := ((IsLocalDiffeomorph.isLocalHomeomorph hT.isLocalDiffeomorphAt).isOpenMap _
        hU).mem_nhds (x := C (((m : ℝ) : ℂ), 0)) ⟨((b : ℂ), 0),
          ⟨by simpa using hr, by simpa using hr⟩,
          by simpa [hTline, hC_def, socket_true, socket_false] using hb⟩
      have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (((m : ℝ) : ℂ), 0),
          |p.1.re - m| < min (δ / 8) (1 / 4) :=
        ((by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.re - m|).tendsto' _ 0
          (by simp)).eventually (gt_mem_nhds (lt_min (by linarith) (by norm_num)))
      have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (((m : ℝ) : ℂ), 0), |p.1.im| < 1 / 8 :=
        ((by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.im|).tendsto' _ 0
          (by simp)).eventually (gt_mem_nhds (by norm_num))
      filter_upwards [hC.contMDiff.continuous.continuousAt.preimage_mem_nhds hmem, h1, h2]
        with p hpT hp1 hp2 hpA
      obtain ⟨⟨z', w'⟩, ⟨hz', hw'⟩, he'⟩ := hpT
      obtain ⟨hz0, hw0⟩ := hcol z' w' hz' hw' (by rw [Bool.not_false, he']; exact hpA)
      obtain ⟨a, ha, haim, hare⟩ := P.exists_longitude_eq_meridian hε h16 k'.2 hδ hδr
        (z := conj p.1 + ((-m : ℤ) : ℂ)) (w := -p.2) (by simpa [← sub_eq_add_neg] using hp1)
      have hphase : bandPhase (j k') a.re = 1 := by
        rw [show a.re = 1 / 2 + (a.re - 1 / 2) by ring]
        exact bandPhase_middle _ (hare.trans (by simpa using hp2.le))
      have hy : P.turnedSocket ε δ (j k') true k' (a, -p.2) = C p := by
        rw [turnedSocket, socket_true, hphase, one_mul, ← ha, hC_def, socket_false]
        have hper := ((hsock k' false).1.smul_fibre (u := -1) (by simp)).conj_fst.apply_add
          (mem_circlePeriods.2 ⟨-m, rfl⟩) (conj p.1) (-p.2)
        simpa [socket_false] using hper
      obtain ⟨hw2, hper⟩ := (hT.eq_iff _ _).1 (hy.trans he'.symm)
      obtain ⟨l, hl⟩ := mem_circlePeriods.1 hper
      have ha0 : a.im = 0 := by
        have := congrArg Complex.im hl
        simp at this
        linarith
      have hre := haim.1 ha0
      simp at hre
      refine ⟨?_, m, by simp; linarith⟩
      have h3 : (-p.2).re = w'.re := congrArg Complex.re hw2
      rw [neg_re] at h3
      linarith
    · simp [socket_true, socket_false, hC_def] at hb
      obtain ⟨he, -, m, hm⟩ := P.eq_of_meridian_longitude hε hεr k.2 k'.2 hδ hδr hb.symm
      obtain rfl : k = k' := Subtype.ext he
      simp [OpenPartialHomeomorph.univBall_apply_zero] at hm
      obtain rfl : b = m := by linarith
      obtain ⟨hT, hTline, -⟩ := P.turnedSocket_spec (hsock k false) (j k)
      obtain ⟨r, hr, hcol⟩ := hcollar k
      have hU : IsOpen {q : ℂ × ℂ | (|q.1.im| < r ∧ ‖q.2‖ < r) ∧
          |q.1.re - m| < min (δ / 8) (1 / 4)} :=
        ((isOpen_lt (f := fun q : ℂ × ℂ => |q.1.im|) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun q : ℂ × ℂ => ‖q.2‖) (by fun_prop) continuous_const)).inter
          (isOpen_lt (f := fun q : ℂ × ℂ => |q.1.re - m|) (by fun_prop) continuous_const)
      have hmem := ((IsLocalDiffeomorph.isLocalHomeomorph hT.isLocalDiffeomorphAt).isOpenMap _
        hU).mem_nhds (x := C ((x : ℂ), 0)) ⟨(((m : ℝ) : ℂ), 0),
          ⟨⟨by simpa using hr, by simpa using hr⟩, by simp [hδ]⟩,
          by simpa [hTline, hC_def, socket_true, socket_false] using hb⟩
      filter_upwards [hC.contMDiff.continuous.continuousAt.preimage_mem_nhds hmem] with p hpT hpA
      obtain ⟨⟨z', w'⟩, ⟨⟨hz', hw'⟩, hre'⟩, he'⟩ := hpT
      obtain ⟨hz0, hw0⟩ := hcol z' w' hz' hw' (by rw [Bool.not_true, he']; exact hpA)
      obtain ⟨a, ha, -, hare⟩ := P.exists_longitude_eq_meridian hε h16 k.2 hδ hδr
        (z := conj z' + ((-m : ℤ) : ℂ)) (w := -w') (by simpa [← sub_eq_add_neg] using hre')
      have hphase : bandPhase (j k) z'.re = 1 := by
        rw [show z'.re = (z'.re - m) + m by ring, bandPhase_add_int]
        exact bandPhase_eq_one_of_abs_le _ (hre'.le.trans (min_le_right _ _))
      have hy : C (a, -w') = C p := by
        rw [← he', hC_def, socket_true, ← ha, turnedSocket, socket_false, hphase, one_mul]
        have hper := ((hsock k false).1.smul_fibre (u := -1) (by simp)).conj_fst.apply_add
          (mem_circlePeriods.2 ⟨-m, rfl⟩) (conj z') (-w')
        simpa [socket_false] using hper
      obtain ⟨hw2, hper⟩ := (hC.eq_iff _ _).1 hy
      obtain ⟨l, hl⟩ := mem_circlePeriods.1 hper
      have ha2 : a.re = 1 / 2 := by
        have : |a.re - 1 / 2| ≤ 0 := hare.trans (by simp [hz0])
        linarith [abs_eq_zero.1 (le_antisymm this (abs_nonneg _))]
      have hl' := congrArg Complex.re hl
      simp at hl'
      refine ⟨?_, l, by simp; linarith⟩
      have h3 : (-w').re = p.2.re := congrArg Complex.re hw2
      rw [neg_re] at h3
      linarith
  exact ⟨r, hr, fun z w hz hw hm => h z w hz hw hm z w rfl⟩

end PairedDiscs

end DiscEmbedding
