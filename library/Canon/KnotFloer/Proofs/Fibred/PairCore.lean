/-
Onto germs from two opposite sheets and rigidity on the cyclic cover.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverStack
import Canon.Lemmas.FloerApplications.FibredDetection.Transfer

/-!
# The pair step on the cover

Two maps of the open side with product `exp (2 π α i)` have the angles `t` and `α - t` in the
cover of the first.  If slab and tube inclusions of both are equivalences, the part of the tube of
the second where the function `β` is integral has a cocycle basis over the germ, and cocycles
modulo two of the cover are rigid over the germ, then the germ is onto in the open side: a path
lies below a level of the first angle, hence in what is generated from one band of the second.

## Main results

* `FarFloer.FibredDetection.isGroupoidOnto_of_opposite_sheets`
-/

noncomputable section

open Set Topology Real unitInterval
open VanKampen (IsCocycleOn)
open scoped Manifold

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- In the cover of `φ` the band below a level and the germ are an equivalence into the whole. -/
theorem isGroupoidEquiv_coverBelow [Nonempty (sideCover h φ)]
    (hφ : ContinuousOn φ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖φ x‖ = 1) {U : Set N}
    (hU : IsOpen U) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4)
    (hslab : IsGroupoidEquiv ({x | 0 < h x ∧ φ x ≠ 1} ∩
      ({x | 0 < (φ x).arg ∧ (φ x).arg < 2 * π * a} ∪ U)) {x | 0 < h x ∧ φ x ≠ 1})
    (htube : IsGroupoidEquiv ({x | 0 < h x ∧ |(φ x).arg| < 2 * π * a} ∩
      ({x | (φ x).arg < 0} ∪ U)) {x | 0 < h x ∧ |(φ x).arg| < 2 * π * a}) (n : ℤ) :
    IsGroupoidEquiv ({q : sideCover h φ | q.1.2 < n + a} ∪ {q | q.1.1 ∈ U}) univ := by
  have ht : Continuous fun q : sideCover h φ => q.1.2 := continuous_snd.comp continuous_subtype_val
  have hU' : IsOpen {q : sideCover h φ | q.1.1 ∈ U} :=
    hU.preimage (continuous_fst.comp continuous_subtype_val)
  have hst := isGroupoidEquiv_coverStack (c := fun _ => 0) (ε := 1) (Or.inl rfl) continuousOn_const
    (fun q hq => by simpa using hq.2) hn hφ hU ha ha' hslab htube (β := fun _ => 0)
    continuousOn_const (C := 0) (fun _ _ => le_rfl) (fun _ _ _ => ⟨0, by simp⟩)
    (fun _ _ _ => .inl ⟨0, by simp⟩) n
  simp only [zero_add, one_mul, sub_zero] at hst
  have hopen : IsOpen ({q : sideCover h φ | (n : ℝ) < q.1.2} ∪
      ({q | |q.1.2 - n| < a} ∪ {q | q.1.1 ∈ U})) :=
    (isOpen_lt continuous_const ht).union
      ((isOpen_lt (ht.sub continuous_const).abs continuous_const).union hU')
  have hglue := IsGroupoidEquiv.union ((isOpen_lt ht continuous_const).union hU') hopen
    (U := {q : sideCover h φ | q.1.2 < n + a} ∪ {q | q.1.1 ∈ U}) ?_
  · have hall : {q : sideCover h φ | q.1.2 < n + a} ∪ {q | q.1.1 ∈ U} ∪
        ({q : sideCover h φ | (n : ℝ) < q.1.2} ∪
          ({q | |q.1.2 - n| < a} ∪ {q | q.1.1 ∈ U})) = univ :=
      eq_univ_of_forall fun q => (lt_or_ge q.1.2 ((n : ℝ) + a)).imp (fun h' => .inl h')
        fun h' => .inl (show (n : ℝ) < q.1.2 by linarith)
    rwa [hall] at hglue
  · convert hst using 1
    ext q
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hlt | hU₀, hV⟩
      · rcases hV with hgt | hband | hU₀
        exacts [.inl (abs_lt.2 ⟨by linarith, by linarith⟩), .inl hband, .inr hU₀]
      · exact .inr hU₀
    · rintro (hband | hU₀)
      exacts [⟨.inl (by linarith [(abs_lt.1 hband).2]), .inr (.inl hband)⟩,
        ⟨.inr hU₀, .inr (.inr hU₀)⟩]

/-- **The pair step on the cover.** -/
theorem isGroupoidOnto_of_opposite_sheets (hP : IsPathConnected {x | 0 < h x})
    (hφ : ContinuousOn φ {x | 0 < h x}) (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖φ x‖ = 1)
    {α : N → ℝ} (hα : ContinuousOn α {x | 0 < h x})
    (hαe : ∀ x, 0 < h x → φ x * ψ x = Complex.exp (((2 * π * α x : ℝ) : ℂ) * Complex.I))
    {U : Set N} (hU : IsOpen U) (hUP : U ⊆ {x | 0 < h x}) (hUne : U.Nonempty)
    (hfree : IsPathConnected U → ∀ o : U, IsFreeGroup (FundamentalGroup U o))
    (hjoin : ∀ x : sideCover h φ, ∃ y : sideCover h φ, y.1.1 ∈ U ∧ Joined x y)
    (hrigid : ∀ d : ∀ a b : sideCover h φ, Path a b → Multiplicative (ZMod 2), IsCocycleOn univ d →
      (∀ {a b : sideCover h φ} (p : Path a b), (∀ t, (p t).1.1 ∈ U) → d _ _ p = 1) →
      ∀ {a b : sideCover h φ}, a.1.1 ∈ U → b.1.1 ∈ U → ∀ p : Path a b, d _ _ p = 1)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4)
    (hslab : IsGroupoidEquiv ({x | 0 < h x ∧ φ x ≠ 1} ∩
      ({x | 0 < (φ x).arg ∧ (φ x).arg < 2 * π * a} ∪ U)) {x | 0 < h x ∧ φ x ≠ 1})
    (htube : IsGroupoidEquiv ({x | 0 < h x ∧ |(φ x).arg| < 2 * π * a} ∩
      ({x | (φ x).arg < 0} ∪ U)) {x | 0 < h x ∧ |(φ x).arg| < 2 * π * a})
    (hslab' : IsGroupoidEquiv ({x | 0 < h x ∧ ψ x ≠ 1} ∩
      ({x | 0 < (ψ x).arg ∧ (ψ x).arg < 2 * π * a} ∪ U)) {x | 0 < h x ∧ ψ x ≠ 1})
    (htube' : IsGroupoidEquiv ({x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a} ∩
      ({x | (ψ x).arg < 0} ∪ U)) {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a})
    {β : N → ℝ} (hβ : ContinuousOn β {x | 0 < h x}) {C : ℝ}
    (hC : ∀ x, 0 < h x → |α x| ≤ C ∧ |β x| ≤ C)
    (hout : ∀ x, 0 < h x → 2 * π * a ≤ |(ψ x).arg| → ∃ i : ℤ, β x = i)
    (hin : ∀ x, 0 < h x → |(ψ x).arg| < 2 * π * a → (∃ i : ℤ, β x = i) ∨
      ∃ i : ℤ, (i : ℝ) + a < (ψ x).arg / (2 * π) - β x ∧
        (ψ x).arg / (2 * π) - β x < i + 1 - a)
    {ι : Type} {u v : ι → N} {e : ∀ i, Path (u i) (v i)}
    (he : IsCocycleBasis {x | (0 < h x ∧ |(ψ x).arg| < 2 * π * a) ∧ ∃ i : ℤ, β x = i}
      ({x | (0 < h x ∧ |(ψ x).arg| < 2 * π * a) ∧ ∃ i : ℤ, β x = i} ∩ U) e) :
    IsGroupoidOnto U {x | 0 < h x} := by
  obtain ⟨o, hoU⟩ := hUne
  obtain ⟨t₀, ht₀⟩ := exists_mem_sideCover hn (hUP hoU)
  have : Nonempty (sideCover h φ) := ⟨⟨_, ht₀⟩⟩
  let π₁ : C(sideCover h φ, N) :=
    ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  -- lifting paths
  have hlift : ∀ {x y : N} (p : Path x y), (∀ t, p t ∈ {x | 0 < h x}) →
      ∃ (q q' : sideCover h φ) (w : Path q q'), q.1.1 = x ∧ q'.1.1 = y ∧
        ∀ t, (w t).1.1 = p t := by
    intro x y p hp
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn (show 0 < h x by simpa using hp 0)
    obtain ⟨q', w, h1, h2⟩ := exists_sideCover_path hφ hn p hp ⟨_, ht⟩ rfl
    exact ⟨_, q', w, rfl, h1, h2⟩
  have hrigid' : ∀ d : ∀ a b : sideCover h φ, Path a b → Multiplicative (ZMod 2),
      IsCocycleOn univ d → (∀ {a b : sideCover h φ} (p : Path a b),
        (∀ t, p t ∈ π₁ ⁻¹' U) → d _ _ p = 1) →
      ∀ {a b : sideCover h φ}, a ∈ π₁ ⁻¹' U → b ∈ π₁ ⁻¹' U → ∀ p : Path a b,
        (∀ t, p t ∈ univ) → d _ _ p = 1 :=
    fun d hd h0 _ _ ha hb p _ => hrigid d hd h0 ha hb p
  -- the germ is path connected
  have hUc : IsPathConnected U := by
    refine ⟨o, hoU, fun {y} hy => ?_⟩
    obtain ⟨q, q', w, hq, hq', -⟩ := hlift (hP.joinedIn o (hUP hoU) y (hUP hy)).somePath
      (hP.joinedIn o (hUP hoU) y (hUP hy)).somePath_mem
    have := joinedIn_of_rigid π₁ hrigid' (x := q) (y := q') (show q.1.1 ∈ U by rwa [hq])
      (show q'.1.1 ∈ U by rwa [hq']) ⟨w⟩
    rwa [show π₁ q = o from hq, show π₁ q' = y from hq'] at this
  refine ⟨hUP, fun b hb => ⟨o, hoU, (hP.joinedIn b hb o (hUP hoU)).somePath,
    (hP.joinedIn b hb o (hUP hoU)).somePath_mem⟩, fun {x y} hx hy p hp => ?_⟩
  obtain ⟨q, q', w, hq, hq', hw⟩ := hlift p hp
  -- a level above the path
  obtain ⟨B, hB⟩ := (isCompact_range ((continuous_snd.comp
    continuous_subtype_val).comp w.continuous)).bddAbove
  set n : ℤ := ⌈B⌉ with hn_def
  set m : ℤ := ⌊-2 * C - n - 2⌋ with hm_def
  have hψe : ∀ q ∈ sideCover h φ,
      ψ q.1 = Complex.exp (((2 * π * (α q.1 + (-1) * q.2) : ℝ) : ℂ) * Complex.I) := by
    intro q hq
    refine mul_left_cancel₀ (a := φ q.1) (by rw [hq.2]; exact Complex.exp_ne_zero _) ?_
    rw [hαe _ hq.1, hq.2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn' : ∀ z, 0 < h z → ‖ψ z‖ = 1 := fun z hz => by
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn hz
    exact norm_eq_one_of_sideCover hψe ⟨_, ht⟩
  have hW := isGroupoidEquiv_coverStack (Or.inr rfl) hα hψe hn hψ hU ha ha' hslab' htube' hβ
    (C := -C) (fun z hz => (abs_le.1 (hC z hz).2).1) hout hin m
  -- the band of the second sheet about `m` is a copy of the integral part of its tube
  set R : Set N := {x | (0 < h x ∧ |(ψ x).arg| < 2 * π * a) ∧ ∃ i : ℤ, β x = i}
  set τ : N → ℝ := fun z => (m : ℝ) + β z + (ψ z).arg / (2 * π)
  have hτc : ContinuousOn τ R := by
    refine (continuousOn_const.add (hβ.mono fun z hz => hz.1.1)).add (ContinuousOn.div_const
      (fun z hz => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := ψ)
        (Complex.continuousAt_arg ?_)
        (hψ.mono (s := {x | 0 < h x}) (t := R) (fun y hy => hy.1.1) z hz)) _)
    rw [Complex.mem_slitPlane_iff]
    refine .inl ((Complex.abs_arg_lt_pi_div_two_iff.1 (hz.1.2.trans_le (by
      nlinarith [Real.pi_pos]))).resolve_right fun h0 => ?_)
    simpa [h0] using hn' z hz.1.1
  have hτe : ∀ z ∈ R, ψ z = Complex.exp (((2 * π * τ z : ℝ) : ℂ) * Complex.I) := by
    rintro z ⟨⟨hz, -⟩, i, hi⟩
    simp only [τ, hi]
    rw [← Int.cast_add, exp_turns_int_add, exp_turns_arg (hn' z hz)]
  obtain ⟨s, hs, hse⟩ := exists_coverSection (Or.inr rfl) hα hψe hn (fun z hz => hz.1.1) hτc hτe
  set T₀ : Set (sideCover h φ) :=
    {q | |α q.1.1 + (-1) * q.1.2 - β q.1.1 - m| < a}
  have hband : ∀ q ∈ T₀, q.1.1 ∈ R ∧ τ q.1.1 = α q.1.1 + (-1) * q.1.2 := by
    intro q hq
    obtain ⟨i, hi⟩ := exists_int_of_movedAngle hψe hout hin q m (le_of_lt hq)
    have hb : |α q.1.1 + (-1) * q.1.2 - ((m + i : ℤ) : ℝ)| < a := by
      push_cast
      rw [← hi]
      convert show |α q.1.1 + (-1) * q.1.2 - β q.1.1 - m| < a from hq using 2
      ring
    have harg := coverAngle_eq_of_band hψe (by linarith : a ≤ 1 / 2) q hb
    refine ⟨⟨⟨q.2.1, ?_⟩, i, hi⟩, ?_⟩
    · rw [harg, abs_mul, abs_of_pos two_pi_pos]
      exact mul_lt_mul_of_pos_left hb two_pi_pos
    · simp only [τ, harg, hi]
      push_cast
      field_simp
      ring
  have hsT : MapsTo s R T₀ := fun z hz => by
    show |α (s z).1.1 + (-1) * (s z).1.2 - β (s z).1.1 - m| < a
    rw [(hse z hz).2, (hse z hz).1]
    simp only [τ]
    rw [show (m : ℝ) + β z + (ψ z).arg / (2 * π) - β z - m = (ψ z).arg / (2 * π) by ring, abs_div,
      abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith [hz.1.2]
  obtain ⟨e', he'⟩ := he.of_inverse inter_subset_left hs hsT
    (g := fun q : sideCover h φ => q.1.1) (continuous_fst.comp continuous_subtype_val).continuousOn
    (fun q hq => (hband q hq).1)
    (fun q hq => coverAngle_injective (c := α) (Or.inr rfl) (hse _ (hband q hq).1).1
      ((hse _ (hband q hq).1).2.trans (hband q hq).2))
    (fun z hz => (hse z hz).1) (A' := T₀ ∩ {q | q.1.1 ∈ U}) inter_subset_left
    (fun z hz => ⟨hsT hz.1, show (s z).1.1 ∈ U by rw [(hse z hz.1).1]; exact hz.2⟩)
    fun q hq => ⟨(hband q hq.1).1, hq.2⟩
  have hT₀ : IsOpen T₀ := isOpen_lt (((continuous_coverAngle hα).sub (hβ.comp_continuous
    (continuous_fst.comp continuous_subtype_val) fun q => q.2.1)).sub continuous_const).abs
    continuous_const
  have hbasis := he'.union hT₀ (hU.preimage (continuous_fst.comp continuous_subtype_val))
  -- push
  have hBΩ : ({z : sideCover h φ | z.1.2 < n + a} ∪ {z | z.1.1 ∈ U}) ⊆
      {z : sideCover h φ | (m : ℝ) < α z.1.1 + (-1) * z.1.2 - β z.1.1} ∪
        (T₀ ∪ {z | z.1.1 ∈ U}) := by
    rintro z (hz | hz)
    · refine .inl (show (m : ℝ) < α z.1.1 + (-1) * z.1.2 - β z.1.1 from ?_)
      have h1 := Int.floor_le (-2 * C - n - 2)
      rw [← hm_def] at h1
      have h2 : z.1.2 < n + a := hz
      linarith [(abs_le.1 (hC _ z.2.1).1).1, (abs_le.1 (hC _ z.2.1).2).2]
    · exact .inr (.inr hz)
  have hwB : ∀ t, w t ∈ {z : sideCover h φ | z.1.2 < n + a} ∪ {z | z.1.1 ∈ U} := fun t => by
    refine .inl (show (w t).1.2 < n + a from ?_)
    have h1 : (w t).1.2 ≤ B := hB (mem_range_self t)
    linarith [Int.le_ceil B]
  obtain ⟨r, hr, hom⟩ := exists_homotopicIn_of_free_basis hUP hUc (hfree hUc) hP π₁
    (fun z => z.2.1)
    (fun z => by
      obtain ⟨z', hz', hj⟩ := hjoin z
      exact ⟨z', hz', hj.somePath, fun _ => trivial⟩)
    hrigid' subset_union_right (isGroupoidEquiv_coverBelow hφ hn hU ha ha' hslab htube n) hBΩ hW
    subset_union_right hbasis (show π₁ q ∈ U by rwa [show π₁ q = x from hq])
    (show π₁ q' ∈ U by rwa [show π₁ q' = y from hq']) w hwB
  refine ⟨r.cast hq.symm hq'.symm, hr, ?_⟩
  obtain ⟨F, hF⟩ := hom.exists_homotopy
  exact Path.HomotopicIn.of_homotopy
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := fun t => (F.apply_zero t).trans (hw t)
      map_one_left := fun t => F.apply_one t
      prop' := fun t z hz => (F.eq_fst t hz).trans (hw z) } hF

end FarFloer.FibredDetection
