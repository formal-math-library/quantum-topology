/-
Closures of string links as curves with a marked part in the box.
-/
import Canon.Lemmas.Aarhus.Closure.Curves
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.Isotopy
import Canon.Tangle.StringLink

/-!
# Closure pictures

A closure picture is a family of link curves, each of which runs in the box from `(p i, 0, h)` to
`(p i, 0, 0)` during the times of `[a i, b i]` and returns in the plane `y = 0` outside the box.

* `Aarhus.Closure.IsClosurePicture`: the notion, with its tangle `IsClosurePicture.tangle`.
* `Aarhus.Closure.IsClosurePicture.isotopic_of_family`: along a smooth family of pictures the
  tangles are fixed-end isotopic and the links isotopic.
* `Aarhus.Closure.exists_isClosurePicture`: the data of a closure of a string link give a picture.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Link curves which run in the box during the marked times, from the top point over `p i` to the
bottom one, and return in the plane `y = 0` outside the box. -/
structure IsClosurePicture (p : Fin n → ℝ) (h : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ)
    (a b : Fin n → ℝ) : Prop where
  isLink : IsLinkCurves γ
  height_pos : 0 < h
  inj : Injective p
  mem : ∀ i, p i ∈ Ioo (0 : ℝ) 1
  a_lt_b : ∀ i, a i < b i
  b_lt : ∀ i, b i < a i + 2 * π
  top : ∀ i, γ i (a i) = (p i, 0, h)
  bottom : ∀ i, γ i (b i) = (p i, 0, 0)
  inside : ∀ i, ∀ t ∈ Ioo (a i) (b i), γ i t ∈ TangleB.openBox 1 h
  outside : ∀ i, ∀ t ∈ Ioo (b i) (a i + 2 * π),
    (γ i t).2.1 = 0 ∧ ¬((γ i t).1 ∈ Icc 0 1 ∧ (γ i t).2.2 ∈ Icc 0 h)

namespace IsClosurePicture

variable {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}

/-- Two times of one period with the same point are the same time of the same curve. -/
theorem eq_of_eq (hP : IsClosurePicture p h γ a b) {i j : Fin n} {s t : ℝ}
    (hs : s ∈ Ico (a i) (a i + 2 * π)) (ht : t ∈ Ico (a j) (a j + 2 * π))
    (he : γ i s = γ j t) : i = j ∧ s = t := by
  obtain ⟨rfl, k, hk⟩ := hP.isLink.injective i j s t he
  refine ⟨rfl, ?_⟩
  have h1 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by rw [← hk]; linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by rw [← hk]; linarith [hs.1, ht.2]
  have h3 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  have h4 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk

/-- The time of the marked interval that corresponds to a time of `[0, 1]`. -/
def time (a b : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  a i + (b i - a i) * s

theorem time_mem_Icc (hP : IsClosurePicture p h γ a b) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : time a b i s ∈ Icc (a i) (b i) := by
  have := hP.a_lt_b i
  constructor <;> (unfold time; nlinarith [hs.1, hs.2])

theorem time_mem_Ico (hP : IsClosurePicture p h γ a b) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : time a b i s ∈ Ico (a i) (a i + 2 * π) :=
  ⟨(hP.time_mem_Icc i hs).1, (hP.time_mem_Icc i hs).2.trans_lt (hP.b_lt i)⟩

/-- The tangle cut out by the box. -/
def tangle (hP : IsClosurePicture p h γ a b) : TangleB n 0 where
  width := 1
  height := h
  width_pos := one_pos
  height_pos := hP.height_pos
  arc i s := γ i (time a b i s)
  circle j := j.elim0
  arc_contDiff i := (hP.isLink.contDiff i).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i s _ := by
    have ht : HasDerivAt (time a b i) (b i - a i) s :=
      (((hasDerivAt_id' s).const_mul (b i - a i)).congr_deriv (mul_one _)).const_add (a i)
    have hd := (((hP.isLink.contDiff i).differentiable (by simp)) _).hasDerivAt.scomp s ht
    exact hd.deriv.trans_ne
      (smul_ne_zero (sub_ne_zero.2 (hP.a_lt_b i).ne') (hP.isLink.deriv_ne i _))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' s hs s' hs' he := by
    obtain ⟨rfl, ht⟩ := hP.eq_of_eq (hP.time_mem_Ico i hs) (hP.time_mem_Ico i' hs') he
    refine ⟨rfl, ?_⟩
    have h0 : (b i - a i) * s = (b i - a i) * s' := by simpa [time] using ht
    exact mul_left_cancel₀ (sub_ne_zero.2 (hP.a_lt_b i).ne') h0
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i s hs := hP.inside i _
    ⟨by have := hP.a_lt_b i; unfold time; nlinarith [hs.1],
      by have := hP.a_lt_b i; unfold time; nlinarith [hs.2]⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := by
    rw [show time a b i 0 = a i by simp [time], hP.top]
    exact ⟨(hP.mem i).1, (hP.mem i).2, rfl, Or.inr rfl⟩
  arc_one_mem i := by
    rw [show time a b i 1 = b i by simp [time], hP.bottom]
    exact ⟨(hP.mem i).1, (hP.mem i).2, rfl, Or.inl rfl⟩

theorem tangle_arc (hP : IsClosurePicture p h γ a b) (i : Fin n) (s : ℝ) :
    hP.tangle.arc i s = γ i (time a b i s) := rfl

theorem tangle_arc_zero (hP : IsClosurePicture p h γ a b) (i : Fin n) :
    hP.tangle.arc i 0 = (p i, 0, h) := by
  rw [tangle_arc, show time a b i 0 = a i by simp [time], hP.top]

theorem tangle_arc_one (hP : IsClosurePicture p h γ a b) (i : Fin n) :
    hP.tangle.arc i 1 = (p i, 0, 0) := by
  rw [tangle_arc, show time a b i 1 = b i by simp [time], hP.bottom]

/-- Along a smooth family of pictures with the same marks the tangles are fixed-end isotopic and
the links are isotopic. -/
theorem isotopic_of_family {Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ}
    (hΓ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, IsClosurePicture p h (Γ u) a b) :
    (hP 0 ⟨le_rfl, zero_le_one⟩).tangle.FixedEndIsotopic (hP 1 ⟨zero_le_one, le_rfl⟩).tangle ∧
      CurveIsotopic (Γ 0) (Γ 1) := by
  refine ⟨?_, curveIsotopic_of_family Γ hΓ fun u hu => (hP u hu).isLink⟩
  have hm : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => (hP _ (hm u)).tangle, ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
    fun j => j.elim0⟩, fun u i => ?_, ?_, ?_⟩
  · exact (hΓ i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  · exact ⟨((hP _ (hm u)).tangle_arc_zero i).trans ((hP _ (hm 0)).tangle_arc_zero i).symm,
      ((hP _ (hm u)).tangle_arc_one i).trans ((hP _ (hm 0)).tangle_arc_one i).symm⟩
  · refine TangleB.isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j => j.elim0
    simp only [tangle_arc, Real.smoothTransition.zero]
  · refine TangleB.isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j => j.elim0
    simp only [tangle_arc, Real.smoothTransition.one]

end IsClosurePicture

/-- Two tangles without circles in the same box whose arcs have the same ends, those of the second
running inside those of the first, differ by a change of parameter. -/
theorem isReparam_of_image_subset {T T' : TangleB n 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, T'.arc i 0 = T.arc i 0)
    (h1 : ∀ i, T'.arc i 1 = T.arc i 1)
    (hsub : ∀ i, T'.arc i '' Icc (0 : ℝ) 1 ⊆ T.arc i '' Icc (0 : ℝ) 1) : T.IsReparam T' := by
  choose φ hφ hφ0 hφ1 hφe using fun i => TangleB.exists_isIncrDiffeo_of_image_subset
    (T.arc_contDiff i) (T'.arc_contDiff i)
    (fun s hs t ht he => (T.arc_injective i i s hs t ht he).2)
    (fun s hs t ht he => (T'.arc_injective i i s hs t ht he).2)
    (T.arc_deriv_ne_zero i) (T'.arc_deriv_ne_zero i) (hsub i) (h0 i) (h1 i)
  exact ⟨Equiv.refl _, Equiv.refl _, φ, fun j => j.elim0, TangleB.IsReparamVia.of_forall hw hh
    (fun i => ⟨hφ i, hφ0 i, hφ1 i, hφe i⟩) fun j => j.elim0⟩

/-- A fixed-end isotopy that keeps the starting points of the numbered arcs keeps their other
ends. -/
theorem arc_one_eq_of_fixedEndIsotopic {T T' : TangleB n 0} (hT : T.FixedEndIsotopic T')
    (h0 : ∀ i, T'.arc i 0 = T.arc i 0) (i : Fin n) : T'.arc i 1 = T.arc i 1 := by
  obtain ⟨F, -, hE, ⟨σ, τ, φ, ψ, -, -, hφ, -⟩, σ', τ', φ', ψ', -, -, hφ', -⟩ := hT
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨-, hφ0, hφ1, hφe⟩ := hφ i
  obtain ⟨-, hφ0', hφ1', hφe'⟩ := hφ' (σ i)
  have hfirst : T'.arc (σ' (σ i)) 0 = T'.arc i 0 := by
    rw [hφe' 0 m0, hφ0', (hE 1 (σ i)).1, hφe 0 m0, hφ0, h0]
  have hσ : σ' (σ i) = i := (T'.arc_injective _ _ 0 m0 0 m0 hfirst).1
  conv_lhs => rw [← hσ]
  rw [hφe' 1 m1, hφ1', (hE 1 (σ i)).2, hφe 1 m1, hφ1]

/-- The data of a closure of a string link give a closure picture with a tangle isotopic to the
string link. -/
theorem exists_isClosurePicture {T T' : TangleB n 0} {p : Fin n → ℝ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hp : T.IsStringLink p)
    (hT : T.FixedEndIsotopic T') (h0 : ∀ i, T'.arc i 0 = T.arc i 0)
    (hK : ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
      f 1 < f 0 + 2 * Real.pi ∧
      (∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = TangleB.toSpace (T'.arc i s)) ∧
      ∀ t ∈ Ioo (f 1) (f 0 + 2 * Real.pi),
        K i t 1 = 0 ∧ ¬(K i t 0 ∈ Icc 0 T'.width ∧ K i t 2 ∈ Icc 0 T'.height)) :
    ∃ (γ : Fin n → ℝ → ℝ × ℝ × ℝ) (a b : Fin n → ℝ) (hP : IsClosurePicture p T.height γ a b),
      T.FixedEndIsotopic hP.tangle ∧ K.IsotopicB hP.isLink.link := by
  choose f hfc hfm hfl hfe hfo using hK
  set γ : Fin n → ℝ → ℝ × ℝ × ℝ := fun i t => TangleB.spaceEquiv.symm (K i t) with hγ
  have hw : T'.width = 1 := hT.width_eq.symm.trans hp.1
  have hh : T'.height = T.height := hT.height_eq.symm
  have hT0 : ∀ i, T'.arc i 0 = (p i, 0, T.height) := fun i => (h0 i).trans (hp.2 i).1
  have hT1 : ∀ i, T'.arc i 1 = (p i, 0, 0) := fun i =>
    (arc_one_eq_of_fixedEndIsotopic hT h0 i).trans (hp.2 i).2
  have hγf : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ i (f i s) = T'.arc i s := fun i s hs => by
    show TangleB.spaceEquiv.symm (K i (f i s)) = _
    rw [hfe i s hs, ContinuousLinearEquiv.symm_apply_eq]
    rfl
  have hlink : IsLinkCurves γ := isLinkCurves_coords K
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := fun i => by
    have := T.arc_zero_mem i
    rw [(hp.2 i).1, hp.1] at this
    exact ⟨this.1, this.2.1⟩
  have hinj : Injective p := fun i j he =>
    (T.arc_injective i j 0 m0 0 m0 (by rw [(hp.2 i).1, (hp.2 j).1, he])).1
  have hP : IsClosurePicture p T.height γ (fun i => f i 0) (fun i => f i 1) := by
    refine ⟨hlink, T.height_pos, hinj, hmem, fun i => hfm i m0 m1 one_pos, hfl,
      fun i => (hγf i 0 m0).trans (hT0 i), fun i => (hγf i 1 m1).trans (hT1 i),
      fun i t ht => ?_, fun i t ht => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one (hfc i) ht
      rw [hγf i s (Ioo_subset_Icc_self hs), ← hw, ← hh]
      exact T'.arc_mem_openBox i s hs
    · obtain ⟨h1, h2⟩ := hfo i t ht
      rw [hw, hh] at h2
      have e : K i t = TangleB.spaceEquiv (γ i t) := (TangleB.spaceEquiv.apply_symm_apply _).symm
      rw [e] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨γ, _, _, hP, hT.trans (TangleB.IsReparam.fixedEndIsotopic ?_), ?_⟩
  · refine (isReparam_of_image_subset (T := hP.tangle) (T' := T') hw.symm hh.symm
      (fun i => (hT0 i).trans (hP.tangle_arc_zero i).symm)
      (fun i => (hT1 i).trans (hP.tangle_arc_one i).symm) fun i => ?_).symm
    rintro _ ⟨s, hs, rfl⟩
    have hm : f i s ∈ Icc (f i 0) (f i 1) :=
      ⟨(hfm i).monotoneOn m0 hs hs.1, (hfm i).monotoneOn hs m1 hs.2⟩
    have hpos : 0 < f i 1 - f i 0 := sub_pos.2 (hfm i m0 m1 one_pos)
    refine ⟨(f i s - f i 0) / (f i 1 - f i 0),
      ⟨div_nonneg (sub_nonneg.2 hm.1) hpos.le, (div_le_one hpos).2 (by linarith [hm.2])⟩, ?_⟩
    rw [IsClosurePicture.tangle_arc, IsClosurePicture.time,
      mul_div_cancel₀ _ hpos.ne', add_sub_cancel, hγf i s hs]
  · exact Knot.Link.IsotopicB.of_eq (link_coords K).symm

end Aarhus.Closure

end
