/-
An arc of the punctured half-plane round the puncture, with both ends on the boundary line.
-/
import Canon.Lemmas.Surface.PuncturedArches
import Canon.Lemmas.Skein.HalfPlaneOpens
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleDiagram.Examples
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# An arc round the puncture

In the half-plane without the point `(2, 0)` the arch `x₀ = 3 (1 - x₁²)` has both ends on the one
boundary line and goes round the puncture.  No homotopy with fixed ends in the punctured
half-plane carries it into the boundary line: the argument of `x - (2, 0)` would have to take a
multiple of `2π` on the boundary line, which lies to the left of the puncture.

## Main definitions

* `Export.ArcAroundPuncture.tangle μ ν`: the vertical band over the arch as a stated tangle.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.ArcAroundPuncture

open Skein Skein.SurfaceDiagram Surface.HalfPlaneArcs

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- The parametrised arch over `[-1, 1]` of height `3`. -/
def curve (t : ℝ) : EuclideanHalfSpace 2 :=
  graphCurve (fun x => 3 * ((x - -1) * (1 - x))) (-1) 1 t

/-- The coordinates of the arch. -/
theorem curve_val (t : ℝ) :
    (curve t).1 0 = max (3 * ((2 * t) * (2 - 2 * t))) 0 ∧ (curve t).1 1 = 2 * t - 1 := by
  constructor
  · simp [curve, graphCurve]
    ring_nf
  · simp [curve, graphCurve]
    ring

/-- The arch misses the puncture. -/
theorem curve_mem (t : ℝ) : curve t ∈ PuncturedPlane.surface := by
  rw [PuncturedPlane.mem_surface_iff]
  intro h
  obtain ⟨e0, e1⟩ := curve_val t
  rw [h] at e0 e1
  simp [PuncturedPlane.centre] at e0 e1
  have ht : t = 1 / 2 := by linarith
  rw [ht] at e0
  norm_num at e0

/-- The arch in the punctured half-plane. -/
def path (t : ℝ) : PuncturedPlane.surface := ⟨curve t, curve_mem t⟩

/-- The arch is a properly embedded smooth arc of the punctured half-plane. -/
theorem path_spec :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ path (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) path (Icc 0 1) t ≠ 0) ∧
      InjOn path (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, path t ∈ (𝓡∂ 2).boundary PuncturedPlane.surface ↔ t = 0 ∨ t = 1) :=
  have h := Surface.PuncturedArches.arc_of_val_eq (U := PuncturedPlane.surface) (γ := path)
    (fun _ _ => rfl) (arch_spec (a := -1) (b := 1) (h := 3) (by norm_num) (by norm_num))
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The vertical band over the arch, from height `1` down to height `0`, is a boundary tangle. -/
theorem isTangleParam_band : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary PuncturedPlane.surface)
    (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => verticalBand path (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := path_spec
  refine isTangleParam_verticalArcs (γ := fun _ : Fin 1 => path)
    (η := fun _ t => 1 + (0 - 1) * t) (r := fun _ => 1 / 4) (isBandFamily_fin_zero _ _) ?_
    (fun _ => h1) (fun _ => h2) (fun _ => by fun_prop) (fun _ => by norm_num)
    (fun j j' t ht t' ht' e => Or.inl ⟨Subsingleton.elim _ _, h3 ht ht' e⟩) (fun _ => h4)
    (fun _ => ⟨(h4 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (h4 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' _
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · exact Or.inr (by norm_num)
    · exact Or.inr (by norm_num)
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The vertical band over the arch as a stated tangle. -/
def tangle (μ ν : ℤˣ) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary PuncturedPlane.surface) ℤˣ :=
  arcTangle isTangleParam_band μ ν

/-- The shadow of the tangle is the arch. -/
theorem fst_image_tangle (μ ν : ℤˣ) : Prod.fst '' (tangle μ ν).1.1 = path '' Icc 0 1 := by
  rw [tangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext z
  constructor
  · rintro ⟨p, ⟨t, ht, e, -⟩, rfl⟩
    exact ⟨t, ht, e.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(path t, 1 + (0 - 1) * t), ⟨t, ht, rfl, by norm_num⟩, rfl⟩

/-- The tangle stands in diagram position without double points. -/
theorem isInDiagramPosition_tangle (μ ν : ℤˣ) :
    (tangle μ ν).IsInDiagramPosition ∧ (tangle μ ν).doublePoints = ∅ := by
  obtain ⟨-, h2, h3, -⟩ := path_spec
  have hd : IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary PuncturedPlane.surface)
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand path (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
    refine isDiagramPosition_verticalArcs (γ := fun _ => path)
      (η := fun _ t => 1 + (0 - 1) * t) (r := fun _ => 1 / 4) _ isTangleParam_band
      (fun _ => h2) ?_ ?_
    · refine finite_empty.subset ?_
      rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
      exact hne (Prod.ext (Subsingleton.elim _ _) (h3 ht ht' (hz.trans hz'.symm)))
    · intro j j' t ht t' ht' hne heq
      exact absurd (Prod.ext (Subsingleton.elim _ _) (h3 ht ht' heq)) hne
  refine ⟨⟨0, 1, _, _, _, hd, rfl⟩, ?_⟩
  rw [hd.doublePoints_eq rfl]
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
  rcases κ with i | j
  · exact i.elim0
  rcases κ' with i' | j'
  · exact i'.elim0
  have e : path t = path t' := hz.trans hz'.symm
  exact hne (Prod.ext (congrArg Sum.inr (Subsingleton.elim _ _)) (h3 ht ht' e))

/-- The coordinates of a point of the arch. -/
theorem mem_path_image {z : PuncturedPlane.surface} (hz : z ∈ path '' Icc 0 1) :
    z.1.1 1 ∈ Icc (-1 : ℝ) 1 ∧ z.1.1 0 = 3 * (1 - z.1.1 1 * z.1.1 1) := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨e0, e1⟩ := curve_val t
  show (curve t).1 1 ∈ _ ∧ (curve t).1 0 = _
  rw [e0, e1, max_eq_left (by nlinarith [ht.1, ht.2])]
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  show _ = 3 * (1 - (curve t).1 1 * (curve t).1 1)
  rw [e1]
  ring

/-- A point of the arch on the boundary line is one of its ends. -/
theorem val_one_eq_of_mem_boundary {z : PuncturedPlane.surface} (hz : z ∈ path '' Icc 0 1)
    (hb : z ∈ (𝓡∂ 2).boundary PuncturedPlane.surface) : z.1.1 1 = 1 ∨ z.1.1 1 = -1 := by
  have h0 := (HalfPlaneOpens.mem_boundary_opens_iff z).1 hb
  have h1 := (mem_path_image hz).2
  rw [h0] at h1
  exact mul_self_eq_one_iff.1 (by linarith)

/-- A continuous real function on an interval of parameters takes every value between two of
its values. -/
private theorem exists_eq {f : unitInterval → ℝ} (hf : Continuous f) {a b : unitInterval} {c : ℝ}
    (h1 : f a ≤ c) (h2 : c ≤ f b) : ∃ t, f t = c :=
  (isPreconnected_range hf).Icc_subset ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨h1, h2⟩

/-- A continuous function that never meets `2πk ± π` and starts between them stays between. -/
private theorem mem_Ioo_of_forall_ne {f : unitInterval → ℝ} (hf : Continuous f) {a b : ℝ}
    (ha : ∀ t, f t ≠ a) (hb : ∀ t, f t ≠ b) {s t : unitInterval} (hs : f s ∈ Ioo a b) :
    f t ∈ Ioo a b := by
  constructor
  · by_contra h
    obtain ⟨u, hu⟩ := exists_eq hf (not_lt.1 h) hs.1.le
    exact ha u hu
  · by_contra h
    obtain ⟨u, hu⟩ := exists_eq hf hs.2.le (not_lt.1 h)
    exact hb u hu

/-- **The arch cannot be moved into the boundary line**: a homotopy with fixed ends from a path
on the arch which joins its two ends does not end on the boundary line. -/
theorem not_homotopy_into_boundary {h : unitInterval × unitInterval → PuncturedPlane.surface}
    (hc : Continuous h) (hstart : ∀ t, h (0, t) ∈ path '' Icc 0 1)
    (hfix : ∀ s, h (s, 0) = h (0, 0) ∧ h (s, 1) = h (0, 1))
    (hend : ∀ t, (h (1, t)).1.1 0 = 0)
    (hopp : (h (0, 0)).1.1 1 * (h (0, 1)).1.1 1 < 0) : False := by
  set f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨Complex.mk ((h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)).1.1 0 - 2)
        ((h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)).1.1 1), fun e => by
      have e0 := congrArg Complex.re e
      have e1 := congrArg Complex.im e
      simp at e0 e1
      refine (h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)).2 ?_
      exact Surface.HalfPlaneArcs.ext_val (by simp [PuncturedPlane.centre]; linarith)
        (by simpa [PuncturedPlane.centre] using e1)⟩, by
      refine Continuous.subtype_mk ?_ _
      have hp : Continuous fun p : ℝ × ℝ =>
          h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2) := hc.comp (by fun_prop)
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((((Surface.PuncturedArches.continuous_coe_val_apply 0).comp hp).sub
            continuous_const).prodMk
          ((Surface.PuncturedArches.continuous_coe_val_apply 1).comp hp))⟩ with hf
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0)
    (Complex.log (f (0, 0)).1) (Subtype.ext (Complex.exp_log (f (0, 0)).2))
  set θ : unitInterval → unitInterval → ℝ := fun s t => (L ((s : ℝ), (t : ℝ))).im
  have hval : ∀ s t : unitInterval,
      Real.exp (L ((s : ℝ), (t : ℝ))).re * Real.cos (θ s t) = (h (s, t)).1.1 0 - 2 ∧
        Real.exp (L ((s : ℝ), (t : ℝ))).re * Real.sin (θ s t) = (h (s, t)).1.1 1 := fun s t => by
    have e : Complex.exp (L ((s : ℝ), (t : ℝ))) = (f ((s : ℝ), (t : ℝ))).1 :=
      congrArg Subtype.val (congrFun hL ((s : ℝ), (t : ℝ)))
    simp only [hf, ContinuousMap.coe_mk, projIcc_val] at e
    exact ⟨by rw [← Complex.exp_re, e], by rw [← Complex.exp_im, e]⟩
  have hθ : ∀ s, Continuous (θ s) := fun s =>
    Complex.continuous_im.comp (L.continuous.comp (by fun_prop))
  have hθ' : ∀ t, Continuous fun s => θ s t := fun t =>
    Complex.continuous_im.comp (L.continuous.comp (by fun_prop))
  -- along a constant path the argument stays in one open half turn
  have hconst : ∀ t : unitInterval, (∀ s, h (s, t) = h (0, t)) → (h (0, t)).1.1 1 ≠ 0 →
      ∀ k : ℤ, θ 0 t ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * k + Real.pi) ∨
        θ 0 t ∈ Ioo (2 * Real.pi * k - Real.pi) (2 * Real.pi * k) →
      (θ 1 t < 2 * Real.pi * k ↔ θ 0 t < 2 * Real.pi * k) := by
    intro t hs hne k hk
    have hsin : ∀ s, ∀ m : ℤ, θ s t ≠ m * Real.pi := fun s m e => by
      have h1 := (hval s t).2
      rw [e, Real.sin_int_mul_pi, mul_zero, hs s] at h1
      exact hne h1.symm
    have key : ∀ m : ℤ, θ 0 t ∈ Ioo (m * Real.pi) ((m + 1 : ℤ) * Real.pi) →
        θ 1 t ∈ Ioo (m * Real.pi) ((m + 1 : ℤ) * Real.pi) := fun m hm =>
      mem_Ioo_of_forall_ne (hθ' t) (fun s => hsin s m) (fun s => hsin s (m + 1)) hm
    rcases hk with hk | hk
    · have := key (2 * k) (by push_cast; constructor <;> linarith [hk.1, hk.2])
      push_cast at this
      constructor <;> intro h' <;> linarith [hk.1, this.1]
    · have := key (2 * k - 1) (by push_cast; constructor <;> linarith [hk.1, hk.2])
      push_cast at this
      constructor <;> intro h' <;> linarith [hk.2, this.2]
  have hpi : ∀ t, ∀ k : ℤ, θ 0 t ≠ 2 * Real.pi * k + Real.pi := fun t k e => by
    obtain ⟨h1, h2⟩ := hval 0 t
    have hs : Real.sin (θ 0 t) = 0 := by
      rw [e, show 2 * Real.pi * (k : ℝ) + Real.pi = ((2 * k + 1 : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_int_mul_pi]
    have hcs : Real.cos (θ 0 t) = -1 := by
      rw [e, show 2 * Real.pi * (k : ℝ) + Real.pi = Real.pi + k * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    rw [hs, mul_zero] at h2
    obtain ⟨-, h0⟩ := mem_path_image (hstart t)
    rw [← h2, mul_zero, sub_zero, mul_one] at h0
    rw [hcs, h0] at h1
    linarith [Real.exp_pos (L (((0 : unitInterval) : ℝ), (t : ℝ))).re]
  have hendne : ∀ t, ∀ k : ℤ, θ 1 t ≠ 2 * Real.pi * k := fun t k e => by
    obtain ⟨h1, -⟩ := hval 1 t
    rw [e, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi,
      hend t] at h1
    linarith [Real.exp_pos (L (((1 : unitInterval) : ℝ), (t : ℝ))).re]
  -- the start of the arch fixes the turn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ 0 0 ∈ Ioo (2 * Real.pi * k - Real.pi)
      (2 * Real.pi * k + Real.pi) := by
    refine ⟨⌊(θ 0 0 + Real.pi) / (2 * Real.pi)⌋, ?_, ?_⟩
    · have := Int.floor_le ((θ 0 0 + Real.pi) / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at this
      have hne := hpi 0 (⌊(θ 0 0 + Real.pi) / (2 * Real.pi)⌋ - 1)
      push_cast at hne
      refine lt_of_le_of_ne (by linarith) fun e => hne ?_
      linarith
    · have := Int.lt_floor_add_one ((θ 0 0 + Real.pi) / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
  have hk1 : θ 0 1 ∈ Ioo (2 * Real.pi * k - Real.pi) (2 * Real.pi * k + Real.pi) :=
    mem_Ioo_of_forall_ne (hθ 0) (fun t e => hpi t (k - 1) (by push_cast; linarith))
      (fun t => hpi t k) hk
  have hcase : ∀ t : unitInterval,
      θ 0 t ∈ Ioo (2 * Real.pi * k - Real.pi) (2 * Real.pi * k + Real.pi) →
      (h (0, t)).1.1 1 ≠ 0 →
      θ 0 t ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * k + Real.pi) ∧ 0 < (h (0, t)).1.1 1 ∨
        θ 0 t ∈ Ioo (2 * Real.pi * k - Real.pi) (2 * Real.pi * k) ∧ (h (0, t)).1.1 1 < 0 := by
    intro t ht hne
    have h2 := (hval 0 t).2
    have hsh : Real.sin (θ 0 t) = Real.sin (θ 0 t - 2 * Real.pi * k) := by
      rw [show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring, Real.sin_sub_int_mul_two_pi]
    rw [hsh] at h2
    rcases lt_trichotomy (θ 0 t) (2 * Real.pi * k) with hlt | heq | hgt
    · refine Or.inr ⟨⟨ht.1, hlt⟩, h2 ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) ?_⟩
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])
    · rw [heq, sub_self, Real.sin_zero, mul_zero] at h2
      exact absurd h2.symm hne
    · refine Or.inl ⟨⟨hgt, ht.2⟩, h2 ▸ mul_pos (Real.exp_pos _) ?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
  have hne0 : (h (0, 0)).1.1 1 ≠ 0 := fun e => by simp [e] at hopp
  have hne1 : (h (0, 1)).1.1 1 ≠ 0 := fun e => by simp [e] at hopp
  have c0 := hconst 0 (fun s => (hfix s).1) hne0 k
  have c1 := hconst 1 (fun s => (hfix s).2) hne1 k
  rcases hcase 0 hk hne0 with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases hcase 1 hk1 hne1 with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
  · nlinarith
  · obtain ⟨t, ht⟩ := exists_eq (hθ 1) ((c1 (Or.inr hb)).2 hb.2).le
      (not_lt.1 fun h' => absurd ((c0 (Or.inl ha)).1 h') (not_lt.2 ha.1.le))
    exact hendne t k ht
  · obtain ⟨t, ht⟩ := exists_eq (hθ 1) ((c0 (Or.inr ha)).2 ha.2).le
      (not_lt.1 fun h' => absurd ((c1 (Or.inl hb)).1 h') (not_lt.2 hb.1.le))
    exact hendne t k ht
  · nlinarith

/-- The two ends of the arch lie on one boundary edge: the boundary line is connected. -/
theorem ends_mem_connectedComponentIn :
    path 1 ∈ connectedComponentIn ((𝓡∂ 2).boundary PuncturedPlane.surface) (path 0) := by
  set e : ℝ → PuncturedPlane.surface := fun u =>
    ⟨bpt u, Surface.PuncturedArches.bpt_mem_surface u⟩
  have he : Continuous e := by
    have h : Continuous fun u : ℝ => bpt u := by
      have h' : (fun u : ℝ => bpt u) = fun u => Surface.PuncturedArches.pt (0, u) :=
        funext fun u => ext_val (by simp [bpt_val_zero, Surface.PuncturedArches.pt_val_zero])
          (by simp [bpt_val_one, Surface.PuncturedArches.pt_val_one])
      rw [h']
      exact Surface.PuncturedArches.continuous_pt.comp (by fun_prop)
    exact h.subtype_mk _
  have h : range e ⊆ connectedComponentIn ((𝓡∂ 2).boundary PuncturedPlane.surface) (path 0) := by
    refine (isPreconnected_range he).subset_connectedComponentIn ⟨-1, Subtype.ext ?_⟩ ?_
    · exact (graphCurve_arch_zero (-1) 1 3).symm
    · rintro _ ⟨u, rfl⟩
      exact (HalfPlaneOpens.mem_boundary_opens_iff _).2 (bpt_val_zero u)
  exact h ⟨1, Subtype.ext (graphCurve_arch_one (-1) 1 3).symm⟩

end Export.ArcAroundPuncture
