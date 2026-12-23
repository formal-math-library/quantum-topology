/-
The time slices of a cusp flip.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspFlip

/-!
# The time slices of a cusp flip

At each time but that of the flip the surface `ComplementaryLemmas.CuspFlip.surface` is a graphic in the
plane with one cusp and one 2D Morse point.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspFlip

open GenericMap

theorem eq_of_mem_face {c c' : ℤˣ × ℤˣ} {y : Fin 3 → ℝ} (h : y ∈ face c) (h' : y ∈ face c') :
    c = c' :=
  Prod.ext (eq_of_mul_pos h.2.1 h'.2.1) (eq_of_mul_pos h.2.2 h'.2.2)

theorem exists_mem_face {r t : ℝ} (hr : r ≠ 0) (ht : r ≠ t) : ∃ c, point r t ∈ face c := by
  obtain ⟨c₁, h₁⟩ := exists_mul_pos (sub_ne_zero.2 ht)
  obtain ⟨c₂, h₂⟩ := exists_mul_pos hr
  exact ⟨(c₁, c₂), point_mem_face_iff.2 ⟨h₁, h₂⟩⟩

/-- The surface consists of its four parts, the 2D Morse points and the cusps. -/
theorem mem_surface_cases {y : Fin 3 → ℝ} : y ∈ surface ↔
    (∃ c, y ∈ face c) ∨ point (time y) (time y) = y ∨ point 0 (time y) = y := by
  rw [mem_surface_iff]
  constructor
  · rintro ⟨r, h⟩
    rcases eq_or_ne r 0 with rfl | hr
    · exact Or.inr (Or.inr h)
    rcases eq_or_ne r (time y) with rfl | ht
    · exact Or.inr (Or.inl h)
    · exact Or.inl (h ▸ exists_mem_face hr (by simpa using ht))
  · rintro (⟨c, h⟩ | h | h)
    exacts [mem_surface_iff.1 h.1, ⟨_, h⟩, ⟨_, h⟩]

theorem cast_ne_zero (ε : ℤˣ) : ((ε : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast ε.ne_zero

theorem continuous_sign (ε : ℤˣ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    Continuous fun y => ((ε : ℤ) : ℝ) * f y :=
  continuous_const.mul hf

theorem continuous_difference : Continuous fun y : Fin 3 → ℝ => cube y - 2 * time y ^ 3 :=
  continuous_cube.sub (continuous_const.mul (continuous_time.pow 3))

theorem exists_param {c : ℤˣ × ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ face c) :
    ∃ r, r ≠ 0 ∧ r ≠ time y ∧ point r (time y) = y := by
  obtain ⟨r, h⟩ := mem_surface_iff.1 hy.1
  have hy := h ▸ hy
  rw [point_mem_face_iff] at hy
  refine ⟨r, fun e => ?_, fun e => ?_, h⟩
  · simp [e] at hy
  · simp [← e] at hy

/-- A part of the surface is the graph of a smooth function around each of its points. -/
theorem exists_graph_face {c : ℤˣ × ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ face c) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1, p 2) ∧
      ∀ᶠ y in 𝓝 p, y ∈ face c ↔ y 0 = g (y 1, y 2) := by
  obtain ⟨r, hr, ht, h⟩ := exists_param hp
  obtain ⟨g, hg, hev⟩ := exists_graph hr ht
  rw [h] at hg hev
  refine ⟨g, hg, ?_⟩
  filter_upwards [hev, (continuous_sign c.1 continuous_difference).continuousAt.eventually
    (eventually_gt_nhds hp.2.1), (continuous_sign c.2 continuous_cube).continuousAt.eventually
      (eventually_gt_nhds hp.2.2)] with y h h1 h2
  exact (and_iff_left ⟨h1, h2⟩).trans h

theorem isClosed_surface : IsClosed surface :=
  isClosed_eq (continuous_cube.pow 2) (continuous_const.mul ((continuous_apply 0).pow 3))

theorem closure_face {c : ℤˣ × ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ closure (face c)) :
    y ∈ face c ∨ point (time y) (time y) = y ∨ point 0 (time y) = y := by
  have h := closure_minimal (t := {y ∈ surface | 0 ≤ ((c.1 : ℤ) : ℝ) * (cube y - 2 * time y ^ 3) ∧
    0 ≤ ((c.2 : ℤ) : ℝ) * cube y}) (fun y h => ⟨h.1, h.2.1.le, h.2.2.le⟩)
      (isClosed_surface.inter ((isClosed_le continuous_const
        (continuous_sign c.1 continuous_difference)).inter (isClosed_le continuous_const
          (continuous_sign c.2 continuous_cube)))) hy
  refine (mem_surface_cases.1 h.1).imp_left fun ⟨c', hc'⟩ => ⟨h.1, ?_, ?_⟩
  · exact h.2.1.lt_of_ne' (mul_ne_zero (cast_ne_zero _) (right_ne_zero_of_mul hc'.2.1.ne'))
  · exact h.2.2.lt_of_ne' (mul_ne_zero (cast_ne_zero _) (right_ne_zero_of_mul hc'.2.2.ne'))

theorem convex_halfLine (ε : ℤˣ) (t : ℝ) : Convex ℝ {r : ℝ | 0 < ((ε : ℤ) : ℝ) * (r - t)} := by
  intro x hx y hy a b ha hb hab
  have h := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul, mem_Ioi] at h
  have e : ((ε : ℤ) : ℝ) * (a * x + b * y - t) =
      a * (((ε : ℤ) : ℝ) * (x - t)) + b * (((ε : ℤ) : ℝ) * (y - t)) := by
    linear_combination (((ε : ℤ) : ℝ) * t) * hab
  exact h.trans_eq e.symm

/-- The point of space over a point of the plane at the time `t`. -/
def lift (t : ℝ) (q : Fin 2 → ℝ) : Fin 3 → ℝ := ![q 0, q 1, t + 1 / 2]

theorem continuous_lift (t : ℝ) : Continuous (lift t) :=
  continuous_pi fun i => by
    fin_cases i
    exacts [continuous_apply 0, continuous_apply 1, continuous_const]

@[simp] theorem time_lift (t : ℝ) (q : Fin 2 → ℝ) : time (lift t q) = t := add_sub_cancel_right t _

/-- A fold line of the slice at the time `t`. -/
def curve (t : ℝ) (c : ℤˣ × ℤˣ) : Set (Fin 2 → ℝ) := lift t ⁻¹' face c

theorem point_eq_lift_iff {r t : ℝ} {q : Fin 2 → ℝ} :
    point r t = lift t q ↔ ![r ^ 2, 3 * t * r ^ 2 - 2 * r ^ 3] = q := by
  constructor
  · intro h
    funext i
    fin_cases i
    exacts [congrFun h 0, congrFun h 1]
  · rintro rfl
    rfl

theorem curve_eq (t : ℝ) (c : ℤˣ × ℤˣ) : curve t c =
    (fun r => ![r ^ 2, 3 * t * r ^ 2 - 2 * r ^ 3]) ''
      ({r : ℝ | 0 < ((c.1 : ℤ) : ℝ) * (r - t)} ∩ {r : ℝ | 0 < ((c.2 : ℤ) : ℝ) * (r - 0)}) := by
  ext q
  constructor
  · intro h
    obtain ⟨r, -, -, e⟩ := exists_param h
    rw [time_lift] at e
    refine ⟨r, ?_, point_eq_lift_iff.1 e⟩
    have h : lift t q ∈ face c := h
    rw [← e, point_mem_face_iff] at h
    simpa using h
  · rintro ⟨r, h, rfl⟩
    exact point_mem_face_iff.2 (by simpa using h)

theorem isPreconnected_curve (t : ℝ) (c : ℤˣ × ℤˣ) : IsPreconnected (curve t c) := by
  rw [curve_eq]
  refine ((convex_halfLine _ _).inter (convex_halfLine _ _)).isPreconnected.image _
    (Continuous.continuousOn (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_pow 2
  · exact (continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul (continuous_pow 3))

/-- Whether a point lies in the graphic of `F` does not depend on the time. -/
def IsConstant (F : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ z z' : Fin 3 → ℝ, z 0 = z' 0 → z 1 = z' 1 →
    (z ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F ↔
      z' ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F) ∧
    ∀ ε, z ∈ foldGraphic F ε ↔ z' ∈ foldGraphic F ε

theorem isConstant_morse (i : SingularityType.morse2D.Index) :
    IsConstant (SingularityType.morse2D.normalForm i) := fun z z' h0 h1 => by
  rw [MorseForm.normalForm_morse2D, MorseForm.graphic_morseF (cast_ne_zero _)]
  simp only [MorseForm.foldGraphic_morseF (cast_ne_zero _) (cast_ne_zero _), mem_ofPred_eq, h0, h1,
    implies_true, and_self]

theorem isConstant_cusp (i : SingularityType.cusp.Index) :
    IsConstant (SingularityType.cusp.normalForm i) := fun z z' h0 h1 => by
  rw [CuspForm.normalForm_cusp, CuspForm.graphic_cuspF _ (CuspForm.units_sq i)]
  simp only [CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq i), mem_ofPred_eq, h0, h1,
    implies_true, and_self]

/-- The slice of the surface through an arc has the picture of the arc as its local picture. -/
theorem isLocalModelAt_slice {p : Fin 3 → ℝ} {F ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} (h : IsModelAt p F ψ)
    (hF : IsConstant F) {S : Set (Fin 2 → ℝ)} {L : ℤˣ → Set (Fin 2 → ℝ)}
    (hS : ∀ q, q ∈ S ↔ lift (time p) q ∈ surface)
    (hL : ∀ ε q, q ∈ L ε ↔ lift (time p) q ∈ folds ε) :
    IsLocalModelAt (prism univ univ) (prism S univ) (fun ε => prism (L ε) univ)
      ![p 0, p 1, 0] F := by
  obtain ⟨hψ, hψ0, hev⟩ := h
  set ℓ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => lift (time p) ![y 0, y 1]
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ ℝ 0, contDiff_apply ℝ ℝ 1, contDiff_const]
  have hℓp : ℓ ![p 0, p 1, 0] = p := funext fun i => by
    fin_cases i
    exacts [rfl, rfl, sub_add_cancel _ _]
  have ht : Tendsto ℓ (𝓝 ![p 0, p 1, 0]) (𝓝 p) := hℓ.continuous.tendsto' _ _ hℓp
  refine ⟨fun y => ![ψ (ℓ y) 0, ψ (ℓ y) 1, y 2], ?_, ?_, _, ht.eventually hev, ?_, fun ε => ?_⟩
  · have hd (i : Fin 3) : HasDerivAt (fun s : ℝ => ψ (p + s • Pi.single i 1) i)
        (fderiv ℝ ψ p (Pi.single i 1) i) 0 := by
      have hl : HasDerivAt (fun s : ℝ => p + s • (Pi.single i 1 : Fin 3 → ℝ))
          (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin 3 → ℝ)).const_add p
      obtain ⟨e, he⟩ := hψ.hasFDerivAt
      have he' : HasFDerivAt ψ (fderiv ℝ ψ p) (p + (0 : ℝ) • (Pi.single i 1 : Fin 3 → ℝ)) := by
        simpa using he.differentiableAt.hasFDerivAt
      exact hasDerivAt_pi.1 (he'.comp_hasDerivAt (0 : ℝ) hl) i
    obtain ⟨U, hU, hc⟩ := hψ.contDiffOn
    refine isFlagChartAt_of_hasDerivAt (m := ![fderiv ℝ ψ p (Pi.single 0 1) 0,
      fderiv ℝ ψ p (Pi.single 1 1) 1, 1]) ?_ (fun y y' e => e) (fun y y' e _ => ?_) (fun i => ?_)
      fun i => ?_
    · filter_upwards [ht.eventually (eventually_mem_nhds_iff.2 hU)] with y hy
      have h := contDiffAt_pi.1 ((hc.contDiffAt hy).comp y hℓ.contDiffAt)
      refine contDiffAt_pi.2 fun i => ?_
      fin_cases i
      exacts [h 0, h 1, (contDiff_apply ℝ ℝ 2).contDiffAt]
    · exact hψ.comp_one _ _ e rfl
    · fin_cases i
      exacts [hψ.pos 0, hψ.pos 1, one_pos]
    · have hp (i : Fin 3) (hi : i ≠ 2) (s : ℝ) :
          ℓ (![p 0, p 1, 0] + s • Pi.single i 1) = p + s • Pi.single i 1 := by
        funext j
        fin_cases j
        · rfl
        · rfl
        · show time p + 1 / 2 = p 2 + s * (Pi.single i 1 : Fin 3 → ℝ) 2
          rw [Pi.single_eq_of_ne hi.symm, mul_zero, add_zero]
          exact sub_add_cancel _ _
      fin_cases i
      · refine (hd 0).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        exact congrArg (ψ · 0) (hp 0 (by decide) s)
      · refine (hd 1).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        exact congrArg (ψ · 1) (hp 1 (by decide) s)
      · refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp
  · simp only [hℓp, hψ0]
    funext i
    fin_cases i <;> rfl
  · ext y
    refine and_congr_left fun _ => and_congr_left fun hy => ?_
    exact ((and_iff_left (mem_univ _)).trans (hS _)).trans (hy.1.trans
      (hF (ψ (ℓ y)) ![ψ (ℓ y) 0, ψ (ℓ y) 1, y 2] rfl rfl).1)
  · ext y
    refine and_congr_left fun _ => and_congr_left fun hy => ?_
    exact ((and_iff_left (mem_univ _)).trans (hL ε _)).trans ((hy.2 ε).trans
      ((hF (ψ (ℓ y)) ![ψ (ℓ y) 0, ψ (ℓ y) 1, y 2] rfl rfl).2 ε))

theorem point_self_eq_lift_iff {t : ℝ} {q : Fin 2 → ℝ} :
    point t t = lift t q ↔ q = ![t ^ 2, t ^ 3] := by
  rw [point_eq_lift_iff, eq_comm, show 3 * t * t ^ 2 - 2 * t ^ 3 = t ^ 3 by ring]

theorem point_zero_eq_lift_iff {t : ℝ} {q : Fin 2 → ℝ} : point 0 t = lift t q ↔ q = 0 := by
  rw [point_eq_lift_iff, eq_comm]
  have e : ![(0 : ℝ) ^ 2, 3 * t * 0 ^ 2 - 2 * 0 ^ 3] = 0 := by
    funext i
    fin_cases i <;> simp
  rw [e]

theorem lift_mem_surface_iff {t : ℝ} {q : Fin 2 → ℝ} : lift t q ∈ surface ↔
    q ∈ (⋃ c, curve t c) ∪ ↑({![t ^ 2, t ^ 3]} : Finset (Fin 2 → ℝ)) ∪
      ↑({0} : Finset (Fin 2 → ℝ)) := by
  rw [mem_surface_cases, time_lift, point_self_eq_lift_iff, point_zero_eq_lift_iff, ← or_assoc]
  simp only [mem_union, mem_iUnion, Finset.coe_singleton, mem_singleton_iff]
  rfl

theorem lift_mem_folds_iff {t : ℝ} {ε : ℤˣ} {q : Fin 2 → ℝ} :
    lift t q ∈ folds ε ↔ q ∈ ⋃ (c) (_ : index c = ε), curve t c := by
  simp only [folds, mem_iUnion]
  rfl

theorem isLocalModelAt_slice_morse {σ : ℤˣ} {t : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t) :
    IsLocalModelAt (prism univ univ) (prism ((⋃ c, curve t c) ∪
      ↑({![t ^ 2, t ^ 3]} : Finset (Fin 2 → ℝ)) ∪ ↑({0} : Finset (Fin 2 → ℝ))) univ)
        (fun ε => prism (⋃ (c) (_ : index c = ε), curve t c) univ) ![t ^ 2, t ^ 3, 0]
          (SingularityType.morse2D.normalForm (-σ, σ)) := by
  have h := isLocalModelAt_slice (isModelAt_morse h) (isConstant_morse _)
    (fun q => by rw [time_point, lift_mem_surface_iff])
    (fun ε q => by rw [time_point, lift_mem_folds_iff])
  have e : point t t 1 = t ^ 3 := by
    show 3 * t * t ^ 2 - 2 * t ^ 3 = t ^ 3
    ring
  rwa [e] at h

theorem isLocalModelAt_slice_cusp {σ : ℤˣ} {t : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t) :
    IsLocalModelAt (prism univ univ) (prism ((⋃ c, curve t c) ∪
      ↑({![t ^ 2, t ^ 3]} : Finset (Fin 2 → ℝ)) ∪ ↑({0} : Finset (Fin 2 → ℝ))) univ)
        (fun ε => prism (⋃ (c) (_ : index c = ε), curve t c) univ) ![0, 0, 0]
          (SingularityType.cusp.normalForm (-σ)) := by
  have h := isLocalModelAt_slice (isModelAt_cusp h) (isConstant_cusp _)
    (fun q => by rw [time_point, lift_mem_surface_iff])
    (fun ε q => by rw [time_point, lift_mem_folds_iff])
  have e0 : point 0 t 0 = 0 := by simp [point]
  have e1 : point 0 t 1 = 0 := by simp [point]
  rwa [e0, e1] at h

/-- The slice of the surface at a time of the sign `σ`. -/
def slice {σ : ℤˣ} {t : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * t) : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := ℤˣ × ℤˣ
  curve := curve t
  foldIndex := index
  morse := {![t ^ 2, t ^ 3]}
  morseIndex := fun _ => (-σ, σ)
  cusp := {0}
  cuspIndex := fun _ => -σ
  subset := subset_univ _
  isPreconnected := isPreconnected_curve t
  isLocalGraph := fun c p hp => by
    obtain ⟨g, hg, hev⟩ := exists_graph_face (show lift t p ∈ face c from hp)
    refine ⟨fun x => g (x, t + 1 / 2), ?_, _, (continuous_lift t).continuousAt.eventually hev, ?_⟩
    · exact ContDiffAt.comp (p 1) hg (contDiffAt_id.prodMk contDiffAt_const)
    · ext q
      exact ⟨fun h => ⟨⟨h.2.1 h.1, h.2⟩, mem_univ _⟩, fun h => ⟨h.1.2.2 h.1.1, h.1.2⟩⟩
  closure_subset := fun c q hq => by
    have h := closure_face ((continuous_lift t).closure_preimage_subset _ hq.1)
    rw [time_lift, point_self_eq_lift_iff, point_zero_eq_lift_iff, ← or_assoc] at h
    simp only [Finset.coe_singleton, mem_union, mem_singleton_iff]
    exact h
  disjoint := fun c => by
    rw [disjoint_left]
    intro q hq h
    have hq : lift t q ∈ face c := hq
    rw [Finset.coe_singleton, Finset.coe_singleton] at h
    rcases h with h | h
    · rw [← point_self_eq_lift_iff.2 h, point_mem_face_iff, sub_self, mul_zero] at hq
      exact lt_irrefl _ hq.1
    · rw [← point_zero_eq_lift_iff.2 h, point_mem_face_iff, mul_zero] at hq
      exact lt_irrefl _ hq.2
  disjoint_morse_cusp := by
    rw [Finset.coe_singleton, Finset.coe_singleton, disjoint_singleton]
    intro e
    exact pow_ne_zero 2 (right_ne_zero_of_mul h.ne') (congrFun e 0)
  transverse := fun c c' hc p hp => (hc (eq_of_mem_face hp.1 hp.2)).elim
  no_triple := fun c p hp => by
    have := c.injective (eq_of_mem_face (hp 0) (hp 1))
    exact absurd this (by decide)
  morse_model := fun p => by
    rw [Finset.mem_singleton.1 p.2]
    exact isLocalModelAt_slice_morse h
  cusp_model := fun p => by
    rw [Finset.mem_singleton.1 p.2]
    exact isLocalModelAt_slice_cusp h

end ComplementaryLemmas.CuspFlip
