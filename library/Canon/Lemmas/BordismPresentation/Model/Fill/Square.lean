/-
Filling closed discs from arcs in their rims.
-/
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.CylinderBall
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Filling discs

An arc in the rim of a closed disc is the upper half circle in suitable coordinates of the disc.
Hence a map of three sides of a square into the rim of a disc extends to a homeomorphism of the
square with the disc.

## Main results

* `BordismPresentation.Model.Fill.exists_homeomorph_of_arc`: coordinates in which an arc of the
  rim is the upper half circle.
* `BordismPresentation.Model.Fill.exists_homeomorph_fill_square`: filling a square from three
  sides.
-/

open Set Metric Function
open scoped unitInterval Real

noncomputable section

namespace BordismPresentation.Model.Fill

/-- Two arcs of the circle given by angles `f`, increasing, and `g`, decreasing, from a common
start, read with the sign `s`. -/
private def twoArcs (s : ℝ) (f g : I → ℝ) : I ⊕ I → Circle :=
  Sum.elim (fun t => Circle.exp (s * f t)) fun t => Circle.exp (s * g t)

section TwoArcs

variable {s : ℝ} {f g : I → ℝ}

/-- When the angles span one turn, the two arcs meet in their ends only. -/
private theorem twoArcs_eq_iff (hs : s = 1 ∨ s = -1) (hf : StrictMono f) (hg : StrictAnti g)
    (h0 : f 0 = g 0) (h1 : f 1 - g 1 = 2 * π) (u v : I ⊕ I) :
    twoArcs s f g u = twoArcs s f g v ↔ u = v ∨ ∃ t : I, (t = 0 ∨ t = 1) ∧
      (u = .inl t ∨ u = .inr t) ∧ (v = .inl t ∨ v = .inr t) := by
  have hexp : ∀ x y : ℝ, Circle.exp (s * x) = Circle.exp (s * y) ↔
      ∃ n : ℤ, x = y + n * (2 * π) := fun x y => by
    rw [Circle.exp_eq_exp]
    rcases hs with rfl | rfl
    · simp
    · constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by push_cast; linarith⟩
  have hπ : 0 < 2 * π := by positivity
  have hnear : ∀ x y : ℝ, ∀ n : ℤ, x = y + n * (2 * π) → x - y < 2 * π → y - x < 2 * π →
      x = y := fun x y n hn ha hb => by
    have h1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) hπ.le
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith) hπ.le
    have : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    simpa [this] using hn
  have hg10 : g 1 < g 0 := hg (show (0 : I) < 1 by exact zero_lt_one)
  have hf01 : f 0 < f 1 := hf (show (0 : I) < 1 by exact zero_lt_one)
  have hfb : ∀ t, f 0 ≤ f t ∧ f t ≤ f 1 := fun t =>
    ⟨hf.monotone t.2.1, hf.monotone t.2.2⟩
  have hgb : ∀ t, g 1 ≤ g t ∧ g t ≤ g 0 := fun t =>
    ⟨hg.antitone t.2.2, hg.antitone t.2.1⟩
  have hlr : ∀ t t', Circle.exp (s * f t) = Circle.exp (s * g t') →
      t = t' ∧ (t = 0 ∨ t = 1) := by
    intro t t' h
    obtain ⟨n, hn⟩ := (hexp _ _).1 h
    by_cases hsame : f t = g t'
    · have e0 : f t = f 0 := le_antisymm (by linarith [(hgb t').2]) (hfb t).1
      have e0' : g t' = g 0 := le_antisymm (hgb t').2 (h0.symm.trans_le (e0.ge.trans_eq hsame))
      exact ⟨(hf.injective e0).trans (hg.injective e0').symm, .inl (hf.injective e0)⟩
    · have hfar : ¬f t - g t' < 2 * π := fun h' => hsame
        (hnear _ _ n hn h' (by linarith [(hfb t).1, (hgb t').2]))
      have e1 : f t = f 1 := le_antisymm (hfb t).2 (by linarith [(hgb t').1])
      have e1' : g t' = g 1 := le_antisymm (by linarith) (hgb t').1
      exact ⟨(hf.injective e1).trans (hg.injective e1').symm, .inr (hf.injective e1)⟩
  rcases u with t | t <;> rcases v with t' | t' <;>
    simp only [twoArcs, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      or_false, false_or]
  · refine ⟨fun h => .inl ?_, ?_⟩
    · obtain ⟨n, hn⟩ := (hexp _ _).1 h
      exact hf.injective (hnear _ _ n hn (by linarith [(hfb t).2, (hfb t').1])
        (by linarith [(hfb t').2, (hfb t).1]))
    · rintro (rfl | ⟨_, -, rfl, rfl⟩) <;> rfl
  · refine ⟨fun h => ⟨t, (hlr _ _ h).2, rfl, (hlr _ _ h).1.symm⟩, ?_⟩
    rintro ⟨_, h, rfl, rfl⟩
    refine (hexp _ _).2 ?_
    rcases h with rfl | rfl
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by push_cast; linarith⟩
  · refine ⟨fun h => ⟨t, (hlr _ _ h.symm).1 ▸ (hlr _ _ h.symm).2, rfl, (hlr _ _ h.symm).1⟩, ?_⟩
    rintro ⟨_, h, rfl, rfl⟩
    refine ((hexp _ _).2 ?_).symm
    rcases h with rfl | rfl
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by push_cast; linarith⟩
  · refine ⟨fun h => .inl ?_, ?_⟩
    · obtain ⟨n, hn⟩ := (hexp _ _).1 h
      exact hg.injective (hnear _ _ n hn (by linarith [(hgb t).2, (hgb t').1])
        (by linarith [(hgb t').2, (hgb t).1]))
    · rintro (rfl | ⟨_, -, rfl, rfl⟩) <;> rfl

/-- When the angles span one turn, the two arcs cover the circle. -/
private theorem surjective_twoArcs (hs : s = 1 ∨ s = -1) (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) (h1 : f 1 - g 1 = 2 * π) : Surjective (twoArcs s f g) := by
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  obtain ⟨y, hy, hxy⟩ : ∃ y, y ∈ Icc (g 1) (f 1) ∧ Circle.exp (s * y) = Circle.exp x := by
    have h := toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π) (g 1) (s * x)
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 2 * π) (g 1) (s * x),
      ⟨h.1, by linarith [h.2]⟩, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.exp_eq_exp]
    rcases hs with rfl | rfl
    · exact ⟨-toIcoDiv (by positivity : (0 : ℝ) < 2 * π) (g 1) (1 * x), by push_cast; ring⟩
    · exact ⟨toIcoDiv (by positivity : (0 : ℝ) < 2 * π) (g 1) (-1 * x), by ring⟩
  rw [← hxy]
  rcases le_total (f 0) y with h | h
  · obtain ⟨t, rfl⟩ := intermediate_value_univ (0 : I) 1 hf ⟨h, hy.2⟩
    exact ⟨.inl t, rfl⟩
  · obtain ⟨t, rfl⟩ := intermediate_value_univ (1 : I) 0 hg ⟨hy.1, h0 ▸ h⟩
    exact ⟨.inr t, rfl⟩

end TwoArcs

/-- The upper half circle, from `1` to `-1`. -/
def upperArc (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (π * t), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- **An arc in the rim of a disc is the upper half circle.** -/
theorem exists_homeomorph_of_arc (θ : Z ≃ₜ closedBall (0 : ℂ) 1) (a : C(I, Z)) (ha : Injective a)
    (hθ : ∀ t, ‖(θ (a t) : ℂ)‖ = 1) :
    ∃ h : Z ≃ₜ closedBall (0 : ℂ) 1, (∀ t, h (a t) = upperArc t) ∧
      ∀ z, ‖(h z : ℂ)‖ = 1 ↔ ‖(θ z : ℂ)‖ = 1 := by
  let c : C(I, Circle) := ⟨fun t => ⟨(θ (a t) : ℂ), mem_sphere_zero_iff_norm.2 (hθ t)⟩,
    (continuous_subtype_val.comp (θ.continuous.comp a.continuous)).subtype_mk _⟩
  have hci : Injective c := fun t t' h => ha (θ.injective (Subtype.ext (congrArg Subtype.val h :)))
  obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts c (Complex.arg (c 0))
    (Circle.exp_arg _).symm
  have hL' : ∀ t, Circle.exp (L t) = c t := fun t => congrFun hL t
  have hLi : Injective L := fun t t' h => hci (by rw [← hL', ← hL', h])
  -- the sign of the arc
  obtain ⟨s, hs, hmono⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ StrictMono fun t => s * L t := by
    rcases L.continuous.strictMono_of_inj_boundedOrder' hLi with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h.neg⟩
  have hss : ∀ x : ℝ, s * (s * x) = x := fun x => by rcases hs with rfl | rfl <;> ring
  let f : I → ℝ := fun t => s * L t
  have hfc : Continuous f := continuous_const.mul L.continuous
  -- the arc goes less than once round
  have hturn : f 1 - f 0 < 2 * π := by
    by_contra hge
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hfc
      (show f 0 + 2 * π ∈ Icc (f 0) (f 1) from ⟨by linarith [Real.pi_pos], le_sub_iff_add_le'.1
          (not_lt.1 hge)⟩)
    have hsame : c t = c 0 := by
      rw [← hL', ← hL', Circle.exp_eq_exp]
      rcases hs with rfl | rfl
      · exact ⟨1, by simp only [f] at ht; push_cast; linarith⟩
      · exact ⟨-1, by simp only [f] at ht; push_cast; linarith⟩
    rw [hci hsame] at ht
    linarith [Real.pi_pos]
  let g : I → ℝ := fun t => f 0 + (t : ℝ) * (f 1 - 2 * π - f 0)
  have hgc : Continuous g := by fun_prop
  have hga : StrictAnti g := fun t t' h => by
    have : (t : ℝ) < t' := h
    show f 0 + _ < f 0 + _
    nlinarith
  have hg0 : f 0 = g 0 := by simp [g]
  have hg1 : f 1 - g 1 = 2 * π := by simp [g]
  -- the half circles
  let f₀ : I → ℝ := fun t => π * t
  let g₀ : I → ℝ := fun t => -(π * t)
  have hf₀ : StrictMono f₀ := fun t t' h => mul_lt_mul_of_pos_left h Real.pi_pos
  have hg₀ : StrictAnti g₀ := fun t t' h => neg_lt_neg (hf₀ h)
  have hc₀ : Continuous f₀ ∧ Continuous g₀ := ⟨by fun_prop, by fun_prop⟩
  have h00 : f₀ 0 = g₀ 0 := by simp [f₀, g₀]
  have h01 : f₀ 1 - g₀ 1 = 2 * π := by simp [f₀, g₀]; ring
  have hcont : ∀ (r : ℝ) {u v : I → ℝ}, Continuous u → Continuous v →
      Continuous (twoArcs r u v) := fun r {u v} hu hv => continuous_sumElim.2
    ⟨Circle.exp.continuous.comp (continuous_const.mul hu),
      Circle.exp.continuous.comp (continuous_const.mul hv)⟩
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_apply_eq_iff (hcont s hfc hgc) (hcont 1 hc₀.1 hc₀.2)
    (surjective_twoArcs hs hfc hgc hg0 hg1)
    (surjective_twoArcs (.inl rfl) hc₀.1 hc₀.2 h00 h01)
    fun u v => (twoArcs_eq_iff hs hmono hga hg0 hg1 u v).trans
      (twoArcs_eq_iff (.inl rfl) hf₀ hg₀ h00 h01 u v).symm
  let ψ : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨(z : ℂ), z.2⟩
      invFun := fun z => ⟨(z : ℂ), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨θ.trans (Homeomorph.radialExtensionClosedBall ((ψ.symm.trans φ).trans ψ)),
    fun t => Subtype.ext ?_, fun z => ?_⟩
  · show Homeomorph.radialExtension _ (θ (a t) : ℂ) = _
    rw [show (θ (a t) : ℂ) = (ψ (c t) : ℂ) from rfl, Homeomorph.radialExtension_of_mem_sphere]
    show (φ (c t) : ℂ) = Circle.exp (π * t)
    rw [← hL', ← hss (L t)]
    refine congrArg Subtype.val ((hφ (.inl t)).trans ?_)
    show Circle.exp (1 * (π * t)) = _
    rw [one_mul]
  · show ‖Homeomorph.radialExtension _ (θ z : ℂ)‖ = 1 ↔ _
    rw [Homeomorph.norm_radialExtension]

/-- Three sides of the square: the bottom and the two ends. -/
abbrev ThreeSides : Type := {p : I × I // p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1}

/-- The three sides as one path, down the first end, along the bottom and up the last end. -/
private def sidesPath (u : I) : ThreeSides :=
  ⟨(projIcc 0 1 zero_le_one (max (1 - 3 * (u : ℝ)) (3 * u - 2)),
    projIcc 0 1 zero_le_one (3 * (u : ℝ) - 1)), by
    rcases le_total (3 * (u : ℝ)) 1 with h | h
    · exact .inr (.inl (projIcc_of_le_left zero_le_one (by linarith)))
    · rcases le_total 2 (3 * (u : ℝ)) with h' | h'
      · exact .inr (.inr (projIcc_of_right_le zero_le_one (by linarith)))
      · exact .inl (projIcc_of_le_left zero_le_one (max_le (by linarith) (by linarith)))⟩

private theorem continuous_sidesPath : Continuous sidesPath := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _ <;>
    exact continuous_projIcc.comp (by fun_prop)

private theorem coe_sidesPath (u : I) :
    (((sidesPath u : I × I).1 : ℝ) = max 0 (max (1 - 3 * (u : ℝ)) (3 * u - 2))) ∧
      (((sidesPath u : I × I).2 : ℝ) = max 0 (min 1 (3 * (u : ℝ) - 1))) := by
  refine ⟨?_, ?_⟩
  · show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [coe_projIcc, min_eq_right (max_le (sub_le_self _ (mul_nonneg (by norm_num) u.2.1))
        (by linarith [u.2.2]))]
  · show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [coe_projIcc]

private theorem injective_sidesPath : Injective sidesPath := by
  intro u v h
  have h1 := congrArg (fun p : ThreeSides => ((p : I × I).1 : ℝ)) h
  have h2 := congrArg (fun p : ThreeSides => ((p : I × I).2 : ℝ)) h
  simp only [(coe_sidesPath _).1, (coe_sidesPath _).2] at h1 h2
  refine Subtype.ext ?_
  have hu := u.2
  have hv := v.2
  simp only [mem_Icc] at hu hv
  grind

private theorem surjective_sidesPath : Surjective sidesPath := by
  rintro ⟨⟨t, s⟩, h⟩
  have hts : ∀ u : I, max 0 (max (1 - 3 * (u : ℝ)) (3 * u - 2)) = t →
      max 0 (min 1 (3 * (u : ℝ) - 1)) = s → ∃ u, sidesPath u = ⟨(t, s), h⟩ := fun u e1 e2 =>
    ⟨u, Subtype.ext (Prod.ext (Subtype.ext ((coe_sidesPath u).1.trans e1))
      (Subtype.ext ((coe_sidesPath u).2.trans e2)))⟩
  have ht := t.2
  have hs := s.2
  simp only [mem_Icc] at ht hs
  rcases h with h | h | h
  · have h' : (t : ℝ) = 0 := congrArg Subtype.val h
    refine hts ⟨((s : ℝ) + 1) / 3, by linarith, by linarith⟩ ?_ ?_ <;> grind
  · have h' : (s : ℝ) = 0 := congrArg Subtype.val h
    refine hts ⟨(1 - (t : ℝ)) / 3, div_nonneg (sub_nonneg.2 ht.2) (by norm_num), by linarith⟩ ?_ ?_
        <;> grind
  · have h' : (s : ℝ) = 1 := congrArg Subtype.val h
    refine hts ⟨((t : ℝ) + 2) / 3, div_nonneg (add_nonneg ht.1 zero_le_two) (by norm_num),
        by linarith⟩ ?_ ?_ <;> grind

/-- **Filling a square from three sides.**  An injective map of the bottom and the two ends of
the square into the rim of a closed disc extends to a homeomorphism of the square with the disc,
which carries the boundary onto the rim. -/
theorem exists_homeomorph_fill_square (θ : Z ≃ₜ closedBall (0 : ℂ) 1) (e : C(ThreeSides, Z))
    (he : Injective e) (hθ : ∀ p, ‖(θ (e p) : ℂ)‖ = 1) :
    ∃ g : I × I ≃ₜ Z, (∀ p : ThreeSides, g p = e p) ∧
      ∀ p, ‖(θ (g p) : ℂ)‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨c, hc⟩ := exists_homeomorph_rectangle_closedBall
    (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1)
  let sq : I × I ≃ₜ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    (Homeomorph.Set.prod _ _).symm
  have hsq : ∀ p : I × I, ‖(c (sq p) : ℂ)‖ = 1 ↔
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [← hc]
    simp only [← Subtype.coe_inj, Set.Icc.coe_zero, Set.Icc.coe_one]
    rfl
  let side : C(I, ThreeSides) := ⟨sidesPath, continuous_sidesPath⟩
  obtain ⟨h₁, h₁a, h₁n⟩ := exists_homeomorph_of_arc (sq.trans c)
    ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp side)
    (Subtype.val_injective.comp injective_sidesPath)
    fun u => (hsq _).2 ((sidesPath u).2.elim .inl fun h => .inr (.inr h))
  obtain ⟨h₂, h₂a, h₂n⟩ := exists_homeomorph_of_arc θ (e.comp side)
    (he.comp injective_sidesPath) fun u => hθ _
  refine ⟨h₁.trans h₂.symm, fun p => ?_, fun p => ?_⟩
  · obtain ⟨u, rfl⟩ := surjective_sidesPath p
    show h₂.symm (h₁ _) = _
    rw [show h₁ (sidesPath u : I × I) = _ from h₁a u, ← h₂a u, h₂.symm_apply_apply]
    rfl
  · show ‖(θ (h₂.symm (h₁ p)) : ℂ)‖ = 1 ↔ _
    rw [← h₂n, h₂.apply_symm_apply, h₁n]
    exact hsq p

end BordismPresentation.Model.Fill
