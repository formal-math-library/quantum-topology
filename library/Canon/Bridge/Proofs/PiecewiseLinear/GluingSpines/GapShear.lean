/-
Squeezing the glued space less its vertices towards the dual spine, piecewise affinely.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.BipyramidShrink
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TwoThree
import Canon.Lemmas.Topology.TetrahedralGluing.SpineEnd
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates

/-!
# Squeezing towards the dual spine

In a tetrahedron every coordinate but the largest gains a part of itself, or of the excess of the
largest, whichever is less, and the largest pays.  This is one piecewise affine formula which
commutes with renaming, fixes butterfly and corners, keeps the faces and lowers the excess.  On
the glued space less the vertices it is a homeomorphism, and its iterates carry any compact set
into any neighbourhood of the dual spine.

## Main definitions and results

* `TetrahedralGluing.gapShear`, `isPiecewiseAffineOn_gapShear`: the formula.
* `TetrahedralGluing.exists_squeeze`: its iterates squeeze.
-/

noncomputable section

open Set Function Topology Equiv Canon

namespace TetrahedralGluing

/-- The flow from the largest coordinate to the others. -/
def gapFlow (y : Fin 4 → ℝ) (c : Fin 4) : ℝ :=
  min (coordGap y) (y c) -
    min (∑ d, min (coordGap y) (y d)) (4 * max 0 (y c - topCoord y + coordGap y))

/-- One step of the squeeze. -/
def gapShear (y : Fin 4 → ℝ) (c : Fin 4) : ℝ :=
  y c + 1 / 32 * gapFlow y c

/-- The flow commutes with renaming. -/
theorem gapShear_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) : gapShear (y ∘ e) = gapShear y ∘ e := by
  funext c
  simp only [gapShear, gapFlow, coordGap_comp, topCoord_comp, comp_apply]
  rw [Equiv.sum_comp e fun d => min (coordGap y) (y d)]

section Simplex

variable {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
include hy

/-- The values of the flow on the simplex. -/
theorem exists_gapFlow : ∃ a b, b ≠ a ∧ (∀ c, c ≠ a → coordGap y ≤ y a - y c) ∧
    y a - y b = coordGap y ∧ (1 - coordGap y) / 4 ≤ y b ∧
    (∀ c, c ≠ a → gapFlow y c = min (coordGap y) (y c)) ∧
    gapFlow y a = -∑ c ∈ Finset.univ.erase a, min (coordGap y) (y c) := by
  obtain ⟨a, hgap, htop, b, hb, hg⟩ := exists_coordGap y
  have h0 := coordGap_nonneg y
  have hta : topCoord y = y a := topCoord_eq htop
  have hga : coordGap y ≤ y a := by linarith [hy.1 b]
  have hU := Finset.add_sum_erase Finset.univ (fun d => min (coordGap y) (y d)) (Finset.mem_univ a)
  rw [min_eq_left hga] at hU
  have hle : ∀ c, min (coordGap y) (y c) ≤ coordGap y := fun c => min_le_left _ _
  have hnn : ∀ c, 0 ≤ min (coordGap y) (y c) := fun c => le_min h0 (hy.1 c)
  refine ⟨a, b, hb, hgap, hg, ?_, fun c hc => ?_, ?_⟩
  · have : ∑ _c : Fin 4, y a ≥ ∑ c, y c := Finset.sum_le_sum fun c _ => htop c
    have h4 : ∑ c, y c ≤ y a + ∑ c ∈ Finset.univ.erase a, (y a - coordGap y) := by
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)]
      exact add_le_add_right (Finset.sum_le_sum fun c hc => by
        linarith [hgap c (Finset.ne_of_mem_erase hc)]) _
    simp [hy.2] at h4
    linarith
  · rw [gapFlow, hta, max_eq_left (by linarith [hgap c hc]), mul_zero,
      min_eq_right (Finset.sum_nonneg fun d _ => hnn d), sub_zero]
  · have hcard : ∑ c ∈ Finset.univ.erase a, min (coordGap y) (y c) ≤ 3 * coordGap y :=
      (Finset.sum_le_sum fun c _ => hle c).trans (le_of_eq (by simp [Finset.card_erase_of_mem]))
    rw [gapFlow, hta, sub_self, zero_add, max_eq_right h0, min_eq_left hga, ← hU,
      min_eq_left (by linarith)]
    ring

/-- The step stays in the simplex, and a coordinate vanishes after it only if before. -/
theorem gapShear_mem : gapShear y ∈ stdSimplex ℝ (Fin 4) ∧
    ∀ c, gapShear y c = 0 ↔ y c = 0 := by
  obtain ⟨a, b, hb, hgap, hg, -, hne, ha⟩ := exists_gapFlow hy
  have h0 := coordGap_nonneg y
  have hpos : ∀ c, c ≠ a → y c ≤ gapShear y c := fun c hc => by
    rw [gapShear, hne c hc]
    linarith [le_min h0 (hy.1 c)]
  have hcard : ∑ c ∈ Finset.univ.erase a, min (coordGap y) (y c) ≤ 3 * coordGap y :=
    (Finset.sum_le_sum fun c _ => min_le_left _ _).trans
      (le_of_eq (by simp [Finset.card_erase_of_mem]))
  have hya : 0 < y a := by
    by_contra! h
    have : ∑ c, y c ≤ 0 := Finset.sum_nonpos fun c _ => by
      rcases eq_or_ne c a with rfl | hc
      · exact h
      · linarith [hgap c hc]
    linarith [hy.2]
  have hpa : 0 < gapShear y a := by
    rw [gapShear, ha]
    linarith [hy.1 b]
  refine ⟨⟨fun c => ?_, ?_⟩, fun c => ?_⟩
  · rcases eq_or_ne c a with rfl | hc
    · exact hpa.le
    · exact (hy.1 c).trans (hpos c hc)
  · simp only [gapShear, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2]
    rw [← Finset.add_sum_erase Finset.univ (gapFlow y) (Finset.mem_univ a), ha,
      Finset.sum_congr rfl fun c hc => hne c (Finset.ne_of_mem_erase hc)]
    ring
  · rcases eq_or_ne c a with rfl | hc
    · exact ⟨fun h => absurd h hpa.ne', fun h => absurd h hya.ne'⟩
    · refine ⟨fun h => le_antisymm (h ▸ hpos c hc) (hy.1 c), fun h => ?_⟩
      rw [gapShear, hne c hc, h, min_eq_right h0]
      ring

/-- The excess goes down. -/
theorem coordGap_gapShear_le :
    coordGap (gapShear y) ≤ coordGap y - min (coordGap y) ((1 - coordGap y) / 4) / 32 := by
  obtain ⟨a, b, hb, hgap, hg, hyb, hne, ha⟩ := exists_gapFlow hy
  have h0 := coordGap_nonneg y
  have hnn : ∀ c ∈ Finset.univ.erase a, 0 ≤ min (coordGap y) (y c) := fun c _ => le_min h0 (hy.1 c)
  have hsum := Finset.single_le_sum hnn
    (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  have hcard : ∑ c ∈ Finset.univ.erase a, min (coordGap y) (y c) ≤ 3 * coordGap y :=
    (Finset.sum_le_sum fun c _ => min_le_left _ _).trans
      (le_of_eq (by simp [Finset.card_erase_of_mem]))
  have hm : min (coordGap y) ((1 - coordGap y) / 4) ≤ min (coordGap y) (y b) :=
    min_le_min le_rfl hyb
  refine coordGap_le_iff.2 fun d => ?_
  obtain rfl | hd := eq_or_ne d a
  · refine ⟨b, hb, ?_⟩
    rw [gapShear, gapShear, hne b hb, ha]
    linarith [le_min h0 (hy.1 b)]
  · refine ⟨a, hd.symm, ?_⟩
    rw [gapShear, gapShear, hne d hd, ha]
    linarith [hgap d hd, min_le_left (coordGap y) (y d),
      min_le_left (coordGap y) ((1 - coordGap y) / 4)]

/-- Butterflies and corners are fixed. -/
theorem gapShear_eq_self (h : coordGap y = 0 ∨ coordGap y = 1) : gapShear y = y := by
  obtain ⟨a, b, hb, hgap, hg, -, hne, ha⟩ := exists_gapFlow hy
  have hz : ∀ c, c ≠ a → min (coordGap y) (y c) = 0 := fun c hc => by
    rcases h with h | h
    · rw [h, min_eq_left (hy.1 c)]
    · have hac := Finset.single_le_sum (fun d _ => hy.1 d) (Finset.mem_univ a)
      rw [hy.2] at hac
      have : y c = 0 := le_antisymm (by linarith [hgap c hc]) (hy.1 c)
      rw [h, this, min_eq_right zero_le_one]
  funext c
  obtain rfl | hc := eq_or_ne c a
  · rw [gapShear, ha, Finset.sum_eq_zero fun d hd => hz d (Finset.ne_of_mem_erase hd)]
    ring
  · rw [gapShear, hne c hc, hz c hc]
    ring

end Simplex

/-- The excess is Lipschitz. -/
theorem abs_coordGap_sub_le (y z : Fin 4 → ℝ) : |coordGap y - coordGap z| ≤ 2 * ‖y - z‖ := by
  have key : ∀ y z : Fin 4 → ℝ, coordGap z - 2 * ‖y - z‖ ≤ coordGap y := fun y z => by
    obtain ⟨a, ha, -⟩ := exists_coordGap z
    refine le_coordGap_iff.2 ⟨a, fun c hc => ?_⟩
    have h1 := abs_le.1 (norm_le_pi_norm (y - z) a)
    have h2 := abs_le.1 (norm_le_pi_norm (y - z) c)
    simp only [Pi.sub_apply] at h1 h2
    linarith [ha c hc]
  have h := key z y
  rw [norm_sub_rev] at h
  exact abs_le.2 ⟨by linarith [key y z], by linarith⟩

/-- The largest coordinate is Lipschitz. -/
theorem abs_topCoord_sub_le (y z : Fin 4 → ℝ) : |topCoord y - topCoord z| ≤ ‖y - z‖ := by
  have key : ∀ y z : Fin 4 → ℝ, topCoord y ≤ topCoord z + ‖y - z‖ := fun y z =>
    Finset.sup'_le _ _ fun c _ => by
      have h1 := abs_le.1 (norm_le_pi_norm (y - z) c)
      simp only [Pi.sub_apply] at h1
      linarith [le_topCoord z c]
  have h := key z y
  rw [norm_sub_rev] at h
  exact abs_le.2 ⟨by linarith, by linarith [key y z]⟩

/-- The step is injective. -/
theorem injective_gapShear : Injective gapShear := by
  intro y z h
  have hb : ∀ c, |y c - z c| ≤ ‖y - z‖ := fun c => norm_le_pi_norm (y - z) c
  have hu : ∀ c, |min (coordGap y) (y c) - min (coordGap z) (z c)| ≤ 2 * ‖y - z‖ := fun c =>
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_coordGap_sub_le y z)
      ((hb c).trans (by linarith [norm_nonneg (y - z)])))
  have hflow : ∀ c, |gapFlow y c - gapFlow z c| ≤ 18 * ‖y - z‖ := fun c => by
    have hU : |∑ d, min (coordGap y) (y d) - ∑ d, min (coordGap z) (z d)| ≤ 8 * ‖y - z‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hu d).trans ?_)
      simp
      linarith
    have hw : |4 * max 0 (y c - topCoord y + coordGap y) -
        4 * max 0 (z c - topCoord z + coordGap z)| ≤ 16 * ‖y - z‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine le_trans (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans
        (max_le (b := y c - topCoord y + coordGap y - (z c - topCoord z + coordGap z) |> abs)
          (c := 4 * ‖y - z‖) (by simp) ?_)) (by norm_num)) (by linarith [norm_nonneg (y - z)])
      have h1 := abs_le.1 (hb c)
      have h2 := abs_le.1 (abs_coordGap_sub_le y z)
      have h3 := abs_le.1 (abs_topCoord_sub_le y z)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [gapFlow, gapFlow, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith [hu c, (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (hU.trans (by linarith [norm_nonneg (y - z)] : (8 : ℝ) * ‖y - z‖ ≤ 16 * ‖y - z‖)) hw)]
  have key : ‖y - z‖ ≤ 18 / 32 * ‖y - z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
    have hc := congrFun h c
    rw [gapShear, gapShear] at hc
    rw [Pi.sub_apply, Real.norm_eq_abs,
      show y c - z c = 1 / 32 * (gapFlow z c - gapFlow y c) by linarith, abs_mul, abs_sub_comm,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
    linarith [hflow c]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))

/-- The least upper bound of finitely many piecewise affine functions is one. -/
theorem isPiecewiseAffineOn_sup' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {t : Finset ι} (ht : t.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, IsPiecewiseAffineOn (f i) s) :
    IsPiecewiseAffineOn (fun x => t.sup' ht fun i => f i x) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    exact ((hf a (Finset.mem_cons_self a t)).max (ih fun i hi =>
      hf i (Finset.mem_cons_of_mem hi))).congr fun x _ => Finset.sup'_cons ht _

/-- The greatest lower bound of finitely many piecewise affine functions is one. -/
theorem isPiecewiseAffineOn_inf' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {t : Finset ι} (ht : t.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, IsPiecewiseAffineOn (f i) s) :
    IsPiecewiseAffineOn (fun x => t.inf' ht fun i => f i x) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    exact ((hf a (Finset.mem_cons_self a t)).min (ih fun i hi =>
      hf i (Finset.mem_cons_of_mem hi))).congr fun x _ => Finset.inf'_cons ht _

/-- The step is piecewise affine. -/
theorem isPiecewiseAffineOn_gapShear (s : Set (Fin 4 → ℝ)) :
    IsPiecewiseAffineOn gapShear s := by
  have hc : ∀ c, IsPiecewiseAffineOn (fun y : Fin 4 → ℝ => y c) s := fun c =>
    GluingSpines.isPiecewiseAffineOn_apply c s
  have hg : IsPiecewiseAffineOn coordGap s :=
    isPiecewiseAffineOn_sup' _ fun a _ => isPiecewiseAffineOn_inf' _ fun c _ =>
      Ends.isPiecewiseAffineOn_sub (hc a) (hc c)
  have ht : IsPiecewiseAffineOn topCoord s := isPiecewiseAffineOn_sup' _ fun c _ => hc c
  refine isPiecewiseAffineOn_pi fun c => ?_
  exact Ends.isPiecewiseAffineOn_add (hc c) (Ends.isPiecewiseAffineOn_const_mul _
    (Ends.isPiecewiseAffineOn_sub (hg.min (hc c))
      ((GluingSpines.isPiecewiseAffineOn_sum _ fun d _ => hg.min (hc d)).min
        (Ends.isPiecewiseAffineOn_const_mul _ ((Ends.isPiecewiseAffineOn_const 0 s).max
          (Ends.isPiecewiseAffineOn_add (Ends.isPiecewiseAffineOn_sub (hc c) ht) hg))))))

variable {τ : Type} (G : TetrahedralGluing τ)

/-- The step, as a map of a tetrahedron. -/
def shearPoint (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨p.1, gapShear p.2, (gapShear_mem p.2.2).1⟩

/-- Glued points stay glued. -/
theorem glued_shearPoint {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) :
    G.Glued (shearPoint p) (shearPoint q) := by
  obtain ⟨a, ha, hq, hc⟩ := h
  refine ⟨a, ((gapShear_mem p.2.2).2 a).2 ha, hq, fun c => ?_⟩
  change gapShear q.2 (G.vertexMap (p.1, a) c) = gapShear p.2 c
  have hpq : (p.2 : Fin 4 → ℝ) = (q.2 : Fin 4 → ℝ) ∘ G.vertexMap (p.1, a) :=
    funext fun c => (hc c).symm
  rw [hpq, gapShear_comp]
  rfl

/-- The step on the glued space. -/
def spaceShear : G.space → G.space :=
  Quot.map shearPoint fun _ _ h => G.glued_shearPoint h

/-- It is continuous. -/
theorem continuous_spaceShear : Continuous G.spaceShear :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t)).comp
      (((isPiecewiseAffineOn_gapShear univ).1.comp_continuous continuous_subtype_val
        fun _ => trivial).subtype_mk _)))

/-- Points glued after a step were glued before. -/
theorem injective_spaceShear : Injective G.spaceShear := by
  rintro ⟨p⟩ ⟨q⟩ h
  let S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
    {r | ∃ r₀, shearPoint r₀ = r ∧ Quot.mk G.Glued r₀ = Quot.mk G.Glued p}
  have hS : ∀ r ∈ S, ∀ s, G.Glued r s → s ∈ S := by
    rintro r ⟨⟨t, y⟩, rfl, hr⟩ ⟨t', z⟩ ⟨a, ha, hq, hc⟩
    obtain rfl : (G.partner (t, a)).1 = t' := hq
    let e := G.vertexMap (t, a)
    have hy : (y : Fin 4 → ℝ) ∘ e.symm ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun c => y.2.1 _, (Equiv.sum_comp e.symm (y : Fin 4 → ℝ)).trans y.2.2⟩
    refine ⟨⟨(G.partner (t, a)).1, _, hy⟩, ?_, ?_⟩
    · refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun c => ?_)))
      show gapShear ((y : Fin 4 → ℝ) ∘ e.symm) c = (z : Fin 4 → ℝ) c
      rw [gapShear_comp, comp_apply]
      have hz : (z : Fin 4 → ℝ) (e (e.symm c)) = gapShear y (e.symm c) := hc (e.symm c)
      rw [e.apply_symm_apply] at hz
      exact hz.symm
    · refine (Quot.sound ⟨a, ((gapShear_mem y.2).2 a).1 ha, rfl, fun c => ?_⟩).symm.trans hr
      show (y : Fin 4 → ℝ) (e.symm (e c)) = (y : Fin 4 → ℝ) c
      rw [e.symm_apply_apply]
  obtain ⟨r, hr, hrp⟩ := G.mem_of_mk_eq (S := S) hS ⟨p, rfl, rfl⟩ h
  obtain ⟨t, y⟩ := r
  obtain ⟨t', y'⟩ := q
  obtain rfl : t = t' := congrArg Sigma.fst hr
  obtain rfl : y = y' := Subtype.ext (injective_gapShear
    (congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.1 hr).2)))
  exact hrp.symm

/-- The excess goes down on the glued space. -/
theorem spaceGap_spaceShear_le (x : G.space) :
    G.spaceGap (G.spaceShear x) ≤
      G.spaceGap x - min (G.spaceGap x) ((1 - G.spaceGap x) / 4) / 32 := by
  induction x using Quot.ind with
  | mk p => exact coordGap_gapShear_le p.2.2

/-- Corners and butterflies are fixed. -/
theorem spaceShear_eq_self {x : G.space} (h : G.spaceGap x = 0 ∨ G.spaceGap x = 1) :
    G.spaceShear x = x := by
  induction x using Quot.ind with
  | mk p => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Subtype.ext (gapShear_eq_self p.2.2 h))))

/-- The step in a tetrahedron. -/
theorem spaceShear_iterate_pointIn (t : τ) {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    ∀ n : ℕ, gapShear^[n] y ∈ stdSimplex ℝ (Fin 4) ∧
      G.spaceShear^[n] (G.pointIn t y) = G.pointIn t (gapShear^[n] y)
  | 0 => ⟨hy, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := spaceShear_iterate_pointIn t hy n
    rw [iterate_succ_apply', iterate_succ_apply', h2]
    refine ⟨(gapShear_mem h1).1, ?_⟩
    rw [G.pointIn_of_mem t h1, G.pointIn_of_mem t (gapShear_mem h1).1]
    rfl

/-- The iterates are piecewise affine in each tetrahedron. -/
theorem isPiecewiseAffineOn_iterate_gapShear : ∀ n : ℕ,
    IsPiecewiseAffineOn gapShear^[n] (stdSimplex ℝ (Fin 4))
  | 0 => isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin 4 → ℝ)) _
  | n + 1 => by
    rw [iterate_succ']
    exact (isPiecewiseAffineOn_gapShear univ).comp (isPiecewiseAffineOn_iterate_gapShear n)
      fun _ _ => trivial

/-- The glued space without the vertices. -/
abbrev offVertices : Set G.space := (range fun v : τ × Fin 4 => G.vertex v.1 v.2)ᶜ

/-- Off the vertices the excess is less than one. -/
theorem spaceGap_lt_one (x : G.offVertices) : G.spaceGap x.1 < 1 := by
  obtain ⟨x, hx⟩ := x
  have h1 : G.spaceGap x ≠ 1 := fun h => hx ((G.spaceGap_eq_one_iff x).1 h)
  induction x using Quot.ind with
  | mk p => exact (coordGap_le_one p.2).lt_of_ne h1

/-- **The squeeze.**  When the glued space less its vertices is a three-manifold, the iterates of
the step are homeomorphisms of it and carry compact sets into any neighbourhood of the spine. -/
theorem exists_squeeze [Finite τ] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G.offVertices]
    {C : Set G.offVertices} (hC : IsCompact C) {U : Set G.offVertices} (hU : IsOpen U)
    (hsU : Subtype.val ⁻¹' G.spineSet ⊆ U) :
    ∃ (n : ℕ) (Φ : G.offVertices ≃ₜ G.offVertices),
      (∀ x, (Φ x : G.space) = G.spaceShear^[n] x) ∧ ∀ x ∈ C, Φ x ∈ U := by
  have := G.t2Space_space
  have := G.compactSpace_space
  have hmaps : MapsTo G.spaceShear G.offVertices G.offVertices := fun x hx hv => by
    have h1 := (G.spaceGap_eq_one_iff _).2 hv
    have h2 := G.spaceGap_lt_one ⟨x, hx⟩
    have h3 := G.spaceGap_spaceShear_le x
    linarith [le_min (show 0 ≤ G.spaceGap x from by
      induction x using Quot.ind with | mk p => exact coordGap_nonneg _)
      (show (0 : ℝ) ≤ (1 - G.spaceGap x) / 4 by linarith)]
  let f : G.offVertices → G.offVertices := hmaps.restrict
  have hfc : Continuous f := (G.continuous_spaceShear.comp continuous_subtype_val).subtype_mk _
  have hfi : Injective f := (hmaps.restrict_inj).2 G.injective_spaceShear.injOn
  have hint : ∀ x : G.offVertices, x ∈ manifoldInterior 3 G.offVertices := fun x => by
    rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial
  have hfo : IsOpenMap f := isOpenMap_of_injective_interior (n := 3) hint hint hfc hfi
  have hclosed : range f = Subtype.val ⁻¹' range G.spaceShear := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, fun hv => y.2 ?_⟩, Subtype.ext hx⟩
      rw [G.spaceShear_eq_self (.inr ((G.spaceGap_eq_one_iff x).2 hv))] at hx
      exact hx ▸ hv
  have hrange : IsClopen (range f) :=
    ⟨hclosed ▸ (isCompact_range G.continuous_spaceShear).isClosed.preimage continuous_subtype_val,
      hfo.isOpen_range⟩
  have hfs : Surjective f := by
    intro x
    obtain ⟨⟨t, y⟩, hy⟩ := Quot.mk_surjective x.1
    let S : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ {z | ∀ c, z c < 1}
    have hS : Convex ℝ S := (convex_stdSimplex ℝ (Fin 4)).inter fun z hz w hw a b ha hb hab c => by
      have h1 : a * z c + b * w c < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha'
        · nlinarith [hw c]
        · nlinarith [hz c, hw c]
      simpa [hab] using h1
    have hmem : ∀ z : S, Quot.mk G.Glued ⟨t, z.1, z.2.1⟩ ∈ G.offVertices := fun z hv => by
      obtain ⟨c, hc⟩ := (coordGap_eq_one_iff _).1 ((G.spaceGap_eq_one_iff _).2 hv)
      have := z.2.2 c
      rw [show (z.1 : Fin 4 → ℝ) c = 1 by rw [show z.1 = _ from hc]; simp] at this
      linarith
    let j : S → G.offVertices := fun z => ⟨_, hmem z⟩
    have hj : Continuous j := (continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_subtype_val.subtype_mk fun z => z.2.1))).subtype_mk _
    let m : S := ⟨fun _ => 1 / 4, ⟨⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩⟩
    have hm : j m ∈ range f := ⟨j m, Subtype.ext (G.spaceShear_eq_self (x := (j m).1) (.inl
      ((coordGap_eq_zero_iff (y := m.1)).2 ⟨0, 1, by decide, rfl, fun _ => le_rfl⟩)))⟩
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
    have hyS : (y : Fin 4 → ℝ) ∈ S := ⟨y.2, fun c => (stdSimplex.le_one y c).lt_of_ne fun hc => by
      refine x.2 ((G.spaceGap_eq_one_iff x.1).1 ?_)
      rw [← hy]
      refine (coordGap_eq_one_iff y).2 ⟨c, funext fun d => ?_⟩
      rcases eq_or_ne d c with rfl | hd
      · rw [hc, Pi.single_eq_same]
      · have hpair := Finset.sum_le_univ_sum_of_nonneg y.2.1 (s := {d, c})
        rw [Finset.sum_pair hd, y.2.2] at hpair
        rw [Pi.single_eq_of_ne hd]
        change y.1 d + y.1 c ≤ 1 at hpair
        change y.1 c = 1 at hc
        change y.1 d = 0
        exact le_antisymm (by linarith) (y.2.1 d)⟩
    have := ((hrange.preimage hj).eq_univ ⟨m, hm⟩).superset (mem_univ ⟨_, hyS⟩)
    rwa [mem_preimage, show j ⟨_, hyS⟩ = x from Subtype.ext hy] at this
  let Φ₁ : G.offVertices ≃ₜ G.offVertices :=
    (Equiv.ofBijective f ⟨hfi, hfs⟩).toHomeomorphOfContinuousOpen hfc hfo
  have hΦ : ∀ n : ℕ, ∃ Φ : G.offVertices ≃ₜ G.offVertices,
      ∀ x, (Φ x : G.space) = G.spaceShear^[n] x := fun n => by
    induction n with
    | zero => exact ⟨Homeomorph.refl _, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      refine ⟨Φ.trans Φ₁, fun x => ?_⟩
      rw [iterate_succ_apply', ← hΦ]
      rfl
  obtain ⟨a, ha, haU⟩ := G.spineEnd.exists_level_subset hU (G.core_spineEnd ▸ hsU)
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, Homeomorph.refl _, fun _ => rfl, by simp⟩
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hne
    (G.continuous_spaceGap.comp continuous_subtype_val).continuousOn
  set g₀ := G.spaceGap z.1
  have hg₀ : g₀ < 1 := G.spaceGap_lt_one z
  have hnn : ∀ x : G.space, 0 ≤ G.spaceGap x := fun x => by
    induction x using Quot.ind with | mk p => exact coordGap_nonneg _
  set δ := (1 - g₀) / 128
  have hδ : 0 < δ ∧ δ < 1 := ⟨by simp only [δ]; linarith, by
    simp only [δ]; linarith [hnn z.1]⟩
  have hstep : ∀ (x : G.space), G.spaceGap x ≤ g₀ → ∀ n : ℕ,
      G.spaceGap (G.spaceShear^[n] x) ≤ g₀ * (1 - δ) ^ n := fun x hx n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ, ← mul_assoc]
      set g := G.spaceGap (G.spaceShear^[n] x)
      have hg : g ≤ g₀ := ih.trans (mul_le_of_le_one_right (hnn z.1)
        (pow_le_one₀ (by linarith [hδ.2]) (by linarith [hδ.1])))
      have h0 := hnn (G.spaceShear^[n] x)
      have hm : g * ((1 - g₀) / 4) ≤ min g ((1 - g) / 4) :=
        le_min (mul_le_of_le_one_right h0 (by linarith [hnn z.1]))
          ((mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith))
      refine (G.spaceGap_spaceShear_le _).trans ?_
      calc g - min g ((1 - g) / 4) / 32 ≤ g * (1 - δ) := by simp only [δ]; linarith
        _ ≤ g₀ * (1 - δ) ^ n * (1 - δ) := mul_le_mul_of_nonneg_right ih (by linarith [hδ.2])
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 - a by linarith [ha.2])
    (show 1 - δ < 1 by linarith [hδ.1])
  obtain ⟨Φ, hΦn⟩ := hΦ n
  refine ⟨n, Φ, hΦn, fun x hx => haU ?_⟩
  show a < 1 - G.spaceGap (Φ x).1
  rw [hΦn]
  linarith [hstep x.1 (hmax hx) n, mul_le_of_le_one_left (pow_nonneg (by linarith [hδ.2] :
    (0 : ℝ) ≤ 1 - δ) n) hg₀.le]

end TetrahedralGluing
