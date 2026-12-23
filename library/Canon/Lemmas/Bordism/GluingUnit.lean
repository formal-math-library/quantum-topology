/-
Unit laws for the gluing of bordisms, in abstract form.
-/
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Unit laws for gluing, in abstract form

A bordism `C` from `N` to itself acts as a unit for gluing as soon as it has a chart onto a
bottom part `{t ≤ a} × N` of the collar domain `[0, ∞) × N` which turns one of its collars upside
down and restores the other.  Given such a chart `g`, every bordism `W` into `N` is itself a
gluing of `W` and `C`: squeeze `W` into itself along its out-collar and put `C` into the room so
made, through `g` followed by the out-collar of `W`.  The same holds on the other side.  The
cylinder has such charts.

## Main results

* `BordismB.exists_isGluing_of_chart_right`: `W` is a gluing of `W` and `C`.
* `BordismB.exists_isGluing_of_chart_left`: `W` is a gluing of `C` and `W`.
* `BordismB.IsGluing.equiv_of_chart_right`, `BordismB.IsGluing.equiv_of_chart_left`: hence every
  gluing of `W` with `C` on either side is equivalent to `W`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

open Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Right unit law for gluing, in abstract form.  Let `C` be a bordism from `N` to itself with a
map `g` onto the part `{t ≤ a} × N` of `[0, ∞) × N` which is an orientation-reversing
diffeomorphism away from the incoming boundary of `C`, turns the in-collar of `C` upside down
(`g (C.inCollar (s, y)) = (a - s, y)` for small `s`) and restores the out-collar
(`g (C.outCollar p) = p` near the boundary).  Then every bordism `W` into `N` is a gluing of
itself with `C`: squeeze `W` into itself along its out-collar, and put `C` into the room so made,
through `g` followed by the out-collar of `W`. -/
theorem exists_isGluing_of_chart_right (W : BordismB M N) (C : BordismB N N)
    (g : C.carrier → EuclideanHalfSpace 1 × N.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N.carrier), 0 ≤ s → s < ε →
      g (C.inCollar (halfLineMk s, y)) = (halfLineMk (a - s), y))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      g (C.outCollar p) = p) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : C.carrier → W.carrier), IsGluing W C W j₁ j₂ := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id ha
  have hΦ : Φ 0 = a := by rw [hΦ0 0 zero_le_one]; ring
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ.symm ▸ ha.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have hc := W.isLocalDiffeomorph_outCollar
  have hinj := W.injective_outCollar
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  obtain ⟨ε₂, hε₂, hout⟩ := hout
  have h5 : ∀ y, g (C.inCollar (halfLineMk 0, y)) = (halfLineMk a, y) := fun y => by
    rw [hin 0 y le_rfl hε₁, sub_zero]
  have hor : ∀ w, w ∉ C.inCollar '' {p | p.1.1 0 = 0} →
      (-C.orientation).PreservesAt (BordismB.halfLine.prod N.orientation) g w := fun w hw =>
    Orientation.preservesAt_of_collar_chart ha C.isLocalDiffeomorph_outCollar
      C.reverses_outCollar hg hginj hrange
      (fun w' hw' => hloc w' (notMem_image_zero_of_halfLineCoord_lt ha h5 hw')) ⟨ε₂, hε₂, hout⟩
      (halfLineCoord_lt_of_notMem_image_zero ha hginj hrange h5 hw)
  refine ⟨collarTwist W.outCollar Φ, W.outCollar ∘ g,
    IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff hnn hΦR).continuous
  · exact hc.contMDiff.continuous.comp hg
  · exact injective_collarTwist hinj hnn hmono.injective.injOn
  · exact hinj.comp hginj
  · exact range_collarTwist_union_range_comp hinj Φ hmono ha hΦ hrange
  · intro w₁ w₂
    rw [Function.comp_apply, collarTwist_eq_comp_iff hinj Φ hmono ha hΦ hrange]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨y, h1, hginj (h2.trans (h5 y).symm)⟩
    · rintro ⟨y, h1, rfl⟩
      exact ⟨y, h1, h5 y⟩
  · intro w hw
    exact isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · intro w hw
    exact W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · intro w hw
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (hloc w hw) (hc (g w))
  · intro w hw
    exact Orientation.preservesAt_neg_neg_iff.1 ((W.reverses_outCollar (g w)).comp (hor w hw)
      ((hc (g w)).mdifferentiableAt (by simp)) ((hloc w hw).mdifferentiableAt (by simp)))
  · intro y
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (W.outCollar ∘ fun p : ℝ × N.carrier => (halfLineMk (a - p.1), p.2)) (0, y) :=
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
        (isLocalDiffeomorphAt_prod_halfLineMk_sub (p := ((0 : ℝ), y)) ha) (hc _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    have hev : ∀ᶠ p : ℝ × N.carrier in 𝓝 ((0 : ℝ), y), -1 < p.1 ∧ p.1 < ε₁ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by norm_num) hε₁)
    filter_upwards [hev] with p hp
    change W.outCollar (halfLineMk (a - p.1), p.2) = bicollar W C _ _ p
    unfold bicollar
    split_ifs with hle
    · rw [collarTwist_apply hinj, halfLineMap_mk Φ (by linarith), hΦ0 _ (by linarith)]
      congr 3
      ring
    · rw [Function.comp_apply, hin p.1 p.2 (not_le.1 hle).le hp.2]
  · exact ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) Φ⟩
  · exact ⟨ε₂, hε₂, fun p hp => congrArg W.outCollar (hout p hp)⟩

/-- Left unit law for gluing, in abstract form, with the maps.  With `g` and `Φ` as below, `W` is
a gluing of `C` with itself by `W.inCollar ∘ g` and the squeeze of `W` along its in-collar by
`Φ`. -/
theorem isGluing_of_chart_left (W : BordismB M N) (C : BordismB M M)
    (g : C.carrier → EuclideanHalfSpace 1 × M.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < ε →
      g (C.outCollar (halfLineMk s, x)) = (halfLineMk (a - s), x))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (C.inCollar p) = p)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + a)
    (hΦR : ∀ t, a + 2 ≤ t → Φ t = t) :
    IsGluing C W W (W.inCollar ∘ g) (collarTwist W.inCollar Φ) := by
  have hΦ : Φ 0 = a := by rw [hΦ0 0 zero_le_one]; ring
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ.symm ▸ ha.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have hc := W.isLocalDiffeomorph_inCollar
  have hinj := W.injective_inCollar
  obtain ⟨ε₁, hε₁, hout⟩ := hout
  obtain ⟨ε₂, hε₂, hin⟩ := hin
  have h5 : ∀ x, g (C.outCollar (halfLineMk 0, x)) = (halfLineMk a, x) := fun x => by
    rw [hout 0 x le_rfl hε₁, sub_zero]
  have hor : ∀ w, w ∉ C.outCollar '' {p | p.1.1 0 = 0} →
      C.orientation.PreservesAt (BordismB.halfLine.prod M.orientation) g w := fun w hw =>
    Orientation.preservesAt_of_collar_chart ha C.isLocalDiffeomorph_inCollar
      C.preserves_inCollar hg hginj hrange
      (fun w' hw' => hloc w' (notMem_image_zero_of_halfLineCoord_lt ha h5 hw')) ⟨ε₂, hε₂, hin⟩
      (halfLineCoord_lt_of_notMem_image_zero ha hginj hrange h5 hw)
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hc.contMDiff.continuous.comp hg
  · exact (contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff hnn hΦR).continuous
  · exact hinj.comp hginj
  · exact injective_collarTwist hinj hnn hmono.injective.injOn
  · rw [union_comm]
    exact range_collarTwist_union_range_comp hinj Φ hmono ha hΦ hrange
  · intro w₁ w₂
    rw [Function.comp_apply, eq_comm, collarTwist_eq_comp_iff hinj Φ hmono ha hΦ hrange]
    constructor
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, hginj (h2.trans (h5 x).symm), h1⟩
    · rintro ⟨x, rfl, h1⟩
      exact ⟨x, h1, h5 x⟩
  · intro w hw
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (hloc w hw) (hc (g w))
  · intro w hw
    exact (W.preserves_inCollar (g w)).comp (hor w hw)
      ((hc (g w)).mdifferentiableAt (by simp)) ((hloc w hw).mdifferentiableAt (by simp))
  · intro w hw
    exact isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · intro w hw
    exact W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · intro x
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (W.inCollar ∘ fun p : ℝ × M.carrier => (halfLineMk (a + p.1), p.2)) (0, x) :=
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
        (isLocalDiffeomorphAt_prod_halfLineMk_add (p := ((0 : ℝ), x)) (by simpa using ha)) (hc _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    have hev : ∀ᶠ p : ℝ × M.carrier in 𝓝 ((0 : ℝ), x), -ε₁ < p.1 ∧ p.1 < 1 :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) one_pos)
    filter_upwards [hev] with p hp
    change W.inCollar (halfLineMk (a + p.1), p.2) = bicollar C W _ _ p
    unfold bicollar
    split_ifs with hle
    · rw [Function.comp_apply, hout (-p.1) p.2 (by linarith) (by linarith)]
      congr 3
      ring
    · rw [collarTwist_apply hinj, halfLineMap_mk Φ (not_le.1 hle).le, hΦ0 _ hp.2.le]
      congr 3
      ring
  · exact ⟨ε₂, hε₂, fun p hp => congrArg W.inCollar (hin p hp)⟩
  · exact ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_right.1 W.disjoint_range ⟨p, rfl⟩ h) Φ⟩

/-- Left unit law for gluing, in abstract form.  Let `C` be a bordism from `M` to itself with a
map `g` onto the part `{t ≤ a} × M` of `[0, ∞) × M` which is an orientation-preserving
diffeomorphism away from the outgoing boundary of `C`, turns the out-collar of `C` upside down
(`g (C.outCollar (s, x)) = (a - s, x)` for small `s`) and restores the in-collar
(`g (C.inCollar p) = p` near the boundary).  Then every bordism `W` out of `M` is a gluing of `C`
with itself: squeeze `W` into itself along its in-collar, and put `C` into the room so made,
through `g` followed by the in-collar of `W`. -/
theorem exists_isGluing_of_chart_left (W : BordismB M N) (C : BordismB M M)
    (g : C.carrier → EuclideanHalfSpace 1 × M.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < ε →
      g (C.outCollar (halfLineMk s, x)) = (halfLineMk (a - s), x))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (C.inCollar p) = p) :
    ∃ (j₁ : C.carrier → W.carrier) (j₂ : W.carrier → W.carrier), IsGluing C W W j₁ j₂ := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id ha
  exact ⟨_, _, isGluing_of_chart_left W C g ha hg hginj hrange hloc hout hin Φ hmono hΦ0 hΦR⟩

/-- If a bordism `C` from `N` to itself has a chart `g` as in `BordismB.exists_isGluing_of_chart_right`,
then every gluing of a bordism `W` with `C` is equivalent to `W`. -/
theorem IsGluing.equiv_of_chart_right {W : BordismB M N} {C : BordismB N N} {X : BordismB M N}
    {j₁ : W.carrier → X.carrier} {j₂ : C.carrier → X.carrier} (h : IsGluing W C X j₁ j₂)
    (g : C.carrier → EuclideanHalfSpace 1 × N.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N.carrier), 0 ≤ s → s < ε →
      g (C.inCollar (halfLineMk s, y)) = (halfLineMk (a - s), y))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      g (C.outCollar p) = p) : X.Equiv W := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_of_chart_right W C g ha hg hginj hrange hloc hin hout
  exact h.equiv hk

/-- If a bordism `C` from `M` to itself has a chart `g` as in `BordismB.exists_isGluing_of_chart_left`,
then every gluing of `C` with a bordism `W` is equivalent to `W`. -/
theorem IsGluing.equiv_of_chart_left {W : BordismB M N} {C : BordismB M M} {X : BordismB M N}
    {j₁ : C.carrier → X.carrier} {j₂ : W.carrier → X.carrier} (h : IsGluing C W X j₁ j₂)
    (g : C.carrier → EuclideanHalfSpace 1 × M.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < ε →
      g (C.outCollar (halfLineMk s, x)) = (halfLineMk (a - s), x))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (C.inCollar p) = p) : X.Equiv W := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_of_chart_left W C g ha hg hginj hrange hloc hout hin
  exact h.equiv hk

end BordismB
