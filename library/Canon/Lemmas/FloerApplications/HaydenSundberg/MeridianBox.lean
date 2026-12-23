/-
A rectangle loop in a box that a component crosses once is a meridian of the component.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleLoops
import Canon.Lemmas.Knot.LinkFilling

/-!
# Meridians in boxes

Let a box meet some components of a link in a single arc of one of them along which `y` runs once
from one of the faces of constant `y` to the other, off the other faces.  The loop round
the box at any height lies in their complement, and a homomorphism that kills it kills the meridian
of the component.

## Main results

* `FarFloer.HaydenSundberg.rectBoundary_subset_complementOf`.
* `FarFloer.HaydenSundberg.killsLoop_meridianOf_of_box`.
-/

open Set Filter
open scoped Manifold Topology unitInterval

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Knot.Link (𝓡 3) E3 n} {J : Finset (Fin n)} {i : Fin n}
  {x₀ x₁ y₀ y₁ z₀ z₁ a b : ℝ} (hbij : BijOn (fun t => L i t 1) (Icc a b) (Icc y₀ y₁))
  (hin : ∀ t ∈ Icc a b, L i t 0 ∈ Ioo x₀ x₁ ∧ L i t 2 ∈ Ioo z₀ z₁)
  (honly : ∀ j ∈ J, ∀ t, L j t 0 ∈ Icc x₀ x₁ → L j t 1 ∈ Icc y₀ y₁ → L j t 2 ∈ Icc z₀ z₁ →
    ∃ s ∈ Icc a b, L j t = L i s)

include honly in
/-- The sides of the box miss the link, also with the bounds moved inside the box as long as the
arc stays strictly between them. -/
theorem rectBoundary_subset_complementOf {y l r d u : ℝ} (hy : y ∈ Icc y₀ y₁)
    (hl : l ∈ Icc x₀ x₁) (hr : r ∈ Icc x₀ x₁) (hd : d ∈ Icc z₀ z₁) (hu : u ∈ Icc z₀ z₁)
    (harc : ∀ s ∈ Icc a b, L i s 1 = y → L i s 0 ∈ Ioo l r ∧ L i s 2 ∈ Ioo d u) :
    rectBoundary l r y d u ⊆ (L.complementOf J : Set E3) := by
  rintro p ⟨h₁, h₀, h₂, hside⟩
  rw [SetLike.mem_coe, Knot.Link.mem_complementOf]
  intro j hj t hjt
  obtain ⟨s, hs, he⟩ := honly j hj t (hjt ▸ uIcc_subset_Icc hl hr h₀) (hjt ▸ h₁ ▸ hy)
    (hjt ▸ uIcc_subset_Icc hd hu h₂)
  have hp : L i s = p := he.symm.trans hjt
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := harc s hs (by rw [hp, h₁])
  rw [hp] at a₁ a₂ b₁ b₂
  rcases hside with h | h | h | h <;> linarith

include hbij in
/-- The arc as the graph of a continuous function of the height. -/
theorem exists_arcGraph (hLc : Continuous (L i)) (hy₀₁ : y₀ ≤ y₁) :
    ∃ arc : ℝ → E3, Continuous arc ∧ (∀ v ∈ Icc y₀ y₁, arc v 1 = v) ∧
      (∀ t ∈ Icc a b, arc (L i t 1) = L i t) ∧ ∀ v, ∃ t, L i t = arc v := by
  have hm : ∀ t ∈ Icc a b, L i t 1 ∈ Icc y₀ y₁ := hbij.mapsTo
  let g : Icc a b → Icc y₀ y₁ := fun t => ⟨L i t 1, hm t t.2⟩
  have hgc : Continuous g := by fun_prop
  have hgb : Function.Bijective g := hbij.bijective
  let e : Icc a b ≃ₜ Icc y₀ y₁ :=
    hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
  let arc : ℝ → E3 := fun v => L i (e.symm (projIcc y₀ y₁ hy₀₁ v))
  have harc : Continuous arc := hLc.comp
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc))
  have harc₁ : ∀ v ∈ Icc y₀ y₁, arc v 1 = v := fun v hv => by
    have : ((e (e.symm (projIcc y₀ y₁ hy₀₁ v)) : Icc y₀ y₁) : ℝ) = v := by
      rw [e.apply_symm_apply, projIcc_of_mem _ hv]
    exact this
  have harc₂ : ∀ t ∈ Icc a b, arc (L i t 1) = L i t := fun t ht => by
    have : e.symm (projIcc y₀ y₁ hy₀₁ (L i t 1)) = ⟨t, ht⟩ := by
      rw [e.symm_apply_eq, projIcc_of_mem _ (hm t ht)]
      rfl
    show L i (e.symm (projIcc y₀ y₁ hy₀₁ (L i t 1)) : Icc a b) = L i t
    rw [this]
  exact ⟨arc, harc, harc₁, harc₂, fun v => ⟨_, rfl⟩⟩

/-- A closed curve round the centre of a square in its plane, inside it, moves out to the boundary
of the square run along by a self-map of the circle. -/
theorem exists_homotopic_square {X : Set E3} {P : E3} {δ : ℝ}
    (hX : ∀ p : E3, |p 0 - P 0| ≤ δ → p 1 = P 1 → |p 2 - P 2| ≤ δ →
      (p 0 ≠ P 0 ∨ p 2 ≠ P 2) → p ∈ X)
    (hsq : rectBoundary (P 0 - δ) (P 0 + δ) (P 1) (P 2 - δ) (P 2 + δ) ⊆ X)
    {w₀ w₂ : Circle → ℝ} (hw₀c : Continuous w₀) (hw₂c : Continuous w₂)
    (hw : ∀ z, w₀ z ≠ 0 ∨ w₂ z ≠ 0) (hle : ∀ z, max |w₀ z| |w₂ z| ≤ δ)
    (γ : C(Circle, X)) (hγ : ∀ z, (γ z : E3) = !₂[P 0 + w₀ z, P 1, P 2 + w₂ z]) :
    ∃ f : C(Circle, Circle), γ.Homotopic ((rectLoopIn hsq).comp f) := by
  let μ : Circle → ℝ := fun z => max |w₀ z| |w₂ z|
  have hμ : ∀ z, 0 < μ z := fun z => (hw z).elim (fun h => lt_max_of_lt_left (abs_pos.2 h))
    fun h => lt_max_of_lt_right (abs_pos.2 h)
  let R : I × Circle → ℝ := fun q => (1 - (q.1 : ℝ)) + q.1 * (δ / μ q.2)
  have hμc : Continuous fun q : I × Circle => μ q.2 :=
    (hw₀c.comp continuous_snd).abs.max (hw₂c.comp continuous_snd).abs
  have hs : Continuous fun q : I × Circle => (q.1 : ℝ) := by fun_prop
  have hRc : Continuous R :=
    (continuous_const.sub hs).add (hs.mul (continuous_const.div hμc fun q => (hμ q.2).ne'))
  have hRpos : ∀ q : I × Circle, 0 < R q ∧ R q * μ q.2 ≤ δ := fun q => by
    have hd : δ / μ q.2 * μ q.2 = δ := div_mul_cancel₀ _ (hμ q.2).ne'
    constructor
    · rcases q.1.2.1.eq_or_lt with h | h
      · simp [R, ← h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2)
          (mul_pos h (div_pos ((hμ q.2).trans_le (hle q.2)) (hμ q.2)))
    · calc R q * μ q.2 = (1 - (q.1 : ℝ)) * μ q.2 + q.1 * (δ / μ q.2 * μ q.2) := by
            simp only [R]; ring
        _ ≤ (1 - (q.1 : ℝ)) * δ + q.1 * δ := by
          rw [hd]
          gcongr
          · exact sub_nonneg.2 q.1.2.2
          · exact hle q.2
        _ = δ := by ring
  let Q : I × Circle → E3 := fun q => !₂[P 0 + R q * w₀ q.2, P 1, P 2 + R q * w₂ q.2]
  have hQc : Continuous Q := by
    have h₀ : Continuous fun q : I × Circle => w₀ q.2 := hw₀c.comp continuous_snd
    have h₂ : Continuous fun q : I × Circle => w₂ q.2 := hw₂c.comp continuous_snd
    fun_prop
  have hQX : ∀ q, Q q ∈ X := fun q => by
    obtain ⟨hpos, hle'⟩ := hRpos q
    refine hX _ ?_ (by simp [Q]) ?_ (by simpa [Q, hpos.ne'] using hw q.2)
    · simpa [Q, abs_mul, abs_of_pos hpos] using
        (mul_le_mul_of_nonneg_left (le_max_left |w₀ q.2| |w₂ q.2|) hpos.le).trans hle'
    · simpa [Q, abs_mul, abs_of_pos hpos] using
        (mul_le_mul_of_nonneg_left (le_max_right |w₀ q.2| |w₂ q.2|) hpos.le).trans hle'
  -- the direction in which the square loop reaches the pushed point
  let W : Circle → ℂ := fun z => ⟨-(w₀ z + w₂ z), w₀ z - w₂ z⟩
  have hWc : Continuous W :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hw₀c.add hw₂c).neg.prodMk (hw₀c.sub hw₂c))
  have hW : ∀ z, W z ≠ 0 := fun z h => by
    have h₁ : -(w₀ z + w₂ z) = 0 := congrArg Complex.re h
    have h₂ : w₀ z - w₂ z = 0 := congrArg Complex.im h
    rcases hw z with h' | h' <;> exact h' (by linarith)
  let f : C(Circle, Circle) := ⟨fun z => ⟨‖W z‖⁻¹ • W z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hW z))])⟩,
    ((hWc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hW z)).smul hWc).subtype_mk _⟩
  refine ⟨f, ⟨⟨⟨fun q => ⟨Q q, hQX q⟩, hQc.subtype_mk _⟩,
    fun z => Subtype.ext (by simp [Q, R, hγ]), fun z => Subtype.ext ?_⟩⟩⟩
  show Q (1, z) = rectPoint _ _ _ _ _ (‖W z‖⁻¹ • W z)
  rw [rectPoint_smul (inv_pos.2 (norm_pos_iff.2 (hW z)))]
  have hsum : |-(w₀ z + w₂ z)| + |w₀ z - w₂ z| = 2 * μ z := by
    rw [abs_neg]
    simp only [μ]
    grind [abs_of_nonneg, abs_of_nonpos]
  have hne := (hμ z).ne'
  have hre : (W z).re = -(w₀ z + w₂ z) := rfl
  have him : (W z).im = w₀ z - w₂ z := rfl
  ext k
  fin_cases k
  · show Q (1, z) 0 = rectPoint _ _ _ _ _ (W z) 0
    rw [rectPoint_zero, hre, him, hsum]
    simp [Q, R, μ] at hne ⊢
    field_simp
    ring
  · simp [rectPoint, Q]
  · show Q (1, z) 2 = rectPoint _ _ _ _ _ (W z) 2
    rw [rectPoint_two, hre, him, hsum]
    simp [Q, R, μ] at hne ⊢
    field_simp
    ring

include hbij hin honly in
/-- **A rectangle loop round an arc across the box is a meridian**: a homomorphism of the
group of the complement that kills it kills the meridian of the component of the arc. -/
theorem killsLoop_meridianOf_of_box (T : Knot.Tube L) (hi : i ∈ J) (hab : a < b) {y : ℝ}
    (hy : y ∈ Icc y₀ y₁)
    (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L.complementOf J : Set E3))
    {G : Type*} [Group G] {p₀ : L.complementOf J}
    (φ : FundamentalGroup (L.complementOf J) p₀ →* G)
    (hk : FundamentalGroup.KillsLoop φ (rectLoopIn h)) :
    FundamentalGroup.KillsLoop φ (T.meridianOf J i) := by
  have hLc : Continuous (L i) := (L.contDiff i).continuous
  have hT : Continuous (T i) := T.continuous i
  have hy₀₁ : y₀ ≤ y₁ := hy.1.trans hy.2
  obtain ⟨arc, harc, harc₁, harc₂, harcL⟩ := exists_arcGraph hbij hLc hy₀₁
  have hX : ∀ {p : E3}, p 0 ∈ Icc x₀ x₁ → p 1 ∈ Icc y₀ y₁ → p 2 ∈ Icc z₀ z₁ →
      (p 0 ≠ arc (p 1) 0 ∨ p 2 ≠ arc (p 1) 2) → p ∈ L.complementOf J := by
    intro p h₀ h₁ h₂ hne
    rw [Knot.Link.mem_complementOf]
    intro j hj t hjt
    obtain ⟨s, hs, he⟩ := honly j hj t (hjt ▸ h₀) (hjt ▸ h₁) (hjt ▸ h₂)
    rw [← hjt, he, harc₂ s hs] at hne
    rcases hne with h | h <;> exact h rfl
  -- the middle of the arc and the room round it
  set m := (a + b) / 2 with hmdef
  have hmab : m ∈ Icc a b := ⟨by linarith, by linarith⟩
  set P := L i m with hP
  have hP₁ : P 1 ∈ Ioo y₀ y₁ := by
    have hae := hbij.mapsTo (left_mem_Icc.2 hab.le)
    have hbe := hbij.mapsTo (right_mem_Icc.2 hab.le)
    have hfc : ContinuousOn (fun t => L i t 1) (Icc a b) :=
      ((PiLp.continuous_apply 2 _ 1).comp hLc).continuousOn
    have ham : a < m := by linarith
    have hmb : m < b := by linarith
    rcases hfc.strictMonoOn_of_injOn_Icc' hab.le hbij.injOn with h | h
    · exact ⟨hae.1.trans_lt (h (left_mem_Icc.2 hab.le) hmab ham),
        (h hmab (right_mem_Icc.2 hab.le) hmb).trans_le hbe.2⟩
    · exact ⟨hbe.1.trans_lt (h hmab (right_mem_Icc.2 hab.le) hmb),
        (h (left_mem_Icc.2 hab.le) hmab ham).trans_le hae.2⟩
  have hP₁' : P 1 ∈ Icc y₀ y₁ := Ioo_subset_Icc_self hP₁
  have hPin := hin m hmab
  set δ := min (min (P 0 - x₀) (x₁ - P 0)) (min (P 2 - z₀) (z₁ - P 2)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hPin.1.1) (sub_pos.2 hPin.1.2))
    (lt_min (sub_pos.2 hPin.2.1) (sub_pos.2 hPin.2.2))
  have hδ₀ : δ ≤ P 0 - x₀ ∧ δ ≤ x₁ - P 0 ∧ δ ≤ P 2 - z₀ ∧ δ ≤ z₁ - P 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- a small meridian and its slide into the plane of the middle
  let M : ℝ → Circle → E3 := fun r z => T i (m, ((r : ℂ) * (z : ℂ)))
  let S : ℝ → Circle → I → E3 := fun r z s =>
    arc ((1 - (s : ℝ)) * M r z 1 + s * P 1) + (M r z - arc (M r z 1))
  have hMc : Continuous fun q : ℝ × Circle => M q.1 q.2 :=
    hT.comp (show Continuous fun q : ℝ × Circle => (m, (q.1 : ℂ) * (q.2 : ℂ)) by fun_prop)
  have hSc : Continuous fun q : ℝ × Circle × I => S q.1 q.2.1 q.2.2 := by
    have : Continuous fun q : ℝ × Circle × I => M q.1 q.2.1 :=
      hMc.comp (show Continuous fun q : ℝ × Circle × I => (q.1, q.2.1) by fun_prop)
    refine ((harc.comp ?_).add (this.sub (harc.comp ?_)))
    · have hs : Continuous fun q : ℝ × Circle × I => (q.2.2 : ℝ) := by fun_prop
      exact ((continuous_const.sub hs).mul ((PiLp.continuous_apply 2 _ 1).comp this)).add
        (hs.mul continuous_const)
    · exact (PiLp.continuous_apply 2 _ 1).comp this
  have hM₀ : ∀ z, M 0 z = P := fun z => by simp [M, hP, T.core]
  have hS₀ : ∀ z s, S 0 z s = P := fun z s => by
    simp only [S, hM₀]
    rw [show (1 - (s : ℝ)) * P 1 + s * P 1 = P 1 by ring, hP, harc₂ m hmab, sub_self, add_zero]
  let B : Set E3 := {p | p 0 ∈ Ioo (P 0 - δ) (P 0 + δ) ∧ p 1 ∈ Ioo y₀ y₁ ∧
    p 2 ∈ Ioo (P 2 - δ) (P 2 + δ)}
  have hBo : IsOpen B :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))
  have hBP : P ∈ B := ⟨⟨by linarith, by linarith⟩, hP₁, by linarith, by linarith⟩
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (Circle × I)),
      S r q.1 q.2 ∈ B ∧ M r q.1 ∈ B := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    refine ((hSc.tendsto (0, q)).eventually (hBo.mem_nhds ?_)).and
      (((hMc.comp (by fun_prop : Continuous fun q : ℝ × Circle × I => (q.1, q.2.1))).tendsto
        (0, q)).eventually (hBo.mem_nhds ?_))
    · show S 0 q.1 q.2 ∈ B
      rw [hS₀]
      exact hBP
    · show M 0 q.1 ∈ B
      rw [hM₀]
      exact hBP
  obtain ⟨r, hr, hrpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hrpos : 0 < r := hrpos
  have hMoff : ∀ z, M r z ∈ L.complementOf J := fun z =>
    T.apply_mem_complementOf_of_ne_zero J i m
      (mul_ne_zero (by exact_mod_cast hrpos.ne') (Circle.coe_ne_zero z))
  have hMB : ∀ z, M r z ∈ B := fun z => (hr (z, 0) (mem_univ _)).2
  have hMy : ∀ z, M r z 1 ∈ Icc y₀ y₁ := fun z => Ioo_subset_Icc_self (hMB z).2.1
  -- the offset from the arc does not vanish
  let w₀ : Circle → ℝ := fun z => M r z 0 - arc (M r z 1) 0
  let w₂ : Circle → ℝ := fun z => M r z 2 - arc (M r z 1) 2
  have hMrc : Continuous fun z => M r z := hMc.comp (Continuous.prodMk_right r)
  have hw₀c : Continuous w₀ := ((PiLp.continuous_apply 2 _ 0).comp hMrc).sub
    ((PiLp.continuous_apply 2 _ 0).comp (harc.comp ((PiLp.continuous_apply 2 _ 1).comp hMrc)))
  have hw₂c : Continuous w₂ := ((PiLp.continuous_apply 2 _ 2).comp hMrc).sub
    ((PiLp.continuous_apply 2 _ 2).comp (harc.comp ((PiLp.continuous_apply 2 _ 1).comp hMrc)))
  have hw : ∀ z, w₀ z ≠ 0 ∨ w₂ z ≠ 0 := by
    intro z
    by_contra hn
    push Not at hn
    have hMeq : arc (M r z 1) = M r z := by
      ext k
      fin_cases k
      exacts [(sub_eq_zero.1 hn.1).symm, harc₁ _ (hMy z), (sub_eq_zero.1 hn.2).symm]
    obtain ⟨t, ht⟩ := harcL (M r z 1)
    exact (L.mem_complementOf J _).1 (hMoff z) i hi t (ht.trans hMeq)
  have hS : ∀ z s, S r z s ∈ B ∧ S r z s 1 = (1 - (s : ℝ)) * M r z 1 + s * P 1 ∧
      (S r z s 0 = arc (S r z s 1) 0 + w₀ z) ∧ (S r z s 2 = arc (S r z s 1) 2 + w₂ z) := by
    intro z s
    have hv : (1 - (s : ℝ)) * M r z 1 + s * P 1 ∈ Icc y₀ y₁ :=
      convex_Icc _ _ (hMy z) hP₁' (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    have h₁ : S r z s 1 = (1 - (s : ℝ)) * M r z 1 + s * P 1 := by
      simp [S, harc₁ _ hv, harc₁ _ (hMy z)]
    exact ⟨(hr (z, s) (mem_univ _)).1, h₁, by rw [h₁]; simp [S, w₀], by rw [h₁]; simp [S, w₂]⟩
  have hSoff : ∀ z s, S r z s ∈ L.complementOf J := fun z s => by
    obtain ⟨⟨b₀, b₁, b₂⟩, -, e₀, e₂⟩ := hS z s
    refine hX ⟨by linarith [b₀.1], by linarith [b₀.2]⟩ (Ioo_subset_Icc_self b₁)
      ⟨by linarith [b₂.1], by linarith [b₂.2]⟩ ?_
    rw [e₀, e₂]
    simpa using hw z
  -- in the plane of the middle, out to a square
  let μ : Circle → ℝ := fun z => max |w₀ z| |w₂ z|
  have hμ : ∀ z, 0 < μ z ∧ μ z ≤ δ := fun z => by
    refine ⟨(hw z).elim (fun h => lt_max_of_lt_left (abs_pos.2 h))
      fun h => lt_max_of_lt_right (abs_pos.2 h), ?_⟩
    obtain ⟨⟨b₀, -, b₂⟩, h₁, e₀, e₂⟩ := hS z 1
    have hPa : arc (S r z 1 1) = P := by
      rw [h₁]
      simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      exact harc₂ m hmab
    rw [e₀, hPa] at b₀
    rw [e₂, hPa] at b₂
    exact max_le (abs_le.2 ⟨by linarith [b₀.1], by linarith [b₀.2]⟩)
      (abs_le.2 ⟨by linarith [b₂.1], by linarith [b₂.2]⟩)
  have hsq : rectBoundary (P 0 - δ) (P 0 + δ) (P 1) (P 2 - δ) (P 2 + δ) ⊆
      (L.complementOf J : Set E3) := by
    refine rectBoundary_subset_complementOf honly hP₁' ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      fun s hs he => ?_
    rw [← harc₂ s hs, he, harc₂ m hmab]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hpunct : ∀ p : E3, |p 0 - P 0| ≤ δ → p 1 = P 1 → |p 2 - P 2| ≤ δ →
      (p 0 ≠ P 0 ∨ p 2 ≠ P 2) → p ∈ (L.complementOf J : Set E3) := by
    intro p a₀ a₁ a₂ hne
    rw [abs_le] at a₀ a₂
    refine hX ⟨by linarith, by linarith⟩ (a₁ ▸ hP₁') ⟨by linarith, by linarith⟩ ?_
    rwa [a₁, harc₂ m hmab]
  -- moving the given loop to the square
  have hbig : rectBoundary x₀ x₁ (P 1) z₀ z₁ ⊆ (L.complementOf J : Set E3) :=
    rectBoundary_subset_complementOf honly hP₁'
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      fun s hs _ => hin s hs
  have h₁ : (rectLoopIn h).Homotopic (rectLoopIn hbig) :=
    rectLoopIn_homotopic (fun s hs => by
      simp only [← add_mul, sub_add_cancel, one_mul]
      exact rectBoundary_subset_complementOf honly
        (convex_Icc _ _ hy hP₁' (sub_nonneg.2 hs.2) hs.1 (by ring))
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        fun s hs _ => hin s hs) h hbig
  have h₂ : (rectLoopIn hbig).Homotopic (rectLoopIn hsq) :=
    rectLoopIn_homotopic (fun s hs => by
      have hs0 := hs.1
      have hs1 := sub_nonneg.2 hs.2
      refine rectBoundary_subset_complementOf honly ?_
        (convex_Icc _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hs1 hs0 (by ring))
        (convex_Icc _ _ ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ hs1 hs0 (by ring))
        (convex_Icc _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hs1 hs0 (by ring))
        (convex_Icc _ _ ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ hs1 hs0 (by ring))
        fun t ht he => ?_
      · rw [← add_mul, sub_add_cancel, one_mul]
        exact hP₁'
      rw [← add_mul, sub_add_cancel, one_mul] at he
      rw [← harc₂ t ht, he, harc₂ m hmab]
      have hlt : ∀ {u v c : ℝ}, u < c → v < c → (1 - s) * u + s * v < c := fun {u v c} hu hv => by
        simpa using convex_Iio (𝕜 := ℝ) c (mem_Iio.2 hu) (mem_Iio.2 hv) hs1 hs0 (by ring)
      have hgt : ∀ {u v c : ℝ}, c < u → c < v → c < (1 - s) * u + s * v := fun {u v c} hu hv => by
        simpa using convex_Ioi (𝕜 := ℝ) c (mem_Ioi.2 hu) (mem_Ioi.2 hv) hs1 hs0 (by ring)
      exact ⟨⟨hlt hPin.1.1 (by linarith), hgt hPin.1.2 (by linarith)⟩,
        hlt hPin.2.1 (by linarith), hgt hPin.2.2 (by linarith)⟩) hbig hsq
  -- from the square to the meridian
  let γ₀ : C(Circle, L.complementOf J) :=
    ⟨fun z => ⟨M r z, hMoff z⟩, hMrc.subtype_mk _⟩
  let γ₁ : C(Circle, L.complementOf J) :=
    ⟨fun z => ⟨S r z 1, hSoff z 1⟩,
      (hSc.comp (by fun_prop : Continuous fun z : Circle => (r, z, (1 : I)))).subtype_mk _⟩
  have hγ₁ : ∀ z, (γ₁ z : E3) = !₂[P 0 + w₀ z, P 1, P 2 + w₂ z] := fun z => by
    obtain ⟨-, h₁, e₀, e₂⟩ := hS z 1
    have hPa : arc (P 1) = P := harc₂ m hmab
    simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at h₁
    show S r z 1 = _
    ext k
    fin_cases k
    · simp [e₀, h₁, hPa]
    · simp [h₁]
    · simp [e₂, h₁, hPa]
  obtain ⟨f, k₁⟩ := exists_homotopic_square (δ := δ) hpunct hsq hw₀c hw₂c hw
    (fun z => (hμ z).2) γ₁ hγ₁
  have hkill := killsLoop_comp_circle ((hk.of_homotopic h₁).of_homotopic h₂) f
  have k₀ : γ₀.Homotopic γ₁ := by
    refine ⟨⟨⟨fun q => ⟨S r q.2 q.1, hSoff q.2 q.1⟩,
      (hSc.comp (by fun_prop : Continuous fun q : I × Circle => (r, q.2, q.1))).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => rfl⟩⟩
    show arc ((1 - ((0 : I) : ℝ)) * M r z 1 + ((0 : I) : ℝ) * P 1) +
      (M r z - arc (M r z 1)) = M r z
    simp
  let V : I → Circle → ℂ := fun s z => (((1 - (s : ℝ)) + s * r : ℝ) : ℂ) * (z : ℂ)
  have hV : ∀ s z, V s z ≠ 0 := fun s z => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (Circle.coe_ne_zero z)
    rcases s.2.1.eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (mul_pos h hrpos)
  have k : (T.meridianOf J i).Homotopic γ₀ := by
    refine ⟨⟨⟨fun q => ⟨T i ((q.1 : ℝ) * m, V q.1 q.2),
      T.apply_mem_complementOf_of_ne_zero J i _ (hV q.1 q.2)⟩,
      (hT.comp (show Continuous fun q : I × Circle => ((q.1 : ℝ) * m, V q.1 q.2) by
        fun_prop)).subtype_mk _⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · show T i (((0 : I) : ℝ) * m, V 0 z) = T i (0, (z : ℂ))
      simp [V]
    · show T i (((1 : I) : ℝ) * m, V 1 z) = M r z
      simp [V, M]
  exact hkill.of_homotopic ((k.trans k₀).trans k₁).symm

end FarFloer.HaydenSundberg

end
