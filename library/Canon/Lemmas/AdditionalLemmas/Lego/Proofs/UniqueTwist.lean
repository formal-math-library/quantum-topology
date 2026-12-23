/-
Left-handed Dehn twists about one curve are isotopic.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Images
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.AnnulusTurns
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Rigidity
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Turn
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.TwistClass

/-!
# A curve has one left-handed Dehn twist

A left-handed Dehn twist is the turn of an annulus which may be taken inside a given annulus around
the curve.  So it is homotopic to a power of the turn of the latter.  The exponent depends on the
place of one annulus in the other alone, and can be read off in the torus with one hole, where a
Dehn twist about the curve moves the class of the seam by that of the curve.

## Main definition

* `AdditionalLemmas.Lego.IsNeck`: annuli around a curve.

## Main results

* `AdditionalLemmas.Lego.mk_eq_mk_of_homotopicRel`: mapping classes of homotopic homeomorphisms.
* `AdditionalLemmas.Lego.eq_of_isLeftDehnTwist`: a curve has one left-handed Dehn twist.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

open Twist (annulus rotate carry isCompact_annulus rotate_mem_annulus carry_apply carry_of_notMem
  continuous_carry rotate_rotate)

section Plane

variable {a b r s : ℝ} {χ : ℂ → ℂ} {f : ℝ → ℝ}

/-- The turn of an annulus inside another one, as a map of the latter. -/
theorem exists_exponent_of_turn (ha : 0 < a) (hab : a < b) (hχ : ContinuousOn χ (annulus 0 r s))
    (hi : InjOn χ (annulus 0 r s)) (hm : ∀ w ∈ annulus 0 r s, a < ‖χ w‖ ∧ ‖χ w‖ < b)
    (hf : Continuous f) (hr : Circle.exp (f r) = 1) (hs : Circle.exp (f s) = 1) :
    ∃ (E : ℂ → ℂ) (n : ℤ), ContinuousOn E (annulus 0 a b) ∧
      (∀ z ∈ annulus 0 a b, z * Complex.exp (E z) ∈ annulus 0 a b) ∧
      (∀ z, ‖z‖ = a → E z = (n * (-2 * Real.pi) : ℝ) * Complex.I) ∧ (∀ z, ‖z‖ = b → E z = 0) ∧
      (∀ w ∈ annulus 0 r s, χ w * Complex.exp (E (χ w)) = χ (rotate 0 f w)) ∧
      ∀ z ∈ annulus 0 a b, z ∉ χ '' annulus 0 r s → z * Complex.exp (E z) = z := by
  have hsub : {z : ℂ | r < ‖z - 0‖ ∧ ‖z - 0‖ < s} ⊆ annulus 0 r s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hopen : IsOpen (χ '' {z | r < ‖z - 0‖ ∧ ‖z - 0‖ < s}) :=
    Canon.isOpen_image_of_continuousOn_injOn (isOpen_openAnnulus 0 r s) (hχ.mono hsub)
      (hi.mono hsub)
  have hT := (continuous_carry hχ hi hopen hf hr hs).continuousOn (s := annulus 0 a b)
  have hz : ∀ z ∈ annulus 0 a b, z ≠ 0 := by
    rintro _ hz rfl
    simpa [ha.not_ge] using hz.1
  have hTK : ∀ z ∈ annulus 0 a b, carry χ 0 r s f z ∈ annulus 0 a b := fun z hz => by
    by_cases h : z ∈ χ '' annulus 0 r s
    · obtain ⟨w, hw, rfl⟩ := h
      rw [carry_apply hi f hw]
      have := hm _ (rotate_mem_annulus f hw)
      exact ⟨by rw [sub_zero]; exact this.1.le, by rw [sub_zero]; exact this.2.le⟩
    · rwa [carry_of_notMem f h]
  obtain ⟨E, n, hE, hEz, hEa, hEb⟩ := exists_exponent ha hab hT (fun z h => hz _ (hTK z h))
    fun z h => carry_of_notMem f (by
      rintro ⟨w, hw, rfl⟩
      rcases h with h | h
      exacts [(hm w hw).1.ne' h, (hm w hw).2.ne h])
  refine ⟨E, n, hE, fun z h => hEz z h ▸ hTK z h, hEa, hEb, fun w hw => ?_, fun z h h' => ?_⟩
  · have := hm w hw
    rw [← hEz _ ⟨by rw [sub_zero]; exact this.1.le, by rw [sub_zero]; exact this.2.le⟩,
      carry_apply hi f hw]
  · rw [← hEz z h, carry_of_notMem f h']

end Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {c : Set S} {ψ : ℂ → S} {a b : ℝ}

/-- The map `ψ` reads the annulus `a ≤ ‖z‖ ≤ b` in the interior of the surface, with the unit circle
on `c`. -/
structure IsNeck (X : ESurface I S) (ψ : ℂ → S) (a b : ℝ) (c : Set S) : Prop where
  pos : 0 < a
  lt_one : a < 1
  one_lt : 1 < b
  continuousOn : ContinuousOn ψ (annulus 0 a b)
  injOn : InjOn ψ (annulus 0 a b)
  notMem_boundary : ∀ z ∈ annulus 0 a b, ψ z ∉ I.boundary S
  preserves : ∀ z, a < ‖z - 0‖ → ‖z - 0‖ < b → PreservesOrientationAt X.orientation ψ z
  image_eq : ψ '' sphere 0 1 = c

omit [FiniteDimensional ℝ E] in
/-- The annulus of a turn is an annulus around the curve. -/
theorem IsTurn.isNeck {r m s : ℝ} {f : ℝ → ℝ} {t : S → S} (ht : IsTurn X ψ r m s f c t) :
    IsNeck X (ψ ∘ fun z => m * z) (r / m) (s / m) c ∧
      MapsTo (fun z : ℂ => (m : ℂ) * z) (annulus 0 (r / m) (s / m)) (annulus 0 r s) := by
  have hm : 0 < m := ht.pos.trans ht.lt_mid
  have hn : ∀ z : ℂ, ‖(m : ℂ) * z - 0‖ = m * ‖z - 0‖ := fun z => by
    rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
  have hmap : MapsTo (fun z : ℂ => (m : ℂ) * z) (annulus 0 (r / m) (s / m)) (annulus 0 r s) :=
    fun z hz => ⟨(hn z).symm ▸ (div_le_iff₀' hm).1 hz.1, (hn z).symm ▸ (le_div_iff₀' hm).1 hz.2⟩
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  refine ⟨⟨div_pos ht.pos hm, (div_lt_one hm).2 ht.lt_mid,
    (one_lt_div hm).2 ht.mid_lt, ht.continuousOn.comp (by fun_prop) hmap,
    ht.injOn.comp (fun z _ w _ e => mul_left_cancel₀ hm0 e) hmap,
    fun z hz => ht.notMem_boundary _ (hmap hz), fun z h₁ h₂ => ?_, ?_⟩, hmap⟩
  · have h₁' := (div_lt_iff₀' hm).1 h₁
    have h₂' := (lt_div_iff₀' hm).1 h₂
    rw [← hn] at h₁' h₂'
    exact (ht.preserves _ h₁' h₂').comp_right (Complex.isOrientationPreservingAt_of_hasDerivAt
      (by simpa using (hasDerivAt_id z).const_mul (m : ℂ)) hm0 (.of_forall fun w => by fun_prop))
  · rw [image_comp, ← ht.image_eq]
    congr 1
    ext z
    refine ⟨?_, fun hz => ⟨z / m, ?_, mul_div_cancel₀ z hm0⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg hm.le, mul_one]
    · simpa [abs_of_pos hm, div_eq_one_iff_eq hm.ne'] using hz

namespace IsNeck

omit [FiniteDimensional ℝ E] in
/-- A thinner annulus. -/
theorem mono (h : IsNeck X ψ a b c) {a' b' : ℝ} (ha : a ≤ a') (ha' : a' < 1) (hb : b' ≤ b)
    (hb' : 1 < b') : IsNeck X ψ a' b' c := by
  have hsub : annulus (0 : ℂ) a' b' ⊆ annulus 0 a b := fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  exact ⟨h.pos.trans_le ha, ha', hb', h.continuousOn.mono hsub, h.injOn.mono hsub,
    fun z hz => h.notMem_boundary z (hsub hz),
    fun z h₁ h₂ => h.preserves z (ha.trans_lt h₁) (h₂.trans_le hb), h.image_eq⟩

omit [FiniteDimensional ℝ E] in
/-- The unit circle lies in the annulus. -/
theorem sphere_subset (h : IsNeck X ψ a b c) : sphere (0 : ℂ) 1 ⊆ annulus 0 a b := fun z hz => by
  have h1 : ‖z - 0‖ = 1 := by rwa [sub_zero, ← mem_sphere_zero_iff_norm]
  exact ⟨h1.symm ▸ h.lt_one.le, h1.symm ▸ h.one_lt.le⟩

omit [FiniteDimensional ℝ E] in
/-- The curve lies in the open annulus. -/
theorem subset_image (h : IsNeck X ψ a b c) : c ⊆ ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} := by
  rw [← h.image_eq]
  refine image_mono fun z hz => ?_
  have h1 : ‖z - 0‖ = 1 := by rwa [sub_zero, ← mem_sphere_zero_iff_norm]
  exact ⟨h1.symm ▸ h.lt_one, h1.symm ▸ h.one_lt⟩

/-- The open annulus is open in the surface. -/
theorem isOpen_image (h : IsNeck X ψ a b c) : IsOpen (ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b}) := by
  have hsub : {z : ℂ | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} ⊆ annulus 0 a b := fun z hz =>
    ⟨hz.1.le, hz.2.le⟩
  exact Twist.isOpen_image X.finrank_eq_two (isOpen_openAnnulus 0 a b) (h.continuousOn.mono hsub)
    (h.injOn.mono hsub) fun z hz =>
      isInteriorPoint_of_notMem_boundary (h.notMem_boundary z (hsub hz))

variable [T2Space S]

/-- The turn of the annulus. -/
theorem exists_turn (h : IsNeck X ψ a b c) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a = -2 * Real.pi) (hb : f b = 0) :
    ∃ u : homeoGroup X.orientation (∅ : Set S), IsLeftDehnTwist X.orientation c (HomeoMod.mk u) ∧
      (∀ z ∈ annulus 0 a b, (u : S ≃ₜ S) (ψ z) = ψ (rotate 0 f z)) ∧
      ∀ x, x ∉ ψ '' annulus 0 a b → (u : S ≃ₜ S) x = x := by
  have h' := exists_isLeftDehnTwist_carry X 0 h.pos h.lt_one h.one_lt h.continuousOn h.injOn
    (fun z h₁ h₂ => isInteriorPoint_of_notMem_boundary (h.notMem_boundary z ⟨h₁.le, h₂.le⟩))
    h.preserves hf ha hb
  rwa [h.image_eq] at h'

/-- A curve with a left-handed Dehn twist has such an annulus. -/
theorem exists_of_isLeftDehnTwist {φ : HomeoMod X.orientation (∅ : Set S)}
    (h : IsLeftDehnTwist X.orientation c φ) : ∃ ψ a b, IsNeck X ψ a b c := by
  obtain ⟨ψ, r, m, s, f, t, ht, -, -⟩ := exists_isTurn h
    (ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).isOpen_compl
    (FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h).subset_compl_right disjoint_compl_left
  exact ⟨_, _, _, ht.isNeck.1⟩

omit [T2Space S] in
/-- The powers of a turn. -/
theorem zpow_apply {f : ℝ → ℝ} {u : homeoGroup X.orientation (∅ : Set S)}
    (hu : ∀ z ∈ annulus 0 a b, (u : S ≃ₜ S) (ψ z) = ψ (rotate 0 f z)) (n : ℤ) :
    ∀ z ∈ annulus 0 a b, ((u ^ n : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) (ψ z) =
      ψ (rotate 0 (fun x => n * f x) z) := by
  induction n using Int.induction_on with
  | zero =>
    intro z _
    simp [rotate]
  | succ n ih =>
    intro z hz
    rw [zpow_add_one]
    show ((u ^ (n : ℤ) : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) ((u : S ≃ₜ S) (ψ z)) = _
    rw [hu z hz, ih _ (rotate_mem_annulus f hz), rotate_rotate]
    congr 2
    funext x
    simp only [Pi.add_apply]
    push_cast
    ring
  | pred n ih =>
    intro z hz
    rw [zpow_sub_one]
    show ((u ^ (-n : ℤ) : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S)
      ((u : S ≃ₜ S).symm (ψ z)) = _
    have h : (u : S ≃ₜ S).symm (ψ z) = ψ (rotate 0 (-f) z) := by
      rw [Homeomorph.symm_apply_eq, hu _ (rotate_mem_annulus (-f) hz), rotate_rotate,
        add_neg_cancel, Twist.rotate_zero]
    rw [h, ih _ (rotate_mem_annulus (-f) hz), rotate_rotate]
    congr 2
    funext x
    simp only [Pi.add_apply, Pi.neg_apply]
    push_cast
    ring

/-- **Homeomorphisms of the annulus are powers of the turn.**  A homeomorphism which moves the
annulus by the exponent `E` is homotopic to a power of the turn. -/
theorem homotopicRel_zpow (h : IsNeck X ψ a b c) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a = -2 * Real.pi) (hb : f b = 0) {u t : homeoGroup X.orientation (∅ : Set S)}
    (hu : ∀ z ∈ annulus 0 a b, (u : S ≃ₜ S) (ψ z) = ψ (rotate 0 f z))
    (huo : ∀ x, x ∉ ψ '' annulus 0 a b → (u : S ≃ₜ S) x = x) {E : ℂ → ℂ} {n : ℤ}
    (hE : ContinuousOn E (annulus 0 a b))
    (hEm : ∀ z ∈ annulus 0 a b, z * Complex.exp (E z) ∈ annulus 0 a b)
    (hEa : ∀ z, ‖z‖ = a → E z = (n * (-2 * Real.pi) : ℝ) * Complex.I) (hEb : ∀ z, ‖z‖ = b → E z = 0)
    (ht : ∀ z ∈ annulus 0 a b, (t : S ≃ₜ S) (ψ z) = ψ (z * Complex.exp (E z)))
    (hto : ∀ x, x ∉ ψ '' annulus 0 a b → (t : S ≃ₜ S) x = x) :
    ((t : S ≃ₜ S) : C(S, S)).HomotopicRel
      ((u ^ n : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) (I.boundary S) := by
  have hrot : ∀ z, rotate 0 (fun x => n * f x) z = z * Complex.exp ((n * f ‖z‖ : ℝ) * Complex.I) :=
    fun z => by simp [rotate]
  have hEF : ∀ z, ‖z‖ = a ∨ ‖z‖ = b → E z = (n * f ‖z‖ : ℝ) * Complex.I := by
    rintro z (h | h)
    · rw [hEa z h, h, ha]
    · rw [hEb z h, h, hb, mul_zero, Complex.ofReal_zero, zero_mul]
  have hend : ∀ {z}, z ∈ annulus 0 a b → z ∉ {z : ℂ | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} →
      ‖z‖ = a ∨ ‖z‖ = b := fun {z} hz hzO => by
    rw [← sub_zero z]
    by_contra h
    push Not at h
    exact hzO ⟨hz.1.lt_of_ne' h.1, hz.2.lt_of_ne h.2⟩
  have hexp : ∀ {z}, ‖z‖ = a ∨ ‖z‖ = b → z * Complex.exp (E z) = z := fun {z} hz => by
    rcases hz with h | h
    · rw [hEa z h, show ((n * (-2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [hEb z h, Complex.exp_zero, mul_one]
  have hun : (u : S ≃ₜ S) ^ n ∈ Homeomorph.fixing (ψ '' annulus 0 a b)ᶜ :=
    zpow_mem (show (u : S ≃ₜ S) ∈ Homeomorph.fixing _ from fun x hx => huo x hx) n
  have hto' : ∀ x, x ∉ ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} → (t : S ≃ₜ S) x = x := fun x hx => by
    by_cases hK : x ∈ ψ '' annulus 0 a b
    · obtain ⟨z, hz, rfl⟩ := hK
      rw [ht z hz, hexp (hend hz fun h => hx (mem_image_of_mem ψ h))]
    · exact hto x hK
  have huo' : ∀ x, x ∉ ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} →
      ((u ^ n : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) x = x := fun x hx => by
    by_cases hK : x ∈ ψ '' annulus 0 a b
    · obtain ⟨z, hz, rfl⟩ := hK
      have hz' := hend hz fun h => hx (mem_image_of_mem ψ h)
      rw [zpow_apply hu n z hz, hrot, ← hEF z hz', hexp hz']
    · exact hun x hK
  obtain ⟨G⟩ := homotopicRel_of_exponent h.continuousOn h.injOn h.isOpen_image hE
    (F := fun z => (n * f ‖z‖ : ℝ) * Complex.I) (by fun_prop) hEF hEm
    (fun z hz => hrot z ▸ rotate_mem_annulus _ hz) (f := ((t : S ≃ₜ S) : C(S, S)))
    (g := (((u ^ n : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) : C(S, S))) ht
    (fun z hz => (zpow_apply hu n z hz).trans (congrArg ψ (hrot z))) hto' huo'
  exact ⟨⟨G.toHomotopy, fun s x hx => G.prop' s x fun ⟨z, hz, e⟩ =>
    h.notMem_boundary z ⟨hz.1.le, hz.2.le⟩ (e ▸ hx)⟩⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A homeomorphism which turns an annulus inside the given one moves the latter by an exponent. -/
theorem apply_eq_of_turn (h : IsNeck X ψ a b c) {χ : ℂ → ℂ} {r s : ℝ} {f : ℝ → ℝ} {t : S → S}
    (hm : ∀ w ∈ annulus 0 r s, a < ‖χ w‖ ∧ ‖χ w‖ < b)
    (ht : ∀ w ∈ annulus 0 r s, t (ψ (χ w)) = ψ (χ (rotate 0 f w)))
    (hto : ∀ x, x ∉ (ψ ∘ χ) '' annulus 0 r s → t x = x) {E : ℂ → ℂ}
    (hE : ∀ w ∈ annulus 0 r s, χ w * Complex.exp (E (χ w)) = χ (rotate 0 f w))
    (hEo : ∀ z ∈ annulus 0 a b, z ∉ χ '' annulus 0 r s → z * Complex.exp (E z) = z) :
    (∀ z ∈ annulus 0 a b, t (ψ z) = ψ (z * Complex.exp (E z))) ∧
      ∀ x, x ∉ ψ '' annulus 0 a b → t x = x := by
  have hK : ∀ w ∈ annulus 0 r s, χ w ∈ annulus 0 a b := fun w hw =>
    ⟨by rw [sub_zero]; exact (hm w hw).1.le, by rw [sub_zero]; exact (hm w hw).2.le⟩
  refine ⟨fun z hz => ?_, fun x hx => hto x ?_⟩
  · by_cases hz' : z ∈ χ '' annulus 0 r s
    · obtain ⟨w, hw, rfl⟩ := hz'
      rw [ht w hw, hE w hw]
    · rw [hEo z hz hz', hto]
      rintro ⟨w, hw, e⟩
      exact hz' ⟨w, hw, h.injOn (hK w hw) hz e⟩
  · rintro ⟨w, hw, rfl⟩
    exact hx ⟨χ w, hK w hw, rfl⟩

/-- An annulus inside the given one, read in it. -/
theorem exists_change (h : IsNeck X ψ a b c) {ψ₁ : ℂ → S} {r m s : ℝ} {f : ℝ → ℝ} {t : S → S}
    (ht : IsTurn X ψ₁ r m s f c t)
    (hm : MapsTo ψ₁ (annulus 0 r s) (ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b})) :
    ∃ χ : ℂ → ℂ, ContinuousOn χ (annulus 0 r s) ∧ InjOn χ (annulus 0 r s) ∧
      (∀ w ∈ annulus 0 r s, a < ‖χ w‖ ∧ ‖χ w‖ < b) ∧ (∀ w ∈ annulus 0 r s, ψ (χ w) = ψ₁ w) ∧
      (∀ w, r < ‖w - 0‖ → ‖w - 0‖ < s → IsOrientationPreservingAt χ w) ∧
      χ '' sphere 0 m = sphere 0 1 := by
  have hO : {z : ℂ | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} ⊆ annulus 0 a b := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hA : {z : ℂ | r < ‖z - 0‖ ∧ ‖z - 0‖ < s} ⊆ annulus 0 r s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  let g := invFunOn ψ (annulus 0 a b)
  have hg : ∀ z ∈ annulus 0 a b, g (ψ z) = z := h.injOn.leftInvOn_invFunOn
  have hgc : ContinuousOn g (ψ '' annulus 0 a b) :=
    continuousOn_image_of_comp (isCompact_annulus 0 a b) h.continuousOn (continuousOn_id.congr hg)
  have hχ : ∀ w ∈ annulus 0 r s, g (ψ₁ w) ∈ {z : ℂ | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} ∧
      ψ (g (ψ₁ w)) = ψ₁ w := fun w hw => by
    obtain ⟨z, hz, e⟩ := hm hw
    rw [← e, hg z (hO hz)]
    exact ⟨hz, rfl⟩
  have hc : ContinuousOn (g ∘ ψ₁) (annulus 0 r s) :=
    hgc.comp ht.continuousOn fun w hw => image_mono hO (hm hw)
  have hi : InjOn (g ∘ ψ₁) (annulus 0 r s) := fun v hv w hw e =>
    ht.injOn hv hw (by rw [← (hχ v hv).2, ← (hχ w hw).2]; exact congrArg ψ e)
  refine ⟨g ∘ ψ₁, hc, hi, fun w hw => by simpa using (hχ w hw).1, fun w hw => (hχ w hw).2,
    fun w h₁ h₂ => ?_, ?_⟩
  · have hw := (hχ w (hA ⟨h₁, h₂⟩)).1
    refine (preservesOrientationAt_comp_iff (h.preserves _ hw.1 hw.2) (isOpen_openAnnulus 0 r s)
      (hc.mono hA) (hi.mono hA) ⟨h₁, h₂⟩).1 ((ht.preserves w h₁ h₂).congr ?_)
    filter_upwards [(isOpen_openAnnulus 0 r s).mem_nhds ⟨h₁, h₂⟩] with v hv
    exact (hχ v (hA hv)).2.symm
  · rw [image_comp, ht.image_eq, ← h.image_eq]
    exact LeftInvOn.image_image fun z hz => hg z (h.sphere_subset hz)

end IsNeck

/-- **Rigidity up to homotopy.**  Homeomorphisms which fix the boundary and are homotopic relative
to it have one mapping class. -/
theorem mk_eq_mk_of_homotopicRel {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g n : ℕ} (hS : IsOfType S g (n + 1) 0)
    {f h : homeoGroup o (∅ : Set S)} (H : ((f : S ≃ₜ S) : C(S, S)).HomotopicRel
      ((h : S ≃ₜ S) : C(S, S)) ((𝓡∂ 2).boundary S)) : HomeoMod.mk f = HomeoMod.mk h := by
  obtain ⟨G⟩ := H
  let F := G.compContinuousMap ((f : S ≃ₜ S).symm : C(S, S))
  have hk : StatementNotions.OpenModuli.KeepsPaths
      ((f⁻¹ * h : homeoGroup o (∅ : Set S)) : S ≃ₜ S) := fun x hx y hy hx' hy' P =>
    (StableMappingClass.mapClass_eq_of_homotopicRel
      ⟨⟨F.toHomotopy, fun s z hz => F.prop' s z (hz.elim (fun e => e ▸ hx) fun e => e ▸ hy)⟩⟩
      ((f : S ≃ₜ S).symm_apply_apply x) ((f : S ≃ₜ S).symm_apply_apply y) hx' hy' P).symm.trans
      (StableMappingClass.mapClass_of_forall_eq _ (f : S ≃ₜ S).symm_apply_apply P)
  exact inv_mul_eq_one.1 (mk_eq_one_of_keepsPaths hS hk)

open OneHoledTorus (Body torusClass seamLoop isEmbedding_seamLoop) in
/-- The powers of a twist about the curve of the one-holed torus act on the seam by their number. -/
theorem torusClass_zpow {u : homeoGroup OneHoledTorus.orientation (∅ : Set Body)}
    (hu : IsLeftDehnTwist OneHoledTorus.orientation OneHoledTorus.curve (HomeoMod.mk u)) (n : ℤ)
    (γ : C(Circle, Body)) :
    torusClass ((((u ^ n : homeoGroup OneHoledTorus.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = ![torusClass γ 0, n * torusClass γ 0 + torusClass γ 1] := by
  induction n using Int.induction_on generalizing γ with
  | zero =>
    rw [zpow_zero]
    show torusClass γ = _
    ext i
    fin_cases i <;> simp
  | succ n ih =>
    rw [zpow_add_one]
    refine (ih (((u : Body ≃ₜ Body) : C(Body, Body)).comp γ)).trans ?_
    rw [OneHoledTorus.torusClass_twist_curve hu]
    ext i
    fin_cases i
    · simp
    · simp
      ring
  | pred n ih =>
    rw [zpow_sub_one]
    refine (ih ((((u⁻¹ : homeoGroup OneHoledTorus.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ)).trans ?_
    rw [OneHoledTorus.torusClass_inv_twist_curve hu]
    ext i
    fin_cases i
    · simp
    · simp
      ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {c : Set S} {ψ : ℂ → S} {a b : ℝ} {g n : ℕ}

/-- Every left-handed Dehn twist about the curve is the turn of a given annulus around it. -/
theorem IsNeck.eq_of_isLeftDehnTwist [T2Space S] (hS : IsOfType S g (n + 1) 0)
    (h : IsNeck X ψ a b c) {κ : ℂ → OneHoledTorus.Body}
    (hκ : IsNeck OneHoledTorus.eSurface κ a b OneHoledTorus.curve)
    {f : ℝ → ℝ} (hf : Continuous f) (ha : f a = -2 * Real.pi) (hb : f b = 0)
    {u : homeoGroup X.orientation (∅ : Set S)}
    (hu : ∀ z ∈ annulus 0 a b, (u : S ≃ₜ S) (ψ z) = ψ (rotate 0 f z))
    (huo : ∀ x, x ∉ ψ '' annulus 0 a b → (u : S ≃ₜ S) x = x)
    {φ : HomeoMod X.orientation (∅ : Set S)} (hφ : IsLeftDehnTwist X.orientation c φ) :
    φ = HomeoMod.mk u := by
  have := X.compactSpace
  obtain ⟨ψ₁, r, m, s, f₁, t, ht, hm, rfl⟩ := exists_isTurn hφ h.isOpen_image h.subset_image
    (disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact h.notMem_boundary z ⟨hz.1.le, hz.2.le⟩))
  obtain ⟨χ, hχc, hχi, hχm, hχψ, hχo, hχs⟩ := h.exists_change ht hm
  have hexp : Circle.exp (-2 * Real.pi) = 1 := by
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  obtain ⟨E, k, hE, hEm, hEa, hEb, hEχ, hEo⟩ := exists_exponent_of_turn h.pos
    (h.lt_one.trans h.one_lt) hχc hχi hχm ht.continuous_angle (by rw [ht.angle_inner, hexp])
    (by rw [ht.angle_outer, Circle.exp_zero])
  -- in the surface
  have ht' := h.apply_eq_of_turn (t := (t : S ≃ₜ S)) hχm (fun w hw => by
    rw [hχψ w hw, hχψ _ (rotate_mem_annulus f₁ hw), ht.apply_eq w hw]) (fun x hx => by
    refine ht.apply_of_notMem x fun ⟨w, hw, e⟩ => hx ⟨w, hw, (hχψ w hw).trans e⟩) hEχ hEo
  have h1 := h.homotopicRel_zpow hf ha hb hu huo hE hEm hEa hEb ht'.1 ht'.2
  -- in the torus with one hole
  obtain ⟨v, hv, hvκ, hvo⟩ := hκ.exists_turn hf ha hb
  have hχK : MapsTo χ (annulus 0 r s) (annulus 0 a b) := fun w hw =>
    ⟨by rw [sub_zero]; exact (hχm w hw).1.le, by rw [sub_zero]; exact (hχm w hw).2.le⟩
  obtain ⟨t', htw, happ, hid⟩ := exists_isLeftDehnTwist_carry OneHoledTorus.eSurface 0 ht.pos
    ht.lt_mid ht.mid_lt (hκ.continuousOn.comp hχc hχK) (hκ.injOn.comp hχi hχK)
    (fun w h₁ h₂ => isInteriorPoint_of_notMem_boundary
      (hκ.notMem_boundary _ (hχK ⟨h₁.le, h₂.le⟩)))
    (fun w h₁ h₂ => by
      have := hχm w ⟨h₁.le, h₂.le⟩
      rw [← sub_zero (χ w)] at this
      exact (hκ.preserves _ this.1 this.2).comp_right (hχo w h₁ h₂))
    ht.continuous_angle ht.angle_inner ht.angle_outer
  rw [image_comp, hχs, hκ.image_eq] at htw
  have ht'' := hκ.apply_eq_of_turn (t := (t' : OneHoledTorus.Body ≃ₜ OneHoledTorus.Body)) hχm
    happ hid hEχ hEo
  have h2 := hκ.homotopicRel_zpow hf ha hb hvκ hvo hE hEm hEa hEb ht''.1 ht''.2
  have hk : k = 1 := by
    let γ : C(Circle, OneHoledTorus.Body) :=
      ⟨OneHoledTorus.seamLoop, OneHoledTorus.isEmbedding_seamLoop.continuous⟩
    have h3 := Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl
      OneHoledTorus.inclusion).comp (h2.homotopic.comp (ContinuousMap.Homotopic.refl γ)))
    have h4 := (OneHoledTorus.torusClass_twist_curve htw γ).symm.trans
      (h3.trans (torusClass_zpow hv k γ))
    have h5 := congrFun h4 1
    simpa [γ, OneHoledTorus.torusClass_seamLoop] using h5.symm
  rw [hk, zpow_one] at h1
  exact mk_eq_mk_of_homotopicRel hS h1

/-- **A curve has one left-handed Dehn twist** up to isotopy. -/
theorem eq_of_isLeftDehnTwist [T2Space S] (hS : IsOfType S g (n + 1) 0)
    {φ φ' : HomeoMod X.orientation (∅ : Set S)} (h : IsLeftDehnTwist X.orientation c φ)
    (h' : IsLeftDehnTwist X.orientation c φ') : φ = φ' := by
  obtain ⟨ψ, a, b, hψ⟩ := IsNeck.exists_of_isLeftDehnTwist h
  obtain ⟨t, -, ht, -, -⟩ := OneHoledTorus.exists_leftTwists
  obtain ⟨κ, a', b', hκ⟩ := IsNeck.exists_of_isLeftDehnTwist (X := OneHoledTorus.eSurface) ht
  have ha := max_lt hψ.lt_one hκ.lt_one
  have hb := lt_min hψ.one_lt hκ.one_lt
  have hψ' := hψ.mono (le_max_left a a') ha (min_le_left b b') hb
  have hκ' := hκ.mono (le_max_right a a') ha (min_le_right b b') hb
  set A := max a a'
  set B := min b b'
  have hAB : B - A ≠ 0 := (sub_pos.2 (ha.trans hb)).ne'
  let f : ℝ → ℝ := fun x => -2 * Real.pi * ((B - x) / (B - A))
  have hf : Continuous f := by fun_prop
  have hA : f A = -2 * Real.pi := by simp [f, div_self hAB]
  have hB : f B = 0 := by simp [f]
  obtain ⟨u, -, hu, huo⟩ := hψ'.exists_turn hf hA hB
  exact (hψ'.eq_of_isLeftDehnTwist hS hκ' hf hA hB hu huo h).trans
    (hψ'.eq_of_isLeftDehnTwist hS hκ' hf hA hB hu huo h').symm

end AdditionalLemmas.Lego
