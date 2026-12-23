/-
The seams of the pairs of pants of a torus with two holes, before and after a fusion.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LowerFour
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPaths

/-!
# The seams before and after a fusion

A torus with two holes is the image of the standard four-holed sphere, with two of the circles over
one curve.  It is cut into pairs of pants along the fusion curve or along its mirror image.  All
seams lie in the lower half of the four-holed sphere, where paths with the same ends are homotopic.
So the seams of one decomposition can be written with those of the other one.

## Main results

* `AdditionalLemmas.Lego.IsGluing.classes_of_chart`
-/

open Metric Set Surface Surface.Planar StableMappingClass
open BordismPresentation.GenusZero (boundaryTurn)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

/-- The closed standard four-holed sphere. -/
abbrev fourDisc : Set ℂ := holedDisc 4 fourHoles

theorem mem_fourDisc {z : ℂ} :
    z ∈ fourDisc ↔ ‖z‖ ≤ 4 ∧ 1 / 2 ≤ ‖z + 2‖ ∧ 1 / 2 ≤ ‖z‖ ∧ 1 / 2 ≤ ‖z - 2‖ := by
  simp [fourDisc, holedDisc, fourHoles, dist_eq_norm]

/-- The class of a path on and below the real axis. -/
def IsLow {a b : fourDisc} (P : Quotient a b) : Prop :=
  ∃ γ : Path a b, (∀ t, (γ t : ℂ).im ≤ 0) ∧ classOf γ = P

namespace IsLow

variable {a b c : fourDisc} {P P' : Quotient a b} {Q : Quotient b c}

/-- There is one such class between two points. -/
theorem eq (h : IsLow P) (h' : IsLow P') : P = P' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := h'
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_im_nonpos_four hγ hδ)

theorem trans (h : IsLow P) (h' : IsLow Q) : IsLow (P.trans Q) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := h'
  refine ⟨γ.trans δ, fun t => ?_, rfl⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hγ _, hδ _]

theorem symm (h : IsLow P) : IsLow P.symm := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ.symm, fun t => hγ _, rfl⟩

end IsLow

variable {S : Type*} [TopologicalSpace S]

/-- A pair of pants inside the image of the four-holed sphere: its paths below the real axis. -/
theorem exists_isLow {χ : C(fourDisc, S)} {F : C(closedPants, S)} {g : C(closedPants, fourDisc)}
    (hg : ∀ z, χ (g z) = F z) (hl : ∀ z : closedPants, (z : ℂ).im ≤ 0 → (g z : ℂ).im ≤ 0)
    {p q : closedPants} {γ : Path p q} (hγ : ∀ t, (γ t : ℂ).im ≤ 0) {a b : fourDisc} (ha : g p = a)
    (hb : g q = b) {x y : S} (hx : F p = x) (hy : F q = y) :
    ∃ P : Quotient a b, IsLow P ∧ ∀ (hx' : χ a = x) (hy' : χ b = y),
      mapClass F hx hy (classOf γ) = mapClass χ hx' hy' P := by
  subst ha hb hx hy
  refine ⟨mapClass g rfl rfl (classOf γ), ⟨γ.map g.continuous, fun t => hl _ (hγ t), rfl⟩,
    fun hx' hy' => ?_⟩
  exact congrArg classOf (Path.ext (funext fun t => (hg _).symm))

/-- The middle point of a class in two parts has several names. -/
theorem mapClass_trans_congr {Y : Type*} [TopologicalSpace Y] {χ : C(Y, S)} {a b b' c : Y}
    {v w x y y' z : S} (e : y = y') {O : Quotient w x} {P : Quotient a b} {Q : Quotient b' c}
    {R : Quotient z v} {ha : χ a = x} {hb : χ b = y} {hb' : χ b' = y} {hc : χ c = z} :
    (O.trans (mapClass χ ha hb P)).trans ((mapClass χ hb' hc Q).trans R) =
      O.trans ((mapClass χ ha (hb.trans e) P).trans ((mapClass χ (hb'.trans e) hc Q).trans R)) := by
  subst e
  exact Path.Homotopic.Quotient.trans_assoc _ _ _

/-- A map which commutes with conjugation and keeps the upper half plane keeps the lower one. -/
theorem im_nonpos_of_conj {f : ℂ → ℂ} {z : ℂ} (h : f (conj z) = conj (f z))
    (hp : 0 < (conj z).im → 0 < (f (conj z)).im) (hz : z.im ≤ 0) : (f z).im ≤ 0 := by
  rcases hz.lt_or_eq with hz | hz
  · have := hp (by simpa using hz)
    rw [h, Complex.conj_im] at this
    linarith
  · rw [Complex.conj_eq_iff_im.2 hz] at h
    exact (Complex.conj_eq_iff_im.1 h.symm).le

/-- The symmetry of the pair of pants as a homeomorphism, which keeps the lower half. -/
theorem exists_pantsHomeo {ρ : ℂ → ℂ} (hρc : ContinuousOn ρ (holedDisc 2 pantsHoles))
    (hρb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hρi : ∀ z ∈ holedDisc 2 pantsHoles, ρ (conj z) = conj (ρ z) ∧ (0 < z.im → 0 < (ρ z).im))
    (hρt : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles)) :
    ∃ r : closedPants ≃ₜ closedPants, (∀ z, (r z : ℂ) = ρ z) ∧
      (∀ z : closedPants, (z : ℂ).im ≤ 0 → (r z : ℂ).im ≤ 0 ∧ (r.symm z : ℂ).im ≤ 0) ∧
      r outer = right ∧ r right = left ∧ r left = outer := by
  have : CompactSpace closedPants := isCompact_iff_compactSpace.1
    (BordismPresentation.isCompact_holedDisc _ _)
  let r : closedPants ≃ₜ closedPants := Continuous.homeoOfEquivCompactToT2
    (f := hρb.equiv) (by
      refine Continuous.subtype_mk (hρc.comp_continuous continuous_subtype_val Subtype.prop) _)
  have hr : ∀ z, (r z : ℂ) = ρ z := fun z => rfl
  obtain ⟨-, -, -, ho, h1, h2⟩ :=
    BordismPresentation.GenusZero.image_circles_of_eqOn_boundaryTurn hρt
  refine ⟨r, hr, fun z hz => ⟨?_, ?_⟩, Subtype.ext ho, Subtype.ext h1, Subtype.ext h2⟩
  · exact im_nonpos_of_conj (hρi z z.2).1
      (hρi _ (BordismPresentation.GenusZero.conj_mem_pants_iff.1.2 z.2)).2 hz
  · by_contra! h
    have := (hρi _ (r.symm z).2).2 h
    rw [← hr, r.apply_symm_apply] at this
    exact this.not_ge hz

/-- The maps of the pair of pants onto the four pieces. -/
theorem mem_fourDisc_of_fusion {ν : ℂ ≃ₜ ℂ} (hνl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → ν z = 4 * z + 3)
    (hνr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → ν z = z + 1) (hνo : ∀ z : ℂ, 2 ≤ ‖z‖ → ν z = 2 * z) {z : ℂ}
    (hz : z ∈ closedPants) : z - 1 ∈ fourDisc ∧ z + 1 ∈ fourDisc ∧ ν z ∈ fourDisc := by
  obtain ⟨h0, h1, h2⟩ := PantsPaths.mem_closedPants.1 hz
  have hn : ∀ {a b : ℂ}, ‖a‖ ≤ ‖a + b‖ + ‖b‖ := fun {a b} => by
    simpa using norm_sub_le (a + b) b
  refine ⟨mem_fourDisc.2 ⟨?_, ?_, h2, ?_⟩, mem_fourDisc.2 ⟨?_, ?_, h1, ?_⟩, mem_fourDisc.2 ?_⟩
  · refine (norm_sub_le z 1).trans ?_
    rw [norm_one]
    linarith
  · rwa [show z - 1 + 2 = z + 1 by ring]
  · have := norm_sub_norm_le (3 : ℂ) z
    rw [norm_sub_rev, Complex.norm_ofNat] at this
    rw [show z - 1 - 2 = z - 3 by ring]
    linarith
  · refine (norm_add_le z 1).trans ?_
    rw [norm_one]
    linarith
  · have := norm_sub_norm_le (3 : ℂ) (-z)
    rw [norm_neg, Complex.norm_ofNat, show (3 : ℂ) - -z = z + 1 + 2 by ring] at this
    linarith
  · rwa [show z + 1 - 2 = z - 1 by ring]
  · have h4 : ‖ν z‖ ≤ 4 := by
      by_contra! h
      have hw : ‖ν z / 2‖ = ‖ν z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      have := ν.injective ((hνo (ν z / 2) (by rw [hw]; linarith)).trans (by ring) :
        ν (ν z / 2) = ν z)
      rw [this] at hw
      linarith
    have hl : 2 ≤ ‖ν z + 1‖ := by
      by_contra! h
      have hw : ‖(ν z - 3) / 4 + 1‖ = ‖ν z + 1‖ / 4 := by
        rw [show (ν z - 3) / 4 + 1 = (ν z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
      have := ν.injective ((hνl ((ν z - 3) / 4) (by rw [hw]; linarith)).trans (by ring) :
        ν ((ν z - 3) / 4) = ν z)
      rw [this] at hw
      linarith
    have hr : 1 / 2 ≤ ‖ν z - 2‖ := by
      by_contra! h
      have hw : ‖ν z - 1 - 1‖ = ‖ν z - 2‖ := by ring_nf
      have := ν.injective ((hνr (ν z - 1) (by rw [hw]; linarith)).trans (by ring) :
        ν (ν z - 1) = ν z)
      rw [this] at hw
      linarith
    refine ⟨h4, ?_, ?_, hr⟩
    · have := norm_sub_le (ν z + 2) 1
      rw [norm_one, show ν z + 2 - 1 = ν z + 1 by ring] at this
      linarith
    · have := norm_add_le (ν z) 1
      rw [norm_one] at this
      linarith

/-- The mirror keeps the four-holed sphere. -/
theorem mirror_mem_fourDisc {z : ℂ} (hz : z ∈ fourDisc) : mirror z ∈ fourDisc := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_fourDisc.1 hz
  have h : ∀ a : ℝ, ‖mirror z + a‖ = ‖z - a‖ := fun a => by
    rw [mirror, ← Complex.norm_conj (z - a), ← norm_neg]
    simp [sub_eq_add_neg, add_comm]
  refine mem_fourDisc.2 ⟨?_, ?_, ?_, ?_⟩
  · simpa [mirror] using h0
  · simpa using (h 2).ge.trans' h3
  · simpa [mirror] using h2
  · simpa [sub_eq_add_neg] using (h (-2)).ge.trans' (by simpa using h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {D : Set (Set S)} {V : Set S} {f : Bool → ℂ → S}

/-- **The seams before and after a fusion.** -/
theorem IsGluing.classes_of_chart (hf : IsGluing X D V (!·) f) {χ : ℂ → S}
    (hχ : ContinuousOn χ (holedDisc 4 fourHoles)) {ρ : ℂ → ℂ}
    (hρc : ContinuousOn ρ (holedDisc 2 pantsHoles))
    (hρb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hρi : ∀ z ∈ holedDisc 2 pantsHoles, ρ (conj z) = conj (ρ z) ∧ (0 < z.im → 0 < (ρ z).im))
    (hρt : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles))
    {ν : ℂ ≃ₜ ℂ} (hνi : ∀ z, ν (conj z) = conj (ν z)) (hνp : ∀ z : ℂ, 0 < z.im → 0 < (ν z).im)
    (hνl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → ν z = 4 * z + 3)
    (hνr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → ν z = z + 1) (hνo : ∀ z : ℂ, 2 ≤ ‖z‖ → ν z = 2 * z)
    (hF : ∀ z ∈ holedDisc 2 pantsHoles, χ (z - 1) = f true (ρ (ρ z)))
    (hG : ∀ z ∈ holedDisc 2 pantsHoles, χ (ν z) = f false (ρ (ρ z)))
    {Φ Ψ : C(closedPants, S)} (hΨ : ∀ z : closedPants, Ψ z = χ (z + 1))
    (hΦ : ∀ z : closedPants, Φ z = χ (mirror (ν (mirror (ρ z))))) :
    ∃ (hl : Ψ left = hf.map true outer) (hr : Ψ right = hf.map false outer)
      (ho : Ψ outer = Φ outer) (hc : Φ left = Φ right),
      crossing (hf.map true) (hf.map false) (hf.isNext true).right_eq =
        (mapClass Ψ hl ho (classOf leftOuter)).trans
          ((mapClass Φ rfl rfl (classOf rightOuter)).symm.trans
            ((mapClass Φ hc rfl (classOf leftOuter)).trans
              (mapClass Ψ hr ho (classOf rightOuter)).symm)) ∧
      crossing (hf.map false) (hf.map true) (hf.isNext false).right_eq =
        (mapClass Ψ hl hr (classOf leftRight)).symm ∧
      rightTail (hf.map true) = (mapClass Ψ hl ho (classOf leftOuter)).trans
        ((rightTail Φ).trans (mapClass Ψ hl ho (classOf leftOuter)).symm) ∧
      mapClass Ψ hr hr (classOf rightLoop) = (rim (hf.map false)).symm := by
  obtain ⟨r, hr, hrl, h1, h2, h3⟩ := exists_pantsHomeo hρc hρb hρi hρt
  have h1' : r.symm right = outer := r.symm_apply_eq.2 h1.symm
  have h2' : r.symm left = right := r.symm_apply_eq.2 h2.symm
  have h3' : r.symm outer = left := r.symm_apply_eq.2 h3.symm
  have hνm := fun {z : ℂ} hz => mem_fourDisc_of_fusion hνl hνr hνo (z := z) hz
  have hνim : ∀ z : ℂ, z.im ≤ 0 → (ν z).im ≤ 0 := fun z =>
    im_nonpos_of_conj (hνi z) (hνp _)
  have hmc : Continuous mirror := by
    unfold mirror
    fun_prop
  have hmp : ∀ z : closedPants, mirror z ∈ closedPants := fun z => (mirrorMap z).2
  let χ' : C(fourDisc, S) := ⟨fun z => χ z, hχ.comp_continuous continuous_subtype_val Subtype.prop⟩
  -- the four pairs of pants in the four-holed sphere
  let gF : C(closedPants, fourDisc) := ⟨fun z => ⟨r.symm (r.symm z) - 1, (hνm (Subtype.prop _)).1⟩,
    by fun_prop⟩
  let gG : C(closedPants, fourDisc) := ⟨fun z => ⟨ν (r.symm (r.symm z)),
    (hνm (Subtype.prop _)).2.2⟩, by fun_prop⟩
  let gΨ : C(closedPants, fourDisc) := ⟨fun z => ⟨z + 1, (hνm z.2).2.1⟩, by fun_prop⟩
  let gΦ : C(closedPants, fourDisc) := ⟨fun z => ⟨mirror (ν (mirror (r z))),
    mirror_mem_fourDisc (hνm (hmp _)).2.2⟩, by fun_prop⟩
  have hgF : ∀ z, χ' (gF z) = hf.map true z := fun z => by
    show χ (r.symm (r.symm z) - 1) = f true z
    rw [hF _ (Subtype.prop _), ← hr, r.apply_symm_apply, ← hr, r.apply_symm_apply]
  have hgG : ∀ z, χ' (gG z) = hf.map false z := fun z => by
    show χ (ν (r.symm (r.symm z))) = f false z
    rw [hG _ (Subtype.prop _), ← hr, r.apply_symm_apply, ← hr, r.apply_symm_apply]
  have hgΨ : ∀ z, χ' (gΨ z) = Ψ z := fun z => (hΨ z).symm
  have hgΦ : ∀ z, χ' (gΦ z) = Φ z := fun z => by rw [hΦ, ← hr]; rfl
  have hlF : ∀ z : closedPants, (z : ℂ).im ≤ 0 → (gF z : ℂ).im ≤ 0 := fun z hz => by
    simpa [gF] using (hrl _ (hrl _ hz).2).2
  have hlG : ∀ z : closedPants, (z : ℂ).im ≤ 0 → (gG z : ℂ).im ≤ 0 := fun z hz =>
    hνim _ (hrl _ (hrl _ hz).2).2
  have hlΨ : ∀ z : closedPants, (z : ℂ).im ≤ 0 → (gΨ z : ℂ).im ≤ 0 := fun z hz => by
    simpa [gΨ] using hz
  have hlΦ : ∀ z : closedPants, (z : ℂ).im ≤ 0 → (gΦ z : ℂ).im ≤ 0 := fun z hz => by
    have := hνim (mirror (r z)) (by simpa [mirror] using (hrl _ hz).1)
    simpa [gΦ, mirror] using this
  -- the lowest points of the circles
  have νl : ν left = -1 - 2 * Complex.I := by
    rw [hνl _ (by rw [← sub_neg_eq_add]; exact norm_left.le), coe_left]
    ring
  have νr : ν right = 2 - Complex.I / 2 := by
    rw [hνr _ norm_right.le, coe_right]
    ring
  have νo : ν outer = -4 * Complex.I := by
    rw [hνo _ norm_outer.ge, coe_outer]
    ring
  have hm : ∀ {a b : ℂ}, b.re = -a.re → b.im = a.im → mirror a = b := fun h h' =>
    Complex.ext (by simp [mirror, h]) (by simp [mirror, h'])
  have ml : mirror left = right := by
    refine hm ?_ ?_ <;> simp [coe_left, coe_right]
  have mr : mirror right = left := by
    refine hm ?_ ?_ <;> simp [coe_left, coe_right]
  have mo : mirror outer = outer := hm (by simp [coe_outer]) rfl
  have e1 : gF outer = gΨ left := Subtype.ext (by
    show (r.symm (r.symm outer) : ℂ) - 1 = left + 1
    rw [h3', h2', coe_left, coe_right]
    ring)
  have e2 : gF right = gΦ right := Subtype.ext (by
    show (r.symm (r.symm right) : ℂ) - 1 = mirror (ν (mirror (r right)))
    rw [h1', h3', h2, ml, νr, coe_left]
    exact (hm (by norm_num) (by simp)).symm)
  have e3 : gG left = gΦ left := Subtype.ext (by
    show ν (r.symm (r.symm left)) = mirror (ν (mirror (r left)))
    rw [h2', h1', h3, mo, νo]
    exact (hm (by simp) rfl).symm)
  have e4 : gG outer = gΨ right := Subtype.ext (by
    show ν (r.symm (r.symm outer)) = right + 1
    rw [h3', h2', νr, coe_right]
    ring)
  have e5 : gΨ outer = gΦ outer := Subtype.ext (by
    show (outer : ℂ) + 1 = mirror (ν (mirror (r outer)))
    rw [h1, mr, νl, coe_outer]
    exact (hm (by simp) (by simp)).symm)
  have e6 : gF left = gG right := Subtype.ext (by
    show (r.symm (r.symm left) : ℂ) - 1 = ν (r.symm (r.symm right))
    rw [h1', h2', h1', h3', νl, coe_outer]
    ring)
  have hl : Ψ left = hf.map true outer := by rw [← hgΨ, ← e1, hgF]
  have hr' : Ψ right = hf.map false outer := by rw [← hgΨ, ← e4, hgG]
  have ho : Ψ outer = Φ outer := by rw [← hgΨ, e5, hgΦ]
  have hFR : hf.map true right = Φ right := by rw [← hgF, e2, hgΦ]
  have hGL : hf.map false left = Φ left := by rw [← hgG, e3, hgΦ]
  have hFG := (hf.isNext true).right_eq
  have hc : Φ left = Φ right := by rw [← hGL, ← hFR]; exact hFG.symm
  have hlo : ∀ t, (leftOuter t : ℂ).im ≤ 0 := fun t => by
    rw [(leftOuter_re_im t).2]
    linarith [t.2.1]
  have hro : ∀ t, (rightOuter t : ℂ).im ≤ 0 := fun t => by
    rw [(rightOuter_re_im t).2]
    linarith [t.2.1]
  have hlr : ∀ t, (leftRight t : ℂ).im ≤ 0 := fun t => by
    rw [leftRight_im]
    norm_num
  have hρ' : ∀ {z : ℂ}, z ∈ sphere 0 2 ∪ sphere (-1) (1 / 2) ∪ sphere 1 (1 / 2) →
      ρ z = boundaryTurn z := fun hz =>
    hρt (BordismPresentation.GenusZero.pants_boundary_eq.ge hz)
  have hρ0 : ∀ {z : ℂ}, ‖z‖ = 2 → ρ z = 1 - conj z / 4 := fun {z} hz => by
    rw [hρ' (by simp [hz])]
    exact ((BordismPresentation.GenusZero.boundaryTurn_circles z).2.2 hz).1
  have hρ1 : ∀ {z : ℂ}, ‖z - 1‖ = 1 / 2 → ρ z = z - 2 ∧ ‖ρ z + 1‖ = 1 / 2 := fun {z} hz => by
    rw [hρ' (.inr (mem_sphere_iff_norm.2 hz))]
    exact (BordismPresentation.GenusZero.boundaryTurn_circles z).1 hz
  have hρ2 : ∀ {z : ℂ}, ‖z + 1‖ = 1 / 2 → ρ z = -4 * conj (z + 1) ∧ ‖ρ z‖ = 2 := fun {z} hz => by
    rw [hρ' (.inl (.inr (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))))]
    exact (BordismPresentation.GenusZero.boundaryTurn_circles z).2.1 hz
  have hloop : ∀ t, ‖(rightLoop t : ℂ) - 1‖ = 1 / 2 := fun t => by
    rw [rightLoop, arc_apply, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_right
  refine ⟨hl, hr', ho, hc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P₁, l₁, k₁⟩ := exists_isLow hgF hlF hro e2 e1 hFG rfl
    obtain ⟨P₂, l₂, k₂⟩ := exists_isLow hgG hlG hlo e3 e4 rfl rfl
    obtain ⟨P₃, l₃, k₃⟩ := exists_isLow hgΨ hlΨ hlo rfl e5 hl ho
    obtain ⟨P₄, l₄, k₄⟩ := exists_isLow hgΦ hlΦ hro rfl rfl rfl rfl
    obtain ⟨P₅, l₅, k₅⟩ := exists_isLow hgΦ hlΦ hlo rfl rfl hc rfl
    obtain ⟨P₆, l₆, k₆⟩ := exists_isLow hgΨ hlΨ hro rfl e5 hr' ho
    have a1 := (hgΨ left).trans hl
    have a2 := hgΦ right
    have a3 := (hgΦ left).trans hc
    have a4 := hgΦ outer
    have a5 := (hgΨ right).trans hr'
    have b2 := a2.trans (hFR.symm.trans hFG)
    have b3 := (hgΦ left).trans hGL.symm
    rw [crossing, k₁ b2 a1, k₂ b3 a5, k₃ a1 a4, k₄ a2 a4, k₅ a3 a4, k₆ a5 a4]
    simp only [← mapClass_symm]
    rw [l₁.symm.eq (l₃.trans l₄.symm), l₂.eq (l₅.trans l₆.symm), mapClass_trans χ' a1 a4 b2,
      mapClass_trans χ' b3 a4 a5]
    exact mapClass_trans_congr (hFG.symm.trans hFR)
  · obtain ⟨P₁, l₁, k₁⟩ := exists_isLow hgG hlG hro e6.symm e4 (hf.isNext false).right_eq rfl
    obtain ⟨P₂, l₂, k₂⟩ := exists_isLow hgF hlF hlo rfl e1 rfl rfl
    obtain ⟨P₃, l₃, k₃⟩ := exists_isLow hgΨ hlΨ hlr rfl rfl hl hr'
    have a1 := (hgΨ left).trans hl
    have a5 := (hgΨ right).trans hr'
    rw [crossing, k₁ (hgF left) a5, k₂ (hgF left) a1, k₃ a1 a5, ← mapClass_symm, ← mapClass_symm,
      ← mapClass_trans χ' a5 (hgF left) a1, (l₁.symm.trans l₂).eq l₃.symm]
  · obtain ⟨P₁, l₁, k₁⟩ := exists_isLow hgF hlF hro e2 e1 hFR rfl
    obtain ⟨P₃, l₃, k₃⟩ := exists_isLow hgΨ hlΨ hlo rfl e5 hl ho
    obtain ⟨P₄, l₄, k₄⟩ := exists_isLow hgΦ hlΦ hro rfl rfl rfl rfl
    have a1 := (hgΨ left).trans hl
    have a2 := hgΦ right
    have a4 := hgΦ outer
    have hR : mapClass (hf.map true) hFR hFR (classOf rightLoop) =
        mapClass Φ rfl rfl (classOf rightLoop) :=
      congrArg classOf (Path.ext (funext fun t => by
        have hz := hloop t
        obtain ⟨h1, n1⟩ := hρ1 hz
        obtain ⟨h2, n2⟩ := hρ2 n1
        have h0 : ρ (ρ (ρ (rightLoop t))) = rightLoop t := by
          rw [hρ0 n2, h2, h1]
          simp [map_ofNat]
          ring
        have hm1 : mirror (ρ (rightLoop t)) - 1 = -conj (rightLoop t - 1 : ℂ) := by
          rw [h1, mirror]
          simp [map_ofNat]
          ring
        have hχ' : χ (rightLoop t - 2 - 1) = f true (rightLoop t) := by
          rw [← h1, hF _ (hρb.mapsTo (rightLoop t).2), h0]
        show f true (rightLoop t) = Φ (rightLoop t)
        rw [hΦ, hνr _ (by rw [hm1, norm_neg, Complex.norm_conj, hz]), ← hχ', h1]
        congr 1
        simp [mirror, map_ofNat]
        ring))
    rw [rightTail, rightTail, mapClass_trans _ _ hFR, mapClass_trans _ _ hFR, mapClass_symm, hR,
      mapClass_trans Φ _ rfl, mapClass_trans Φ _ rfl, mapClass_symm, k₁ a2 a1, k₃ a1 a4, k₄ a2 a4,
      l₁.eq (l₄.trans l₃.symm), mapClass_trans χ' a2 a4 a1, mapClass_symm]
    simp only [Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
      Path.Homotopic.Quotient.trans_assoc]
  · rw [rim, ← mapClass_symm]
    refine congrArg classOf (Path.ext (funext fun t => ?_))
    show Ψ (rightLoop t) = f false (outerLoop (unitInterval.symm t))
    have hz := hloop t
    rw [hΨ, ← hνr _ hz.le, hG _ (rightLoop t).2, (hρ2 (hρ1 hz).2).1, (hρ1 hz).1]
    congr 1
    have he : Complex.exp ((2 * Real.pi * (1 - t : ℝ) : ℝ) * Complex.I) =
        conj (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
      rw [← Complex.exp_conj, ← one_mul (Complex.exp (conj _)), ← exp_two_pi, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [rightLoop, outerLoop, arc_apply, arc_apply, unitInterval.coe_symm_eq, he, coe_right,
      coe_outer]
    simp [map_ofNat]
    ring

end AdditionalLemmas.Lego
