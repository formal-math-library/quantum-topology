/-
Tests for `Canon.Knot.KnotIsotopy`: isotopies between knots given as subsets of a manifold.
-/
import Canon.Knot.KnotIsotopy
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyModels
import Canon.Lemmas.Knot.NonLinkCurves
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TrefoilKnotted

noncomputable section

namespace Knot

namespace KnotIsotopySanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The curves of an isotopy -/

/-- At every time of `[1, 2]` the curve of an isotopy has period `2π`: the map is defined on the
product of the circle with the interval. -/
theorem IsKnotIsotopy.periodic {K₁ K₂ : Set M} {F : ℝ → ℝ → M} (h : IsKnotIsotopy I K₁ K₂ F)
    {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) (x : ℝ) : F (x + 2 * Real.pi) t = F x t := by
  obtain ⟨L, hL⟩ := h.2.1 t ht
  have := L.periodic 0 x
  rw [hL] at this
  exact this

/-- At every time of `[1, 2]` the curve of an isotopy is injective on the circle: two parameters
with the same image differ by a multiple of `2π`. -/
theorem IsKnotIsotopy.injective {K₁ K₂ : Set M} {F : ℝ → ℝ → M} (h : IsKnotIsotopy I K₁ K₂ F)
    {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) {x y : ℝ} (hxy : F x t = F y t) :
    ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  obtain ⟨L, hL⟩ := h.2.1 t ht
  have h1 : L 0 x = L 0 y := by rw [hL]; exact hxy
  exact (L.injective h1).2

/-- At every time of `[1, 2]` the curve of an isotopy is an immersion: its differential vanishes
nowhere. -/
theorem IsKnotIsotopy.mfderiv_ne_zero {K₁ K₂ : Set M} {F : ℝ → ℝ → M}
    (h : IsKnotIsotopy I K₁ K₂ F) {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) (x : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun x => F x t) x ≠ 0 := by
  obtain ⟨L, hL⟩ := h.2.1 t ht
  rw [← hL]
  exact L.mfderiv_ne_zero 0 x

/-- The two knots are determined by the isotopy: they are the images of its curves at the times
`1` and `2`. -/
theorem IsKnotIsotopy.eq_of_eq {K₁ K₂ K₁' K₂' : Set M} {F : ℝ → ℝ → M}
    (h : IsKnotIsotopy I K₁ K₂ F) (h' : IsKnotIsotopy I K₁' K₂' F) : K₁ = K₁' ∧ K₂ = K₂' :=
  ⟨h.2.2.1.symm.trans h'.2.2.1, h.2.2.2.symm.trans h'.2.2.2⟩

/-- The sets joined by an isotopy are knots: each is the image of a parametrized knot. -/
theorem IsKnotIsotopy.exists_carrier_eq {K₁ K₂ : Set M} {F : ℝ → ℝ → M}
    (h : IsKnotIsotopy I K₁ K₂ F) :
    (∃ L : Link I M 1, L.carrier = K₁) ∧ ∃ L : Link I M 1, L.carrier = K₂ := by
  obtain ⟨L, hL⟩ := h.2.1 1 ⟨le_rfl, by norm_num⟩
  obtain ⟨L', hL'⟩ := h.2.1 2 ⟨by norm_num, le_rfl⟩
  refine ⟨⟨L, ?_⟩, ⟨L', ?_⟩⟩
  · rw [Link.carrier_eq_range, hL]
    exact h.2.2.1
  · rw [Link.carrier_eq_range, hL']
    exact h.2.2.2

/-- Only the values at the times of `[1, 2]` matter: a map that agrees with an isotopy at these
times is an isotopy between the same knots. -/
theorem IsKnotIsotopy.congr {K₁ K₂ : Set M} {F G : ℝ → ℝ → M} (h : IsKnotIsotopy I K₁ K₂ F)
    (hFG : ∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2, G x t = F x t) : IsKnotIsotopy I K₁ K₂ G := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  refine ⟨h.1.congr fun p hp => hFG p.1 p.2 hp.2, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := h.2.1 t ht
    exact ⟨L, hL.trans (funext fun x => (hFG x t ht).symm)⟩
  · rw [← h.2.2.1]
    exact congrArg Set.range (funext fun x => hFG x 1 h1)
  · rw [← h.2.2.2]
    exact congrArg Set.range (funext fun x => hFG x 2 h2)

/-! ### Isotopies and smooth families of knots -/

/-- A smooth family of parametrized knots, read between two of its members, is an isotopy between
their images: the member with parameter `a` sits at the time `1` and the one with parameter `b`
at the time `2`. -/
theorem isKnotIsotopy_of_isSmoothFamily {G : ℝ → Link I M 1} (hG : Link.IsSmoothFamily G)
    (a b : ℝ) :
    IsKnotIsotopy I (G a).carrier (G b).carrier fun x t => G (a + (t - 1) * (b - a)) 0 x := by
  refine ⟨?_, fun t _ => ⟨G (a + (t - 1) * (b - a)), rfl⟩, ?_, ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ => (a + (p.2 - 1) * (b - a), p.1) :=
      ((contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)).contMDiff.comp
        contMDiff_snd).prodMk contMDiff_fst
    exact ((hG 0).comp h).contMDiffOn
  · rw [Link.carrier_eq_range]
    simp
  · rw [Link.carrier_eq_range]
    have : a + ((2 : ℝ) - 1) * (b - a) = b := by ring
    simp only [this]

/-- The constant isotopy: every knot is joined to itself by the isotopy that does not move. -/
theorem isKnotIsotopy_const (L : Link I M 1) :
    IsKnotIsotopy I L.carrier L.carrier fun x _ => L 0 x := by
  have h := isKnotIsotopy_of_isSmoothFamily (Link.isSmoothFamily_const L) 0 0
  exact h

/-- The curves of an isotopy at the times `1` and `2` are isotopic parametrized knots. -/
theorem IsKnotIsotopy.exists_isotopic {K₁ K₂ : Set M} {F : ℝ → ℝ → M}
    (h : IsKnotIsotopy I K₁ K₂ F) :
    ∃ L L' : Link I M 1, (L 0 = fun x => F x 1) ∧ (L' 0 = fun x => F x 2) ∧ L.IsotopicB L' := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  classical
  let G : ℝ → Link I M 1 := fun u =>
    if hu : u ∈ Set.Icc (1 : ℝ) 2 then Classical.choose (h.2.1 u hu)
    else Classical.choose (h.2.1 1 h1)
  have hG : ∀ u (hu : u ∈ Set.Icc (1 : ℝ) 2), G u 0 = fun x => F x u := by
    intro u hu
    simp only [G, dif_pos hu]
    exact Classical.choose_spec (h.2.1 u hu)
  refine ⟨G 1, G 2, hG 1 h1, hG 2 h2, ?_⟩
  refine Link.isotopic_of_contMDiffOn_family (J := Set.Icc (1 : ℝ) 2) Set.ordConnected_Icc
    (fun i => ?_) h1 h2
  have hswap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => (p.2, p.1) := contMDiff_snd.prodMk contMDiff_fst
  have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => F p.2 p.1)
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) :=
    h.1.comp hswap.contMDiffOn fun p hp => ⟨Set.mem_univ _, hp.1⟩
  refine hcomp.congr fun p hp => ?_
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact congrFun (hG p.1 hp.1) p.2

/-- **Isotopies between knots and isotopy of parametrized knots.** Two subsets of a manifold are
joined by an isotopy exactly when they are the images of two isotopic parametrized knots. -/
theorem exists_isKnotIsotopy_iff {K₁ K₂ : Set M} :
    (∃ F, IsKnotIsotopy I K₁ K₂ F) ↔
      ∃ L L' : Link I M 1, L.carrier = K₁ ∧ L'.carrier = K₂ ∧ L.IsotopicB L' := by
  constructor
  · rintro ⟨F, h⟩
    obtain ⟨L, L', hL, hL', hiso⟩ := IsKnotIsotopy.exists_isotopic h
    refine ⟨L, L', ?_, ?_, hiso⟩
    · rw [Link.carrier_eq_range, hL]
      exact h.2.2.1
    · rw [Link.carrier_eq_range, hL']
      exact h.2.2.2
  · rintro ⟨L, L', rfl, rfl, G, hG, rfl, rfl⟩
    exact ⟨_, isKnotIsotopy_of_isSmoothFamily hG 0 1⟩

/-- An isotopy run backwards is an isotopy from the second knot to the first. -/
theorem IsKnotIsotopy.symm {K₁ K₂ : Set M} {F : ℝ → ℝ → M} (h : IsKnotIsotopy I K₁ K₂ F) :
    IsKnotIsotopy I K₂ K₁ fun x t => F x (3 - t) := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => (p.1, 3 - p.2) :=
    contMDiff_fst.prodMk ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)
  refine ⟨h.1.comp hmap.contMDiffOn fun p hp => ⟨Set.mem_univ _, ?_⟩, fun t ht => ?_, ?_, ?_⟩
  · constructor <;> [linarith [hp.2.2]; linarith [hp.2.1]]
  · exact h.2.1 (3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have : (3 : ℝ) - 1 = 2 := by norm_num
    simp only [this]
    exact h.2.2.2
  · have : (3 : ℝ) - 2 = 1 := by norm_num
    simp only [this]
    exact h.2.2.1

end General

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Knots in a normed space -/

/-- The straight push: a knot of a normed space is joined to its translate by the vector `v` by
the isotopy that moves every point along `v` at constant speed. -/
theorem isKnotIsotopy_translate (L : Link 𝓘(ℝ, V) V 1) (v : V) :
    IsKnotIsotopy 𝓘(ℝ, V) L.carrier (L.translate v).carrier fun x t => L 0 x + (t - 1) • v := by
  refine ⟨contMDiffOn_prod_of_contDiff ?_ _, fun t _ => ⟨L.translate ((t - 1) • v), rfl⟩, ?_, ?_⟩
  · exact ((L.contDiff 0).comp contDiff_fst).add
      ((contDiff_snd.sub contDiff_const).smul contDiff_const)
  · rw [Link.carrier_eq_range]
    simp
  · rw [Link.carrier_eq_range]
    refine congrArg Set.range (funext fun x => ?_)
    show L 0 x + ((2 : ℝ) - 1) • v = L 0 x + v
    norm_num

/-- **Knots as subsets and unoriented knots.** The images of two parametrized knots of a normed
space are joined by an isotopy exactly when the two are equivalent as unoriented knots: isotopic
after, possibly, a reversal of the parametrization. -/
theorem exists_isKnotIsotopy_carrier_iff (L L' : Link 𝓘(ℝ, V) V 1) :
    (∃ F, IsKnotIsotopy 𝓘(ℝ, V) L.carrier L'.carrier F) ↔ L.UnorientedEquivalent L' := by
  rw [exists_isKnotIsotopy_iff]
  constructor
  · rintro ⟨L₁, L₂, h1, h2, hiso⟩
    exact ((Link.unorientedEquivalent_of_carrier_eq L L₁ h1.symm).trans
      hiso.equivalent.unorientedEquivalent).trans (Link.unorientedEquivalent_of_carrier_eq L₂ L' h2)
  · intro h
    rcases Link.unorientedEquivalent_iff.1 h with h | h
    · exact ⟨L, L', rfl, rfl, h⟩
    · exact ⟨L.reverse, L', Link.carrier_reverse L, rfl, h⟩

/-- Being joined by an isotopy is a transitive relation on the knots of a normed space, although
an isotopy from the second knot to the third need not start with the parametrization at which
an isotopy from the first to the second ends. -/
theorem exists_isKnotIsotopy_trans {K₁ K₂ K₃ : Set V} {F G : ℝ → ℝ → V}
    (h : IsKnotIsotopy 𝓘(ℝ, V) K₁ K₂ F) (h' : IsKnotIsotopy 𝓘(ℝ, V) K₂ K₃ G) :
    ∃ F', IsKnotIsotopy 𝓘(ℝ, V) K₁ K₃ F' := by
  obtain ⟨L₁, L₂, rfl, rfl, h12⟩ := exists_isKnotIsotopy_iff.1 ⟨F, h⟩
  obtain ⟨L₂', L₃, h2, rfl, h23⟩ := exists_isKnotIsotopy_iff.1 ⟨G, h'⟩
  rw [exists_isKnotIsotopy_carrier_iff]
  exact (h12.equivalent.unorientedEquivalent.trans
    (Link.unorientedEquivalent_of_carrier_eq L₂ L₂' h2.symm)).trans
    h23.equivalent.unorientedEquivalent

/-- In a finite-dimensional normed space two knots joined by an isotopy are carried one to the
other by a homeomorphism of the whole space. -/
theorem IsKnotIsotopy.exists_homeomorph_image_eq [FiniteDimensional ℝ V] {K₁ K₂ : Set V}
    {F : ℝ → ℝ → V} (h : IsKnotIsotopy 𝓘(ℝ, V) K₁ K₂ F) : ∃ φ : V ≃ₜ V, φ '' K₁ = K₂ := by
  obtain ⟨L, L', rfl, rfl, hiso⟩ := exists_isKnotIsotopy_iff.1 ⟨F, h⟩
  exact hiso.exists_homeomorph_image_carrier

end NormedSpace

section Space

/-! ### Examples and non-examples in `ℝ³` -/

/-- The plane circle is lifted to the height `1` by an isotopy: the circle at the time `t` lies
at the height `t - 1`. -/
theorem isKnotIsotopy_lift_unknot :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier
      (unknot.translate !₂[0, 0, 1]).carrier fun x t => unknotCurve x + (t - 1) • !₂[0, 0, 1] :=
  isKnotIsotopy_translate unknot !₂[0, 0, 1]

/-- The lifted circle is another subset than the plane circle. -/
theorem carrier_translate_unknot_ne :
    (unknot.translate !₂[0, 0, 1]).carrier ≠ unknot.carrier := by
  intro h
  have hmem : (unknot.translate !₂[0, 0, 1]) 0 0 ∈ unknot.carrier := by
    rw [← h, Link.carrier_eq_range]
    exact ⟨0, rfl⟩
  rw [Link.carrier_eq_range] at hmem
  obtain ⟨s, hs⟩ := hmem
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hs
  have h3 : (unknotCurve s + (0 : ℝ) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) 2 =
      (unknotCurve 0 + (1 : ℝ) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) 2 := by
    rw [zero_smul, add_zero, one_smul]
    exact h2
  rw [unknotCurve_add_smul_apply_two, unknotCurve_add_smul_apply_two] at h3
  exact zero_ne_one h3

/-- The isotopy that does not move is not an isotopy from the plane circle to the lifted circle:
the second knot is the image of the last curve. -/
theorem not_isKnotIsotopy_const_lift :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier
      (unknot.translate !₂[0, 0, 1]).carrier fun x _ => unknotCurve x := by
  intro h
  exact carrier_translate_unknot_ne
    (IsKnotIsotopy.eq_of_eq (isKnotIsotopy_const unknot) h).2.symm

/-- The isotopy that does not move does not join the plane circle to the whole space: the second
set is the image of the last curve, not just a set that contains it. -/
theorem not_isKnotIsotopy_const_univ :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier Set.univ
      fun x _ => unknotCurve x := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Set.range fun x => unknotCurve x := by
    rw [h.2.2.2]
    exact Set.mem_univ _
  obtain ⟨x, hx⟩ := h0
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hx
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hx
  simp only [unknotCurve] at h1 h2
  have h3 := Real.sin_sq_add_cos_sq x
  simp at h1 h2
  rw [h1, h2] at h3
  norm_num at h3

/-- The lift run backwards, which begins at the lifted circle and ends at the plane circle, is
not an isotopy from the plane circle to the lifted circle: the first knot sits at the time `1`
and the second at the time `2`. -/
theorem not_isKnotIsotopy_lift_backwards :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier
      (unknot.translate !₂[0, 0, 1]).carrier
      fun x t => unknotCurve x + (3 - t - 1) • !₂[0, 0, 1] := by
  intro h
  have h' := IsKnotIsotopy.symm isKnotIsotopy_lift_unknot
  exact carrier_translate_unknot_ne (IsKnotIsotopy.eq_of_eq h' h).1

/-- Values at times outside `[1, 2]` play no part: the map that is the plane circle at the times
of `[1, 2]` and the constant `0` at all other times is an isotopy from the plane circle to
itself. -/
theorem isKnotIsotopy_unknot_junk :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier unknot.carrier
      fun x t => if 1 ≤ t ∧ t ≤ 2 then unknotCurve x else 0 := by
  refine IsKnotIsotopy.congr (isKnotIsotopy_const unknot) fun x t ht => ?_
  exact if_pos ht

/-- The circles of radius `|t - 3/2|` about the origin do not form an isotopy, whatever the two
sets: at the time `3/2` the circle has shrunk to a point, and a constant map is no embedding. -/
theorem not_isKnotIsotopy_collapse (K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K₁ K₂
      fun x t => (t - 3 / 2) • unknotCurve x := by
  intro h
  obtain ⟨L, hL⟩ := h.2.1 (3 / 2) ⟨by norm_num, by norm_num⟩
  apply Link.apply_zero_ne_apply_one L
  rw [hL]
  simp

/-- The circles of radius `t - 1` do not form an isotopy either: the curve at the first time
`1` is constant.  The times `1` and `2` themselves belong to the isotopy. -/
theorem not_isKnotIsotopy_collapse_start (K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K₁ K₂
      fun x t => (t - 1) • unknotCurve x := by
  intro h
  obtain ⟨L, hL⟩ := h.2.1 1 ⟨le_rfl, by norm_num⟩
  apply Link.apply_zero_ne_apply_one L
  rw [hL]
  simp

/-- Nor do the circles of radius `2 - t`: the curve at the last time `2` is constant. -/
theorem not_isKnotIsotopy_collapse_end (K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K₁ K₂
      fun x t => (2 - t) • unknotCurve x := by
  intro h
  obtain ⟨L, hL⟩ := h.2.1 2 ⟨by norm_num, le_rfl⟩
  apply Link.apply_zero_ne_apply_one L
  rw [hL]
  simp

/-- The plane circle run through twice, at every time, is not an isotopy: its curves are smooth
immersions of the circle, but they are not injective, so they are no embeddings. -/
theorem not_isKnotIsotopy_doubleCircle (K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K₁ K₂ fun x _ => doubleCircleCurve x := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hval : doubleCircleCurve (0 + Real.pi) = doubleCircleCurve 0 := doubleCircleCurve_add_pi 0
  obtain ⟨k, hk⟩ := IsKnotIsotopy.injective h h1 hval
  have hpi := Real.pi_pos
  have hk' : (2 * (k : ℝ) - 1) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.1 hk' with h0 | h0
  · have h2 : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  · exact hpi.ne' h0

/-- A family of plane circles that jumps from the height `0` to the height `1` at the time `3/2`
is not an isotopy, although each of its curves is an embedded circle: the map is not smooth, not
even continuous, in the two variables together. -/
theorem not_isKnotIsotopy_jump (K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K₁ K₂
      fun x t => unknotCurve x + (if t < 3 / 2 then (0 : ℝ) else 1) • !₂[0, 0, 1] := by
  intro h
  have hcont := h.1.continuousOn
  have hg : ContinuousOn (fun t : ℝ => if t < 3 / 2 then (0 : ℝ) else 1) (Set.Icc 1 2) := by
    have h1 : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Set.Icc (1 : ℝ) 2) :=
      (Continuous.prodMk continuous_const continuous_id).continuousOn
    have h2 := hcont.comp h1 fun t ht => ⟨Set.mem_univ _, ht⟩
    have h3 : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (h3.comp_continuousOn h2).congr fun t _ =>
      (unknotCurve_add_smul_apply_two 0 _).symm
  have hivt := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hg
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (if (1 : ℝ) < 3 / 2 then (0 : ℝ) else 1)
      (if (2 : ℝ) < 3 / 2 then (0 : ℝ) else 1) := by
    norm_num
  obtain ⟨t, -, ht⟩ := hivt hmem
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- **The trefoil is knotted.** No isotopy joins the trefoil curve to the plane circle. -/
theorem not_exists_isKnotIsotopy_leftTrefoil_unknot :
    ¬ ∃ F, IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) leftTrefoil.carrier unknot.carrier F := by
  rintro ⟨F, h⟩
  obtain ⟨L, L', h1, h2, hiso⟩ := exists_isKnotIsotopy_iff.1 ⟨F, h⟩
  have hc := hiso.coarseEquivalent_carrier
  rw [h1, h2] at hc
  exact not_coarseEquivalent_leftTrefoil_unknot hc

/-- The plane circle and the same circle with the opposite direction are the same knot: as
subsets they are joined by the isotopy that does not move. -/
theorem isKnotIsotopy_unknot_reverse :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknot.carrier unknot.reverse.carrier
      fun x _ => unknotCurve x := by
  rw [Link.carrier_reverse]
  exact isKnotIsotopy_const unknot

end Space

end KnotIsotopySanity

end Knot

end
