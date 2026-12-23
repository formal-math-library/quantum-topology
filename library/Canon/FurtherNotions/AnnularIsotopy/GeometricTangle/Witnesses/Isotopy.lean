/-
Isotopy of annular tangles in the plane.
-/
import Canon.Lemmas.AnnularIsotopy.TangleOfEquation
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Isotopy of annular tangles in the plane

* `ComparisonTheorems.AnnularIsotopy.Examples.isIsotopic_refl`, `isIsotopic_symm`, `isIsotopic_trans`:
  isotopy is an equivalence relation.
* `ComparisonTheorems.AnnularIsotopy.Examples.map`: the image of a tangle under a diffeomorphism of the
  plane that preserves the annulus and fixes its boundary.
* `ComparisonTheorems.AnnularIsotopy.Examples.exists_isIsotopic_of_isAmbientIsotopyRel`: a tangle is
  isotopic to its image under an isotopy of the plane that preserves the annulus and fixes its
  boundary.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-! ### Isotopies of a region -/

section Region

variable {A : Set ℂ} {H H' : ℝ → ℂ → ℂ}

/-- The constant family at the identity is an isotopy. -/
theorem isIsotopyRelBoundary_id (A : Set ℂ) : IsIsotopyRelBoundary A fun _ z => z :=
  ⟨contDiff_snd.contDiffOn, fun _ _ => rfl, fun _ _ =>
    ⟨bijOn_id A, ⟨id, contDiff_id.contDiffOn, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩

/-- A smooth left inverse of a stage of an isotopy preserves the region. -/
theorem mapsTo_of_leftInvOn {f K : ℂ → ℂ} (hf : BijOn f A A) (hK : LeftInvOn K f A) :
    MapsTo K A A := fun z hz => by
  obtain ⟨w, hw, rfl⟩ := hf.surjOn hz
  rwa [hK hw]

/-- Each stage of an isotopy is smooth on the region. -/
theorem contDiffOn_stage (h : IsIsotopyRelBoundary A H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (H t) A :=
  h.1.comp (g := Function.uncurry H) (f := fun z => (t, z))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨ht, hz⟩

/-- Isotopies are composed stage by stage. -/
theorem isIsotopyRelBoundary_comp (h : IsIsotopyRelBoundary A H) (h' : IsIsotopyRelBoundary A H') :
    IsIsotopyRelBoundary A fun t z => H' t (H t z) := by
  refine ⟨?_, fun z hz => ?_, fun t ht => ?_⟩
  · exact h'.1.comp (g := Function.uncurry H') (f := fun x : ℝ × ℂ => (x.1, H x.1 x.2))
      (contDiff_fst.contDiffOn.prodMk h.1) fun x hx => ⟨hx.1, (h.2.2 x.1 hx.1).1.mapsTo hx.2⟩
  · have h1 : H 0 z = z := h.2.1 hz
    simp only [h1]
    exact h'.2.1 hz
  · obtain ⟨hb, ⟨K, hK, hl⟩, hf⟩ := h.2.2 t ht
    obtain ⟨hb', ⟨K', hK', hl'⟩, hf'⟩ := h'.2.2 t ht
    refine ⟨hb'.comp hb, ⟨K ∘ K', hK.comp hK' (mapsTo_of_leftInvOn hb' hl'), fun z hz => ?_⟩,
      fun z hz => ?_⟩
    · simp only [Function.comp_apply]
      rw [hl' (hb.mapsTo hz), hl hz]
    · have h1 : H t z = z := hf hz
      simp only [h1]
      exact hf' hz

/-- An isotopy is run backwards from its end: the stages `H (1 - t)` after the inverse `K` of the
last stage. -/
theorem isIsotopyRelBoundary_reverse (hA : frontier A ⊆ A) (h : IsIsotopyRelBoundary A H)
    {K : ℂ → ℂ} (hK : ContDiffOn ℝ ∞ K A) (hl : LeftInvOn K (H 1) A) :
    IsIsotopyRelBoundary A fun t z => H (1 - t) (K z) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hKA : MapsTo K A A := mapsTo_of_leftInvOn (h.2.2 1 h1).1 hl
  have hr : ∀ z ∈ A, H 1 (K z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := (h.2.2 1 h1).1.surjOn hz
    rw [hl hw]
  have hKb : BijOn K A A := ⟨hKA, fun z hz w hw hzw => by rw [← hr z hz, hzw, hr w hw],
    fun z hz => ⟨H 1 z, (h.2.2 1 h1).1.mapsTo hz, hl hz⟩⟩
  refine ⟨?_, fun z hz => ?_, fun t ht => ?_⟩
  · exact h.1.comp (g := Function.uncurry H) (f := fun x : ℝ × ℂ => (1 - x.1, K x.2))
      ((contDiff_const.sub contDiff_fst).contDiffOn.prodMk
        (hK.comp contDiff_snd.contDiffOn fun x hx => hx.2))
      fun x hx => ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hKA hx.2⟩
  · simp only [sub_zero]
    exact hr z hz
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨hb, ⟨L, hL, hlL⟩, hf⟩ := h.2.2 (1 - t) ht'
    refine ⟨hb.comp hKb, ⟨H 1 ∘ L, (contDiffOn_stage h h1).comp hL (mapsTo_of_leftInvOn hb hlL),
      fun z hz => ?_⟩, fun z hz => ?_⟩
    · simp only [Function.comp_apply]
      rw [hlL (hKA hz), hr z hz]
    · have h2 : K z = z := by
        have h3 : H 1 z = z := (h.2.2 1 h1).2.2 hz
        have h4 := hl (hA hz)
        rwa [h3] at h4
      simp only [h2]
      exact hf hz

end Region

/-! ### Isotopy is an equivalence relation -/

variable {a b : ShadedObj}

/-- Every tangle is isotopic to itself. -/
theorem isIsotopic_refl (T : GeometricTangle a b) : T.IsIsotopic T :=
  ⟨_, isIsotopyRelBoundary_id _, image_id _⟩

/-- Isotopy of tangles is transitive. -/
theorem isIsotopic_trans {T T' T'' : GeometricTangle a b} (h : T.IsIsotopic T')
    (h' : T'.IsIsotopic T'') : T.IsIsotopic T'' := by
  obtain ⟨H, hH, h1⟩ := h
  obtain ⟨H', hH', h1'⟩ := h'
  refine ⟨_, isIsotopyRelBoundary_comp hH hH', ?_⟩
  rw [← h1', ← h1, image_image]

/-- Isotopy of tangles is symmetric. -/
theorem isIsotopic_symm {T T' : GeometricTangle a b} (h : T.IsIsotopic T') : T'.IsIsotopic T := by
  obtain ⟨H, hH, h1⟩ := h
  obtain ⟨-, ⟨K, hK, hl⟩, -⟩ := hH.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hT : T.curve ⊆ annulus a.weight b.weight := by
    obtain ⟨M, -, hM, -⟩ := T.smooth
    exact hM ▸ inter_subset_right
  refine ⟨_, isIsotopyRelBoundary_reverse (isClosed_annulus _ _).frontier_subset hH hK hl, ?_⟩
  rw [← h1, image_image]
  have h2 : ∀ z ∈ T.curve, H (1 - 1) (K (H 1 z)) = z := fun z hz => by
    rw [hl (hT hz), sub_self]
    exact hH.2.1 (hT hz)
  exact (image_congr h2).trans (image_id' _)

/-! ### Images of tangles under diffeomorphisms of the plane -/

/-- A tangle has a real equation in the annulus near each of its points, whose derivative at a
marked point does not vanish on horizontal vectors. -/
theorem exists_equation (T : GeometricTangle a b) {p : ℂ} (hp : p ∈ T.curve) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      (p ∈ annulusMarks a.weight b.weight → fderiv ℝ g p 1 ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, q ∈ T.curve ↔ q ∈ annulus a.weight b.weight ∧ g q = 0 := by
  obtain ⟨M, hM, hMA, hMf, hMm⟩ := T.smooth
  have key : ∀ g : ℂ → ℝ, (∀ᶠ z in 𝓝 p, z ∈ M ↔ g z = 0) →
      ∀ᶠ q in 𝓝 p, q ∈ T.curve ↔ q ∈ annulus a.weight b.weight ∧ g q = 0 := fun g hg => by
    filter_upwards [hg] with q hq
    rw [← hMA, mem_inter_iff, hq, and_comm]
  by_cases hpm : p ∈ annulusMarks a.weight b.weight
  · obtain ⟨g, hg, hd, hgM⟩ := exists_scalar_of_isSubmersiveOnAt (hMm p hpm)
    exact ⟨g, hg, fun h => hd (by rw [h]; rfl), fun _ => hd, key g hgM⟩
  · obtain ⟨g, hg, hd, hgM⟩ := exists_scalar_of_isSubmanifold hM (hMA.ge hp).1
    exact ⟨g, hg, hd, fun h => absurd h hpm, key g hgM⟩

/-- The curve of a tangle lies in the annulus. -/
theorem curve_subset_annulus (T : GeometricTangle a b) :
    T.curve ⊆ annulus a.weight b.weight := by
  obtain ⟨M, -, hM, -⟩ := T.smooth
  exact hM ▸ inter_subset_right

/-- The curve of a tangle meets the boundary of the annulus in the marked points. -/
theorem curve_inter_frontier (T : GeometricTangle a b) :
    T.curve ∩ frontier (annulus a.weight b.weight) = annulusMarks a.weight b.weight := by
  obtain ⟨M, -, hM, hMf, -⟩ := T.smooth
  rw [← hM, inter_assoc,
    inter_eq_self_of_subset_right (isClosed_annulus a.weight b.weight).frontier_subset, hMf]

/-- A map that fixes the boundary of the annulus has at a marked point the derivative `1` in the
horizontal direction. -/
theorem fderiv_one_of_eqOn_frontier {j k : ℕ} {p : ℂ} {Ψ : ℂ → ℂ} (hΨ : DifferentiableAt ℝ Ψ p)
    (hfr : EqOn Ψ id (frontier (annulus j k))) (hp : p ∈ annulusMarks j k) :
    fderiv ℝ Ψ p 1 = 1 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add p
  have h2 : HasDerivAt (fun t : ℝ => Ψ (p + t)) (fderiv ℝ Ψ p 1) 0 := by
    have h3 : HasFDerivAt Ψ (fderiv ℝ Ψ p) (p + ((0 : ℝ) : ℂ)) := by simpa using hΨ.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_add_mem_frontier hp] with t ht using hfr ht

/-- The smooth maps `Φ` and `Ψ` of the plane are inverse to each other, preserve the region `A` and
fix its boundary. -/
structure IsDiffeoRelBoundary (A : Set ℂ) (Φ Ψ : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  contDiff_inv : ContDiff ℝ ∞ Ψ
  left_inv : Function.LeftInverse Ψ Φ
  right_inv : Function.RightInverse Ψ Φ
  mapsTo : MapsTo Φ A A
  mapsTo_inv : MapsTo Ψ A A
  eqOn : EqOn Φ id (frontier A)

/-- The inverse map fixes the boundary of the region too. -/
theorem IsDiffeoRelBoundary.eqOn_inv {A : Set ℂ} {Φ Ψ : ℂ → ℂ} (h : IsDiffeoRelBoundary A Φ Ψ) :
    EqOn Ψ id (frontier A) := fun z hz => by
  have h1 : Φ z = z := h.eqOn hz
  have h2 := h.left_inv z
  rwa [h1] at h2

/-- The image of a tangle under a diffeomorphism of the plane that preserves the annulus and fixes
its boundary. -/
def map {Φ Ψ : ℂ → ℂ} (h : IsDiffeoRelBoundary (annulus a.weight b.weight) Φ Ψ)
    (T : GeometricTangle a b) : GeometricTangle a b where
  curve := Φ '' T.curve
  smooth := by
    have hmem : ∀ q, q ∈ Φ '' T.curve ↔ Ψ q ∈ T.curve := fun q => by
      rw [image_eq_preimage_of_inverse h.left_inv h.right_inv]
      rfl
    have hA : ∀ q, Ψ q ∈ annulus a.weight b.weight ↔ q ∈ annulus a.weight b.weight := fun q =>
      ⟨fun hq => by simpa [h.right_inv q] using h.mapsTo hq, fun hq => h.mapsTo_inv hq⟩
    refine exists_isSubmanifold_of_equations ?_ ?_
    · rw [← curve_inter_frontier T]
      ext q
      refine and_congr_left fun hq => ?_
      rw [hmem, show Ψ q = q from h.eqOn_inv hq]
    · intro q hq
      rw [hmem] at hq
      obtain ⟨g, hg, hd, hm, hT⟩ := exists_equation T hq
      have hΨ : DifferentiableAt ℝ Ψ q := h.contDiff_inv.differentiable (by simp) q
      have hΦ : DifferentiableAt ℝ Φ (Ψ q) := h.contDiff.differentiable (by simp) _
      have hgΨ : fderiv ℝ (g ∘ Ψ) q = (fderiv ℝ g (Ψ q)).comp (fderiv ℝ Ψ q) :=
        fderiv_comp q (hg.differentiable (by simp) _) hΨ
      refine ⟨g ∘ Ψ, hg.comp h.contDiff_inv, fun h0 => hd ?_, fun hqm => ?_, ?_⟩
      · have h1 : (fderiv ℝ Ψ q).comp (fderiv ℝ Φ (Ψ q)) = ContinuousLinearMap.id ℝ ℂ := by
          have h2 : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ q).comp (fderiv ℝ Φ (Ψ q))) (Ψ q) := by
            refine HasFDerivAt.comp (Ψ q) ?_ hΦ.hasFDerivAt
            rw [h.right_inv q]
            exact hΨ.hasFDerivAt
          rw [h.left_inv.comp_eq_id] at h2
          exact h2.unique (hasFDerivAt_id _)
        rw [← (fderiv ℝ g (Ψ q)).comp_id, ← h1, ← ContinuousLinearMap.comp_assoc, ← hgΨ, h0,
          ContinuousLinearMap.zero_comp]
      · have hqf := annulusMarks_subset_frontier hqm
        have hΨq : Ψ q = q := h.eqOn_inv hqf
        rw [hgΨ, ContinuousLinearMap.comp_apply, fderiv_one_of_eqOn_frontier hΨ h.eqOn_inv hqm]
        exact hm (by rwa [hΨq])
      · filter_upwards [hΨ.continuousAt.eventually hT] with z hz
        rw [hmem, hz, hA, Function.comp_apply]
  shaded := by
    obtain ⟨s, ⟨hs, hcl⟩, ha, hb⟩ := T.shaded
    have hinj : Function.Injective Φ := h.left_inv.injective
    have h0 : (0 : ℂ) ∈ frontier (annulus a.weight b.weight) := by
      rw [mem_frontier_annulus]
      refine Or.inr ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩
      rw [Complex.zero_re]
      positivity
    have h1 : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ frontier (annulus a.weight b.weight) := by
      rw [mem_frontier_annulus]
      have h2 : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
      refine Or.inl ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, Or.inl (by norm_num)⟩
      · simp only
        nlinarith
      · simp only
        linarith
    refine ⟨s ∘ Ψ, ⟨hs.comp h.contDiff_inv.continuous.continuousOn fun z hz => ?_, ?_⟩, ?_, ?_⟩
    · refine ⟨h.mapsTo_inv hz.1, fun hz' => hz.2 ⟨Ψ z, hz', h.right_inv z⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ c
      refine closure_mono ?_ (image_closure_subset_closure_image h.contDiff.continuous
        (mem_image_of_mem Φ (hcl p hp c)))
      rintro _ ⟨q, ⟨⟨hqA, hqT⟩, hq⟩, rfl⟩
      exact ⟨⟨h.mapsTo hqA, fun hq' => hqT (hinj.mem_set_image.1 hq')⟩, by
        rw [Function.comp_apply, h.left_inv, hq]⟩
    · rw [Function.comp_apply, show Ψ 0 = 0 from h.eqOn_inv h0, ha]
    · rw [Function.comp_apply, show Ψ ⟨-1 / 2, -1 / 2⟩ = ⟨-1 / 2, -1 / 2⟩ from h.eqOn_inv h1, hb]
  isCompact := T.isCompact.image h.contDiff.continuous

/-! ### Isotopies of the plane -/

/-- An isotopy of the plane that preserves a region and fixes its boundary is an isotopy of the
region. -/
theorem isIsotopyRelBoundary_of_isAmbientIsotopyRel {A : Set ℂ} {H : ℝ → ℂ → ℂ}
    (h : IsotopyExtension.IsAmbientIsotopyRel A H) : IsIsotopyRelBoundary A H := by
  refine ⟨h.1.contDiffOn, fun z _ => h.2.1 z, fun t _ => ?_⟩
  obtain ⟨⟨K, hK, hl, hr⟩, hf, hA, hA'⟩ := h.2.2 t
  refine ⟨⟨hA, hl.injective.injOn, fun z hz => ⟨K z, ?_, hr z⟩⟩,
    ⟨K, hK.contDiffOn, fun z _ => hl z⟩, hf⟩
  by_contra h1
  have h2 := hA' h1
  rw [hr z] at h2
  exact h2 hz

/-- A tangle is isotopic to its image under an isotopy of the plane that preserves the annulus and
fixes its boundary. -/
theorem exists_isIsotopic_of_isAmbientIsotopyRel (T : GeometricTangle a b) {H : ℝ → ℂ → ℂ}
    (h : IsotopyExtension.IsAmbientIsotopyRel (annulus a.weight b.weight) H) :
    ∃ T' : GeometricTangle a b, T'.curve = H 1 '' T.curve ∧ T.IsIsotopic T' := by
  obtain ⟨⟨K, hK, hl, hr⟩, hf, hA, hA'⟩ := h.2.2 1
  have hΦ : IsDiffeoRelBoundary (annulus a.weight b.weight) (H 1) K :=
    { contDiff := h.1.comp (contDiff_const.prodMk contDiff_id)
      contDiff_inv := hK
      left_inv := hl
      right_inv := hr
      mapsTo := hA
      mapsTo_inv := fun z hz => by
        by_contra h1
        have h2 := hA' h1
        rw [hr z] at h2
        exact h2 hz
      eqOn := hf }
  exact ⟨map hΦ T, rfl, H, isIsotopyRelBoundary_of_isAmbientIsotopyRel h, rfl⟩

end ComparisonTheorems.AnnularIsotopy.Examples
