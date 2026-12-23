/-
The lens spaces as double coverings of the 3-sphere branched along Schubert's normal form.
-/
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.TwoBridgeCover.SlopeArcs

/-!
# The double covering branched along Schubert's normal form

For coprime `p ≥ 1` and `q` with `q` odd, the lens space `L(p, q)` is a double covering of the
3-sphere branched along the four arcs of Schubert's normal form of slope `(q, p)`.

Nothing here uses the definition of two-bridge knots.

## Main results

* `ComplementaryLemmas.TwoBridge.exists_isDoubleBranchedCover_arcs`
-/

open Metric Set Function Knot.PillowLink Knot.TwoBridgeCover Manifold3

noncomputable section

namespace ComplementaryLemmas.TwoBridge

/-- The four arcs of Schubert's normal form are two chords in the upper ball and two arcs of slope
`(q, p)` in the lower one. -/
theorem arcs_eq (p : ℕ) (q : ℤ) : arcs p q = upper '' ballChords ∪ lower '' slopeArcs q p := by
  have hcase : ∀ {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ)
      (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), z.1 = pillowPoint ε x y ↔
        hemisphere ε hε (innerPillow (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y))) = z :=
    fun hε x y z => by
      rw [Subtype.ext_iff, coe_hemisphere_innerPillow, eq_comm]
      rfl
  rw [← slopeArcs_one_zero]
  ext z
  constructor
  · rintro ⟨t, ht, c, hc, h | h⟩
    · exact Or.inl ⟨_, ⟨t, ht, c, hc, rfl⟩, by simpa using (hcase (one_pow 2) t c z).1 h⟩
    · exact Or.inr ⟨_, ⟨t, ht, c, hc, rfl⟩,
        by simpa using (hcase neg_one_sq (q * t) (p * t + c) z).1 h⟩
  · rintro (⟨_, ⟨t, ht, c, hc, rfl⟩, h⟩ | ⟨_, ⟨t, ht, c, hc, rfl⟩, h⟩)
    · exact ⟨t, ht, c, hc, Or.inl ((hcase (one_pow 2) t c z).2 (by simpa using h))⟩
    · exact ⟨t, ht, c, hc,
        Or.inr ((hcase neg_one_sq (q * t) (p * t + c) z).2 (by simpa using h))⟩

/-- The suspension of a homeomorphism of the 2-sphere: a homeomorphism of the 3-sphere that is its
cone on either hemisphere. -/
theorem exists_suspension
    (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, H (upper x) = upper (Homeomorph.SphereCone.coneHomeomorph G x)) ∧
        ∀ x, H (lower x) = lower (Homeomorph.SphereCone.coneHomeomorph G x) := by
  have hb : ∀ (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (q),
      Homeomorph.SphereCone.coneHomeomorph G (toBall q) = toBall (G q) := fun G q =>
    Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 q.2))
  set C := Homeomorph.SphereCone.coneHomeomorph G
  have hk : KeepsBoundary C := fun q => ⟨_, hb G q⟩
  have hk' : KeepsBoundary C.symm := fun q =>
    ⟨G.symm q, by rw [Homeomorph.symm_apply_eq, hb, G.apply_symm_apply]⟩
  have hc : Continuous (glueFun C C) :=
    (continuous_glueFun (T := Unit) (E := fun _ => C) (E' := fun _ => C)
      (C.continuous.comp continuous_snd) (C.continuous.comp continuous_snd) (fun _ => hk)
      fun _ _ => rfl).comp (Continuous.prodMk_right ())
  refine ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hc, bijective_iff_has_inverse.2
    ⟨glueFun C.symm C.symm, glueFun_glueFun hk (fun _ => rfl) hk' (fun _ => rfl)
      C.symm_apply_apply C.symm_apply_apply, glueFun_glueFun hk' (fun _ => rfl) hk (fun _ => rfl)
      C.apply_symm_apply C.apply_symm_apply⟩⟩).homeomorph _, fun x => glueFun_upper x,
    fun x => glueFun_lower hk (fun _ => rfl) x⟩

/-- For coprime `p` and `q` with `q` odd, the lens space `L(p, q)` is a double covering of the
3-sphere branched along the arcs of Schubert's normal form of slope `(q, p)`. -/
theorem exists_isDoubleBranchedCover_arcs {p : ℕ} (hp : 0 < p) {q : ℤ} (hq : Odd q)
    (hpq : IsCoprime (p : ℤ) q) :
    ∃ Ψ : LensSpace p q → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsDoubleBranchedCover Ψ (arcs p q) := by
  obtain ⟨h, G, b, d, -, hG, himg, -⟩ := exists_isotopicB_refl_image_slopeArcs hq hpq.symm
  obtain ⟨H, hup, hlo⟩ := exists_suspension G
  have hhalf : ∀ {ε : ℝ} (hε : ε ^ 2 = 1),
      cupCircles ∩ {x | 0 ≤ ε * x.1 2} = hemisphere ε hε '' ballChords := fun {ε} hε => by
    ext x
    constructor
    · rintro ⟨hx, hx2⟩
      obtain ⟨y, rfl⟩ := exists_hemisphere_eq hε hx2
      exact ⟨y, (hemisphere_mem_cupCircles_iff hε y).1 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(hemisphere_mem_cupCircles_iff hε y).2 hy, ?_⟩
      rw [mem_ofPred_eq, hemisphere_apply_two, ← mul_assoc, ← sq, hε, one_mul]
      exact Real.sqrt_nonneg _
  have h1 : cupCircles ∩ {x | 0 ≤ x.1 2} = upper '' ballChords := by
    simpa using hhalf (one_pow 2)
  have h2 : cupCircles ∩ {x | x.1 2 ≤ 0} = lower '' ballChords := by
    simpa using hhalf neg_one_sq
  have heq : ∀ y, H (equator y) = equator (G y) := fun y => by
    have e : ∀ z, upper (toBall z) = equator z := fun z => hemisphere_of_norm_eq_one _ rfl
    rw [← e, hup, ← e]
    exact congrArg upper (Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _
      (mem_sphere_zero_iff_norm.1 y.2)))
  have hH2 : ∀ x, (H x).1 2 = x.1 2 := fun x => by
    rcases exists_upper_or_lower_eq x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hup, hemisphere_apply_two, hemisphere_apply_two,
        Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone]
    · rw [hlo, hemisphere_apply_two, hemisphere_apply_two,
        Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone]
  obtain ⟨Ψ, hΨ, -⟩ := exists_isDoubleBranchedCover hp
    (IsEndIsotopic.refl G.continuous G.bijective) hG (Homeomorph.refl _) H (fun _ => Iff.rfl)
    (fun x => by rw [hH2]) (fun _ => rfl) heq
  have himg' : (Homeomorph.refl _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ _) ''
      (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ H '' (cupCircles ∩ {x | x.1 2 ≤ 0}) = h '' arcs p q := by
    rw [arcs_eq, h1, h2, himg, plat]
    simp [image_image, hlo]
  rw [himg'] at hΨ
  have hΨ' := BranchedCover.isDoubleBranchedCover_homeomorph_comp hΨ h.symm
  rw [h.image_symm, h.preimage_image] at hΨ'
  obtain ⟨e, -⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p q))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p (-q)))
    (Circle.exp_two_pi_div_pow_self p) (fun x y => Quotient.eq (r := lensSetoid p q))
    (fun x y => Quotient.eq (r := lensSetoid p (-q))) rfl
  obtain ⟨e', -⟩ := ComplexSphere.exists_homeomorph_of_mul_modEq_one
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p (-q)))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p (-d)))
    (Circle.exp_two_pi_div_pow_self p) (fun x y => Quotient.eq (r := lensSetoid p (-q)))
    (fun x y => Quotient.eq (r := lensSetoid p (-d))) (by
      rw [neg_mul_neg]
      exact (Int.modEq_iff_dvd.2 ⟨b, by linarith [hG.1]⟩).symm)
  exact ⟨_, BranchedCover.isDoubleBranchedCover_comp_homeomorph hΨ' (e.trans e')⟩

end ComplementaryLemmas.TwoBridge
