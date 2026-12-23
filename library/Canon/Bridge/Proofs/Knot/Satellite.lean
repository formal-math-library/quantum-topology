import Canon.Knot.Satellite
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.SatelliteForm
import Canon.Other.Proofs.Knot.Sphere.Satellite
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SolidTorusCompletion
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Pieces

/-!
# Satellite knots in the two parts of the library

`Knot.IsSatellite` allows any embedded solid torus about the companion, `Canon.IsSatelliteKnot` a
tube that extends to an open embedding of `S¹ × ℂ`.  A pattern lies in the interior of the solid
torus, so a radial isotopy moves it, and the same satellite is carried by the solid torus shrunk
inside the given one, which does extend.

## Main results

* `Knot.isKnotted_iff_not_isUnknotInSphere`: the two notions of a non-trivial tame knot agree.
* `Knot.isPattern_iff_isSatellitePattern`: the two notions of a pattern agree.
* `Knot.isSatellite_iff_isSatelliteKnot`: the two notions of a satellite knot agree.
-/

open Set Metric Topology

namespace Knot

/-- For a tame knot of the sphere being knotted is not being an unknot of the other part of the library. -/
theorem isKnotted_iff_not_isUnknotInSphere {C : Set Canon.SphereThree} :
    IsKnotted C ↔ Canon.IsTameKnot C ∧ ¬ Canon.IsUnknotInSphere C := by
  unfold IsKnotted
  rw [isTame_iff_isTameKnot, coarseEquivalent_iff_areHomeoEquivalent]
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact Canon.AreHomeoEquivalent.isUnknotInSphere h
  · obtain ⟨f, hf⟩ := (isUnknotInSphere_iff.1 h).symm.exists_homeomorph
    exact ⟨f, hf⟩

/-- A point of a set with a tube in the solid torus lies off the boundary. -/
theorem subset_openPart_of_exists_isTube {P : Set Canon.SolidTorus} (hP : ∃ ν, IsTube P ν) :
    P ⊆ Canon.SolidTorus.openPart := by
  obtain ⟨τ, ⟨f, hf, hτ⟩, rfl⟩ := exists_isTube_iff_isTameKnot.1 hP
  rintro _ ⟨z, rfl⟩
  refine Canon.manifoldInterior_solidTorus_subset ?_
  obtain ⟨e, he⟩ : ((z, 0) : Circle × ℂ) ∈ Canon.manifoldInterior 3 (Circle × ℂ) := by
    rw [Canon.LatticeCusp.manifoldInterior_solidTorus]
    exact mem_univ _
  have : Nonempty (Circle × ℂ) := ⟨(z, 0)⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
  rw [Function.comp_apply, hτ]
  exact ⟨⟨_, mem_univ _, rfl⟩, by
    simpa [hf.toOpenPartialHomeomorph_left_inv, Canon.SolidTorus.core] using he⟩

/-- A set with a tube is compact. -/
theorem isCompact_of_exists_isTube {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : ∃ ν, IsTube P ν) :
    IsCompact P := by
  obtain ⟨τ, hτ, rfl⟩ := exists_isTube_iff_isTameKnot.1 hP
  exact isCompact_range (hτ.isEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))

/-- A compact subset of the solid torus lies in a closed ball of it exactly when it lies in an
open copy of three-space. -/
theorem liesInBall_iff_exists_isOpenEmbedding {P : Set Canon.SolidTorus} (hP : IsCompact P) :
    LiesInBall P ↔
      ∃ b : EuclideanSpace ℝ (Fin 3) → Canon.SolidTorus, IsOpenEmbedding b ∧ P ⊆ range b := by
  constructor
  · rintro ⟨b, hb, hPb⟩
    let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    have hsrc : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have htgt : u.target = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      OpenPartialHomeomorph.univBall_target _ one_pos
    let i : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
      ⟨u v, ball_subset_closedBall (htgt ▸ u.map_source (hsrc ▸ mem_univ v))⟩
    have hu := u.isOpenEmbedding hsrc
    have hi : IsEmbedding i :=
      IsEmbedding.of_comp (hu.continuous.subtype_mk _) continuous_subtype_val hu.isEmbedding
    refine ⟨b ∘ i, ⟨hb.comp hi, ?_⟩, ?_⟩
    · rw [← image_univ]
      exact (Canon.isOpen_image_and_subset_manifoldInterior
        Canon.isTopologicalManifoldWithBoundary_solidTorus isOpen_univ
        (hb.comp hi).continuous.continuousOn (hb.comp hi).injective.injOn).1
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hPb hx
      have hy' : (y : EuclideanSpace ℝ (Fin 3)) ∈ u.target := htgt ▸ mem_ball_zero_iff.2 hy
      exact ⟨u.symm y, congrArg b (Subtype.ext (u.right_inv hy'))⟩
  · rintro ⟨b, hb, hPb⟩
    obtain ⟨R, hR⟩ := (hb.isInducing.isCompact_preimage' hP hPb).isBounded.subset_ball 0
    have hs : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
    refine ⟨fun x => b (max R 1 • (x : EuclideanSpace ℝ (Fin 3))),
      hb.isEmbedding.comp ((Homeomorph.smulOfNeZero (max R 1) hs.ne').isEmbedding.comp
        IsEmbedding.subtypeVal), ?_⟩
    intro x hx
    obtain ⟨v, rfl⟩ := hPb hx
    have hv : ‖v‖ < max R 1 := (mem_ball_zero_iff.1 (hR hx)).trans_le (le_max_left _ _)
    have hn : ‖(max R 1)⁻¹ • v‖ < 1 := by
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_one₀ hs]
    exact ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, by simp [smul_smul, hs.ne']⟩

/-- The two notions of a pattern agree. -/
theorem isPattern_iff_isSatellitePattern {P : Set Canon.SolidTorus} :
    IsPattern P ↔ Canon.IsSatellitePattern P := by
  have hcore : range Canon.SolidTorus.core =
      {p : Canon.SolidTorus | (p.2 : ℂ) = 0} := by
    ext p
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (Subtype.ext hp.symm)⟩⟩
  constructor
  · rintro ⟨ht, hb, hi⟩
    exact ⟨exists_isTube_iff_isTameKnot.1 ht, subset_openPart_of_exists_isTube ht,
      (liesInBall_iff_exists_isOpenEmbedding (isCompact_of_exists_isTube ht)).not.1 hb,
      by rwa [hcore, ← ambientIsotopic_iff_areAmbientIsotopic]⟩
  · intro h
    have ht := exists_isTube_iff_isTameKnot.2 h.isTameKnot
    exact ⟨ht, (liesInBall_iff_exists_isOpenEmbedding (isCompact_of_exists_isTube ht)).not.2 h.not_subset_ball,
      by rw [ambientIsotopic_iff_areAmbientIsotopic, ← hcore]; exact h.not_isotopic_core⟩

/-- A homeomorphism of a space carries the sets that lie in a ball to sets that lie in a ball. -/
theorem LiesInBall.image {X : Type*} [TopologicalSpace X] {S : Set X} (h : LiesInBall S)
    (f : X ≃ₜ X) : LiesInBall (f '' S) := by
  obtain ⟨b, hb, hS⟩ := h
  exact ⟨f ∘ b, f.isEmbedding.comp hb, (image_mono hS).trans (image_comp f b _).symm.le⟩

/-- A pattern stays a pattern along an ambient isotopy of the solid torus. -/
theorem IsPattern.of_ambientIsotopic {P P' : Set (Circle × closedBall (0 : ℂ) 1)}
    (hP : IsPattern P) (h : AmbientIsotopic P P') : IsPattern P' := by
  obtain ⟨f, hf⟩ := h.exists_homeomorph
  refine ⟨?_, fun hb => hP.2.1 ?_, fun hi => hP.2.2 (h.trans hi)⟩
  · rw [exists_isTube_iff_isTameKnot, ← hf]
    exact (exists_isTube_iff_isTameKnot.1 hP.1).image f.isOpenEmbedding
  · have := hb.image f.symm
    rwa [← hf, ← image_comp, f.symm_comp_self, image_id] at this

/-- The factor of the radial stretch with slope `c` outside radius `r`: it is the constant
`c + (1 - c) / r` inside that radius and takes radius one to itself. -/
noncomputable def stretchFactor (c r ρ : ℝ) : ℝ := c + (1 - c) / max ρ r

/-- The radial stretch preserves the unit interval of radii and is strictly monotone there. -/
theorem strictMonoOn_stretchFactor_mul {c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) :
    StrictMonoOn (fun ρ => stretchFactor c r ρ * ρ) (Icc 0 1) := by
  intro a ha b hb hab
  simp only [stretchFactor]
  have hpa : 0 < max a r := lt_max_of_lt_right hr
  have hpb : 0 < max b r := lt_max_of_lt_right hr
  rcases le_total b r with h | h
  · rw [max_eq_right (hab.le.trans h), max_eq_right h]
    exact mul_lt_mul_of_pos_left hab
      (add_pos_of_pos_of_nonneg hc (div_nonneg (sub_nonneg.2 hc1) hr.le))
  · have hb0 : 0 < b := hr.trans_le h
    rw [max_eq_left h, add_mul, add_mul, div_mul_cancel₀ _ hb0.ne']
    have : (1 - c) / max a r * a ≤ 1 - c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpa]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hc1)
    nlinarith

/-- A compact set in the interior of the solid torus is moved by a radial ambient isotopy so that
near it the stretch is multiplication by a factor greater than one. -/
theorem exists_radial_isotopy {P : Set (Circle × closedBall (0 : ℂ) 1)} (hP : IsCompact P)
    (hsub : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1) :
    ∃ (s : ℝ) (Φ : (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1)),
      1 < s ∧ AmbientIsotopic P (Φ '' P) ∧
        ∀ p ∈ P, (Φ p).1 = p.1 ∧ ((Φ p).2 : ℂ) = s • (p.2 : ℂ) := by
  obtain ⟨r, hr, hr1, hPr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ ≤ r := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => hp.elim⟩
    · obtain ⟨q, hq, hmax⟩ := hP.exists_isMaxOn hne
        (f := fun p : Circle × closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖) (by fun_prop)
      exact ⟨(‖(q.2 : ℂ)‖ + 1) / 2, by positivity, by linarith [hsub q hq],
        fun p hp => by linarith [hmax hp |>.out, hsub q hq]⟩
  let c : unitInterval → ℝ := fun t => 1 - (t : ℝ) / 2
  have hc : ∀ t, 0 < c t ∧ c t ≤ 1 := fun t =>
    ⟨by simp only [c]; linarith [t.2.2], by simp only [c]; linarith [t.2.1]⟩
  have hpos : ∀ (t : unitInterval) (w : ℂ), 0 < stretchFactor (c t) r ‖w‖ := fun t w =>
    add_pos_of_pos_of_nonneg (hc t).1
      (div_nonneg (sub_nonneg.2 (hc t).2) ((hr.le).trans (le_max_right _ _)))
  have hnorm : ∀ (t : unitInterval) (w : ℂ),
      ‖stretchFactor (c t) r ‖w‖ • w‖ = stretchFactor (c t) r ‖w‖ * ‖w‖ := fun t w => by
    rw [norm_smul, Real.norm_of_nonneg (hpos t w).le]
  have hone : ∀ t, stretchFactor (c t) r 1 * 1 = 1 := fun t => by
    simp [stretchFactor, max_eq_left hr1.le]
  have hle : ∀ (t : unitInterval) (w : closedBall (0 : ℂ) 1),
      stretchFactor (c t) r ‖(w : ℂ)‖ * ‖(w : ℂ)‖ ≤ 1 := fun t w => by
    have hw := mem_closedBall_zero_iff.1 w.2
    exact ((strictMonoOn_stretchFactor_mul (hc t).1 (hc t).2 hr).monotoneOn
      ⟨norm_nonneg _, hw⟩ (right_mem_Icc.2 zero_le_one) hw).trans (hone t).le
  let g : unitInterval → Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
    fun t p => (p.1, ⟨stretchFactor (c t) r ‖(p.2 : ℂ)‖ • (p.2 : ℂ),
      mem_closedBall_zero_iff.2 ((hnorm t p.2).trans_le (hle t p.2))⟩)
  have hval : ∀ (t : unitInterval) (p : Circle × closedBall (0 : ℂ) 1),
      ((g t p).2 : ℂ) = stretchFactor (c t) r ‖(p.2 : ℂ)‖ • (p.2 : ℂ) := fun _ _ => rfl
  have hinj : ∀ t, Function.Injective (g t) := fun t p q h => by
    have h2 := congrArg (fun x => (x.2 : ℂ)) h
    simp only [hval] at h2
    have hρ : ‖(p.2 : ℂ)‖ = ‖(q.2 : ℂ)‖ :=
      (strictMonoOn_stretchFactor_mul (hc t).1 (hc t).2 hr).injOn
        ⟨norm_nonneg _, mem_closedBall_zero_iff.1 p.2.2⟩
        ⟨norm_nonneg _, mem_closedBall_zero_iff.1 q.2.2⟩
        (by simpa only [hnorm] using congrArg (fun z : ℂ => ‖z‖) h2)
    rw [hρ] at h2
    exact Prod.ext (show p.1 = q.1 from (Prod.ext_iff.1 h).1)
      (Subtype.ext (smul_right_injective ℂ (hpos t _).ne' h2))
  have hsurj : ∀ t, Function.Surjective (g t) := fun t p => by
    have hcont : ContinuousOn (fun ρ => stretchFactor (c t) r ρ * ρ) (Icc 0 1) :=
      Continuous.continuousOn ((continuous_const.add (continuous_const.div
        (continuous_id.max continuous_const) fun ρ => (lt_max_of_lt_right hr).ne')).mul
          continuous_id)
    obtain ⟨ρ, hρ, hρv⟩ := intermediate_value_Icc zero_le_one hcont
      (show ‖(p.2 : ℂ)‖ ∈ Icc _ _ by
        simp only [mul_zero, hone]
        exact ⟨norm_nonneg _, mem_closedBall_zero_iff.1 p.2.2⟩)
    simp only at hρv
    by_cases hw : (p.2 : ℂ) = 0
    · refine ⟨p, Prod.ext rfl (Subtype.ext ?_)⟩
      rw [hval, hw, smul_zero]
    have hn : ‖(p.2 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hnorm' : ‖(ρ / ‖(p.2 : ℂ)‖) • (p.2 : ℂ)‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.1 (norm_nonneg _)), div_mul_cancel₀ _ hn]
    refine ⟨(p.1, ⟨(ρ / ‖(p.2 : ℂ)‖) • (p.2 : ℂ),
      mem_closedBall_zero_iff.2 (hnorm'.le.trans hρ.2)⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    rw [hval]
    simp only [hnorm', smul_smul, ← mul_div_assoc, hρv, div_self hn, one_smul]
  have hgc : Continuous fun x : unitInterval × (Circle × closedBall (0 : ℂ) 1) => g x.1 x.2 := by
    have hw : Continuous fun x : unitInterval × (Circle × closedBall (0 : ℂ) 1) =>
        (x.2.2 : ℂ) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hct : Continuous fun x : unitInterval × (Circle × closedBall (0 : ℂ) 1) => c x.1 :=
      continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    exact (continuous_fst.comp continuous_snd).prodMk (((hct.add ((continuous_const.sub hct).div
      (hw.norm.max continuous_const) fun x => (lt_max_of_lt_right hr).ne')).smul hw).subtype_mk _)
  have hgt : ∀ t, Continuous (Equiv.ofBijective (g t) ⟨hinj t, hsurj t⟩) := fun t =>
    hgc.comp (continuous_const.prodMk continuous_id)
  let h : unitInterval → (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1) :=
    fun t => (hgt t).homeoOfEquivCompactToT2
  refine ⟨stretchFactor (c 1) r r, h 1, ?_, ⟨h, hgc, ?_, rfl⟩, fun p hp => ⟨rfl, ?_⟩⟩
  · have h2 : (1 - c 1) < (1 - c 1) / r := by
      rw [lt_div_iff₀ hr]
      exact mul_lt_of_lt_one_right (by norm_num [c]) hr1
    simp only [stretchFactor, max_self]
    linarith
  · refine Homeomorph.ext fun p => Prod.ext rfl (Subtype.ext ?_)
    change stretchFactor (c 0) r ‖(p.2 : ℂ)‖ • (p.2 : ℂ) = p.2
    simp [stretchFactor, c]
  · change stretchFactor (c 1) r ‖(p.2 : ℂ)‖ • (p.2 : ℂ) = _
    simp only [stretchFactor, max_self, max_eq_right (hPr p hp)]

/-- An injective continuous image of `S¹ × ℂ` in the 3-sphere is open. -/
theorem isOpenEmbedding_circleProdComplex {f : Circle × ℂ → Canon.SphereThree} (hf : Continuous f)
    (hinj : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj (Canon.isOpenMap_of_injective_interior
    (fun x => Canon.LatticeCusp.manifoldInterior_solidTorus.ge (mem_univ x))
    (fun y => Canon.manifoldInterior_sphereThree.ge (mem_univ y)) hf hinj)

/-- An embedded solid torus, shrunk by a factor `s > 1`, extends to an open embedding of `S¹ × ℂ`,
so is a tube of the other part of the library with the same core. -/
theorem exists_isTube_shrink {e : Circle × closedBall (0 : ℂ) 1 → Canon.SphereThree}
    (he : IsEmbedding e) {s : ℝ} (hs : 1 < s) :
    ∃ τ : Canon.SolidTorus → Canon.SphereThree, Canon.IsTube τ ∧
      Canon.tubeCore τ = e '' {p | (p.2 : ℂ) = 0} ∧
      ∀ p q : Circle × closedBall (0 : ℂ) 1,
        p.1 = q.1 → (p.2 : ℂ) = s • (q.2 : ℂ) → τ p = e q := by
  have hs0 : 0 < s := one_pos.trans hs
  let φ : ℝ → ℝ := fun ρ => 1 / max ρ 1 - (1 - 1 / s) / max ρ 1 ^ 2
  have hφle : ∀ ρ, 0 ≤ ρ → 0 < φ ρ ∧ φ ρ * ρ < 1 := fun ρ hρ => by
    have hu : 0 < max ρ 1 := lt_max_of_lt_right one_pos
    have hs1 : 0 < 1 - 1 / s := by
      rw [sub_pos, div_lt_one hs0]
      exact hs
    have e1 : φ ρ = (max ρ 1 - (1 - 1 / s)) / max ρ 1 ^ 2 := by
      simp only [φ]
      field_simp
    have : 1 ≤ max ρ 1 := le_max_right _ _
    have hinv : 0 < 1 / s := by positivity
    refine ⟨e1 ▸ div_pos (by linarith) (by positivity), ?_⟩
    rw [e1, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [le_max_left ρ 1]
  let m : ℂ → ℂ := fun w => φ ‖w‖ • w
  have hmn : ∀ w, ‖m w‖ = φ ‖w‖ * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (hφle _ (norm_nonneg w)).1.le]
  have hmono : StrictMonoOn (fun ρ => φ ρ * ρ) (Ici 0) := by
    intro a ha b hb hab
    simp only [φ]
    have hinv : 0 < 1 / s := by positivity
    have hs1 : 1 / s < 1 := (div_lt_one hs0).2 hs
    rcases le_total b 1 with h | h
    · rw [max_eq_right (hab.le.trans h), max_eq_right h]
      nlinarith
    · have hb0 : 0 < b := one_pos.trans_le h
      rw [max_eq_left h]
      have hB : (1 / b - (1 - 1 / s) / b ^ 2) * b = 1 - (1 - 1 / s) / b := by field_simp
      rw [hB]
      rcases le_total a 1 with h' | h'
      · rw [max_eq_right h']
        have : (1 - 1 / s) / b ≤ 1 - 1 / s := div_le_self (by linarith) h
        rcases h'.lt_or_eq with h'' | h''
        · nlinarith
        · subst h''
          have : (1 - 1 / s) / b < 1 - 1 / s := div_lt_self (by linarith) hab
          linarith
      · rw [max_eq_left h']
        have ha0 : 0 < a := one_pos.trans_le h'
        have hA : (1 / a - (1 - 1 / s) / a ^ 2) * a = 1 - (1 - 1 / s) / a := by field_simp
        rw [hA]
        have : (1 - 1 / s) / b < (1 - 1 / s) / a :=
          div_lt_div_of_pos_left (by linarith) ha0 hab
        linarith
  let f : Circle × ℂ → Canon.SphereThree := fun x => e (x.1,
    ⟨m x.2, mem_closedBall_zero_iff.2 ((hmn x.2).trans_lt (hφle _ (norm_nonneg _)).2).le⟩)
  have hfc : Continuous f := he.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
    ((((continuous_const.div ((continuous_snd.norm).max continuous_const)
        fun x => (lt_max_of_lt_right one_pos).ne').sub (continuous_const.div
      (((continuous_snd.norm).max continuous_const).pow 2)
        fun x => pow_ne_zero 2 (lt_max_of_lt_right one_pos).ne')).smul continuous_snd)) _))
  have hfi : Function.Injective f := fun x y h => by
    have h1 := he.injective h
    have h2 : m x.2 = m y.2 := congrArg (fun z => ((z.2 : closedBall (0 : ℂ) 1) : ℂ)) h1
    have hρ : ‖x.2‖ = ‖y.2‖ := hmono.injOn (norm_nonneg x.2) (norm_nonneg y.2)
      (by simpa only [hmn] using congrArg (fun z : ℂ => ‖z‖) h2)
    simp only [m, hρ] at h2
    exact Prod.ext (Prod.ext_iff.1 h1).1
      (smul_right_injective ℂ (hφle _ (norm_nonneg y.2)).1.ne' h2)
  have hsmall : ∀ w : ℂ, ‖w‖ ≤ 1 → m w = s⁻¹ • w := fun w hw => by
    simp [m, φ, max_eq_right hw]
  refine ⟨fun p => f (p.1, p.2), ⟨f, isOpenEmbedding_circleProdComplex hfc hfi, fun _ => rfl⟩,
    ?_, fun p q h1 h2 => congrArg e (Prod.ext h1 (Subtype.ext ?_))⟩
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl,
        congrArg e (Prod.ext rfl (Subtype.ext (by simp [m, Canon.SolidTorus.core])))⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg e (Prod.ext rfl (Subtype.ext (by
        simp [m, Canon.SolidTorus.core, show (w : ℂ) = 0 from hw])))⟩
  · change m (p.2 : ℂ) = q.2
    rw [hsmall _ (mem_closedBall_zero_iff.1 p.2.2), h2, smul_smul, inv_mul_cancel₀ hs0.ne',
      one_smul]

/-- The two notions of a satellite knot agree. -/
theorem isSatellite_iff_isSatelliteKnot {K : Set Canon.SphereThree} :
    IsSatellite K ↔ Canon.IsSatelliteKnot K := by
  constructor
  · rintro h
    obtain ⟨e, P, he, hC, hP, rfl⟩ := isSatellite_iff_exists_isEmbedding.1 h
    obtain ⟨s, Φ, hs, hiso, hΦ⟩ := exists_radial_isotopy (isCompact_of_exists_isTube hP.1)
      fun p hp => subset_openPart_of_exists_isTube hP.1 hp
    obtain ⟨τ, hτ, hcore, hτe⟩ := exists_isTube_shrink he hs
    refine ⟨Φ '' P, _, isPattern_iff_isSatellitePattern.1 (hP.of_ambientIsotopic hiso),
      (isKnotted_iff_not_isUnknotInSphere.1 hC).2, τ, hτ, hcore, ?_⟩
    rw [← image_comp]
    exact image_congr fun p hp => hτe _ _ (hΦ p hp).1 (hΦ p hp).2
  · rintro ⟨P, C, hP, hC, τ, hτ, rfl, rfl⟩
    refine isSatellite_iff_exists_isEmbedding.2
      ⟨τ, P, hτ.isEmbedding, ?_, isPattern_iff_isSatellitePattern.2 hP, rfl⟩
    rw [← tubeCore_eq_image, isKnotted_iff_not_isUnknotInSphere]
    exact ⟨⟨τ, hτ, rfl⟩, hC⟩

end Knot
