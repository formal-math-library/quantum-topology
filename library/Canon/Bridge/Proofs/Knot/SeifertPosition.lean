/-
A Seifert surface of least genus in standard position with respect to a zero-framed tube.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Surgery.ZeroSurgery
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Manifold3.CappedSurface
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Tube

/-!
# Least genus surfaces meeting a tube in an annulus

A Seifert surface has an adapted tube, which it meets in the annulus between the knot and the
parallel.  Zero-framed tubes of isotopic knots of the 3-sphere correspond under a diffeomorphism
of the sphere, which carries these annuli to one another.  So every zero-framed tube of a knot of
the 3-sphere has a least genus Seifert surface in this position, and the surgery along the tube
contains a capped-off one.

## Main results

* `Knot.Tube.exists_isSeifertSurface_inter_closedTube`
* `Manifold3.IsDehnSurgery.exists_isCappedOff`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Reversing a knot together with the discs keeps the annulus between the knot and the
parallel. -/
theorem image_annulus_rev (T : Tube K) :
    (fun p : ℝ × ℝ => T.rev 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) =
      (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
  ext x
  constructor <;> rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ <;>
    exact ⟨(-t, r), ⟨mem_univ _, hr⟩, by simp⟩

/-- Conjugating discs keeps the annulus between the knot and the parallel. -/
theorem image_annulus_conjOn (T : Tube K) (c : Fin 1 → Bool) :
    (fun p : ℝ × ℝ => T.conjOn c 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) =
      (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) :=
  image_congr fun p _ => by rw [T.conjOn_apply, discConjIf_ofReal]

/-- Zero-framed tubes of isotopic knots of the 3-sphere correspond under a diffeomorphism of the
sphere, with their solid tori and with the annuli between knots and parallels. -/
theorem exists_diffeomorph_of_isZeroFramed (A : Tube K) (B : Tube K') (hA : A.IsZeroFramed)
    (hB : B.IsZeroFramed) (h : K'.IsotopicB K) :
    ∃ Ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), K.carrier = Ψ '' K'.carrier ∧
      Ψ '' B.closedTube = A.closedTube ∧
        Ψ '' ((fun p : ℝ × ℝ => B 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1)) =
          (fun p : ℝ × ℝ => A 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  obtain ⟨a, ha0, ha⟩ := hA.exists_conjOn
  obtain ⟨b, hb0, hb⟩ := IsZeroFramed.exists_conjOn
    ((B.isZeroFramed_mapDiffeo_iff Φ).2 hB)
  obtain ⟨Ξ, -, hΞ⟩ := exists_diffeomorph_of_sphereLinkingNumber_eq _ _ hb ha fun i => by
    rw [(abelianization_parallel_eq_one_iff _ i _ fun _ => rfl).1 (hb0 i),
      (abelianization_parallel_eq_one_iff _ i _ fun _ => rfl).1 (ha0 i)]
  have hcore : ∀ t, Ξ (Φ (K' 0 t)) = Φ (K' 0 t) := fun t => by
    have := hΞ 0 t 0 (by simp)
    rwa [Tube.core, Tube.core] at this
  refine ⟨Φ.trans Ξ, ?_, ?_, ?_⟩
  · rw [Link.carrier_mapDiffeo, Diffeomorph.coe_trans, image_comp]
    refine (EqOn.image_eq_self fun x hx => ?_).symm
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0]
    exact hcore t
  · rw [← A.closedTube_conjOn a, Diffeomorph.coe_trans, image_comp,
      show Φ '' B.closedTube = (B.mapDiffeo Φ).closedTube from (closedTube_map ..).symm,
      ← (B.mapDiffeo Φ).closedTube_conjOn b]
    simp only [closedTube, image_iUnion, ← image_comp]
    exact iUnion_congr fun i => image_congr fun p hp =>
      hΞ i p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
  · rw [← A.image_annulus_conjOn a, Diffeomorph.coe_trans, image_comp, ← image_comp Φ,
      show (Φ ∘ fun p : ℝ × ℝ => B 0 (p.1, (p.2 : ℂ))) =
        fun p : ℝ × ℝ => B.mapDiffeo Φ 0 (p.1, (p.2 : ℂ)) from rfl,
      ← (B.mapDiffeo Φ).image_annulus_conjOn b, ← image_comp]
    refine image_congr fun p hp => hΞ 0 p.1 p.2 ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]
    exact hp.2.2

/-- **Position of a Seifert surface.**  A zero-framed tube of a knot of the 3-sphere has a Seifert
surface of the genus of the knot that meets the solid torus exactly in the annulus between the
knot and the parallel. -/
theorem exists_isSeifertSurface_inter_closedTube (T : Tube K) (hT : T.IsZeroFramed) :
    ∃ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSeifertSurface K F ∧ Surface.IsOfType F
        (genus K) 1 0 ∧
      F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
  obtain ⟨k, hk, -⟩ := K.exists_knot_areAmbientIsotopic_carrier
  obtain ⟨F₁, hF₁⟩ := exists_isSeifertSurface k
  obtain ⟨F₀, hF₀, hg₀⟩ := exists_isSeifertSurface_genus hF₁
  have hgK : genus k = genus K := by rw [genus_eq_of_isotopic_sphere hk, genus_toSphere]
  rw [hgK] at hg₀
  obtain ⟨S, hS, -⟩ := Link.exists_other_of_isSeifertSurface hF₀ hg₀
  obtain ⟨τ, -, -, hτe, -, -, hor, hcar, -⟩ :=
    Canon.SeifertSurface.exists_adaptedTube (K := k.toPeriodOneKnot) S
  have hcarr : hor.link.carrier = k.toSphere.carrier :=
    hor.carrier_link.trans (Link.sphereImage_toPeriodOne k)
  -- the adapted tube is zero framed, as its parallel lies on the surface
  have hB : hor.tube.IsZeroFramed := by
    intro i
    have hc : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) (range (hor.link i))
        (hor.tube.circleTube i) := by
      rwa [hor.range_link, hor.circleTube_tube]
    refine (hor.tube.isNullHomologousCurve_longitude_iff hc).1 ?_
    have key : ∀ {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {σ σ' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
        (h₁ : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K₁ σ)
        (h₂ : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K₂ σ'),
        K₁ = K₂ → σ = σ' → Canon.IsNullHomologousCurve h₁.longitude →
          Canon.IsNullHomologousCurve h₂.longitude := by
      rintro _ _ _ _ _ _ rfl rfl h
      exact h
    refine key hor hc (hor.range_link i).symm (hor.circleTube_tube i).symm ?_
    have hτ' : Canon.IsTube fun p : Canon.SolidTorus => Canon.toSphereThree (τ (p.1, p.2)) :=
      ⟨Canon.toSphereThree ∘ τ, hor.isOpenEmbedding, fun _ => rfl⟩
    obtain ⟨hh, hn⟩ := Canon.SeifertSurface.isSeifertFramed_of_longitude_subset
      (K := k.toPeriodOneKnot) S hτ' hor.range_core fun z => ⟨_, (hcar z 1).2 (by simp), rfl⟩
    have key' : ∀ {K₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        (h₁ : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K₁
          (Canon.toSphereThree ∘ τ)),
        Canon.tubeCore (fun p : Canon.SolidTorus => Canon.toSphereThree (τ (p.1, p.2))) = K₁ →
        Canon.IsNullHomologousCurve h₁.longitude := by
      intro K₁ h₁ e
      subst e
      exact hn
    exact key' hor hor.range_core
  set F' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := stereoInv '' F₀ with hF'
  have hF'S : IsSeifertSurface hor.link F' :=
    (isSeifertSurface_congr hcarr).2 hF₀.toSphere
  have hF'g : Surface.IsOfType F' (genus K) 1 0 := isOfType_stereoInv_image hg₀
  have hpos : F' ∩ hor.tube.closedTube =
      (fun p : ℝ × ℝ => hor.tube 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hx
      have he' : τ (Circle.exp t, w) = y := by
        apply Canon.toSphereThree_injective
        rw [toSphereThree_eq_stereoInv]
        exact (congrFun toSphereThree_eq_stereoInv _).symm.trans he
      obtain ⟨h1, h2⟩ := (hcar (Circle.exp t) w).1 (by rw [he', hS]; exact hy)
      refine ⟨(t, w.re), ⟨mem_univ _, h2,
        (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 hw)⟩, ?_⟩
      rw [Subsingleton.elim i 0] at he
      rw [← he]
      exact congrArg (fun z : ℂ => hor.tube 0 (t, z)) (Complex.ext rfl h1.symm)
    · rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      refine ⟨⟨τ (Circle.exp t, (r : ℂ)), ?_, ?_⟩, mem_iUnion.2 ⟨0, (t, (r : ℂ)),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simpa [abs_le] using
          ⟨neg_one_lt_zero.le.trans hr.1, hr.2⟩)⟩, rfl⟩⟩
      · rw [← hS]
        exact (hcar _ _).2 (by simp [hr.1])
      · exact (congrFun toSphereThree_eq_stereoInv _).symm
  -- carry the adapted tube to the given one
  have hiso : hor.link.IsotopicB K ∨ hor.link.reverse.IsotopicB K :=
    Link.unorientedEquivalent_iff.1 ((Link.unorientedEquivalent_of_carrier_eq_sphere _ _
      hcarr).trans hk.symm.equivalent.unorientedEquivalent)
  obtain ⟨Ψ, hΨK, hΨT, hΨA⟩ : ∃ Ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      K.carrier = Ψ '' hor.link.carrier ∧ Ψ '' hor.tube.closedTube = T.closedTube ∧
        Ψ '' ((fun p : ℝ × ℝ => hor.tube 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1)) =
          (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc 0 1) := by
    rcases hiso with h | h
    · exact exists_diffeomorph_of_isZeroFramed T hor.tube hT hB h
    · have := exists_diffeomorph_of_isZeroFramed T hor.tube.rev hT
        ((isZeroFramed_rev_iff _).2 hB) h
      rwa [Link.carrier_reverse, closedTube_rev, image_annulus_rev] at this
  refine ⟨Ψ '' F', hF'S.image Ψ le_rfl hΨK, hF'g.of_homeomorph (Ψ.toHomeomorph.image F'), ?_⟩
  rw [← hΨT, ← image_inter (f := ⇑Ψ) Ψ.injective, hpos, hΨA]

end Tube

end Knot

namespace Manifold3

open Knot

/-- The zero surgery on a knot of the 3-sphere contains a least genus Seifert surface capped
off. -/
theorem IsDehnSurgery.exists_isCappedOff
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (hT : T.IsZeroFramed) :
    ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
      IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 ∧ IsCappedOff T F S := by
  obtain ⟨F, hF, hg, hFT⟩ := T.exists_isSeifertSurface_inter_closedTube hT
  obtain ⟨c, hc, -, -, j, g, hjg⟩ := hW
  have hg0 : (fun _ : Fin 1 => g 0) = g := funext fun i => congrArg g (Subsingleton.elim _ _)
  exact ⟨F, _, hF, hg, hF, hFT, j, g 0, hg0.symm ▸ ⟨c, hc, hjg⟩, rfl⟩

end Manifold3
