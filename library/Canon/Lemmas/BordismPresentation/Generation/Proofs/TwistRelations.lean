/-
Relations between the Dehn twists of a closed bordism.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ClosedMappingClass
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface
import Canon.Surface.CutSystem.Action
import Canon.Surface.Wajnryb.Proofs.Twists.CarryCurve
import Canon.Surface.Wajnryb.Proofs.Twists.Commute
import Canon.Surface.Wajnryb.Proofs.Twists.Generation

/-!
# Relations between Dehn twists of a closed bordism

On a connected bordism of surfaces without ends of positive genus the mapping classes are those
of the homeomorphisms of the closed surface, so twists about disjoint curves commute, twists about
curves crossing once braid, and the product of the inverses of the latter carries the one curve
to the other.

## Main results

* `BordismPresentation.Generation.commute_of_isDehnTwist`: the commutation.
* `BordismPresentation.Generation.braid_of_isDehnTwist`: the braid relation.
* `BordismPresentation.Generation.exists_carry`: the curve carried by two twists.
* `BordismPresentation.Generation.exists_carry_of_disjoint`: followed by a third, disjoint twist.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Generation

open BordismB Surface

/-- Homeomorphisms of a compact surface with one mapping class carry a set to isotopic sets. -/
theorem isotopicWithCompactSupport_image_of_mk_eq {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {f f' : homeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f') (K : Set S) :
    IsotopicWithCompactSupport ((f : S ≃ₜ S) '' K) ((f' : S ≃ₜ S) '' K) := by
  have h1 : Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set S))
      ((f' * f⁻¹ : homeoGroup o (∅ : Set S)) : S ≃ₜ S) 1 :=
    HomeoMod.mk_eq_mk_iff (g := 1).1 (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, mul_inv_cancel]; rfl)
  have := isotopicWithCompactSupport_image_of_isotopicThrough h1 ((f : S ≃ₜ S) '' K)
  rwa [image_image, show (fun x => ((f' * f⁻¹ : homeoGroup o (∅ : Set S)) : S ≃ₜ S)
      ((f : S ≃ₜ S) x)) = (f' : S ≃ₜ S) from funext fun x =>
    congrArg (f' : S ≃ₜ S) ((f : S ≃ₜ S).symm_apply_apply x)] at this

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S : BordismB M N} {g : ℕ} {a c d : Set S.carrier}
  {τ σ ρ : Mod S.orientation (∅ : Set S.carrier)}

variable (S) in
/-- A mapping class of a bordism without ends, as a class of homeomorphisms of the closed
surface. -/
def homeoClass : Mod S.orientation (∅ : Set S.carrier) →*
    HomeoMod (toSurface S).orientation (∅ : Set (toSurface S).carrier) :=
  (toHomeoMod _).comp (modCongr (surfaceEquiv S) (preserves_surfaceEquiv S)).toMonoidHom

/-- The closed surface of a bordism without ends of genus `g`. -/
def closedOriented (hS : IsOfType S.carrier g 0 0) :
    ClosedOriented (toSurface S).carrier g :=
  ⟨(toSurface S).orientation, hS.of_homeomorph (surfaceEquiv S).toHomeomorph⟩

/-- In positive genus a mapping class is determined by its class of homeomorphisms. -/
theorem injective_homeoClass (hS : IsOfType S.carrier g 0 0) (hg : 1 ≤ g) :
    Injective (homeoClass S) :=
  ((closedOriented hS).bijective_toHomeoMod hg).1.comp
    (modCongr (surfaceEquiv S) (preserves_surfaceEquiv S)).injective

/-- The inverse of a Dehn twist is a left-handed twist of the closed surface. -/
theorem isLeftDehnTwist_homeoClass (h : IsDehnTwist S.orientation ∅ c τ) :
    IsLeftDehnTwist (toSurface S).orientation (surfaceEquiv S '' c) (homeoClass S τ⁻¹) := by
  simpa [homeoClass] using
    (isDehnTwist_modCongr (surfaceEquiv S) (preserves_surfaceEquiv S) h).isLeftDehnTwist

/-- Twists about disjoint curves commute. -/
theorem commute_of_isDehnTwist (hS : IsOfType S.carrier g 0 0) (hg : 1 ≤ g)
    (hτ : IsDehnTwist S.orientation ∅ c τ) (hσ : IsDehnTwist S.orientation ∅ d σ)
    (hd : IsSimpleClosedCurve d) (hcd : Disjoint c d) : Commute τ σ := by
  have h := IsLeftDehnTwist.commute (Sg := closedOriented hS) (isLeftDehnTwist_homeoClass hτ)
    (isLeftDehnTwist_homeoClass hσ) (hd.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    ((disjoint_image_iff (surfaceEquiv S).injective).2 hcd)
  refine Commute.inv_inv_iff.1 (injective_homeoClass hS hg ?_)
  rw [map_mul, map_mul]
  exact h

/-- Twists about curves crossing once braid. -/
theorem braid_of_isDehnTwist (hS : IsOfType S.carrier g 0 0) (hg : 1 ≤ g)
    (hτ : IsDehnTwist S.orientation ∅ c τ) (hσ : IsDehnTwist S.orientation ∅ d σ)
    (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    τ * σ * τ = σ * τ * σ := by
  have e := IsLeftDehnTwist.braid (Sg := closedOriented hS) (isLeftDehnTwist_homeoClass hτ)
    (isLeftDehnTwist_homeoClass hσ) (hc.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    (hd.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    ((crossOnce_image_homeomorph (surfaceEquiv S).toHomeomorph).2 h)
  refine inv_injective (injective_homeoClass hS hg ?_)
  simp only [mul_inv_rev, map_mul, ← mul_assoc]
  exact e

/-- An isomorphism carries a set to one isotopic to `d` when a homeomorphism of the closed
surface in its class does so. -/
theorem isotopic_image_of_homeoClass {p : CollarDiffeo S S}
    {f : homeoGroup (toSurface S).orientation (∅ : Set (toSurface S).carrier)}
    (h : homeoClass S (QuotientGroup.mk (toMember p)) = QuotientGroup.mk f)
    (hf : IsotopicWithCompactSupport
      ((f : (toSurface S).carrier ≃ₜ (toSurface S).carrier) '' (surfaceEquiv S '' c))
      (surfaceEquiv S '' d)) :
    IsotopicWithCompactSupport (p '' c) d := by
  have := (isotopicWithCompactSupport_image_of_mk_eq h (surfaceEquiv S '' c)).trans hf
  replace this := this.image (surfaceEquiv S).toHomeomorph.symm
  rw [image_image, image_image, image_image] at this
  convert this using 1
  · exact (image_congr fun x _ => ((surfaceEquiv S).symm_apply_apply _).trans
      (congrArg p ((surfaceEquiv S).symm_apply_apply x))).symm
  · exact ((image_congr fun x _ => (surfaceEquiv S).symm_apply_apply x).trans (image_id' d)).symm

/-- The product of the inverse twists about two curves crossing once carries the first to the
second. -/
theorem exists_carry (hS : IsOfType S.carrier g 0 0) (hτ : IsDehnTwist S.orientation ∅ c τ)
    (hσ : IsDehnTwist S.orientation ∅ d σ) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    ∃ p : CollarDiffeo S S,
      (QuotientGroup.mk (toMember p) : Mod S.orientation (∅ : Set S.carrier)) = τ⁻¹ * σ⁻¹ ∧
        IsotopicWithCompactSupport (p '' c) d := by
  obtain ⟨f, hf, hiso⟩ := IsLeftDehnTwist.exists_image_isotopic (Sg := closedOriented hS)
    (isLeftDehnTwist_homeoClass hτ) (isLeftDehnTwist_homeoClass hσ)
    (hc.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    (hd.image (surfaceEquiv S).toHomeomorph.isEmbedding)
    ((crossOnce_image_homeomorph (surfaceEquiv S).toHomeomorph).2 h)
  obtain ⟨d₀, hd₀⟩ := QuotientGroup.mk_surjective (τ⁻¹ * σ⁻¹)
  refine ⟨ofMember d₀, by rw [toMember_ofMember, hd₀],
    isotopic_image_of_homeoClass ?_ hiso⟩
  rw [toMember_ofMember, hd₀, map_mul]
  exact hf.symm

/-- Followed by an inverse twist about a curve which misses the second, the product still carries
the first curve to the second. -/
theorem exists_carry_of_disjoint (hS : IsOfType S.carrier g 0 0)
    (hρ : IsDehnTwist S.orientation ∅ a ρ) (hτ : IsDehnTwist S.orientation ∅ c τ)
    (hσ : IsDehnTwist S.orientation ∅ d σ) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) (had : Disjoint a d) :
    ∃ p : CollarDiffeo S S,
      (QuotientGroup.mk (toMember p) : Mod S.orientation (∅ : Set S.carrier)) =
          ρ⁻¹ * τ⁻¹ * σ⁻¹ ∧
        IsotopicWithCompactSupport (p '' c) d := by
  obtain ⟨p, hp, hiso⟩ := exists_carry hS hτ hσ hc hd h
  obtain ⟨η, hη, hr⟩ := hd.image (surfaceEquiv S).toHomeomorph.isEmbedding
  obtain ⟨F, hF, hfix⟩ := (isLeftDehnTwist_homeoClass hρ).exists_rep_supported
    (U := (surfaceEquiv S '' d)ᶜ)
    (hr ▸ (isCompact_range hη.continuous).isClosed).isOpen_compl
    ((disjoint_image_iff (surfaceEquiv S).injective).2 had).subset_compl_right
  obtain ⟨r, hr'⟩ := QuotientGroup.mk_surjective ρ⁻¹
  have hrd : IsotopicWithCompactSupport (ofMember r '' d) d := by
    refine isotopic_image_of_homeoClass (f := F) (by rw [toMember_ofMember, hr', hF]) ?_
    rw [EqOn.image_eq (f₂ := id) fun x hx => hfix x fun h' => h' hx, image_id]
    exact IsotopicWithCompactSupport.refl _
  refine ⟨p.trans (ofMember r),
    by rw [toMember_trans, QuotientGroup.mk_mul, toMember_ofMember, hr', hp, mul_assoc], ?_⟩
  have := hiso.image (ofMember r).toDiffeomorph.toHomeomorph
  rw [image_image] at this
  exact IsotopicWithCompactSupport.trans this hrd

end BordismPresentation.Generation
