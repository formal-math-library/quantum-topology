/-
A bounding pair of genus one moved off a base point.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBands
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.Surface.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Bounding pairs off a base point

An isotopy with support in an open set free of marked points carries bounding pairs of genus one
and Dehn twists to bounding pairs and Dehn twists with the same mapping classes.  So the bands
of a bounding pair can avoid a given point off the marks.

## Main results

* `Surface.IsGenusOneBoundingPair.image`, `Surface.IsDehnTwist.image`
* `Surface.exists_isBoundingPair_notMem`
-/

noncomputable section

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

namespace Surface

/-- The image of a bounding pair of genus one under a homeomorphism which keeps the marks is
one. -/
theorem IsGenusOneBoundingPair.image {X : Type} [TopologicalSpace X] {P a b : Set X}
    (g : X ≃ₜ X) (hg : g ∈ Homeomorph.preserving P) (h : IsGenusOneBoundingPair P a b) :
    IsGenusOneBoundingPair P (g '' a) (g '' b) := by
  obtain ⟨hsa, hsb, hab, haP, hbP, hca, hcb, ⟨σ, τ, hσ, hτ, hστ⟩, R, hR, hfr, D, Q, hDo, hDd,
    hDQ, hQ, ⟨eR⟩⟩ := h
  have hgP : g '' P = P := hg
  have hdis : ∀ {A : Set X}, Disjoint A P → Disjoint (g '' A) P := fun hA =>
    hgP ▸ (disjoint_image_iff g.injective).2 hA
  have hconn : ∀ {A : Set X}, IsConnected (A ∪ P)ᶜ → IsConnected (g '' A ∪ P)ᶜ := fun {A} hA => by
    rw [← hgP, ← image_union, ← image_compl_eq g.bijective]
    exact hA.image g g.continuous.continuousOn
  let c := Homeomorph.complRestrict g hg
  have hc : Injective c := fun x y hxy => Subtype.ext (g.injective (congrArg Subtype.val hxy))
  have hloop : ∀ {A : Set X} {ρ : C(stdSimplex ℝ (Fin 2), ↥Pᶜ)},
      IsSimpleLoopAround ρ (Subtype.val ⁻¹' A) →
      IsSimpleLoopAround (c.comp ρ) (Subtype.val ⁻¹' (g '' A)) := fun {A ρ} hρ => by
    refine ⟨congrArg c hρ.1, fun s t hst => hρ.2.1 s t (hc hst), ?_⟩
    rw [ContinuousMap.coe_comp, range_comp, hρ.2.2]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, fun hyP => x.2 (hyx ▸ hgP ▸ mem_image_of_mem g hyP)⟩, hy, Subtype.ext hyx⟩
  refine ⟨hsa.image g.isEmbedding, hsb.image g.isEmbedding,
    (disjoint_image_iff g.injective).2 hab, hdis haP, hdis hbP, hconn hca, hconn hcb,
    ⟨c.comp σ, c.comp τ, hloop hσ, hloop hτ, ?_⟩, g '' R, hR.image g.continuous,
    by rw [← g.image_frontier, hfr, image_union], D, Q, hDo, hDd, hDQ, hQ,
    ⟨(g.image R).symm.trans eR⟩⟩
  have := congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ c) 1).hom hστ
  rwa [homologyMap_cycleClass ℤ _ 1 _ (isCycle_ofSimplex_one ℤ σ hσ.1.symm),
    homologyMap_cycleClass ℤ _ 1 _ (isCycle_ofSimplex_one ℤ τ hτ.1.symm),
    singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex] at this

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The image of a Dehn twist under a diffeomorphism of trivial mapping class is a Dehn twist of
the same class. -/
theorem IsDehnTwist.image {P c : Set S.carrier} {φ : Mod S.orientation P}
    (h : IsDehnTwist S.orientation P c φ) (k : diffeoGroup S.orientation P)
    (hk : (QuotientGroup.mk k : Mod S.orientation P) = 1) :
    IsDehnTwist S.orientation P ((k : S.carrier ≃ₜ S.carrier) '' c) φ := by
  obtain ⟨e, f, he, hs, ho, hP, hc, hfe, hfix, hφ⟩ := h
  let g : S.carrier ≃ₜ S.carrier := k
  have hgs : ContMDiff (𝓡 2) (𝓡 2) ∞ g := contMDiff_of_mem_diffeoGroup k.2
  have hgP : g '' P = P := k.2.2
  refine ⟨g ∘ e, k * f * k⁻¹, g.isEmbedding.comp he, hgs.comp hs,
    fun p => Manifold.Orientation.PreservesAt.comp (k.2.1.1.2.2 (e p)) (ho p)
      (hgs.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), ?_,
    by rw [image_comp, hc], fun p => ?_, fun x hx => ?_, ?_⟩
  · rw [range_comp, ← hgP]
    exact (disjoint_image_iff g.injective).2 hP
  · change g ((f : S.carrier ≃ₜ S.carrier) (g.symm (g (e p)))) = g (e (AnnulusTwist.twist 1 p))
    rw [g.symm_apply_apply, hfe]
  · change g ((f : S.carrier ≃ₜ S.carrier) (g.symm x)) = x
    rw [hfix, g.apply_symm_apply]
    rintro ⟨p, hp⟩
    exact hx ⟨p, by rw [comp_apply, hp, g.apply_symm_apply]⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hk, hφ, one_mul, inv_one,
      mul_one]

/-- The last stage of an isotopy supported off the marks is a diffeomorphism of trivial class. -/
private theorem exists_mk_eq_one {P U : Set S.carrier} (hU : Disjoint U P)
    {h : S.carrier → S.carrier} (hh : Canon.IsIsotopicToIdIn (𝓡 2) U h) :
    ∃ k : diffeoGroup S.orientation P, ⇑(k : S.carrier ≃ₜ S.carrier) = h ∧
      (QuotientGroup.mk k : Mod S.orientation P) = 1 := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hKU, hout⟩ := hh
  have hmem : ∀ t, (Φ t).toHomeomorph ∈ diffeoGroup S.orientation P := fun t => by
    refine ⟨⟨⟨(Φ t).contMDiff, (Φ t).symm.contMDiff, ?_⟩,
      fun x hx => ?_⟩, ?_⟩
    · refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1
        (Canon.IsCompactlyIsotopicToId.isOrientationPreserving (o := S.orientation.toOther)
          ⟨fun s => Φ (s * t), ?_, ?_, fun x => ?_, ?_, K, hK, fun s x hx => hout _ x hx⟩)
      · exact hΦ.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)
      · exact hΦ'.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)
      · simp [h0]
      · simp
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · have hfix : ∀ x ∈ P, Φ t x = x := fun x hx =>
        hout t x fun hxK => disjoint_left.1 hU (hKU hxK) hx
      exact (image_congr hfix).trans (image_id' P)
  refine ⟨⟨_, hmem 1⟩, h1, ?_⟩
  rw [← QuotientGroup.mk_one (smoothIsotopicToOne S.orientation P)]
  refine Mod.mk_eq_mk_iff.2 (SmoothIsotopicThrough.symm ?_)
  exact ⟨fun t => (Φ t).toHomeomorph, hmem, hΦ, Homeomorph.ext h0, rfl⟩

/-- A bounding pair of genus one can be moved off a point off the marks without changing the
classes of its twists. -/
private theorem exists_move [ConnectedSpace S.carrier] {P a b : Set S.carrier} (hP : P.Finite)
    {x : S.carrier} (hx : x ∉ P) (h : IsGenusOneBoundingPair P a b) {φa φb : Mod S.orientation P}
    (ha : IsDehnTwist S.orientation P a φa) (hb : IsDehnTwist S.orientation P b φb) :
    ∃ a' b', IsGenusOneBoundingPair P a' b' ∧ IsDehnTwist S.orientation P a' φa ∧
      IsDehnTwist S.orientation P b' φb ∧ x ∉ a' ∪ b' := by
  by_cases hxab : x ∈ a ∪ b
  swap
  · exact ⟨a, b, h, ha, hb, hxab⟩
  obtain ⟨⟨γa, hγa, hra⟩, ⟨γb, hγb, hrb⟩, hab, -, -, hca, hcb, -⟩ := id h
  have hac : IsClosed a := hra ▸ (isCompact_range hγa.continuous).isClosed
  have hbc : IsClosed b := hrb ▸ (isCompact_range hγb.continuous).isClosed
  have haux : ∀ {c d : Set S.carrier} {φ : Mod S.orientation P}, IsClosed d → Disjoint c d →
      IsConnected (d ∪ P)ᶜ → IsDehnTwist S.orientation P c φ → x ∈ c →
      ∃ y, y ∉ c ∧ y ∉ d ∧ ∃ k : diffeoGroup S.orientation P,
        (QuotientGroup.mk k : Mod S.orientation P) = 1 ∧ (k : S.carrier ≃ₜ S.carrier) y = x := by
    intro c d φ hd hcd hconn hc hxc
    obtain ⟨e, he, -, heU, heP, hcore, -⟩ := exists_band_of_isDehnTwist hc hd.isOpen_compl
      fun z hz => disjoint_left.1 hcd hz
    have hy : e (0, 1) ∈ (d ∪ P)ᶜ := fun h => h.elim (heU (mem_range_self _))
      (disjoint_left.1 heP (mem_range_self _))
    have hyc : e (0, 1) ∉ c := by
      rw [← hcore]
      rintro ⟨t, ht⟩
      exact zero_ne_one (he.injective_mod (t, 0) (0, 1) ht).1
    obtain ⟨m, hm, hmy⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 2)
      (hd.union hP.isClosed).isOpen_compl hconn.isPreconnected hy
      (show x ∈ (d ∪ P)ᶜ from fun h => h.elim (disjoint_left.1 hcd hxc) hx)
    obtain ⟨k, hkm, hk⟩ := exists_mk_eq_one (disjoint_compl_left.mono_right subset_union_right) hm
    exact ⟨_, hyc, fun hyd => hy (Or.inl hyd), k, hk, by rw [hkm, hmy]⟩
  obtain ⟨y, hya, hyb, k, hk, hky⟩ : ∃ y, y ∉ a ∧ y ∉ b ∧ ∃ k : diffeoGroup S.orientation P,
      (QuotientGroup.mk k : Mod S.orientation P) = 1 ∧ (k : S.carrier ≃ₜ S.carrier) y = x := by
    rcases hxab with hxa | hxb
    · exact haux hbc hab hcb ha hxa
    · obtain ⟨y, h1, h2, h3⟩ := haux hac hab.symm hca hb hxb
      exact ⟨y, h2, h1, h3⟩
  refine ⟨_, _, h.image _ k.2.2, ha.image k hk, hb.image k hk, ?_⟩
  rintro (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩) <;>
    obtain rfl := (k : S.carrier ≃ₜ S.carrier).injective (hzx.trans hky.symm)
  exacts [hya hz, hyb hz]

/-- **Bounding pairs as pairs of bands off a base point.**  Dehn twists about the curves of a
bounding pair of genus one have product `φa * φb⁻¹` the class of a bounding pair map of genus one
of the other part of the library, whose bands miss a given point off the marks. -/
theorem exists_isBoundingPair_notMem [ConnectedSpace S.carrier] {P a b : Set S.carrier}
    (hP : P.Finite) {x : S.carrier} (hx : x ∉ P) (h : IsGenusOneBoundingPair P a b)
    {φa φb : Mod S.orientation P} (ha : IsDehnTwist S.orientation P a φa)
    (hb : IsDehnTwist S.orientation P b φb) :
    ∃ (ea eb : ℝ × ℝ → S.carrier)
      (hab : Canon.IsBoundingPair S.orientation.toOther P 1 ea eb),
      x ∉ range ea ∧ x ∉ range eb ∧
      ∃ f : diffeoGroup S.orientation P,
        (∀ y, (f : S.carrier ≃ₜ S.carrier) y = (hab.map : S.carrier ≃ₜ S.carrier) y) ∧
        (QuotientGroup.mk f : Mod S.orientation P) = φa * φb⁻¹ := by
  obtain ⟨a', b', h', ha', hb', hx'⟩ := exists_move hP hx h ha hb
  obtain ⟨ea, eb, hab, hea, heb, hf⟩ := exists_isBoundingPair hP (finite_singleton x) h'
    (disjoint_singleton_left.2 hx') ha' hb'
  exact ⟨ea, eb, hab, disjoint_singleton_right.1 hea, disjoint_singleton_right.1 heb, hf⟩

end Surface
