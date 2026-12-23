/-
Diffeomorphic and glued extended bordisms with links in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.LinkImages
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Equivalence

/-!
# Diffeomorphisms and gluings of extended bordisms with links

Diffeomorphic extended bordisms with links give equivalent linked bordisms, and a gluing with the
union of the two links gives a linked bordism equivalent to the composite.

## Main results

* `BordismB.ExtendedBordismB.toLinked_isEquivalent`: along diffeomorphisms.
* `BordismB.ExtendedBordismB.IsGluing.toLinked_comp_isEquivalent`: along gluings.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein Skein.OtherBridge

noncomputable section

namespace BordismB.ExtendedBordismB

variable {M N P : ExtendedSurface}

/-- A linked bordism is the one of `(W, K)` as soon as a diffeomorphism onto `W` carries its
framed points to those of bands sweeping out `K`. -/
theorem isEquivalent_toLinked {x : Canon.LinkedBordism M.toOther N.toOther}
    {W : ExtendedBordismB M N} {K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    (hw : x.weight = W.weight)
    (φ : x.bordism.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      W.toBordismB.toOther.carrier)
    (hφ : Canon.IsOrientationPreserving x.bordism.orientation W.toBordismB.toOther.orientation φ)
    (hin : ∀ p, φ ∘ x.bordism.inCollar =ᶠ[𝓝 (p, 0)] W.toBordismB.toOther.inCollar)
    (hout : ∀ p, φ ∘ x.bordism.outCollar =ᶠ[𝓝 (p, 0)] W.toBordismB.toOther.outCollar)
    {n : ℕ} {b : Fin n → ℝ × ℝ → W.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    (hK : (K : Set W.toBordismB.carrier) = bandSet b)
    (hsupp : tangentMap (Canon.collarModel 2) (Canon.collarModel 2) φ '' x.link.support =
      tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toBordismB.toOtherDiffeomorph ''
        (bandLink hb.isBandGerm).support) :
    x.IsEquivalent (W.toLinked K) := by
  refine ⟨hw, φ, hφ, hin, hout, W.toBordismB.isIsotopic_toOtherLink_of_support hb hK ?_⟩
  exact (x.link.support_mapAt _ _).trans hsupp

/-- The linked bordism with the cores and widths of any bands sweeping out the link. -/
def toLinkedBands (W : ExtendedBordismB M N) {n : ℕ} {b : Fin n → ℝ × ℝ → W.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) : Canon.LinkedBordism M.toOther N.toOther where
  toWeightedBordism := W.toOtherWeighted
  link := bandLink (W.toBordismB.isBandFamily_toOther hb).isBandGerm
  link_subset_interior := (isGermOf_bandLink _).isInterior

/-- Its framed points. -/
theorem support_toLinkedBands (W : ExtendedBordismB M N) {n : ℕ}
    {b : Fin n → ℝ × ℝ → W.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b) :
    (W.toLinkedBands hb).link.support =
      tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toBordismB.toOtherDiffeomorph ''
        (bandLink hb.isBandGerm).support :=
  support_bandLink_comp hb.isBandGerm (W.toBordismB.isBandFamily_toOther hb).isBandGerm
    fun _ _ => W.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _

/-- It is equivalent to that of the link. -/
theorem toLinkedBands_isEquivalent (W : ExtendedBordismB M N) {n : ℕ}
    {b : Fin n → ℝ × ℝ → W.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    {K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    (hK : (K : Set W.toBordismB.carrier) = bandSet b) :
    (W.toLinkedBands hb).IsEquivalent (W.toLinked K) := by
  refine isEquivalent_toLinked rfl (Diffeomorph.refl _ _ _) (Canon.isOrientationPreserving_id _)
    (fun _ => .rfl) (fun _ => .rfl) hb hK ?_
  rw [support_toLinkedBands]
  exact (congrArg (fun f => f '' _) (tangentMap_id (I := Canon.collarModel 2)
    (M := W.toBordismB.toOther.carrier))).trans (image_id _)

/-- Diffeomorphic extended bordisms with links give equivalent linked bordisms. -/
theorem toLinked_isEquivalent {W W' : ExtendedBordismB M N}
    {K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    {K' : FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier}
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hψ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p)
    (hw : W.weight = W'.weight)
    (hK : (K' : Set W'.toBordismB.carrier) = ψ '' (K : Set W.toBordismB.carrier)) :
    (W.toLinked K).IsEquivalent (W'.toLinked K') := by
  obtain ⟨n, b, hb, hbK, hint⟩ := W.toBordismB.exists_bands_interior K
  have hb' := (BordismB.isBandFamily_comp_interior ψ.injective
    (fun w _ => ψ.isLocalDiffeomorph w) hb hint).1
  refine (W.toLinkedBands_isEquivalent hb hbK).symm.trans ?_
  let φ := W.toBordismB.toOtherDiffeomorph.symm.trans (ψ.trans W'.toBordismB.toOtherDiffeomorph)
  have hc : ∀ {A : Type} [TopologicalSpace A] (x : A) {ε : ℝ}, 0 < ε →
      ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), p.swap.1.1 0 < ε := fun x ε hε =>
    (Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simpa using hε)
  refine isEquivalent_toLinked hw φ (fun x => ?_) (fun p => ?_) (fun p => ?_) hb'
    (by rw [hK, hbK, bandSet_comp]; rfl) ?_
  · obtain ⟨x, rfl⟩ := W.toBordismB.toOtherPoint.surjective x
    exact IsGluing.preservesOrientationAt_toOtherPoint
      (ψ.mdifferentiable (by simp) x) (hψ x)
  · obtain ⟨ε, hε, he⟩ := hin
    filter_upwards [hc p hε] with q hq
    exact congrArg W'.toBordismB.toOtherPoint (he q.swap hq)
  · obtain ⟨ε, hε, he⟩ := hout
    filter_upwards [hc p hε] with q hq
    exact congrArg W'.toBordismB.toOtherPoint (he q.swap hq)
  · rw [support_toLinkedBands]
    refine (Canon.image_image_tangentMap
      (fun _ _ => W.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)
      (fun _ _ => φ.mdifferentiable (by simp) _)).trans ?_
    rw [support_bandLink_comp hb.isBandGerm hb'.isBandGerm
      (fun _ _ => ψ.mdifferentiable (by simp) _)]
    refine ((Canon.image_image_tangentMap (fun _ _ => ψ.mdifferentiable (by simp) _)
        (fun _ _ => W'.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)).trans ?_).symm
    rfl

/-- Off the boundary a point is on neither seam. -/
theorem notMem_seam {S T : ClosedOrientedManifold 2} (W : BordismB S T) {w : W.carrier}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  have hb : w ∉ (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => h hw
  rw [W.boundary_eq] at hb
  exact ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h)⟩

/-- **A gluing with the union of the links** is the composite. -/
theorem IsGluing.toLinked_comp_isEquivalent {W₁ : ExtendedBordismB M N}
    {W₂ : ExtendedBordismB N P} {X : ExtendedBordismB M P}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    {K₁ : FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier}
    {K₂ : FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier}
    {K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hK : (K : Set X.toBordismB.carrier) =
      j₁ '' (K₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (K₂ : Set W₂.toBordismB.carrier)) :
    ((W₁.toLinked K₁).comp (W₂.toLinked K₂)).IsEquivalent (X.toLinked K) := by
  have hg := h.1
  obtain ⟨n₁, b₁, hb₁, hbK₁, hi₁⟩ := W₁.toBordismB.exists_bands_interior K₁
  obtain ⟨n₂, b₂, hb₂, hbK₂, hi₂⟩ := W₂.toBordismB.exists_bands_interior K₂
  have hl₁ : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ w := fun w hw =>
    hg.isLocalDiffeomorphAt_left w (notMem_seam _ hw).2
  have hl₂ : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ w := fun w hw =>
    hg.isLocalDiffeomorphAt_right w (notMem_seam _ hw).1
  obtain ⟨hc₁, -⟩ := BordismB.isBandFamily_comp_interior hg.injective_left hl₁ hb₁ hi₁
  obtain ⟨hc₂, -⟩ := BordismB.isBandFamily_comp_interior hg.injective_right hl₂ hb₂ hi₂
  have hd : Disjoint (bandSet fun i p => j₁ (b₁ i p)) (bandSet fun i p => j₂ (b₂ i p)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨i, s, t, ht, rfl⟩ ⟨k, s', t', ht', h'⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 h'.symm
    exact (notMem_seam W₁.toBordismB (hi₁ i _)).2
      ((BordismB.IsGluing.mem_outSeam_iff _ _).2 ⟨y, hy⟩)
  refine ((W₁.toLinkedBands_isEquivalent hb₁ hbK₁).symm.comp
    (W₂.toLinkedBands_isEquivalent hb₂ hbK₂).symm).trans ?_
  obtain ⟨φ, hφ, hin, hout, hl, hr⟩ := hg.exists_toOtherDiffeomorph
  refine isEquivalent_toLinked (h.weight_eq_other.symm) φ hφ hin hout (hc₁.append hc₂ hd)
    (by rw [hK, hbK₁, hbK₂, bandSet_append, bandSet_comp, bandSet_comp]) ?_
  rw [support_bandLink_append hc₁.isBandGerm hc₂.isBandGerm, image_union,
    support_bandLink_comp hb₁.isBandGerm hc₁.isBandGerm
      (fun i _ => (hl₁ _ (hi₁ i _)).mdifferentiableAt (by simp)),
    support_bandLink_comp hb₂.isBandGerm hc₂.isBandGerm
      (fun i _ => (hl₂ _ (hi₂ i _)).mdifferentiableAt (by simp)),
    Canon.LinkedBordism.image_support_comp _ _ (fun _ _ => φ.mdifferentiable (by simp) _),
    support_toLinkedBands, support_toLinkedBands]
  congr 1
  · refine (Canon.image_image_tangentMap
        (fun _ _ => W₁.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)
          fun v hv => ?_).trans (Eq.trans ?_ (Canon.image_image_tangentMap (fun v hv => ?_)
        (fun _ _ => X.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)).symm)
    rotate_left
    · exact congrArg (fun f => tangentMap _ _ f '' _) (funext hl)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (hl₁ _ (hi₁ i (t, 0))).mdifferentiableAt (by simp)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (φ.mdifferentiable (by simp) _).comp _
        ((Canon.LinkedBordism.isLocalDiffeomorphAt_inl _ _
          (((W₁.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff
            (by simp)).1 (hi₁ i (t, 0)))).mdifferentiableAt (by simp))
  · refine (Canon.image_image_tangentMap
        (fun _ _ => W₂.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)
          fun v hv => ?_).trans (Eq.trans ?_ (Canon.image_image_tangentMap (fun v hv => ?_)
        (fun _ _ => X.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)).symm)
    rotate_left
    · exact congrArg (fun f => tangentMap _ _ f '' _) (funext hr)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (hl₂ _ (hi₂ i (t, 0))).mdifferentiableAt (by simp)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (φ.mdifferentiable (by simp) _).comp _
        ((Canon.LinkedBordism.isLocalDiffeomorphAt_inr _ _
          (((W₂.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff
            (by simp)).1 (hi₂ i (t, 0)))).mdifferentiableAt (by simp))

end BordismB.ExtendedBordismB
