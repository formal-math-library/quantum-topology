/-
Links of bands carried by maps of bordisms.
-/
import Canon.Bridge.Proofs.Bordism.Links
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.Stack
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Links of bands carried by maps of bordisms

Bands can be chosen with all values in the interior, where the inclusions of a gluing and of a
disjoint union are local diffeomorphisms.  The framed points of cores and widths are carried by
differentials, so a link with those framed points is, up to isotopy, the link of the image bands.

## Main results

* `BordismB.exists_bands_interior`: bands with values in the interior.
* `BordismB.isIsotopic_toOtherLink_of_support`: the link is determined by its framed points.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.OtherBridge

noncomputable section

namespace BordismB

variable {S T S' T' : ClosedOrientedManifold 2}

/-- A framed link in a bordism is swept out by bands all of whose values are interior points. -/
theorem exists_bands_interior (W : BordismB S T) (K : FramedLink (𝓡∂ (2 + 1)) W.carrier) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W.carrier), IsBandFamily (𝓡∂ (2 + 1)) b ∧
      (K : Set W.carrier) = bandSet b ∧ ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (b i p) := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  let U : TopologicalSpace.Opens W.carrier :=
    ⟨(𝓡∂ (2 + 1)).interior W.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨b', hb', h⟩ := hb.exists_opens (U := U) hb.2.2.2.2
  refine ⟨n, fun i p => (b' i p).1, hb'.subtype_val, ?_, fun i p => (b' i p).2⟩
  rw [bandSet_comp Subtype.val b']
  exact hK.trans (image_val_bandSet (U := (U : Set W.carrier)) h).symm

/-- An injective map that is a local diffeomorphism at the interior points carries bands with
interior values to bands with interior values. -/
theorem isBandFamily_comp_interior {W : BordismB S T} {X : BordismB S' T'}
    {f : W.carrier → X.carrier} (hinj : Injective f)
    (hf : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f w)
    {n : ℕ} {b : Fin n → ℝ × ℝ → W.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    (hint : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (b i p)) :
    IsBandFamily (𝓡∂ (2 + 1)) (fun i p => f (b i p)) ∧
      ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (f (b i p)) := by
  refine ⟨⟨fun i p => (hf _ (hint i p)).contMDiffAt.comp p (hb.1 i p), fun i s t => by
      show f (b i (s + 1, t)) = _
      rw [hb.2.1], fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => hb.2.2.2.1 i j s t s' t' ht ht' (hinj h),
    fun i s t _ => ((hf _ (hint i _)).isInteriorPoint_iff (by simp)).1 (hint i _)⟩,
    fun i p => ((hf _ (hint i p)).isInteriorPoint_iff (by simp)).1 (hint i p)⟩
  change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (f ∘ b i) (s, t))
  rw [mfderiv_comp _ ((hf _ (hint i _)).mdifferentiableAt (by simp))
      ((hb.1 i).mdifferentiableAt (by simp))]
  exact ((hf _ (hint i _)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (hb.2.2.1 i s t ht)

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I ∞ A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]
  [IsManifold J ∞ B]

/-- The framed points of the cores and widths of image bands are the images of those of the
bands. -/
theorem support_bandLink_comp {n : ℕ} {b : Fin n → ℝ × ℝ → A} (hb : IsBandGerm I b)
    {f : A → B} (hfb : IsBandGerm J fun i p => f (b i p))
    (hf : ∀ i t, MDifferentiableAt I J f (b i (t, 0))) :
    (bandLink hfb).support = tangentMap I J f '' (bandLink hb).support := by
  rw [Canon.FramedLink.support, Canon.FramedLink.support, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext fun t =>
    tangentMap_comp_at _ (hf i t) ((hb.1 i).mdifferentiableAt (by simp)))

/-- The framed points of two germs put together. -/
theorem support_bandLink_append {n n' : ℕ} {b : Fin n → ℝ × ℝ → A} {b' : Fin n' → ℝ × ℝ → A}
    (hb : IsBandGerm I b) (hb' : IsBandGerm I b') (h : IsBandGerm I (Fin.append b b')) :
    (bandLink h).support = (bandLink hb).support ∪ (bandLink hb').support := by
  ext v
  simp only [Canon.FramedLink.support, bandLink, mem_union, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, t, by rw [Fin.append_left]⟩
    | right i => exact Or.inr ⟨i, t, by rw [Fin.append_right]⟩
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    · exact ⟨Fin.castAdd n' i, t, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n i, t, by rw [Fin.append_right]⟩

end Support

/-- **A link with the framed points of the cores and widths** of any bands sweeping out `K` is
isotopic to the link of `K`. -/
theorem isIsotopic_toOtherLink_of_support (W : BordismB S T)
    {K : FramedLink (𝓡∂ (2 + 1)) W.carrier} {n : ℕ} {b : Fin n → ℝ × ℝ → W.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) (hK : (K : Set W.carrier) = bandSet b)
    {L : Canon.FramedLink (Canon.collarModel 2) W.toOther.carrier}
    (hL : L.support = tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph ''
      (bandLink hb.isBandGerm).support) :
    L.IsIsotopic (W.toOtherLink K) := by
  have hb' := W.isBandFamily_toOther hb
  refine (Canon.FramedLink.isIsotopic_of_support_eq ?_).trans _ _ _
    (W.isIsotopic_toOtherLink (K' := ⟨_, n, _, hb', rfl⟩) ?_
        (isGermOf_bandLink hb'.isBandGerm).isInterior
      ((linkClass_eq_germClass (isGermOf_bandLink hb'.isBandGerm)).trans
        (germClass_eq_of_isBandFamily hb' _ rfl)))
  · rw [hL, support_bandLink_comp hb.isBandGerm hb'.isBandGerm
      fun _ _ => W.toOtherDiffeomorph.mdifferentiable (by simp) _]
  · show bandSet (fun i p => W.toOtherDiffeomorph (b i p)) = _
    rw [hK, bandSet_comp]

end BordismB
