/-
The class of the image of a framed link under a smooth embedding, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.Skein.Stack
import Canon.Skein.Functoriality

/-!
# Thickenings along embeddings

A smooth injective orientation-preserving map carries the thickening of a framed link to the
thickening of its image.

## Main results

* `Skein.OtherBridge.linkClass_map`: thickening commutes with embeddings.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A smooth injective orientation-preserving map carries the thickening of a framed link to the
thickening of its image. -/
theorem linkClass_map {f : M → M'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (himm : ∀ x, Injective (mfderiv I I' f x))
    {L : Canon.FramedLink I M} (hL : IsInterior L) {K : FramedLink I M}
    (hK : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K) :
    linkClass (L.map hf hinj himm) =
      Quotient.mk (FramedLink.isotopySetoid I' M') (K.map f) := by
  obtain ⟨b, hb, hband⟩ := exists_isGermOf hL
  set b' : Fin L.numComponents → ℝ × ℝ → M' := fun i p => f (b i p) with hb'
  have hgerm : IsBandGerm I' b' := by
    refine ⟨fun i => hf.comp (hb.1 i), fun i s t => congrArg f (hb.2.1 i s t), fun i s => ?_,
      fun i j s s' e => hb.2.2.2.1 i j s s' (hinj e),
      fun i s => isInteriorPoint_of_preserves hf ho (hb.2.2.2.2 i s)⟩
    rw [show b' i = f ∘ b i from rfl,
      mfderiv_comp _ (hf.mdifferentiableAt (by simp)) ((hb.1 i).mdifferentiableAt (by simp))]
    exact (himm _).comp (hb.2.2.1 i s)
  have hgermOf : IsGermOf (L.map hf hinj himm) b' := by
    refine ⟨hgerm, fun i t => ?_⟩
    show tangentMap 𝓘(ℝ, ℝ × ℝ) I' (f ∘ b i) _ = tangentMap I I' f (L.band i t)
    rw [tangentMap_comp (hf.mdifferentiable (by simp)) ((hb.1 i).mdifferentiable (by simp)),
      comp_apply]
    exact congrArg (tangentMap I I' f) (hband i t)
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hb
  have hfam : IsBandFamily I (thinBand ε b) := hthin ε hε le_rfl
  let K₀ : FramedLink I M := ⟨bandSet (thinBand ε b), _, _, hfam, rfl⟩
  have hK₀ : K.IsotopicB K₀ := Quotient.exact
    (s := FramedLink.isotopySetoid I M) (by
      rw [← hK, linkClass_eq_germClass ⟨hb, hband⟩, germClass_eq hb hε hfam K₀ rfl])
  have himage : f '' (K₀ : Set M) = bandSet (thinBand ε b') := by
    show f '' bandSet (thinBand ε b) = _
    rw [← bandSet_comp f]
    rfl
  let K₁ : FramedLink I' M' := ⟨bandSet (thinBand ε b'), _, _,
    hfam.comp_of_preserves hf hinj ho, rfl⟩
  refine (linkClass_eq_germClass hgermOf).trans ?_
  refine (germClass_eq hgerm hε (hfam.comp_of_preserves hf hinj ho) K₁ rfl).trans ?_
  refine (Quotient.sound (s := FramedLink.isotopySetoid I' M') ?_).symm
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine FramedLink.IsotopicB.of_image_union hf hinj ho hc
    (by rw [← hce]; exact disjoint_empty _) hK₀ _ _ ?_ ?_
  · rw [← hce, union_empty]
    exact FramedLink.coe_ofSet_image hf hinj ho K
  · rw [← hce, union_empty, himage]
    rfl

end Skein.OtherBridge
