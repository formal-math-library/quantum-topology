/-
Skein triples in manifolds with boundary come from Kauffman triples in the interior.
-/
import Canon.Bridge.Proofs.Skein.InverseTriple
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.CoreComplement.TripleOpens

/-!
# Skein triples and Kauffman triples, with boundary

Framed links of bands and oriented balls lie in the interior, which is a manifold without
boundary.  So a skein triple of a manifold with boundary is one of its interior, comes there from
a Kauffman triple, and the inclusion carries this to a Kauffman triple of the whole manifold, of
links in the interior.

## Main results

* `Skein.OtherBridge.exists_isKauffmanTriple_isInterior_of_isSkeinTriple`: the triple.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The interior, as an open part of the manifold. -/
def interiorPart : TopologicalSpace.Opens M :=
  ⟨I.interior M, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩

/-- The interior has no boundary. -/
instance : BoundarylessManifold I (interiorPart I M) where
  isInteriorPoint' {x} :=
    ((Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (interiorPart I M) x).isInteriorPoint_iff
      (by simp)).2 x.2

variable [T2Space M]

/-- **Skein triples come from Kauffman triples of links in the interior**, also in a manifold
with boundary. -/
theorem exists_isKauffmanTriple_isInterior_of_isSkeinTriple (o : Manifold.Orientation I M)
    {K K₀ K₁ : FramedLink I M} (h : IsSkeinTriple o K K₀ K₁) :
    ∃ L LA LB : Canon.FramedLink I M, Canon.Skein.IsKauffmanTriple o.toOther L LA LB ∧
      (IsInterior L ∧ IsInterior LA ∧ IsInterior LB) ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
      linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
      linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁ := by
  have hsub : ∀ K : FramedLink I M, (K : Set M) ⊆ interiorPart I M := fun K x hx => by
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    obtain ⟨i, s, t, ht, rfl⟩ := hK.subset hx
    exact hb.2.2.2.2 i s t ht
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hat⟩ := KCF.isSkeinTriple_iff_exists.1 h
  have hball : φ '' standardBall ⊆ interiorPart I M := image_subset_iff.2 fun _ _ =>
    isInteriorPoint_of_preserves hat.ball.1 hat.ball.2.1 BoundarylessManifold.isInteriorPoint
  obtain ⟨U, U₀, U₁, hU, eU, eU₀, eU₁⟩ :=
    CoreComplement.exists_isSkeinTriple_opens hat hball (hsub K) (hsub K₀) (hsub K₁)
  obtain ⟨L, LA, LB, hL, hK, hA, hB⟩ := exists_isKauffmanTriple_of_isSkeinTriple _ hU
  have hv : ContMDiff I I ∞ (Subtype.val : interiorPart I M → M) := contMDiff_subtype_val
  have ho := o.restrictOpens_preserves (interiorPart I M)
  have himm : ∀ x, Injective (mfderiv I I (Subtype.val : interiorPart I M → M) x) := fun x =>
    injective_mfderiv_of_preserves ho x
  have ho' : Canon.IsOrientationPreserving (o.restrictOpens (interiorPart I M)).toOther o.toOther
      (Subtype.val : interiorPart I M → M) :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho
  have hmap : ∀ (L : Canon.FramedLink I (interiorPart I M)) (U : FramedLink I (interiorPart I M))
      (K : FramedLink I M), linkClass L = Quotient.mk (FramedLink.isotopySetoid I _) U →
      Subtype.val '' (U : Set (interiorPart I M)) = (K : Set M) →
      IsInterior (L.map hv Subtype.val_injective himm) ∧
      linkClass (L.map hv Subtype.val_injective himm) =
        Quotient.mk (FramedLink.isotopySetoid I M) K := by
    intro L U K hc he
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Canon.FramedLink.image_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    · rw [linkClass_map hv Subtype.val_injective ho himm
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hc]
      exact congrArg _ (FramedLink.ext
        ((FramedLink.coe_ofSet_image hv Subtype.val_injective ho U).trans he))
  obtain ⟨hi, hc⟩ := hmap L U K hK eU
  obtain ⟨hiA, hcA⟩ := hmap LA U₀ K₀ hA eU₀
  obtain ⟨hiB, hcB⟩ := hmap LB U₁ K₁ hB eU₁
  refine ⟨_, _, _, hL.map_union hv Subtype.val_injective ho' (C := ∅) (by simp) ?_ ?_ ?_,
    ⟨hi, hiA, hiB⟩, hc, hcA, hcB⟩ <;>
    rw [Canon.FramedLink.support_map, union_empty]

end Skein.OtherBridge

end
