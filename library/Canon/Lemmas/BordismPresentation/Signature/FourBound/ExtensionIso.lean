/-
Recognising an extended filling.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Extension
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# Recognising extended fillings

A filling covered by a filling and a cobordism which meet on their glued ends alone, with the end
of the cobordism its end, is isomorphic to the extension.  So extensions are natural in the
diffeomorphisms of both ends.

## Main results

* `BordismPresentation.Signature.Filling.nonempty_iso_extend`: the recognition.
* `BordismPresentation.Signature.Filling.nonempty_iso_extend_of_map`: naturality.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

namespace Filling

variable {Y Y' : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A : Filling Y)
  (H : EndCobordism Y Y')

/-- **Recognition of an extension**: a filling covered by images of the filling and of the
cobordism, glued as in the extension, is isomorphic to it. -/
theorem nonempty_iso_extend (C : Filling Y') (f : A.carrier → C.carrier)
    (g : H.carrier → C.carrier) (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f)
    (hg : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g) (hfi : Injective f) (hgi : Injective g)
    (hfp : A.orientation.Preserves C.orientation f)
    (hgp : H.orientation.Preserves C.orientation g)
    (hend : ∀ p, g (H.inMap p) = f (A.endMap p))
    (hmeet : ∀ x z, f x = g z → x ∈ range A.endMap) (hcov : range f ∪ range g = univ)
    (hout : ∃ a c : ℝ, ∀ t y, a < t → g (H.outMap (t, y)) = C.endMap (t + c, y)) :
    Nonempty (Iso (A.extend H) C) := by
  let F : (A.extendGluing H).Space → C.carrier := (A.extendGluing H).desc f g
  have hagree : ∀ x ∈ (A.extendGluing H).U, f x = g ((A.extendGluing H).σ x) := by
    rintro _ ⟨p, rfl⟩
    simp [extendGluing, hend]
  have hinj : Injective F := Manifold.OpenGluing.injective_desc _ hagree hfi hgi fun x z he => by
    obtain ⟨p, rfl⟩ := hmeet x z he
    exact ⟨mem_range_self p, hgi ((hagree _ (mem_range_self p)).symm.trans he)⟩
  have hsurj : Surjective F := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨a, ha⟩ | ⟨z, hz⟩
    · exact ⟨(A.extendGluing H).inl a, ha⟩
    · exact ⟨(A.extendGluing H).inr z, ((A.extendGluing H).desc_inr hagree z).trans hz⟩
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F :=
    Manifold.OpenGluing.isLocalDiffeomorph_desc (A.isSmooth_extendGluing H) hagree hf hg
  have hpres : (A.extend H).orientation.Preserves C.orientation F :=
    Manifold.OpenGluing.preserves_desc
      ⟨fun x hx => ((A.isSmooth_extendGluing H).1 x hx).of_le (by simp),
        fun x hx => ((A.isSmooth_extendGluing H).2 x hx).of_le (by simp)⟩
      (A.preserves_inl_extend H) (A.preserves_inr_extend H) hagree
      (hf.contMDiff.of_le (by simp)) (hg.contMDiff.of_le (by simp)) hfp hgp
  obtain ⟨a, c, hac⟩ := hout
  exact ⟨{
    toDiffeomorph := hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩
    preserves := hpres
    eventually_end := ⟨a, c, fun t y ht =>
      ((A.extendGluing H).desc_inr hagree _).trans (hac t y ht)⟩ }⟩

/-- **Naturality of extensions**: a diffeomorphism of cobordisms over diffeomorphisms of the ends
gives an isomorphism of the extensions of a filling, renamed along them. -/
theorem nonempty_iso_extend_of_map {Y₁ Y₁' : ClosedOrientedManifold 3} [Nonempty Y₁.carrier]
    [Nonempty Y'.carrier]
    (H₁ : EndCobordism Y₁ Y₁') (φ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₁.carrier)
    (hφ : Y.orientation.Preserves Y₁.orientation φ)
    (ψ : Y'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₁'.carrier)
    (hψ : Y'.orientation.Preserves Y₁'.orientation ψ) (G : H.carrier → H₁.carrier)
    (hG : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G) (hGb : Bijective G)
    (hGp : H.orientation.Preserves H₁.orientation G)
    (hin : ∀ t y, G (H.inMap (t, y)) = H₁.inMap (t, φ y))
    (hout : ∃ a c : ℝ, ∀ t y, a < t → G (H.outMap (t, y)) = H₁.outMap (t + c, ψ y)) :
    Nonempty (Iso ((A.map φ hφ).extend H₁) ((A.extend H).map ψ hψ)) := by
  let G' := hG.diffeomorphOfBijective hGb
  have hG'p : H₁.orientation.Preserves H.orientation G'.symm :=
    (show H.orientation.Preserves H₁.orientation G' from hGp).diffeomorph_symm
  have hin' : ∀ p : ℝ × Y₁.carrier, G'.symm (H₁.inMap p) = H.inMap (p.1, φ.symm p.2) := fun p =>
    G'.injective ((G'.apply_symm_apply _).trans (by
      show _ = G (H.inMap _)
      rw [hin, φ.apply_symm_apply]))
  obtain ⟨a, c, hac⟩ := hout
  refine nonempty_iso_extend _ _ _ (A.extendGluing H).inl
    (fun z => (A.extendGluing H).inr (G'.symm z))
    (fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H) x)
    (fun z => IsLocalDiffeomorphAt.comp (𝓡 4) (A.extendGluing H).Space
      (G'.symm.isLocalDiffeomorph z)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H) _))
    (A.extendGluing H).inl_injective
    ((A.extendGluing H).inr_injective.comp G'.symm.injective) (A.preserves_inl_extend H)
    (fun z => (A.preserves_inr_extend H _).comp (hG'p z)
      ((Manifold.OpenGluing.contMDiff_inr (A.isSmooth_extendGluing H) _).mdifferentiableAt
        (by simp))
      ((G'.symm.contMDiff z).mdifferentiableAt (by simp)))
    (fun p => ?_) (fun x z he => ?_) (eq_univ_of_forall fun w => ?_) ⟨a + c, -c, fun t y ht => ?_⟩
  · show (A.extendGluing H).inr (G'.symm (H₁.inMap p)) = _
    rw [hin' p, A.inr_inMap]
    rfl
  · obtain ⟨p, rfl, -⟩ := (A.inl_eq_inr_extend_iff H).1 he
    exact ⟨(p.1, φ p.2), by simp [Filling.map, Prod.map]⟩
  · obtain ⟨x | z, rfl⟩ := (A.extendGluing H).surjective_proj w
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨G z, congrArg (A.extendGluing H).inr (G'.symm_apply_apply z)⟩
  · show (A.extendGluing H).inr (G'.symm (H₁.outMap (t, y))) =
      (A.extendGluing H).inr (H.outMap (t + -c, ψ.symm y))
    refine congrArg _ (G'.injective ((G'.apply_symm_apply _).trans ?_))
    show _ = G (H.outMap _)
    rw [hac _ _ (by linarith), ψ.apply_symm_apply, neg_add_cancel_right]

end Filling

end BordismPresentation.Signature
