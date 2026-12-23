/-
The vectors of the links of a handlebody, read in the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.HandlebodyClause
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.Bordism.Links
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# Quotients of skein modules by vectors of bordisms

Cores and widths map the skein module of a bordism onto that of its copy in the other part of the library,
since every link there can be pushed into the interior.  So where the vectors of the links in a
bordism from a surface without points are a linear quotient of the skein module there, they are
one of the skein module here.

## Main results

* `BordismB.exists_surjective_toOther_skeinModule`: the map of skein modules is onto.
* `BordismB.ExtendedBordismB.exists_surjective_vector`: the quotient.
-/

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- **Cores and widths map the skein module onto that of the copy**, a framed link going to the
link that it gives there. -/
theorem exists_surjective_toOther_skeinModule (W : BordismB S T) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ G : SkeinModule W.orientation R A →ₗ[R] Canon.SkeinModule W.toOther.orientation R A,
      Surjective G ∧ ∀ K : FramedLink (𝓡∂ (2 + 1)) W.carrier,
        G (SkeinModule.mk W.orientation R A K) =
          Canon.SkeinModule.mk W.toOther.orientation R A (W.toOtherLink K) := by
  obtain ⟨G, hG⟩ := W.exists_hom_toOther_skeinModule R A
  have hmk : ∀ K : FramedLink (𝓡∂ (2 + 1)) W.carrier,
      G (SkeinModule.mk W.orientation R A K) =
        Canon.SkeinModule.mk W.toOther.orientation R A (W.toOtherLink K) := fun K =>
    hG _ _ K.exists_bands.choose_spec.choose_spec.1 K K.exists_bands.choose_spec.choose_spec.2
  refine ⟨G, fun x => ?_, hmk⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, (map_zero G).trans (map_zero _).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add G a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ x y).symm)⟩
  | single c r =>
    induction c using Quotient.inductionOn with
    | h L =>
      obtain ⟨g, hg, hgK⟩ := Canon.exists_inward_family (I := Canon.collarModel 2) (K := L.image)
        L.isCompact_image
      let L' := L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)
      have hL' : IsInterior L' := fun x hx => by
        rw [Canon.FramedLink.image_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hgK 1 one_ne_zero y hy
      obtain ⟨K', hK'⟩ := Quotient.exists_rep (linkClass L')
      obtain ⟨K, hK⟩ := W.exists_framedLink_eq_preimage K'
      have he : Canon.LinkClass.mk L = Canon.LinkClass.mk (W.toOtherLink K) := Quotient.sound
        ((hg.isIsotopic_map L).trans _ _ _ (W.isIsotopic_toOtherLink hK hL' hK'.symm))
      refine ⟨r • SkeinModule.mk W.orientation R A K, ?_⟩
      rw [map_smul, hmk]
      refine ((Submodule.mkQ _).map_smul r (Finsupp.single _ 1)).symm.trans (congrArg _ ?_)
      rw [Finsupp.smul_single', mul_one]
      exact congrArg (fun c => Finsupp.single c r) he.symm

namespace ExtendedBordismB

variable {E S : ExtendedSurface} [IsEmpty E.surface.carrier]

/-- **The vectors of the links of a bordism** from a surface without points are a quotient of
its skein module, if they are one of the skein module of its copy. -/
theorem exists_surjective_vector
    (θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ)
    (A : ℂˣ) (H : ExtendedBordismB E S)
    (h : ∃ q : Canon.SkeinModule H.toBordismB.toOther.orientation ℂ A →ₗ[ℂ]
        Canon.bhmvSpace θ S.toOther,
      Surjective q ∧ ∀ (L : Canon.FramedLink (Canon.collarModel 2) H.toBordismB.toOther.carrier)
        (hL : ∀ i t, (L.band i t).proj ∈
          (Canon.collarModel 2).interior H.toBordismB.toOther.carrier),
        q (Canon.SkeinModule.mk H.toBordismB.toOther.orientation ℂ A L) =
          Canon.bhmvSpace.vector θ
            (H.toOtherWeighted.withLink L hL).withEmptySource) :
    ∃ f : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] Canon.bhmvSpace θ S.toOther,
      Surjective f ∧ ∀ K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
        f (SkeinModule.mk H.toBordismB.orientation ℂ A K) =
          Canon.bhmvSpace.vector θ (H.toLinked K).withEmptySource := by
  obtain ⟨G, hG, hmk⟩ := H.toBordismB.exists_surjective_toOther_skeinModule ℂ A
  obtain ⟨q, hq, hqmk⟩ := h
  refine ⟨q.comp G, hq.comp hG, fun K => ?_⟩
  rw [LinearMap.comp_apply, hmk]
  exact hqmk _ fun i t => H.toBordismB.isInterior_toOtherLink K _
    ((H.toBordismB.toOtherLink K).proj_band_mem_image i t)

/-- For a bordism whose manifold is a handlebody, a surjection from the skein modules of the
handlebodies of the other part of the library onto the spaces of `θ` gives one from its skein module. -/
theorem exists_surjective_vector_of_isHandlebody
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    {A : ℂˣ}
    (hquot : ∀ (T : Canon.ExtendedSurface) (g : ℕ)
      (X : Canon.WeightedBordism Canon.ExtendedSurface.empty T),
      Canon.IsHandlebody g X.bordism.carrier →
      ∃ q : Canon.SkeinModule (I := (𝓡 2).prod (𝓡∂ 1)) X.bordism.orientation ℂ A →ₗ[ℂ]
          Canon.bhmvSpace θ T,
        Surjective q ∧ ∀ (L : Canon.FramedLink ((𝓡 2).prod (𝓡∂ 1)) X.bordism.carrier)
          (hL : ∀ i t, (L.band i t).proj ∈ ((𝓡 2).prod (𝓡∂ 1)).interior X.bordism.carrier),
          q (Canon.SkeinModule.mk (I := (𝓡 2).prod (𝓡∂ 1)) X.bordism.orientation ℂ A L) =
            Canon.bhmvSpace.vector θ ⟨X, L, Canon.LinkedBordism.image_subset_interior hL⟩)
    (H : ExtendedBordismB E S) {g : ℕ}
    (hg : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) :
    ∃ f : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] Canon.bhmvSpace θ S.toOther,
      Surjective f ∧ ∀ K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
        f (SkeinModule.mk H.toBordismB.orientation ℂ A K) =
          Canon.bhmvSpace.vector θ (H.toLinked K).withEmptySource :=
  H.exists_surjective_vector θ A (hquot S.toOther g
    ⟨H.toBordismB.toOther.withEmptySource, H.weight⟩ (H.toBordismB.isHandlebody_toOther hg))

end ExtendedBordismB

end BordismB

end
