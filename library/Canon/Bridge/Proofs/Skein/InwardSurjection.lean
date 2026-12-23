/-
A surjection from the skein module of the other part of the library onto ours, for compact manifolds with
boundary.
-/
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.InteriorExtension
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Skein modules of compact manifolds with boundary

Links of the other part of the library may touch the boundary, ours do not.  An inward family pushes a compact
manifold into its interior; a link pushed by its member at time one has a class of annuli, and
this gives a linear map from the skein module of the other part of the library onto ours.

## Main results

* `Skein.OtherBridge.exists_surjective_of_inward`: the surjection.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A link pushed by the member at time one of an inward family. -/
def pushedLink {g : ℝ → M → M} (hg : Canon.IsInwardFamily I g) (L : Canon.FramedLink I M) :
    Canon.FramedLink I M :=
  L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A family that pushes every point into the interior pushes every link into the interior. -/
theorem isInterior_pushedLink {g : ℝ → M → M} (hg : Canon.IsInwardFamily I g)
    (hint : ∀ x, I.IsInteriorPoint (g 1 x)) (L : Canon.FramedLink I M) :
    IsInterior (pushedLink hg L) := by
  intro x hx
  rw [pushedLink, Canon.FramedLink.image_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact hint y

/-- Isotopic links have the same class once pushed into the interior. -/
theorem linkClass_pushedLink_eq_of_step {g : ℝ → M → M} (hg : Canon.IsInwardFamily I g)
    (hint : ∀ x, I.IsInteriorPoint (g 1 x)) {L L' : Canon.FramedLink I M}
    (h : Canon.FramedLink.IsotopyStep L L') :
    linkClass (pushedLink hg L) = linkClass (pushedLink hg L') := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  exact linkClass_eq_of_family (L := pushedLink hg L) (L' := pushedLink hg L') e r
    (fun i p => tangentMap I I (g 1) (Φ i p))
    (fun i => ((hg.contMDiff_apply 1).contMDiff_tangentMap (by simp)).comp (hs i))
    (fun u _ => (hb u).map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1))
    (fun i u _ t => hint _) (fun i t => congrArg (tangentMap I I (g 1)) (h0 i t))
    fun i t => congrArg (tangentMap I I (g 1)) (h1 i t)

/-- A link in the interior keeps its class when it is pushed further. -/
theorem linkClass_pushedLink {g : ℝ → M → M} (hg : Canon.IsInwardFamily I g)
    {L : Canon.FramedLink I M} (hL : IsInterior L) :
    linkClass (pushedLink hg L) = linkClass L := by
  have hfam := Canon.FramedLink.isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed
  exact (linkClass_eq_of_family (L := L) (L' := pushedLink hg L) (Equiv.refl _) (fun _ => false)
    (fun i p => tangentMap I I (g p.1) (L.band i p.2)) hfam.1 (fun u _ => hfam.2 u)
    (fun i u _ t => hg.isInteriorPoint u (hL _ (L.proj_band_mem_image i t)))
    (fun i t => Canon.FramedLink.tangentMap_inwardFamily_zero hg _) fun i t => rfl).symm

/-- **The surjection.**  The skein module of the other part of the library of a compact manifold maps onto
ours, links being pushed into the interior. -/
theorem exists_surjective_of_inward [CompactSpace M] [SecondCountableTopology M]
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ F : Canon.SkeinModule o.toOther R A →ₗ[R] SkeinModule o R A, Surjective F := by
  obtain ⟨g, hg, hgM⟩ := Canon.exists_inward_family (I := I) (isCompact_univ (X := M))
  have hint : ∀ x, I.IsInteriorPoint (g 1 x) := fun x => hgM 1 one_ne_zero x (mem_univ x)
  have hsm := hg.contMDiff_apply 1
  have hgo : Canon.IsOrientationPreserving o.toOther o.toOther (g 1) :=
    hg.isOrientationPreserving 1
  let q : LinkClass I M → SkeinModule o R A := fun c =>
    (skeinSubmodule o R A).mkQ (Finsupp.single c 1)
  have hmap : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
      {S : Set (EuclideanSpace ℝ (Fin 3))} {L : Canon.FramedLink I M},
      Canon.Skein.IsPositiveEmbedding o.toOther φ → Canon.Skein.AgreesWith φ K S L →
      Canon.Skein.AgreesWith (g 1 ∘ φ) (tangentMap I I (g 1) '' K) S (pushedLink hg L) := by
    intro φ K S L hφ h
    have := h.map_union (C := ∅) hφ.2.1 hsm (hg.injective 1) (by simp)
      (L' := pushedLink hg L) (by rw [pushedLink, Canon.FramedLink.support_map, union_empty])
    rwa [union_empty] at this
  have hq₃ : ∀ a b c : LinkClass I M, Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
      (↑A⁻¹ : R) • Finsupp.single c 1 ∈ skeinSubmodule o R A →
      q a = (A : R) • q b + (↑A⁻¹ : R) • q c := fun a b c h => by
    refine (Submodule.Quotient.eq (skeinSubmodule o R A)).2 (?_ :
      Finsupp.single a (1 : R) - ((A : R) • Finsupp.single b (1 : R) +
        (↑A⁻¹ : R) • Finsupp.single c 1) ∈ skeinSubmodule o R A)
    rwa [← sub_sub]
  have hq₂ : ∀ a b : LinkClass I M, Finsupp.single a 1 +
      ((A : R) * (A : R) + (↑A⁻¹ : R) * (↑A⁻¹ : R)) • Finsupp.single b 1 ∈ skeinSubmodule o R A →
      q a = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • q b := fun a b h => by
    refine (Submodule.Quotient.eq (skeinSubmodule o R A)).2 (?_ :
      Finsupp.single a (1 : R) - -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • Finsupp.single b (1 : R) ∈
        skeinSubmodule o R A)
    rwa [neg_smul, sub_neg_eq_add, sq, sq]
  have hqs : ∀ (a : LinkClass I M) (r : R),
      r • q a = (skeinSubmodule o R A).mkQ (Finsupp.single a r) := fun a r =>
    ((skeinSubmodule o R A).mkQ.map_smul r (Finsupp.single a 1)).symm.trans
      (congrArg _ (by rw [Finsupp.smul_single', mul_one]))
  let F := Canon.SkeinModule.lift (o := o.toOther) (R := R) (A := A)
    (fun L => q (linkClass (pushedLink hg L)))
    (fun L L' h => congrArg q (linkClass_pushedLink_eq_of_step hg hint h))
    (fun L LA LB h => by
      obtain ⟨φ, K, hφ, h, hA, hB⟩ := h
      obtain ⟨P, P₀, P₁, e, e₀, e₁, hP⟩ := exists_isSkeinTriple_of_isKauffmanTriple o
        (isInterior_pushedLink hg hint L) (isInterior_pushedLink hg hint LA)
        (isInterior_pushedLink hg hint LB)
        ⟨g 1 ∘ φ, _, hφ.comp hsm (hg.injective 1) hgo, hmap hφ h, hmap hφ hA, hmap hφ hB⟩
      simp only [e, e₀, e₁]
      exact hq₃ _ _ _ (Submodule.subset_span (Or.inl ⟨P, P₀, P₁, hP, rfl⟩)))
    fun L L' h => by
      obtain ⟨φ, hφ, h⟩ := h
      have h' := hmap hφ h
      rw [← Canon.FramedLink.support_map L hsm (hg.injective 1) (hg.immersed 1)] at h'
      obtain ⟨P, P', e, e', hP⟩ := exists_isTrivialUnion (o := o)
        (isInterior_pushedLink hg hint L)
        (L' := pushedLink hg L') ⟨g 1 ∘ φ, hφ.comp hsm (hg.injective 1) hgo, h'⟩
      simp only [e, e']
      exact hq₂ _ _ (Submodule.subset_span (Or.inr ⟨P, P', hP, rfl⟩))
  refine ⟨F, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (skeinSubmodule o R A) x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, (map_zero F).trans (map_zero _).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add F a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ x y).symm)⟩
  | single c r =>
    induction c using Quotient.inductionOn with
    | h K =>
      obtain ⟨n, b, hb, hK⟩ := K.exists_bands
      obtain ⟨h, hgerm⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
      refine ⟨r • Canon.SkeinModule.mk o.toOther R A ⟨n, _, h⟩, ?_⟩
      rw [map_smul, show F (Canon.SkeinModule.mk o.toOther R A ⟨n, _, h⟩) =
          q (linkClass (pushedLink hg ⟨n, _, h⟩)) from Canon.SkeinModule.lift_mk ..,
        linkClass_pushedLink hg hgerm.isInterior, linkClass_eq_germClass hgerm,
        germClass_eq_of_isBandFamily hb K hK]
      exact hqs _ r

end Skein.OtherBridge
