/-
Disjoint unions of smooth domains by tags.
-/
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.TQFT.Extended.Tagging

/-!
# Smooth domains put side by side by tags

The composite of a smooth domain with a map which has a smooth left inverse is a smooth domain,
two smooth domains with the same image are diffeomorphic, and the tagged copies of two compact
smooth domains make up a smooth domain, their disjoint union.

## Main results

* `Bridge.Bord2.isSmoothDomain_comp_retractable`.
* `Bridge.Bord2.exists_diffeomorph_of_range_eq`.
* `Bridge.Bord2.isSmoothDomain_tagged`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type} [TopologicalSpace A]
  [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]

/-- A smooth domain followed by a map with a smooth left inverse is a smooth domain. -/
theorem isSmoothDomain_comp_retractable (G : Retractable V V') (hG : G.source = univ) {ι : A → V}
    (h : IsSmoothDomain I ι) : IsSmoothDomain I (G.toFun ∘ ι) where
  injective := fun a b e => h.injective <| by
    rw [← G.left_inv (ι a) (hG.symm ▸ trivial), ← G.left_inv (ι b) (hG.symm ▸ trivial)]
    exact congrArg G.invFun e
  contMDiff := fun a =>
    ((G.contDiffOn_toFun.contDiffAt (by rw [hG]; exact univ_mem)).contMDiffAt).comp a
      (h.contMDiff a)
  lift := by
    intro E' _ _ H' _ J Q _ _ f x hf
    refine h.lift J f x ?_
    have hout : ContDiffAt ℝ ∞ G.invFun (G.toFun (ι (f x))) :=
      (G.contDiffOn_invFun _ (G.map_source _ (hG.symm ▸ trivial))).contDiffAt
        (G.isOpen_target.mem_nhds (G.map_source _ (hG.symm ▸ trivial)))
    exact (hout.contMDiffAt.comp x hf).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (G.left_inv (ι (f z)) (hG.symm ▸ trivial)).symm)

/-- Two smooth domains with the same image are diffeomorphic over it. -/
theorem exists_diffeomorph_of_range_eq {ι : A → V} {ι' : B → V} (h : IsSmoothDomain I ι)
    (h' : IsSmoothDomain I ι') (heq : range ι = range ι') :
    ∃ φ : A ≃ₘ^∞⟮I, I⟯ B, ∀ a, ι' (φ a) = ι a := by
  have hf : ∀ a, ∃ b, ι' b = ι a := fun a => heq.subset (mem_range_self a)
  have hg : ∀ b, ∃ a, ι a = ι' b := fun b => heq.superset (mem_range_self b)
  choose f hf using hf
  choose g hg using hg
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun a => h.injective ((hg _).trans (hf a))
    right_inv := fun b => h'.injective ((hf _).trans (hg b))
    contMDiff_toFun := h'.contMDiff_of_comp (by
      convert h.contMDiff using 1
      exact funext hf)
    contMDiff_invFun := h.contMDiff_of_comp (by
      convert h'.contMDiff using 1
      exact funext hg) }, hf⟩

/-- The tagged copies of two compact smooth domains make up a smooth domain. -/
theorem isSmoothDomain_tagged [Nonempty H] [CompactSpace A] [CompactSpace B] (T : Tagging V V')
    {ι : A → V} {ι' : B → V} (h : IsSmoothDomain I ι) (h' : IsSmoothDomain I ι') :
    IsSmoothDomain I (Sum.elim (T.left.toFun ∘ ι) (T.right.toFun ∘ ι')) := by
  have hl := isSmoothDomain_comp_retractable T.left T.source_left h
  have hr := isSmoothDomain_comp_retractable T.right T.source_right h'
  refine hl.sumElim hr ?_ (isCompact_range hl.contMDiff.continuous).isClosed
    (isCompact_range hr.contMDiff.continuous).isClosed
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  refine disjoint_left.1 T.disjoint (T.left.map_source (ι a) (T.source_left.symm ▸ trivial)) ?_
  rw [show T.left.toFun (ι a) = T.right.toFun (ι' b) from hb.symm]
  exact T.right.map_source (ι' b) (T.source_right.symm ▸ trivial)

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- The image of the tagged copies of two smooth domains. -/
theorem range_tagged (T : Tagging V V') (ι : A → V) (ι' : B → V) :
    range (Sum.elim (T.left.toFun ∘ ι) (T.right.toFun ∘ ι')) =
      T.left.toFun '' range ι ∪ T.right.toFun '' range ι' := by
  rw [Sum.elim_range, range_comp, range_comp]

end Bridge.Bord2
