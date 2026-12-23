/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces

/-!
# Regrouping disjoint unions of extended surfaces

If `L` is the union of `M` and the union of `N` and `P`, it is the union of any union of `M` and
`N` with `P`, with the same inclusions and the same Lagrangian subspace.

## Main results

* `ShortProofs.SurgeryHQFT.exists_union_assoc`: the regrouped union.
* `ShortProofs.SurgeryHQFT.swapUnion`: a union with the pieces exchanged.
* `ShortProofs.SurgeryHQFT.isoTrans`: composites of isomorphisms of extended surfaces.
-/

open Set Topology AlgebraicTopology HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe v

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The composite of two isomorphisms of extended surfaces. -/
def isoTrans {M N L : ExtendedXSurface X x} (f : M.Iso N) (g : N.Iso L) : M.Iso L where
  toXHomeomorph := f.toXHomeomorph.trans g.toXHomeomorph
  map_lagrangian := by
    rw [← f.map_lagrangian, ← g.map_lagrangian, ← Submodule.map_comp,
      ← singularCohomologyB.map_comp]
    rfl

/-- A disjoint union with the pieces exchanged. -/
def swapUnion {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    N.DisjointUnion M L where
  toDisjointUnion :=
    { i := D.toDisjointUnion.j
      j := D.toDisjointUnion.i
      isLocalDiffeomorph_i := D.toDisjointUnion.isLocalDiffeomorph_j
      isLocalDiffeomorph_j := D.toDisjointUnion.isLocalDiffeomorph_i
      injective_i := D.toDisjointUnion.injective_j
      injective_j := D.toDisjointUnion.injective_i
      isPreserving_i := D.toDisjointUnion.isPreserving_j
      isPreserving_j := D.toDisjointUnion.isPreserving_i
      isCompl_range := D.toDisjointUnion.isCompl_range.symm
      basepoints := D.toDisjointUnion.basepoints.trans (union_comm _ _)
      charMap_i := D.toDisjointUnion.charMap_j
      charMap_j := D.toDisjointUnion.charMap_i }
  lagrangian_eq := D.lagrangian_eq.trans (inf_comm _ _)

/-- **Disjoint unions regroup.** -/
theorem exists_union_assoc {M N P MN NP L : ExtendedXSurface X x} (D₁ : M.DisjointUnion N MN)
    (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L) :
    ∃ D₂ : MN.DisjointUnion P L,
      (∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m) ∧
      (∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
        E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m)) ∧
      ∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m) := by
  set d := D₁.toDisjointUnion
  set a := E₁.toDisjointUnion
  set b := E₂.toDisjointUnion
  have bij : Function.Bijective (Sum.elim d.i d.j) := by
    refine ⟨d.injective_i.sumElim d.injective_j fun p q e =>
      disjoint_left.1 d.isCompl_range.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩, fun y => ?_⟩
    rcases (Set.ext_iff.1 d.isCompl_range.sup_eq_top y).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]
  let e : (M.toXManifold.M ⊕ N.toXManifold.M) ≃ₘ⟮𝓡 2, 𝓡 2⟯ MN.toXManifold.M :=
    ((isLocalDiffeomorph_sum_iff (f := Sum.elim d.i d.j)).2
      ⟨d.isLocalDiffeomorph_i, d.isLocalDiffeomorph_j⟩).diffeomorphOfBijective bij
  let u : M.toXManifold.M ⊕ N.toXManifold.M → L.toXManifold.M := Sum.elim b.i (b.j ∘ a.i)
  have hba : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b.j ∘ a.i) :=
    isLocalDiffeomorph_comp b.isLocalDiffeomorph_j a.isLocalDiffeomorph_i
  have hu : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ u :=
    (isLocalDiffeomorph_sum_iff (f := u)).2 ⟨b.isLocalDiffeomorph_i, hba⟩
  have mdiff : ∀ {A B : XManifold.{0} X x 2} {f : A.M → B.M},
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f → ∀ y, MDifferentiableAt (𝓡 2) (𝓡 2) f y :=
    fun hf y => (hf.contMDiff y).mdifferentiableAt (by simp)
  let i : MN.toXManifold.M → L.toXManifold.M := u ∘ e.symm
  have hi : ∀ y, i (Sum.elim d.i d.j y) = u y := fun y => congrArg u (e.symm_apply_apply y)
  have hinj : Function.Injective u :=
    b.injective_i.sumElim (b.injective_j.comp a.injective_i) fun p q h =>
      disjoint_left.1 b.isCompl_range.disjoint ⟨p, rfl⟩ ⟨a.i q, h.symm⟩
  have hri : range i = range b.i ∪ b.j '' range a.i := by
    rw [show range i = range u by
      rw [range_comp, (show Function.Surjective e.symm from e.symm.surjective).range_eq,
        image_univ], Set.Sum.elim_range, range_comp]
  refine ⟨⟨{
    i := i
    j := b.j ∘ a.j
    isLocalDiffeomorph_i := isLocalDiffeomorph_comp hu e.symm.isLocalDiffeomorph
    isLocalDiffeomorph_j := isLocalDiffeomorph_comp b.isLocalDiffeomorph_j a.isLocalDiffeomorph_j
    injective_i := hinj.comp e.symm.injective
    injective_j := b.injective_j.comp a.injective_j
    isPreserving_i := ?_
    isPreserving_j := b.isPreserving_j.comp a.isPreserving_j
      (mdiff b.isLocalDiffeomorph_j) (mdiff a.isLocalDiffeomorph_j)
    isCompl_range := ?_
    basepoints := ?_
    charMap_i := ?_
    charMap_j := fun m => (b.charMap_j _).trans (a.charMap_j m) }, ?_⟩,
    fun m => hi (.inl m), fun m => hi (.inr m), fun _ => rfl⟩
  · exact (isPreserving_sumElim (fun y => (hu.contMDiff y).mdifferentiableAt (by simp))
        b.isPreserving_i (b.isPreserving_j.comp a.isPreserving_i
          (mdiff b.isLocalDiffeomorph_j) (mdiff a.isLocalDiffeomorph_i))).comp
      ((isPreserving_sumElim (fun y => e.mdifferentiable (by simp) y) d.isPreserving_i
        d.isPreserving_j).symm (by simp) e)
      (fun y => (hu.contMDiff y).mdifferentiableAt (by simp))
      fun y => e.symm.mdifferentiable (by simp) y
  · rw [hri, range_comp]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ (⟨p, rfl⟩ | ⟨q, hq, rfl⟩) ⟨r, hr, h⟩
      · exact disjoint_left.1 b.isCompl_range.disjoint ⟨p, rfl⟩ ⟨r, h⟩
      · exact disjoint_left.1 a.isCompl_range.disjoint hq ((b.injective_j h) ▸ hr)
    · refine codisjoint_iff.2 (eq_univ_of_forall fun y => ?_)
      rcases (Set.ext_iff.1 b.isCompl_range.sup_eq_top y).2 trivial with h | ⟨m, rfl⟩
      · exact Or.inl (Or.inl h)
      rcases (Set.ext_iff.1 a.isCompl_range.sup_eq_top m).2 trivial with h | h
      · exact Or.inl (Or.inr ⟨m, h, rfl⟩)
      · exact Or.inr ⟨m, h, rfl⟩
  · rw [b.basepoints, a.basepoints, d.basepoints, image_union, image_union, image_image,
      image_image, image_image, image_image, union_assoc]
    exact congrArg₂ (· ∪ ·) (image_congr fun m _ => (hi (.inl m)).symm)
      (congrArg₂ (· ∪ ·) (image_congr fun m _ => (hi (.inr m)).symm) rfl)
  · intro y
    obtain ⟨z | z, rfl⟩ := bij.2 y
    · rw [hi]
      exact (b.charMap_i z).trans (d.charMap_i z).symm
    · rw [hi]
      exact ((b.charMap_j _).trans (a.charMap_i z)).trans (d.charMap_j z).symm
  · rw [E₂.lagrangian_eq, E₁.lagrangian_eq, D₁.lagrangian_eq, Submodule.comap_inf,
      Submodule.comap_inf]
    refine Eq.trans ?_ (inf_assoc _ _ _).symm
    refine congrArg₂ (· ⊓ ·) ?_ (congrArg₂ (· ⊓ ·) ?_ ?_)
    · exact (comap_comap_map _ _ _ (fun m => hi (.inl m)) _).symm
    · exact (comap_comap_comp _ _ _).trans
        (comap_comap_map _ _ _ (fun m => hi (.inr m)) _).symm
    · exact comap_comap_map _ _ _ (fun _ => rfl) _

end ShortProofs.SurgeryHQFT

end
