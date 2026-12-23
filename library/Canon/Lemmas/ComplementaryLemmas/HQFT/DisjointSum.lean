/-
Disjoint unions of X-manifolds.
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps

/-!
# Disjoint unions of X-manifolds

Two X-manifolds have a disjoint union, and the last two pieces of a union of three can be put
together.

## Main definitions

* `ComplementaryLemmas.DisjointSum.sum M N`: the disjoint union of two X-manifolds.
* `ComplementaryLemmas.DisjointSum.map f g`: the disjoint union of two X-homeomorphisms.
* `ComplementaryLemmas.DisjointSum.swap M N`: the exchange of the two pieces.
* `ComplementaryLemmas.DisjointSum.regroup`: a union `(M ⊔ N) ⊔ P` as the union of `M` and `N ⊔ P`.
-/

open Set HQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.DisjointSum

section Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B N : Type} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace N] [ChartedSpace H N]

/-- A map out of a disjoint union is a local diffeomorphism when both its restrictions are. -/
theorem isLocalDiffeomorph_sumElim {f : A → N} {g : B → N} (hf : IsLocalDiffeomorph I I ∞ f)
    (hg : IsLocalDiffeomorph I I ∞ g) : IsLocalDiffeomorph I I ∞ (Sum.elim f g) := by
  rintro (a | b)
  · obtain ⟨Φ, ha, h⟩ := hf a
    refine ⟨(Canon.Models.Annulus.sumInlPD (B := B) a).symm.trans Φ, ⟨⟨a, rfl⟩, ha⟩, ?_⟩
    rintro _ ⟨⟨a', rfl⟩, h'⟩
    exact h h'
  · obtain ⟨Φ, hb, h⟩ := hg b
    refine ⟨(Canon.Models.Annulus.sumInrPD (A := A) b).symm.trans Φ, ⟨⟨b, rfl⟩, hb⟩, ?_⟩
    rintro _ ⟨⟨b', rfl⟩, h'⟩
    exact h h'

end Manifold

universe v

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The disjoint union of two X-manifolds. -/
def sum (M N : XManifold.{0} X x n) : XManifold.{0} X x n :=
  { sumPointed M.toPointedClosedManifold N.toPointedClosedManifold with
    charMap := ⟨Sum.elim M.charMap N.charMap, M.charMap.continuous.sumElim N.charMap.continuous⟩
    charMap_basepoint := by
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact M.charMap_basepoint p hp
      · exact N.charMap_basepoint p hp }

/-- The two pieces of the disjoint union of two X-manifolds. -/
def union (M N : XManifold.{0} X x n) : M.DisjointUnion N (sum M N) where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.isPreserving_inl _
  isPreserving_j := ManifoldOrientation.isPreserving_inr _ _
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl

/-- The last two pieces of a union of three, put together: `(M ⊔ N) ⊔ P = M ⊔ (N ⊔ P)`. -/
def regroup {M N P MN L : XManifold.{0} X x n} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) : M.DisjointUnion (sum N P) L :=
  have hd {A B : XManifold.{0} X x n} {f : A.M → B.M} (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
      (m : A.M) : MDifferentiableAt (𝓡 n) (𝓡 n) f m := (hf m).mdifferentiableAt (by decide)
  have hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (D₂.i ∘ D₁.i) := fun m =>
    IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorph_i m) (D₂.isLocalDiffeomorph_i _)
  have hj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (D₂.i ∘ D₁.j) := fun m =>
    IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorph_j m) (D₂.isLocalDiffeomorph_i _)
  have hs := isLocalDiffeomorph_sumElim hj D₂.isLocalDiffeomorph_j
  have hD₁ := isCompl_iff.1 D₁.isCompl_range
  have hD₂ := isCompl_iff.1 D₂.isCompl_range
  { i := D₂.i ∘ D₁.i
    j := Sum.elim (D₂.i ∘ D₁.j) D₂.j
    isLocalDiffeomorph_i := hi
    isLocalDiffeomorph_j := hs
    injective_i := D₂.injective_i.comp D₁.injective_i
    injective_j := (D₂.injective_i.comp D₁.injective_j).sumElim D₂.injective_j fun a b h =>
      Set.disjoint_left.1 hD₂.1 ⟨_, rfl⟩ ⟨b, h.symm⟩
    isPreserving_i := D₂.isPreserving_i.comp D₁.isPreserving_i (hd D₂.isLocalDiffeomorph_i)
      (hd D₁.isLocalDiffeomorph_i)
    isPreserving_j := isPreserving_sumElim (fun m => (hs m).mdifferentiableAt (by decide))
      (D₂.isPreserving_i.comp D₁.isPreserving_j (hd D₂.isLocalDiffeomorph_i)
        (hd D₁.isLocalDiffeomorph_j)) D₂.isPreserving_j
    isCompl_range := by
      refine isCompl_iff.2 ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b | b, h⟩
        · exact Set.disjoint_left.1 hD₁.1 ⟨a, rfl⟩ ⟨b, D₂.injective_i h⟩
        · exact Set.disjoint_left.1 hD₂.1 ⟨_, rfl⟩ ⟨b, h⟩
      · refine codisjoint_iff.2 (eq_univ_of_forall fun l => ?_)
        obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := (codisjoint_iff.1 hD₂.2).ge (mem_univ l)
        · obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := (codisjoint_iff.1 hD₁.2).ge (mem_univ m)
          · exact .inl ⟨m, rfl⟩
          · exact .inr ⟨.inl m, rfl⟩
        · exact .inr ⟨.inr m, rfl⟩
    basepoints := by
      rw [D₂.basepoints, D₁.basepoints, image_union, union_assoc, image_image, image_image]
      change _ = _ ∪ Sum.elim (D₂.i ∘ D₁.j) D₂.j '' (Sum.inl '' N.basepoints ∪
        Sum.inr '' P.basepoints)
      rw [image_union, image_image, image_image]
      rfl
    charMap_i := fun m => (D₂.charMap_i _).trans (D₁.charMap_i m)
    charMap_j := by
      rintro (m | m)
      · exact (D₂.charMap_i _).trans (D₁.charMap_j m)
      · exact D₂.charMap_j m }

/-- The disjoint union of two X-homeomorphisms. -/
def map {M N M' N' : XManifold.{0} X x n} (f : M.XHomeomorph M') (g : N.XHomeomorph N') :
    (sum M N).XHomeomorph (sum M' N') where
  toDiffeomorph := f.toDiffeomorph.sumCongr g.toDiffeomorph
  isPreserving := by
    have hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Sum.inl ∘ f.toDiffeomorph : M.M → M'.M ⊕ N'.M) :=
      fun m => IsLocalDiffeomorphAt.comp _ _ (f.toDiffeomorph.isLocalDiffeomorph m)
        (isLocalDiffeomorph_inl _)
    have hg : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Sum.inr ∘ g.toDiffeomorph : N.M → M'.M ⊕ N'.M) :=
      fun m => IsLocalDiffeomorphAt.comp _ _ (g.toDiffeomorph.isLocalDiffeomorph m)
        (isLocalDiffeomorph_inr _)
    exact isPreserving_sumElim
      (fun m => (isLocalDiffeomorph_sumElim hf hg m).mdifferentiableAt (by decide))
      ((M'.orientation.isPreserving_inl N'.orientation).comp f.isPreserving
        (fun m => (isLocalDiffeomorph_inl m).mdifferentiableAt (by decide))
        fun m => (f.toDiffeomorph.isLocalDiffeomorph m).mdifferentiableAt (by decide))
      ((M'.orientation.isPreserving_inr N'.orientation).comp g.isPreserving
        (fun m => (isLocalDiffeomorph_inr m).mdifferentiableAt (by decide))
        fun m => (g.toDiffeomorph.isLocalDiffeomorph m).mdifferentiableAt (by decide))
  image_basepoints := by
    change Sum.map f.toDiffeomorph g.toDiffeomorph '' (Sum.inl '' M.basepoints ∪
      Sum.inr '' N.basepoints) = Sum.inl '' M'.basepoints ∪ Sum.inr '' N'.basepoints
    rw [← f.image_basepoints, ← g.image_basepoints, image_union, image_image, image_image,
      image_image, image_image]
    rfl
  charMap_comp := by
    rintro (m | m)
    · exact f.charMap_comp m
    · exact g.charMap_comp m

/-- The exchange of the two pieces of a disjoint union. -/
def swap (M N : XManifold.{0} X x n) : (sum M N).XHomeomorph (sum N M) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 n) M.M ∞ N.M
  isPreserving := M.orientation.isPreserving_swap N.orientation
  image_basepoints := by
    change Sum.swap '' (Sum.inl '' M.basepoints ∪ Sum.inr '' N.basepoints) =
      Sum.inl '' N.basepoints ∪ Sum.inr '' M.basepoints
    rw [image_union, image_image, image_image, union_comm]
    rfl
  charMap_comp := by rintro (m | m) <;> rfl

end ComplementaryLemmas.DisjointSum

end
