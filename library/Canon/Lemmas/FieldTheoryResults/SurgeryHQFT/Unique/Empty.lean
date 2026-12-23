/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Uniqueness

/-!
# Empty X-manifolds in a theory and maps of disjoint unions

The identification of the space of an empty X-manifold with the ground ring is natural, and it is
multiplicative under disjoint unions.  X-homeomorphisms of the pieces of two disjoint unions give
one of the unions.

## Main results

* `FieldTheoryResults.HQFTUnique.unitIso_act`: naturality.
* `FieldTheoryResults.HQFTUnique.unitIso_tensorIso_symm`: multiplicativity.
* `FieldTheoryResults.HQFTUnique.exists_xHomeomorph_of_unions`: X-homeomorphisms of disjoint unions.
-/

open Set Topology HQFT
open scoped Manifold ContDiff TensorProduct

universe v w

noncomputable section

namespace FieldTheoryResults.HQFTUnique

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A disjoint union with an empty second piece is the first piece. -/
theorem exists_xHomeomorph_of_union_isEmpty {M N L : XManifold.{0} X x n}
    (D : M.DisjointUnion N L) (hN : IsEmpty N.M) :
    ∃ e : M.XHomeomorph L, ∀ m, e.toDiffeomorph m = D.i m := by
  have hb : Function.Bijective D.i := ⟨D.injective_i, fun y => by
    have hu : range D.i ∪ range D.j = univ := D.isCompl_range.sup_eq_top
    rw [range_eq_empty D.j, union_empty] at hu
    exact (Set.ext_iff.1 hu y).2 trivial⟩
  let e := D.isLocalDiffeomorph_i.diffeomorphOfBijective hb
  have he : ∀ m, e m = D.i m := fun _ => rfl
  refine ⟨⟨e, D.isPreserving_i, ?_, D.charMap_i⟩, he⟩
  rw [D.basepoints, eq_empty_of_isEmpty N.basepoints, image_empty, union_empty]
  exact image_congr fun m _ => he m

/-- An empty X-manifold is its own double. -/
def selfUnion (M : XManifold.{0} X x n) (h : IsEmpty M.M) : M.DisjointUnion M M where
  i := id
  j := id
  isLocalDiffeomorph_i m := isEmptyElim (α := M.M) m
  isLocalDiffeomorph_j m := isEmptyElim (α := M.M) m
  injective_i := Function.injective_id
  injective_j := Function.injective_id
  isPreserving_i := M.orientation.isPreserving_id
  isPreserving_j := M.orientation.isPreserving_id
  isCompl_range :=
    ⟨Set.disjoint_iff.2 fun m => isEmptyElim (α := M.M) m,
      codisjoint_iff.2 (eq_univ_of_forall fun m => isEmptyElim (α := M.M) m)⟩
  basepoints := Set.ext fun m => isEmptyElim (α := M.M) m
  charMap_i _ := rfl
  charMap_j _ := rfl

variable {K : Type w} [CommRing K] (H : HQFT.{0} X x n K)

/-- In a union of an empty X-manifold with itself a vector is joined to the unit. -/
theorem tensorIso_selfUnion (M : XManifold.{0} X x n) (h : IsEmpty M.M) (a : H.space M) :
    H.tensorIso (selfUnion M h) a = a ⊗ₜ (H.unitIso M h).symm 1 := by
  apply (TensorProduct.congr (LinearEquiv.refl K (H.space M)) (H.unitIso M h)).injective
  apply (TensorProduct.rid K (H.space M)).injective
  refine (LinearMap.congr_fun (H.tensorIso_unit_right (selfUnion M h) h
    (XManifold.XHomeomorph.refl M) fun _ => rfl) a).trans ?_
  refine (act_symm_apply H (XManifold.XHomeomorph.refl M) a).symm.trans ?_
  refine (act_eq_refl H _ (fun _ => rfl) a).trans ?_
  simp

/-- **The identification of the space of an empty X-manifold with the ground ring is natural.** -/
theorem unitIso_act {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) (hM : IsEmpty M.M)
    (hN : IsEmpty N.M) (a : H.space M) : H.unitIso N hN (H.act f a) = H.unitIso M hM a := by
  let e := (H.unitIso M hM).symm 1
  let c := H.unitIso N hN (H.act f e)
  have key : ∀ b, c • H.act f b = H.act f b := by
    intro b
    have h := LinearMap.congr_fun (H.tensorIso_natural (selfUnion M hM) (selfUnion N hN) f f f
      (fun _ => rfl) fun _ => rfl) b
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      tensorIso_selfUnion, TensorProduct.map_tmul] at h
    have h' := congrArg (fun t => TensorProduct.rid K (H.space N)
      (TensorProduct.map LinearMap.id (H.unitIso N hN).toLinearMap t)) h
    simpa [c, e] using h'.symm
  have hc : c = 1 := by
    have h := congrArg (H.unitIso N hN) (key ((H.act f).symm ((H.unitIso N hN).symm 1)))
    simpa using h
  have ha : a = H.unitIso M hM a • e := (H.unitIso M hM).injective (by simp [e])
  calc H.unitIso N hN (H.act f a) = H.unitIso M hM a * c := by
        conv_lhs => rw [ha]
        simp [c]
    _ = H.unitIso M hM a := by rw [hc, mul_one]

/-- **The identification with the ground ring is multiplicative under disjoint unions.** -/
theorem unitIso_tensorIso_symm {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.M) (hN : IsEmpty N.M) (hL : IsEmpty L.M) (a : H.space M) (b : H.space N) :
    H.unitIso L hL ((H.tensorIso D).symm (a ⊗ₜ b)) = H.unitIso M hM a * H.unitIso N hN b := by
  obtain ⟨e, he⟩ := exists_xHomeomorph_of_union_isEmpty D hN
  have h := LinearMap.congr_fun (H.tensorIso_unit_right D hN e he)
    ((H.tensorIso D).symm (a ⊗ₜ b))
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.rid_tmul] at h
  calc H.unitIso L hL ((H.tensorIso D).symm (a ⊗ₜ b))
      = H.unitIso M hM (H.act e.symm ((H.tensorIso D).symm (a ⊗ₜ b))) :=
        (unitIso_act H e.symm hL hM _).symm
    _ = H.unitIso M hM (H.unitIso N hN b • a) := by rw [act_symm_apply, ← h]
    _ = H.unitIso M hM a * H.unitIso N hN b := by simp [mul_comm]

omit H in
/-- X-homeomorphisms of the pieces of two disjoint unions give one of the unions. -/
theorem exists_xHomeomorph_of_unions {M N L M' N' L' : XManifold.{0} X x n}
    (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M')
    (g : N.XHomeomorph N') :
    ∃ h : L.XHomeomorph L', (∀ m, h.toDiffeomorph (D.i m) = D'.i (f.toDiffeomorph m)) ∧
      ∀ m, h.toDiffeomorph (D.j m) = D'.j (g.toDiffeomorph m) := by
  -- a union read from its two pieces
  have bij : ∀ {A B Z : XManifold.{0} X x n} {p : A.M → Z.M} {q : B.M → Z.M},
      Function.Injective p → Function.Injective q → IsCompl (range p) (range q) →
      Function.Bijective (Sum.elim p q) := by
    intro A B Z p q hp hq hc
    refine ⟨hp.sumElim hq fun a b e => disjoint_left.1 hc.disjoint ⟨a, rfl⟩ ⟨b, e.symm⟩, fun y => ?_⟩
    rcases (Set.ext_iff.1 hc.sup_eq_top y).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    exacts [⟨.inl m, rfl⟩, ⟨.inr m, rfl⟩]
  have hfi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (D'.i ∘ f.toDiffeomorph) :=
    isLocalDiffeomorph_comp D'.isLocalDiffeomorph_i f.toDiffeomorph.isLocalDiffeomorph
  have hgj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (D'.j ∘ g.toDiffeomorph) :=
    isLocalDiffeomorph_comp D'.isLocalDiffeomorph_j g.toDiffeomorph.isLocalDiffeomorph
  have hrf : range (D'.i ∘ f.toDiffeomorph) = range D'.i := by
    rw [range_comp, (show Function.Surjective f.toDiffeomorph from
      f.toDiffeomorph.surjective).range_eq, image_univ]
  have hrg : range (D'.j ∘ g.toDiffeomorph) = range D'.j := by
    rw [range_comp, (show Function.Surjective g.toDiffeomorph from
      g.toDiffeomorph.surjective).range_eq, image_univ]
  let e : (M.M ⊕ N.M) ≃ₘ⟮𝓡 n, 𝓡 n⟯ L.M :=
    ((isLocalDiffeomorph_sum_iff (f := Sum.elim D.i D.j)).2
      ⟨D.isLocalDiffeomorph_i, D.isLocalDiffeomorph_j⟩).diffeomorphOfBijective
      (bij D.injective_i D.injective_j D.isCompl_range)
  let e' : (M.M ⊕ N.M) ≃ₘ⟮𝓡 n, 𝓡 n⟯ L'.M :=
    ((isLocalDiffeomorph_sum_iff
      (f := Sum.elim (D'.i ∘ f.toDiffeomorph) (D'.j ∘ g.toDiffeomorph))).2
      ⟨hfi, hgj⟩).diffeomorphOfBijective
      (bij (D'.injective_i.comp f.toDiffeomorph.injective)
        (D'.injective_j.comp g.toDiffeomorph.injective) (hrf.symm ▸ hrg.symm ▸ D'.isCompl_range))
  have he : ∀ y, e y = Sum.elim D.i D.j y := fun _ => rfl
  have he' : ∀ y, e' y = Sum.elim (D'.i ∘ f.toDiffeomorph) (D'.j ∘ g.toDiffeomorph) y :=
    fun _ => rfl
  have hi : ∀ m, (e.symm.trans e') (D.i m) = D'.i (f.toDiffeomorph m) := fun m => by
    show e' (e.symm (D.i m)) = _
    rw [show D.i m = e (Sum.inl m) from rfl, Diffeomorph.symm_apply_apply]
    rfl
  have hj : ∀ m, (e.symm.trans e') (D.j m) = D'.j (g.toDiffeomorph m) := fun m => by
    show e' (e.symm (D.j m)) = _
    rw [show D.j m = e (Sum.inr m) from rfl, Diffeomorph.symm_apply_apply]
    rfl
  have hp : (M.orientation.sum N.orientation).IsPreserving L.orientation e :=
    isPreserving_sumElim (fun y => e.mdifferentiable (by simp) y) D.isPreserving_i D.isPreserving_j
  have hp' : (M.orientation.sum N.orientation).IsPreserving L'.orientation e' :=
    isPreserving_sumElim (fun y => e'.mdifferentiable (by simp) y)
      (D'.isPreserving_i.comp f.isPreserving
        (fun y => (D'.isLocalDiffeomorph_i.contMDiff y).mdifferentiableAt (by simp))
        fun y => f.toDiffeomorph.mdifferentiable (by simp) y)
      (D'.isPreserving_j.comp g.isPreserving
        (fun y => (D'.isLocalDiffeomorph_j.contMDiff y).mdifferentiableAt (by simp))
        fun y => g.toDiffeomorph.mdifferentiable (by simp) y)
  refine ⟨⟨e.symm.trans e', hp'.comp (hp.symm (by simp) e)
    (fun y => e'.mdifferentiable (by simp) y) (fun y => e.symm.mdifferentiable (by simp) y),
    ?_, ?_⟩, hi, hj⟩
  · rw [D.basepoints, D'.basepoints, image_union, ← image_comp, ← image_comp,
      ← f.image_basepoints, ← g.image_basepoints, ← image_comp, ← image_comp]
    exact congrArg₂ (· ∪ ·) (image_congr fun m _ => hi m) (image_congr fun m _ => hj m)
  · intro y
    rcases (Set.ext_iff.1 D.isCompl_range.sup_eq_top y).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [hi, D'.charMap_i, f.charMap_comp, D.charMap_i]
    · rw [hj, D'.charMap_j, g.charMap_comp, D.charMap_j]

end FieldTheoryResults.HQFTUnique

end
