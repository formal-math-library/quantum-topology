/-
A bordism to the empty surface split by an open and closed part.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Splitting a bordism to the empty surface

An open and closed part of a bordism from a surface to the empty surface is a bordism from the
part of the surface that enters it.  So a bordism from a disjoint union, one summand of which
enters such a part and the other its complement, is the union of two bordisms followed by the
cylinder of `∅ ⊔ ∅ ≅ ∅`.

## Main definitions

* `FieldTheoryResults.Orbifold.capPart`: the part, as a bordism.

## Main results

* `FieldTheoryResults.Orbifold.exists_split_cap`: the decomposition.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace BordismB BordismB.ClosedOrientedManifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M N E : BordismB.ClosedOrientedManifold 2} [IsEmpty E.carrier]

omit [IsEmpty E.carrier] in
/-- A line of the incoming collar lies in an open and closed subset or misses it. -/
theorem inCollar_mem_iff (W : BordismB M E) {U : Opens W.carrier}
    (hU : IsClosed (U : Set W.carrier)) (t : EuclideanHalfSpace 1) (x : M.carrier) :
    W.inCollar (t, x) ∈ U ↔ W.inCollar (Manifold.halfLineMk 0, x) ∈ U := by
  have hc : Continuous fun s : ℝ => W.inCollar (Manifold.halfLineMk s, x) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const)
  rcases isClopen_iff.1 (IsClopen.preimage ⟨hU, U.2⟩ hc) with h | h
  · have hn : ∀ s, W.inCollar (Manifold.halfLineMk s, x) ∉ U := fun s hs =>
      eq_empty_iff_forall_notMem.1 h s hs
    refine iff_of_false ?_ (hn 0)
    rw [← Manifold.halfLineMk_coord t]
    exact hn _
  · have hy : ∀ s, W.inCollar (Manifold.halfLineMk s, x) ∈ U := fun s =>
      eq_univ_iff_forall.1 h s
    refine iff_of_true ?_ (hy 0)
    rw [← Manifold.halfLineMk_coord t]
    exact hy _

/-- **An open and closed part of a bordism to the empty surface**, with the part of the incoming
surface that enters it. -/
def capPart (W : BordismB M E) (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier))
    (a : N.carrier → M.carrier) (ha : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ a)
    (hinj : Function.Injective a) (hpres : N.orientation.Preserves M.orientation a)
    (hrange : ∀ x, W.inCollar (Manifold.halfLineMk 0, x) ∈ U ↔ x ∈ range a) : BordismB N E :=
  have : IsEmpty (EuclideanHalfSpace 1 × E.carrier) := Prod.isEmpty_right
  let c : EuclideanHalfSpace 1 × N.carrier → U := fun p =>
    ⟨W.inCollar (p.1, a p.2), (inCollar_mem_iff W hU _ _).2 ((hrange _).2 (mem_range_self _))⟩
  have hca : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (W.inCollar ∘ Prod.map id a) := fun p =>
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
      (ha p.2)).comp _ _ (W.isLocalDiffeomorph_inCollar _)
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U _) (hca p)
      (Continuous.subtype_mk hca.contMDiff.continuous _).continuousAt
  { carrier := U
    compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
    orientation := W.orientation.restrictOpens U
    inCollar := c
    outCollar := isEmptyElim
    isLocalDiffeomorph_inCollar := hc
    injective_inCollar := fun p q h => by
      have h' := W.injective_inCollar (congrArg Subtype.val h)
      exact Prod.ext (congrArg Prod.fst h' :) (hinj (congrArg Prod.snd h' :))
    preserves_inCollar := fun p => by
      have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
          (Prod.map id a : EuclideanHalfSpace 1 × N.carrier → EuclideanHalfSpace 1 × M.carrier) :=
        mdifferentiable_id.prodMap (ha.mdifferentiable (by simp))
      have h1 : (BordismB.halfLine.prod N.orientation).PreservesAt W.orientation
          (W.inCollar ∘ Prod.map id a) p :=
        Manifold.Orientation.PreservesAt.comp (W.preserves_inCollar _)
          (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
            hpres mdifferentiable_id (ha.mdifferentiable (by simp)) p)
          (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _) (hd p)
      refine Manifold.Orientation.PreservesAt.of_comp_left
        (W.orientation.restrictOpens_preserves U _) h1
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _) ?_
      exact (hc p).mdifferentiableAt (by simp)
    isLocalDiffeomorph_outCollar := isEmptyElim
    injective_outCollar := isEmptyElim
    reverses_outCollar := isEmptyElim
    disjoint_range := disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p
    boundary_eq := by
      have he : ∀ s : Set (EuclideanHalfSpace 1 × E.carrier), s = ∅ := fun s =>
        eq_empty_of_forall_notMem fun p => isEmptyElim p
      rw [ModelWithCorners.boundary_open, W.boundary_eq]
      simp only [he, image_empty, union_empty]
      ext w
      constructor
      · rintro ⟨⟨t, x⟩, hp, hpw⟩
        have hmem : W.inCollar (t, x) ∈ U := hpw ▸ w.2
        obtain ⟨y, rfl⟩ := (hrange x).1 ((inCollar_mem_iff W hU t x).1 hmem)
        exact ⟨(t, y), hp, Subtype.ext hpw⟩
      · rintro ⟨⟨t, y⟩, hp, rfl⟩
        exact ⟨(t, a y), hp, rfl⟩ }

/-- **A bordism from a disjoint union to the empty surface is the union of its two parts** when
one summand enters an open and closed subset and the other the complement. -/
theorem exists_split_cap {L₁ L₂ : BordismB.ClosedOrientedManifold 2}
    (W : BordismB (L₁.sum L₂) (BordismB.ClosedOrientedManifold.empty 2)) (U : Opens W.carrier)
    (hU : IsClosed (U : Set W.carrier))
    (h₁ : ∀ x, W.inCollar (Manifold.halfLineMk 0, Sum.inl x) ∈ U)
    (h₂ : ∀ x, W.inCollar (Manifold.halfLineMk 0, Sum.inr x) ∉ U) :
    ∃ (W₁ : BordismB L₁ (BordismB.ClosedOrientedManifold.empty 2))
      (W₂ : BordismB L₂ (BordismB.ClosedOrientedManifold.empty 2)),
      Hom.mk W = (Hom.mk (W₁.sum W₂)).comp
        (Hom.ofDiffeo (sumEmpty (BordismB.ClosedOrientedManifold.empty 2))
          (preserves_sumEmpty _)) ∧
      (∃ j : W₁.carrier → W.carrier, Topology.IsOpenEmbedding j ∧ range j = U) ∧
      ∃ j : W₂.carrier → W.carrier, Topology.IsOpenEmbedding j ∧ range j = (U : Set W.carrier)ᶜ := by
  let V : Opens W.carrier := ⟨(U : Set W.carrier)ᶜ, hU.isOpen_compl⟩
  have hV : IsClosed (V : Set W.carrier) := U.2.isClosed_compl
  have hl : ∀ x, W.inCollar (Manifold.halfLineMk 0, x) ∈ U ↔
      x ∈ range (Sum.inl : L₁.carrier → L₁.carrier ⊕ L₂.carrier) := by
    rintro (x | x)
    · exact iff_of_true (h₁ x) (mem_range_self x)
    · exact iff_of_false (h₂ x) (by rintro ⟨y, h⟩; exact Sum.inl_ne_inr h)
  have hr : ∀ x, W.inCollar (Manifold.halfLineMk 0, x) ∈ V ↔
      x ∈ range (Sum.inr : L₂.carrier → L₁.carrier ⊕ L₂.carrier) := by
    rintro (x | x)
    · exact iff_of_false (fun h => h (h₁ x)) (by rintro ⟨y, h⟩; exact Sum.inr_ne_inl h)
    · exact iff_of_true (h₂ x) (mem_range_self x)
  let W₁ := capPart W U hU Sum.inl (fun x => isLocalDiffeomorphAt_inl x)
    Sum.inl_injective (Manifold.Orientation.preserves_inl _ _) hl
  let W₂ := capPart W V hV Sum.inr (fun x => isLocalDiffeomorphAt_inr x)
    Sum.inr_injective (Manifold.Orientation.preserves_inr _ _) hr
  refine ⟨W₁, W₂, ?_, ⟨Subtype.val, U.2.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩,
    ⟨Subtype.val, V.2.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩⟩
  rw [Hom.mk_comp_ofDiffeo]
  refine (Hom.mk_eq_mk ?_).symm
  let f : U ⊕ V → W.carrier := Sum.elim Subtype.val Subtype.val
  have hf : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f :=
    ContMDiff.sumElim contMDiff_subtype_val contMDiff_subtype_val
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun w => (em (w ∈ U)).elim (fun h => ⟨.inl ⟨w, h⟩, rfl⟩)
      fun h => ⟨.inr ⟨w, h⟩, rfl⟩⟩
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (show (b : W.carrier) ∈ U from (show (a : W.carrier) = b from h) ▸ a.2) b.2
    · exact absurd (show (a : W.carrier) ∈ U from (show (a : W.carrier) = b from h).symm ▸ b.2) a.2
    · exact congrArg Sum.inr (Subtype.ext h)
  have hloc : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f := by
    rintro (a | a)
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (show IsLocalDiffeomorphAt (𝓡∂ (2 + 1))
        (𝓡∂ (2 + 1)) ∞ (f ∘ Sum.inl) a from Manifold.isLocalDiffeomorph_subtype_val U a)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (show IsLocalDiffeomorphAt (𝓡∂ (2 + 1))
        (𝓡∂ (2 + 1)) ∞ (f ∘ Sum.inr) a from Manifold.isLocalDiffeomorph_subtype_val V a)
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, fun p => ?_⟩⟩
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨W.orientation.restrictOpens_preserves U, W.orientation.restrictOpens_preserves V⟩
  · rintro ⟨t, x | x⟩ - <;> rfl
  · exact isEmptyElim p.2

end FieldTheoryResults.Orbifold

end
