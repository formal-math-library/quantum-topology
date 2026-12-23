/-
Two polarised manifolds can be glued along matching parts of their boundaries.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.Bordism.BoundaryParts
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Wall
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.BoundaryImage
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismPieces

/-!
# Existence of glued polarised manifolds

Let a closed oriented manifold be identified with a union of components of `∂₂` of one polarised
manifold and, with the opposite orientation, with one of `∂₁` of another.  Then the two can be
glued along it: with collars they are bordisms, and bordisms can be glued.

## Main result

* `BVBFV.exists_boundaryGluing`
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- **Two polarised manifolds can be glued.**  A closed oriented manifold `S` is identified with a
union of components of `∂₂` of `P₁`, preserving orientation, and with one of `∂₁` of `P₂`, reversing
it.  Then some polarised manifold is `P₁` glued to `P₂` along `S`. -/
theorem exists_boundaryGluing (P₁ P₂ : PolarisedManifold n) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] [T2Space S]
    [CompactSpace S] (oS : Manifold.Orientation (𝓡 n) S) {s₁ : S → P₁.N} {s₂ : S → P₂.N}
    (hs₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ s₁ ∧ IsEmbedding s₁ ∧ oS.Preserves P₁.boundaryOrientation s₁ ∧
      IsClopen (range s₁) ∧ range s₁ ⊆ P₁.bPart)
    (hs₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ s₂ ∧ IsEmbedding s₂ ∧ oS.Reverses P₂.boundaryOrientation s₂ ∧
      IsClopen (range s₂) ∧ range s₂ ⊆ P₂.aPart) :
    ∃ (P : PolarisedManifold n) (G : BoundaryGluing P₁ P₂ P) (e : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G.S),
      G.seam₁ ∘ e = s₁ ∧ G.seam₂ ∘ e = s₂ := by
  obtain ⟨c₁, hc₁, hci₁, hc0₁, hrev₁⟩ := P₁.isBoundary.exists_collar_reverses P₁.smooth_incl
  obtain ⟨c₂, hc₂, hci₂, hc0₂, hrev₂⟩ := P₂.isBoundary.exists_collar_reverses P₂.smooth_incl
  let U₁ : Opens P₁.N := ⟨(range s₁)ᶜ, hs₁.2.2.2.1.compl.isOpen⟩
  let U₂ : Opens P₂.N := ⟨(range s₂)ᶜ, hs₂.2.2.2.1.compl.isOpen⟩
  have : CompactSpace U₁ := isCompact_iff_compactSpace.1 hs₁.2.2.2.1.compl.isClosed.isCompact
  have : CompactSpace U₂ := isCompact_iff_compactSpace.1 hs₂.2.2.2.1.compl.isClosed.isCompact
  let A : ClosedOrientedManifold n :=
    { carrier := U₁, orientation := -(P₁.boundaryOrientation.restrictOpens U₁) }
  let S' : ClosedOrientedManifold n := { carrier := S, orientation := oS }
  let B : ClosedOrientedManifold n :=
    { carrier := U₂, orientation := P₂.boundaryOrientation.restrictOpens U₂ }
  let W₁ : BordismB A S' := Manifold.bordismOfParts hc₁ hci₁ hc0₁ P₁.isBoundary.2.2.1 hrev₁
    (a := (Subtype.val : U₁ → P₁.N)) contMDiff_subtype_val Subtype.val_injective
    (Manifold.Orientation.preserves_neg_neg_iff.2
      (P₁.boundaryOrientation.restrictOpens_preserves U₁))
    hs₁.1 hs₁.2.1.injective hs₁.2.2.1 (by
      rw [Subtype.range_coe]
      exact isCompl_compl.symm)
  let W₂ : BordismB S' B := Manifold.bordismOfParts hc₂ hci₂ hc0₂ P₂.isBoundary.2.2.1 hrev₂
    hs₂.1 hs₂.2.1.injective hs₂.2.2.1
    (b := (Subtype.val : U₂ → P₂.N)) contMDiff_subtype_val Subtype.val_injective
    (P₂.boundaryOrientation.restrictOpens_preserves U₂) (by
      rw [Subtype.range_coe]
      exact isCompl_compl)
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing W₁ W₂
  have hcut := isCutAlong_of_isGluing h
  have he₁ : ⇑W₁.outEnd = P₁.incl ∘ s₁ := funext fun y => hc0₁ (s₁ y)
  have he₂ : ⇑W₂.inEnd = P₂.incl ∘ s₂ := funext fun y => hc0₂ (s₂ y)
  rw [he₁, he₂] at hcut
  obtain ⟨-, ⟨hse, -, -, hsi⟩, -, -, -, ⟨hfs, -, hsur, -⟩, ⟨-, -, hpre, hinj⟩, hbdry⟩ := id hcut
  set fold : P₁.M ⊕ P₂.M → X.carrier := Sum.elim j₁ j₂ with hfold
  set e : S → X.carrier := j₁ ∘ P₁.incl ∘ s₁ with he
  let incl : P₁.N ⊕ P₂.N → P₁.M ⊕ P₂.M := Sum.map P₁.incl P₂.incl
  have hincl : (P₁.boundaryOrientation.sum P₂.boundaryOrientation).IsBoundary incl
    (P₁.orientation.sum P₂.orientation) := P₁.isBoundary.sumMap P₂.isBoundary
  -- what is left of the boundaries of the pieces
  have hclopen : ∀ {A : Set P₁.N} {B : Set P₂.N}, IsClopen A → IsClopen B →
      IsClopen (Sum.inl '' A ∪ Sum.inr '' B : Set (P₁.N ⊕ P₂.N)) := fun hA hB =>
    ⟨(IsClosedEmbedding.inl.isClosedMap _ hA.isClosed).union
      (IsClosedEmbedding.inr.isClosedMap _ hB.isClosed),
      (IsOpenEmbedding.inl.isOpenMap _ hA.isOpen).union (IsOpenEmbedding.inr.isOpenMap _ hB.isOpen)⟩
  have hU := hclopen hs₁.2.2.2.1.compl hs₂.2.2.2.1.compl
  let U : Opens (P₁.N ⊕ P₂.N) := ⟨Sum.inl '' (range s₁)ᶜ ∪ Sum.inr '' (range s₂)ᶜ, hU.isOpen⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  have hseam : ∀ z, fold (incl z) ∈ range e ↔ z ∉ U := by
    intro z
    have h1 : fold ⁻¹' range e = incl '' (Sum.inl '' range s₁ ∪ Sum.inr '' range s₂) := by
      rw [hpre, image_union, ← range_comp, ← range_comp, ← range_comp, ← range_comp]
      rfl
    rw [← mem_preimage, h1, hincl.2.1.injective.mem_set_image]
    show _ ↔ z ∉ (Sum.inl '' (range s₁)ᶜ ∪ Sum.inr '' (range s₂)ᶜ : Set (P₁.N ⊕ P₂.N))
    rcases z with x | x <;> simp
  let V : Opens (P₁.M ⊕ P₂.M) := ⟨(fold ⁻¹' range e)ᶜ,
    ((isCompact_range hse.continuous).isClosed.preimage hfs.continuous).isOpen_compl⟩
  have hbd := hincl.restrictOpens (U := U) (V := V)
    (f := fun x => ⟨incl x, fun hx => (hseam x).1 hx x.2⟩) (fun _ => rfl)
    fun x hx => by_contra fun hxU => hx ((hseam x).2 hxU)
  have hloc : ∀ w, fold w ∉ range e → IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ fold w := by
    rintro (w | w) hw
    · refine isLocalDiffeomorphAt_comp_inl_iff.1 (h.isLocalDiffeomorphAt_left w fun hw' => hw ?_)
      obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff W₁ w).1 hw'
      exact hpre.ge (Or.inl ⟨y, congrArg Sum.inl (congrFun he₁ y).symm⟩)
    · refine isLocalDiffeomorphAt_comp_inr_iff.1 (h.isLocalDiffeomorphAt_right w fun hw' => hw ?_)
      obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff W₂ w).1 hw'
      exact hpre.ge (Or.inr ⟨y, congrArg Sum.inr (congrFun he₂ y).symm⟩)
  have hso : (P₁.orientation.sum P₂.orientation).Preserves X.orientation fold :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h.preserves_left, h.preserves_right⟩
  have hfU : Injective fun x : U => fold (incl x) := fun x y hxy =>
    Subtype.ext (hincl.2.1.injective (hinj (fun hx => (hseam x).1 hx x.2)
      (fun hy => (hseam y).1 hy y.2) hxy))
  have hrange : range (fun x : U => fold (incl x)) = (𝓡∂ (n + 1)).boundary X.carrier := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      have h1 : incl x ∈ (𝓡∂ (n + 1)).boundary (P₁.M ⊕ P₂.M) := hincl.2.2.1 ▸ mem_range_self _
      rw [hbdry, ← hpre] at h1
      exact h1.resolve_right fun h2 => (hseam x).1 h2 x.2
    · obtain ⟨w, rfl⟩ := hsur x
      have h1 : w ∈ (𝓡∂ (n + 1)).boundary (P₁.M ⊕ P₂.M) := hbdry.ge (Or.inl hx)
      rw [← hincl.2.2.1] at h1
      obtain ⟨z, rfl⟩ := h1
      refine ⟨⟨z, by_contra fun hz => ?_⟩, rfl⟩
      exact disjoint_left.1 ((𝓡∂ (n + 1)).disjoint_interior_boundary (M := X.carrier))
        (hsi ((hseam z).2 hz)) hx
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ (n + 1)) (n := ∞) V
  have hbd' := UniversalPairing.isBoundary_comp_of_isLocalDiffeomorphAt
    (ψ := fun v : V => fold v) (oW' := X.orientation) hbd
    (fun x => (hval _).comp _ _ (hloc _ fun hx => (hseam x).1 hx x.2))
    (fun x => (hso _).comp ((P₁.orientation.sum P₂.orientation).restrictOpens_preserves V _)
      (hfs.mdifferentiable (by simp) _) ((hval _).mdifferentiableAt (by simp)))
    ((hfs.continuous.comp (hincl.1.continuous.comp continuous_subtype_val)).isClosedEmbedding
      hfU).isEmbedding hrange
  let P : PolarisedManifold n :=
    { M := X.carrier
      orientation := X.orientation
      N := U
      boundaryOrientation := (P₁.boundaryOrientation.sum P₂.boundaryOrientation).restrictOpens U
      incl := fun x => fold (incl x)
      smooth_incl := hfs.comp ((P₁.smooth_incl.sumMap P₂.smooth_incl).comp contMDiff_subtype_val)
      isBoundary := hbd'
      aPart := Subtype.val ⁻¹' (Sum.inl '' P₁.aPart ∪ Sum.inr '' P₂.aPart)
      isClopen_aPart :=
        (hclopen P₁.isClopen_aPart P₂.isClopen_aPart).preimage continuous_subtype_val }
  let G : BoundaryGluing P₁ P₂ P :=
    { S := S
      seamOrientation := oS
      seam₁ := s₁
      seam₁_spec := hs₁
      seam₂ := s₂
      seam₂_spec := hs₂
      seam := e
      fold := fold
      isCutAlong := hcut
      preserves_fold := hso
      outer := Subtype.val
      outer_spec := ⟨contMDiff_subtype_val, Subtype.val_injective, Subtype.range_coe,
        fun _ => rfl, rfl⟩ }
  exact ⟨P, G, Diffeomorph.refl _ _ _, rfl, rfl⟩

end BVBFV
