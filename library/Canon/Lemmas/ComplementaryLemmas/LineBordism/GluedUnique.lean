/-
The gluing of two one-dimensional bordisms is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Glued
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Smoothing
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Topology.GluedSpace

/-!
# Uniqueness of gluing in dimension one

Two bordisms of dimension one that are glued from equivalent pieces are equivalent.  The maps of
the pieces fit together to a homeomorphism that is smooth outside the common end, a finite set,
and so can be smoothed.

## Main result

* `ComplementaryLemmas.LineBordism.IsGlued.equivalent`: the uniqueness.
-/

open Set Function Topology Manifold Module Checks
open scoped ContDiff

namespace ComplementaryLemmas.LineBordism

section Piece

variable {n : ℕ} [NeZero n] {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace n) Y] [IsManifold (𝓡∂ n) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace n) Z] [IsManifold (𝓡∂ n) ∞ Z]
  {o : Manifold.Orientation (𝓡∂ n) X} {o' : Manifold.Orientation (𝓡∂ n) Y}
  {o'' : Manifold.Orientation (𝓡∂ n) Z} {j : X → Y} {g : X → Z} {f : Y → Z} {B : Set X}

/-- A map of a manifold with boundary is smooth and preserves orientation when it does so on a
piece of full dimension, outside the boundary points of the piece that are interior points of the
manifold. -/
theorem contMDiffAt_and_preservesAt_of_comp_eq (hj : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ j)
    (ho : o.Preserves o' j) (hB : IsClosed B)
    (hb : ∀ x ∈ (𝓡∂ n).boundary X, x ∉ B → j x ∈ (𝓡∂ n).boundary Y)
    (hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ g) (hog : o.Preserves o'' g) (hf : f ∘ j = g) {x : X}
    (hx : x ∉ B) : ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ f (j x) ∧ o'.PreservesAt o'' f (j x) := by
  have hl : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ j x := by
    obtain ⟨A, hA, -⟩ := ho x
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hj
      ((funext hA : ⇑A = _) ▸ A.bijective) ?_
    filter_upwards [hB.isOpen_compl.mem_nhds hx] with y hy hyb using hb y hyb hy
  subst hf
  have hs := contMDiffAt_of_comp_isLocalDiffeomorphAt hl (hg x)
  exact ⟨hs, (ho x).of_comp_right (hog x) (hs.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))⟩

end Piece

section Ends

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} (V : UncollaredBordism M N)

/-- The incoming and the outgoing end of a bordism are disjoint. -/
theorem inEnd_ne_outEnd (x : M.carrier) (y : N.carrier) : V.inEnd x ≠ V.outEnd y := fun h =>
  Sum.inl_ne_inr (V.isOrientedCobordism.2.2.1.injective (a₁ := Sum.inl x) (a₂ := Sum.inr y) h)

/-- The boundary points of a bordism are the points of its ends. -/
theorem isBoundaryPoint_iff (z : V.carrier) :
    (𝓡∂ (m + 1)).IsBoundaryPoint z ↔ z ∈ range V.inEnd ∨ z ∈ range V.outEnd := by
  rw [← mem_union, ← Sum.elim_range, V.isOrientedCobordism.2.2.2.1]
  rfl

end Ends

variable {M N P : BordismB.ClosedOrientedManifold 0}

/-- In dimension one the result of gluing is unique up to equivalence. -/
theorem IsGlued.equivalent {V₁ V₁' : UncollaredBordism M N} {V₂ V₂' : UncollaredBordism N P}
    {V V' : UncollaredBordism M P} (h₁ : V₁.Equivalent V₁') (h₂ : V₂.Equivalent V₂')
    (h : IsGlued V₁ V₂ V) (h' : IsGlued V₁' V₂' V') : V.Equivalent V' := by
  obtain ⟨ψ₁, hψ₁, h₁in, h₁out⟩ := h₁
  obtain ⟨ψ₂, hψ₂, h₂in, h₂out⟩ := h₂
  obtain ⟨j₁, j₂, ⟨c₁, o₁⟩, ⟨c₂, o₂⟩, e₁, e₂, hcov, hseam, hin, hout⟩ := h
  obtain ⟨k₁, k₂, ⟨c₁', o₁'⟩, ⟨c₂', o₂'⟩, e₁', e₂', hcov', hseam', hin', hout'⟩ := h'
  let F : GluedSpace V₁.outEnd V₂.inEnd ≃ₜ V.carrier :=
    GluedSpace.homeomorphOfCover (f := j₁) (g := j₂) (fun y => (hseam _ _).2 ⟨y, rfl, rfl⟩)
      e₁.continuous e₂.continuous e₁.injective e₂.injective
      (fun x z hxz => let ⟨y, h1, h2⟩ := (hseam x z).1 hxz; ⟨y, h1.symm, h2.symm⟩) hcov
  let G : GluedSpace V₁.outEnd V₂.inEnd ≃ₜ V'.carrier :=
    GluedSpace.homeomorphOfCover (f := k₁ ∘ ψ₁) (g := k₂ ∘ ψ₂)
      (fun y => (hseam' _ _).2 ⟨y, (h₁out y).symm, (h₂in y).symm⟩)
      (e₁'.continuous.comp ψ₁.continuous) (e₂'.continuous.comp ψ₂.continuous)
      (e₁'.injective.comp ψ₁.injective) (e₂'.injective.comp ψ₂.injective)
      (fun x z hxz => let ⟨y, h1, h2⟩ := (hseam' (ψ₁ x) (ψ₂ z)).1 hxz
        ⟨y, ψ₁.injective (h1.symm.trans (h₁out y).symm),
          ψ₂.injective (h2.symm.trans (h₂in y).symm)⟩)
      ((congrArg₂ _ (EquivLike.range_comp k₁ ψ₁) (EquivLike.range_comp k₂ ψ₂)).trans hcov')
  let f : V.carrier ≃ₜ V'.carrier := F.symm.trans G
  have f₁ : f ∘ j₁ = k₁ ∘ ψ₁ := funext fun x =>
    congrArg G (F.symm_apply_apply (GluedSpace.inl _ _ x))
  have f₂ : f ∘ j₂ = k₂ ∘ ψ₂ := funext fun x =>
    congrArg G (F.symm_apply_apply (GluedSpace.inr _ _ x))
  have hd : DiscreteTopology N.carrier :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N.carrier
  have hN : Finite N.carrier := finite_of_compact_of_discrete
  have hi : ∀ x ∈ range (j₁ ∘ V₁.outEnd), (𝓡∂ (0 + 1)).IsInteriorPoint x := by
    rintro _ ⟨y, rfl⟩
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hy
    rcases (isBoundaryPoint_iff V _).1 hy with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact inEnd_ne_outEnd V₁ a y (e₁.injective ((hin a).trans ha))
    · obtain ⟨y', -, hy'⟩ := (hseam _ _).1 (hb.symm.trans (hout b).symm)
      exact inEnd_ne_outEnd V₂ y' b hy'
  have hs : ∀ x ∉ range (j₁ ∘ V₁.outEnd), ContMDiffAt (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) ∞ f x ∧
      V.orientation.PreservesAt V'.orientation f x := by
    intro x hx
    rcases hcov ▸ mem_univ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine contMDiffAt_and_preservesAt_of_comp_eq c₁ o₁ (finite_range V₁.outEnd).isClosed
        (fun z hz hz' => ?_) (c₁'.comp ψ₁.contMDiff) (fun z => (o₁' _).comp (hψ₁ z)
          (c₁'.mdifferentiable (by simp) _) (ψ₁.mdifferentiable (by simp) _)) f₁
        fun ⟨y, hy⟩ => hx ⟨y, congrArg j₁ hy⟩
      obtain ⟨a, rfl⟩ := ((isBoundaryPoint_iff V₁ z).1 hz).resolve_right hz'
      exact (isBoundaryPoint_iff V _).2 (Or.inl ⟨a, (hin a).symm⟩)
    · refine contMDiffAt_and_preservesAt_of_comp_eq c₂ o₂ (finite_range V₂.inEnd).isClosed
        (fun z hz hz' => ?_) (c₂'.comp ψ₂.contMDiff) (fun z => (o₂' _).comp (hψ₂ z)
          (c₂'.mdifferentiable (by simp) _) (ψ₂.mdifferentiable (by simp) _)) f₂
        fun ⟨y, hy⟩ => hx ⟨y, (hseam _ _).2 ⟨y, rfl, hy⟩⟩
      obtain ⟨b, rfl⟩ := ((isBoundaryPoint_iff V₂ z).1 hz).resolve_left hz'
      exact (isBoundaryPoint_iff V _).2 (Or.inr ⟨b, (hout b).symm⟩)
  obtain ⟨Φ, hΦ, hb⟩ := exists_diffeomorph_of_finite V.orientation V'.orientation f
    (finite_range _) hi hs
  refine ⟨Φ, hΦ, fun x => ?_, fun z => ?_⟩
  · rw [hb _ ((isBoundaryPoint_iff V _).2 (Or.inl ⟨x, rfl⟩)), ← hin, ← hin', ← h₁in]
    exact congrFun f₁ _
  · rw [hb _ ((isBoundaryPoint_iff V _).2 (Or.inr ⟨z, rfl⟩)), ← hout, ← hout', ← h₂out]
    exact congrFun f₂ _

end ComplementaryLemmas.LineBordism
