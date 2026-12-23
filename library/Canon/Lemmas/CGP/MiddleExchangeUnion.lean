/-
Disjoint unions of four decorated cobordisms, bracketed in two ways.
-/
import Canon.Lemmas.CGP.CylinderSumIdentity
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.UnionUnique

/-!
# The exchange of the two middle pieces of a union of four decorated cobordisms

Let `X` be a disjoint union of `M₁` and `N₁`, `X'` one of `M₂` and `N₂`, and `Z` one of `X` and
`X'`.  Read through two diffeomorphisms which exchange the two middle surfaces of each end and
are the identity on each of the four, `Z` is identified, coupon parametrisations included, with
every disjoint union of a disjoint union of `M₁` and `M₂` and one of `N₁` and `N₂`.

## Main results

* `CGP.DecoratedCobordism.IsDisjointUnion.isGluing_middleExchange`: so a gluing with the one is
  a gluing with the other.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- Two successive pairs of maps which agree, followed by a third, carry a figure alike. -/
theorem ManifoldFigure.map_map_map_eq {W U V P Q : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace (2 + 1)) U]
    [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (2 + 1)) V]
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (2 + 1)) P]
    [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Q]
    {F : ManifoldFigure r W} {u : W → U} {v : U → V} {w : V → Q} {u' : W → P} {v' : P → Q}
    (hu : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) u y)
    (hv : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) v y)
    (hw : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) w y)
    (hu' : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) u' y)
    (hv' : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) v' y)
    (h : ∀ x, w (v (u x)) = v' (u' x)) : ((F.map u).map v).map w = (F.map u').map v' := by
  rw [ManifoldFigure.map_map _ _ _ (fun z _ => hu _) (fun z _ => hv _),
    ManifoldFigure.map_map _ _ _ (fun z _ => (hv _).comp _ (hu _)) (fun z _ => hw _),
    ManifoldFigure.map_map _ _ _ (fun z _ => hu' _) (fun z _ => hv' _)]
  exact congrArg F.map (funext h)

/-- Four bordisms united in two ways are identified, if the ends of the second union are those of
the first with the two middle surfaces exchanged. -/
theorem IsBordismEquiv.exists_middleExchange {M M' A A' T T' B B' : ClosedOrientedManifold 2}
    {W₁ : BordismB M M'} {V₁ : BordismB A A'} {W₂ : BordismB T T'} {V₂ : BordismB B B'}
    {X : BordismB (M.sum A) (M'.sum A')} {X' : BordismB (T.sum B) (T'.sum B')}
    {U : BordismB (M.sum T) (M'.sum T')} {V : BordismB (A.sum B) (A'.sum B')}
    {Y Z : BordismB ((M.sum T).sum (A.sum B)) ((M'.sum T').sum (A'.sum B'))}
    {ψ₁ : (W₁.sum V₁).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier}
    (hψ₁ : IsBordismEquiv (W₁.sum V₁) X ψ₁)
    {ψ₂ : (W₂.sum V₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.carrier}
    (hψ₂ : IsBordismEquiv (W₂.sum V₂) X' ψ₂)
    {φ₁ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ U.carrier}
    (hφ₁ : IsBordismEquiv (W₁.sum W₂) U φ₁)
    {φ₂ : (V₁.sum V₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier}
    (hφ₂ : IsBordismEquiv (V₁.sum V₂) V φ₂)
    {φ : (U.sum V).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Y.carrier}
    (hφ : IsBordismEquiv (U.sum V) Y φ)
    {ψ : (X.sum X').carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Z.carrier}
    (hp : (X.sum X').orientation.Preserves Z.orientation ψ)
    (f : ((M.sum T).sum (A.sum B)).carrier → ((M.sum A).sum (T.sum B)).carrier)
    (hfS : ∀ x, f (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hfT : ∀ x, f (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hfA : ∀ x, f (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hfB : ∀ x, f (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x))
    (g : ((M'.sum T').sum (A'.sum B')).carrier → ((M'.sum A').sum (T'.sum B')).carrier)
    (hgS : ∀ x, g (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hgT : ∀ x, g (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hgA : ∀ x, g (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hgB : ∀ x, g (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x))
    {a : ℝ} (ha : 0 < a) (hi : ∀ p : EuclideanHalfSpace 1 × ((M.sum T).sum (A.sum B)).carrier,
      p.1.1 0 < a → ψ ((X.sum X').inCollar (p.1, f p.2)) = Z.inCollar p)
    {b : ℝ} (hb : 0 < b) (ho : ∀ p : EuclideanHalfSpace 1 × ((M'.sum T').sum (A'.sum B')).carrier,
      p.1.1 0 < b → ψ ((X.sum X').outCollar (p.1, g p.2)) = Z.outCollar p) :
    ∃ θ : Y.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Z.carrier, IsBordismEquiv Y Z θ ∧
      (∀ x, θ (φ (Sum.inl (φ₁ (Sum.inl x)))) = ψ (Sum.inl (ψ₁ (Sum.inl x)))) ∧
      (∀ x, θ (φ (Sum.inl (φ₁ (Sum.inr x)))) = ψ (Sum.inr (ψ₂ (Sum.inl x)))) ∧
      (∀ x, θ (φ (Sum.inr (φ₂ (Sum.inl x)))) = ψ (Sum.inl (ψ₁ (Sum.inr x)))) ∧
      ∀ x, θ (φ (Sum.inr (φ₂ (Sum.inr x)))) = ψ (Sum.inr (ψ₂ (Sum.inr x))) := by
  obtain ⟨hp₁, ⟨a₁, ha₁, hi₁⟩, ⟨b₁, hb₁, ho₁⟩⟩ := hψ₁
  obtain ⟨hp₂, ⟨a₂, ha₂, hi₂⟩, ⟨b₂, hb₂, ho₂⟩⟩ := hψ₂
  obtain ⟨hr₁, ⟨c₁, hc₁', hj₁⟩, ⟨d₁, hd₁', hk₁⟩⟩ := hφ₁
  obtain ⟨hr₂, ⟨c₂, hc₂', hj₂⟩, ⟨d₂, hd₂', hk₂⟩⟩ := hφ₂
  obtain ⟨hr, ⟨c, hc', hj⟩, ⟨d, hd', hk⟩⟩ := hφ
  -- the exchange of the two middle pieces of the four manifolds
  let σ := ((Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) W₁.carrier ∞ W₂.carrier
      (V₁.carrier ⊕ V₂.carrier)).trans
    (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (2 + 1)) W₁.carrier ∞)
      (((Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) W₂.carrier ∞ V₁.carrier
          V₂.carrier).symm.trans
        (Diffeomorph.sumCongr (Diffeomorph.sumComm (𝓡∂ (2 + 1)) W₂.carrier ∞
            V₁.carrier)
          (Diffeomorph.refl (𝓡∂ (2 + 1)) V₂.carrier ∞))).trans
        (Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) V₁.carrier ∞ W₂.carrier
          V₂.carrier)))).trans
    (Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) W₁.carrier ∞ V₁.carrier
      (W₂.carrier ⊕ V₂.carrier)).symm
  let θ := φ.symm.trans ((Diffeomorph.sumCongr φ₁.symm φ₂.symm).trans
    (σ.trans ((Diffeomorph.sumCongr ψ₁ ψ₂).trans ψ)))
  have hθl : ∀ z, θ (φ (Sum.inl (φ₁ z))) =
      ψ (Diffeomorph.sumCongr ψ₁ ψ₂ (σ (Sum.inl z))) := fun z =>
    (congrArg (fun y => ψ (Diffeomorph.sumCongr ψ₁ ψ₂
      (σ (Diffeomorph.sumCongr φ₁.symm φ₂.symm y)))) (φ.symm_apply_apply _)).trans
      (congrArg (fun y => ψ (Diffeomorph.sumCongr ψ₁ ψ₂ (σ (Sum.inl y)))) (φ₁.symm_apply_apply z))
  have hθr : ∀ z, θ (φ (Sum.inr (φ₂ z))) =
      ψ (Diffeomorph.sumCongr ψ₁ ψ₂ (σ (Sum.inr z))) := fun z =>
    (congrArg (fun y => ψ (Diffeomorph.sumCongr ψ₁ ψ₂
      (σ (Diffeomorph.sumCongr φ₁.symm φ₂.symm y)))) (φ.symm_apply_apply _)).trans
      (congrArg (fun y => ψ (Diffeomorph.sumCongr ψ₁ ψ₂ (σ (Sum.inr y)))) (φ₂.symm_apply_apply z))
  have hθS : ∀ x, θ (φ (Sum.inl (φ₁ (Sum.inl x)))) = ψ (Sum.inl (ψ₁ (Sum.inl x))) :=
    fun x => hθl (Sum.inl x)
  have hθT : ∀ x, θ (φ (Sum.inl (φ₁ (Sum.inr x)))) = ψ (Sum.inr (ψ₂ (Sum.inl x))) :=
    fun x => hθl (Sum.inr x)
  have hθA : ∀ x, θ (φ (Sum.inr (φ₂ (Sum.inl x)))) = ψ (Sum.inl (ψ₁ (Sum.inr x))) :=
    fun x => hθr (Sum.inl x)
  have hθB : ∀ x, θ (φ (Sum.inr (φ₂ (Sum.inr x)))) = ψ (Sum.inr (ψ₂ (Sum.inr x))) :=
    fun x => hθr (Sum.inr x)
  have hσ : ((W₁.orientation.sum W₂.orientation).sum
      (V₁.orientation.sum V₂.orientation)).Preserves
      ((W₁.orientation.sum V₁.orientation).sum
        (W₂.orientation.sum V₂.orientation)) σ := by
    open Manifold.Orientation in
    exact (preserves_sum_iff _ _ _ _).2 ⟨(preserves_sum_iff _ _ _ _).2
      ⟨(preserves_inl_comp_iff _ _ _ Sum.inl).2 (preserves_inl _ _),
        (preserves_inr_comp_iff _ _ _ Sum.inl).2 (preserves_inl _ _)⟩,
      (preserves_sum_iff _ _ _ _).2
      ⟨(preserves_inl_comp_iff _ _ _ Sum.inr).2 (preserves_inr _ _),
        (preserves_inr_comp_iff _ _ _ Sum.inr).2 (preserves_inr _ _)⟩⟩
  have h₁₂ : ((W₁.sum V₁).sum
      (W₂.sum V₂)).orientation.Preserves
      (X.sum X').orientation (Diffeomorph.sumCongr ψ₁ ψ₂) :=
    Manifold.Orientation.Preserves.sumMap hp₁ hp₂
  have hφ₁₂ : (U.sum V).orientation.Preserves
      ((W₁.sum W₂).sum (V₁.sum V₂)).orientation
      (Diffeomorph.sumCongr φ₁.symm φ₂.symm) :=
    Manifold.Orientation.Preserves.sumMap hr₁.diffeomorph_symm hr₂.diffeomorph_symm
  refine ⟨θ, ⟨hr.diffeomorph_symm.diffeomorph_trans (hφ₁₂.diffeomorph_trans
      (hσ.diffeomorph_trans (h₁₂.diffeomorph_trans hp))),
    ⟨min (min a (min a₁ a₂)) (min c (min c₁ c₂)), by positivity, ?_⟩,
    ⟨min (min b (min b₁ b₂)) (min d (min d₁ d₂)), by positivity, ?_⟩⟩, hθS, hθT, hθA, hθB⟩
  · rintro ⟨t, (x | x) | x | x⟩ ht
    all_goals simp only [lt_min_iff] at ht
    · refine ((congrArg θ (hj (t, Sum.inl (Sum.inl x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inl y))) (hj₁ (t, Sum.inl x) ht.2.2.1).symm)).trans ?_
      refine (hθS _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inl y)) (hi₁ (t, Sum.inl x) ht.1.2.1)).trans
        ?_).trans (hi (t, Sum.inl (Sum.inl x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').inCollar (t, y))) (hfS x)).symm
    · refine ((congrArg θ (hj (t, Sum.inl (Sum.inr x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inl y))) (hj₁ (t, Sum.inr x) ht.2.2.1).symm)).trans ?_
      refine (hθT _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inr y)) (hi₂ (t, Sum.inl x) ht.1.2.2)).trans
        ?_).trans (hi (t, Sum.inl (Sum.inr x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').inCollar (t, y))) (hfT x)).symm
    · refine ((congrArg θ (hj (t, Sum.inr (Sum.inl x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inr y))) (hj₂ (t, Sum.inl x) ht.2.2.2).symm)).trans ?_
      refine (hθA _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inl y)) (hi₁ (t, Sum.inr x) ht.1.2.1)).trans
        ?_).trans (hi (t, Sum.inr (Sum.inl x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').inCollar (t, y))) (hfA x)).symm
    · refine ((congrArg θ (hj (t, Sum.inr (Sum.inr x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inr y))) (hj₂ (t, Sum.inr x) ht.2.2.2).symm)).trans ?_
      refine (hθB _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inr y)) (hi₂ (t, Sum.inr x) ht.1.2.2)).trans
        ?_).trans (hi (t, Sum.inr (Sum.inr x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').inCollar (t, y))) (hfB x)).symm
  · rintro ⟨t, (x | x) | x | x⟩ ht
    all_goals simp only [lt_min_iff] at ht
    · refine ((congrArg θ (hk (t, Sum.inl (Sum.inl x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inl y))) (hk₁ (t, Sum.inl x) ht.2.2.1).symm)).trans ?_
      refine (hθS _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inl y)) (ho₁ (t, Sum.inl x) ht.1.2.1)).trans
        ?_).trans (ho (t, Sum.inl (Sum.inl x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').outCollar (t, y))) (hgS x)).symm
    · refine ((congrArg θ (hk (t, Sum.inl (Sum.inr x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inl y))) (hk₁ (t, Sum.inr x) ht.2.2.1).symm)).trans ?_
      refine (hθT _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inr y)) (ho₂ (t, Sum.inl x) ht.1.2.2)).trans
        ?_).trans (ho (t, Sum.inl (Sum.inr x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').outCollar (t, y))) (hgT x)).symm
    · refine ((congrArg θ (hk (t, Sum.inr (Sum.inl x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inr y))) (hk₂ (t, Sum.inl x) ht.2.2.2).symm)).trans ?_
      refine (hθA _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inl y)) (ho₁ (t, Sum.inr x) ht.1.2.1)).trans
        ?_).trans (ho (t, Sum.inr (Sum.inl x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').outCollar (t, y))) (hgA x)).symm
    · refine ((congrArg θ (hk (t, Sum.inr (Sum.inr x)) ht.2.1)).symm.trans
        (congrArg (fun y => θ (φ (Sum.inr y))) (hk₂ (t, Sum.inr x) ht.2.2.2).symm)).trans ?_
      refine (hθB _).trans ?_
      refine ((congrArg (fun y => ψ (Sum.inr y)) (ho₂ (t, Sum.inr x) ht.1.2.2)).trans
        ?_).trans (ho (t, Sum.inr (Sum.inr x)) ht.1.1)
      exact (congrArg (fun y => ψ ((X.sum X').outCollar (t, y))) (hgB x)).symm

end CGP

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' A A' T T' B B' : DecoratedSurface r}
  {M₁ : DecoratedCobordism S S'} {N₁ : DecoratedCobordism A A'} {M₂ : DecoratedCobordism T T'}
  {N₂ : DecoratedCobordism B B'} {X : DecoratedCobordism (S.sum A) (S'.sum A')}
  {X' : DecoratedCobordism (T.sum B) (T'.sum B')}
  {Z : DecoratedCobordism ((S.sum A).sum (T.sum B)) ((S'.sum A').sum (T'.sum B'))}
  {MM : DecoratedCobordism (S.sum T) (S'.sum T')}
  {NN : DecoratedCobordism (A.sum B) (A'.sum B')}
  {Y : DecoratedCobordism ((S.sum T).sum (A.sum B)) ((S'.sum T').sum (A'.sum B'))}

/-- **Exchanging the middle pieces of a union of four.**  A gluing with `Z`, its two ends read
through the exchanges `f` and `g` of the middle surfaces, is a gluing with `Y`. -/
theorem IsDisjointUnion.isGluing_middleExchange (hX : M₁.IsDisjointUnion N₁ X)
    (hX' : M₂.IsDisjointUnion N₂ X') (hZ : X.IsDisjointUnion X' Z)
    (hMM : M₁.IsDisjointUnion M₂ MM) (hNN : N₁.IsDisjointUnion N₂ NN)
    (hY : MM.IsDisjointUnion NN Y)
    (f : ((S.sum T).sum (A.sum B)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((S.sum A).sum (T.sum B)).surface.carrier)
    (hf : ((S.sum T).sum (A.sum B)).surface.orientation.Preserves
      ((S.sum A).sum (T.sum B)).surface.orientation f)
    (hfm : MarkedPoint.map f '' ((S.sum T).sum (A.sum B)).marks = ((S.sum A).sum (T.sum B)).marks)
    (hfb : ∀ i, f (((S.sum T).sum (A.sum B)).base i) ∈ range ((S.sum A).sum (T.sum B)).base)
    (hfc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      ((S.sum T).sum (A.sum B)).cohomologyClass ((S.sum A).sum (T.sum B)).cohomologyClass)
    (hfS : ∀ x, f (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hfT : ∀ x, f (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hfA : ∀ x, f (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hfB : ∀ x, f (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x))
    (g : ((S'.sum T').sum (A'.sum B')).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((S'.sum A').sum (T'.sum B')).surface.carrier)
    (hg : ((S'.sum T').sum (A'.sum B')).surface.orientation.Preserves
      ((S'.sum A').sum (T'.sum B')).surface.orientation g)
    (hgm : MarkedPoint.map g '' ((S'.sum T').sum (A'.sum B')).marks =
      ((S'.sum A').sum (T'.sum B')).marks)
    (hgb : ∀ i, g (((S'.sum T').sum (A'.sum B')).base i) ∈
      range ((S'.sum A').sum (T'.sum B')).base)
    (hgc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      ((S'.sum T').sum (A'.sum B')).cohomologyClass ((S'.sum A').sum (T'.sum B')).cohomologyClass)
    (hgS : ∀ x, g (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hgT : ∀ x, g (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hgA : ∀ x, g (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hgB : ∀ x, g (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x))
    {E : DecoratedSurface r} {W : DecoratedCobordism E ((S.sum T).sum (A.sum B))}
    {K : DecoratedCobordism E ((S'.sum T').sum (A'.sum B'))}
    (hW : W.IsGluing ((Z.relabelOut g hg hgm hgb hgc).relabelIn f hf hfm hfb hfc) K) :
    W.IsGluing Y K := by
  obtain ⟨ψ₁, hψ₁, hu₁, hv₁, hc₁, hd₁, hw₁⟩ := hX
  obtain ⟨ψ₂, hψ₂, hu₂, hv₂, hc₂, hd₂, hw₂⟩ := hX'
  obtain ⟨ψ, ⟨hp, ⟨a, ha, hi⟩, ⟨b, hb, ho⟩⟩, hu, hv, hc, hd, hw⟩ := hZ
  obtain ⟨φ₁, hφ₁, hru₁, hrv₁, ⟨κ₁, hκ₁, hκv₁, hκc₁⟩, ⟨μ₁, hμ₁, hμv₁, hμc₁⟩, hrw₁⟩ := hMM
  obtain ⟨φ₂, hφ₂, hru₂, hrv₂, ⟨κ₂, hκ₂, hκv₂, hκc₂⟩, ⟨μ₂, hμ₂, hμv₂, hμc₂⟩, hrw₂⟩ := hNN
  obtain ⟨φ, hφ, hru, hrv, ⟨κ, hκ, hκv, hκc⟩, ⟨μ, hμ, hμv, hμc⟩, hrw⟩ := hY
  set Z' := (Z.relabelOut g hg hgm hgb hgc).relabelIn f hf hfm hfb hfc with hZ'
  have hid : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      Z.cohomologyClass Z'.cohomologyClass := by
    have h₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        (Z.relabelOut g hg hgm hgb hgc).cohomologyClass Z.cohomologyClass :=
      ⟨Z.relabelOutCompl g hg hgm, Z.mapsTo_relabelOutCompl g hg hgm hgb, fun _ => rfl, rfl⟩
    have h₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        Z'.cohomologyClass (Z.relabelOut g hg hgm hgb hgc).cohomologyClass :=
      ⟨(Z.relabelOut g hg hgm hgb hgc).relabelInCompl f hf hfm,
        (Z.relabelOut g hg hgm hgb hgc).mapsTo_relabelInCompl f hf hfm hfb, fun _ => rfl, rfl⟩
    refine (h₂.trans h₁).symm continuous_id (fun _ => rfl) (fun y hy h' => hy
      ((Z.support_relabelOutGraph g hg hgm).le
        (((Z.relabelOut g hg hgm hgb hgc).support_relabelInGraph f hf hfm).le h'))) ?_
    rintro y (⟨_, ⟨i, rfl⟩, hy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
    · exact Or.inl ⟨f.symm (((S.sum A).sum (T.sum B)).base i),
        DecoratedSurface.symm_base_mem_range hfb i,
        (congrArg Z.toBordismB.inEnd (f.apply_symm_apply _)).trans hy⟩
    · exact Or.inr ⟨g.symm (((S'.sum A').sum (T'.sum B')).base i),
        DecoratedSurface.symm_base_mem_range hgb i,
        (congrArg Z.toBordismB.outEnd (g.apply_symm_apply _)).trans hy⟩
  obtain ⟨θ, hθ, hθS, hθT, hθA, hθB⟩ := IsBordismEquiv.exists_middleExchange (Z := Z'.toBordismB)
    hψ₁ hψ₂ hφ₁ hφ₂ hφ hp f hfS hfT hfA hfB g hgS hgT hgA hgB ha (fun p hp' => hi (p.1, f p.2) hp')
    hb (fun p hp' => ho (p.1, g p.2) hp')
  -- the figures
  have dθ : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ y :=
    fun y => θ.mdifferentiable (by simp) y
  have dl : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (φ ∘ Sum.inl) y := fun y =>
    (Manifold.mdifferentiableAt_comp_inl φ _).2 (φ.mdifferentiable (by simp) _)
  have dr : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (φ ∘ Sum.inr) y := fun y =>
    (Manifold.mdifferentiableAt_comp_inr φ _).2 (φ.mdifferentiable (by simp) _)
  have el : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inl) y := fun y =>
    (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _)
  have er : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inr) y := fun y =>
    (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _)
  have eS : ((M₁.graph.figure.map (φ₁ ∘ Sum.inl)).map (φ ∘ Sum.inl)).map θ =
      (M₁.graph.figure.map (ψ₁ ∘ Sum.inl)).map (ψ ∘ Sum.inl) :=
    ManifoldFigure.map_map_map_eq
      (fun _ => (Manifold.mdifferentiableAt_comp_inl φ₁ _).2 (φ₁.mdifferentiable (by simp) _))
      dl dθ
      (fun _ => (Manifold.mdifferentiableAt_comp_inl ψ₁ _).2 (ψ₁.mdifferentiable (by simp) _))
      el hθS
  have eT : ((M₂.graph.figure.map (φ₁ ∘ Sum.inr)).map (φ ∘ Sum.inl)).map θ =
      (M₂.graph.figure.map (ψ₂ ∘ Sum.inl)).map (ψ ∘ Sum.inr) :=
    ManifoldFigure.map_map_map_eq
      (fun _ => (Manifold.mdifferentiableAt_comp_inr φ₁ _).2 (φ₁.mdifferentiable (by simp) _))
      dl dθ
      (fun _ => (Manifold.mdifferentiableAt_comp_inl ψ₂ _).2 (ψ₂.mdifferentiable (by simp) _))
      er hθT
  have eA : ((N₁.graph.figure.map (φ₂ ∘ Sum.inl)).map (φ ∘ Sum.inr)).map θ =
      (N₁.graph.figure.map (ψ₁ ∘ Sum.inr)).map (ψ ∘ Sum.inl) :=
    ManifoldFigure.map_map_map_eq
      (fun _ => (Manifold.mdifferentiableAt_comp_inl φ₂ _).2 (φ₂.mdifferentiable (by simp) _))
      dr dθ
      (fun _ => (Manifold.mdifferentiableAt_comp_inr ψ₁ _).2 (ψ₁.mdifferentiable (by simp) _))
      el hθA
  have eB : ((N₂.graph.figure.map (φ₂ ∘ Sum.inr)).map (φ ∘ Sum.inr)).map θ =
      (N₂.graph.figure.map (ψ₂ ∘ Sum.inr)).map (ψ ∘ Sum.inr) :=
    ManifoldFigure.map_map_map_eq
      (fun _ => (Manifold.mdifferentiableAt_comp_inr φ₂ _).2 (φ₂.mdifferentiable (by simp) _))
      dr dθ
      (fun _ => (Manifold.mdifferentiableAt_comp_inr ψ₂ _).2 (ψ₂.mdifferentiable (by simp) _))
      er hθB
  have hfig : Y.graph.figure.map θ = Z'.graph.figure := by
    refine Prod.ext ?_ ?_
    · show _ '' Y.graph.figure.1 = Z.graph.figure.1
      rw [hru, hu]
      show _ '' (_ '' MM.graph.figure.1 ∪ _ '' NN.graph.figure.1) =
        _ '' X.graph.figure.1 ∪ _ '' X'.graph.figure.1
      rw [hru₁, hru₂, hu₁, hu₂]
      simp only [image_union]
      refine (image_union ..).trans ((congrArg₂ (· ∪ ·) (image_union ..) (image_union ..)).trans ?_)
      refine (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg Prod.fst eS) (congrArg Prod.fst eT))
        (congrArg₂ (· ∪ ·) (congrArg Prod.fst eA) (congrArg Prod.fst eB))).trans ?_
      exact union_union_union_comm _ _ _ _
    · show _ '' Y.graph.figure.2 = Z.graph.figure.2
      rw [hrv, hv]
      show _ '' (_ '' MM.graph.figure.2 ∪ _ '' NN.graph.figure.2) =
        _ '' X.graph.figure.2 ∪ _ '' X'.graph.figure.2
      rw [hrv₁, hrv₂, hv₁, hv₂]
      simp only [image_union]
      refine (image_union ..).trans ((congrArg₂ (· ∪ ·) (image_union ..) (image_union ..)).trans ?_)
      refine (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg Prod.snd eS) (congrArg Prod.snd eT))
        (congrArg₂ (· ∪ ·) (congrArg Prod.snd eA) (congrArg Prod.snd eB))).trans ?_
      exact union_union_union_comm _ _ _ _
  -- the classes
  have hs := image_support_of_isSame hθ (ManifoldFigure.IsSame.of_eq hfig)
  have hK : ∀ w : ↥(Y.graph.support)ᶜ, θ w ∈ (Z'.graph.support)ᶜ := fun w hw' => by
    rw [← hs] at hw'
    obtain ⟨u, hu', hue⟩ := hw'
    exact w.2 (θ.injective hue ▸ hu')
  let Q : C(↥(Y.graph.support)ᶜ, ↥(Z'.graph.support)ᶜ) :=
    ⟨fun w => ⟨θ w, hK w⟩, (θ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q Y.graph.basePoints Z'.graph.basePoints := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
    · exact Or.inl ⟨y, hy, (hθ.apply_inEnd y).symm.trans (congrArg θ hyw)⟩
    · exact Or.inr ⟨y, hy, (hθ.apply_outEnd y).symm.trans (congrArg θ hyw)⟩
  have hcl : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Q hQ
      Z'.cohomologyClass = Y.cohomologyClass := by
    obtain ⟨ι₁, hι₁, hιv₁, hιc₁⟩ := (hc₁.trans hc).trans hid
    obtain ⟨ι₂, hι₂, hιv₂, hιc₂⟩ := (hc₂.trans hd).trans hid
    obtain ⟨ι₃, hι₃, hιv₃, hιc₃⟩ := (hd₁.trans hc).trans hid
    obtain ⟨ι₄, hι₄, hιv₄, hιc₄⟩ := (hd₂.trans hd).trans hid
    refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hφ hru hrv hκv hμv hκ hμ _ ?_ ?_)
    · refine eq_zero_of_map_inl_inr hφ₁ hru₁ hrv₁ hκv₁ hμv₁ hκ₁ hμ₁ _ ?_ ?_
      · have e : Q.comp (κ.comp κ₁) = ι₁ := ContinuousMap.ext fun x => Subtype.ext <| by
          show θ (κ (κ₁ x) : Y.toBordismB.carrier) = (ι₁ x).1
          rw [hκv, hιv₁]
          exact (congrArg (fun y => θ (φ (Sum.inl y))) (hκv₁ x)).trans (hθS x.1)
        rw [map_sub, map_sub, sub_eq_zero, hκc, hκc₁,
          relativeCohomology.map_map ℤ _ 1 κ κ₁ hκ hκ₁ _ (hκ.comp hκ₁),
          relativeCohomology.map_map ℤ _ 1 Q (κ.comp κ₁) hQ (hκ.comp hκ₁) _
            (hQ.comp (hκ.comp hκ₁))]
        exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hι₁ e) _).trans hιc₁
      · have e : Q.comp (κ.comp μ₁) = ι₂ := ContinuousMap.ext fun x => Subtype.ext <| by
          show θ (κ (μ₁ x) : Y.toBordismB.carrier) = (ι₂ x).1
          rw [hκv, hιv₂]
          exact (congrArg (fun y => θ (φ (Sum.inl y))) (hμv₁ x)).trans (hθT x.1)
        rw [map_sub, map_sub, sub_eq_zero, hκc, hμc₁,
          relativeCohomology.map_map ℤ _ 1 κ μ₁ hκ hμ₁ _ (hκ.comp hμ₁),
          relativeCohomology.map_map ℤ _ 1 Q (κ.comp μ₁) hQ (hκ.comp hμ₁) _
            (hQ.comp (hκ.comp hμ₁))]
        exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hι₂ e) _).trans hιc₂
    · refine eq_zero_of_map_inl_inr hφ₂ hru₂ hrv₂ hκv₂ hμv₂ hκ₂ hμ₂ _ ?_ ?_
      · have e : Q.comp (μ.comp κ₂) = ι₃ := ContinuousMap.ext fun x => Subtype.ext <| by
          show θ (μ (κ₂ x) : Y.toBordismB.carrier) = (ι₃ x).1
          rw [hμv, hιv₃]
          exact (congrArg (fun y => θ (φ (Sum.inr y))) (hκv₂ x)).trans (hθA x.1)
        rw [map_sub, map_sub, sub_eq_zero, hμc, hκc₂,
          relativeCohomology.map_map ℤ _ 1 μ κ₂ hμ hκ₂ _ (hμ.comp hκ₂),
          relativeCohomology.map_map ℤ _ 1 Q (μ.comp κ₂) hQ (hμ.comp hκ₂) _
            (hQ.comp (hμ.comp hκ₂))]
        exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hι₃ e) _).trans hιc₃
      · have e : Q.comp (μ.comp μ₂) = ι₄ := ContinuousMap.ext fun x => Subtype.ext <| by
          show θ (μ (μ₂ x) : Y.toBordismB.carrier) = (ι₄ x).1
          rw [hμv, hιv₄]
          exact (congrArg (fun y => θ (φ (Sum.inr y))) (hμv₂ x)).trans (hθB x.1)
        rw [map_sub, map_sub, sub_eq_zero, hμc, hμc₂,
          relativeCohomology.map_map ℤ _ 1 μ μ₂ hμ hμ₂ _ (hμ.comp hμ₂),
          relativeCohomology.map_map ℤ _ 1 Q (μ.comp μ₂) hQ (hμ.comp hμ₂) _
            (hQ.comp (hμ.comp hμ₂))]
        exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hι₄ e) _).trans hιc₄
  refine hW.congr_right hθ hfig ⟨Q, hQ, fun _ => rfl, hcl⟩ ?_
  show Y.weight = Z.weight
  rw [hrw, hrw₁, hrw₂, hw, hw₁, hw₂]
  ring

end CGP.DecoratedCobordism

end
