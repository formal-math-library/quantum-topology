/-
Summands of representatives of 2-morphisms, with their weights.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumSignature
import Canon.Lemmas.BordismPresentation.Signature.Relation
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Weight summands

A map `J` of the bordism of a representative `y` into that of `z` exhibits `y` as a weight
summand of `z` when it is an oriented embedding and every open and closed part of the bounding
4-manifold of `y` has the signature of the part of that of `z` over the same points.  The summands
of a disjoint union are weight summands, as are the factors of a vertical gluing along an empty
piece.  Representatives which are weight summands at corresponding places of related ones are
related.

## Main definitions

* `BordismPresentation.Signature.IsWeightSummand y z J`.

## Main results

* `IsWeightSummand.trans`, `IsWeightSummand.map`.
* `isWeightSummand_of_isDisjointUnion`, `exists_isWeightSummand_of_isVerticalGluing`.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B A' B' A'' B'' : Obj}

/-- The point of the bounding 4-manifold at a point of the bordism. -/
abbrev bordismPoint {f g : Hom A B} (x : TwoHom f g) (p : x.bordism.carrier) :
    x.bounding.carrier :=
  x.boundaryIncl (x.inclBordism p)

/-- `J` embeds the bordism of `y` in that of `z`, and open and closed parts of the bounding
4-manifold of `y` have the signatures of those of `z` over their images. -/
structure IsWeightSummand {f g : Hom A B} {f' g' : Hom A' B'} (y : TwoHom f g) (z : TwoHom f' g')
    (J : y.bordism.carrier → z.bordism.carrier) : Prop where
  injective : Injective J
  isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ J
  preserves : y.bordism.orientation.Preserves z.bordism.orientation J
  exists_part : ∀ U : Opens y.bounding.carrier, IsClosed (U : Set y.bounding.carrier) →
    ∃ V : Opens z.bounding.carrier, IsClosed (V : Set z.bounding.carrier) ∧
      (∀ p, bordismPoint z (J p) ∈ V ↔ bordismPoint y p ∈ U) ∧
      (∀ q, q ∉ range J → bordismPoint z q ∉ V) ∧
      ∀ s, Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U) s →
        Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) s

/-- An orientation preserving local diffeomorphism between the embedded pieces is induced by one
of the ambient bordisms. -/
theorem exists_diffeomorph_of_image {m : ℕ} {P P' Z Z' : Type} [TopologicalSpace P]
    [CompactSpace P] [TopologicalSpace P'] [CompactSpace P'] [TopologicalSpace Z]
    [TopologicalSpace Z'] [T2Space Z'] [T2Space P']
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) P']
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Z]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Z']
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ P] [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ P']
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ Z] [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ Z']
    {oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) P}
    {oP' : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) P'}
    {oZ : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) Z}
    {oZ' : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) Z'} {J : P → Z} {J' : P' → Z'}
    (hJi : Injective J)
    (hJ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ J)
    (hJo : oP.Preserves oZ J) (hJi' : Injective J')
    (hJ' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ J')
    (hJo' : oP'.Preserves oZ' J')
    (ψ : Z ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z')
    (hψ : oZ.Preserves oZ' ψ) (hr : ψ '' range J = range J') :
    ∃ G : P ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ P',
      oP.Preserves oP' G ∧ ∀ p, J' (G p) = ψ (J p) := by
  choose g hg using fun p => hr.le (mem_image_of_mem ψ (mem_range_self (f := J) p))
  have he : J' ∘ g = ⇑ψ ∘ J := funext hg
  have hbij : Bijective g := by
    refine ⟨fun a b h => hJi (ψ.injective ((hg a).symm.trans ((congrArg J' h).trans (hg b)))),
      fun p' => ?_⟩
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hr.ge (mem_range_self p')
    exact ⟨p, hJi' ((hg p).trans hp)⟩
  have hcg : Continuous g := by
    refine (hJ'.contMDiff.continuous.isClosedEmbedding hJi').isEmbedding.continuous_iff.2 ?_
    rw [he]
    exact ψ.continuous.comp hJ.contMDiff.continuous
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ g :=
    fun p => Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hJ' _)
      (he ▸ (hJ p).comp _ _ (ψ.isLocalDiffeomorph (J p))) hcg.continuousAt
  refine ⟨hloc.diffeomorphOfBijective hbij, fun p => ?_, hg⟩
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  refine Manifold.Orientation.PreservesAt.of_comp_left (hJo' _) ?_
    ((hJ' _).mdifferentiableAt h1) ((hloc p).mdifferentiableAt h1)
  exact (he ▸ Manifold.Orientation.Preserves.comp (f := ψ) (g := J) hψ hJo
    (ψ.contMDiff.mdifferentiable h1) (hJ.contMDiff.mdifferentiable h1) :
      oP.Preserves oZ' (J' ∘ g)) p

namespace IsWeightSummand

variable {f g : Hom A B} {f' g' : Hom A' B'} {y : TwoHom f g} {z : TwoHom f' g'}
  {J : y.bordism.carrier → z.bordism.carrier}

/-- Weight summands of weight summands are weight summands. -/
theorem trans {f'' g'' : Hom A'' B''} {w : TwoHom f'' g''}
    {J' : z.bordism.carrier → w.bordism.carrier} (h : IsWeightSummand y z J)
    (h' : IsWeightSummand z w J') : IsWeightSummand y w (J' ∘ J) := by
  refine ⟨h'.injective.comp h.injective, fun p => (h.isLocalDiffeomorph p).comp _ _
    (h'.isLocalDiffeomorph (J p)), Manifold.Orientation.Preserves.comp h'.preserves h.preserves
      (h'.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp))
      (h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)), fun U hU => ?_⟩
  obtain ⟨V, hV, hVin, hVout, hVs⟩ := h.exists_part U hU
  obtain ⟨V', hV', hin, hout, hs⟩ := h'.exists_part V hV
  refine ⟨V', hV', fun p => (hin (J p)).trans (hVin p), fun q hq => ?_, fun s h => hs s (hVs s h)⟩
  by_cases hq' : q ∈ range J'
  · obtain ⟨a, rfl⟩ := hq'
    exact fun ha => hVout a (fun ⟨b, hb⟩ => hq ⟨b, congrArg J' hb⟩) ((hin a).1 ha)
  · exact hout q hq'

/-- A weight summand of a representative is one of every related representative. -/
theorem map {z' : TwoHom f' g'} (h : IsWeightSummand y z J)
    {ψ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.bordism.carrier}
    (hψ : (z.bordism.orientation.Preserves z'.bordism.orientation ψ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × f'.bordism.carrier, p.1.1 0 < ε →
          ψ (z.bordism.sourceCollar p) = z'.bordism.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × g'.bordism.carrier, p.1.1 0 < ε →
          ψ (z.bordism.targetCollar p) = z'.bordism.targetCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A'.manifold).carrier, p.1.1 0 < ε →
          ψ (z.bordism.inCollar p) = z'.bordism.inCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B'.manifold).carrier, p.1.1 0 < ε →
          ψ (z.bordism.outCollar p) = z'.bordism.outCollar p))
    (hsig : ∀ (U : Opens z.bounding.carrier) (U' : Opens z'.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → IsClosed (U' : Set z'.bounding.carrier) →
      (∀ p, bordismPoint z p ∈ U ↔ bordismPoint z' (ψ p) ∈ U') →
      ∀ s, Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) s ↔
        Manifold.IsSignature 1 (z'.bounding.orientation.restrictOpens U') s) :
    IsWeightSummand y z' (ψ ∘ J) := by
  obtain ⟨hψo, ε, hε, hs, ht, hi, ho⟩ := hψ
  refine ⟨ψ.injective.comp h.injective, fun p => (h.isLocalDiffeomorph p).comp _ _
    (ψ.isLocalDiffeomorph (J p)), Manifold.Orientation.Preserves.comp hψo h.preserves
      (ψ.contMDiff.mdifferentiable (by simp))
      (h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)), fun U hU => ?_⟩
  obtain ⟨V, hV, hVin, hVout, hVs⟩ := h.exists_part U hU
  obtain ⟨φ, -, hX, -⟩ := z.isClosedUp.exists_diffeomorph z'.isClosedUp ψ hψo hε hs ht hi ho
  obtain ⟨V', hV', hVV'⟩ := exists_part_of_closed_map φ.toHomeomorph V hV
  have key : ∀ p, bordismPoint z p ∈ V ↔ bordismPoint z' (ψ p) ∈ V' := fun p => by
    show z.boundaryIncl _ ∈ V ↔ z'.boundaryIncl _ ∈ V'
    rw [hVV', ← hX p]
    rfl
  refine ⟨V', hV', fun p => (key (J p)).symm.trans (hVin p), fun q hq => ?_,
    fun s h' => (hsig V V' hV hV' key s).1 (hVs s h')⟩
  obtain ⟨p, rfl⟩ := ψ.surjective q
  exact fun hp => hVout p (fun ⟨b, hb⟩ => hq ⟨b, congrArg ψ hb⟩) ((key p).2 hp)

/-- Summands at corresponding places of related representatives have equal signatures over
corresponding points. -/
theorem signature_iff {f'' g'' : Hom A B} {y' : TwoHom f'' g''} {z' : TwoHom f' g'}
    {J' : y'.bordism.carrier → z'.bordism.carrier} (h : IsWeightSummand y z J)
    (h' : IsWeightSummand y' z' J')
    {ψ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.bordism.carrier}
    (hsig : ∀ (U : Opens z.bounding.carrier) (U' : Opens z'.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → IsClosed (U' : Set z'.bounding.carrier) →
      (∀ p, bordismPoint z p ∈ U ↔ bordismPoint z' (ψ p) ∈ U') →
      ∀ s, Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) s ↔
        Manifold.IsSignature 1 (z'.bounding.orientation.restrictOpens U') s)
    {G : y.bordism.carrier → y'.bordism.carrier} (hG : Surjective G)
    (hGJ : ∀ p, J' (G p) = ψ (J p)) {U : Opens y.bounding.carrier}
    {U' : Opens y'.bounding.carrier} (hU : IsClosed (U : Set y.bounding.carrier))
    (hU' : IsClosed (U' : Set y'.bounding.carrier))
    (hUU' : ∀ p, bordismPoint y p ∈ U ↔ bordismPoint y' (G p) ∈ U') (s : ℤ) :
    Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U) s ↔
      Manifold.IsSignature 1 (y'.bounding.orientation.restrictOpens U') s := by
  obtain ⟨V, hV, hin, hout, hs⟩ := h.exists_part U hU
  obtain ⟨V', hV', hin', hout', hs'⟩ := h'.exists_part U' hU'
  have key : ∀ q, bordismPoint z q ∈ V ↔ bordismPoint z' (ψ q) ∈ V' := fun q => by
    by_cases hq : q ∈ range J
    · obtain ⟨p, rfl⟩ := hq
      rw [hin, ← hGJ, hin', hUU']
    · refine iff_of_false (hout q hq) (hout' _ fun ⟨a, ha⟩ => ?_)
      obtain ⟨p, rfl⟩ := hG a
      exact hq ⟨p, ψ.injective ((hGJ p).symm.trans ha)⟩
  obtain ⟨t, ht⟩ := y.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  obtain ⟨t', ht'⟩ := y'.bounding.exists_isSignature_restrictOpens finrank_closedModel U' hU'
  obtain rfl : t = t' := z'.bounding.isSignature_restrictOpens_unique V' hV'
    ((hsig V V' hV hV' key t).1 (hs t ht)) (hs' t' ht')
  exact ⟨fun h => y.bounding.isSignature_restrictOpens_unique U hU h ht ▸ ht',
    fun h => y'.bounding.isSignature_restrictOpens_unique U' hU' h ht' ▸ ht⟩

end IsWeightSummand

/-- A representative embedded in another with its bounding 4-manifold is a weight summand. -/
theorem isWeightSummand_of_embedding {f g : Hom A B} {f' g' : Hom A' B'} {y : TwoHom f g}
    {z : TwoHom f' g'} {J : y.bordism.carrier → z.bordism.carrier}
    {I : y.bounding.carrier → z.bounding.carrier} (hJi : Injective J)
    (hJ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ J)
    (hJo : y.bordism.orientation.Preserves z.bordism.orientation J) (hIi : Injective I)
    (hI : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ I)
    (hIo : y.bounding.orientation.Preserves z.bounding.orientation I)
    (hcomm : ∀ p, bordismPoint z (J p) = I (bordismPoint y p))
    (hout : ∀ q, q ∉ range J → bordismPoint z q ∉ range I) : IsWeightSummand y z J := by
  refine ⟨hJi, hJ, hJo, fun U hU => ?_⟩
  refine ⟨⟨I '' U, hI.isOpenMap _ U.2⟩, (hU.isCompact.image hI.contMDiff.continuous).isClosed,
    fun p => ?_, fun q hq hq' => hout q hq (image_subset_range I U hq'),
    fun s hs => Bounding.isSignature_image I hIi hI hIo hU rfl hs⟩
  rw [hcomm]
  exact hIi.mem_set_image

/-- The inclusions of the surfaces in a disjoint union of 1-morphisms are determined by those of
the bounding 3-manifolds. -/
theorem eq_of_homUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'} {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {m₁ m₁' : f.bordism.carrier → h.bordism.carrier}
    {m₂ m₂' : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hm : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ m₁ m₂ k₁ k₂)
    (hm' : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ m₁' m₂' k₁ k₂) :
    (∀ p, m₁ p = m₁' p) ∧ ∀ p, m₂ p = m₂' p := by
  obtain ⟨G, a₁, a₂, c, hG, hC, -, hS⟩ := h.isClosedUp
  have hinj : Injective h.inclBordism := hS ▸ hC.2.1.1.comp hG.2.1.2
  refine ⟨fun p => ?_, fun p => ?_⟩
  · exact hinj (Prod.ext_iff.1 (h.bounding.injective_targetCollar
      ((hm.2.2.2.1 (Manifold.halfLineMk 0) p).trans
        (hm'.2.2.2.1 (Manifold.halfLineMk 0) p).symm))).2
  · exact hinj (Prod.ext_iff.1 (h.bounding.injective_targetCollar
      ((hm.2.2.2.2.1 (Manifold.halfLineMk 0) p).trans
        (hm'.2.2.2.2.1 (Manifold.halfLineMk 0) p).symm))).2

/-- Each summand of a disjoint union is a weight summand. -/
theorem isWeightSummand_of_isDisjointUnion {f f' : Hom A B} {g g' : Hom A' B'}
    {h h' : Hom A'' B''} {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hu : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    IsWeightSummand x z j₁ ∧ IsWeightSummand y z j₂ := by
  obtain ⟨-, -, hj, -, -, -, -, hi, hb₁, hb₂, -⟩ := hu
  obtain ⟨⟨hj₁, hj₂⟩, hjc, ⟨hjd₁, hjo₁⟩, hjd₂, hjo₂⟩ := hj
  obtain ⟨⟨hi₁, hi₂⟩, hic, ⟨hid₁, hio₁⟩, hid₂, hio₂⟩ := hi
  refine ⟨isWeightSummand_of_embedding hj₁ hjd₁ hjo₁ hi₁ hid₁ hio₁ (fun p => hb₁ _ p)
    fun q hq hq' => ?_, isWeightSummand_of_embedding hj₂ hjd₂ hjo₂ hi₂ hid₂ hio₂
    (fun p => hb₂ _ p) fun q hq hq' => ?_⟩
  · obtain ⟨a, rfl⟩ := (hjc.sup_eq_top.ge (mem_univ q)).resolve_left hq
    exact disjoint_left.1 hic.disjoint hq' ⟨_, (hb₂ _ a).symm⟩
  · obtain ⟨a, rfl⟩ := (hjc.sup_eq_top.ge (mem_univ q)).resolve_right hq
    exact disjoint_left.1 hic.disjoint ⟨_, (hb₁ _ a).symm⟩ hq'

/-- Each factor of a vertical gluing along an empty piece is a weight summand. -/
theorem exists_isWeightSummand_of_isVerticalGluing {f g h : Hom A B} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} (hz : x.IsVerticalGluing y z) [IsEmpty g.bordism.carrier]
    [IsEmpty g.bounding.carrier] :
    ∃ (j₁ : x.bordism.carrier → z.bordism.carrier) (j₂ : y.bordism.carrier → z.bordism.carrier),
      IsWeightSummand x z j₁ ∧ IsWeightSummand y z j₂ ∧ IsCompl (range j₁) (range j₂) := by
  obtain ⟨j₁, j₂, i₁, i₂, -, -, hX, hW, -, -, hb₁, hb₂, -, -⟩ := hz
  obtain ⟨-, ⟨hj₁, hj₂⟩, ⟨hcov, heq⟩, hjd₁, hjd₂, -⟩ := hX.1
  obtain ⟨-, ⟨hi₁, hi₂⟩, ⟨hicov, hieq⟩, hid₁, hid₂, -⟩ := hW
  have hdis : ∀ a b, j₁ a ≠ j₂ b := fun a b e => ((heq a b).1 e).elim fun c _ => isEmptyElim c
  have hidis : ∀ a b, i₁ a ≠ i₂ b := fun a b e => ((hieq a b).1 e).elim fun c _ => isEmptyElim c
  have hcompl : IsCompl (range j₁) (range j₂) :=
    ⟨disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => hdis a b (ha.trans hb.symm),
      codisjoint_iff.2 hcov⟩
  have hnot₁ : ∀ a, a ∉ x.collarTarget '' {p | p.1.1 0 = 0} := fun a ⟨p, _, _⟩ => isEmptyElim p.2
  have hnot₂ : ∀ b, b ∉ y.collarSource '' {p | p.1.1 0 = 0} := fun b ⟨p, _, _⟩ => isEmptyElim p.2
  refine ⟨j₁, j₂, isWeightSummand_of_embedding hj₁ (fun a => (hjd₁ a ?_).1)
    (fun a => (hjd₁ a ?_).2) hi₁ (fun a => (hid₁ a (hnot₁ a)).1) (fun a => (hid₁ a (hnot₁ a)).2)
    hb₁ fun q hq hq' => ?_, isWeightSummand_of_embedding hj₂ (fun a => (hjd₂ a ?_).1)
    (fun a => (hjd₂ a ?_).2) hi₂ (fun a => (hid₂ a (hnot₂ a)).1) (fun a => (hid₂ a (hnot₂ a)).2)
    hb₂ fun q hq hq' => ?_, hcompl⟩
  · exact fun ⟨p, _, _⟩ => isEmptyElim p.2
  · exact fun ⟨p, _, _⟩ => isEmptyElim p.2
  · obtain ⟨a, rfl⟩ := (hcov.ge (mem_univ q)).resolve_left hq
    obtain ⟨b, hb⟩ := hq'
    exact hidis b _ (hb.trans (hb₂ a))
  · exact fun ⟨p, _, _⟩ => isEmptyElim p.2
  · exact fun ⟨p, _, _⟩ => isEmptyElim p.2
  · obtain ⟨a, rfl⟩ := (hcov.ge (mem_univ q)).resolve_right hq
    obtain ⟨b, hb⟩ := hq'
    exact hidis _ b ((hb₁ a).symm.trans hb.symm)

end BordismPresentation.Signature

end
