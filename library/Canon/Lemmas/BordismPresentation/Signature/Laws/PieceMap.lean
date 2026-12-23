/-
Inclusions of a piece into bordisms which agree with the faces up to components.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.BordismPresentation.Signature.Laws.CorrectMap
import Canon.Lemmas.BordismPresentation.Signature.Transport

/-!
# Piece maps

The inclusion of a piece into a glued bordism, when the other pieces add nothing but segments, is
a piece map: an open embedding of the interior which meets every component and carries the source
and the target of the piece into the components of prescribed points of those of the bordism.
Piece maps compose.  Two bordisms of one class receiving piece maps with the same prescription are
diffeomorphic by a map which matches them up to components; so two representatives to which one is
transported along such maps have one class.

## Main definitions

* `BordismPresentation.Signature.IsPieceMap x z μ ν j`.

## Main results

* `IsPieceMap.comp`, `vertical_left`, `vertical_right`, `horizontal_left`, `horizontal_right`.
* `BordismPresentation.Signature.mk_eq_mk_of_pieceMap`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

section Bordism

variable {m : ℕ} {M N M' N' M'' N'' : ClosedOrientedManifold m} {S T : BordismB M N}
  {S' T' : BordismB M' N'} {S'' T'' : BordismB M'' N''}

/-- A point of a face at height zero. -/
theorem halfLineMk_zero_apply : (halfLineMk 0).1 0 = 0 :=
  (halfLine_coord_eq_zero_iff _).2 rfl

/-- The four faces lie on the boundary. -/
theorem faces_mem_boundary (W : TwoBordism S T) :
    (∀ s, W.sourceCollar (halfLineMk 0, s) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) ∧
    (∀ s, W.targetCollar (halfLineMk 0, s) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) ∧
    (∀ c, W.inCollar (halfLineMk 0, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) ∧
    ∀ c, W.outCollar (halfLineMk 0, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq]
  exact ⟨fun s => Or.inl (Or.inl ⟨_, halfLineMk_zero_apply, rfl⟩),
    fun s => Or.inl (Or.inr ⟨_, halfLineMk_zero_apply, rfl⟩),
    fun c => Or.inr (Or.inl ⟨_, halfLineMk_zero_apply, rfl⟩),
    fun c => Or.inr (Or.inr ⟨_, halfLineMk_zero_apply, rfl⟩)⟩

/-- A segment of a cylinder is connected to its lower end. -/
theorem cylinder_inCollar_mem (c : (BordismB.cylinder M).carrier) :
    c ∈ connectedComponent ((BordismB.cylinder M).inCollar
      (halfLineMk 0, (cylinderDiffeomorph M c).2)) := by
  have h := mem_connectedComponent_map (f := fun u : Icc (0 : ℝ) 1 =>
      (cylinderDiffeomorph M).symm (u, (cylinderDiffeomorph M c).2))
    ((cylinderDiffeomorph M).symm.continuous.comp (by fun_prop))
    (a := (cylinderDiffeomorph M c).1) (b := 0)
    (PreconnectedSpace.connectedComponent_eq_univ (0 : Icc (0 : ℝ) 1) ▸ mem_univ _)
  rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
  have e : (cylinderDiffeomorph M).symm (0, (cylinderDiffeomorph M c).2) =
      (BordismB.cylinder M).inCollar (halfLineMk 0, (cylinderDiffeomorph M c).2) :=
    (congrArg _ (cylinderDiffeomorph_inCollar_zero (cylinderDiffeomorph M c).2).symm).trans
      (Diffeomorph.symm_apply_apply _ _)
  rwa [e] at h

/-- Every point of the two sides is in the component of a point of the source. -/
theorem sides_mem_source (W : TwoBordism S T) :
    (∀ c, ∃ s, W.inCollar (halfLineMk 0, c) ∈
      connectedComponent (W.sourceCollar (halfLineMk 0, s))) ∧
    ∀ c, ∃ s, W.outCollar (halfLineMk 0, c) ∈
      connectedComponent (W.sourceCollar (halfLineMk 0, s)) := by
  have h0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε =>
    halfLineMk_zero_apply.trans_lt hε
  obtain ⟨ε, hε, hI⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨ε', hε', hO⟩ := W.exists_sourceCollar_outCollar
  refine ⟨fun c => ⟨S.inCollar (halfLineMk 0, (cylinderDiffeomorph M c).2), ?_⟩,
    fun c => ⟨S.outCollar (halfLineMk 0, (cylinderDiffeomorph N c).2), ?_⟩⟩
  · rw [hI _ _ _ (h0 hε) (h0 hε)]
    exact mem_connectedComponent_map (f := fun d => W.inCollar (halfLineMk 0, d))
      (W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (by fun_prop))
      (cylinder_inCollar_mem c)
  · rw [hO _ _ _ (h0 hε') (h0 hε')]
    exact mem_connectedComponent_map (f := fun d => W.outCollar (halfLineMk 0, d))
      (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (by fun_prop))
      (cylinder_inCollar_mem c)

/-- The map `j` of bordisms is a piece map over the maps `μ`, `ν` of the surfaces: continuous,
injective, an orientation preserving local diffeomorphism in the interior, with image meeting
every component, and carrying the source and the target to the components of their images. -/
structure IsPieceMap (x : TwoBordism S T) (z : TwoBordism S' T') (μ : S.carrier → S'.carrier)
    (ν : T.carrier → T'.carrier) (j : x.carrier → z.carrier) : Prop where
  continuous : Continuous j
  injective : Injective j
  interior : ∀ w, ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsInteriorPoint w →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j w ∧
      x.orientation.PreservesAt z.orientation j w
  source : ∀ s, j (x.sourceCollar (halfLineMk 0, s)) ∈
    connectedComponent (z.sourceCollar (halfLineMk 0, μ s))
  target : ∀ t, j (x.targetCollar (halfLineMk 0, t)) ∈
    connectedComponent (z.targetCollar (halfLineMk 0, ν t))
  cover : ∀ v, ∃ w, j w ∈ connectedComponent v

/-- The identity is a piece map. -/
theorem IsPieceMap.refl (x : TwoBordism S T) : IsPieceMap x x id id id where
  continuous := continuous_id
  injective := injective_id
  interior w _ := ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph w,
    Manifold.Orientation.preserves_diffeomorph_refl _ w⟩
  source _ := mem_connectedComponent
  target _ := mem_connectedComponent
  cover v := ⟨v, mem_connectedComponent⟩

/-- Piece maps compose. -/
theorem IsPieceMap.comp {x : TwoBordism S T} {y : TwoBordism S' T'} {z : TwoBordism S'' T''}
    {μ : S.carrier → S'.carrier} {ν : T.carrier → T'.carrier} {j : x.carrier → y.carrier}
    {μ' : S'.carrier → S''.carrier} {ν' : T'.carrier → T''.carrier} {k : y.carrier → z.carrier}
    (h : IsPieceMap x y μ ν j) (h' : IsPieceMap y z μ' ν' k) :
    IsPieceMap x z (μ' ∘ μ) (ν' ∘ ν) (k ∘ j) where
  continuous := h'.continuous.comp h.continuous
  injective := h'.injective.comp h.injective
  interior w hw := matched_comp (h.interior w hw)
    (h'.interior _ (((h.interior w hw).1.isInteriorPoint_iff (by simp)).1 hw))
  source s := mem_connectedComponent_trans (mem_connectedComponent_map h'.continuous (h.source s))
    (h'.source _)
  target t := mem_connectedComponent_trans (mem_connectedComponent_map h'.continuous (h.target t))
    (h'.target _)
  cover v := by
    obtain ⟨u, hu⟩ := h'.cover v
    obtain ⟨w, hw⟩ := h.cover u
    exact ⟨w, mem_connectedComponent_trans (mem_connectedComponent_map h'.continuous hw) hu⟩

end Bordism

section Gluings

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The lower piece of a vertical gluing with a piece made of segments. -/
theorem IsPieceMap.vertical_left {S T U : BordismB M N} {x : TwoBordism S T} {y : TwoBordism T U}
    {z : TwoBordism S U} {j₁ : x.carrier → z.carrier} {j₂ : y.carrier → z.carrier}
    (hz : TwoBordism.IsVerticalGluing x y z j₁ j₂) {ν : T.carrier → U.carrier}
    (hν : ∀ t, y.sourceCollar (halfLineMk 0, t) ∈
      connectedComponent (y.targetCollar (halfLineMk 0, ν t)))
    (hy : ∀ v, ∃ t, y.sourceCollar (halfLineMk 0, t) ∈ connectedComponent v) :
    IsPieceMap x z id ν j₁ := by
  obtain ⟨⟨⟨hc, hc'⟩, ⟨hi, -⟩, ⟨hcov, hmeet⟩, hl, -⟩, ⟨εS, hεS, hS⟩, ⟨εT, hεT, hT⟩, -⟩ := hz
  refine ⟨hc, hi, fun w hw => hl w (notMem_zero_of_interior (faces_mem_boundary x).2.1 hw),
    fun s => ?_, fun t => ?_, fun v => ?_⟩
  · rw [hS _ (halfLineMk_zero_apply.trans_lt hεS)]
    exact mem_connectedComponent
  · rw [(hmeet _ _).2 ⟨t, rfl, rfl⟩, ← hT _ (halfLineMk_zero_apply.trans_lt hεT)]
    exact mem_connectedComponent_map hc' (hν t)
  · rcases hcov.ge (mem_univ v) with ⟨w, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨w, mem_connectedComponent⟩
    · obtain ⟨t, ht⟩ := hy u
      exact ⟨_, (hmeet _ _).2 ⟨t, rfl, rfl⟩ ▸ mem_connectedComponent_map hc' ht⟩

/-- The upper piece of a vertical gluing with a piece made of segments. -/
theorem IsPieceMap.vertical_right {S T U : BordismB M N} {x : TwoBordism S T}
    {y : TwoBordism T U} {z : TwoBordism S U} {j₁ : x.carrier → z.carrier}
    {j₂ : y.carrier → z.carrier} (hz : TwoBordism.IsVerticalGluing x y z j₁ j₂)
    {μ : T.carrier → S.carrier}
    (hμ : ∀ t, x.targetCollar (halfLineMk 0, t) ∈
      connectedComponent (x.sourceCollar (halfLineMk 0, μ t)))
    (hx : ∀ v, ∃ t, x.targetCollar (halfLineMk 0, t) ∈ connectedComponent v) :
    IsPieceMap y z μ id j₂ := by
  obtain ⟨⟨⟨hc, hc'⟩, ⟨-, hi⟩, ⟨hcov, hmeet⟩, -, hl, -⟩, ⟨εS, hεS, hS⟩, ⟨εT, hεT, hT⟩, -⟩ := hz
  refine ⟨hc', hi, fun w hw => hl w (notMem_zero_of_interior (faces_mem_boundary y).1 hw),
    fun t => ?_, fun t => ?_, fun v => ?_⟩
  · rw [← (hmeet _ _).2 ⟨t, rfl, rfl⟩, ← hS _ (halfLineMk_zero_apply.trans_lt hεS)]
    exact mem_connectedComponent_map hc (hμ t)
  · rw [hT _ (halfLineMk_zero_apply.trans_lt hεT)]
    exact mem_connectedComponent
  · rcases hcov.ge (mem_univ v) with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨t, ht⟩ := hx u
      exact ⟨_, ((hmeet _ _).2 ⟨t, rfl, rfl⟩).symm ▸ mem_connectedComponent_map hc ht⟩
    · exact ⟨w, mem_connectedComponent⟩

variable {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {x : TwoBordism S T} {y : TwoBordism S' T'} {z : TwoBordism A B}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {j : x.carrier → z.carrier} {j' : y.carrier → z.carrier}

/-- The left piece of a horizontal gluing, when the side meets every component of the other. -/
theorem IsPieceMap.horizontal_left
    (hz : TwoBordism.IsHorizontalGluing x y z a₁ a₂ b₁ b₂ j j')
    (hy : ∀ v, ∃ c, y.inCollar (halfLineMk 0, c) ∈ connectedComponent v) :
    IsPieceMap x z a₁ b₁ j := by
  obtain ⟨-, -, ⟨⟨hc, hc'⟩, ⟨hi, -⟩, ⟨hcov, hmeet⟩, hl, -⟩, -, -, ⟨εS, hεS, hS⟩,
    εT, hεT, hT⟩ := hz
  refine ⟨hc, hi, fun w hw => hl w (notMem_zero_of_interior (faces_mem_boundary x).2.2.2 hw),
    fun s => ?_, fun t => ?_, fun v => ?_⟩
  · rw [(hS _ (halfLineMk_zero_apply.trans_lt hεS)).1]
    exact mem_connectedComponent
  · rw [(hT _ (halfLineMk_zero_apply.trans_lt hεT)).1]
    exact mem_connectedComponent
  · rcases hcov.ge (mem_univ v) with ⟨w, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨w, mem_connectedComponent⟩
    · obtain ⟨c, hu⟩ := hy u
      exact ⟨_, (hmeet _ _).2 ⟨c, rfl, rfl⟩ ▸ mem_connectedComponent_map hc' hu⟩

/-- The right piece of a horizontal gluing, when the side meets every component of the other. -/
theorem IsPieceMap.horizontal_right
    (hz : TwoBordism.IsHorizontalGluing x y z a₁ a₂ b₁ b₂ j j')
    (hx : ∀ v, ∃ c, x.outCollar (halfLineMk 0, c) ∈ connectedComponent v) :
    IsPieceMap y z a₂ b₂ j' := by
  obtain ⟨-, -, ⟨⟨hc, hc'⟩, ⟨-, hi⟩, ⟨hcov, hmeet⟩, -, hl, -⟩, -, -, ⟨εS, hεS, hS⟩,
    εT, hεT, hT⟩ := hz
  refine ⟨hc', hi, fun w hw => hl w (notMem_zero_of_interior (faces_mem_boundary y).2.2.1 hw),
    fun s => ?_, fun t => ?_, fun v => ?_⟩
  · rw [(hS _ (halfLineMk_zero_apply.trans_lt hεS)).2]
    exact mem_connectedComponent
  · rw [(hT _ (halfLineMk_zero_apply.trans_lt hεT)).2]
    exact mem_connectedComponent
  · rcases hcov.ge (mem_univ v) with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨c, hu⟩ := hx u
      exact ⟨_, ((hmeet _ _).2 ⟨c, rfl, rfl⟩).symm ▸ mem_connectedComponent_map hc hu⟩
    · exact ⟨w, mem_connectedComponent⟩

end Gluings

variable {A B A' B' : Obj} {f g : Hom A B} {f' g' : Hom A' B'}

/-- **Two representatives to which one is transported along piece maps** have one class when
their bordisms have one class and the piece maps lie over maps of the surfaces which agree up to
components, provided signatures determine the classes. -/
theorem mk_eq_mk_of_pieceMap (hdet : WeightsDetermine A' B') {x : TwoHom f g}
    {z z' : TwoHom f' g'} {μ μ' : f.bordism.carrier → f'.bordism.carrier}
    {ν ν' : g.bordism.carrier → g'.bordism.carrier}
    {j : x.bordism.carrier → z.bordism.carrier} {i : x.bounding.carrier → z.bounding.carrier}
    {j' : x.bordism.carrier → z'.bordism.carrier} {i' : x.bounding.carrier → z'.bounding.carrier}
    (h : Transports x z j i) (h' : Transports x z' j' i')
    (hj : IsPieceMap x.bordism z.bordism μ ν j) (hj' : IsPieceMap x.bordism z'.bordism μ' ν' j')
    (hμ : ∀ s, μ' s ∈ connectedComponent (μ s)) (hν : ∀ t, ν' t ∈ connectedComponent (ν t))
    (hclass : (TwoClass.mk z).bordismClass = (TwoClass.mk z').bordismClass) :
    TwoClass.mk z = TwoClass.mk z' := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hin, hout⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hclass
  have h0 : ∀ {X : Type} (p : X), ((halfLineMk 0, p) : EuclideanHalfSpace 1 × X).1.1 0 < ε :=
    fun p => halfLineMk_zero_apply.trans_lt hε
  have hsrc : ∀ s, ∃ b ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary z.bordism.carrier,
      j (x.bordism.sourceCollar (halfLineMk 0, s)) ∈ connectedComponent b ∧
        j' (x.bordism.sourceCollar (halfLineMk 0, s)) ∈ connectedComponent (ψ b) := fun s =>
    ⟨_, (faces_mem_boundary z.bordism).1 (μ s), hj.source s,
      mem_connectedComponent_trans (hj'.source s) (by
        rw [hs _ (h0 (μ s))]
        exact mem_connectedComponent_map (f := fun q => z'.bordism.sourceCollar (halfLineMk 0, q))
          (z'.bordism.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp (by fun_prop))
          (hμ s))⟩
  obtain ⟨χ, hχ, hs', ht', hin', hout', hm⟩ := exists_diffeomorph_matching ψ hψ hs ht hin hout
    hj.continuous hj'.continuous hj.injective hj'.injective hj.interior hj'.interior
    (fun w hw => by
      rw [x.bordism.boundary_eq] at hw
      rcases hw with (⟨⟨t, s⟩, hp, rfl⟩ | ⟨⟨t, s⟩, hp, rfl⟩) |
          ⟨⟨t, c⟩, hp, rfl⟩ | ⟨⟨t, c⟩, hp, rfl⟩ <;>
        obtain rfl : t = halfLineMk 0 :=
          (halfLineMk_coord t).symm.trans (congrArg halfLineMk hp)
      · exact hsrc s
      · exact ⟨_, (faces_mem_boundary z.bordism).2.1 (ν s), hj.target s,
          mem_connectedComponent_trans (hj'.target s) (by
            rw [ht _ (h0 (ν s))]
            exact mem_connectedComponent_map
              (f := fun q => z'.bordism.targetCollar (halfLineMk 0, q))
              (z'.bordism.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
                (by fun_prop)) (hν s))⟩
      · obtain ⟨s, hc⟩ := (sides_mem_source x.bordism).1 c
        obtain ⟨b, hb, hb₁, hb₂⟩ := hsrc s
        exact ⟨b, hb, mem_connectedComponent_trans
          (mem_connectedComponent_map hj.continuous hc) hb₁,
          mem_connectedComponent_trans (mem_connectedComponent_map hj'.continuous hc) hb₂⟩
      · obtain ⟨s, hc⟩ := (sides_mem_source x.bordism).2 c
        obtain ⟨b, hb, hb₁, hb₂⟩ := hsrc s
        exact ⟨b, hb, mem_connectedComponent_trans
          (mem_connectedComponent_map hj.continuous hc) hb₁,
          mem_connectedComponent_trans (mem_connectedComponent_map hj'.continuous hc) hb₂⟩)
    hj.cover hj'.cover
  exact h.mk_eq_mk hdet h' χ hχ hε hs' ht' hin' hout' hm

end BordismPresentation.Signature

end
