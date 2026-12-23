/-
A manifold glued along a piece of the boundary, completed by a collar of the new boundary.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.PieceCollar
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Transitions
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Tube
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Bordism.Unoriented.TwoFaces

/-!
# Completion of a piece gluing by a collar of its boundary

Two compact oriented manifolds `A` and `B` are glued along a common piece `F` of their
boundaries, a manifold with boundary.  Away from the image of `∂F` the glued space is a smooth
manifold: the two manifolds off the piece and the two-sided collar of the interior of the piece.
A smooth structure on the whole space is fixed by an open embedding `G : [0, ∞) × P → X` of a
collar of the new boundary `P` which is smooth for that structure away from `∂F` and covers
`∂F`; the result is a bounding manifold of `P` with collar `G`.

## Main definitions

* `BordismPresentation.Signature.IsPieceCollar oF oA c`: a collar of a piece, a local
  diffeomorphism preserving orientation off the boundary of the piece.
* `BordismPresentation.Signature.Seam`: the glued space.
* `BordismPresentation.Signature.smoothPieces`, `smoothPart`: the three smooth pieces and their
  map to the glued space.

## Main results

* `BordismPresentation.Signature.exists_bounding_of_completion`: the completion.
* `exists_link_inl`, `exists_link_inr`, `exists_link_bicollar`: ways to see that a map into the
  glued space is smooth on the smooth pieces.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B]
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]

/-- A collar of a piece of the boundary, which may itself have a boundary: a continuous injective
map which off the boundary of the piece is an orientation-preserving local diffeomorphism. -/
structure IsPieceCollar (oF : Manifold.Orientation J F)
    (oA : Manifold.Orientation ((𝓡∂ 1).prod J) A) (c : EuclideanHalfSpace 1 × F → A) : Prop where
  continuous : Continuous c
  injective : Injective c
  isLocalDiffeomorphAt : ∀ p : EuclideanHalfSpace 1 × F, p.2 ∉ J.boundary F →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ c p
  preservesAt : ∀ p : EuclideanHalfSpace 1 × F, p.2 ∉ J.boundary F →
    (halfLine.prod oF).PreservesAt oA c p

/-- The piece, as the bottom of its collar. -/
def pieceEnd (c : EuclideanHalfSpace 1 × F → A) (y : F) : A := c (halfLineMk 0, y)

/-- The space glued from `A` and `B` along the piece. -/
abbrev Seam (c₁ : EuclideanHalfSpace 1 × F → A) (c₂ : EuclideanHalfSpace 1 × F → B) : Type :=
  GluedSpace (pieceEnd c₁) (pieceEnd c₂)

variable (J F) in
/-- The piece without its boundary. -/
def innerPiece : TopologicalSpace.Opens F :=
  ⟨(J.boundary F)ᶜ,
    (ModelWithCorners.isClosed_boundary (I := J) (M := F) (n := ∞) (by simp)).isOpen_compl⟩

variable (J) in
/-- The collar of the piece without its boundary. -/
def innerCollar (c : EuclideanHalfSpace 1 × F → A)
    (p : EuclideanHalfSpace 1 × innerPiece J F) : A :=
  c (p.1, p.2.1)

variable (J) in
/-- The two-sided collar of the piece without its boundary. -/
def innerBicollar (c₁ : EuclideanHalfSpace 1 × F → A) (c₂ : EuclideanHalfSpace 1 × F → B)
    (p : ℝ × innerPiece J F) : Seam c₁ c₂ :=
  glueBicollar (pieceEnd c₁) (pieceEnd c₂) c₁ c₂ (p.1, p.2.1)

variable {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A}
  {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B} {oF : Manifold.Orientation J F}
  {c : EuclideanHalfSpace 1 × F → A} {c₁ : EuclideanHalfSpace 1 × F → A}
  {c₂ : EuclideanHalfSpace 1 × F → B}

/-- The piece is closed in the manifold. -/
theorem IsPieceCollar.isClosedEmbedding_pieceEnd [CompactSpace F] [T2Space A]
    (h : IsPieceCollar oF oA c) : IsClosedEmbedding (pieceEnd c) :=
  isClosedEmbedding_of_collar h.continuous h.injective fun _ => rfl

/-- The collar of the piece without its boundary is a local diffeomorphism. -/
theorem IsPieceCollar.isLocalDiffeomorph_innerCollar (h : IsPieceCollar oF oA c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (innerCollar J c) := fun p =>
  (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p.1)
    (Manifold.isLocalDiffeomorph_subtype_val (innerPiece J F) p.2)).comp _ A
    (h.isLocalDiffeomorphAt (p.1, p.2.1) p.2.2)

/-- The collar of the piece without its boundary is injective. -/
theorem IsPieceCollar.injective_innerCollar (h : IsPieceCollar oF oA c) :
    Injective (innerCollar J c) := by
  rintro ⟨t, y⟩ ⟨t', y'⟩ hp
  have h' := h.injective hp
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (Subtype.ext h'.2)

/-- The collar of the piece without its boundary preserves orientation. -/
theorem IsPieceCollar.preserves_innerCollar (h : IsPieceCollar oF oA c) :
    (halfLine.prod (oF.restrictOpens (innerPiece J F))).Preserves oA (innerCollar J c) := by
  intro p
  have hd : MDifferentiableAt J J (Subtype.val : innerPiece J F → F) p.2 :=
    (Manifold.isLocalDiffeomorph_subtype_val (n := (∞ : WithTop ℕ∞)) (innerPiece J F)
      p.2).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) p.1 :=
    mdifferentiableAt_id
  have h1 : (halfLine.prod (oF.restrictOpens (innerPiece J F))).PreservesAt (halfLine.prod oF)
      (Prod.map id Subtype.val) p :=
    Orientation.PreservesAt.prodMap (Orientation.preservesAt_id halfLine p.1)
      (oF.restrictOpens_preserves (innerPiece J F) p.2) hid hd
  exact Orientation.PreservesAt.comp (f := Prod.map id Subtype.val) (g := c)
    (h.preservesAt (p.1, p.2.1) p.2.2) h1
    ((h.isLocalDiffeomorphAt (p.1, p.2.1) p.2.2).mdifferentiableAt (by simp))
    (hid.prodMap' hd)

variable [CompactSpace F] [T2Space A] [T2Space B]

/-- The three smooth pieces: `A` and `B` off the piece and the open collar in `A` of the piece
without its boundary. -/
abbrev smoothPieces (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂) : Type :=
  (offSeam (pieceEnd c₁) h₁.isClosedEmbedding_pieceEnd.isClosed_range ⊕
    offSeam (pieceEnd c₂) h₂.isClosedEmbedding_pieceEnd.isClosed_range) ⊕
    openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap

/-- The map from the smooth pieces to the glued space: the inclusions off the piece, and the open
collar pushed across the piece by one unit of time. -/
def smoothPart (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂) :
    smoothPieces h₁ h₂ → Seam c₁ c₂ :=
  Sum.elim (Sum.elim (fun x => GluedSpace.inl _ _ x.1) (fun z => GluedSpace.inr _ _ z.1))
    (fun w => innerBicollar J c₁ c₂
      (1 - halfLineCoord (Classical.choose w.2).1, (Classical.choose w.2).2))

/-- The orientation of the smooth pieces. -/
def smoothOrientation (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂) :
    Manifold.Orientation ((𝓡∂ 1).prod J) (smoothPieces h₁ h₂) :=
  ((oA.restrictOpens _).sum (oB.restrictOpens _)).sum (oA.restrictOpens _)

variable (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂)
include h₁ h₂

/-- The map on the open collar, through the coordinates of the collar. -/
theorem smoothPart_inr [Nonempty (innerPiece J F)]
    (w : openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap) :
    smoothPart h₁ h₂ (Sum.inr w) =
      innerBicollar J c₁ c₂ (collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1) := by
  have hw := Classical.choose_spec w.2
  have h : collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1 =
      (1 - halfLineCoord (Classical.choose w.2).1, (Classical.choose w.2).2) := by
    conv_lhs => rw [← hw.2]
    exact collarCoord_apply h₁.injective_innerCollar _ _
  rw [h]
  rfl

/-- A point of `A` lies on the inner two-sided collar exactly through the collar. -/
theorem inl_eq_innerBicollar_iff {x : A} {p : ℝ × innerPiece J F} :
    GluedSpace.inl _ _ x = innerBicollar J c₁ c₂ p ↔
      p.1 ≤ 0 ∧ x = innerCollar J c₁ (halfLineMk (-p.1), p.2) :=
  Manifold.inl_eq_glueBicollar_iff h₁.isClosedEmbedding_pieceEnd.injective
    h₂.isClosedEmbedding_pieceEnd.injective h₂.injective (fun _ => rfl)

/-- A point of `B` lies on the inner two-sided collar exactly through the collar. -/
theorem inr_eq_innerBicollar_iff {z : B} {p : ℝ × innerPiece J F} :
    GluedSpace.inr _ _ z = innerBicollar J c₁ c₂ p ↔
      0 ≤ p.1 ∧ z = innerCollar J c₂ (halfLineMk p.1, p.2) :=
  Manifold.inr_eq_glueBicollar_iff h₁.isClosedEmbedding_pieceEnd.injective
    h₂.isClosedEmbedding_pieceEnd.injective h₁.injective (fun _ => rfl) (fun _ => rfl)

/-- The inner two-sided collar is injective. -/
theorem injective_innerBicollar : Injective (innerBicollar J c₁ c₂) := by
  intro p q hpq
  have key : ∀ p q : ℝ × innerPiece J F, p.1 ≤ 0 →
      innerBicollar J c₁ c₂ p = innerBicollar J c₁ c₂ q → p = q := by
    intro p q hp h
    rw [innerBicollar, glueBicollar_of_nonpos hp] at h
    obtain ⟨hq, he⟩ := (inl_eq_innerBicollar_iff h₁ h₂).1 h
    have h' := h₁.injective he
    simp only [Prod.mk.injEq] at h'
    have h0 : -p.1 = -q.1 := by
      have := congrArg halfLineCoord h'.1
      rwa [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg (by linarith)]
        at this
    exact Prod.ext (by linarith) (Subtype.ext h'.2)
  rcases le_total p.1 0 with hp | hp
  · exact key p q hp hpq
  rcases le_total q.1 0 with hq | hq
  · exact (key q p hq hpq.symm).symm
  rw [innerBicollar, glueBicollar_of_nonneg (a := pieceEnd c₁) (b := pieceEnd c₂)
    (fun _ => rfl) (fun _ => rfl) hp] at hpq
  obtain ⟨-, he⟩ := (inr_eq_innerBicollar_iff h₁ h₂).1 hpq
  have h' := h₂.injective he
  simp only [Prod.mk.injEq] at h'
  have h0 := congrArg halfLineCoord h'.1
  rw [halfLineCoord_mk_of_nonneg hp, halfLineCoord_mk_of_nonneg hq] at h0
  exact Prod.ext h0 (Subtype.ext h'.2)

/-- The inner two-sided collar is an open embedding. -/
theorem isOpenEmbedding_innerBicollar : IsOpenEmbedding (innerBicollar J c₁ c₂) := by
  have hc : Continuous (glueBicollar (pieceEnd c₁) (pieceEnd c₂) c₁ c₂) := by
    rw [glueBicollar_eq_bicollar]
    refine GluedSpace.continuous_bicollar (fun y => ?_) (fun y => ?_)
      (h₁.continuous.comp ?_) (h₂.continuous.comp ?_)
    · rw [NNReal.coe_zero]; rfl
    · rw [NNReal.coe_zero]; rfl
    · exact (continuous_halfLineMk.comp (NNReal.continuous_coe.comp continuous_fst)).prodMk
        continuous_snd
    · exact (continuous_halfLineMk.comp (NNReal.continuous_coe.comp continuous_fst)).prodMk
        continuous_snd
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (injective_innerBicollar h₁ h₂) ?_
  intro U hU
  rw [GluedSpace.isOpen_iff]
  constructor
  · have he : GluedSpace.inl _ _ ⁻¹' (innerBicollar J c₁ c₂ '' U) = innerCollar J c₁ ''
        ((fun q : EuclideanHalfSpace 1 × innerPiece J F => (-halfLineCoord q.1, q.2)) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨s, y⟩, hq, hx⟩
        obtain ⟨hs, rfl⟩ := (inl_eq_innerBicollar_iff h₁ h₂).1 hx.symm
        exact ⟨(halfLineMk (-s), y), by simpa [max_eq_left (neg_nonneg.2 hs)] using hq, rfl⟩
      · rintro ⟨⟨t, y⟩, hq, rfl⟩
        refine ⟨(-halfLineCoord t, y), hq, ((inl_eq_innerBicollar_iff h₁ h₂).2 ⟨?_, ?_⟩).symm⟩
        · simp [halfLineCoord_nonneg]
        · simp
    rw [he]
    exact h₁.isLocalDiffeomorph_innerCollar.isOpenMap _ (hU.preimage
      ((continuous_halfLineCoord.comp continuous_fst).neg.prodMk continuous_snd))
  · have he : GluedSpace.inr _ _ ⁻¹' (innerBicollar J c₁ c₂ '' U) = innerCollar J c₂ ''
        ((fun q : EuclideanHalfSpace 1 × innerPiece J F => (halfLineCoord q.1, q.2)) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨s, y⟩, hq, hx⟩
        obtain ⟨hs, rfl⟩ := (inr_eq_innerBicollar_iff h₁ h₂).1 hx.symm
        exact ⟨(halfLineMk s, y), by simpa [max_eq_left (show (0 : ℝ) ≤ s from hs)] using hq, rfl⟩
      · rintro ⟨⟨t, y⟩, hq, rfl⟩
        refine ⟨(halfLineCoord t, y), hq, ((inr_eq_innerBicollar_iff h₁ h₂).2 ⟨?_, ?_⟩).symm⟩
        · simp [halfLineCoord_nonneg]
        · simp
    rw [he]
    exact h₂.isLocalDiffeomorph_innerCollar.isOpenMap _ (hU.preimage
      ((continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd))

/-- The map from the smooth pieces to the glued space is a local homeomorphism. -/
theorem isLocalHomeomorph_smoothPart : IsLocalHomeomorph (smoothPart h₁ h₂) := by
  refine isLocalHomeomorph_sumElim (isLocalHomeomorph_sumElim ?_ ?_) ?_
  · exact (GluedSpace.isOpenEmbedding_inl_compl h₁.isClosedEmbedding_pieceEnd
      h₂.isClosedEmbedding_pieceEnd).isLocalHomeomorph
  · exact (GluedSpace.isOpenEmbedding_inr_compl h₁.isClosedEmbedding_pieceEnd
      h₂.isClosedEmbedding_pieceEnd).isLocalHomeomorph
  · intro w
    have : Nonempty (innerPiece J F) := ⟨(Classical.choose w.2).2⟩
    have hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞
        (fun w : openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap =>
          collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1) := by
      intro w'
      obtain ⟨p, hp, hpw⟩ := w'.2
      have h := isLocalDiffeomorphAt_collarCoord h₁.isLocalDiffeomorph_innerCollar
        h₁.injective_innerCollar (φ := fun t => 1 - t)
        (ψ := fun t => 1 - t) (by fun_prop) (by fun_prop) (fun t => by ring) (fun t => by ring) hp
      rw [hpw] at h
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F)
        (Manifold.isLocalDiffeomorph_subtype_val _ w') h
    have hcomp := (isOpenEmbedding_innerBicollar h₁ h₂).isLocalHomeomorph.comp
      hκ.isLocalHomeomorph
    exact (funext fun w' => smoothPart_inr h₁ h₂ w' : _ = innerBicollar J c₁ c₂ ∘ _) ▸ hcomp w

/-- A map into the glued space which near `p` is an oriented local diffeomorphism into `A` off
the piece is smooth on the smooth pieces. -/
theorem exists_link_inl {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') M] [IsManifold ((𝓡∂ 1).prod J) ∞ M]
    {oM : Manifold.Orientation ((𝓡∂ 1).prod J) M} {G : M → Seam c₁ c₂} {g : M → A} {p : M}
    (hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hgo : oM.PreservesAt oA g p) (hp : g p ∉ range (pieceEnd c₁))
    (hG : ∀ᶠ z in 𝓝 p, G z = GluedSpace.inl _ _ (g z)) :
    ∃ φ : M → smoothPieces h₁ h₂, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ p ∧
      oM.PreservesAt (smoothOrientation h₁ h₂) φ p ∧
      ∀ᶠ z in 𝓝 p, G z = smoothPart h₁ h₂ (φ z) := by
  set U := offSeam (pieceEnd c₁) h₁.isClosedEmbedding_pieceEnd.isClosed_range
  set w : U := ⟨g p, hp⟩
  have hv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (Subtype.val : U → A) w :=
    Manifold.isLocalDiffeomorph_subtype_val U w
  have hi : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ hv.localInverse (g p) :=
    hv.localInverse_isLocalDiffeomorphAt
  have hio : oA.PreservesAt (oA.restrictOpens U) hv.localInverse (g p) :=
    preservesAt_localInverse hv (oA.restrictOpens_preserves U w)
  refine ⟨Sum.inl ∘ Sum.inl ∘ (hv.localInverse ∘ g),
    isLocalDiffeomorphAt_inl_comp_iff.2 (isLocalDiffeomorphAt_inl_comp_iff.2 (hg.comp _ U hi)),
    (Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
      ((Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
        (hio.comp hgo (hi.contMDiffAt.mdifferentiableAt (by simp))
          (hg.contMDiffAt.mdifferentiableAt (by simp)))), ?_⟩
  filter_upwards [hG, hg.contMDiffAt.continuousAt.eventually
    (hv.localInverse_eventuallyEq_right)] with z hz hz'
  show G z = GluedSpace.inl _ _ (hv.localInverse (g z)).1
  rw [hz]
  exact congrArg _ hz'.symm

/-- A map into the glued space which near `p` is an oriented local diffeomorphism into `B` off
the piece is smooth on the smooth pieces. -/
theorem exists_link_inr {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') M] [IsManifold ((𝓡∂ 1).prod J) ∞ M]
    {oM : Manifold.Orientation ((𝓡∂ 1).prod J) M} {G : M → Seam c₁ c₂} {g : M → B} {p : M}
    (hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hgo : oM.PreservesAt oB g p) (hp : g p ∉ range (pieceEnd c₂))
    (hG : ∀ᶠ z in 𝓝 p, G z = GluedSpace.inr _ _ (g z)) :
    ∃ φ : M → smoothPieces h₁ h₂, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ p ∧
      oM.PreservesAt (smoothOrientation h₁ h₂) φ p ∧
      ∀ᶠ z in 𝓝 p, G z = smoothPart h₁ h₂ (φ z) := by
  set U := offSeam (pieceEnd c₂) h₂.isClosedEmbedding_pieceEnd.isClosed_range
  set w : U := ⟨g p, hp⟩
  have hv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (Subtype.val : U → B) w :=
    Manifold.isLocalDiffeomorph_subtype_val U w
  have hi : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ hv.localInverse (g p) :=
    hv.localInverse_isLocalDiffeomorphAt
  have hio : oB.PreservesAt (oB.restrictOpens U) hv.localInverse (g p) :=
    preservesAt_localInverse hv (oB.restrictOpens_preserves U w)
  refine ⟨Sum.inl ∘ Sum.inr ∘ (hv.localInverse ∘ g),
    isLocalDiffeomorphAt_inl_comp_iff.2 (isLocalDiffeomorphAt_inr_comp_iff.2 (hg.comp _ U hi)),
    (Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
      ((Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2
        (hio.comp hgo (hi.contMDiffAt.mdifferentiableAt (by simp))
          (hg.contMDiffAt.mdifferentiableAt (by simp)))), ?_⟩
  filter_upwards [hG, hg.contMDiffAt.continuousAt.eventually
    (hv.localInverse_eventuallyEq_right)] with z hz hz'
  show G z = GluedSpace.inr _ _ (hv.localInverse (g z)).1
  rw [hz]
  exact congrArg _ hz'.symm

/-- The coordinates of the three smooth pieces in the tube over the piece without its
boundary. -/
def smoothCoord [Nonempty (innerPiece J F)] : smoothPieces h₁ h₂ → ℝ × innerPiece J F :=
  Sum.elim (Sum.elim (fun u => collarCoord (innerCollar J c₁) (fun t => -t) u.1)
    (fun v => collarCoord (innerCollar J c₂) (fun t => t) v.1))
    (fun w => collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1)

omit [CompactSpace F] [T2Space A] [T2Space B] in
/-- With the line oriented as in `exists_lineOrientation`, the three coordinates of the tube
preserve the orientations of the collars. -/
theorem preservesAt_innerCoord [Nonempty (innerPiece J F)]
    {oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    (hpos : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → 0 < u →
      halfLine.PreservesAt oR (φ ∘ halfLineCoord) (halfLineMk t))
    (hneg : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → u < 0 →
      halfLine.PreservesAt (-oR) (φ ∘ halfLineCoord) (halfLineMk t))
    {p : EuclideanHalfSpace 1 × innerPiece J F} (hp : 0 < halfLineCoord p.1) :
    (∀ a : ℝ, oA.PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F)))
      (collarCoord (innerCollar J c₁) (fun t => a - t)) (innerCollar J c₁ p)) ∧
    oB.PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F)))
      (collarCoord (innerCollar J c₂) (fun t => t)) (innerCollar J c₂ p) := by
  constructor
  · intro a
    have h : (-oA).PreservesAt ((-oR).prod (oF.restrictOpens (innerPiece J F)))
        (collarCoord (innerCollar J c₁) (fun t => a - t)) (innerCollar J c₁ p) := by
      refine preservesAt_collarCoord_of_halfLine h₁.isLocalDiffeomorph_innerCollar
        h₁.injective_innerCollar (φ := fun t => a - t) (ψ := fun t => a - t) (by fun_prop)
        (by fun_prop) (fun t => by ring) (fun t => by ring) hp ?_
        (h₁.preserves_innerCollar p)
      have := hneg (fun t => a - t) (-1) (halfLineCoord p.1) hp
        (by simpa using (hasDerivAt_id (halfLineCoord p.1)).const_sub a) (by norm_num)
      rwa [halfLineMk_coord] at this
    rw [Orientation.neg_prod] at h
    have h' := h.neg_neg
    rwa [Orientation.neg_neg, Orientation.neg_neg] at h'
  · refine preservesAt_collarCoord_of_halfLine h₂.isLocalDiffeomorph_innerCollar
      h₂.injective_innerCollar (φ := fun t => t) (ψ := fun t => t) (by fun_prop)
      (by fun_prop) (fun t => rfl) (fun t => rfl) hp ?_ (h₂.preserves_innerCollar p)
    have := hpos (fun t => t) 1 (halfLineCoord p.1) hp
      (hasDerivAt_id (halfLineCoord p.1)) one_pos
    rwa [halfLineMk_coord] at this

/-- Where the smooth pieces map into the inner two-sided collar, the coordinate is an oriented
local diffeomorphism and the map is the collar after the coordinate. -/
theorem isLocalDiffeomorphAt_smoothCoord [Nonempty (innerPiece J F)]
    {oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    (hpos : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → 0 < u →
      halfLine.PreservesAt oR (φ ∘ halfLineCoord) (halfLineMk t))
    (hneg : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → u < 0 →
      halfLine.PreservesAt (-oR) (φ ∘ halfLineCoord) (halfLineMk t))
    {x : smoothPieces h₁ h₂} (hx : smoothPart h₁ h₂ x ∈ range (innerBicollar J c₁ c₂)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞ (smoothCoord h₁ h₂) x ∧
      (smoothOrientation h₁ h₂).PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F)))
        (smoothCoord h₁ h₂) x ∧
      ∀ᶠ z in 𝓝 x, smoothPart h₁ h₂ z = innerBicollar J c₁ c₂ (smoothCoord h₁ h₂ z) := by
  rcases x with (u | v) | w
  · obtain ⟨⟨s, y⟩, hs⟩ := hx
    have hs' : GluedSpace.inl _ _ u.1 = innerBicollar J c₁ c₂ (s, y) := hs.symm
    obtain ⟨hs0, hu⟩ := (inl_eq_innerBicollar_iff h₁ h₂).1 hs'
    have hpos' : 0 < halfLineCoord
        ((halfLineMk (-s), y) : EuclideanHalfSpace 1 × innerPiece J F).1 := by
      rcases hs0.eq_or_lt with h | h
      · simp only at h
        subst h
        exact absurd ⟨y.1, by rw [hu, neg_zero]; rfl⟩ u.2
      · simp only at h
        simp [h]
    have h := isLocalDiffeomorphAt_collarCoord h₁.isLocalDiffeomorph_innerCollar
      h₁.injective_innerCollar (φ := fun t => -t) (ψ := fun t => -t) (by fun_prop) (by fun_prop)
      (fun t => by ring) (fun t => by ring) hpos'
    have ho := (preservesAt_innerCoord h₁ h₂ hpos hneg hpos').1 0
    rw [← hu] at h ho
    simp only [zero_sub] at ho
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
      (offSeam (pieceEnd c₁) h₁.isClosedEmbedding_pieceEnd.isClosed_range) u
    refine ⟨isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inl_iff.1
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F) hv h)),
      (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (ho.comp
          (oA.restrictOpens_preserves _ u) (h.mdifferentiableAt (by simp))
          (hv.mdifferentiableAt (by simp)))), ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map, ← IsOpenEmbedding.inl.map_nhds_eq,
      eventually_map]
    have hopen : ∀ᶠ u' : offSeam (pieceEnd c₁) h₁.isClosedEmbedding_pieceEnd.isClosed_range
        in 𝓝 u, u'.1 ∈ range (innerCollar J c₁) :=
      continuous_subtype_val.continuousAt.eventually
        (h₁.isLocalDiffeomorph_innerCollar.isOpen_range.mem_nhds ⟨_, hu.symm⟩)
    filter_upwards [hopen] with u' hu'
    obtain ⟨p', hp'⟩ := hu'
    show GluedSpace.inl _ _ u'.1 =
      innerBicollar J c₁ c₂ (collarCoord (innerCollar J c₁) (fun t => -t) u'.1)
    rw [← hp', collarCoord_apply h₁.injective_innerCollar,
      inl_eq_innerBicollar_iff h₁ h₂]
    simp [halfLineCoord_nonneg]
  · obtain ⟨⟨s, y⟩, hs⟩ := hx
    have hs' : GluedSpace.inr _ _ v.1 = innerBicollar J c₁ c₂ (s, y) := hs.symm
    obtain ⟨hs0, hu⟩ := (inr_eq_innerBicollar_iff h₁ h₂).1 hs'
    have hpos' : 0 < halfLineCoord
        ((halfLineMk s, y) : EuclideanHalfSpace 1 × innerPiece J F).1 := by
      rcases hs0.eq_or_lt with h | h
      · simp only at h
        subst h
        exact absurd ⟨y.1, hu.symm⟩ v.2
      · simp only at h
        simp [h]
    have h := isLocalDiffeomorphAt_collarCoord h₂.isLocalDiffeomorph_innerCollar
      h₂.injective_innerCollar (φ := fun t => t) (ψ := fun t => t) (by fun_prop) (by fun_prop)
      (fun t => rfl) (fun t => rfl) hpos'
    have ho := (preservesAt_innerCoord h₁ h₂ hpos hneg hpos').2
    rw [← hu] at h ho
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
      (offSeam (pieceEnd c₂) h₂.isClosedEmbedding_pieceEnd.isClosed_range) v
    refine ⟨isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inr_iff.1
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F) hv h)),
      (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (ho.comp
          (oB.restrictOpens_preserves _ v) (h.mdifferentiableAt (by simp))
          (hv.mdifferentiableAt (by simp)))), ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map, ← IsOpenEmbedding.inr.map_nhds_eq,
      eventually_map]
    have hopen : ∀ᶠ v' : offSeam (pieceEnd c₂) h₂.isClosedEmbedding_pieceEnd.isClosed_range
        in 𝓝 v, v'.1 ∈ range (innerCollar J c₂) :=
      continuous_subtype_val.continuousAt.eventually
        (h₂.isLocalDiffeomorph_innerCollar.isOpen_range.mem_nhds ⟨_, hu.symm⟩)
    filter_upwards [hopen] with v' hv'
    obtain ⟨p', hp'⟩ := hv'
    show GluedSpace.inr _ _ v'.1 =
      innerBicollar J c₁ c₂ (collarCoord (innerCollar J c₂) (fun t => t) v'.1)
    rw [← hp', collarCoord_apply h₂.injective_innerCollar,
      inr_eq_innerBicollar_iff h₁ h₂]
    simp [halfLineCoord_nonneg]
  · obtain ⟨p₀, hp₀, hw⟩ := w.2
    have h := isLocalDiffeomorphAt_collarCoord h₁.isLocalDiffeomorph_innerCollar
      h₁.injective_innerCollar (φ := fun t => 1 - t) (ψ := fun t => 1 - t) (by fun_prop)
      (by fun_prop) (fun t => by ring) (fun t => by ring) hp₀
    have ho := (preservesAt_innerCoord h₁ h₂ hpos hneg hp₀).1 1
    rw [hw] at h ho
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
      (openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap) w
    refine ⟨isLocalDiffeomorphAt_comp_inr_iff.1
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F) hv h),
      (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (ho.comp
          (oA.restrictOpens_preserves _ w) (h.mdifferentiableAt (by simp))
          (hv.mdifferentiableAt (by simp))), ?_⟩
    rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
    exact Eventually.of_forall fun w' => smoothPart_inr h₁ h₂ w'

/-- The smooth pieces have oriented transitions. -/
theorem hasOrientedTransitions_smoothPart :
    HasOrientedTransitions (smoothOrientation h₁ h₂) (smoothPart h₁ h₂) := by
  obtain ⟨oR, hpos, hneg⟩ := exists_lineOrientation
  intro x y hxy
  by_cases hx : smoothPart h₁ h₂ x ∈ range (innerBicollar J c₁ c₂)
  · obtain ⟨⟨s, y₀⟩, -⟩ := id hx
    have : Nonempty (innerPiece J F) := ⟨y₀⟩
    have hy : smoothPart h₁ h₂ y ∈ range (innerBicollar J c₁ c₂) := hxy ▸ hx
    obtain ⟨hGx, hox, hqx⟩ := isLocalDiffeomorphAt_smoothCoord h₁ h₂ hpos hneg hx
    obtain ⟨hGy, hoy, hqy⟩ := isLocalDiffeomorphAt_smoothCoord h₁ h₂ hpos hneg hy
    exact exists_transition_of_coord hGx hox hGy hoy
      (injective_innerBicollar h₁ h₂ (by rw [← hqx.self_of_nhds, ← hqy.self_of_nhds, hxy]))
      hqx hqy
  · have hy : smoothPart h₁ h₂ y ∉ range (innerBicollar J c₁ c₂) := hxy ▸ hx
    refine ⟨id, contMDiffAt_id, Orientation.preservesAt_id _ _, ?_,
      Eventually.of_forall fun _ => rfl⟩
    have ha := h₁.isClosedEmbedding_pieceEnd.injective
    have hb := h₂.isClosedEmbedding_pieceEnd.injective
    rcases x with (u | v) | w
    · rcases y with (u' | v') | w'
      · have h : u.1 = u'.1 := GluedSpace.inl_injective ha hb hxy
        rw [id, Subtype.ext h]
      · obtain ⟨y, hy', -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 hxy
        exact absurd ⟨y, hy'.symm⟩ u.2
      · exact absurd ⟨_, rfl⟩ hy
    · rcases y with (u' | v') | w'
      · obtain ⟨y, hy', -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 hxy.symm
        exact absurd ⟨y, hy'.symm⟩ u'.2
      · have h : v.1 = v'.1 := GluedSpace.inr_injective ha hb hxy
        rw [id, Subtype.ext h]
      · exact absurd ⟨_, rfl⟩ hy
    · exact absurd ⟨_, rfl⟩ hx

/-- Every point of the glued space off the image of the boundary of the piece is a value of the
smooth pieces. -/
theorem mem_range_smoothPart {x : Seam c₁ c₂}
    (hx : ∀ y ∈ J.boundary F, x ≠ GluedSpace.inl _ _ (pieceEnd c₁ y)) :
    x ∈ range (smoothPart h₁ h₂) := by
  have key : ∀ y : innerPiece J F, GluedSpace.inl _ _ (pieceEnd c₁ y.1) ∈
      range (smoothPart h₁ h₂) := by
    intro y
    have h0 : 0 < halfLineCoord
        ((halfLineMk 1, y) : EuclideanHalfSpace 1 × innerPiece J F).1 := by simp
    have : Nonempty (innerPiece J F) := ⟨y⟩
    refine ⟨Sum.inr ⟨innerCollar J c₁ (halfLineMk 1, y), mem_image_of_mem _ h0⟩, ?_⟩
    rw [smoothPart_inr h₁ h₂, collarCoord_apply h₁.injective_innerCollar, eq_comm,
      inl_eq_innerBicollar_iff h₁ h₂]
    simp [pieceEnd, innerCollar]
  rcases GluedSpace.exists_inl_or_inr x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a ∈ range (pieceEnd c₁)
    · obtain ⟨y, rfl⟩ := ha
      exact key ⟨y, fun hy => hx y hy rfl⟩
    · exact ⟨Sum.inl (Sum.inl ⟨a, ha⟩), rfl⟩
  · by_cases hb : b ∈ range (pieceEnd c₂)
    · obtain ⟨y, rfl⟩ := hb
      have h := GluedSpace.inl_seam (a := pieceEnd c₁) (b := pieceEnd c₂) y
      rw [← h]
      exact key ⟨y, fun hy => hx y hy h.symm⟩
    · exact ⟨Sum.inl (Sum.inr ⟨b, hb⟩), rfl⟩

/-- A map into the glued space which near `p` is an oriented local diffeomorphism into the inner
tube, at time less than one, is smooth on the smooth pieces. -/
theorem exists_link_bicollar {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') M] [IsManifold ((𝓡∂ 1).prod J) ∞ M]
    {oM : Manifold.Orientation ((𝓡∂ 1).prod J) M} {oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    (hpos : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → 0 < u →
      halfLine.PreservesAt oR (φ ∘ halfLineCoord) (halfLineMk t))
    (hneg : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → u < 0 →
      halfLine.PreservesAt (-oR) (φ ∘ halfLineCoord) (halfLineMk t))
    {G : M → Seam c₁ c₂} {g : M → ℝ × innerPiece J F} {p : M}
    (hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞ g p)
    (hgo : oM.PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F))) g p) (hp : (g p).1 < 1)
    (hG : ∀ᶠ z in 𝓝 p, G z = innerBicollar J c₁ c₂ (g z)) :
    ∃ φ : M → smoothPieces h₁ h₂, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ p ∧
      oM.PreservesAt (smoothOrientation h₁ h₂) φ p ∧
      ∀ᶠ z in 𝓝 p, G z = smoothPart h₁ h₂ (φ z) := by
  have : Nonempty (innerPiece J F) := ⟨(g p).2⟩
  have h0 : 0 < halfLineCoord
      ((halfLineMk (1 - (g p).1), (g p).2) : EuclideanHalfSpace 1 × innerPiece J F).1 := by
    simp [hp]
  set w : openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap :=
    ⟨innerCollar J c₁ (halfLineMk (1 - (g p).1), (g p).2), mem_image_of_mem _ h0⟩
  have hmem : smoothPart h₁ h₂ (Sum.inr w) ∈ range (innerBicollar J c₁ c₂) := ⟨_, rfl⟩
  obtain ⟨hκ, hκo, hκq⟩ := isLocalDiffeomorphAt_smoothCoord h₁ h₂ hpos hneg hmem
  have hval : smoothCoord h₁ h₂ (Sum.inr w) = g p := by
    show collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1 = g p
    rw [collarCoord_apply h₁.injective_innerCollar]
    simp [max_eq_left (sub_nonneg.2 hp.le)]
  have hi : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) ((𝓡∂ 1).prod J) ∞ hκ.localInverse (g p) :=
    hval ▸ hκ.localInverse_isLocalDiffeomorphAt
  have hio : (oR.prod (oF.restrictOpens (innerPiece J F))).PreservesAt
      (smoothOrientation h₁ h₂) hκ.localInverse (g p) :=
    hval ▸ preservesAt_localInverse hκ hκo
  refine ⟨hκ.localInverse ∘ g, hg.comp _ _ hi,
    hio.comp hgo (hi.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)), ?_⟩
  have hv : hκ.localInverse (g p) = Sum.inr w :=
    hval ▸ hκ.localInverse_left_inv hκ.localInverse_mem_target
  have hc : Tendsto (hκ.localInverse ∘ g) (𝓝 p) (𝓝 (Sum.inr w)) := by
    have := ((hg.comp _ _ hi).contMDiffAt).continuousAt
    rwa [ContinuousAt, comp_apply, hv] at this
  have h2 : ∀ᶠ z in 𝓝 p, smoothCoord h₁ h₂ (hκ.localInverse (g z)) = g z := by
    have h3 : ∀ᶠ v in 𝓝 (g p), smoothCoord h₁ h₂ (hκ.localInverse v) = v :=
      hval ▸ hκ.localInverse_eventuallyEq_right
    exact hg.contMDiffAt.continuousAt.eventually h3
  filter_upwards [hG, hc.eventually hκq, h2] with z hz hz' hz''
  simp only [comp_apply] at hz' ⊢
  rw [hz, hz', hz'']

/-- **Completion.**  Let `A` and `B` be glued along the piece `F`, and let `G` be an open
embedding of a collar of a closed manifold `P` into the glued space, smooth for the smooth pieces
where it meets them, covering the image of the boundary of the piece and, at time `0`, the
boundary of `A` and of `B` off the piece.  Then the glued space is a bounding manifold of `P`
with collar `G`, and a piece gluing of `A` and `B`. -/
theorem exists_bounding_of_completion [CompactSpace A] [CompactSpace B]
    {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    [BoundarylessManifold J P] {oP : Manifold.Orientation J P}
    {G : EuclideanHalfSpace 1 × P → Seam c₁ c₂} (hG : IsOpenEmbedding G)
    (hlink : ∀ p, G p ∈ range (smoothPart h₁ h₂) → ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ p ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ p ∧
      ∀ᶠ z in 𝓝 p, G z = smoothPart h₁ h₂ (φ z))
    (hedge : ∀ y ∈ J.boundary F, GluedSpace.inl _ _ (pieceEnd c₁ y) ∈ range G)
    (hA : ∀ a ∈ ((𝓡∂ 1).prod J).boundary A, a ∉ range (pieceEnd c₁) →
      GluedSpace.inl _ _ a ∈ G '' {p | p.1.1 0 = 0})
    (hB : ∀ b ∈ ((𝓡∂ 1).prod J).boundary B, b ∉ range (pieceEnd c₂) →
      GluedSpace.inr _ _ b ∈ G '' {p | p.1.1 0 = 0}) :
    ∃ (W : BordismB.Bounding J P oP) (e : Seam c₁ c₂ ≃ₜ W.carrier),
      BordismB.IsPieceGluing ((𝓡∂ 1).prod J) J c₁ c₂ oA oB W.orientation
        (e ∘ GluedSpace.inl _ _) (e ∘ GluedSpace.inr _ _) ∧
      ∀ p, W.collar p = e (G p) := by
  have ha := h₁.isClosedEmbedding_pieceEnd
  have hb := h₂.isClosedEmbedding_pieceEnd
  have htr := (hasOrientedTransitions_smoothPart h₁ h₂).sumElim hG.injective hlink
  have hloc : IsLocalHomeomorph (Sum.elim (smoothPart h₁ h₂) G) :=
    isLocalHomeomorph_sumElim (isLocalHomeomorph_smoothPart h₁ h₂) hG.isLocalHomeomorph
  have hsurj : Surjective (Sum.elim (smoothPart h₁ h₂) G) := by
    intro x
    by_cases hx : x ∈ range (smoothPart h₁ h₂)
    · obtain ⟨p, rfl⟩ := hx
      exact ⟨Sum.inl p, rfl⟩
    · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ J.boundary F, x = GluedSpace.inl _ _ (pieceEnd c₁ y) := by
        by_contra hne
        push Not at hne
        exact hx (mem_range_smoothPart h₁ h₂ hne)
      obtain ⟨p, hp⟩ := hedge y hy
      exact ⟨Sum.inr p, hp⟩
  obtain ⟨cs, hX, oX, hd, ho⟩ := htr.exists_manifold hloc hsurj
  have : T2Space (Seam c₁ c₂) := GluedSpace.t2Space ha hb
  have hGd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ G := fun p =>
    isLocalDiffeomorphAt_comp_inr_iff.2 (hd (Sum.inr p))
  have hGo : (halfLine.prod oP).Reverses oX G := by
    intro p
    exact ((Orientation.preservesAt_comp_inr_iff _ _ _ _ _).2 (ho (Sum.inr p))).of_neg_left
  have hzero : ∀ p : EuclideanHalfSpace 1 × P,
      p ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × P) ↔ p.1.1 0 = 0 := by
    intro p
    rw [mem_boundary_halfLine_prod_iff, ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  have hbd : ((𝓡∂ 1).prod J).boundary (Seam c₁ c₂) = G '' {p | p.1.1 0 = 0} := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨z, rfl⟩ := hsurj x
      have hz : z ∈ ((𝓡∂ 1).prod J).boundary _ := by
        rw [← hd.preimage_boundary (by simp)]
        exact hx
      rw [ModelWithCorners.boundary_disjointUnion] at hz
      rcases hz with ⟨z, hz, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [ModelWithCorners.boundary_disjointUnion] at hz
        rcases hz with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [ModelWithCorners.boundary_disjointUnion] at hz
          rcases hz with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
          · refine hA u.1 ?_ u.2
            rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
              _).preimage_boundary (by simp)] at hu
            exact hu
          · refine hB v.1 ?_ v.2
            rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
              _).preimage_boundary (by simp)] at hv
            exact hv
        · obtain ⟨p₀, hp₀, hw'⟩ := w.2
          rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
            _).preimage_boundary (by simp), mem_preimage, ← hw', ← mem_preimage,
            h₁.isLocalDiffeomorph_innerCollar.preimage_boundary (by simp),
            mem_boundary_halfLine_prod_iff] at hw
          rcases hw with hw | hw
          · exact absurd hp₀ (by simp [halfLineCoord, hw])
          · refine absurd ?_ p₀.2.2
            rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := J) (n := ∞)
              (innerPiece J F)).preimage_boundary (by simp)] at hw
            exact hw
      · exact ⟨p, (hzero p).1 hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h : p ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × P) := (hzero p).2 hp
      rw [← hGd.preimage_boundary (by simp)] at h
      exact h
  refine ⟨{ carrier := Seam c₁ c₂
            orientation := oX
            collar := G
            isLocalDiffeomorph_collar := hGd
            injective_collar := hG.injective
            reverses_collar := hGo
            boundary_eq := hbd }, Homeomorph.refl _, ?_, fun p => rfl⟩
  have hend : ∀ (c : EuclideanHalfSpace 1 × F → A) (a : A),
      a ∈ c '' {p | p.1.1 0 = 0} ↔ a ∈ range (pieceEnd c) := fun c a =>
    (mem_image_halfLine_zero_iff c a).trans ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  have hend' : ∀ (c : EuclideanHalfSpace 1 × F → B) (b : B),
      b ∈ c '' {p | p.1.1 0 = 0} ↔ b ∈ range (pieceEnd c) := fun c a =>
    (mem_image_halfLine_zero_iff c a).trans ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  refine ⟨⟨GluedSpace.continuous_inl, GluedSpace.continuous_inr⟩,
    ⟨GluedSpace.inl_injective ha.injective hb.injective,
      GluedSpace.inr_injective ha.injective hb.injective⟩, ⟨?_, fun a b => ?_⟩, ?_, ?_, ?_,
    BordismB.isCollarOfPiece_of_isLocalDiffeomorphAt ha h₁.injective h₁.isLocalDiffeomorphAt,
    BordismB.isCollarOfPiece_of_isLocalDiffeomorphAt hb h₂.injective h₂.isLocalDiffeomorphAt⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · exact GluedSpace.inl_eq_inr_iff ha.injective hb.injective
  · intro a ha'
    rw [hend] at ha'
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
      (offSeam (pieceEnd c₁) ha.isClosed_range) ⟨a, ha'⟩
    have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (GluedSpace.inl _ _ ∘ Subtype.val)
        (⟨a, ha'⟩ : offSeam (pieceEnd c₁) ha.isClosed_range) :=
      isLocalDiffeomorphAt_comp_inl_iff.2 (isLocalDiffeomorphAt_comp_inl_iff.2
        (isLocalDiffeomorphAt_comp_inl_iff.2 (hd (Sum.inl (Sum.inl (Sum.inl ⟨a, ha'⟩))))))
    have h3 := isLocalDiffeomorphAt_of_comp_right hv h2
    refine ⟨h3, Orientation.PreservesAt.of_comp_right
      (oA.restrictOpens_preserves _ ⟨a, ha'⟩) ?_ (h3.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))⟩
    exact (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2
      ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2
        ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2
          (ho (Sum.inl (Sum.inl (Sum.inl ⟨a, ha'⟩))))))
  · intro b hb'
    rw [hend'] at hb'
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod J) (n := ∞)
      (offSeam (pieceEnd c₂) hb.isClosed_range) ⟨b, hb'⟩
    have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (GluedSpace.inr _ _ ∘ Subtype.val)
        (⟨b, hb'⟩ : offSeam (pieceEnd c₂) hb.isClosed_range) :=
      isLocalDiffeomorphAt_comp_inr_iff.2 (isLocalDiffeomorphAt_comp_inl_iff.2
        (isLocalDiffeomorphAt_comp_inl_iff.2 (hd (Sum.inl (Sum.inl (Sum.inr ⟨b, hb'⟩))))))
    have h3 := isLocalDiffeomorphAt_of_comp_right hv h2
    refine ⟨h3, Orientation.PreservesAt.of_comp_right
      (oB.restrictOpens_preserves _ ⟨b, hb'⟩) ?_ (h3.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))⟩
    exact (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).2
      ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2
        ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2
          (ho (Sum.inl (Sum.inl (Sum.inr ⟨b, hb'⟩))))))
  · intro y hy
    obtain ⟨oR, hpos, hneg⟩ := exists_lineOrientation
    let y' : innerPiece J F := ⟨y, hy⟩
    have : Nonempty (innerPiece J F) := ⟨y'⟩
    have h0 : 0 < halfLineCoord
        ((halfLineMk 1, y') : EuclideanHalfSpace 1 × innerPiece J F).1 := by simp
    let w : openCollar (innerCollar J c₁) h₁.isLocalDiffeomorph_innerCollar.isOpenMap :=
      ⟨innerCollar J c₁ (halfLineMk 1, y'), mem_image_of_mem _ h0⟩
    have hmem : smoothPart h₁ h₂ (Sum.inr w) ∈ range (innerBicollar J c₁ c₂) := ⟨_, rfl⟩
    obtain ⟨hκ, -, hκq⟩ := isLocalDiffeomorphAt_smoothCoord h₁ h₂ hpos hneg hmem
    have hval : smoothCoord h₁ h₂ (Sum.inr w) = ((0 : ℝ), y') := by
      show collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1 = _
      rw [collarCoord_apply h₁.injective_innerCollar]
      simp
    have hβ : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) ((𝓡∂ 1).prod J) ∞ (innerBicollar J c₁ c₂)
        ((0 : ℝ), y') :=
      hval ▸ isLocalDiffeomorphAt_of_eventually_comp_eq hκ
        (isLocalDiffeomorphAt_comp_inl_iff.2 (hd (Sum.inl (Sum.inr w))))
        (hκq.mono fun u hu => hu.symm)
    exact isLocalDiffeomorphAt_of_comp_right (w := ((0 : ℝ), y'))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (0 : ℝ))
        (Manifold.isLocalDiffeomorph_subtype_val (innerPiece J F) y')) hβ

end BordismPresentation.Signature

end
