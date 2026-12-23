/-
Collars of a piece of the boundary, as they enter the gluings along such a piece.
-/
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.SumCollar

/-!
# Collars of a piece

`BordismB.IsCollarOfPiece I J c` says that `c : [0, ∞) × F → A` is, away from the boundary of
`F`, a collar of the piece `F` of the boundary of `A`.

## Main results

* `BordismB.isCollarOfPiece_of_isLocalDiffeomorphAt`: an injective map which is a local
  diffeomorphism off the boundary of the piece is such a collar.
* `BordismB.isCollarOfPiece_comp_prodMap`: a collar of the boundary, read on a compact piece of the
  boundary, is a collar of that piece.
* `BordismB.IsCollarOfPiece.comp_prodMap`: the piece may be reparametrised by a diffeomorphism.
* `BordismB.IsCollarOfPiece.sumCollar`: disjoint unions of collars are collars.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F']
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {A' : Type} [TopologicalSpace A'] [ChartedSpace H A']
  {c : EuclideanHalfSpace 1 × F → A}

/-- An injective map of the half-cylinder over a closed piece, which is a local diffeomorphism
off the boundary of the piece, is a collar of that piece. -/
theorem isCollarOfPiece_of_isLocalDiffeomorphAt [IsManifold J 1 F]
    (h : Topology.IsClosedEmbedding fun y : F => c (halfLineMk 0, y)) (hi : Injective c)
    (hc : ∀ p : EuclideanHalfSpace 1 × F, p.2 ∉ J.boundary F →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ c p) : IsCollarOfPiece I J c :=
  ⟨h, {p | p.2 ∉ J.boundary F},
    (ModelWithCorners.isClosed_boundary (n := 1) (by simp)).isOpen_compl.preimage continuous_snd,
    fun _ hy => hy, hi.injOn, fun p => hc _ p.2⟩

/-- A collar of the boundary, read on a compact piece of the boundary, is a collar of that
piece. -/
theorem isCollarOfPiece_comp_prodMap [CompactSpace F'] [T2Space A] [IsManifold J 1 F']
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c) {e : F' → F}
    (he : Continuous e) (hei : Injective e)
    (hel : ∀ y ∉ J.boundary F', IsLocalDiffeomorphAt J J ∞ e y) :
    IsCollarOfPiece I J (c ∘ Prod.map id e) :=
  isCollarOfPiece_of_isLocalDiffeomorphAt
    ((hc.isLocalHomeomorph.continuous.comp (continuous_const.prodMk he)).isClosedEmbedding
      fun _ _ h => hei (congrArg Prod.snd (hi h)))
    (hi.comp (injective_id.prodMap hei)) fun p hp =>
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.1)
        (hel p.2 hp)).comp I A (hc _)

/-- A collar of a piece stays one when the piece is reparametrised by a diffeomorphism. -/
theorem IsCollarOfPiece.comp_prodMap (h : IsCollarOfPiece I J c) (e : F' ≃ₘ^∞⟮J, J⟯ F) :
    IsCollarOfPiece I J (c ∘ Prod.map id e) :=
  ⟨h.1.comp e.toHomeomorph.isClosedEmbedding, by
    obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
    exact ⟨Prod.map id e ⁻¹' U, hUo.preimage (continuous_id.prodMap e.continuous),
      fun y hy => hU (e y) fun hm => hy (by
        rwa [← (Diffeomorph.isLocalDiffeomorph e).preimage_boundary (by simp), mem_preimage]),
      fun p hp q hq hpq => injective_id.prodMap e.injective (hi hp hq hpq),
      fun p => IsLocalDiffeomorphAt.comp I A
        (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph _)
        (hl ⟨_, p.2⟩)⟩⟩

/-- A disjoint union of collars of pieces is a collar of the disjoint union of the pieces. -/
theorem IsCollarOfPiece.sumCollar {c' : EuclideanHalfSpace 1 × F' → A'}
    (h : IsCollarOfPiece I J c) (h' : IsCollarOfPiece I J c') :
    IsCollarOfPiece I J (Manifold.sumCollar c c') := by
  obtain ⟨hf, U, hUo, hU, hi, hl⟩ := h
  obtain ⟨hf', U', hUo', hU', hi', hl'⟩ := h'
  have he : (fun y : F ⊕ F' => Manifold.sumCollar c c' (halfLineMk 0, y)) =
      Sum.elim (fun y => Sum.inl (c (halfLineMk 0, y)))
        fun y => Sum.inr (c' (halfLineMk 0, y)) :=
    funext fun y => by rcases y with y | y <;> rfl
  refine ⟨he ▸ (Topology.IsClosedEmbedding.inl.comp hf).sumElim
      (Topology.IsClosedEmbedding.inr.comp hf')
      (Sum.map_injective.2 ⟨hf.injective, hf'.injective⟩),
    Prod.map id Sum.inl '' U ∪ Prod.map id Sum.inr '' U',
    ((IsOpenMap.id.prodMap isOpenMap_inl) _ hUo).union
      ((IsOpenMap.id.prodMap isOpenMap_inr) _ hUo'), ?_, ?_, ?_⟩
  · rintro (y | y) hy
    · exact Or.inl ⟨_, hU y fun h => hy (J.boundary_disjointUnion.ge (Or.inl ⟨y, h, rfl⟩)), rfl⟩
    · exact Or.inr ⟨_, hU' y fun h => hy (J.boundary_disjointUnion.ge (Or.inr ⟨y, h, rfl⟩)), rfl⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) h
    · rw [hi hp hq (Sum.inl_injective h)]
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · rw [hi' hp hq (Sum.inr_injective h)]
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · exact isLocalDiffeomorphAt_sumCollar_inl (hl ⟨p, hp⟩)
    · exact isLocalDiffeomorphAt_sumCollar_inr (hl' ⟨p, hp⟩)

end BordismB
