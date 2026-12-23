/-
The connected pieces of a closed linked bordism.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.LinkFree
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The pieces of a closed linked bordism

A closed linked bordism is covered by finitely many connected closed manifolds, embedded with
disjoint ranges, each with the part of the link over it.  The ranges are the components.

## Main definitions

* `Canon.LinkedBordism.ClosedPieces W`: a cover of `W` by pieces with the parts of the link.

## Main results

* `Canon.LinkedBordism.nonempty_closedPieces`
* `Canon.LinkedBordism.ClosedPieces.card_connectedComponents`
* `Canon.LinkedBordism.ClosedPieces.exists_lift`: maps of connected spaces go into one piece.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Canon.LinkedBordism

/-- A closed linked bordism as finitely many connected closed manifolds with links. -/
structure ClosedPieces {S T : ExtendedSurface} (W : LinkedBordism S T) where
  /-- The number of pieces. -/
  n : ℕ
  /-- The pieces. -/
  piece : Fin n → ClosedOrientedManifold 3
  /-- Their embeddings. -/
  map : ∀ l, (piece l).carrier → W.bordism.carrier
  /-- The parts of the link. -/
  link : ∀ l, FramedLink (𝓡 3) (piece l).carrier
  isEmbedding : ∀ l, ConnectedSpace (piece l).carrier ∧ Injective (map l) ∧
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (map l) ∧
    IsOrientationPreserving (piece l).orientation W.bordism.orientation (map l)
  disjoint : Pairwise (onFun Disjoint fun l => range (map l))
  cover : ⋃ l, range (map l) = univ
  support_link : ∀ l, (link l).support =
    tangentMap (𝓡 3) (collarModel 2) (map l) ⁻¹' W.link.support

/-- A linked bordism between empty surfaces has pieces. -/
theorem nonempty_closedPieces
    (W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) : Nonempty W.ClosedPieces := by
  suffices ∀ (S : ExtendedSurface), S = ExtendedSurface.empty → ∀ W : LinkedBordism S S,
      Nonempty W.ClosedPieces from this _ BordismB.ExtendedSurface.toOther_empty W
  rintro _ rfl W
  obtain ⟨x, hx⟩ := LinkedBordism.exists_isThetaValue (p := 3)
    (a := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / (6 : ℕ)))) W le_rfl
    (Complex.isPrimitiveRoot_exp 6 (by norm_num))
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, -⟩ := id hx
  obtain ⟨K, -, hK, -, -⟩ := IsThetaValue.exists_links hf hfd hfu hx
  exact ⟨⟨n, M, f, K, hf, hfd, hfu, hK⟩⟩

namespace ClosedPieces

variable {S T : ExtendedSurface} {W : LinkedBordism S T} (D : W.ClosedPieces)

instance (l : Fin D.n) : ConnectedSpace (D.piece l).carrier :=
  (D.isEmbedding l).1

theorem isClopen_range (l : Fin D.n) : IsClopen (range (D.map l)) :=
  ⟨(isCompact_range (D.isEmbedding l).2.2.1.contMDiff.continuous).isClosed,
    (D.isEmbedding l).2.2.1.isOpen_range⟩

/-- A point of a piece is in no other. -/
theorem eq_of_map_eq {l l' : Fin D.n} {a : (D.piece l).carrier} {b : (D.piece l').carrier}
    (h : D.map l a = D.map l' b) : l = l' := by
  by_contra hne
  exact disjoint_left.1 (D.disjoint hne) ⟨a, rfl⟩ ⟨b, h.symm⟩

theorem range_eq_connectedComponent {l : Fin D.n} (a : (D.piece l).carrier) :
    range (D.map l) = connectedComponent (D.map l a) :=
  subset_antisymm ((isPreconnected_range (D.isEmbedding l).2.2.1.contMDiff.continuous
    ).subset_connectedComponent (mem_range_self a))
    ((D.isClopen_range l).connectedComponent_subset (mem_range_self a))

/-- There is one component for each piece. -/
theorem card_connectedComponents :
    Nat.card (ConnectedComponents W.bordism.carrier) = D.n := by
  have h : ∀ l, Nonempty (D.piece l).carrier := fun l => inferInstance
  let g : Fin D.n → ConnectedComponents W.bordism.carrier := fun l =>
    ConnectedComponents.mk (D.map l (h l).some)
  refine (Nat.card_eq_of_bijective g ⟨fun l l' e => ?_, fun c => ?_⟩).symm.trans (Nat.card_fin _)
  · obtain ⟨b, hb⟩ : D.map l (h l).some ∈ range (D.map l') := by
      rw [D.range_eq_connectedComponent (h l').some]
      exact ConnectedComponents.coe_eq_coe'.1 e
    exact D.eq_of_map_eq hb.symm
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨l, a, rfl⟩ := mem_iUnion.1 (D.cover.ge (mem_univ z))
    exact ⟨l, ConnectedComponents.coe_eq_coe'.2
      (D.range_eq_connectedComponent a ▸ mem_range_self _)⟩

/-- A point of a piece is on its part of the link exactly when its image is on the link. -/
theorem map_mem_image_iff {l : Fin D.n} {a : (D.piece l).carrier} :
    D.map l a ∈ W.link.image ↔ a ∈ (D.link l).image := by
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨u, hu⟩ := (bijective_differential ((D.isEmbedding l).2.2.1 a) (by simp)).surjective
      (e ▸ q.2 : TangentSpace (collarModel 2) (D.map l a))
    refine ⟨⟨a, u⟩, ?_, rfl⟩
    rw [D.support_link l, mem_preimage]
    obtain ⟨q₀, q₁⟩ := q
    obtain rfl : q₀ = D.map l a := e
    have hq' : (⟨D.map l a, mfderiv (𝓡 3) (collarModel 2) (D.map l) a u⟩ :
        TangentBundle (collarModel 2) W.bordism.carrier) ∈ W.link.support := by
      convert hq
      exact hu
    exact hq'
  · rintro ⟨q, hq, rfl⟩
    rw [D.support_link l] at hq
    exact ⟨_, hq, rfl⟩

/-- A smooth map of a connected space lifts smoothly to one piece. -/
theorem exists_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [ConnectedSpace P] {e : P → W.bordism.carrier}
    (he : ContMDiff J (collarModel 2) ∞ e) :
    ∃ (l : Fin D.n) (e' : P → (D.piece l).carrier),
      ContMDiff J (𝓡 3) ∞ e' ∧ ∀ p, D.map l (e' p) = e p := by
  obtain ⟨p₀⟩ : Nonempty P := inferInstance
  obtain ⟨l, hl⟩ := mem_iUnion.1 (D.cover.ge (mem_univ (e p₀)))
  have hr : ∀ p, e p ∈ range (D.map l) := fun p =>
    (isPreconnected_range he.continuous).subset_isClopen (D.isClopen_range l)
      ⟨_, mem_range_self p₀, hl⟩ (mem_range_self p)
  let Φ := (D.isEmbedding l).2.2.1.toPartialDiffeomorphOfInjective (D.isEmbedding l).2.1
  refine ⟨l, Φ.invFun ∘ e, fun p => ?_, fun p => Function.invFun_eq (hr p)⟩
  exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (hr p))).comp p (he p)

/-- A family of bands lifts to families of bands in the pieces. -/
theorem exists_bandFamily_lift {n : ℕ} {e : Fin n → ℝ × ℝ → W.bordism.carrier}
    (he : Skein.IsBandFamily (collarModel 2) e) :
    ∃ (lab : Fin n → Fin D.n) (e' : ∀ c, ℝ × ℝ → (D.piece (lab c)).carrier),
      (∀ c p, D.map (lab c) (e' c p) = e c p) ∧
      ∀ (m : ℕ) (ι : Fin m → Fin n) (_ : Injective ι) (l : Fin D.n)
        (e'' : Fin m → ℝ × ℝ → (D.piece l).carrier), (∀ j p, D.map l (e'' j p) = e (ι j) p) →
          Skein.IsBandFamily (𝓡 3) e'' := by
  choose lab e' he' hee using fun c => D.exists_lift (he.1 c)
  refine ⟨lab, e', hee, fun m ι hι l e'' h => ?_⟩
  let f := D.map l
  obtain ⟨-, hfi, hfd, -⟩ := D.isEmbedding l
  have hcomp : ∀ j, f ∘ e'' j = e (ι j) := fun j => funext (h j)
  let Φ := hfd.toPartialDiffeomorphOfInjective hfi
  have heq : ∀ j, e'' j = Φ.invFun ∘ e (ι j) := fun j => funext fun p =>
    (Function.leftInverse_invFun hfi (e'' j p)).symm.trans (congrArg (invFun f) (h j p))
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (e'' j) := fun j p => by
    rw [heq j]
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ⟨_, h j p⟩)).comp p
      (he.1 (ι j) p)
  refine ⟨hsm, fun j s t => hfi ?_, fun j s t ht => ?_, fun j j' s t s' t' ht ht' e₀ => ?_,
    fun j s t _ => BoundarylessManifold.isInteriorPoint⟩
  · rw [h, h]
    exact he.2.1 (ι j) s t
  · have hd := he.2.2.1 (ι j) s t ht
    rw [← hcomp j, mfderiv_comp (I' := 𝓡 3) _ (hfd.mdifferentiable (by simp) _)
      ((hsm j).mdifferentiableAt (by simp))] at hd
    exact Injective.of_comp hd
  · obtain ⟨hj, hs⟩ := he.2.2.2.1 (ι j) (ι j') s t s' t' ht ht'
      ((h j _).symm.trans ((congrArg f e₀).trans (h j' _)))
    exact ⟨hι hj, hs⟩

end ClosedPieces

end Canon.LinkedBordism

end
