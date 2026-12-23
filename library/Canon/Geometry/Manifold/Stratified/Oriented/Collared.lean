/-
Collared stratified bordisms and their equivalence.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations

/-!
# Stratified bordisms

A stratified bordism between closed stratified manifolds `M` and `N` is a compact stratified
manifold with boundary together with collars of its two ends. The incoming collar is an
isomorphism of `M × [0, ∞)` onto an open neighbourhood of the incoming boundary; the outgoing one
of `N × [0, ∞)` with all orientations reversed, which is `N × (-∞, 0]` with `t` replaced by `-t`.
Only the germs of the collars at `t = 0` enter the equivalence of bordisms.

## Main definitions

* `OrientedStratified.Closed n`: a compact stratified manifold without boundary.
* `OrientedStratified.Bord M N`: a stratified bordism from `M` to `N`.
* `OrientedStratified.Bord.Equiv`: equivalence of stratified bordisms.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

/-- A closed stratified manifold of dimension `n`: a stratified manifold without boundary that is
compact.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9 -/
structure Closed (n : ℕ) extends Mfd.{u} n where
  [compactSpace : CompactSpace carrier]

instance {n : ℕ} (M : Closed.{u} n) : CompactSpace M.carrier := M.compactSpace

/-- An open embedding of oriented stratified manifolds of one dimension: an injective map that is
near every point an isomorphism of oriented stratified manifolds, so preserves the orientation of
the manifold and of every stratum. Composed with products with the half line these give the
collars of bordisms; openness follows from the local condition. -/
abbrev StratifiedEmbedding {n : ℕ} {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    (T : Stratification halfSpace n E) (S : Stratification halfSpace n X) : Type u :=
  {f : E → X // (∀ p, T.IsOrientedIsoAt S f p) ∧ Function.Injective f}

namespace StratifiedEmbedding

variable {n : ℕ} {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  {T : Stratification halfSpace n E} {S : Stratification halfSpace n X}

/-- The map of an embedding. -/
abbrev toFun (c : StratifiedEmbedding T S) : E → X := c.1

theorem isOrientedIsoAt (c : StratifiedEmbedding T S) (p : E) :
    T.IsOrientedIsoAt S c.toFun p :=
  c.2.1 p

theorem injective (c : StratifiedEmbedding T S) : Function.Injective c.toFun := c.2.2

end StratifiedEmbedding

/-- The zero of the half line. -/
def halfLineZero : (Ici 0 : Set ℝ) := ⟨0, self_mem_Ici⟩

/-- A bordism from the closed stratified manifold `M` of dimension `n` to `N`: a compact
stratified manifold with boundary of dimension `n + 1` with an isomorphism of a collar of its
boundary with collars of `M` reversed and of `N`, that is, embeddings of `M × [0, ∞)` and of
`N × (-∞, 0]`, preserving all orientations, with disjoint images and covering the boundary by
their slices at `0`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.7

Convention: the source's n is n + 1. A germ of collars is given by a representative on the whole half line; the outgoing one is written in the coordinate -t, so its domain has all orientations reversed. A product is oriented by a frame of the first factor followed by the direction of the line. -/
structure Bord {n : ℕ} (M N : Closed.{u} n) extends MfdWithBoundary.{u} (n + 1) where
  [compactSpace : CompactSpace carrier]
  /-- The collar of the incoming end. -/
  inCollar : StratifiedEmbedding M.strat.prodHalf strat
  /-- The collar of the outgoing end, in the coordinate pointing into the bordism. -/
  outCollar : StratifiedEmbedding N.strat.prodHalf.rev strat
  disjoint_range : Disjoint (range inCollar.toFun) (range outCollar.toFun)
  boundary_eq : (strat.interior)ᶜ =
    range (fun y => inCollar.toFun (y, halfLineZero)) ∪
      range (fun y => outCollar.toFun (y, halfLineZero))

instance {n : ℕ} {M N : Closed.{u} n} (W : Bord M N) : CompactSpace W.carrier := W.compactSpace

namespace Bord

variable {n : ℕ} {M N : Closed.{u} n}

/-- The map of the incoming collar of a bordism. -/
abbrev inMap (W : Bord M N) : M.carrier × (Ici 0 : Set ℝ) → W.carrier := W.inCollar.toFun

/-- The map of the outgoing collar of a bordism, in the coordinate pointing into the bordism. -/
abbrev outMap (W : Bord M N) : N.carrier × (Ici 0 : Set ℝ) → W.carrier := W.outCollar.toFun

/-- Two bordisms from `M` to `N` are equivalent when a homeomorphism between them restricts on
every stratum to an orientation-preserving diffeomorphism of strata and carries the collars of
the one to those of the other near the boundary.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8

Convention: as in the source, only the orientations of the strata are compared, and compatibility with the boundary parametrisations is equality of their germs. -/
def Equiv (W W' : Bord M N) : Prop :=
  ∃ h : W.carrier ≃ₜ W'.carrier, (∀ x, W.strat.IsIsoAt W'.strat h x) ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ p : M.carrier × (Ici 0 : Set ℝ),
        (p.2 : ℝ) < δ → h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧
      ∀ p : N.carrier × (Ici 0 : Set ℝ),
        (p.2 : ℝ) < δ → h (W.outCollar.toFun p) = W'.outCollar.toFun p

/-- Equivalence of stratified bordisms is an equivalence relation. -/
theorem equiv_equivalence : Equivalence (Equiv (M := M) (N := N)) where
  refl W := ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl⟩
  symm := by
    rintro W W' ⟨h, hh, δ, hδ, hin, hout⟩
    refine ⟨h.symm, fun y => ?_, δ, hδ, fun p hp => ?_, fun p hp => ?_⟩
    · rw [← h.apply_symm_apply y]
      refine (hh (h.symm y)).of_comp_right (h.map_nhds_eq _) ?_
      exact (Stratification.isIsoAt_id _ _).congr (Eventually.of_forall h.symm_apply_apply)
    · rw [← hin p hp, h.symm_apply_apply]
    · rw [← hout p hp, h.symm_apply_apply]
  trans := by
    rintro W W' W'' ⟨h, hh, δ, hδ, hin, hout⟩ ⟨k, hk, δ', hδ', hin', hout'⟩
    refine ⟨h.trans k, fun x => Stratification.IsIsoAt.comp (f := ⇑h) (g := ⇑k) h.continuous.continuousAt
      (hh x) (hk (h x)), min δ δ',
      lt_min hδ hδ', fun p hp => ?_, fun p hp => ?_⟩
    · rw [Homeomorph.trans_apply, hin p (hp.trans_le (min_le_left _ _)),
        hin' p (hp.trans_le (min_le_right _ _))]
    · rw [Homeomorph.trans_apply, hout p (hp.trans_le (min_le_left _ _)),
        hout' p (hp.trans_le (min_le_right _ _))]

end Bord

end OrientedStratified
