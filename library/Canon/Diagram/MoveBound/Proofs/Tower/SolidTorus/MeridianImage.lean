/-
The image of a meridian.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberFibre

/-!
# The image of a meridian

An irreducible piece of space with a torus as frontier that is compressible is a solid torus, and
there a loop is null-homotopic when every map to the circle is null-homotopic on it.  So when the
maps to the circle of such a piece pull back to another piece along a map of the frontiers, that
map takes loops that die in the other piece to loops that die in the solid torus.

## Main results

* `LowDimensionalTopology.Tower.exists_solidTorus_homeomorph`: a compressible piece is a solid torus.
* `LowDimensionalTopology.Tower.exists_nullhomotopic_image`: **the image dies**.

This file contains auxiliary lemmas only.
-/

open Set Function Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A loop of a solid torus on which the maps to the circle are null-homotopic is null-homotopic. -/
theorem nullhomotopic_of_circleMaps {M : Type*} [TopologicalSpace M] (e : M ≃ₜ Canon.SolidTorus)
    (γ : C(Circle, M)) (h : ∀ F : C(M, Circle), (F.comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  have : ContractibleSpace Canon.ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  set p : C(Circle, Canon.SolidTorus) := (e : C(M, Canon.SolidTorus)).comp γ
  obtain ⟨a, ha⟩ := h (ContinuousMap.fst.comp (e : C(M, Canon.SolidTorus)))
  obtain ⟨b, hb⟩ := ((id_nullhomotopic Canon.ClosedDisc).comp_left (ContinuousMap.snd.comp p))
  have hp : p.Nullhomotopic := ⟨(a, b), by
    have := ha.prodMk hb
    convert this using 1 <;> exact ContinuousMap.ext fun z => rfl⟩
  convert hp.comp_right (e.symm : C(Canon.SolidTorus, M)) using 1
  exact ContinuousMap.ext fun z => (e.symm_apply_apply (γ z)).symm

variable {X : Set (EuclideanSpace ℝ (Fin 3))}

/-- A connected irreducible compressible piece of space with a torus as frontier is a solid
torus. -/
theorem exists_solidTorus_homeomorph (hX : IsCompact X) (hconn : IsConnected X)
    (hman : TopManifold.IsTopologicalManifold 3 X) (hirr : Manifold3.IsIrreducible X)
    (hT : Nonempty (frontier X ≃ₜ Circle × Circle)) {γ : C(Circle, frontier X)}
    (hess : ¬ γ.Nullhomotopic) {γX : C(Circle, X)} (hnull : γX.Nullhomotopic)
    (hγ : ∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) :
    Nonempty (X ≃ₜ Canon.SolidTorus) := by
  have := isCompact_iff_compactSpace.1 hX
  have := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨T⟩ := hT
  have hb : Canon.manifoldBoundary 3 X = Subtype.val ⁻¹' frontier X := by
    rw [← hman.boundary_eq_other]
    exact Set.ext fun x => mem_boundary_iff_mem_frontier hX.isClosed hman x
  let k : C(frontier X, Canon.manifoldBoundary 3 X) :=
    ⟨fun y => ⟨⟨y, hX.isClosed.frontier_subset y.2⟩, hb.superset y.2⟩, by fun_prop⟩
  let l : C(Canon.manifoldBoundary 3 X, frontier X) :=
    ⟨fun y => ⟨y.1, hb.subset y.2⟩, by fun_prop⟩
  let e : Canon.manifoldBoundary 3 X ≃ₜ Circle × Circle :=
    (Homeomorph.mk ⟨l, k, fun _ => rfl, fun _ => rfl⟩ l.continuous k.continuous).trans T
  have hc : IsPreconnected (Canon.manifoldBoundary 3 X) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  refine (Chambers.isToralPiece_or_solidTorus (isOrientableManifold_of_isClosed hX.isClosed hman)
    (hirr.toOther hman) ⟨k (γ 1), (k (γ 1)).2⟩ fun y hy =>
    ⟨(Homeomorph.setCongr (hc.connectedComponentIn hy)).trans e⟩).resolve_left fun h => hess ?_
  have hk : (k.comp γ).Nullhomotopic := Canon.nullhomotopic_of_injective
    ⟨Subtype.val, continuous_subtype_val⟩ (k.comp γ) (h.isPi1Injective _) (by
      convert hnull using 1
      exact ContinuousMap.ext fun z => Subtype.ext (hγ z).symm)
  exact hk.comp_right l

/-- **The image dies.**  Let `g` be a bijection of the frontier of `X` onto that of a compressible
irreducible piece `X'` with a torus as frontier along which the maps of `X'` to the circle extend
to `X`.  A loop of the frontier that is null-homotopic in `X` goes to one that is null-homotopic in
`X'`. -/
theorem exists_nullhomotopic_image {X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX' : IsCompact X')
    (hconn : IsConnected X') (hman : TopManifold.IsTopologicalManifold 3 X')
    (hirr : Manifold3.IsIrreducible X') (hT : Nonempty (frontier X' ≃ₜ Circle × Circle))
    (hcomp : ∃ γ : C(Circle, frontier X'), ¬ γ.Nullhomotopic ∧
      ∃ γX : C(Circle, X'), γX.Nullhomotopic ∧
        ∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z)
    (hg : ContinuousOn g (frontier X)) (hgb : BijOn g (frontier X) (frontier X'))
    (hpull : ∀ F' : C(X', Circle), ∃ F : C(X, Circle), ∀ (x : X) (x' : X'),
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → (x' : EuclideanSpace ℝ (Fin 3)) = g x →
      F x = F' x')
    (γ : C(Circle, frontier X)) (γX : C(Circle, X))
    (hγ : ∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) (hnull : γX.Nullhomotopic) :
    ∃ γ' : C(Circle, X'), γ'.Nullhomotopic ∧
      ∀ z, (γ' z : EuclideanSpace ℝ (Fin 3)) = g (γ z) := by
  obtain ⟨γ₀, hess, γ₁, hnull₁, hγ₁⟩ := hcomp
  obtain ⟨e⟩ := exists_solidTorus_homeomorph hX' hconn hman hirr hT hess hnull₁ hγ₁
  refine ⟨⟨fun z => ⟨g (γ z), hX'.isClosed.frontier_subset (hgb.mapsTo (γ z).2)⟩,
    (hg.domRestrict.comp γ.continuous).subtype_mk _⟩, nullhomotopic_of_circleMaps e _ fun F' => ?_,
    fun _ => rfl⟩
  obtain ⟨F, hF⟩ := hpull F'
  convert hnull.comp_right F using 1
  exact ContinuousMap.ext fun z => (hF (γX z) _ (hγ z ▸ (γ z).2) (by rw [hγ z]; rfl)).symm

end LowDimensionalTopology.Tower
