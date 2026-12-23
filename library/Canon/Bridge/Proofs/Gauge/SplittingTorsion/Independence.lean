/-
The torsion of an acyclic flat connection does not depend on the triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Invariance
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.SingularManifold
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.SmallCopy
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Existence
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Torsion
import Canon.Lemmas.Gauge.SplittingTorsion.FrameLink

/-!
# Independence of the triangulation

On a closed connected oriented three-manifold each triangulation gives generators of a splitting
on which the torsion of a representation is that of the triangulation, and any two splittings
give one torsion.  So a flat acyclic `SU(2)`-connection has one Reidemeister torsion.

* `Gauge.SplittingTorsion.exists_torsion_eq_value`.
* `Gauge.SplittingTorsion.value_eq_value`.
* `Gauge.IsReidemeisterTorsion.eq_of_acyclic`.
-/

open Module Matrix Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Path.Homotopic (Quotient)

noncomputable section

namespace Gauge

open IsReidemeisterTorsion

namespace SplittingTorsion

variable {N : Canon.ClosedOrientedManifold 3} [ConnectedSpace N.carrier] {y₀ : N.carrier}
  (ρ : FundamentalGroup N.carrier y₀ →* specialOrthogonalGroup (Fin 3) ℝ)

/-- The torsion of a representation on a triangulation is that on generators of a splitting. -/
theorem exists_torsion_eq_value (T : TriangulationB N.carrier) (γ : ∀ y, Quotient y₀ y)
    (hdet : ∀ q, (laplacian (faces T)
      (twistRepresentation T (toGeneralLinearGroup ρ) γ) q).det ≠ 0) :
    ∃ (g : ℕ) (U V : Set N.carrier) (G : SplittingGenerators g U V)
      (q : Path y₀ (G.base : N.carrier)),
      value (k := fun _ => 0) (faces T) (twistRepresentation T (toGeneralLinearGroup ρ) γ) 0 =
        G.torsion ρ q := by
  obtain ⟨n, S, f, rfl, hrel⟩ :=
    exists_eq_ofHomeomorph (Manifold.Orientation.ofOther N.orientation) T
  obtain ⟨m⟩ := nonempty_triangulationMarking f
  obtain ⟨q⟩ := nonempty_path y₀ (m.base : N.carrier)
  exact ⟨_, _, _, m.toSplittingGenerators, q, m.value_eq_torsion q hrel ρ γ hdet⟩

/-- Two triangulations give a representation one torsion. -/
theorem value_eq_value (T T' : TriangulationB N.carrier) (γ γ' : ∀ y, Quotient y₀ y)
    (hdet : ∀ q, (laplacian (faces T)
      (twistRepresentation T (toGeneralLinearGroup ρ) γ) q).det ≠ 0)
    (hdet' : ∀ q, (laplacian (faces T')
      (twistRepresentation T' (toGeneralLinearGroup ρ) γ') q).det ≠ 0) :
    value (k := fun _ => 0) (faces T) (twistRepresentation T (toGeneralLinearGroup ρ) γ) 0 =
      value (k := fun _ => 0) (faces T') (twistRepresentation T' (toGeneralLinearGroup ρ) γ') 0 := by
  obtain ⟨g, U, V, G, q, h⟩ := exists_torsion_eq_value ρ T γ hdet
  obtain ⟨g', U', V', G', q', h'⟩ := exists_torsion_eq_value ρ T' γ' hdet'
  rw [h, h', torsion_eq_of_splittings ρ G G' q q']

/-- Passing to `GL(3, ℝ)` commutes with composition. -/
theorem toGeneralLinearGroup_comp {G H : Type*} [Group G] [Group H]
    (ρ : G →* specialOrthogonalGroup (Fin 3) ℝ) (m : H →* G) :
    (toGeneralLinearGroup ρ).comp m = toGeneralLinearGroup (ρ.comp m) :=
  MonoidHom.ext fun _ => Units.ext rfl

end SplittingTorsion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
  {B B' : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
  {h h' : ∀ q, Basis (Fin 0) ℝ (A.twistedCohomology q)} {t t' : ℝ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
open SplittingTorsion in
/-- A witness of the torsion is a torsion of the adjoint holonomy on a triangulation. -/
theorem IsReidemeisterTorsion.exists_eq_value_adjointHolonomy (ht : IsReidemeisterTorsion A B h t)
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hτ : IsTransport A τ) {x₀ : M}
    (γ : ∀ x, Quotient x₀ x) :
    ∃ T : TriangulationB M, (∀ q, (laplacian (faces T) (twistRepresentation T
        (toGeneralLinearGroup (adjointHolonomy τ x₀)) γ) q).det ≠ 0) ∧
      t = value (k := fun _ => 0) (faces T) (twistRepresentation T
        (toGeneralLinearGroup (adjointHolonomy τ x₀)) γ) 0 := by
  obtain ⟨-, -, hB, hA, r, T, e, g, Z, hFS, -, hdet, rfl⟩ := ht
  have : Nonempty M := ⟨x₀⟩
  obtain rfl := hFS.rank_eq_three hA hB
  obtain rfl : Z = 0 := funext fun q => Matrix.ext fun _ j => j.elim0
  refine ⟨T, fun q => ?_, hτ.value_eq_value_adjointHolonomy hA hB hFS γ⟩
  rw [← hτ.det_laplacian_eq_adjointHolonomy hA hB hFS γ q]
  simpa using (hdet q).1

open SplittingTorsion in
/-- **The torsion does not depend on the triangulation.**  A flat `SU(2)`-connection on a closed
connected oriented three-manifold whose cohomology vanishes has at most one Reidemeister
torsion, whatever the invariant inner product. -/
theorem IsReidemeisterTorsion.eq_of_acyclic (o : Manifold.Orientation (𝓡 3) M)
    (ht : IsReidemeisterTorsion A B h t) (ht' : IsReidemeisterTorsion A B' h' t') : t = t' := by
  obtain ⟨-, -, -, hA, -⟩ := id ht
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let x₀ : M := Classical.arbitrary M
  let γ : ∀ x, Quotient x₀ x := fun x => .mk (PathConnectedSpace.somePath x₀ x)
  obtain ⟨N, _, _, _, _, _, _, o', y₀, m, -, hcopy⟩ := exists_smallCopy o x₀
  obtain ⟨T, hdet, rfl⟩ := ht.exists_eq_value_adjointHolonomy hτ γ
  obtain ⟨T', hdet', rfl⟩ := ht'.exists_eq_value_adjointHolonomy hτ γ
  obtain ⟨T₂, γ₂, h₂⟩ := hcopy T γ
  obtain ⟨T₂', γ₂', h₂'⟩ := hcopy T' γ
  obtain ⟨hv, hl⟩ := h₂ (toGeneralLinearGroup (adjointHolonomy τ x₀))
  obtain ⟨hv', hl'⟩ := h₂' (toGeneralLinearGroup (adjointHolonomy τ x₀))
  generalize hρ : adjointHolonomy τ x₀ = ρ at hdet hdet' hv hl hv' hl' ⊢
  rw [toGeneralLinearGroup_comp] at hv hl hv' hl'
  have hd : ∀ q, (laplacian (faces T₂)
      (twistRepresentation T₂ (toGeneralLinearGroup (ρ.comp m)) γ₂) q).det ≠ 0 :=
    fun q => (hl q).trans_ne (hdet q)
  have hd' : ∀ q, (laplacian (faces T₂')
      (twistRepresentation T₂' (toGeneralLinearGroup (ρ.comp m)) γ₂') q).det ≠ 0 :=
    fun q => (hl' q).trans_ne (hdet' q)
  have key := value_eq_value (N := ⟨N, o'.toOther⟩) (y₀ := y₀) (ρ.comp m) T₂ T₂' γ₂ γ₂' hd hd'
  exact hv.symm.trans (key.trans hv')

end Gauge
