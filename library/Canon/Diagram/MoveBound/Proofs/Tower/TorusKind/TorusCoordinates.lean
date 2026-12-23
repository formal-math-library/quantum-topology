/-
A surface with piece coordinates of Euler characteristic zero is a torus.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# Tori in piece coordinates

The pieces of a surface with piece coordinates are the polygons of a presentation, so the Euler
characteristic of singular homology of the surface is that of the coordinates.  A connected
orientable such surface of Euler characteristic zero has the group of the torus, so it is a torus.

## Main results

* `LowDimensionalTopology.Tower.eulerCharacteristic_eq_eulerNumber`: polygons count the Euler
  characteristic.
* `LowDimensionalTopology.Tower.eulerCharacteristic_eq_of_hasPieceCoordinates`: so do coordinates.
* `LowDimensionalTopology.Tower.nonempty_homeomorph_torus_of_hasPieceCoordinates`: the torus.
-/

open Set Metric AlgebraicTopology NormalSurface TetrahedralGluing

namespace LowDimensionalTopology.Tower

/-- **The Euler number of a presentation is the Euler characteristic of the space.** -/
theorem eulerCharacteristic_eq_eulerNumber {X : Type} [TopologicalSpace X] [T2Space X] {ι : Type}
    [Fintype ι] (P : Surface.PolygonPresentation X ι) : eulerCharacteristic X = P.eulerNumber := by
  classical
  have hcar : NormalSurfaces.carrier P univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, z, hz, rfl⟩ := P.cover x
    exact ⟨i, mem_univ i, z, hz, rfl⟩
  have hcor : NormalSurfaces.cornerSet P univ = P.vertexSet := by
    ext x
    simp [NormalSurfaces.cornerSet, Surface.PolygonPresentation.vertexSet,
      Surface.PolygonPresentation.point]
  have h := NormalSurfaces.two_mul_eulerCharacteristic_carrier (P := P) univ
  have hbdy : {s : P.Side | s.1 ∈ (univ : Set ι) ∧ (P.partner s).1 ∉ (univ : Set ι)}.ncard = 0 := by
    simp
  have hsides : {s : P.Side | s.1 ∈ (univ : Set ι)}.ncard = ∑ i, P.sides i := by
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hcar, hcor, hbdy, hsides, ncard_univ, Nat.card_eq_fintype_card,
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at h
  have he : 2 ∣ ((∑ i, P.sides i : ℕ) : ℤ) :=
    ⟨(P.vertexSet.ncard : ℤ) + Fintype.card ι - eulerCharacteristic X, by push_cast at h ⊢; omega⟩
  rw [Surface.PolygonPresentation.eulerNumber]
  omega

variable {τ : Type} [Fintype τ] {g : TetrahedralGluing τ} {S : Set g.space}
  {x : τ × Fin 10 → ℕ} {χ : ℤ}

/-- **The Euler characteristic of a surface with piece coordinates** is that of the
coordinates. -/
theorem eulerCharacteristic_eq_of_hasPieceCoordinates (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hχ : g.HasEulerCharacteristic x χ) : eulerCharacteristic S = χ := by
  have := g.t2Space_space
  obtain ⟨P, hsides, hV, -⟩ := h.exists_cell_presentation hoct
  rw [eulerCharacteristic_eq_eulerNumber P]
  refine HasEulerCharacteristic.unique g ?_ hχ
  have hx := g.arcSum_eq_of_hasPieceCoordinates h
  obtain ⟨m, hm⟩ := g.two_dvd_sum_arcSum hx
  have hA : ∑ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), P.sides i =
      ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
    rw [hsides, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [arcSum, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_mul, sum_arcNumber_eq_pieceSides]
    rw [mul_comm]
  have hF : Fintype.card (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) = ∑ p, x p := by
    simp [Fintype.card_sigma, Fintype.sum_prod_type]
  have hw := h.surfaceWeight_eq_coordinateWeight hrev hV
  have hm' : (∑ t, ∑ a, ∑ b, (arcSum x (t, a) b : ℤ)) = 2 * m := by exact_mod_cast hm
  rw [Surface.PolygonPresentation.eulerNumber, hA, hF, hm, hw, HasEulerCharacteristic,
    eulerTwice, hm']
  push_cast
  omega

/-- **A torus in piece coordinates**: connected, orientable and of Euler characteristic zero. -/
theorem nonempty_homeomorph_torus_of_hasPieceCoordinates (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hconn : IsConnected S) (hor : Canon.IsOrientableManifold 2 S)
    (hχ : g.HasEulerCharacteristic x 0) : Nonempty (S ≃ₜ Circle × Circle) := by
  have : CompactSpace S := NormalSurfaces.compactSpace_of_hasPieceCoordinates h hoct
  have : ConnectedSpace S := Subtype.connectedSpace hconn
  have hint : Canon.manifoldInterior 2 S = univ := eq_univ_of_forall fun z => by
    obtain ⟨e, he⟩ := NormalSurfaces.exists_planeChart_of_hasPieceCoordinates h z
    exact ⟨e.symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, he, mem_univ _⟩
  obtain ⟨γ, hγ, hπ⟩ := hor.exists_surfaceGroup hint
  obtain rfl : γ = 1 := by
    have h0 := eulerCharacteristic_eq_of_hasPieceCoordinates h hrev hoct hχ
    rw [AlgebraicTopology.eulerCharacteristic_eq_other, hγ.eulerCharacteristic_eq] at h0
    omega
  obtain ⟨z⟩ := (inferInstance : Nonempty S)
  obtain ⟨d⟩ := hπ z
  obtain ⟨T⟩ := Canon.CharacterVariety.nonempty_mulEquiv_orientableWord_one
  let ψ := d.trans T
  have : Nontrivial (FundamentalGroup S z) := ψ.toEquiv.nontrivial
  exact TorusTheorem.nonempty_homeomorph_torus_of_commute hor hint (x := z) fun a b =>
    ψ.injective ((map_mul ψ a b).trans ((mul_comm _ _).trans (map_mul ψ b a).symm))

end LowDimensionalTopology.Tower
