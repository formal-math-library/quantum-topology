/-
Proof that Milnor's numbers modulo their indeterminacy do not depend on the choices.
-/
import Canon.Bridge.Proofs.Knot.TubeTransition
import Canon.Knot.MilnorMu.Statements
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.TorusHom
import Canon.Lemmas.Knot.MilnorLinkGroup
import Canon.Lemmas.Knot.MilnorMuDivisibility

/-!
# Milnor's invariants are well defined

Two peripheral systems of one link differ, after their base points are joined by a path, by one
conjugation for each component: the tubes of a component have homotopic boundary tori in the
complement of the link. The meridians, inverted, freely generate the abelianised group, and the
tori carry the second homology, so Milnor's presentation of the nilpotent quotients holds and
conjugate systems give congruent Magnus coefficients.
-/

open Metric Set

namespace Knot

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A word read from left to right in the meridians is the inverse of the word in the inverted
meridians. -/
theorem unop_lift_op {ι G : Type*} [Group G] (mer : ι → G) (w : FreeGroup ι) :
    (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop =
      (FreeGroup.lift (fun i => (mer i)⁻¹) w)⁻¹ := by
  have h : FreeGroup.lift (fun i => MulOpposite.op (mer i)) =
      (MulEquiv.inv' G).toMonoidHom.comp (FreeGroup.lift fun i => (mer i)⁻¹) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    simp [MulEquiv.inv']
  rw [h]
  simp [MulEquiv.inv']

/-- The condition on Milnor's words in terms of the inverted meridians and longitudes. -/
theorem inv_mul_mem_of_milnorWord {ι G : Type*} [Group G] {Γ : Subgroup G} [Γ.Normal]
    (mer lon : ι → G) {w : FreeGroup ι} {j : ι}
    (h : (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop⁻¹ * lon j ∈ Γ) :
    (FreeGroup.lift (fun i => (mer i)⁻¹) w)⁻¹ * (lon j)⁻¹ ∈ Γ := by
  rw [unop_lift_op, inv_inv] at h
  rw [← mul_inv_rev]
  exact Γ.inv_mem (Subgroup.Normal.mem_comm ‹Γ.Normal› h)

/-- Two peripheral systems of one link differ, after a path joins their base points, by one
conjugation for each component. -/
theorem IsPeripheralSystem.exists_conj {x x' : ↥(⋃ j, range (L j))ᶜ}
    {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x}
    {mer' lon' : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x'}
    (h : IsPeripheralSystem L mer lon) (h' : IsPeripheralSystem L mer' lon') (p : Path x' x) :
    ∃ g : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x, ∀ i,
      FundamentalGroup.fundamentalGroupMulEquivOfPath p (mer' i) = g i * mer i * (g i)⁻¹ ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath p (lon' i) =
          g i * lon i * (g i)⁻¹ := by
  refine Classical.axiomOfChoice
    (r := fun i g => FundamentalGroup.fundamentalGroupMulEquivOfPath p (mer' i) =
      g * mer i * g⁻¹ ∧ FundamentalGroup.fundamentalGroupMulEquivOfPath p (lon' i) =
      g * lon i * g⁻¹) fun i => ?_
  obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar, hmer, hlon⟩ := h i
  obtain ⟨ν', hν', hd', θ', γ', hθ', hcore', hpar', hmer', hlon'⟩ := h' i
  have hsub : ∀ {ρ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (∀ j, j ≠ i → Disjoint (range ρ) (range (L j))) →
        range ρ ∩ ⋃ j, range (L j) ⊆ range (L i) := by
    rintro ρ hρ y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (Set.disjoint_left.1 (hρ j hji) hy)
  obtain ⟨H⟩ := IsPositiveTube.homotopic_boundaryTori (subset_iUnion (fun j => range (L j)) i)
    hν hν' (hsub hd) (hsub hd') (T := hν.isTube.linkTorus hd) (T' := hν'.isTube.linkTorus hd')
    (fun _ => rfl) (fun _ => rfl) θ θ' hθ hθ' (fun t => (hcore t).symm.trans (hcore' t))
    hpar hpar'
  refine ⟨FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (γ.symm.trans ((H.evalAt (1, 1)).trans (γ'.trans p)))), ?_⟩
  rw [← hmer, ← hlon, ← hmer', ← hlon']
  constructor <;>
  · rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj γ, MulAut.conj_apply]

/-- The indeterminacy of Milnor's number of a tame link and the number modulo it do not depend
on the choices.

Route: the tubes of one component are compared through their transition map
(`IsPositiveTube.homotopic_boundaryTori`), in place of the uniqueness of tubular neighbourhoods;
the presentation of the nilpotent quotients by meridians with the relations
`[x_i, w_i]`, due to Chen and Milnor (`FreeGroup.comap_lowerCentralSeries_le_milnorRelations`), is
got from the second homology of the complement (`IsPeripheralSystem.hasTorusLifting`) in place of
Wirtinger's presentation; Magnus's theorem on the lower central series is
`FreeGroup.lowerCentralSeries_le_magnusCongruenceSubgroup`; the congruences are Milnor's
(`FreeGroup.milnor_congruence`). -/
theorem milnorMu_well_defined_proved {m : ℕ}
    (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_hL : IsTameLink L)
    (I : List (Fin m)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin m → FreeGroup (Fin m)) (hw : IsMilnorWords L q w) (hw' : IsMilnorWords L q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] := by
  obtain ⟨x, mer, lon, hsys, hcond⟩ := hw
  obtain ⟨x', mer', lon', hsys', hcond'⟩ := hw'
  have := isPathConnected_iff_pathConnectedSpace.1 hsys.isPathConnected_compl
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x' x)
  obtain ⟨g, hg⟩ := hsys.exists_conj hsys' (PathConnectedSpace.somePath x' x)
  refine milnorDelta_eq_and_milnorMu_modEq w w' hI fun d u j hu => ?_
  have hlen : I.length = u.length + 1 := by simp [hu]
  rw [hu]
  refine FreeGroup.milnor_congruence_of_conj (l := fun i => (lon i)⁻¹)
    (f' := e.toMonoidHom.comp (FreeGroup.lift fun i => (mer' i)⁻¹))
    (l' := fun i => e (lon' i)⁻¹) (g := g) hsys.bijective_abelianization hsys.hasTorusLifting
    (fun i => ?_) (N := q - 1) (N' := q' - 1)
    (fun i => inv_mul_mem_of_milnorWord mer lon (hcond i)) (fun i => ?_) d u j (by omega)
    (by omega)
  · simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MulEquiv.coe_toMonoidHom, map_inv]
    rw [(hg i).1, (hg i).2]
    exact ⟨by group, by group⟩
  · have h1 := Subgroup.mem_map_of_mem e.toMonoidHom
      (inv_mul_mem_of_milnorWord mer' lon' (hcond' i))
    rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv] at h1
    exact Subgroup.lowerCentralSeries_mono _ le_top h1

end Knot
