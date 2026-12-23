/-
The rescaled graph-like vectors as a basis of the lattice of links coloured by powers of `v`.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombPairing
import Canon.Bridge.Proofs.GilmerMasbaum.GraphVector
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Lemmas.GilmerMasbaum.LevelInduction
import Canon.Lemmas.GilmerMasbaum.SquareDvd

/-!
# The upper bound for the lattice

Over `O_p` a lattice of the state spaces of the standard handlebodies on which the probe pairings
are integral, that is closed under juxtaposition and holds for each comb a vector whose part from
the level of the comb on is its rescaled graph-like vector, has these vectors as a basis: by
induction on the level, an odd level being doubled in twice the genus.

## Main results

* `Canon.BHMVPlanar.exists_graphBasis_of_pairing`.
-/

noncomputable section

open Finset Module Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize)
open WRT (integralRing)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ} {δ : ℂ}

/-- **The upper bound.**  Integral probe pairings, juxtaposition and top vectors make the rescaled
graph-like vectors a basis of the lattice. -/
theorem exists_graphBasis_of_pairing (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    {R : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ] (TLCat.of δ k ⟶ TLCat.of δ n)}
    (hR : ∀ n k (D : PlanarMatching n k), R n k (TL.diagram δ D) = TL.diagram δ D.reflect)
    (hΦ : ∀ g : ℕ, ∃ Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ,
      (∀ a b : Fin g → ℕ, (∀ j, a j + b j ≤ 2 * m - 2) →
        ∀ (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
          (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)),
        Φ (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
          (probePoly A m).eval δ ^ g *
            TL.closureTrace (f ≫ TL.petalBand δ a b ≫ R 0 (petalSize b) f')) ∧
      ∀ x ∈ vLattice (integralRing (2 * m + 1) A) A g,
        ∀ y ∈ vLattice (integralRing (2 * m + 1) A) A g, Φ x y ∈ integralRing (2 * m + 1) A)
    (hJ : ∀ g : ℕ, 0 < g → ∃ J : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ]
        bhmvStateSpace ℂ A [g + g],
      (∀ x y : LollipopPath (2 * m - 1) m g,
        J (lollipopVector A hδ0 x) (lollipopVector A hδ0 y) =
          lollipopVector A hδ0 (x.append y)) ∧
      (∀ x : LollipopPath (2 * m - 1) m g,
        J (graphVector A hδ0 x) (graphVector A hδ0 x) = graphVector A hδ0 (x.append x)) ∧
      ∀ x ∈ vLattice (integralRing (2 * m + 1) A) A g,
        ∀ y ∈ vLattice (integralRing (2 * m + 1) A) A g,
          J x y ∈ vLattice (integralRing (2 * m + 1) A) A (g + g))
    (htri : ∀ (g : ℕ) (x : LollipopPath (2 * m - 1) m g),
      graphVector A hδ0 x - lollipopVector A hδ0 x ∈ Submodule.span ℂ (lollipopVector A hδ0 ''
        {y : LollipopPath (2 * m - 1) m g |
          y.stickLevel = x.stickLevel ∧ y.loopSum < x.loopSum}))
    (hT : ∀ (g : ℕ) (x : LollipopPath (2 * m - 1) m g),
      ∃ T ∈ vLattice (integralRing (2 * m + 1) A) A g,
        T - ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • graphVector A hδ0 x ∈ Submodule.span ℂ
          (lollipopVector A hδ0 ''
            {y : LollipopPath (2 * m - 1) m g | y.stickLevel < x.stickLevel}))
    (g : ℕ) :
    ∃ b : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]),
      (∀ x, b x = ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • graphVector A hδ0 x) ∧
      Submodule.span (integralRing (2 * m + 1) A) (Set.range b) =
        vLattice (integralRing (2 * m + 1) A) A g := by
  classical
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hAO := WRT.coe_mem_integralRing hp2 hord
  have hO := fun d (hd : d < 2 * m + 1) =>
    qInt_mem_of_mem (A := A) hm hord (O := integralRing (2 * m + 1) A) hAO (d := d) hd
  have hh : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hord.pow (by omega) rfl).ne_one (by omega : 1 < 2 * m + 1)).symm
  have hbasis : ∀ g, ∃ e : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]),
      ⇑e = lollipopVector A hδ0 := fun g => by
    obtain ⟨e, -, -, he, -⟩ := exists_lollipopBasis_span_eq (g := g) (R := (⊤ : Subring ℂ)) hm hord
      (Subring.mem_top _) (Subring.mem_top _) (fun _ _ => Subring.mem_top _) hδ hδ0
    exact ⟨e, funext he⟩
  choose e he using hbasis
  choose Φ hform hΦO using hΦ
  have hdiag : ∀ g i j, Φ g (e g i) (e g j) = if i = j then combWeight A hδ0 i else 0 :=
    fun g i j => by
      rw [he]
      exact apply_lollipopVector_of_probe hm hord hδ hδ0 hR (hform g) i j
  refine GilmerMasbaum.exists_basis_of_levels _ hh (Φ g) (e g) (hdiag g) LollipopPath.stickLevel
    LollipopPath.loopSum LollipopPath.exponent (G := graphVector A hδ0)
    (fun t => by rw [he]; exact htri g t) LollipopPath.sum_exponents_level
    (fun t => exists_unit_eq_combWeight t hm hord hδ hδ0 hO hAO) _ (hΦO g)
    (fun t => by rw [he]; exact hT g t) fun t ht hbt x hx hx0 => ?_
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp [LollipopPath.stickLevel] at ht
  obtain ⟨J, hJe, hJG, hJL⟩ := hJ g hg
  obtain ⟨T, hTL, hTt⟩ := hT (g + g) (t.append t)
  refine GilmerMasbaum.exists_eq_mul_of_double _ hh (Φ g) (e g) LollipopPath.stickLevel (Φ (g + g))
    (e (g + g)) LollipopPath.stickLevel
    (fun u v huv => by rw [hdiag, if_neg huv]) J LollipopPath.append
    (fun i j => by rw [he, he, hJe]) (fun i j => LollipopPath.stickLevel_append i j)
    (fun i j i' j' => ?_) _ _ (hΦO g) (hΦO (g + g)) hJL
    (fun D hD o ho h => WRT.exists_eq_one_sub_mul_of_mul_self hord hD ho h) hbt hTL
    (C := t.stickLevel) ?_ hx hx0
  · rw [hdiag, hdiag, hdiag]
    by_cases hi : i = i'
    · by_cases hj : j = j'
      · subst hi hj
        rw [if_pos rfl, if_pos rfl, if_pos rfl, combWeight_append i j hm hord hδ hδ0 hO]
      · rw [if_neg fun e => hj (i.append_inj j e).2, if_neg hj, mul_zero]
    · rw [if_neg fun e => hi (i.append_inj j e).1, if_neg hi, zero_mul]
  · rw [LollipopPath.stickLevel_append] at hTt
    rw [he, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul,
      hJG, ← mul_inv, ← mul_inv, mul_comm (1 - (A : ℂ) ^ 2), show
        (1 - (A : ℂ) ^ 2) ^ t.exponent * (1 - (A : ℂ) ^ 2) * (1 - (A : ℂ) ^ 2) ^ t.exponent =
          (1 - (A : ℂ) ^ 2) ^ (t.append t).exponent by
        rw [LollipopPath.exponent_append_self t ht]; ring]
    exact hTt

end Canon.BHMVPlanar

end
