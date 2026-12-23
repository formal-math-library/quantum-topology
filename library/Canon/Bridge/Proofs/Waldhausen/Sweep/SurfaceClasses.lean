/-
Circle maps and loops of a surface of higher genus.
-/
import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Lemmas.Manifold3.Sweep.SuperlevelExtension
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Circle maps and loops of a surface of higher genus

A surface of genus `g` carries four maps to the circle of which no non-zero integral combination
lifts, when `2 ≤ g`.  For `1 ≤ g` its fundamental group is not free, since the relation of the
loops forbids a lift to the dihedral group of order eight of the map that reads the first handle
modulo two; so some essential loop dies in any space with free fundamental group.

## Main results

* `WaldhausenSphere.Sweep.exists_four_circleMaps`
* `WaldhausenSphere.Sweep.not_isFreeGroup_of_homeomorph`
* `WaldhausenSphere.Sweep.exists_essential_loop`
-/

open Set Function Topology Canon Manifold3.Sweep
open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity
open scoped Manifold Real unitInterval

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The zero set of a splitting of genus `g` is the standard surface. -/
theorem nonempty_homeomorph_of_hasGenus {N : Type} [TopologicalSpace N] {h : N → ℝ} {g : ℕ}
    (hg : HasGenus h g) : Nonempty ({x // h x = 0} ≃ₜ HandlebodyProfile.Surface g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hg
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain ⟨k⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  exact ⟨(e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans k.symm⟩

/-- Integral combinations of the turns of circle maps vanish when the combination lifts. -/
theorem sum_mul_eq_zero_of_hasLift {X : Type} [TopologicalSpace X] {e : Fin 4 → C(X, Circle)}
    {x : X} {a : Fin 4 → ℝ} {ha : ∀ j, Circle.exp (a j) = e j x} {n : Fin 4 → ℤ}
    (hn : HasLift (combination (fun j => ⇑(e j)) n) univ) (z : AbelianizedFundamentalGroup X x) :
    ∑ j, (n j : ℝ) * circleTurns (e j) x (a j) (ha j) z = 0 := by
  obtain ⟨θ, hθ, hθe⟩ := hn
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  choose L hL hL0 using fun j => Circle.isCoveringMap_exp.exists_path_lifts
    ((e j).comp q.toContinuousMap) (a j) (by simp [ha])
  have hturn : ∀ j, circleTurns (e j) x (a j) (ha j) (abelianizedClass ⟦q⟧) = L j 1 - L j 0 :=
    fun j => by
      rw [hL0 j]
      exact circleTurns_abelianizedClass (e j) x (a j) (ha j) q (L j) (hL0 j)
        fun t => congrFun (hL j) t
  simp only [hturn, mul_sub, Finset.sum_sub_distrib]
  have hθc : Continuous θ := continuousOn_univ.1 hθ
  obtain ⟨k, hk⟩ := exists_eq_add_of_isPreconnected
    (g := fun t => ∑ j, (n j : ℝ) * L j t) (g' := fun t => θ (q t)) isPreconnected_univ
    (by fun_prop) (by fun_prop) fun t _ => by
      have hsum : ∀ v : Fin 4 → ℝ, Circle.exp (∑ j, v j) = ∏ j, Circle.exp (v j) := fun v => by
        simp [Fin.sum_univ_four, Fin.prod_univ_four]
      rw [hθe _ (mem_univ _), hsum, combination]
      exact Finset.prod_congr rfl fun j _ =>
        (Circle.exp_intCast_mul _ _).trans (congrArg (· ^ n j) (congrFun (hL j) t))
  have h0 := hk 0 (mem_univ _)
  have h1 := hk 1 (mem_univ _)
  simp only [Path.source, Path.target] at h0 h1
  rw [h0, h1, sub_self]

/-- On a surface of genus at least two four circle maps are independent modulo lifts. -/
theorem exists_four_circleMaps {X : Type} [TopologicalSpace X] {g : ℕ} (hg : 2 ≤ g)
    (φ : X ≃ₜ HandlebodyProfile.Surface g) :
    ∃ e : Fin 4 → X → Circle, (∀ j, Continuous (e j)) ∧
      ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ := by
  classical
  have : LocallyPathConnectedSpace (HandlebodyProfile.Surface g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hloc : ∀ p : HandlebodyProfile.Surface g,
      ∃ U : Set (HandlebodyProfile.Surface g), IsOpen U ∧ p ∈ U ∧ SimplyConnectedSpace U :=
    fun p => by
      obtain ⟨U, -, hU, hpU, hs⟩ :=
        exists_isOpen_isSimplyConnected_subset (𝓡 2) p univ Filter.univ_mem
      exact ⟨U, hU, hpU, hs.simplyConnectedSpace⟩
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := HandlebodyProfile.Surface g)
  -- the values on the first two handles pick out the four maps
  let one : ℕ → ℕ → Multiplicative ℤ := fun i k => Multiplicative.ofAdd (if k = i then 1 else 0)
  choose F hF using fun j : Fin 4 => StandardSurface.exists_commHom (g := g)
    (![one 0, 1, one 1, 1] j) (![1, one 0, 1, one 1] j)
  choose e a ha he using fun j => CircleMaps.exists_circleMap hloc (StandardSurface.base g)
    (Abelianization.lift (F j)).toAdditiveLeft
  refine ⟨fun j => e j ∘ φ, fun j => (e j).continuous.comp φ.continuous, fun n hn hl => hn ?_⟩
  have hl' : HasLift (combination (fun j => ⇑(e j)) n) univ := by
    obtain ⟨θ, hθ, hθe⟩ := hl
    refine ⟨θ ∘ φ.symm, hθ.comp φ.symm.continuous.continuousOn (mapsTo_univ _ _),
      fun y _ => (hθe _ (mem_univ _)).trans ?_⟩
    simp [combination]
  have hz : ∀ w, ∑ j, (n j : ℝ) * ((F j w).toAdd : ℝ) = 0 := fun w => by
    have h := sum_mul_eq_zero_of_hasLift (ha := ha) hl' (abelianizedClass w)
    simp only [he] at h
    have key : ∀ j, (Abelianization.lift (F j)).toAdditiveLeft (abelianizedClass w) =
        (F j w).toAdd := fun j => rfl
    simp only [key, mul_left_comm _ (2 * π), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  have hx0 := hz ((StandardSurface.loops g).x 0)
  have hs0 := hz ((StandardSurface.loops g).s 0)
  have hx1 := hz ((StandardSurface.loops g).x 1)
  have hs1 := hz ((StandardSurface.loops g).s 1)
  simp only [(hF _ 0 (by omega)).1, (hF _ 0 (by omega)).2, (hF _ 1 (by omega)).1,
    (hF _ 1 (by omega)).2, Fin.sum_univ_four] at hx0 hs0 hx1 hs1
  simp [one] at hx0 hs0 hx1 hs1
  funext j
  fin_cases j <;> simp_all

/-- Reading a rotation or reflection of the square modulo two. -/
def dihedralParity : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (i.cast, 0)
    | .sr i => Multiplicative.ofAdd (i.cast, 1)
  map_one' := rfl
  map_mul' := by decide

/-- Every parity is that of an element of the dihedral group. -/
theorem surjective_dihedralParity : Surjective dihedralParity := by decide

/-- An element of trivial parity is central. -/
theorem commute_of_dihedralParity_eq_one {a : DihedralGroup 4} (ha : dihedralParity a = 1)
    (b : DihedralGroup 4) : a * b = b * a := by
  revert b a
  decide

/-- Two elements of the parities `(1, 0)` and `(0, 1)` do not commute. -/
theorem dihedralParity_ne_of_commute {a b : DihedralGroup 4}
    (ha : dihedralParity a = Multiplicative.ofAdd (1, 0))
    (hb : dihedralParity b = Multiplicative.ofAdd (0, 1)) : b * a ≠ a * b := by
  revert b a
  decide

/-- The fundamental group of the standard surface of positive genus is not free. -/
theorem not_isFreeGroup_standardSurface {g : ℕ} (hg : 1 ≤ g) :
    ¬ IsFreeGroup
      (FundamentalGroup (HandlebodyProfile.Surface g) (StandardSurface.base g)) := by
  intro hfree
  set π₁ := FundamentalGroup (HandlebodyProfile.Surface g) (StandardSurface.base g)
  obtain ⟨f, hf⟩ := StandardSurface.exists_commHom (g := g)
    (fun k => if k = 0 then Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) else 1)
    (fun k => if k = 0 then Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) else 1)
  choose s hs using surjective_dihedralParity
  set ψ : π₁ →* DihedralGroup 4 := IsFreeGroup.lift fun i => s (f (IsFreeGroup.of i))
  have hψ : dihedralParity.comp ψ = f :=
    IsFreeGroup.ext_hom fun i => by simp [ψ, hs]
  have hval : ∀ w, dihedralParity (ψ w) = f w := fun w => DFunLike.congr_fun hψ w
  set P := StandardSurface.loops g
  have hlow : ∀ k, 1 ≤ k → k ≤ g →
      ψ (prefixProd P.y k) * (ψ (prefixProd P.x k))⁻¹ = ψ (P.y 0) * (ψ (P.x 0))⁻¹ := by
    intro k hk1 hkg
    induction k, hk1 using Nat.le_induction with
    | base => simp [prefixProd]
    | succ k hk ih =>
      have hs1 : dihedralParity (ψ (P.s k)) = 1 := by
        rw [hval, (hf k (by omega)).2, if_neg (by omega)]
      have hy : ψ (P.y k) = ψ (P.x k) := by
        simp only [Tuple.y, map_mul, map_inv]
        rw [commute_of_dihedralParity_eq_one hs1, mul_inv_cancel_right]
      rw [prefixProd_succ, prefixProd_succ, map_mul, map_mul, hy, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left, ih (by omega)]
  have h := hlow g hg le_rfl
  rw [show prefixProd P.y g = prefixProd P.x g from StandardSurface.relation_loops,
    mul_inv_cancel, eq_comm, mul_inv_eq_one] at h
  simp only [Tuple.y, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  refine dihedralParity_ne_of_commute ?_ ?_ h
  · rw [hval, (hf 0 hg).1, if_pos rfl]
  · rw [hval, (hf 0 hg).2, if_pos rfl]

/-- A space homeomorphic to a standard surface of positive genus has no free fundamental group. -/
theorem not_isFreeGroup_of_homeomorph {X : Type} [TopologicalSpace X] {g : ℕ} (hg : 1 ≤ g)
    (φ : X ≃ₜ HandlebodyProfile.Surface g) :
    ¬ IsFreeGroup (FundamentalGroup X (φ.symm (StandardSurface.base g))) := fun h =>
  not_isFreeGroup_standardSurface hg (by
    obtain ⟨c⟩ :=
      φ.symm.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv (StandardSurface.base g)
    have : IsFreeGroup
        (FundamentalGroup X (φ.symm.toHomotopyEquiv.toFun (StandardSurface.base g))) := h
    exact IsFreeGroup.ofMulEquiv c.symm)

/-- A map of a surface of positive genus to a space with free groups kills an essential loop. -/
theorem exists_essential_loop {X : Type} [TopologicalSpace X] {g : ℕ} (hg : 1 ≤ g)
    (φ : X ≃ₜ HandlebodyProfile.Surface g) {Y : Type} [TopologicalSpace Y]
    (hY : ∀ y : Y, IsFreeGroup (FundamentalGroup Y y)) (j : C(X, Y)) :
    ∃ γ : C(Circle, X), ¬ γ.Nullhomotopic ∧ (j.comp γ).Nullhomotopic := by
  obtain ⟨γ, -, hγ, hjγ⟩ := exists_circleMap_of_not_injective j
    (x := φ.symm (StandardSurface.base g)) fun hinj => not_isFreeGroup_of_homeomorph hg φ (by
      have := hY (j (φ.symm (StandardSurface.base g)))
      exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm)
  exact ⟨γ, hγ, hjγ⟩

end WaldhausenSphere.Sweep
