import Canon.Lemmas.Braid.Homological.Conf.StandardEights

/-!
# The functionals of the rays at `t = -q⁻¹`

For a set `J` of `n` of the standard punctures, the pairing with the translates of the rays below
them, in increasing order, is read in a commutative ring with a unit `u` by `q ↦ u`, `t ↦ -u⁻¹`.
On the torus of figure eights its value is the product over the pairs of punctures of `-u` for the
left and `1` for the right one, and zero when a pair has none or both.

## Main definitions and results

* `Braid.Config.specialise u`: the ring homomorphism from the group ring of `q` and `t`.
* `Braid.Config.rayFunctional`: the functional of a set of punctures.
* `Braid.Config.rayFunctional_torus`: its value on the torus of figure eights.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

namespace Braid.Config

section Specialise

variable {Λ : Type*} [CommRing Λ] (u : Λˣ)

/-- The character `q ↦ u`, `t ↦ -u⁻¹` of the covering transformations. -/
def deckChar : Multiplicative (Fin 2 → ℤ) →* Λ where
  toFun a := ((u ^ a.toAdd 0 * (-u⁻¹) ^ a.toAdd 1 : Λˣ) : Λ)
  map_one' := by simp
  map_mul' a b := by
    rw [← Units.val_mul, toAdd_mul, Pi.add_apply, Pi.add_apply, zpow_add, zpow_add]
    exact congrArg Units.val (mul_mul_mul_comm _ _ _ _)

/-- The group ring of the covering transformations at `q = u`, `t = -u⁻¹`. -/
noncomputable def specialise : MonoidAlgebra ℤ (Multiplicative (Fin 2 → ℤ)) →ₐ[ℤ] Λ :=
  MonoidAlgebra.lift ℤ Λ _ (deckChar u)

/-- The value of a monomial. -/
theorem specialise_single (a : Multiplicative (Fin 2 → ℤ)) (k : ℤ) :
    specialise u (MonoidAlgebra.single a k) =
      k * ((u ^ a.toAdd 0 * (-u⁻¹) ^ a.toAdd 1 : Λˣ) : Λ) := by
  rw [specialise, MonoidAlgebra.lift_single, zsmul_eq_mul]
  rfl

end Specialise

variable {Λ : Type*} [CommRing Λ] {d n : ℕ}

/-- **The functional of a set of punctures**: the pairing with the rays below them in increasing
order, at `q = u`, `t = -u⁻¹`; zero on sets of another size. -/
noncomputable def rayFunctional (u : Λˣ)
    (ε : relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n
      →ₗ[ℤ] ℤ) (J : Finset (Fin d))
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) : Λ :=
  if h : J.card = n then
    let S := (raySlots (J.orderEmbOfFin h) (J.orderEmbOfFin h).injective).toSlotData
    specialise u (S.chart.pairing ℤ ε S.translatesLocallyFinite y)
  else 0

/-- A monotone surjection of `Fin n` is the identity. -/
theorem eq_self_of_monotone_surjective {f : Fin n → Fin n} (hf : Monotone f) (hs : Surjective f)
    (k : Fin n) : f k = k :=
  congrFun ((hf.strictMono_of_injective (Finite.injective_iff_surjective.2 hs)).range_inj
    strictMono_id |>.1 (by rw [hs.range_eq, range_id])) k

/-- **The value on the torus of figure eights.** -/
theorem rayFunctional_torus {m : ℕ}
    {ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) →ₗ[ℤ] ℤ}
    (hε : ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) = 1)
    (u : Λˣ) (T : C(Manifold.FlatTorus (m + 1),
      LogCover.Total (funs (P := standardPunctures (2 * (m + 1))) (n := m + 1))))
    (hT : ∀ x, LogCover.proj (T x) = (standardEights (m + 1)).torus x)
    (h0 : LogCover.log (T 0) 0 = (standardEights (m + 1)).prodLogAt 0)
    (h1 : LogCover.log (T 0) 1 = (standardEights (m + 1)).sepLogAt 0)
    (J : Finset (Fin (2 * (m + 1)))) (hJ : J.card = m + 1) :
    rayFunctional u ε J ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) =
      ∏ j : Fin (m + 1),
        if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * (m + 1))) ∈ J then
          (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) ∈ J then 0 else -(u : Λ))
        else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) ∈ J then 1 else 0 := by
  classical
  let e := J.orderEmbOfFin hJ
  obtain ⟨hhit, hmiss⟩ :=
    EightData.pairing_torus hε (standardEights (m + 1)) e e.injective T hT h0 h1
  rw [rayFunctional, dif_pos hJ]
  dsimp only
  have hmem : ∀ x, x ∈ J ↔ ∃ k, e k = x := fun x => by
    rw [← Finset.mem_coe, ← J.range_orderEmbOfFin hJ, mem_range]
  by_cases hall : ∀ i : Fin (m + 1), ∃ k, (e k : ℕ) / 2 = i
  · -- one puncture in each pair, in the order of the pairs
    let f : Fin (m + 1) → Fin (m + 1) := fun k => ⟨(e k : ℕ) / 2, by omega⟩
    have hf : ∀ k, f k = k := eq_self_of_monotone_surjective
      (fun a b hab => Nat.div_le_div_right (Fin.le_iff_val_le_val.1 (e.monotone hab)))
      fun i => (hall i).imp fun k hk => Fin.ext hk
    have hin : ∀ k, (standardEights (m + 1)).InPair k (e k) := fun k =>
      (inPair_standardEights_iff k (e k)).2 (congrArg Fin.val (hf k))
    rw [hhit hin, specialise_single, leftCount_standardEights _ hin]
    have hfactor : ∀ j : Fin (m + 1),
        (if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * (m + 1))) ∈ J then
          (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) ∈ J then 0 else -(u : Λ))
        else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) ∈ J then 1 else 0) =
        if Even (e j : ℕ) then -(u : Λ) else 1 := by
      intro j
      have hj : (e j : ℕ) / 2 = j := congrArg Fin.val (hf j)
      have huniq : ∀ x ∈ J, (x : ℕ) / 2 = j → x = e j := fun x hx hxj => by
        obtain ⟨k, rfl⟩ := (hmem x).1 hx
        rw [show k = j from (hf k).symm.trans (Fin.ext hxj)]
      by_cases hev : Even (e j : ℕ)
      · have he : (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * (m + 1))) = e j := Fin.ext (by
          rw [Nat.even_iff] at hev
          show 2 * (j : ℕ) = e j
          omega)
        rw [if_pos hev, if_pos ((hmem _).2 ⟨j, he.symm⟩), if_neg fun h => ?_]
        have := congrArg Fin.val
          ((huniq _ h (by show (2 * (j : ℕ) + 1) / 2 = j; omega)).trans he.symm)
        simp at this
      · have ho : (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) = e j := Fin.ext (by
          rw [Nat.not_even_iff] at hev
          show 2 * (j : ℕ) + 1 = e j
          omega)
        rw [if_neg hev, if_neg fun h => ?_, if_pos ((hmem _).2 ⟨j, ho.symm⟩)]
        have := congrArg Fin.val ((huniq _ h (by show 2 * (j : ℕ) / 2 = j; omega)).trans ho.symm)
        simp at this
    rw [Finset.prod_congr rfl fun j _ => hfactor j, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    simp [neg_pow (u : Λ)]
  · -- a pair without a ray
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [hmiss ⟨i, fun k hk => hi k ((inPair_standardEights_iff i (e k)).1 hk)⟩, map_zero]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [if_neg fun h => ?_, if_neg fun h => ?_]
    · obtain ⟨k, hk⟩ := (hmem _).1 h
      exact hi k (by rw [hk]; show (2 * (i : ℕ) + 1) / 2 = i; omega)
    · obtain ⟨k, hk⟩ := (hmem _).1 h
      exact hi k (by rw [hk]; show 2 * (i : ℕ) / 2 = i; omega)

end Braid.Config
