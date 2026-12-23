import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Finite
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Harish-Chandra pairs of finite groups

A finite group `K` that acts on a Lie algebra `𝔤` by automorphisms is a Harish-Chandra pair with
`𝔨 = 0`, and its modules are the `𝔤`-modules with a compatible action of `K`.

## Main results

* `ComplementaryLemmas.HarishChandraPair.lieAlgebra_eq_bot`: the Lie algebra of a finite group is zero.
* `ComplementaryLemmas.HarishChandraPair.ofFinite`: the pair of a finite group.
* `ComplementaryLemmas.HarishChandraPair.gkModuleOfFinite`: its modules.
* `ComplementaryLemmas.HarishChandraPair.trivial`: the pair `(𝔤, 1)`.
-/

noncomputable section

open HopfAlgebra LieAlgebra

namespace ComplementaryLemmas

variable {k : Type*} [Field k] {K : Type*} [Group K] [Finite K] {V : Type*} [AddCommGroup V]
  [Module k V]

/-- Every action of a finite group is differentiable, with derivative zero. -/
theorem RegularFunctions.hasDerivative_of_finite (S : RegularFunctions k K) (ρ : K → Module.End k V)
    {a : PointDerivation k S.Ring → Module.End k V} (ha : a 0 = 0) (ℓ : Module.Dual k V) :
    S.HasDerivative ρ a ℓ := fun v ↦ by
  obtain ⟨f, hf⟩ := S.exists_eval_eq fun κ ↦ ℓ (ρ κ v)
  refine ⟨f, hf, fun ξ ↦ ?_⟩
  rw [Subsingleton.elim ξ 0, ha, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]

namespace HarishChandraPair

variable {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The Lie algebra of a finite group is zero. -/
theorem lieAlgebra_eq_bot (P : HarishChandraPair k g K) : P.lieAlgebra = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (LieSubalgebra.mem_bot x).mpr ?_
  have h : P.lieEquiv.symm ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  rw [LieEquiv.symm_apply_eq, map_zero] at h
  exact congrArg Subtype.val h

/-- A finite group acting on `𝔤` by automorphisms, as a Harish-Chandra pair with `𝔨 = 0`. -/
def ofFinite (Ad : K →* (Module.End k g)ˣ)
    (h : ∀ κ (x y : g), (Ad κ : Module.End k g) ⁅x, y⁆ =
      ⁅(Ad κ : Module.End k g) x, (Ad κ : Module.End k g) y⁆) : HarishChandraPair k g K where
  regular := .ofFinite k K
  Ad := Ad
  map_lie := h
  lieAlgebra := ⊥
  lieEquiv :=
    { (0 : PointDerivation k (RegularFunctions.ofFinite k K).Ring →ₗ⁅k⁆
        (⊥ : LieSubalgebra k g)) with
      invFun := 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun x ↦ Subtype.ext ((LieSubalgebra.mem_bot _).mp x.2).symm }
  lieEquiv_adjoint _ _ := (map_zero _).symm
  exists_hasDerivative x hx := by
    obtain ⟨ℓ, hℓ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k x).mp hx)
    exact ⟨ℓ, hℓ, RegularFunctions.hasDerivative_of_finite _ _ (map_zero (ad k g)) ℓ⟩

variable (k g) in
/-- The pair `(𝔤, 1)` of the trivial group, with `𝔨 = 0`. -/
def trivial : HarishChandraPair k g Unit :=
  ofFinite 1 fun _ _ _ ↦ rfl

variable [LieRingModule g V] [LieModule k g V]

/-- A module over a pair with finite `K`: a `𝔤`-module with a compatible action of `K`. -/
def gkModuleOfFinite {P : HarishChandraPair k g K} (ρ : Representation k K V)
    (hρ : ∀ κ (x : g) (v : V), ρ κ ⁅x, v⁆ = ⁅(P.Ad κ : Module.End k g) x, ρ κ v⁆) :
    P.GKModule V where
  rep := ρ
  locallyFinite v := ⟨Submodule.span k (Set.range fun κ ↦ ρ κ v),
    Submodule.subset_span ⟨1, by simp⟩, FiniteDimensional.span_of_finite k (Set.finite_range _),
    fun κ ↦ Submodule.span_le.mpr fun _ ⟨κ', h⟩ ↦ Submodule.subset_span
      ⟨κ * κ', (congrArg (· v) (map_mul ρ κ κ')).trans (congrArg (ρ κ) h)⟩⟩
  hasDerivative := P.regular.hasDerivative_of_finite _ <| by
    rw [map_zero]
    exact map_zero (LieModule.toEnd k g V)
  rep_lie := hρ

end HarishChandraPair

end ComplementaryLemmas
