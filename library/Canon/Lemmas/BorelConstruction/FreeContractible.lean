/-
The Borel construction of a free space.
-/
import Canon.Lemmas.BorelConstruction.Homotopy
import Mathlib.Topology.Homotopy.Contractible

/-!
# The Borel construction of a free space

When a `G`-space `D` has a continuous equivariant map `s : D → G` and retracts equivariantly, up to
homotopy, onto the orbit `d ↦ s d • d₀` of a point, the Borel construction `EG ×_G D` has the
homotopy type of `EG`, so it is contractible.

## Main results

* `BorelChart.contractibleSpace_of_equivariant`.
-/

open MilnorJoin MulAction Set Topology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : Type}
  [TopologicalSpace D] [MulAction G D] [ContinuousSMul G D]

/-- The point of `EG` of a class, translated by the map to `G`. -/
noncomputable def translatePoint (s : C(D, G)) (hs : ∀ (g : G) d, s (g • d) = g * s d) :
    C(borelSpace G D, Point G) where
  toFun := Quot.lift (fun p => (s p.2)⁻¹ • p.1) fun p q ⟨g, h⟩ => by
    subst h
    change (s p.2)⁻¹ • p.1 = (s (g • p.2))⁻¹ • g • p.1
    rw [hs, mul_inv_rev, mul_smul, inv_smul_smul]
  continuous_toFun := continuous_quot_lift _
    ((s.continuous.comp continuous_snd).inv.smul continuous_fst)

/-- **The Borel construction of a free space is contractible.**  The map `F` is an equivariant
homotopy from `d ↦ s d • d₀` to the identity. -/
theorem contractibleSpace_of_equivariant (s : C(D, G)) (hs : ∀ (g : G) d, s (g • d) = g * s d)
    (d₀ : D) (h₀ : s d₀ = 1) (F : C(unitInterval × D, D))
    (hF : ∀ (g : G) t d, F (t, g • d) = g • F (t, d)) (hF₀ : ∀ d, F (0, d) = s d • d₀)
    (hF₁ : ∀ d, F (1, d) = d) : ContractibleSpace (borelSpace G D) := by
  let Φ : C(Point G, borelSpace G D) :=
    ⟨fun e => BorelConstruction.mk e d₀, continuous_mk.comp (continuous_id.prodMk continuous_const)⟩
  let f₀ : C(D, D) := ⟨fun d => F (0, d), by fun_prop⟩
  have hΦ : Φ.comp (translatePoint s hs) = mapSpace f₀ fun g d => hF g 0 d := by
    ext y
    obtain ⟨e, d, rfl⟩ := exists_mk y
    change BorelConstruction.mk ((s d)⁻¹ • e) d₀ = BorelConstruction.mk e (F (0, d))
    rw [hF₀, ← mk_smul_smul (s d) ((s d)⁻¹ • e), smul_inv_smul]
  have hΨ : (translatePoint s hs).comp Φ = ContinuousMap.id (Point G) :=
    ContinuousMap.ext fun e => by
      change (s d₀)⁻¹ • e = e
      rw [h₀, inv_one, one_smul]
  have hid : mapSpace (G := G) (ContinuousMap.id D) (fun _ _ => rfl) =
      ContinuousMap.id (borelSpace G D) := by
    ext y
    obtain ⟨e, d, rfl⟩ := exists_mk y
    rfl
  exact ContinuousMap.HomotopyEquiv.contractibleSpace
    (⟨translatePoint s hs, Φ, by
      rw [hΦ, ← hid]
      exact homotopic_mapSpace F hF _ _ (fun _ => rfl) hF₁, by rw [hΨ]⟩ :
      ContinuousMap.HomotopyEquiv (borelSpace G D) (Point G))

end BorelChart
