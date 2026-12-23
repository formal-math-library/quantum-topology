import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.DerivedMaps
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Derived maps between ordinary commutative rings

## Main results

* `ComplementaryLemmas.EInfinityRing.bijective_ofCommRingMap_comp_proj`: for commutative rings `R` and `S`,
  the maps `Q R → S` from the cofibrant replacement are the ring maps `R → S`.
-/

universe u

open DeltaGeneratedQuillen EInfinityRingSpace
open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}}

/-- The map of a filled ring to its base is onto. -/
theorem FilledRing.surjective_proj {A : EInfinityRingSpace P} (E : FilledRing A) :
    Function.Surjective E.proj.toContinuousMap := fun a => by
  obtain ⟨L, -, hL⟩ := E.hasCubeLifts_proj 0
    ⟨fun b => isEmptyElim b, continuous_iff_continuousAt.2 fun b => isEmptyElim b⟩ (.const _ a)
    fun b => isEmptyElim b
  exact ⟨L fun i => i.elim0, DFunLike.congr_fun hL _⟩

/-- A map from a filled ring to a discrete ring factors through the base. -/
theorem FilledRing.apply_eq_of_proj_eq {A B : EInfinityRingSpace P} [DiscreteTopology B.carrier]
    (E : FilledRing A) (f : Hom E.ring B) {x y : E.ring.carrier}
    (h : E.proj.toContinuousMap x = E.proj.toContinuousMap y) :
    f.toContinuousMap x = f.toContinuousMap y := by
  obtain ⟨γ, h₀, h₁, -⟩ := E.hasCubeLifts_proj.exists_lift_path
    (.const _ (E.proj.toContinuousMap x)) x y rfl h
  rw [← h₀, ← h₁]
  exact PreconnectedSpace.constant inferInstance (f.toContinuousMap.comp γ).continuous

/-- For ordinary commutative rings the maps from the cofibrant replacement are the ring maps. -/
theorem bijective_ofCommRingMap_comp_proj (R S : Type u) [CommRing R] [CommRing S] :
    Function.Bijective fun φ : R →+* S =>
      (ofCommRingMap P φ).comp (cofibrantReplacement (ofCommRing P R)).proj := by
  have : DiscreteTopology (ofCommRing P S).carrier := ⟨rfl⟩
  let E := cofibrantReplacement (ofCommRing P R)
  refine ⟨fun φ ψ h => RingHom.ext fun r => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := E.surjective_proj r
    exact congrArg (fun g => g.toContinuousMap x) h
  · choose s hs using E.surjective_proj
    let F : R → S := fun r => f.toContinuousMap (s r)
    have hF : ∀ x, F (E.proj.toContinuousMap x) = f.toContinuousMap x := fun x =>
      E.apply_eq_of_proj_eq f (hs _)
    have ops (O : Operad.{u}) (hO : O.IsEInfinity) (n : ℕ) : Nonempty (O.ops n) := by
      obtain ⟨e, -⟩ := hO.2 n
      exact ⟨e PUnit.unit⟩
    have hadd : ∀ {k : ℕ} (y : Fin k → R), F (∑ i, y i) = ∑ i, F (y i) := fun {k} y => by
      obtain ⟨o⟩ := ops _ P.isEInfinity_add k
      refine Eq.trans (congrArg F ?_) ((hF _).trans (f.isHom_add o fun i => s (y i)))
      exact ((E.proj.isHom_add o fun i => s (y i)).trans
        (congrArg (fun z : Fin k → R => ∑ i, z i) (funext fun i => hs (y i)))).symm
    have hmul : ∀ {k : ℕ} (y : Fin k → R), F (∏ i, y i) = ∏ i, F (y i) := fun {k} y => by
      obtain ⟨o⟩ := ops _ P.isEInfinity_mul k
      refine Eq.trans (congrArg F ?_) ((hF _).trans (f.isHom_mul o fun i => s (y i)))
      exact ((E.proj.isHom_mul o fun i => s (y i)).trans
        (congrArg (fun z : Fin k → R => ∏ i, z i) (funext fun i => hs (y i)))).symm
    refine ⟨{ toFun := F, map_one' := ?_, map_mul' := fun x y => ?_, map_zero' := ?_,
              map_add' := fun x y => ?_ }, hom_ext hF⟩
    · simpa using hmul (k := 0) Fin.elim0
    · simpa [Fin.prod_univ_two] using hmul ![x, y]
    · simpa using hadd (k := 0) Fin.elim0
    · simpa [Fin.sum_univ_two] using hadd ![x, y]

/-- There is no strict map of `E∞` ring spaces from the field with two elements to the real numbers
with their usual topology. -/
theorem isEmpty_hom_real (P : Operad.EInfinityPair.{0}) :
    IsEmpty (Hom (ofCommRing P (ZMod 2)) (ofTopologicalRing P ℝ)) := ⟨fun f => by
  have ops (O : Operad.{0}) (hO : O.IsEInfinity) (n : ℕ) : Nonempty (O.ops n) := by
    obtain ⟨e, -⟩ := hO.2 n
    exact ⟨e PUnit.unit⟩
  obtain ⟨a₀⟩ := ops _ P.isEInfinity_add 0
  obtain ⟨a₂⟩ := ops _ P.isEInfinity_add 2
  obtain ⟨m₀⟩ := ops _ P.isEInfinity_mul 0
  let F : ZMod 2 → ℝ := f.toContinuousMap
  have h₀ : F (∑ i : Fin 0, (Fin.elim0 i : ZMod 2)) = ∑ i : Fin 0, F (Fin.elim0 i) :=
    f.isHom_add a₀ Fin.elim0
  have h₁ : F (∏ i : Fin 0, (Fin.elim0 i : ZMod 2)) = ∏ i : Fin 0, F (Fin.elim0 i) :=
    f.isHom_mul m₀ Fin.elim0
  have h₂ : F (∑ i, ![1, 1] i) = ∑ i, F (![1, 1] i) :=
    f.isHom_add a₂ (![1, 1] : Fin 2 → ZMod 2)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty] at h₀ h₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₁] at h₂
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, h₀] at h₂
  norm_num at h₂⟩

end ComplementaryLemmas.EInfinityRing
