/-
Values of closed cochains on loops in a set.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.SingularCohomology.One

/-!
# Values of closed cochains on loops in a set

A loop is a map of the circle, and the value of a rational cochain on it is the value on the
simplex which runs it once.  On the closed cochains of a set it only depends on the homotopy class
of the loop in the set and it is multiplicative in powers; a set which retracts onto a loop has
its first cohomology read by that loop.

## Main definitions

* `CassonGordon.loopValue f`: the value on the loop `f`, as a functional.
* `CassonGordon.mapInto f hf`: a loop in a set as a map into it.

## Main results

* `CassonGordon.loopValue_eq_of_homotopic`, `CassonGordon.loopValue_zpow`.
* `CassonGordon.mem_coboundariesOn_of_loopValue_eq_zero`: sets of the type of a circle.
* `CassonGordon.mem_coboundariesOn_of_homotopic_id`: contractible sets.
* `CassonGordon.cocyclesOn_union_le`: two sets.
-/

open Set AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- The value of a cochain on a loop. -/
def loopValue (f : C(Circle, X)) : singularCochain X ℚ 1 →ₗ[ℚ] ℚ :=
  (LinearMap.proj (SingularSimplex.ofPath (Circle.loop 0 1))).comp (singularCochainMap ℚ ℚ 1 f)

/-- The value on a loop is the value on its simplex. -/
theorem loopValue_apply (f : C(Circle, X)) (η : singularCochain X ℚ 1) :
    loopValue f η = singularCochainMap ℚ ℚ 1 f η (SingularSimplex.ofPath (Circle.loop 0 1)) :=
  rfl

/-- The value of a pulled back cochain. -/
theorem loopValue_singularCochainMap {Y : Type} [TopologicalSpace Y] (g : C(Y, X))
    (f : C(Circle, Y)) (η : singularCochain X ℚ 1) :
    loopValue f (singularCochainMap ℚ ℚ 1 g η) = loopValue (g.comp f) η := by
  rw [loopValue_apply, loopValue_apply, singularCochainMap_comp]
  rfl

/-- The pull-back of a cochain closed on a set along a map into it is closed. -/
theorem singularCochainMap_mem_cocyclesB {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (hf : ∀ y, f y ∈ S) {k : ℕ} {η : singularCochain X ℚ k} (hη : η ∈ cocyclesOn S k) :
    singularCochainMap ℚ ℚ k f η ∈ singularCocyclesB ℚ Y ℚ k := by
  rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
  exact funext fun σ => (hη.singularCochainMap ℚ f) σ fun s => hf _

/-- The class on the circle of a cochain closed on a set, along a loop in it. -/
def loopClass (f : C(Circle, X)) (hf : ∀ z, f z ∈ S) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn S 1) : singularCohomologyB ℚ Circle ℚ 1 :=
  Submodule.Quotient.mk ⟨_, singularCochainMap_mem_cocyclesB f hf hη⟩

/-- The value is the number of the class. -/
theorem singularCohomologyOneCircle_loopClass (f : C(Circle, X)) (hf : ∀ z, f z ∈ S)
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn S 1) :
    singularCohomologyOneCircle ℚ ℚ (loopClass f hf hη) = loopValue f η :=
  singularCohomologyOneCircle_mk _

/-- A loop in a set as a map into it. -/
def mapInto {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (hf : ∀ y, f y ∈ S) : C(Y, S) :=
  ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk hf⟩

/-- The cocycle of the subspace. -/
theorem restrict_mem_cocyclesB {k : ℕ} {η : singularCochain X ℚ k} (hη : η ∈ cocyclesOn S k) :
    singularCochainMap ℚ ℚ k (subsetInclusion S) η ∈ singularCocyclesB ℚ S ℚ k :=
  singularCochainMap_mem_cocyclesB _ (fun y => y.2) hη

/-- The class of a loop factors through the subspace. -/
theorem map_mapInto_eq_loopClass (f : C(Circle, X)) (hf : ∀ z, f z ∈ S)
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn S 1) :
    singularCohomologyB.map ℚ ℚ 1 (mapInto f hf)
        (Submodule.Quotient.mk ⟨_, restrict_mem_cocyclesB hη⟩) = loopClass f hf hη := by
  rw [singularCohomologyB.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [coe_singularCocycleMap, ← LinearMap.comp_apply, ← singularCochainMap_comp]
  rfl

/-- **Loops which are homotopic in a set** have the same values on its closed cochains. -/
theorem loopValue_eq_of_homotopic {f f' : C(Circle, X)} (hf : ∀ z, f z ∈ S)
    (hf' : ∀ z, f' z ∈ S) (h : (mapInto f hf).Homotopic (mapInto f' hf'))
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn S 1) :
    loopValue f η = loopValue f' η := by
  rw [← singularCohomologyOneCircle_loopClass f hf hη, ← map_mapInto_eq_loopClass f hf hη,
    singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 h, map_mapInto_eq_loopClass f' hf' hη,
    singularCohomologyOneCircle_loopClass f' hf' hη]

/-- A power of a loop multiplies the values. -/
theorem loopValue_zpow (f : C(Circle, X)) (hf : ∀ z, f z ∈ S) (n : ℤ)
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn S 1) :
    loopValue (f.comp (Circle.zpowMap n)) η = n * loopValue f η := by
  have h := singularCohomologyOneCircle_map_zpow ℚ ℚ n (loopClass f hf hη)
  rw [singularCohomologyOneCircle_loopClass, zsmul_eq_mul] at h
  rw [← h, loopClass, singularCohomologyB.map_mk, singularCohomologyOneCircle_mk,
    coe_singularCocycleMap, loopValue_apply, singularCochainMap_comp]
  rfl

/-- A coboundary on a set has value zero on its loops. -/
theorem loopValue_eq_zero {f : C(Circle, X)} (hf : ∀ z, f z ∈ S) {η : singularCochain X ℚ 1}
    (hη : η ∈ coboundariesOn S 1) : loopValue f η = 0 := by
  obtain ⟨u, hu⟩ := mem_coboundariesOn_succ.1 hη
  rw [← singularCohomologyOneCircle_loopClass f hf (coboundariesOn_le_cocyclesOn S 1 hη),
    LinearEquiv.map_eq_zero_iff]
  refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨singularCochainMap ℚ ℚ 0 f u, funext fun σ => ?_⟩)
  have h := (hu.singularCochainMap ℚ f) σ fun s => hf _
  rw [map_sub, singularCochainMap_singularCoboundary, Pi.sub_apply, sub_eq_zero] at h
  exact h.symm

/-- **A set which retracts onto a loop**: a closed cochain of value zero is exact. -/
theorem mem_coboundariesOn_of_loopValue_eq_zero (f : C(Circle, X)) (hf : ∀ z, f z ∈ S)
    (r : C(S, Circle)) (h : ((mapInto f hf).comp r).Homotopic (ContinuousMap.id S))
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn S 1) (h0 : loopValue f η = 0) :
    η ∈ coboundariesOn S 1 := by
  rw [← singularCohomologyOneCircle_loopClass f hf hη, LinearEquiv.map_eq_zero_iff] at h0
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  exact mem_coboundariesOn_succ.2
    (exists_primitive_of_homotopy (mapInto f hf) r h hη (b := b) hb.symm)

/-- **A contractible set** has no cohomology of positive degree. -/
theorem mem_coboundariesOn_of_homotopic_id {x : S}
    (h : (ContinuousMap.const S x).Homotopic (ContinuousMap.id S)) {k : ℕ}
    {η : singularCochain X ℚ (k + 1)} (hη : η ∈ cocyclesOn S (k + 1)) :
    η ∈ coboundariesOn S (k + 1) := by
  have hmem := singularCochainMap_mem_cocyclesB ((subsetInclusion S).comp
    (ContinuousMap.const Unit x)) (fun _ => x.2) hη
  have : Subsingleton (singularCohomologyB ℚ Unit ℚ (k + 1)) :=
    subsingleton_singularCohomology_of_subsingleton ℚ Unit ℚ k.succ_ne_zero
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (@Subsingleton.elim (singularCohomologyB ℚ Unit ℚ (k + 1)) this (Submodule.Quotient.mk ⟨_, hmem⟩) 0))
  exact mem_coboundariesOn_succ.2 (exists_primitive_of_homotopy (ContinuousMap.const Unit x)
    (ContinuousMap.const S ()) h hη (b := b) hb.symm)

/-- **Two sets**: without second cohomology, and their intersection without first, the union has
no second cohomology. -/
theorem cocyclesOn_union_le {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hU2 : cocyclesOn U 2 ≤ coboundariesOn U 2) (hV2 : cocyclesOn V 2 ≤ coboundariesOn V 2)
    (h1 : cocyclesOn (U ∩ V) 1 ≤ coboundariesOn (U ∩ V) 1) :
    cocyclesOn (U ∪ V) 2 ≤ coboundariesOn (U ∪ V) 2 := fun φ hφ => by
  obtain ⟨a, ha⟩ := mem_coboundariesOn_succ.1 (hU2 (cocyclesOn_anti subset_union_left 2 hφ))
  obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 (hV2 (cocyclesOn_anti subset_union_right 2 hφ))
  refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hU hV hφ ha hb (h1 fun σ hσ => ?_)
  have h1 := ha σ fun s => (hσ s).1
  have h2 := hb σ fun s => (hσ s).2
  rw [map_sub]
  simp only [Pi.sub_apply] at h1 h2 ⊢
  linarith

end CassonGordon
