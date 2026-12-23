import Canon.AlgebraicTopology.ClassifyingSpace.PL.BPL
import Canon.AlgebraicTopology.ClassifyingSpace.PL.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Homotopy.Contractible

universe u

noncomputable section

namespace ClassifyingSpacePLSanity

open Bundle Manifold Metric

/-- Every real-valued map is homotopic to the constant map `0`, by `(t, x) ↦ t • f x`. -/
theorem homotopic_const_zero_real {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) :
    (ContinuousMap.const X (0 : ℝ)).Homotopic f :=
  ⟨{ toFun := fun p => (p.1 : ℝ) * f p.2
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by
       simp only [Set.Icc.coe_zero, zero_mul, ContinuousMap.const_apply]
     map_one_left := fun x => by
       simp only [Set.Icc.coe_one, one_mul] }⟩

/-- The composite of two bundle maps, covering the composite of their base maps. -/
def mapComp {n : ℕ} {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {ξ : EuclideanBundle n X} {η : EuclideanBundle n Y}
    {ζ : EuclideanBundle n Z} (ψ : η.Map ζ) (φ : ξ.Map η) : ξ.Map ζ where
  base := ψ.base.comp φ.base
  toFun := ψ.toFun.comp φ.toFun
  bijOn x := (ψ.bijOn (φ.base x)).comp (φ.bijOn x)

/-- `ℝⁿ⁺¹ ≅ ℝⁿ × ℝ`, by a linear isomorphism of spaces of the same dimension. -/
def euclideanSuccHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin n) × ℝ :=
  (ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_self])).toHomeomorph

/-- The point, with the identity `ℝ⁰`-bundle, is a classifying space for `ℝ⁰`-bundles.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
abbrev btopZero : BTopClassifyingSpace.{u} 0 where
  carrier := PUnit
  universal := trivialBundle 0 PUnit
  exists_map X _ _ _ ξ := ⟨{
    base := ContinuousMap.const _ PUnit.unit
    toFun := ⟨fun _ => (PUnit.unit, 0), continuous_const⟩
    bijOn := fun x => ⟨fun _ _ => Subsingleton.elim _ _,
      fun _ ha _ hb _ => fiber_subsingleton_zero ξ (ha.trans hb.symm),
      fun y _ => by
        obtain ⟨e, he⟩ := fiber_nonempty ξ x
        exact ⟨e, he, Prod.ext (Subsingleton.elim _ _) (euclideanSpace_zero_eq _ _)⟩⟩ }⟩
  homotopic _ _ _ _ _ φ ψ := homotopic_of_subsingleton φ.base ψ.base

/-- Every classifying space `B(Topₙ)` is path-connected (all bundles over a point are trivial).
Catches a classifying space without the homotopy-uniqueness of classifying maps, under which a
disjoint union of copies of `B(Topₙ)` would qualify.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem btop_pathConnectedSpace {n : ℕ} (P : BTopClassifyingSpace.{u} n) :
    PathConnectedSpace P.carrier := by
  obtain ⟨φ⟩ := P.exists_map PUnit (trivialBundle n PUnit)
  refine ⟨⟨φ.base PUnit.unit⟩, fun b₀ b₁ => ?_⟩
  obtain ⟨φ₀, h₀⟩ := exists_map_point P.universal b₀
  obtain ⟨φ₁, h₁⟩ := exists_map_point P.universal b₁
  obtain ⟨H⟩ := P.homotopic PUnit (trivialBundle n PUnit) φ₀ φ₁
  exact ⟨{ toFun := fun t => H (t, PUnit.unit)
           continuous_toFun := by fun_prop
           source' := by simp only [H.apply_zero, h₀]
           target' := by simp only [H.apply_one, h₁] }⟩

/-- A paracompact Hausdorff classifying space `B(Top₀)` is contractible: its universal
`ℝ⁰`-bundle maps to itself both by the identity and over a constant map, and the two base maps
are homotopic. Catches a classifying space without homotopy-uniqueness of classifying maps (the
two-point space with its identity `ℝ⁰`-bundle would then be a `B(Top₀)`).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem btop_zero_contractibleSpace (P : BTopClassifyingSpace.{u} 0) [T2Space P.carrier]
    [ParacompactSpace P.carrier] : ContractibleSpace P.carrier := by
  obtain ⟨b⟩ := (btop_pathConnectedSpace P).nonempty
  obtain ⟨φ, hφ⟩ := exists_map_point P.universal b
  have hc : P.universal.proj (φ.toFun (PUnit.unit, 0)) = b :=
    ((φ.bijOn PUnit.unit).mapsTo (Set.mem_singleton _)).trans (hφ _)
  let c : P.universal.Map P.universal :=
    { base := ContinuousMap.const _ b
      toFun := ContinuousMap.const _ (φ.toFun (PUnit.unit, 0))
      bijOn := fun x => ⟨fun _ _ => hc, fun _ ha _ hb _ =>
        fiber_subsingleton_zero _ (ha.trans hb.symm), fun y hy => by
          obtain ⟨e, he⟩ := fiber_nonempty P.universal x
          exact ⟨e, he, fiber_subsingleton_zero _ (hc.trans hy.symm)⟩⟩ }
  let i : P.universal.Map P.universal :=
    { base := ContinuousMap.id _, toFun := ContinuousMap.id _,
      bijOn := fun _ => Set.bijOn_id _ }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨b, P.homotopic _ _ i c⟩

end ClassifyingSpacePLSanity

end
