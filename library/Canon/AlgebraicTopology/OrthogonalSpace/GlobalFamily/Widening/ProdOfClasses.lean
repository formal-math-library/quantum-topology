import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Mathlib.Topology.Instances.ZMod

namespace GlobalFamily.Widening.ProdOfClasses

/-- The class of the groups isomorphic to `C₂` is not a global family: the trivial subgroup of the
discrete `C₂` is closed, but it is not isomorphic to `C₂`. -/
theorem not_isGlobalFamily_c2 :
    ¬ IsGlobalFamily (fun (K : Type) [Group K] [TopologicalSpace K] =>
      Nonempty (K ≃* Multiplicative (ZMod 2))) := by
  intro h
  obtain ⟨e⟩ := h.subgroup (Multiplicative (ZMod 2)) ⟨MulEquiv.refl _⟩ ⊥ (isClosed_discrete _)
  have hsub : Subsingleton (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
    ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    e.symm.injective (Subsingleton.elim _ _)
  exact absurd h1 (by decide)

/-- The Klein four-group `C₂ × C₂` (discrete) lies in `E × F` for `E = F` the class of the groups
isomorphic to `C₂`: it is the group `G × K` itself, for `G = K = C₂`. -/
theorem c2_prod_c2_mem_prod :
    prod (fun (K : Type) [Group K] [TopologicalSpace K] => Nonempty (K ≃* Multiplicative (ZMod 2)))
      (fun (K : Type) [Group K] [TopologicalSpace K] => Nonempty (K ≃* Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩, ⊤, isClosed_discrete _,
    (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).subtype,
    continuous_of_discreteTopology, fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩,
    fun _ _ => isOpen_discrete _, isClosed_discrete _⟩

/-- The group `C₂` (discrete) lies in `E × F` for the same `E = F`: it is the quotient of
`C₂ × C₂` by its second factor. -/
theorem c2_mem_prod :
    prod (fun (K : Type) [Group K] [TopologicalSpace K] => Nonempty (K ≃* Multiplicative (ZMod 2)))
      (fun (K : Type) [Group K] [TopologicalSpace K] => Nonempty (K ≃* Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) := by
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩, ⊤, isClosed_discrete _,
    (MonoidHom.fst _ _).comp
      (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).subtype,
    continuous_of_discreteTopology, fun x => ⟨⟨(x, x), Subgroup.mem_top _⟩, rfl⟩,
    fun _ _ => isOpen_discrete _, isClosed_discrete _⟩

end GlobalFamily.Widening.ProdOfClasses
