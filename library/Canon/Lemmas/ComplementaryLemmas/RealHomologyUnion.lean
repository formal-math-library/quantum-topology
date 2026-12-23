import Canon.Lemmas.ComplementaryLemmas.RealHomologyLoop
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw

/-!
# The first real homology of a union of two open sets

If a space is the union of two open path-connected sets with path-connected intersection, its first
homology with real coefficients is spanned by that of the two sets. This is the end of the
Mayer–Vietoris sequence; it is deduced from the generation half of the theorem of Seifert and
van Kampen.

## Main results

* `ComplementaryLemmas.range_realH1Map_sup_range_eq_top`: the statement for two open subsets.
-/

open Set Topology

noncomputable section

namespace ComplementaryLemmas

variable {X : Type} [TopologicalSpace X]

/-- The inclusion of a subset. -/
def inclusionMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The class of a loop in a subset comes from the first homology of the subset. -/
theorem loopH1_mem_range_inclusionMap {U : Set X} {w : X} (q : Path w w) (hq : ∀ t, q t ∈ U) :
    loopH1 q ∈ LinearMap.range (realH1Map (inclusionMap U)) := by
  let w' : U := ⟨w, q.source ▸ hq 0⟩
  let p : Path w' w' :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact ⟨loopH1 p, Hurewicz.loopClass_map (A₀ := ModuleCat.of ℝ ℝ) (LinearEquiv.refl ℝ ℝ)
    (inclusionMap U) w' _⟩

/-- **The first real homology of a union.** If a space is the union of two open path-connected sets
with path-connected intersection, its first homology is spanned by that of the two sets. -/
theorem range_realH1Map_sup_range_eq_top {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hU0 : IsPathConnected U) (hV0 : IsPathConnected V)
    (hW : IsPathConnected (U ∩ V)) :
    LinearMap.range (realH1Map (inclusionMap U)) ⊔
      LinearMap.range (realH1Map (inclusionMap V)) = ⊤ := by
  set M := LinearMap.range (realH1Map (inclusionMap U)) ⊔
    LinearMap.range (realH1Map (inclusionMap V))
  obtain ⟨w, hw⟩ := hW.nonempty
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.2 (hUV ▸ hU0.union hV0 ⟨w, hw⟩)
  let L := Hurewicz.loopClass (A₀ := ModuleCat.of ℝ ℝ) (LinearEquiv.refl ℝ ℝ) w
  let S : Subgroup (FundamentalGroup X w) :=
    { carrier := {p | L (Additive.ofMul p) ∈ M}
      one_mem' := by
        change L 0 ∈ M
        rw [map_zero]
        exact M.zero_mem
      mul_mem' := fun {p q} hp hq => by
        change L (Additive.ofMul p + Additive.ofMul q) ∈ M
        rw [map_add]
        exact M.add_mem hp hq
      inv_mem' := fun {p} hp => by
        change L (-Additive.ofMul p) ∈ M
        rw [map_neg]
        exact M.neg_mem hp }
  have htop : S = ⊤ := FundamentalGroup.eq_top_of_isOpen_union hU hV hUV hU0 hV0 hW hw S
    (fun q hq => le_sup_left (a := LinearMap.range (realH1Map (inclusionMap U)))
      (loopH1_mem_range_inclusionMap q hq))
    (fun q hq => le_sup_right (a := LinearMap.range (realH1Map (inclusionMap U)))
      (loopH1_mem_range_inclusionMap q hq))
  have hP : M.mkQ = 0 := eq_zero_of_loopH1_eq_zero fun x γ => by
    refine (Submodule.Quotient.mk_eq_zero M).2 ?_
    have h := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (A₀ := ModuleCat.of ℝ ℝ)
      (LinearEquiv.refl ℝ ℝ) (PathConnectedSpace.somePath x w)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have hS : FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x w)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ S := htop ▸ Subgroup.mem_top _
    exact Set.mem_of_eq_of_mem h.symm hS
  rw [← M.ker_mkQ, hP, LinearMap.ker_zero]

end ComplementaryLemmas
