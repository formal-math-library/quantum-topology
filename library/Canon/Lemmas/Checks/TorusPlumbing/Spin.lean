/-
The plumbing of two trivial disc bundles over the torus is spin.
-/
import Canon.Lemmas.Checks.TorusPlumbing.Homology
import Canon.Lemmas.TopManifold.PlumbingSpin

/-!
# The plumbing is spin

Modulo two a class of degree two of the plumbing is a sum of classes pulled back from the two tori.
On a torus such a class is exact near the holed torus and on a disc, so it has a representative
that vanishes on the boundary and whose square vanishes relative to it; the two cross terms cancel.

## Main results

* `Checks.TorusPlumbing.isSpinFourManifold`: the plumbing is spin.
-/

open Set Metric Topology AlgebraicTopology TopManifold TopManifold.Plumbing

noncomputable section

namespace Checks.TorusPlumbing

/-- A class of degree two is a sum of classes pulled back from the two tori. -/
theorem exists_pullback_eq (c : modTwoH2 torusPlumbing) :
    c = modTwoPull firstProj (modTwoPull firstSlice c) +
      modTwoPull secondProj (modTwoPull secondSlice c) := by
  refine sub_eq_zero.1 ?_
  set d := c - (modTwoPull firstProj (modTwoPull firstSlice c) +
    modTwoPull secondProj (modTwoPull secondSlice c)) with hd
  have h1 : modTwoPull firstSlice d = 0 := by
    rw [hd, map_sub, map_add]
    simp only [singularCohomologyB.map_map]
    rw [show (firstSlice.comp firstProj).comp firstSlice = firstSlice from rfl,
      show (secondSlice.comp secondProj).comp firstSlice =
        ContinuousMap.const Torus (secondSlice corner) from rfl,
      show singularCohomologyB.map (ZMod 2) (ZMod 2) 2
        (ContinuousMap.const Torus (secondSlice corner)) c = 0 from modTwoPull_const _ c,
      add_zero, sub_self]
  have h2 : modTwoPull secondSlice d = 0 := by
    rw [hd, map_sub, map_add]
    simp only [singularCohomologyB.map_map]
    rw [show (secondSlice.comp secondProj).comp secondSlice = secondSlice from rfl,
      show (firstSlice.comp firstProj).comp secondSlice =
        ContinuousMap.const Torus (firstSlice corner) from rfl,
      show singularCohomologyB.map (ZMod 2) (ZMod 2) 2
        (ContinuousMap.const Torus (firstSlice corner)) c = 0 from modTwoPull_const _ c,
      zero_add, sub_self]
  have := contractibleSpace_inter
  refine modTwoH2_eq_zero_of_cover isOpen_firstPart isOpen_secondPart firstPart_union_secondPart d
    ?_ ?_
  · refine (singularCohomologyB.bijective_map_of_homotopyEquiv firstPartEquiv.symm _ rfl 2).1 ?_
    rw [map_zero, singularCohomologyB.map_map]
    exact h1
  · refine (singularCohomologyB.bijective_map_of_homotopyEquiv secondPartEquiv.symm _ rfl 2).1 ?_
    rw [map_zero, singularCohomologyB.map_map]
    exact h2

/-- A class pulled back from a torus on which the boundary is not above height zero has a relative
representative whose square vanishes. -/
theorem exists_relative_square {p : C(torusPlumbing, Torus)} {S : Set torusPlumbing}
    (hp : ∀ x ∈ S, torusHeight (p x) ≤ 0) (u : singularCocyclesB (ZMod 2) Torus (ZMod 2) 2) :
    ∃ η ∈ relativeCocycles (ZMod 2) torusPlumbing (ZMod 2) S 2,
      (singularCocycleMap (ZMod 2) (ZMod 2) 2 p u).1 - η ∈
          relativeCoboundaries (ZMod 2) torusPlumbing (ZMod 2) (∅ : Set torusPlumbing) 2 ∧
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 η η ∈
          relativeCoboundaries (ZMod 2) torusPlumbing (ZMod 2) S 4 := by
  obtain ⟨ζ, hζ⟩ := exists_primitive p u (torus_exact _).1
  obtain ⟨ξ, hξ⟩ := exists_primitive p u (torus_exact _).2
  exact exists_relative_square_mem (isOpen_holedNhd.preimage p.continuous)
    (isOpen_discNhd.preimage p.continuous)
    (by rw [← preimage_union, holedNhd_union_discNhd, preimage_univ])
    (fun x hx => show torusHeight (p x) < 1 / 2 by linarith [hp x hx])
    (singularCocycleMap (ZMod 2) (ZMod 2) 2 p u).2 hζ hξ

/-- **Every square of a relative class vanishes.** -/
theorem cup_self_mem {φ : singularCochain torusPlumbing (ZMod 2) 2}
    (hφ : φ ∈ relativeCocycles (ZMod 2) torusPlumbing (ZMod 2) (boundary 4 torusPlumbing) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) torusPlumbing (ZMod 2) (boundary 4 torusPlumbing) 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  rw [boundary_eq] at hφ ⊢
  let u := singularCocycleMap (ZMod 2) (ZMod 2) 2 firstSlice ⟨φ, hφ.2⟩
  let w := singularCocycleMap (ZMod 2) (ZMod 2) 2 secondSlice ⟨φ, hφ.2⟩
  obtain ⟨η, hη, hηd, hηη⟩ := exists_relative_square (p := firstProj)
    (S := {x : torusPlumbing | height x.1 = 0}) (fun x hx => (le_max_left _ _).trans_eq hx) u
  obtain ⟨θ, hθ, hθd, hθθ⟩ := exists_relative_square (p := secondProj)
    (S := {x : torusPlumbing | height x.1 = 0}) (fun x hx => (le_max_right _ _).trans_eq hx) w
  have hdiff : φ - (η + θ) ∈
      relativeCoboundaries (ZMod 2) torusPlumbing (ZMod 2) (∅ : Set torusPlumbing) 2 := by
    have hc := exists_pullback_eq (Submodule.Quotient.mk ⟨φ, hφ.2⟩)
    rw [show modTwoPull firstSlice _ =
        Submodule.Quotient.mk u from singularCohomologyB.map_mk _ _ _ _ _,
      show modTwoPull secondSlice _ =
        Submodule.Quotient.mk w from singularCohomologyB.map_mk _ _ _ _ _,
      singularCohomologyB.map_mk, singularCohomologyB.map_mk] at hc
    replace hc := hc.trans (Submodule.Quotient.mk_add _).symm
    obtain ⟨γ, hγ⟩ := singularCohomologyB.mk_eq_zero_iff.1
      ((Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 hc))
    have h0 : φ - ((singularCocycleMap (ZMod 2) (ZMod 2) 2 firstProj u).1 +
        (singularCocycleMap (ZMod 2) (ZMod 2) 2 secondProj w).1) ∈
        relativeCoboundaries (ZMod 2) torusPlumbing (ZMod 2) (∅ : Set torusPlumbing) 2 :=
      mem_relativeCoboundaries_succ_iff.2 ⟨γ, mem_relativeCochains_empty _, hγ⟩
    convert Submodule.add_mem _ h0 (Submodule.add_mem _ hηd hθd) using 1
    abel
  have h1 := square_sub_square_mem hφ (Submodule.add_mem _ hη hθ) hdiff
  have h2 := cochainCup_sub_mem_relativeCoboundaries m hη hθ
  have hflip : m.flip = m := by
    ext
    rfl
  rw [hflip, show ((-1 : ℤ) ^ (2 * 2)) = 1 from rfl, one_smul] at h2
  rw [cochainCup_eq_cochainCupAux] at h1 h2 hηη hθθ ⊢
  convert Submodule.add_mem _ h1 (Submodule.add_mem _ hηη (Submodule.add_mem _ hθθ h2)) using 1
  simp only [map_add, LinearMap.add_apply]
  funext s
  simp only [Pi.add_apply, Pi.sub_apply]
  have h : ∀ f a b c d : ZMod 2, f = f - (a + c + (d + b)) + (a + (b + (d - c))) := by decide
  exact h _ _ _ _ _

/-- **The plumbing is a spin 4-manifold.** -/
theorem isSpinFourManifold : IsSpinFourManifold torusPlumbing :=
  ⟨isTopologicalManifold, inferInstance, nonempty_orientation, fun _ hφ => cup_self_mem hφ⟩

end Checks.TorusPlumbing

end
