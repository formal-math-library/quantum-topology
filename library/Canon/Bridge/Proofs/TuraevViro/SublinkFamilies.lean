/-
Links with a given sublink and any larger number of components, and their exteriors.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# Links containing a given sublink

Circles far away from a link add components to it, and the number of the components is read off
any exterior, whose first homology is free of that rank.

## Main results

* `Knot.Link.exists_sublink_isotopicB`: links of every larger number of components containing a
  given one.
* `Knot.Tube.eq_of_homeomorph_exterior`: homeomorphic exteriors, as many components.
-/

open Canon (SphereThree)
open scoped Manifold
open Metric Set

noncomputable section

namespace Knot

variable {n m : ℕ}

/-- Every link of the 3-sphere is, up to isotopy, the sublink of the first components of links
with any larger number of components. -/
theorem Link.exists_sublink_isotopicB (K : Link (𝓡 3) SphereThree m) (i : ℕ) :
    ∃ J : Link (𝓡 3) SphereThree (m + i), (J.sublink (Fin.castAddEmb i)).IsotopicB K := by
  obtain ⟨k, hk⟩ := exists_isotopic_toSphere K
  obtain ⟨R, hR0, hR⟩ := k.exists_forall_norm_le
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (R + 3)
  obtain ⟨U, -, hU⟩ := (unlink i).exists_isotopic_forall_mem_closedBall c one_pos
  have hne : ∀ a b s t, k a s ≠ U b t := by
    intro a b s t e
    have h1 := hU b t
    rw [← e, mem_closedBall, dist_eq_norm] at h1
    have h2 : ‖c‖ = R + 3 := by simp [c, abs_of_pos (by linarith : 0 < R + 3)]
    have h3 := norm_sub_norm_le c (k a s)
    rw [norm_sub_rev] at h1
    linarith [hR a s]
  refine ⟨(k.append U hne).toSphere, ?_⟩
  rw [← Link.toSphere_sublink, Link.sublink_castAddEmb_append]
  exact hk.symm

/-- The abelianised group of the complement of a link of the 3-sphere is free abelian on as many
letters as there are components. -/
theorem Link.nonempty_abelianization_complement_addEquiv_sphere (L : Link (𝓡 3) SphereThree n) :
    Nonempty ↥L.complement ∧ ∀ x : ↥L.complement,
      Nonempty (Additive (Abelianization (FundamentalGroup ↥L.complement x)) ≃+ (Fin n → ℤ)) := by
  have hγ : ∀ j, ∃ γ : C(Circle, SphereThree),
      Function.Injective γ ∧ range γ = range (L j) := fun j =>
    (L.periodic j).exists_circle_map (L.contMDiff j).continuous fun s t h => (L.injective h).2
  choose γ hγi hγr using hγ
  have hd : Pairwise (Function.onFun Disjoint fun j => range (γ j)) := by
    intro i j hij
    simp only [Function.onFun, hγr]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (L.injective ht).1.symm
  have hset : ((⋃ j, range (γ j))ᶜ : Set SphereThree) = (L.complement : Set SphereThree) := by
    ext y
    simp [hγr, L.mem_complement]
  let e := Homeomorph.setCongr hset
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := (SingularHomology.isPathConnected_compl_iUnion_range_circle (n := 3)
      (Homeomorph.refl SphereThree) le_rfl γ hγi hd).nonempty
    exact ⟨e ⟨y, hy⟩⟩
  · obtain ⟨f⟩ :=
      SingularHomology.nonempty_abelianization_fundamentalGroup_compl_iUnion_range_circle_addEquiv
        (Homeomorph.refl SphereThree) γ hγi hd (e.symm x)
    exact ⟨(MulEquiv.toAdditive (FundamentalGroup.mulEquivOfHomotopyEquiv
      e.symm.toHomotopyEquiv x).abelianizationCongr).trans f⟩

/-- Links with homeomorphic exteriors have as many components. -/
theorem Tube.eq_of_homeomorph_exterior {L : Link (𝓡 3) SphereThree n}
    {L' : Link (𝓡 3) SphereThree m} (T : Tube L)
    (T' : Tube L') (e : ↥T.exterior ≃ₜ ↥T'.exterior) : n = m := by
  obtain ⟨⟨x⟩, hL⟩ := L.nonempty_abelianization_complement_addEquiv_sphere
  let h := T.exteriorHomotopyEquiv.symm.trans
    (e.toHomotopyEquiv.trans T'.exteriorHomotopyEquiv)
  obtain ⟨f⟩ := hL x
  obtain ⟨g⟩ := L'.nonempty_abelianization_complement_addEquiv_sphere.2 (h x)
  let l : (Fin n → ℤ) ≃+ (Fin m → ℤ) := f.symm.trans
    ((MulEquiv.toAdditive (FundamentalGroup.mulEquivOfHomotopyEquiv h x).abelianizationCongr).trans
      g)
  simpa using l.toIntLinearEquiv.finrank_eq

end Knot

end
