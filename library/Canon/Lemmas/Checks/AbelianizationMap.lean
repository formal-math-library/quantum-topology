/-
The canonical homomorphism of a knot group onto the integers, through first homology.
-/
import Canon.Alexander.GroupRing
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Abelianisation maps and first homology

The group of a knot maps to the integers through the first homology group of the exterior, which
is infinite cyclic.  These composites are exactly the abelianisation maps of
`Canon.Alexander.GroupRing`, which are described there by their image and kernel.

## Main results

* `Checks.AbelianizationMap.iff_exists_hurewicz`: abelianisation maps are the Hurewicz map followed
  by an isomorphism of the first homology group with `ℤ`.
* `Checks.AbelianizationMap.nonempty_homology_exterior_equiv`: the first homology group of the
  exterior of a knot is infinite cyclic.
-/

open scoped Manifold
open CategoryTheory Knot Metric

namespace Checks.AbelianizationMap

/-- The first integral singular homology group of a space. -/
noncomputable abbrev homologyOne (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)

/-- The homology class of a based loop. -/
noncomputable abbrev hurewicz {X : Type} [TopologicalSpace X] (x : X) :
    Additive (FundamentalGroup X x) →+ homologyOne X :=
  Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x

/-- **The canonical map of a knot group.**  On a path-connected space a homomorphism of the
fundamental group to the infinite cyclic group is an abelianisation map exactly if it takes every
loop to its class in first homology, followed by an isomorphism of first homology with `ℤ`. -/
theorem iff_exists_hurewicz {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    (φ : FundamentalGroup X x →* Multiplicative ℤ) :
    Alexander.IsAbelianizationMap φ ↔ ∃ e : homologyOne X ≃+ ℤ,
      ∀ γ, Multiplicative.toAdd (φ γ) = e (hurewicz x (Additive.ofMul γ)) := by
  let h := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
  have hh : ∀ γ, h (Additive.ofMul (Abelianization.of γ)) = hurewicz x (Additive.ofMul γ) :=
    Hurewicz.hurewiczAddEquiv_apply _ x
  constructor
  · rintro ⟨hs, hk⟩
    let q : Abelianization (FundamentalGroup X x) ≃* Multiplicative ℤ :=
      (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hs)
    refine ⟨h.symm.trans (MulEquiv.toAdditiveLeft q), fun γ => ?_⟩
    rw [← hh, AddEquiv.trans_apply, h.symm_apply_apply]
    rfl
  · rintro ⟨e, he⟩
    constructor
    · intro z
      obtain ⟨a, ha⟩ := (h.trans e).surjective (Multiplicative.toAdd z)
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
      refine ⟨γ, Multiplicative.toAdd.injective ?_⟩
      rw [he, ← hh, ← ha]
      exact congrArg (fun b => e (h b)) (congrArg Additive.ofMul hγ)
    · ext γ
      rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, he, ← hh, toAdd_one,
        ← AddEquiv.trans_apply, (h.trans e).map_eq_zero_iff, ofMul_eq_zero]
      exact QuotientGroup.eq_one_iff γ

/-- The first homology group of the exterior of a knot in the 3-sphere is infinite cyclic. -/
theorem nonempty_homology_exterior_equiv
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    Nonempty (homologyOne T.exterior ≃+ ℤ) := by
  have : PathConnectedSpace K.complement := K.pathConnectedSpace_complement_knot
  have : PathConnectedSpace T.exterior :=
    Function.Surjective.pathConnectedSpace (f := T.exteriorRetraction)
      (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
      T.exteriorRetraction.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty T.exterior)
  let f := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
  obtain ⟨ψ, hψ⟩ := K.exists_surjective_fundamentalGroup_complement (T.exteriorHomotopyEquiv x)
  have := K.isCyclic_abelianization_fundamentalGroup_complement (T.exteriorHomotopyEquiv x)
  have hφ : Function.Surjective (ψ.comp f.toMonoidHom) := hψ.comp f.surjective
  have : IsCyclic (Abelianization (FundamentalGroup T.exterior x)) :=
    isCyclic_of_surjective f.abelianizationCongr.symm f.abelianizationCongr.symm.surjective
  obtain ⟨e, -⟩ := (iff_exists_hurewicz (ψ.comp f.toMonoidHom)).1
    ⟨hφ, MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hφ⟩
  exact ⟨e⟩

end Checks.AbelianizationMap
