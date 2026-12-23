import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.KeepsPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.UniversalMapExtension
import Canon.Lemmas.LanglandsSpectral.ICN.ConnectedDeformations

/-!
# Maps that keep points are universal

A map from a prestack in groupoids on ordinary algebras to a derived stack is universal among such
maps when it keeps the points over ordinary algebras and its target has connected deformations,
provided that some universal map has both properties.

## Main result

* `DerivedGeometry.ClassicalPrestack.KeepsPoints.isUniversalMapTo`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.CatTransfer
open LanglandsSpectral

noncomputable section

namespace SSet

variable {X T B : SSet.{u}} {p : X ⟶ T} {a : Δ[0] ⟶ T} {w : T ⟶ B} {b : B _⦋0⦌} {U W : Over B}
  {g : X ⟶ U.left} {g' : X ⟶ W.left}

/-- Two out of three on a fibre: a map `f` over the base is a weak equivalence there when a map `g`
to its source and a map naturally equivalent to the composite are. -/
theorem isWeakEquivalence_overFibreMap_of_areNaturallyEquivalentOver {f : U ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom g' (g ≫ f.left)) (hg : p ≫ w = g ≫ U.hom)
    (hg' : p ≫ w = g' ≫ W.hom) (ha : a ≫ w = 𝟙 _ ≫ SSet.const b)
    (hw : HigherCat.IsWeakEquivalence (pullback.map p a U.hom (SSet.const b) g (𝟙 _) w hg ha))
    (hw' : HigherCat.IsWeakEquivalence (pullback.map p a W.hom (SSet.const b) g' (𝟙 _) w hg' ha)) :
    HigherCat.IsWeakEquivalence (overFibreMap f b) := by
  obtain ⟨H, h₀, h₁, -⟩ := (AreNaturallyEquivalentOver.of_isPullback
    (IsPullback.of_hasPullback W.hom (SSet.const b))
    (F := pullback.map p a W.hom (SSet.const b) g' (𝟙 _) w hg' ha)
    (G := pullback.map p a U.hom (SSet.const b) g (𝟙 _) w hg ha ≫ overFibreMap f b)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc]
      exact areNaturallyEquivalentOver_comp_left _ h)).areNaturallyEquivalent
  exact hw.of_comp_left (hw'.of_homotopyClass_eq (SSet.homotopyClass_mk_eq_of_cylinder H h₀ h₁))

end SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V : ClassicalPrestack k} {S B : Prestack k}

/-- **A map that keeps points is universal** when a universal map keeps points too and both targets
have connected deformations. -/
theorem KeepsPoints.isUniversalMapTo {κ : V.toPrestack ⟶ S} {β : V.toPrestack ⟶ B}
    (h : KeepsPoints κ) (h' : KeepsPoints β) (hκ : IsUniversalMapTo IsDerivedStack κ.hom)
    (hB : IsDerivedStack B.obj) (hlS : IsPostnikovLocal S.obj) (hlB : IsPostnikovLocal B.obj)
    (hiS : ∀ n : ℕ, InjectiveOnShift S.obj (n + 1 : ℕ))
    (hiB : ∀ n : ℕ, InjectiveOnShift B.obj (n + 1 : ℕ)) :
    IsUniversalMapTo IsDerivedStack β.hom := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := (hκ.2.2 B.obj B.property hB).exists_comp_areNaturallyEquivalentOver B.property
    β.hom
  refine (hκ.isUniversalMapTo_iff_isEquivalenceOver B.property hB hf).2
    (isEquivalenceOver_of_connectedDeformations
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) S.property B.property f hlS hlB
      (fun D hD => isWeakEquivalence_fibre_resolvedPoint_of_discrete S.property B.property f
        (fun R => ?_) hD) hiS hiB)
  exact isWeakEquivalence_overFibreMap_of_areNaturallyEquivalentOver
    (areNaturallyEquivalentOver_symm B.property.isCoCartesianFibration
      (areNaturallyEquivalentOver_comp_left V.toPrestackUnit.left hf)) _ _ _ (h.isWeakEquivalence R)
      (h'.isWeakEquivalence R)

end DerivedGeometry.ClassicalPrestack

end
