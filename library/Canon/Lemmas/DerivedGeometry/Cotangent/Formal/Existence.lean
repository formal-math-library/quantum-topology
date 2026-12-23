import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.InvertibleComparison

/-!
# A cotangent complex from an initial object under a triangle

An initial object under the triangle `A ⟶ B ⟶ B` of a map along the square-zero triangle gives a
rigid one, that is a derivation, and this derivation is initial among derivations: a family of
derivations on the boundary of a simplex extends to a family under the triangle, which can be
made rigid without moving its boundary.

## Main results

* `DerivedGeometry.Cotangent.isCotangentComplex_of_rigid`,
  `DerivedGeometry.Cotangent.exists_isCotangentComplex_of_initial`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T T' : SSet.{u + 1}}

/-- The diagram of a restricted family of derivations. -/
theorem fibreDiagram_comp (i : T' ⟶ T)
    (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})) :
    fibreDiagram (i ≫ g) = nerve (ULift.{u + 1} DerivationShape) ◁ i ≫ fibreDiagram g := by
  rw [fibreDiagram, fibreDiagram, Category.assoc, uncurry_natural_left]

/-- A rigid family is the one of its family of derivations. -/
theorem eq_of_rigid {e e' : T ⟶ trianglesUnder f} (he : IsRigid e)
    {g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})}
    (hp : fibrePair g = pairOf e) (hd : fibreDiagram g = expand ▷ T ≫ prismFamily e)
    (hp' : pairOf e' = fibrePair g) (hd' : prismFamily e' = collapse ▷ T ≫ fibreDiagram g) :
    e' = e := by
  refine trianglesUnder_ext (hp'.trans hp) ?_
  rw [hd', hd, ← comp_whiskerRight_assoc]
  exact collapse_expand_comp _ (fst _ _ ≫ topTriangle f)
    (by rw [he.top, whiskerRight_fst_assoc])

/-- A family of derivations of a rigid initial object is a cotangent complex. -/
theorem isCotangentComplex_of_rigid {r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f} (hr : IsRigid r)
    (hinit : IsStronglyInitial (SSet.yonedaEquiv r))
    {g : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})}
    (hgp : fibrePair g = pairOf r) (hgd : fibreDiagram g = expand ▷ Δ[0] ≫ prismFamily r) :
    IsCotangentComplex (k := k) f (SSet.yonedaEquiv g) := by
  intro n σ hσ
  obtain ⟨Eσ, hEσ, hEp, hEd⟩ := exists_rigid_of_derivation σ
  let i : (Δ[0] : SSet.{u + 1}) ⟶ (∂Δ[n + 1] : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm (boundaryVertex n 0)
  have hiσ : i ≫ σ = g := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hσ
  have hiE : i ≫ Eσ = r := by
    refine eq_of_rigid hr hgp hgd ?_ ?_
    · rw [← hiσ, pairOf, fibrePair, Category.assoc, Category.assoc]
      exact congrArg (i ≫ ·) hEp
    · rw [← hiσ, prismFamily_comp, hEd, fibreDiagram_comp, ← whisker_exchange_assoc]
  obtain ⟨E, hE⟩ := hinit n Eσ (by
    rw [← hiE, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  obtain ⟨E', hE', hEE'⟩ := exists_rigid_extension (S := ∂Δ[n + 1]) E
    (fun v => by rw [SSet.boundary_obj_eq_univ 0 (n + 1)]; trivial) (hE ▸ hEσ)
  obtain ⟨g', hgp', hgd'⟩ := exists_derivation_of_rigid E' hE'
  rw [hE] at hEE'
  refine ⟨g', derivation_ext ?_ ?_⟩
  · rw [fibrePair, Category.assoc]
    change _ ≫ fibrePair g' = _
    rw [hgp', pairOf, ← Category.assoc, hEE']
    exact hEp
  · rw [fibreDiagram_comp, hgd', whisker_exchange_assoc, ← prismFamily_comp, hEE', hEd,
      ← comp_whiskerRight_assoc, expand_collapse, id_whiskerRight, Category.id_comp]

/-- **Cotangent complexes from initial objects.**  If there is an initial object under the
triangle of a map along the square-zero triangle, the map has a cotangent complex. -/
theorem exists_isCotangentComplex_of_initial (x : (trianglesUnder f) _⦋0⦌)
    (hx : IsStronglyInitial x) : ∃ d, IsCotangentComplex (k := k) f d := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f,
      SSet.yonedaEquiv e₀ = x := ⟨_, SSet.yonedaEquiv.apply_symm_apply x⟩
  subst he₀
  obtain ⟨r, hr, hinit⟩ := exists_rigid_of_isStronglyInitial e₀ hx
  obtain ⟨g, hgp, hgd⟩ := exists_derivation_of_rigid r hr
  exact ⟨_, isCotangentComplex_of_rigid hr hinit hgp hgd⟩

end DerivedGeometry.Cotangent
