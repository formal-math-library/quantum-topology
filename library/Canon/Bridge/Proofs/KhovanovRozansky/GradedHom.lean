import Canon.Algebra.GradedModuleProjCat
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.GradedMap

/-!
# Graded maps of homology as morphisms of bigraded spaces up to units

A graded map between the homologies of two diagrams, given by components that keep the
homological degree, is a linear map of the direct sums that is homogeneous of bidegree
`(0, degree)`.  This sends composites to composites, identities to identities and non-zero
multiples of a map to the same morphism of `GradedModule.ProjCat ℚ (ℤ × ℤ)`.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.GradedMap.toProjHom`: the morphism of a graded map.
* `toProjHom_comp`, `toProjHom_id`, `toProjHom_smul`: its behaviour.
-/

noncomputable section

open CategoryTheory DirectSum GradedModule

namespace Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ}

/-- The family of the bigraded parts of the homology of a diagram. -/
abbrev homologyFamily (n : ℕ) (D : LinkDiagram) : ℤ × ℤ → ModuleCat.{0} ℚ :=
  fun p => ModuleCat.of ℚ (khovanovRozanskyHomology n D p.1 p.2)

/-- The bigraded homology of a diagram as an object of the category of bigraded spaces. -/
abbrev homologyObj (n : ℕ) (D : LinkDiagram) : GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) :=
  homologyFamily n D

namespace GradedMap

variable {D D' D'' : LinkDiagram}

/-- The linear map of the direct sums given by the components of a graded map. -/
def total (φ : GradedMap n D D') :
    (⨁ p, homologyFamily n D p) →ₗ[ℚ] ⨁ p, homologyFamily n D' p :=
  toModule ℚ (ℤ × ℤ) _ fun p =>
    (lof ℚ (ℤ × ℤ) (fun q => homologyFamily n D' q) (p.1, p.2 + φ.degree)) ∘ₗ
      φ p.1 p.2 (p.2 + φ.degree)

/-- The total map on one summand, the target degree named. -/
theorem total_lof (φ : GradedMap n D D') (i j j' : ℤ) (hj : j' = j + φ.degree)
    (x : khovanovRozanskyHomology n D i j) :
    φ.total (lof ℚ (ℤ × ℤ) (fun q => homologyFamily n D q) (i, j) x) =
      lof ℚ (ℤ × ℤ) (fun q => homologyFamily n D' q) (i, j') (φ i j j' x) := by
  subst hj
  exact toModule_lof ℚ (M := fun q => homologyFamily n D q) (i, j) x

/-- A total map is homogeneous of bidegree `(0, degree)`. -/
theorem isHomogeneous_total (φ : GradedMap n D D') :
    GradedModule.IsHomogeneous φ.total (0, φ.degree) := by
  rintro ⟨i, j⟩ x
  have key : ∀ (q : ℤ × ℤ), q = (i, j + φ.degree) →
      ∃ y : homologyFamily n D' q,
        φ.total (lof ℚ (ℤ × ℤ) (fun p => homologyFamily n D p) (i, j) x) =
          lof ℚ (ℤ × ℤ) (fun p => homologyFamily n D' p) q y := by
    rintro _ rfl
    exact ⟨_, total_lof φ i j _ rfl x⟩
  exact key _ (Prod.ext (add_zero i) rfl)

/-- The total map of a composite. -/
theorem total_comp (φ : GradedMap n D D') (ψ : GradedMap n D' D'') :
    (GradedMap.comp φ ψ).total = ψ.total ∘ₗ φ.total := by
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, total_lof _ i j (j + φ.degree + ψ.degree) (add_assoc j φ.degree ψ.degree) x,
    total_lof φ i j _ rfl x]
  exact (total_lof ψ i _ _ rfl (φ i j (j + φ.degree) x)).symm

/-- The total map of the identity. -/
theorem total_id (D : LinkDiagram) : (GradedMap.id n D).total = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, total_lof _ i j j (add_zero j).symm x,
    show GradedMap.id n D i j j = LinearMap.id from dif_pos rfl]
  rfl

/-- The total map of a multiple. -/
theorem total_smul (a : ℚ) (φ : GradedMap n D D') : (a • φ).total = a • φ.total := by
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, total_lof φ i j _ rfl x, total_lof (a • φ) i j (j + φ.degree) rfl x, ← map_smul]
  rfl

/-- The morphism of bigraded spaces up to units of a graded map. -/
def toProjHom (φ : GradedMap n D D') : homologyObj n D ⟶ homologyObj n D' :=
  Quot.mk _ ⟨φ.total, (0, φ.degree), φ.isHomogeneous_total⟩

/-- The morphism of a graded map has the bidegree `(0, degree)`. -/
theorem hasDegree_toProjHom (φ : GradedMap n D D') :
    GradedModule.ProjCat.HasDegree φ.toProjHom (0, φ.degree) :=
  ⟨_, φ.isHomogeneous_total, rfl⟩

/-- Composites go to composites. -/
theorem toProjHom_comp (φ : GradedMap n D D') (ψ : GradedMap n D' D'') :
    (GradedMap.comp φ ψ).toProjHom = φ.toProjHom ≫ ψ.toProjHom :=
  congrArg (Quot.mk _) (Subtype.ext (total_comp φ ψ))

/-- Identities go to identities. -/
theorem toProjHom_id (D : LinkDiagram) :
    (GradedMap.id n D).toProjHom = 𝟙 (homologyObj n D) :=
  congrArg (Quot.mk _) (Subtype.ext (total_id D))

/-- Non-zero multiples give one morphism. -/
theorem toProjHom_smul {a : ℚ} (ha : a ≠ 0) (φ : GradedMap n D D') :
    (a • φ).toProjHom = φ.toProjHom :=
  (Quot.sound ⟨Units.mk0 a ha, total_smul a φ⟩).symm

/-- Two maps that differ by a non-zero factor give one morphism. -/
theorem toProjHom_eq_of_exists_smul {φ ψ : GradedMap n D D'}
    (h : ∃ a : ℚ, a ≠ 0 ∧ ψ = a • φ) : φ.toProjHom = ψ.toProjHom := by
  obtain ⟨a, ha, rfl⟩ := h
  exact (toProjHom_smul ha φ).symm

end GradedMap

end Canon.LinkHomology.KhovanovRozansky
