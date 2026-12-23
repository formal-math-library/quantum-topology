/-
The first crystalline cohomology of an affine scheme.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Comparison

/-!
# Nonzero first crystalline classes on an affine scheme

A derivation of a `k`-algebra `B` tells apart the exact one-forms of `Spec B`: so it shows that
certain crystalline cocycles have a nonzero class.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `affine k B`: the spectrum of `B` over `k`; `affineFunctions`: its functions.
* `IsDeRhamValue.mk_ne_zero`: the criterion.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham

attribute [local instance] sectionsAlgebra

/-- If `dg = a db`, a derivation `δ` gives `δ(g) = a δ(b)`. -/
theorem apply_eq_of_D_eq {k S B : Type*} [CommRing k] [CommRing S] [CommRing B] [Algebra k S]
    [Algebra k B] (φ : S →ₐ[k] B) (δ : Derivation k B B) {g a b : S}
    (h : D k S g = a • D k S b) : δ (φ g) = φ a * δ (φ b) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k S B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have h1 := congrArg (fun w => δ.liftKaehlerDifferential (KaehlerDifferential.map k k S B w)) h
  rw [map_smul, map_D, map_D, Derivation.liftKaehlerDifferential_comp_D] at h1
  refine h1.trans ?_
  rw [← algebraMap_smul B a, map_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- The spectrum of a `k`-algebra, as a scheme over `k`. -/
abbrev affine : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))

/-- The spectrum of a `k`-algebra, as an affine open of itself. -/
abbrev affineTop : (affine k B).left.affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of B))⟩

/-- The functions on the spectrum of a `k`-algebra. -/
def affineFunctions : B ≃ₐ[k] Γ((affine k B).left, ⊤) :=
  .ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv)
    fun r => by
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap k B))) r).trans ?_
      exact (restrictSections_self (affine k B) le_rfl _).symm

variable {k B} {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- A cocycle with the de Rham value `a db` has a nonzero class if no function `g` has
`δ(g) = a δ(b)`, for some derivation `δ`. -/
theorem IsDeRhamValue.mk_ne_zero {f : cocycles p (affine k B)}
    {c : ((U : (affine k B).left.affineOpens) → Ω[Γ((affine k B).left, U.1)⁄k]) ×
      ((U V : (affine k B).left.affineOpens) → Γ((affine k B).left, U.1 ⊓ V.1))}
    (h : IsDeRhamValue p f c) {a b : B}
    (hc : c.1 (affineTop k B) = affineFunctions k B a •
      D k Γ((affine k B).left, ⊤) (affineFunctions k B b)) (δ : Derivation k B B)
    (hδ : ∀ g, δ g ≠ a * δ b) : CohomologyOne.mk p (affine k B) f ≠ 0 := fun h0 => by
  obtain ⟨g, hg⟩ := h.exists_of_mk_eq_zero h0
  have h1 : D k Γ((affine k B).left, ⊤) (g (affineTop k B)) = _ :=
    (congrArg (fun c => c.1 (affineTop k B)) hg).trans hc
  have h2 := apply_eq_of_D_eq (affineFunctions k B).symm.toAlgHom δ h1
  refine hδ _ (h2.trans ?_)
  change (affineFunctions k B).symm _ * δ ((affineFunctions k B).symm _) = _
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

end ComplementaryLemmas.Crystalline
