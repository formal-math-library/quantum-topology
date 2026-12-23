import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.Lemmas.ComplementaryLemmas.DeRham.Cech
import Mathlib.Algebra.Polynomial.Derivation

section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.AbelianScheme

attribute [local instance] sectionsAlgebra

/-- The trivial abelian scheme `Spec R ⟶ Spec R` has no one-forms. -/
theorem subsingleton_kaehler_tensorUnit (R : Type u) [CommRing R] :
    Subsingleton Ω[Γ((𝟙_ (Over (Spec (.of R)))).left, ⊤)⁄R] := by
  set A := 𝟙_ (Over (Spec (.of R)))
  have hsurj : Function.Surjective (algebraMap R Γ(A.left, ⊤)) := by
    intro y
    refine ⟨(Scheme.ΓSpecIso (.of R)).hom y, ?_⟩
    show ((Scheme.ΓSpecIso (.of R)).inv ≫ 𝟙 _ ≫
      (Spec (.of R)).presheaf.map (𝟙 (⊤ : (Spec (.of R)).Opens)).op).hom
        ((Scheme.ΓSpecIso (.of R)).hom y) = y
    rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact congrArg (fun f => CommRingCat.Hom.hom f y) (Scheme.ΓSpecIso (.of R)).hom_inv_id
  exact KaehlerDifferential.subsingleton_of_surjective _ _ hsurj

/-- Degenerate: the trivial abelian scheme `Spec R ⟶ Spec R` (relative dimension `0`) has
`ω_A = Γ(A, Ω¹_{A/S}) = 0`. -/
theorem globalOneForms_tensorUnit_eq_bot (R : Type u) [CommRing R] :
    globalOneForms (𝟙_ (Over (Spec (.of R)))) = ⊥ := by
  set A := 𝟙_ (Over (Spec (.of R)))
  have htop : IsAffineOpen (⊤ : A.left.Opens) := isAffineOpen_top (Spec (.of R))
  have : Subsingleton Ω[Γ(A.left, (⟨⊤, htop⟩ : A.left.affineOpens).1)⁄R] :=
    subsingleton_kaehler_tensorUnit R
  refine eq_bot_iff.2 fun ω hω => (Submodule.mem_bot R).2 (funext fun U => ?_)
  have hω' : ∀ (U V : A.left.affineOpens) (h : V.1 ≤ U.1), restrictKaehler A h (ω U) = ω V := hω
  rw [← hω' ⟨⊤, htop⟩ U le_top, Subsingleton.elim (ω ⟨⊤, htop⟩) 0, map_zero]
  rfl

/-- Restriction of Kähler forms commutes with `d`: `(d f)|_V = d(f|_V)`, for any `A` over
`Spec R` and affine or not `V ≤ U`. -/
theorem restrictKaehler_D {R : Type u} [CommRing R] (A : Over (Spec (.of R)))
    {U V : A.left.Opens} (h : V ≤ U) (f : Γ(A.left, U)) :
    restrictKaehler A h (KaehlerDifferential.D R _ f) =
      KaehlerDifferential.D R _ ((A.left.presheaf.map (homOfLE h).op).hom f) := by
  simp only [restrictKaehler, LinearMap.restrictScalars_apply, KaehlerDifferential.map_D]
  rfl

/-- The exact forms `U ↦ d(f|_U)` of a global function `f` on `A` are compatible under
restriction, so lie in `ω_A = Γ(A, Ω¹_{A/S})`. -/
theorem D_mem_globalOneForms {R : Type u} [CommRing R] (A : Over (Spec (.of R)))
    (f : Γ(A.left, ⊤)) :
    (fun _U : A.left.affineOpens =>
      KaehlerDifferential.D R _ ((A.left.presheaf.map (homOfLE le_top).op).hom f)) ∈
      globalOneForms A := fun _U V h => by
  rw [restrictKaehler_D, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The affine line `Spec R[X] ⟶ Spec R`. -/
noncomputable abbrev affineLine (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))

/-- The affine line `Spec R[X]` over a nonzero `R` has `dX ≠ 0` in
`Γ(𝔸¹, Ω¹_{𝔸¹/R})`, so `ω_{𝔸¹} ≠ 0`. -/
theorem globalOneForms_affineLine_ne_bot (R : Type u) [CommRing R] [Nontrivial R] :
    globalOneForms (affineLine R) ≠ ⊥ := by
  let A := affineLine R
  let iso := Scheme.ΓSpecIso (.of (Polynomial R))
  have htop : IsAffineOpen (⊤ : A.left.Opens) := isAffineOpen_top (Spec (.of (Polynomial R)))
  have hid : A.left.presheaf.map (homOfLE (le_top : (⊤ : A.left.Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE (le_top : (⊤ : A.left.Opens) ≤ ⊤)) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
  let : Algebra Γ(A.left, ⊤) (Polynomial R) := iso.hom.hom.toAlgebra
  have key : (Scheme.ΓSpecIso (.of R)).inv ≫ (A.hom : A.left ⟶ Spec (.of R)).appTop ≫
      A.left.presheaf.map (homOfLE le_top).op ≫ iso.hom =
      CommRingCat.ofHom (algebraMap R (Polynomial R)) := by
    rw [hid, Category.id_comp]
    change (Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))).appTop ≫ iso.hom = _
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have : IsScalarTower R Γ(A.left, ⊤) (Polynomial R) := .of_algebraMap_eq' <| by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
    simp only [Category.assoc, key, CommRingCat.hom_ofHom]
  let f : Γ(A.left, ⊤) := iso.inv.hom Polynomial.X
  have hf : algebraMap Γ(A.left, ⊤) (Polynomial R) f = Polynomial.X := by
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  intro hbot
  have hmem := D_mem_globalOneForms A f
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem ⟨⊤, htop⟩
  simp only [hid, CommRingCat.id_apply, Pi.zero_apply] at h0
  have h1 := congrArg (KaehlerDifferential.map R R Γ(A.left, ⊤) (Polynomial R)) h0
  rw [KaehlerDifferential.map_D, hf, map_zero] at h1
  have h2 := congrArg (Derivation.liftKaehlerDifferential
    (Polynomial.mkDerivation R (1 : Polynomial R))) h1
  rw [Derivation.liftKaehlerDifferential_comp_D, Polynomial.mkDerivation_X, map_zero] at h2
  exact one_ne_zero h2

end AlgebraicGeometry.AbelianScheme

end
