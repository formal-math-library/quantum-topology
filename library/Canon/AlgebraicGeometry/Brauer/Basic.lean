import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Canon.Algebra.Central.Brauer
import Canon.FieldTheory.Galois.Cohomology
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.FieldTheory.IsSepClosed

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace GaloisCohomology

/-- The continuous characters `Gal(κˢ/κ) → ℚ/ℤ` of the absolute Galois group of a field `κ`,
`ℚ/ℤ` discrete: the homomorphisms with open kernel. This is `H¹(κ, ℚ/ℤ)`.
Original citation: Poonen (2017), Rational points on varieties, §6.8.2.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 Oct 2019), §1.4.3,
before Definition 1.4.9.
Catalogue: nt-con-residue-map-gersten-bloch-ogus-complex. -/
def continuousCharacters (κ : Type u) [Field κ] :
    Subgroup ((SeparableClosure κ ≃ₐ[κ] SeparableClosure κ) →*
      Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) where
  carrier := {χ | IsOpen (χ.ker : Set (SeparableClosure κ ≃ₐ[κ] SeparableClosure κ))}
  one_mem' := by
    show IsOpen (SetLike.coe (1 : (SeparableClosure κ ≃ₐ[κ] SeparableClosure κ) →*
      Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).ker)
    rw [MonoidHom.ker_one, Subgroup.coe_top]
    exact isOpen_univ
  mul_mem' {χ ψ} hχ hψ := Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker)
    (fun σ hσ => by rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 hσ.1,
      MonoidHom.mem_ker.1 hσ.2, one_mul])
    (by simpa only [Subgroup.coe_inf] using
      IsOpen.inter (s := SetLike.coe χ.ker) (t := SetLike.coe ψ.ker) hχ hψ)
  inv_mem' {χ} hχ := by
    have h : (χ⁻¹).ker = χ.ker := by
      ext σ; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    show IsOpen (SetLike.coe (χ⁻¹).ker)
    rw [h]
    exact hχ

/-- `H¹(κ, ℚ/ℤ)`, additively: the continuous characters of `Gal(κˢ/κ)` with values in `ℚ/ℤ`.
Original citation: Poonen (2017), Rational points on varieties, §6.8.2.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 Oct 2019), §1.4.3,
before Definition 1.4.9.
Catalogue: nt-con-residue-map-gersten-bloch-ogus-complex. -/
abbrev H1RatModInt (κ : Type u) [Field κ] : Type u := Additive (continuousCharacters κ)

end GaloisCohomology

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The presheaf of rings `U ↦ Γ(U, 𝒪_U)` on the small étale site `X_ét`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.1.
See more: Stacks Project, Étale Cohomology, Definition 23.3, Theorem 24.1; Modules on Sites,
Definition 23.1, Lemma 40.7.
Catalogue: nt-def-tale-line-bundle. -/
def etaleStructureRingPresheaf : X.Etaleᵒᵖ ⥤ RingCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

/-- The structure sheaf `𝒪_{X_ét}`: the sheafification of `U ↦ Γ(U, 𝒪_U)`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.1.
See more: Stacks Project, Étale Cohomology, Definition 23.3, Theorem 24.1; Modules on Sites,
Definition 23.1, Lemma 40.7.
Catalogue: nt-def-tale-line-bundle. -/
def etaleStructureSheaf : Sheaf X.smallEtaleTopology RingCat.{u} :=
  (presheafToSheaf _ _).obj X.etaleStructureRingPresheaf

/-- An *étale line bundle* on `X`: a sheaf `L` of `𝒪_{X_ét}`-modules with an étale covering
`(Uᵢ → X)` and isomorphisms `L|_{Uᵢ} ≅ 𝒪_{Uᵢ}` for all `i`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.1.
See more: Stacks Project, Étale Cohomology, Definition 23.3, Theorem 24.1; Modules on Sites,
Definition 23.1, Lemma 40.7.
Catalogue: nt-def-tale-line-bundle. -/
def IsEtaleLineBundle (M : SheafOfModules.{u} X.etaleStructureSheaf) : Prop :=
  ∃ (I : Type u) (U : I → X.Etale), X.smallEtaleTopology.CoversTop U ∧
    ∀ i, Nonempty (M.over (U i) ≅ (SheafOfModules.unit X.etaleStructureSheaf).over (U i))

/-- The category of étale line bundles on `X`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.1.
See more: Stacks Project, Étale Cohomology, Definition 23.3, Theorem 24.1; Modules on Sites,
Definition 23.1, Lemma 40.7.
Catalogue: nt-def-tale-line-bundle. -/
abbrev EtaleLineBundle : Type _ := ObjectProperty.FullSubcategory X.IsEtaleLineBundle

/-- `Pic X_ét`: the isomorphism classes of étale line bundles on `X`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.1.
See more: Stacks Project, Étale Cohomology, Definition 23.3, Theorem 24.1; Modules on Sites,
Definition 23.1, Lemma 40.7.
Catalogue: nt-def-tale-line-bundle. -/
def PicEtale : Type _ := Quotient (isIsomorphicSetoid X.EtaleLineBundle)

/-- The presheaf `U ↦ Γ(U, 𝒪_U)^×` on `X_ét`, written additively.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.4.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683.
Catalogue: nt-def-cohomological-brauer-group. -/
def etaleUnitsPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- The sheaf `𝔾_m` on `X_ét`: the sheafification of `U ↦ Γ(U, 𝒪_U)^×`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.4.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683.
Catalogue: nt-def-cohomological-brauer-group. -/
def etaleGm : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj X.etaleUnitsPresheaf

/-- The *(cohomological) Brauer group* `Br X := H²_ét(X, 𝔾_m)`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.4.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 Oct 2019),
Definition 3.2.1; Várilly-Alvarado, Arithmetic of del Pezzo surfaces, 3.2; Anschütz, Lecture notes
on Lubin-Tate spaces.
Catalogue: nt-def-cohomological-brauer-group. -/
def brauerGroup : AddCommGrpCat.{u} := (X.etaleCohomology 2).obj X.etaleGm

/-- The Brauer group `Br R := Br (Spec R)` of a commutative ring.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.4.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 Oct 2019),
Definition 3.2.1; Várilly-Alvarado, Arithmetic of del Pezzo surfaces, 3.2; Anschütz, Lecture notes
on Lubin-Tate spaces.
Catalogue: nt-def-cohomological-brauer-group. -/
abbrev _root_.CommRingCat.brauerGroup (R : CommRingCat.{u}) : AddCommGrpCat.{u} :=
  (Spec R).brauerGroup

end AlgebraicGeometry.Scheme
