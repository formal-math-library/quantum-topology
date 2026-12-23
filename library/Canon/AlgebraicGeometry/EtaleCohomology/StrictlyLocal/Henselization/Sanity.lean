import Canon.AlgebraicGeometry.EtaleCohomology.StrictlyLocal.Henselization
import Canon.AlgebraicGeometry.Perverse.Purity
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian

universe u v u' v'

open CategoryTheory Limits Opposite TopologicalSpace

section Henselization

/-- A Henselian local ring is its own Henselization (via the identity).
Catalogue: nt-def-henselization-of-a-local-ring. -/
theorem IsHenselization.of_henselianLocalRing (A : Type u) [CommRing A] [HenselianLocalRing A] :
    IsHenselization A A where
  isLocalHom_algebraMap := isLocalHom_id A
  henselianLocalRing := inferInstance
  existsUnique_lift := fun _ _ _ g hg =>
    ⟨g, ⟨hg, by rw [Algebra.algebraMap_self, RingHom.comp_id]⟩,
      fun h hh => by rw [← hh.2, Algebra.algebraMap_self, RingHom.comp_id]⟩

/-- The ring of `2`-adic integers `ℤ_[2]` is its own Henselization: it is `𝔪`-adically complete,
hence a Henselian local ring (Hensel's lemma), so `ℤ_[2] → ℤ_[2]` has the universal property.
Catalogue: nt-def-henselization-of-a-local-ring. -/
theorem IsHenselization.padicInt_two : IsHenselization ℤ_[2] ℤ_[2] :=
  letI : HenselianLocalRing ℤ_[2] :=
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a₀ h₁ h₂ => HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _) }
  IsHenselization.of_henselianLocalRing ℤ_[2]

/-- Two Henselizations of the same local ring are isomorphic as `A`-algebras.
Catalogue: nt-def-henselization-of-a-local-ring. -/
theorem IsHenselization.exists_ringEquiv {A : Type u} {B B' : Type v} [CommRing A]
    [IsLocalRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B']
    [IsHenselization A B] [IsHenselization A B'] :
    ∃ e : B ≃+* B', (e : B →+* B').comp (algebraMap A B) = algebraMap A B' := by
  have := IsHenselization.henselianLocalRing (A := A) (B := B)
  have := IsHenselization.henselianLocalRing (A := A) (B := B')
  have := IsHenselization.isLocalHom_algebraMap (A := A) (B := B)
  have := IsHenselization.isLocalHom_algebraMap (A := A) (B := B')
  obtain ⟨f, ⟨hfl, hf⟩, -⟩ :=
    IsHenselization.existsUnique_lift (B := B) B' (algebraMap A B') inferInstance
  obtain ⟨g, ⟨hgl, hg⟩, -⟩ :=
    IsHenselization.existsUnique_lift (B := B') B (algebraMap A B) inferInstance
  obtain ⟨c, -, hu⟩ := IsHenselization.existsUnique_lift (B := B) B (algebraMap A B) inferInstance
  obtain ⟨c', -, hu'⟩ :=
    IsHenselization.existsUnique_lift (B := B') B' (algebraMap A B') inferInstance
  have hgf : g.comp f = RingHom.id B :=
    (hu _ ⟨RingHom.isLocalHom_comp g f, by rw [RingHom.comp_assoc, hf, hg]⟩).trans
      (hu _ ⟨isLocalHom_id B, RingHom.id_comp _⟩).symm
  have hfg : f.comp g = RingHom.id B' :=
    (hu' _ ⟨RingHom.isLocalHom_comp f g, by rw [RingHom.comp_assoc, hg, hf]⟩).trans
      (hu' _ ⟨isLocalHom_id B', RingHom.id_comp _⟩).symm
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, RingHom.ext fun a => RingHom.congr_fun hf a⟩

/-- `ℂ` is not the Henselization of `ℝ`: the identity and complex conjugation are two distinct
local factorizations of `ℝ → ℂ`, although `ℂ` is a Henselian local `ℝ`-algebra.
Catalogue: nt-def-henselization-of-a-local-ring. -/
theorem not_isHenselization_real_complex : ¬ IsHenselization ℝ ℂ := by
  intro h
  obtain ⟨f, -, hu⟩ :=
    IsHenselization.existsUnique_lift (A := ℝ) (B := ℂ) ℂ (algebraMap ℝ ℂ) inferInstance
  have h1 := hu (RingHom.id ℂ) ⟨isLocalHom_id ℂ, RingHom.id_comp _⟩
  have h2 := hu (starRingEnd ℂ)
    ⟨inferInstance, RingHom.ext fun r => by
      simp only [RingHom.coe_comp, Complex.coe_algebraMap, Function.comp_apply,
        Complex.conj_ofReal]⟩
  have h3 := RingHom.congr_fun (h1.trans h2.symm) Complex.I
  simp only [RingHom.id_apply, Complex.conj_I, Complex.ext_iff, Complex.I_re, Complex.neg_re,
    neg_zero, Complex.I_im, Complex.neg_im, true_and] at h3
  linarith

/-- In one universe, `IsHenselization A B` agrees with the library's earlier predicate
`RingHom.IsHenselization` (`Canon.AlgebraicGeometry.Perverse.Purity`,
rt-def-henselization-strict-henselization) for the structure map `A → B`.
Catalogue: nt-def-henselization-of-a-local-ring. -/
theorem isHenselization_iff_ringHom_isHenselization (A B : Type u) [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] :
    IsHenselization A B ↔ (algebraMap A B).IsHenselization := by
  constructor
  · intro h
    exact ⟨h.henselianLocalRing, h.isLocalHom_algebraMap,
      fun C _ _ g hg => h.existsUnique_lift C g hg⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun C _ _ g hg => h3 C g hg⟩

end Henselization
