import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Points factor locally through an open cover by spectra

A point over `Spec R` of a scheme over `k` covered by open spectra factors through one of them on
each member of a finite cover of `Spec R` by basic opens.

## Main result

* `AlgebraicGeometry.exists_away_factor_of_iUnion`
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} {R : Type u} [CommRing R]
  [Algebra k R] {ι : Type*} {A : ι → Type u} [∀ a, CommRing (A a)] [∀ a, Algebra k (A a)]

/-- **A point factors locally through an open cover by spectra.** -/
theorem exists_away_factor_of_iUnion
    (u : ∀ a, (Spec (.of (A a))).asOver (Spec (CommRingCat.of k)) ⟶ P)
    [∀ a, IsOpenImmersion (u a).left] (hu : (⋃ a, Set.range (u a).left) = Set.univ)
    (x : (Spec (.of R)).asOver (Spec (CommRingCat.of k)) ⟶ P) :
    ∃ (N : ℕ) (g : Fin N → R), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ (a : ι) (φ : A a →ₐ[k] Localization.Away (g j)),
        algHomEquivSpec (IsScalarTower.toAlgHom k R (Localization.Away (g j))) ≫ x =
          algHomEquivSpec φ ≫ u a := by
  let xc : PrimeSpectrum R → P.left := x.left
  have hloc : ∀ p : PrimeSpectrum R, ∃ b : R, b ∉ p.asIdeal ∧ ∃ a,
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) ⊆ xc ⁻¹' Set.range (u a).left := fun p => by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hu.ge (Set.mem_univ (xc p)))
    obtain ⟨_, ⟨b, rfl⟩, hb, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ xc ⁻¹' Set.range (u a).left from ha)
        ((u a).left.isOpenEmbedding.isOpen_range.preimage x.left.continuous)
    exact ⟨b, hb, a, hsub⟩
  choose b hb a hsub using hloc
  have htop : Ideal.span (Set.range b) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hb ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  obtain ⟨T, hT, hTtop⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  let e := T.equivFin.symm
  refine ⟨T.card, fun j => (e j).1, ?_, fun j => ?_⟩
  · rw [← hTtop, show (fun j => (e j).1) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe]
  · obtain ⟨p, hp⟩ := hT (e j).2
    refine ⟨a p, ?_⟩
    let l := algHomEquivSpec (IsScalarTower.toAlgHom k R (Localization.Away (e j).1)) ≫ x
    have hr : Set.range l.left ⊆ Set.range (u (a p)).left := by
      rintro _ ⟨q, rfl⟩
      refine hsub p ?_
      rw [hp]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (e j).1) (e j).1).le
        (Set.mem_range_self (f := PrimeSpectrum.comap (algebraMap R _)) q)
    let v : (Spec (.of (Localization.Away (e j).1))).asOver (Spec (CommRingCat.of k)) ⟶
        (Spec (.of (A (a p)))).asOver (Spec (CommRingCat.of k)) :=
      Over.homMk (IsOpenImmersion.lift (u (a p)).left l.left hr) (by
        rw [← Over.w (u (a p)), IsOpenImmersion.lift_fac_assoc]
        exact Over.w l)
    refine ⟨algHomEquivSpec.symm v, Over.OverMorphism.ext ?_⟩
    rw [Equiv.apply_symm_apply, Over.comp_left]
    exact (IsOpenImmersion.lift_fac (u (a p)).left l.left hr).symm

end AlgebraicGeometry
