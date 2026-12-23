import Canon.DerivedGeometry.DG.SingularityLocus.Kernel
import Canon.Lemmas.DerivedGeometry.SingularSupport.PullbackClass
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Evaluations that annihilate the image of classes

Let `φ : R ⟶ R'` be a map of semifree algebras.  A point of the singularities over `R'` in the
kernel of the singular codifferential gives compatible evaluations, at a point of the singularities
of `R` and at one of `Spec H₀(R')`, under which every combination of classes of `R` that is the
image of a class of `R'` vanishes.  When `R` is quasi-smooth such evaluations come from a point of
the kernel.

## Main definitions and results

* `DerivedGeometry.DG.IsRelatedCombination φ b ξ ξ'`: the classes `ξ i` combine to `ξ'`;
* `DerivedGeometry.DG.AnnihilatesImageAt φ p q`: there are such evaluations at `p` and `q`;
* `DerivedGeometry.DG.AnnihilatesImage.annihilatesImageAt` and
  `DerivedGeometry.DG.AnnihilatesImageAt.exists_annihilatesImage`: points of the kernel.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] (φ : R ⟶ R')

/-- The classes `ξ i` of `R`, with coefficients `b i`, *combine to* the class `ξ'` of `R'` if it has
the image `∑ b i ξ i` in the maps from the differentials of `R` to `R'`. -/
def IsRelatedCombination {m : ℕ} (b : Fin m → zeroCycles R') (ξ : Fin m → DegreeTwoClass R)
    (ξ' : DegreeTwoClass R') : Prop :=
  tangentClassMap φ ξ' = ∑ i, R'.toZeroHomology (b i) • pullbackClass φ (ξ i)

/-- In some field that contains the residue fields of `p` and `q` compatibly the value
`∑ b i (q) ξ i (p)` vanishes whenever the classes `ξ i` combine with coefficients `b i` to a class
of `R'`. -/
def AnnihilatesImageAt (p : PrimeSpectrum (SingularityRing R))
    (q : PrimeSpectrum (zeroHomology R')) : Prop :=
  ∃ (K : Type u) (_ : Field K) (evalP : SingularityRing R →+* K) (evalQ : zeroHomology R' →+* K),
    RingHom.ker evalP = p.asIdeal ∧ RingHom.ker evalQ = q.asIdeal ∧
      evalP.comp (algebraMap (zeroHomology R) (SingularityRing R)) =
        evalQ.comp (zeroHomologyMap φ).toRingHom ∧
      ∀ (m : ℕ) (b : Fin m → zeroCycles R') (ξ : Fin m → DegreeTwoClass R)
        (ξ' : DegreeTwoClass R'), IsRelatedCombination φ b ξ ξ' →
          ∑ i, evalQ (R'.toZeroHomology (b i)) * evalP (SymmetricAlgebra.ι _ _ (ξ i)) = 0

variable {φ}

/-- The value of the image of a class on a combination. -/
theorem singularCodifferential_ι_eq_sum {m : ℕ} {b : Fin m → zeroCycles R'}
    {ξ : Fin m → DegreeTwoClass R} {ξ' : DegreeTwoClass R'} (h : IsRelatedCombination φ b ξ ξ') :
    singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ') =
      ∑ i, algebraMap _ _ (R'.toZeroHomology (b i)) *
        singularityProjection φ (SymmetricAlgebra.ι _ _ (ξ i)) := by
  rw [singularCodifferential_ι, h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, Algebra.smul_def, singularityProjection_ι]

/-- **A point of the kernel gives evaluations that annihilate the image.** -/
theorem AnnihilatesImage.annihilatesImageAt {x : PrimeSpectrum (SingularityRingAlong φ)}
    (h : AnnihilatesImage φ x) :
    AnnihilatesImageAt φ (PrimeSpectrum.comap (singularityProjection φ) x)
      (PrimeSpectrum.comap (algebraMap (zeroHomology R') (SingularityRingAlong φ)) x) := by
  let ev : SingularityRingAlong φ →+* x.asIdeal.ResidueField := algebraMap _ _
  have hev : RingHom.ker ev = x.asIdeal := Ideal.ker_algebraMap_residueField _
  refine ⟨x.asIdeal.ResidueField, inferInstance, ev.comp (singularityProjection φ),
    ev.comp (algebraMap _ _), ?_, ?_, RingHom.ext fun a =>
      congrArg ev (singularityProjection_algebraMap φ a), fun m b ξ ξ' hb => ?_⟩
  · rw [← RingHom.comap_ker, hev]
    rfl
  · rw [← RingHom.comap_ker, hev]
    rfl
  · have h0 : singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ') ∈ RingHom.ker ev := by
      rw [hev]
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 h ⟨ξ', rfl⟩
    rw [RingHom.mem_ker, singularCodifferential_ι_eq_sum hb, map_sum] at h0
    exact (Finset.sum_congr rfl fun i _ => (map_mul ev _ _).symm).trans h0

/-- **The zero section lies under the kernel**: a point of it does as soon as the point of
`Spec H₀(R)` below it lifts to `Spec H₀(R')`. -/
theorem exists_annihilatesImage_of_mem_zeroSectionLocus (φ : R ⟶ R')
    {p : PrimeSpectrum (SingularityRing R)} (hp : p ∈ zeroSectionLocus R)
    {q : PrimeSpectrum (zeroHomology R')}
    (hq : PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom q =
      PrimeSpectrum.comap (algebraMap (zeroHomology R) (SingularityRing R)) p) :
    ∃ x, AnnihilatesImage φ x ∧ PrimeSpectrum.comap (singularityProjection φ) x = p := by
  let o : SingularityRingAlong φ →ₐ[zeroHomology R'] zeroHomology R' :=
    SymmetricAlgebra.algebraMapInv
  have ho : ∀ ζ, o (SymmetricAlgebra.ι _ _ ζ) = 0 := SymmetricAlgebra.algebraMapInv_ι
  have key : ∀ s, ∃ a, s - algebraMap (zeroHomology R) (SingularityRing R) a ∈ p.asIdeal ∧
      o (singularityProjection φ s) = zeroHomologyMap φ a := fun s => by
    induction s using SymmetricAlgebra.induction with
    | algebraMap a =>
      exact ⟨a, by rw [sub_self]; exact zero_mem _, by
        rw [singularityProjection_algebraMap, AlgHom.commutes]; rfl⟩
    | ι ξ =>
      exact ⟨0, by rw [map_zero, sub_zero]; exact hp ⟨ξ, rfl⟩, by
        rw [singularityProjection_ι, ho, map_zero]⟩
    | mul s t hs ht =>
      obtain ⟨a, ha, ha'⟩ := hs
      obtain ⟨b, hb, hb'⟩ := ht
      refine ⟨a * b, ?_, by rw [map_mul, map_mul, ha', hb', map_mul]⟩
      rw [map_mul, show s * t - algebraMap _ _ a * algebraMap _ _ b =
        (s - algebraMap _ _ a) * t + algebraMap _ _ a * (t - algebraMap _ _ b) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
    | add s t hs ht =>
      obtain ⟨a, ha, ha'⟩ := hs
      obtain ⟨b, hb, hb'⟩ := ht
      refine ⟨a + b, ?_, by rw [map_add, map_add, ha', hb', map_add]⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
  refine ⟨PrimeSpectrum.comap o.toRingHom q, ?_, PrimeSpectrum.ext (Ideal.ext fun s => ?_)⟩
  · rintro _ ⟨ξ', rfl⟩
    change o (singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ')) ∈ q.asIdeal
    rw [singularCodifferential_ι, ho]
    exact zero_mem _
  · obtain ⟨a, ha, ha'⟩ := key s
    change o (singularityProjection φ s) ∈ q.asIdeal ↔ s ∈ p.asIdeal
    rw [ha']
    refine (iff_of_eq (congrArg (a ∈ PrimeSpectrum.asIdeal ·) hq)).trans ?_
    have h := Submodule.sub_mem_iff_left (x := s) p.asIdeal ha
    rwa [sub_sub_cancel] at h

variable [Algebra ℚ k] [IsNoetherianRing k] [Algebra.FiniteType k (zeroHomology R)]

/-- Every class is the image of a combination of classes of a quasi-smooth algebra. -/
theorem exists_isRelatedCombination (hR : IsSemifree R) (hR' : IsSemifree R')
    (hq : IsQuasiSmoothAlgebra ⟨R, hR⟩) (φ : R ⟶ R') (ξ' : DegreeTwoClass R') :
    ∃ (m : ℕ) (b : Fin m → zeroCycles R') (ξ : Fin m → DegreeTwoClass R),
      IsRelatedCombination φ b ξ ξ' := by
  obtain ⟨m, t, ζ, hζ⟩ := Submodule.mem_span_set'.1 (span_range_pullbackClass hR hR' hq φ ▸
    Submodule.mem_top : tangentClassMap φ ξ' ∈ _)
  choose b hb using fun i => toZeroHomology_surjective (t i)
  choose ξ hξ using fun i => (ζ i).2
  exact ⟨m, b, ξ, hζ.symm.trans (Finset.sum_congr rfl fun i _ => by rw [hb, hξ])⟩

/-- **Evaluations that annihilate the image come from a point of the kernel**, if the source is
quasi-smooth. -/
theorem AnnihilatesImageAt.exists_annihilatesImage (hR : IsSemifree R) (hR' : IsSemifree R')
    (hq : IsQuasiSmoothAlgebra ⟨R, hR⟩) {p : PrimeSpectrum (SingularityRing R)}
    {q : PrimeSpectrum (zeroHomology R')} (h : AnnihilatesImageAt φ p q) :
    ∃ x, AnnihilatesImage φ x ∧ PrimeSpectrum.comap (singularityProjection φ) x = p := by
  obtain ⟨K, _, evalP, evalQ, hP, -, hc, hann⟩ := h
  obtain ⟨ev, hev, hevQ⟩ := exists_singularityRingAlong_eval hR hR' hq φ evalP evalQ hc.symm
  refine ⟨⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩, (PrimeSpectrum.mem_zeroLocus _ _).2 ?_,
    PrimeSpectrum.ext ?_⟩
  · rintro _ ⟨ξ', rfl⟩
    obtain ⟨m, b, ξ, hb⟩ := exists_isRelatedCombination hR hR' hq φ ξ'
    refine RingHom.mem_ker.2 ?_
    refine (congrArg ev (singularCodifferential_ι_eq_sum hb)).trans (Eq.trans ?_ (hann m b ξ ξ' hb))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_mul ev _ _).trans ?_
    exact congrArg₂ (· * ·) (RingHom.congr_fun hevQ _) (RingHom.congr_fun hev _)
  · rw [PrimeSpectrum.comap_asIdeal, RingHom.comap_ker, hev, hP]

end DerivedGeometry.DG
