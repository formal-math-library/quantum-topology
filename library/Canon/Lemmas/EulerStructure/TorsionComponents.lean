/-
The maximal abelian torsion as a direct sum of torsions.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.EulerStructure.TorsionFieldMap

/-!
# The components of the maximal abelian torsion

The ring of fractions `Q(H)` of the group ring of a finitely generated abelian group is a finite
direct sum of fields.  The maximal abelian torsion is the direct sum of the torsions for the
projections to these fields, whichever splitting is used.

## Main results

* `Topology.CWComplex.isMaximalAbelianTorsion_iff_forall_component`: the torsion by its components.
-/

open AlgebraicTopology

universe u v

/-- The maximal ideals of a finite product of fields are the kernels of the projections. -/
theorem MaximalSpectrum.exists_asIdeal_eq_ker {Q : Type*} [CommRing Q] {ι : Type*} [Finite ι]
    {F : ι → Type*} [∀ r, Field (F r)] (σ : Q ≃+* ∀ r, F r) (𝔪 : MaximalSpectrum Q) :
    ∃ r, 𝔪.asIdeal = RingHom.ker ((Pi.evalRingHom F r).comp σ.toRingHom) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ : ∃ r, σ.symm (Pi.single r 1) ∉ 𝔪.asIdeal := by
    by_contra! h
    refine 𝔪.isMaximal.ne_top (𝔪.asIdeal.eq_top_iff_one.2 ?_)
    rw [← map_one σ.symm, ← Finset.univ_sum_single (1 : ∀ r, F r), map_sum]
    exact sum_mem fun r _ => h r
  have hm : (RingHom.ker ((Pi.evalRingHom F r).comp σ.toRingHom)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ ((Function.surjective_eval r).comp σ.surjective)
  refine ⟨r, (hm.eq_of_le 𝔪.isMaximal.ne_top fun x hx => ?_).symm⟩
  refine (𝔪.isMaximal.isPrime.mem_or_mem (x := x) (y := σ.symm (Pi.single r 1)) ?_).resolve_right hr
  have h0 : x * σ.symm (Pi.single r 1) = 0 := by
    refine σ.injective (funext fun s => ?_)
    by_cases hs : s = r
    · subst hs
      simp [show σ x s = 0 from hx]
    · simp [hs]
  exact h0 ▸ zero_mem _

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- **The maximal abelian torsion is the direct sum of torsions.**  Let `σ` split the ring of
fractions `Q(H)` of the group ring of `H = H₁(X)` into finitely many fields `F r`.  Then `q` is the
maximal abelian torsion of `e` and `ω` exactly if its component in every `F r` is the torsion of `e`
and `ω` for the composition of the inclusion `ℤ[H] → Q(H)` and the projection `Q(H) → F r`. -/
theorem isMaximalAbelianTorsion_iff_forall_component [ConnectedSpace X] {ι : Type*}
    [_root_.Finite ι] {F : ι → Type v} [∀ r, Field (F r)] (e : EulerStructure X)
    (ω : HomologyOrientation X)
    (σ : FractionRing (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) ≃+* ∀ r, F r)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) :
    IsMaximalAbelianTorsion e ω q ↔ ∀ r, IsEulerTorsion
      (((Pi.evalRingHom F r).comp σ.toRingHom).comp (algebraMap _ _)) e ω (σ q r) := by
  have key (𝔪 : MaximalSpectrum (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X)))))) (r : ι)
      (h : 𝔪.asIdeal = RingHom.ker ((Pi.evalRingHom F r).comp σ.toRingHom)) :
      letI := Ideal.Quotient.field 𝔪.asIdeal
      IsEulerTorsion ((Ideal.Quotient.mk 𝔪.asIdeal).comp (algebraMap _ _)) e ω
        (Ideal.Quotient.mk 𝔪.asIdeal q) ↔ IsEulerTorsion
          (((Pi.evalRingHom F r).comp σ.toRingHom).comp (algebraMap _ _)) e ω (σ q r) := by
    let := Ideal.Quotient.field 𝔪.asIdeal
    exact (IsEulerTorsion.map_iff (Ideal.Quotient.lift 𝔪.asIdeal
      ((Pi.evalRingHom F r).comp σ.toRingHom) fun x hx => (h ▸ hx :))).symm
  refine ⟨fun h r => ?_, fun h 𝔪 => ?_⟩
  · exact (key ⟨_, RingHom.ker_isMaximal_of_surjective _
      ((Function.surjective_eval r).comp σ.surjective)⟩ r rfl).1 (h _)
  · obtain ⟨r, hr⟩ := MaximalSpectrum.exists_asIdeal_eq_ker σ 𝔪
    exact (key 𝔪 r hr).2 (h r)

end Topology.CWComplex
