/-
The maximal abelian torsion of a smooth Euler structure of a three-manifold exists and is unique.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.Characters
import Canon.EulerStructure.Canonical
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Transfer
import Canon.Lemmas.CWComplex.TwistedAugmentation
import Canon.Lemmas.EulerStructure.IntegralityCore
import Canon.Lemmas.EulerStructure.TorsionFieldMap
import Canon.Lemmas.EulerStructure.TorsionSign
import Canon.Lemmas.EulerStructure.VertexShift

/-!
# The torsion `τ(M, e, ω)` does not depend on the triangulation

For a closed connected oriented three-manifold every component of `Q(H₁(M))` is a countable field
of characteristic zero, so it embeds in `ℂ`, and the torsions there at the non-trivial characters
do not depend on the triangulation; at the trivial one the torsion is zero, the twisted complex
not being acyclic.  So all triangulations give the same maximal abelian torsion.

* `SmoothEulerStructure.exists_forall_isEulerTorsion_iff`: the torsion at every homomorphism
  to `ℂ`.
* `SmoothEulerStructure.existsUnique_isMaximalAbelianTorsion`: the torsion exists and is unique.
-/

open CategoryTheory AlgebraicTopology Topology Set
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace Topology.CWComplex.IsEulerTorsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

/-- At a homomorphism that sends every class to `1` the torsion is `0`. -/
theorem eq_zero_of_forall_of_eq_one [Nonempty X]
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    (hφ : ∀ g, φ (MonoidAlgebra.of ℤ _ g) = 1) {e : EulerStructure X}
    {w : HomologyOrientation X} {t : F} (h : IsEulerTorsion φ e w t) : t = 0 := by
  obtain ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, -, ⟨c, -, rfl⟩, -, -, -, -, rfl⟩ := h
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  rw [Torsion.acyclicTorsion_of_not_acyclic c
    (not_acyclic_twistedCellularChainComplex_of_forall_eq_one f hp.1.toMultiplicative φ hφ i₀),
    mul_zero]

end Topology.CWComplex.IsEulerTorsion

/-- A finitely generated commutative group is countable. -/
theorem AddCommGroup.countable_of_fg (A : Type u) [AddCommGroup A] (h : AddGroup.FG A) :
    Countable A := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 h
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' ℤ A
  exact hg.countable

namespace GroupRing

/-- The ring of fractions of the integral group ring of a countable group is countable. -/
theorem countable_fractionRing (H : Type u) [CommGroup H] [Countable H] :
    Countable (FractionRing (MonoidAlgebra ℤ H)) := by
  have : Countable (MonoidAlgebra ℤ H) := MonoidAlgebra.coeff_injective.countable
  exact Function.Surjective.countable
    (f := fun p : MonoidAlgebra ℤ H × nonZeroDivisors (MonoidAlgebra ℤ H) =>
      IsLocalization.mk' (FractionRing (MonoidAlgebra ℤ H)) p.1 p.2) fun z => by
    obtain ⟨a, s, h⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MonoidAlgebra ℤ H)) z
    exact ⟨(a, s), h⟩

/-- The residue fields of the ring of fractions of an integral group ring have characteristic
zero. -/
theorem charZero_residueField {H : Type u} [CommGroup H]
    (𝔪 : MaximalSpectrum (FractionRing (MonoidAlgebra ℤ H))) :
    CharZero (FractionRing (MonoidAlgebra ℤ H) ⧸ 𝔪.asIdeal) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  have hnzd : (n : MonoidAlgebra ℤ H) ∈ nonZeroDivisors (MonoidAlgebra ℤ H) := by
    refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
    rw [mul_comm, ← nsmul_eq_mul] at hx
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    have := congrArg (fun y : MonoidAlgebra ℤ H => y.coeff g) hx
    simpa [h0, -nsmul_eq_mul] using this
  have hu := (IsLocalization.map_units (FractionRing (MonoidAlgebra ℤ H))
    (⟨_, hnzd⟩ : nonZeroDivisors (MonoidAlgebra ℤ H))).map (Ideal.Quotient.mk 𝔪.asIdeal)
  have : (0 : FractionRing (MonoidAlgebra ℤ H) ⧸ 𝔪.asIdeal) ≠ 1 :=
    have := Ideal.Quotient.nontrivial_iff.2 𝔪.isMaximal.ne_top
    zero_ne_one
  simp only [map_natCast] at hu
  rw [hn, isUnit_zero_iff] at hu
  exact this hu

end GroupRing

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The torsion in `ℂ` does not depend on the triangulation.**  One number is the value of the
torsion in every triangulation, for every combinatorial Euler structure corresponding to `σ`. -/
theorem exists_forall_isEulerTorsion_iff (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M) (w : AlgebraicTopology.HomologyOrientation M)
    (ψ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+* ℂ) :
    ∃ τ : ℂ, ∀ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
      IsCanonical (𝓡 3) T E σ → ∀ t : ℂ,
        (Topology.CWComplex.IsEulerTorsion ψ E w t ↔ t = τ) := by
  let χ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ :=
    (ψ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits
  by_cases hχ : χ = 1
  · have h1 : ∀ g, ψ (MonoidAlgebra.of ℤ _ g) = 1 := fun g =>
      congrArg Units.val (DFunLike.congr_fun hχ g)
    refine ⟨0, fun T cw fin E _ t => ⟨fun ht => ht.eq_zero_of_forall_of_eq_one h1, ?_⟩⟩
    rintro rfl
    obtain ⟨s, hs, -⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique ψ E w
    exact hs.eq_zero_of_forall_of_eq_one h1 ▸ hs
  have hψ : (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp χ)).toRingHom = ψ := by
    refine MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun g => ?_)
    exact MonoidAlgebra.lift_of _ _
  obtain ⟨ωM, hωM, T₀, cw₀, fin₀, -, -⟩ := CGP.exists_canonicalData o σ
  obtain ⟨τ, hτ⟩ := exists_forall_isEulerTorsion_iff_of_character o σ ωM hωM χ hχ
  rw [hψ] at hτ
  have hsign : w = ωM ∨ w = -ωM := by
    obtain ⟨k, hS, hk⟩ := Topology.CWComplex.IsEulerTorsion.exists_gradedBasis (X := M) (cw := cw₀)
      (fin := fin₀)
    rcases AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg hS hk w with h | h <;>
      rcases AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg hS hk ωM
        with h' | h'
    · exact Or.inl (h.unique h')
    · exact Or.inr (h.unique h')
    · exact Or.inr ((neg_neg w).symm.trans (congrArg Neg.neg (h.unique h')))
    · exact Or.inl (neg_injective (h.unique h'))
  rcases hsign with rfl | rfl
  · exact ⟨τ, hτ⟩
  · exact ⟨-τ, fun T cw fin E hE t => Topology.CWComplex.IsEulerTorsion.neg_iff.trans
      ((hτ T cw fin E hE (-t)).trans neg_eq_iff_eq_neg)⟩

/-- **The maximal abelian torsion of a smooth Euler structure is well defined.**  For a closed
connected oriented three-manifold `M`, a smooth Euler structure `e` and a homology orientation
`w`, exactly one element of `Q(H₁(M))` is the torsion `τ(M, e, w)`. -/
theorem existsUnique_isMaximalAbelianTorsion (o : Manifold.Orientation (𝓡 3) M)
    (e : SmoothEulerStructure (𝓡 3) M) (w : AlgebraicTopology.HomologyOrientation M) :
    ∃! q, IsMaximalAbelianTorsion (𝓡 3) e w q := by
  obtain ⟨-, -, T, cw, fin, E, hE⟩ := CGP.exists_canonicalData o e
  obtain ⟨q, hq, huniq⟩ :=
    Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace E w
  have hfg : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    Topology.CWComplex.homology_one_fg (X := M)
  have := AddCommGroup.countable_of_fg _ hfg
  have : Countable (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    Multiplicative.ofAdd.surjective.countable
  refine ⟨q, ⟨⟨T, cw, fin, E, hE, hq⟩, fun T' cw' fin' E' hE' 𝔪 => ?_⟩, ?_⟩
  · let := Ideal.Quotient.field 𝔪.asIdeal
    have := GroupRing.countable_fractionRing (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    have := GroupRing.charZero_residueField 𝔪
    have : Countable (FractionRing (MonoidAlgebra ℤ (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) ⧸ 𝔪.asIdeal) :=
      Ideal.Quotient.mk_surjective.countable
    obtain ⟨ι⟩ := CurveField.Descent.nonempty_ringHom_complex (FractionRing (MonoidAlgebra ℤ
      (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) ⧸ 𝔪.asIdeal)
    obtain ⟨τ, hτ⟩ := exists_forall_isEulerTorsion_iff o e w
      (ι.comp ((Ideal.Quotient.mk 𝔪.asIdeal).comp (algebraMap _ _)))
    refine (Topology.CWComplex.IsEulerTorsion.map_iff (cw := cw') (fin := fin') ι).1 ?_
    refine (hτ T' cw' fin' E' hE' _).2 ((hτ T cw fin E hE _).1 ?_)
    exact Topology.CWComplex.IsEulerTorsion.map (cw := cw) (fin := fin) (hq 𝔪) ι
  · rintro q' ⟨-, hall⟩
    exact huniq q' (hall T cw fin E hE)

end SmoothEulerStructure

end
