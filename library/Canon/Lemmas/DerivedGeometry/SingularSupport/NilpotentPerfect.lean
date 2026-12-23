import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Amplitude
import Canon.Lemmas.DerivedGeometry.SingularSupport.DualDerivations
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion
import Canon.Lemmas.DerivedGeometry.SingularSupport.PointBound
import Canon.Lemmas.RingTheory.MaximalIdealGenerators
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Nilpotent classes of degree two force perfectness

Over a semifree algebra with finitely generated `H₀` over a field of characteristic zero and
perfect differentials of amplitude `[0, 1]`, let `F` be semifree with finitely many generators in
each degree, none below some degree, and homology bounded above.  If all classes of degree two
act on `F` with null-homotopic powers of one order, the homology at all closed points is bounded
by one number, so `F` is a retract up to homotopy of a module on finitely many generators.

* `DerivedGeometry.SemifreeModule.isRetractOfFinite_of_nilpotent`.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

namespace DerivedGeometry

/-- Maximal ideals of a finitely generated algebra over a field have boundedly many generators. -/
theorem exists_bound_generators_maximal (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ n : ℕ, ∀ m : Ideal A, m.IsMaximal →
      ∃ g : Fin n → A, Ideal.span (Set.range g) = m := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k A›
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨g, hg⟩ := MvPolynomial.exists_span_range_eq_of_isMaximal (m.comap f)
    (Ideal.comap_isMaximal_of_surjective f hf)
  refine ⟨fun i => f (g i), ?_⟩
  rw [show (Set.range fun i => f (g i)) = f '' Set.range g from Set.range_comp f g,
    ← Ideal.map_span, hg, Ideal.map_comap_of_surjective f hf]

namespace SemifreeModule

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- **Nilpotence forces perfectness.** -/
theorem isRetractOfFinite_of_nilpotent [Fact (IsSemifree R)] (G : FreeGenerators R)
    [Algebra.FiniteType k R.zeroHomology]
    (hA : (differentials R).IsPerfectOfTorAmplitude 0 1) {Q : SemifreeModule R.obj}
    (hQ : IsSemifreeResolution Q (differentials R))
    (hQfin : ∀ q, {i | Q.degree i = q}.Finite)
    (hQvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal → ∀ q, 2 ≤ q →
      (Q.baseChange (residueMap (fun _ he _ ha => G.eq_zero_of_neg he ha) m).hom
        ).toDGModule.HomologyVanishes q)
    {s : ℕ} (ξ : Fin s → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ x : DegreeTwoClass R,
      x ∈ Submodule.span R.zeroHomology (Set.range fun t => homClass (ξ t)))
    {F : SemifreeModule R.obj} (hfin : ∀ q, {i | F.degree i = q}.Finite) {a : ℤ}
    (hbelow : ∀ i, a ≤ F.degree i) {c : ℤ} (hF : ∀ n, c < n → F.toDGModule.HomologyVanishes n)
    {p : ℕ}
    (hnil : ∀ η, ∃ h ∈ DGModule.gradedHom F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1),
      ∀ x, F.toDGModule.d (h x) + h (F.toDGModule.d x) =
        (⇑(F.chiMap (derivationOfCycle η)))^[p] x) :
    F.IsRetractOfFinite := by
  classical
  obtain ⟨Q₀, hQ₀, -, hamp⟩ := hA
  obtain ⟨N, hN⟩ := exists_bound_generators_maximal k R.zeroHomology
  have hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0 := fun _ he _ ha => G.eq_zero_of_neg he ha
  refine isRetractOfFinite_of_residue_vanishing hR (N := c + N + 2 * p * (s + N)) hfin hbelow
    fun m hm n hn => ?_
  obtain ⟨g₀, hg₀⟩ := hN m hm
  choose g hg using fun i => toZeroHomology_surjective (R := R) (g₀ i)
  let _ : Field (R.zeroHomology ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (R.zeroHomology ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (R.zeroHomology ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k (R.zeroHomology ⧸ m)
  refine G.homologyVanishes_residue hR
    (fun d hd M _ _ z hz hzd => G.exists_linearDWith_eq hQ₀ hamp M hd z hz hzd) ξ hξ g
    (fun i => by rw [hg, ← hg₀]; exact Ideal.subset_span ⟨i, rfl⟩)
    (hg₀.ge.trans (by simp only [hg]; exact le_rfl)) (fun φ _ hφ => ?_) hnil hF hn
  refine exists_homCycle_of_linearForm G hR hQ hQfin hQvan φ fun i hi => ?_
  rw [Finsupp.linearCombination_apply]
  exact Eq.trans (Finsupp.sum_congr fun j _ => Algebra.smul_def _ _) (hφ i hi)

end SemifreeModule

end DerivedGeometry
