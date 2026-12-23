import Canon.FieldTheory.PseudoAlgebraicallyClosed
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace IsPseudoAlgebraicallyClosed

/-- An open subscheme of a geometrically reduced `S`-scheme is geometrically reduced. -/
theorem geometricallyReduced_comp_of_isOpenImmersion {U X S : Scheme.{u}} (i : U ⟶ X)
    (g : X ⟶ S) [IsOpenImmersion i] [GeometricallyReduced g] : GeometricallyReduced (i ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have : IsReduced (pullback g y) :=
    pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := g)) K y
  exact isReduced_of_isOpenImmersion
    ((pullbackRightPullbackFstIso g y i).inv ≫ pullback.snd i (pullback.fst g y))

/-- An algebraically closed field is pseudo-algebraically closed: a geometrically integral variety
over `k = k̄` is nonempty and quasi-compact, so it has a closed point, which is a `k`-point. -/
theorem isPseudoAlgebraicallyClosed_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    IsPseudoAlgebraicallyClosed k := by
  refine ⟨fun X f _ _ ↦ ?_⟩
  obtain ⟨x₀, -⟩ := (inferInstance : Surjective f).surj (IsLocalRing.closedPoint k)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton ⟨x₀, Set.mem_univ _⟩
  exact ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx⟩

/-- The algebraic closure `ℚ̄` of `ℚ` is pseudo-algebraically closed: a concrete instance of the
source's first example (separably, in particular algebraically, closed fields are PAC; Poonen,
Appendix B.5, Examples of PAC fields). -/
instance algClosureRat : IsPseudoAlgebraicallyClosed (AlgebraicClosure ℚ) :=
  isPseudoAlgebraicallyClosed_of_isAlgClosed _

/-- A finite field is not pseudo-algebraically closed: the complement in `𝔸¹_k` of the (finitely
many, closed) images of the `k`-points of `𝔸¹_k` is a geometrically integral variety over `k`
with no `k`-point. -/
theorem not_isPseudoAlgebraicallyClosed_of_finite (k : Type u) [Field k] [Finite k] :
    ¬ IsPseudoAlgebraicallyClosed k := by
  intro hk
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let A : Scheme.{u} := 𝔸(PUnit.{u + 1}; Spec (.of k))
  let π : A ⟶ Spec (.of k) := 𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)
  let ι := {s : Spec (.of k) ⟶ A // s ≫ π = 𝟙 _}
  have : Finite Γ(Spec (.of k), ⊤) :=
    Finite.of_equiv k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toEquiv.symm
  have : Finite ι := by
    refine Finite.of_injective
      (fun s : ι ↦ fun i : PUnit.{u + 1} ↦ s.1.appTop (AffineSpace.coord _ i)) ?_
    intro s t h
    exact Subtype.ext (AffineSpace.hom_ext (s.2.trans t.2.symm) fun i ↦ congr_fun h i)
  have hclosed (s : ι) : IsClosed (Set.range s.1) := by
    have := isClosedImmersion_of_comp_eq_id π s.1 s.2
    exact s.1.isClosedEmbedding.isClosed_range
  let Z : Set A := ⋃ s : ι, Set.range s.1
  let U : A.Opens := ⟨Zᶜ, (isClosed_iUnion_of_finite hclosed).isOpen_compl⟩
  let p : Spec (.of (MvPolynomial PUnit.{u + 1} (CommRingCat.of k))) := ⟨⊥, Ideal.isPrime_bot⟩
  let η : A := (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv p
  have hη : η ∈ U := by
    show η ∉ Z
    intro h
    obtain ⟨s, a, ha⟩ := Set.mem_iUnion.mp h
    have h1 : IsClosed ({η} : Set A) := by
      have : Set.range s.1 = {η} := by
        ext y
        constructor
        · rintro ⟨b, rfl⟩
          rw [Subsingleton.elim b a, ha]
          rfl
        · rintro rfl
          exact ⟨a, ha⟩
      exact this ▸ hclosed s
    have h2 : IsClosed
        ({p} : Set (Spec (.of (MvPolynomial PUnit.{u + 1} (CommRingCat.of k))))) := by
      have := h1.preimage (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv.continuous
      convert this using 1
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ rfl,
        fun h ↦ (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv.isOpenEmbedding.injective h⟩
    have h3 : (⊥ : Ideal (MvPolynomial PUnit.{u + 1} (CommRingCat.of k))).IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp h2
    obtain ⟨b, hb⟩ :=
      (Ring.isField_iff_maximal_bot.mpr h3).mul_inv_cancel (MvPolynomial.X_ne_zero PUnit.unit)
    have := congrArg (MvPolynomial.eval 0) hb
    simp at this
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian π
  have : Surjective (U.ι ≫ π) := ⟨fun _ ↦ ⟨⟨η, hη⟩, Subsingleton.elim _ _⟩⟩
  have : GeometricallyReduced (U.ι ≫ π) := geometricallyReduced_comp_of_isOpenImmersion _ _
  have : IsPrevariety (U.ι ≫ π) := {}
  have : IsAlgebraicVariety (U.ι ≫ π) := {}
  have : GeometricallyIntegral (U.ι ≫ π) :=
    .of_geometricallyReduced_of_geometricallyIrreducible _
  obtain ⟨x, hx⟩ := hk.exists_section (U.ι ≫ π)
  obtain ⟨a⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  have hZ : (x ≫ U.ι) a ∈ Z :=
    Set.mem_iUnion.mpr ⟨⟨x ≫ U.ι, by simpa using hx⟩, _, rfl⟩
  have hU : (x ≫ U.ι) a ∈ U := by
    rw [Scheme.Hom.comp_apply]
    exact (x a).2
  exact hU hZ

end IsPseudoAlgebraicallyClosed
