import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.AdicExamples
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryDeformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroRingDeformation
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

namespace ComplementaryLemmas.UniversalDeformationSanity

universe u

open CategoryTheory EInfinityRingSpace AdicEInfinityRing InfinityCat Limits Opposite Simplicial SSet
open ZeroDeformation
open scoped Topology Topology.Homotopy

variable {P : Operad.EInfinityPair.{u}} {p : ℕ} [Fact p.Prime] {R₀ : Type u} [CommRing R₀]
  {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

instance : Quasicategory (completeDeformations G₀) := (isLocalization_toLocalizedNerve _).1

/-- Two universal deformations are equivalent. -/
theorem exists_isInvertibleEdge {X Y : AdicDeformation G₀} (hX : IsUniversalDeformation X)
    (hY : IsUniversalDeformation Y) :
    ∃ e : Edge (X.toComplete hX.choose) (Y.toComplete hY.choose), IsInvertibleEdge e :=
  AdicDeformation.exists_isInvertibleEdge_of_isUniversalDeformation hX hY

/-- A deformation that is equivalent to a universal one is universal. -/
theorem isUniversalDeformation_of_isInvertibleEdge {X Y : AdicDeformation G₀}
    (hX : IsUniversalDeformation X) {hY : Y.ring.IsComplete}
    {e : Edge (X.toComplete hX.choose) (Y.toComplete hY)} (he : IsInvertibleEdge e) :
    IsUniversalDeformation Y := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨hY, ((isStronglyInitial_of_isHomInitial hX.choose_spec).of_invStruct I).isHomInitial⟩

/-- On `π₀`, every deformation over a complete ring is an extension of scalars of a universal
one. -/
theorem exists_extension {X Y : AdicDeformation G₀} (hX : IsUniversalDeformation X)
    (hY : Y.ring.IsComplete) :
    ∃ (φ : X.ring.pi0.ring →+* Y.ring.pi0.ring)
      (θ : (familyPoints Y.ring.pi0 p).obj (op Y.algebras) ≅
        CommAlgCat.restrictScalars φ ⋙ (familyPoints X.ring.pi0 p).obj (op X.algebras)),
      Continuous φ ∧ CarriesTaggings φ θ.hom X.group.2 Y.group.2 := by
  obtain ⟨f⟩ := AdicDeformation.nonempty_hom_of_isUniversalDeformation hX hY
  exact ⟨f.ring, f.points, f.continuous_ring, f.carriesTaggings⟩

section Equivalences

variable {X Y : AdicDeformation G₀}
  {e : Edge ((toLocalizedNerve AdicDeformation.equivalences).app _ (nerveEquiv.symm X))
    ((toLocalizedNerve AdicDeformation.equivalences).app _ (nerveEquiv.symm Y))}

/-- An equivalence of deformations identifies the topological rings `π₀A` and `π₀A'`, the groups
over them and the taggings. -/
theorem exists_carriesTaggings (he : IsInvertibleEdge e) :
    ∃ (φ : X.ring.pi0.ring ≃+* Y.ring.pi0.ring)
      (θ : (familyPoints Y.ring.pi0 p).obj (op Y.algebras) ≅
        CommAlgCat.restrictScalars φ ⋙ (familyPoints X.ring.pi0 p).obj (op X.algebras)),
      IsHomeomorph φ ∧ CarriesTaggings φ θ.hom X.group.2 Y.group.2 := by
  obtain ⟨f, hf⟩ := AdicDeformation.exists_isHomeomorph_of_isInvertibleEdge (𝟭 _) he
  exact ⟨.ofBijective f.ring hf.bijective, f.points, hf, f.carriesTaggings⟩

/-- Equivalent deformations are given over rings with the same homotopy groups. -/
theorem nonempty_homotopyGroup_equiv (he : IsInvertibleEdge e) (n : ℕ) :
    Nonempty (π_ n X.ring.ring.carrier X.ring.ring.zero ≃
      π_ n Y.ring.ring.carrier Y.ring.ring.zero) :=
  AdicDeformation.nonempty_homotopyGroup_equiv (𝟭 _) he n

end Equivalences

/-- The zero group over a ring `S` with the indiscrete topology. -/
noncomputable def overIndiscrete (S : Type u) [CommRing S] :
    AdicDeformation (zeroGroup P p R₀) where
  ring := AdicSanity.adicIdeal P S ⊤ (AdicSanity.fg_top S)
  group := ⟨op ⟨_, isPDivisibleGroup_torsion _ p⟩, Quot.mk _ (tagging
    (A := AdicSanity.adicIdeal P S ⊤ (AdicSanity.fg_top S)) (isIdealOfDefinition_top S)
      (have : Subsingleton (S ⧸ (⊤ : Ideal S)) := inferInstance; ringToZero (S ⧸ (⊤ : Ideal S))))⟩

/-- A deformation that is not universal: the zero group over a nonzero ring with the indiscrete
topology, which is not complete. -/
theorem not_isUniversalDeformation (S : Type u) [CommRing S] [Nontrivial S] :
    ¬ IsUniversalDeformation (overIndiscrete S : AdicDeformation (zeroGroup P p R₀)) :=
  fun h => AdicSanity.not_isComplete_top P S h.choose

section ZeroRing

/-- The zero ring as an adic `E∞`-ring. -/
abbrev zeroAdic (P : Operad.EInfinityPair.{u}) : AdicEInfinityRing P := .ofCommRing PUnit

instance : Subsingleton (zeroAdic P).ring.carrier := inferInstanceAs (Subsingleton PUnit)

/-- If `R₀` is zero, then all complete adic rings over which there are deformations are
contractible. -/
theorem isEquivalence_toZero [Subsingleton R₀] (X : AdicDeformation G₀) (hX : X.ring.IsComplete) :
    Hom.IsEquivalence (toZero (zeroAdic P) X.ring.ring) := by
  obtain ⟨t, -⟩ := Quot.exists_rep X.group.2
  obtain ⟨I, hI, M, ⟨e, -, he, -⟩, hM⟩ := hX
  obtain ⟨k, hk⟩ := TaggingValue.exists_pow_le hI t.isIdealOfDefinition
  have h : t.I = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem, map_one, ← map_one t.μ,
      Subsingleton.elim (1 : R₀) 0, map_zero]
  rw [h, Ideal.top_pow] at hk
  exact AdicSanity.isWeakHomotopyEquiv_comp (AdicSanity.isWeakHomotopyEquiv_of_isCompleteAt_one M
    (hM 1 (hk trivial) _ (Spectral.pi0Ring_equiv_one _).symm) 0) he

theorem isHomeomorph_of_subsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] [Nonempty X] (f : X → Y) : IsHomeomorph f :=
  ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _, fun _ _ => isOpen_discrete _,
    Function.injective_of_subsingleton f, Function.surjective_to_subsingleton f⟩

/-- Example: if `R₀` is zero, then every deformation over a complete ring is universal. -/
theorem isUniversalDeformation_of_subsingleton [Subsingleton R₀] (X : AdicDeformation G₀)
    (hX : X.ring.IsComplete) : IsUniversalDeformation X := by
  let Z : ObjectProperty.FullSubcategory fun X : AdicDeformation G₀ => X.ring.IsComplete :=
    ⟨overZero G₀ (zeroAdic P), isComplete_of_subsingleton _⟩
  let hZ : IsTerminal Z := IsTerminal.ofUniqueHom
    (fun Y => ObjectProperty.homMk (toOverZero G₀ (zeroAdic P) Y.obj))
    fun Y f => ObjectProperty.hom_ext _ ((isTerminal G₀ (zeroAdic P)).hom_ext _ _)
  refine ⟨hX, (isStronglyInitial_localizedNerve_of_isTerminal hZ (fun Y =>
    ⟨isEquivalence_toZero Y.obj Y.property, ?_⟩) _).isHomInitial⟩
  have : Subsingleton Y.obj.ring.pi0.ring := ⟨fun a b => Y.obj.ring.pi0.equiv.injective
    ((isEquivalence_toZero Y.obj Y.property).1.1 ((zeroAdic P).pi0.equiv.symm.injective rfl))⟩
  exact isHomeomorph_of_subsingleton (X := Y.obj.ring.pi0.ring) (Y := (zeroAdic P).pi0.ring) _

end ZeroRing

end ComplementaryLemmas.UniversalDeformationSanity
