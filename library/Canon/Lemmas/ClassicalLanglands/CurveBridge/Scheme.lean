/-
Smooth connected curves over an algebraically closed field as schemes.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SmoothPoint
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.Topology.NoetherianSpace

/-!
# Smooth connected curves

Let `f : X ⟶ Spec k` be smooth of relative dimension one, with `k` algebraically closed. The
local rings of `X` are domains and those at closed points are discrete valuation rings. If `X`
is quasi-compact and connected, it is integral, its only non-closed point is the generic one,
and a non-empty open subset misses only finitely many points.

## Main results

* `exists_standardSmooth_chart`: charts of finite type with free differentials of rank one.
* `isDomain_stalk`, `isDiscreteValuationRing_stalk`.
* `isIntegral_of_connected`, `eq_genericPoint_or_isClosed`, `finite_compl_of_nonempty`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The constants on an open subset of a scheme over `k`. -/
noncomputable abbrev constants (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

/-- The constants are compatible with restriction. -/
theorem map_constants {U V : X.Opens} (h : V ≤ U) (c : k) :
    X.presheaf.map (homOfLE h).op (constants f U c) = constants f V c := by
  simp only [constants, ← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

variable [SmoothOfRelativeDimension 1 f]

include f

/-- Each point has an affine neighbourhood whose ring is standard smooth of relative dimension one
over the constants. -/
theorem exists_standardSmooth_chart (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
    @Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(X, V) _ _ (constants f V).toAlgebra := by
  obtain ⟨U, -, V, hV, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  refine ⟨V, hV, hx, ?_⟩
  obtain rfl : U = ⊤ := by
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    rw [SetLike.mem_coe, Subsingleton.elim y (f x)]
    exact e hx
  have hc : constants f V = (f.appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
  have h' := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 (f.appLE ⊤ V e).hom
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv h
  rw [hc]
  exact h'

/-- The local rings of a curve which is smooth over a field are domains. -/
theorem isDomain_stalk (x : X) : IsDomain (X.presheaf.stalk x) := by
  obtain ⟨V, hV, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, V))
  let p := hV.primeIdealOf ⟨x, hx⟩
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k p
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p.asIdeal)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact MulEquiv.isDomain _
    (IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime p.asIdeal)).toMulEquiv

variable [IsAlgClosed k]

/-- The local rings of a smooth curve at closed points are discrete valuation rings. -/
theorem isDiscreteValuationRing_stalk {x : X} [IsDomain (X.presheaf.stalk x)]
    (hcl : IsClosed ({x} : Set X)) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  obtain ⟨V, hV, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, V))
  have := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hcl
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra k (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, V) (X.presheaf.stalk x)).comp (algebraMap k Γ(X, V))).toAlgebra
  have : IsScalarTower k Γ(X, V) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
  exact isDiscreteValuationRing_localization k (hV.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.presheaf.stalk x)

omit [IsAlgClosed k] in
/-- A quasi-compact connected scheme smooth of relative dimension one over a field is integral. -/
theorem isIntegral_of_connected [QuasiCompact f] [ConnectedSpace X] : IsIntegral X := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have hdom := isDomain_stalk f
  have : IsReduced X := isReduced_of_isReduced_stalk X
  have key {x : X} {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ irreducibleComponents X)
      (h₂ : Z₂ ∈ irreducibleComponents X) (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ := by
    let g : X := X.fromSpecStalk x (⊥ : PrimeSpectrum (X.presheaf.stalk x))
    suffices ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = closure {g} from
      (this _ h₁ hx₁).trans (this _ h₂ hx₂).symm
    intro Z hZ hxZ
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hηx : η ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hη.specializes hxZ
    obtain ⟨q, hq⟩ := hηx
    have hgη : g ⤳ η := hq ▸ (((PrimeSpectrum.le_iff_specializes ⊥ q).mp bot_le).map
      (X.fromSpecStalk x).continuous)
    refine le_antisymm ?_ (hZ.2 isIrreducible_singleton.closure ?_)
    all_goals
      rw [← hη.def]
      exact specializes_iff_closure_subset.mp hgη
  have : IrreducibleSpace X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨Z, hZ, hxZ⟩ : ∃ Z ∈ irreducibleComponents X, x ∈ Z :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents x, mem_irreducibleComponent⟩
    have hopen : IsOpen Z := by
      have hcl : IsClosed (⋃ W ∈ irreducibleComponents X \ {Z}, W) :=
        ((NoetherianSpace.finite_irreducibleComponents (α := X)).sdiff).isClosed_biUnion
          fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
      suffices (⋃ W ∈ irreducibleComponents X \ {Z}, W)ᶜ = Z from this ▸ hcl.isOpen_compl
      refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy hy' ↦ ?_⟩
      · by_contra h
        exact hy (Set.mem_biUnion (x := irreducibleComponent y)
          ⟨irreducibleComponent_mem_irreducibleComponents y,
            fun e ↦ h (e ▸ mem_irreducibleComponent)⟩ mem_irreducibleComponent)
      · simp only [Set.mem_iUnion, exists_prop] at hy'
        obtain ⟨W, ⟨hW, hne⟩, hyW⟩ := hy'
        exact hne (key hW hZ hyW hy)
    have huniv : Z = Set.univ :=
      IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents Z hZ, hopen⟩ ⟨x, hxZ⟩
    exact (irreducibleSpace_def X).mpr (by rw [Set.top_eq_univ, ← huniv]; exact hZ.1)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

variable [IsIntegral X] [QuasiCompact f]

/-- A point of a smooth connected curve is the generic point or is closed. -/
theorem eq_genericPoint_or_isClosed (x : X) :
    x = genericPoint X ∨ IsClosed ({x} : Set X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨z, hz, hzcl⟩ := (isClosed_closure (s := {x})).exists_closed_singleton
    ((Set.singleton_nonempty x).closure)
  have := isDiscreteValuationRing_stalk f hzcl
  have hxz : x ∈ Set.range (X.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr hz
  obtain ⟨q, rfl⟩ := hxz
  by_cases hq : q.asIdeal = ⊥
  · left
    have hspec : X.fromSpecStalk z q ⤳ genericPoint X := by
      have hη : genericPoint X ∈ Set.range (X.fromSpecStalk z) := by
        rw [Scheme.range_fromSpecStalk]
        exact genericPoint_specializes z
      obtain ⟨p, hp⟩ := hη
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes q p).mp (show q.asIdeal ≤ p.asIdeal by
        simp [hq])).map (X.fromSpecStalk z).continuous
    exact (hspec.antisymm (genericPoint_specializes _)).eq
  · right
    have hqc : q = IsLocalRing.closedPoint _ := PrimeSpectrum.ext
      (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal q.2 hq))
    rw [hqc, Scheme.fromSpecStalk_closedPoint]
    exact hzcl

/-- A non-empty open subset of a smooth connected curve misses only finitely many points. -/
theorem finite_compl_of_nonempty (U : X.Opens) (hU : (U : Set X).Nonempty) :
    (Set.univ \ (U : Set X)).Finite := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have hC : IsClosed (Set.univ \ (U : Set X)) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact U.isOpen.isClosed_compl
  obtain ⟨S, hSf, hS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  rw [hS.2.2]
  refine hSf.sUnion fun Z hZ ↦ ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hS.2.1 Z hZ) (hS.1 Z hZ)
  have hne : η ≠ genericPoint X := fun h ↦ by
    have : η ∈ Set.univ \ (U : Set X) := hS.2.2 ▸ Set.mem_sUnion_of_mem hη.mem hZ
    exact this.2 (h ▸ ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU))
  rw [← hη.def, ((eq_genericPoint_or_isClosed f η).resolve_left hne).closure_eq]
  exact Set.finite_singleton η

end ClassicalLanglands.CurveBridge
