import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.FiniteComplex
import Canon.Lemmas.ComplementaryLemmas.FiniteObjects.FinitelyGenerated
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Finite complexes

A complex with finitely many cells is built from the unit by shifts and triangles.  So its homotopy
groups are finitely generated if those of the unit are, and its localization at a prime is
connective of finite type if it has no cells of negative dimension.

## Main results

* `ComplementaryLemmas.HasCells.triangEnvelope`: finite complexes lie in the triangulated envelope of the
  unit.
* `ComplementaryLemmas.HasCells.finite`, `ComplementaryLemmas.HasCells.eq_zero`: their homotopy groups.
* `ComplementaryLemmas.IsLocalizationAt.isConnectiveFiniteType`,
  `ComplementaryLemmas.IsLocalizationAt.eq_zero_of_forall_pow_smul`: the homotopy groups of their
  localizations.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated Opposite

namespace ComplementaryLemmas

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A class of objects closed under triangles that contains the spheres of the dimensions in `l`
contains the finite complexes with cells of these dimensions. -/
theorem HasCells.prop {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] {l : List ℤ} (hP : ∀ n ∈ l, P ((𝟙_ C)⟦n⟧)) {X : C}
    (h : HasCells l X) : P X := by
  induction l generalizing X with
  | nil => exact P.prop_of_isZero h
  | cons n l ih =>
    obtain ⟨Y, i, q, a, hY, hT⟩ := h
    exact P.ext_of_isTriangulatedClosed₂ _ hT (ih (fun m hm => hP m (.tail n hm)) hY)
      (hP n (.head l))

/-- A finite complex is built from the unit by shifts and triangles. -/
theorem HasCells.triangEnvelope [IsTriangulated C] {l : List ℤ} {X : C} (h : HasCells l X) :
    (ObjectProperty.singleton (𝟙_ C)).triangEnvelope X := by
  have : (ObjectProperty.singleton (𝟙_ C)).Nonempty := ⟨_, (ObjectProperty.singleton_iff _ _).2 rfl⟩
  exact h.prop fun n _ => ObjectProperty.le_shift _ n _
    (ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

/-- If the homotopy groups of the unit are finitely generated, then so are those of a finite
complex. -/
theorem HasCells.finite {l : List ℤ} {X : C} (h : HasCells l X)
    (h₀ : ∀ k : ℤ, Module.Finite ℤ ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C)) (k : ℤ) :
    Module.Finite ℤ ((𝟙_ C)⟦k⟧ ⟶ X) := by
  let F := preadditiveCoyoneda.obj (op ((𝟙_ C)⟦k⟧))
  have h₁ (m n : ℤ) : Module.Finite ℤ ((𝟙_ C)⟦m⟧ ⟶ (𝟙_ C)⟦n⟧) := by
    let e := (shiftFunctorAdd' C (m - n) n m (by omega)).app (𝟙_ C)
    let g : ((𝟙_ C)⟦m - n⟧ ⟶ 𝟙_ C) →+ ((𝟙_ C)⟦m⟧ ⟶ (𝟙_ C)⟦n⟧) :=
      (Preadditive.leftComp _ e.hom).comp (shiftFunctor C n).mapAddHom
    have := h₀ (m - n)
    refine Module.Finite.of_surjective g.toIntLinearMap fun f => ?_
    obtain ⟨f', hf'⟩ := (shiftFunctor C n).map_surjective (e.inv ≫ f)
    refine ⟨f', ?_⟩
    change e.hom ≫ f'⟦n⟧' = f
    rw [hf', Iso.hom_inv_id_assoc]
  have h₂ := h.prop (P := FiniteObjects.valueIn F FiniteObjects.finitelyGenerated) fun n _ m =>
    FiniteObjects.finitelyGenerated.prop_of_iso
      (F.mapIso ((shiftFunctorAdd C n m).app (𝟙_ C))) (h₁ k (n + m))
  exact FiniteObjects.finitelyGenerated.prop_of_iso (F.mapIso ((shiftFunctorZero C ℤ).app X)) (h₂ 0)

/-- If the unit has no homotopy groups in negative degrees, then neither has a finite complex
without cells of negative dimension. -/
theorem HasCells.eq_zero {l : List ℤ} (hl : ∀ n ∈ l, 0 ≤ n) {X : C} (h : HasCells l X)
    (h₀ : ∀ k : ℤ, k < 0 → ∀ f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C, f = 0) {k : ℤ} (hk : k < 0)
    (f : (𝟙_ C)⟦k⟧ ⟶ X) : f = 0 := by
  induction l generalizing X with
  | nil => exact IsZero.eq_of_tgt h _ _
  | cons n l ih =>
    obtain ⟨Y, i, q, a, hY, hT⟩ := h
    have hn := hl n (.head l)
    let e := (shiftFunctorAdd' C (k - n) n k (by omega)).app (𝟙_ C)
    obtain ⟨g, hg⟩ := (shiftFunctor C n).map_surjective (e.inv ≫ f ≫ q)
    have hq : f ≫ q = 0 := by
      rw [← cancel_epi e.inv, ← hg, h₀ (k - n) (by omega) g, Functor.map_zero, comp_zero]
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f hq
    rw [ih (fun m hm => hl m (.tail n hm)) hY g]
    exact zero_comp

section Localization

/-- In the localization of a finitely generated module at a prime ideal only zero is divisible by
all powers of an element of that ideal. -/
theorem eq_zero_of_forall_pow_smul {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module.Finite R M] {P : Ideal R}
    [P.IsPrime] (g : M →ₗ[R] N) [IsLocalizedModule P.primeCompl g] {r : R} (hr : r ∈ P) {y : N}
    (hy : ∀ n : ℕ, ∃ z : N, r ^ n • z = y) : y = 0 := by
  let A := Localization.AtPrime P
  let e : LocalizedModule P.primeCompl M ≃ₗ[R] N := IsLocalizedModule.iso P.primeCompl g
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := A) (M := LocalizedModule P.primeCompl M)
    (Ideal.span {algebraMap R A r}) (by
      rw [Ne, Ideal.span_singleton_eq_top, IsLocalization.AtPrime.isUnit_to_map_iff A P]
      exact fun h => h hr)
  rw [← e.symm.map_eq_zero_iff, ← Submodule.mem_bot A, ← h, Submodule.mem_iInf]
  intro n
  obtain ⟨z, rfl⟩ := hy n
  rw [map_smul, ← algebraMap_smul A (r ^ n), map_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    Submodule.mem_top

/-- In the localization at `p` of a finite complex, only the class zero is divisible by all powers
of `p`, if the homotopy groups of the unit are finitely generated. -/
theorem IsLocalizationAt.eq_zero_of_forall_pow_smul {p : ℕ} [Fact p.Prime] {X Y : C} {f : X ⟶ Y}
    (hf : IsLocalizationAt p f) {l : List ℤ} (hX : HasCells l X)
    (h₀ : ∀ k : ℤ, Module.Finite ℤ ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C)) {k : ℤ} {y : (𝟙_ C)⟦k⟧ ⟶ Y}
    (hy : ∀ n : ℕ, ∃ z : (𝟙_ C)⟦k⟧ ⟶ Y, p ^ n • z = y) : y = 0 := by
  have := hX.finite h₀ k
  have := hf k
  refine ComplementaryLemmas.eq_zero_of_forall_pow_smul
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap
    (Ideal.mem_span_singleton_self (p : ℤ)) fun n => ?_
  obtain ⟨z, hz⟩ := hy n
  exact ⟨z, by rw [← hz, ← natCast_zsmul, Nat.cast_pow]⟩

/-- The localization at `p` of a finite complex without cells of negative dimension is connective of
finite type, if the unit is connective with finitely generated homotopy groups. -/
theorem IsLocalizationAt.isConnectiveFiniteType {p : ℕ} [Fact p.Prime] {X Y : C} {f : X ⟶ Y}
    (hf : IsLocalizationAt p f) {l : List ℤ} (hl : ∀ n ∈ l, 0 ≤ n) (hX : HasCells l X)
    (h₀ : ∀ k : ℤ, Module.Finite ℤ ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C))
    (h₁ : ∀ k : ℤ, k < 0 → ∀ f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C, f = 0) : IsConnectiveFiniteType p Y := by
  have hs (k : ℤ) (y : (𝟙_ C)⟦k⟧ ⟶ Y) : ∃ (s : (Ideal.span {(p : ℤ)}).primeCompl)
      (x : (𝟙_ C)⟦k⟧ ⟶ X), (s : ℤ) • y = x ≫ f := by
    have := hf k
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj (Ideal.span {(p : ℤ)}).primeCompl
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap y
    exact ⟨s, x, h⟩
  refine ⟨fun k hk y => ?_, fun k => ?_⟩
  · obtain ⟨s, x, h⟩ := hs k y
    have := hf k
    rw [hX.eq_zero hl h₁ hk x, zero_comp, ← smul_zero (s : ℤ)] at h
    exact IsLocalizedModule.smul_injective
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap s h
  · classical
    obtain ⟨t, ht⟩ := (hX.finite h₀ k).fg_top
    refine ⟨t.image (· ≫ f), fun y => ?_⟩
    obtain ⟨s, x, h⟩ := hs k y
    refine ⟨(s : ℤ).natAbs, (((Fact.out : p.Prime).coprime_iff_not_dvd).2 fun hd => s.2
      (Ideal.mem_span_singleton.2 (Int.natCast_dvd.2 hd))).symm, ?_⟩
    have hx : x ≫ f ∈ AddSubgroup.closure ((t.image (· ≫ f) : Finset _) : Set _) := by
      have hx : x ∈ AddSubgroup.closure (t : Set ((𝟙_ C)⟦k⟧ ⟶ X)) := by
        rw [← Submodule.span_int_eq_addSubgroupClosure, ht]
        trivial
      rw [Finset.coe_image]
      exact AddMonoidHom.map_closure (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f) _ ▸
        AddSubgroup.mem_map_of_mem _ hx
    rw [← h] at hx
    rw [← natCast_zsmul]
    obtain h' | h' := Int.natAbs_eq (s : ℤ)
    · rwa [← h']
    · rwa [← neg_mem_iff, ← neg_smul, ← h']

end Localization

end ComplementaryLemmas
