/-
Dividing by degeneracies keeps quasi-isomorphisms.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Mathlib.Tactic.NoncommRing

/-!
# Normalisation by projections

For idempotent endomorphisms `E i`, `i` in a list, with `E i * E j * E i = E j * E i` for `i`
before `j`, the product `∏ (1 - E i)` is a projection whose kernel is the sum of the ranges of the
`E i`.  It commutes with whatever intertwines the `E i`, so dividing by those ranges preserves
quasi-isomorphisms.

* `ChainFactorization.AnnulusFreeness.normalisation_mul_eq_zero`: the projection kills each `E i`.
* `ChainFactorization.AnnulusFreeness.IsHomologyIso.mapQ_degeneracies`: quasi-isomorphisms stay
  quasi-isomorphisms modulo the ranges.
-/

universe w v₁ v₂

namespace ChainFactorization.AnnulusFreeness

variable {R : Type w} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M] {N : Type v₂}
  [AddCommGroup N] [Module R N] {ι : Type*}

/-- The product of the `1 - E i` in the order of the list. -/
def normalisation (E : ι → Module.End R M) (l : List ι) : Module.End R M :=
  (l.map fun i => 1 - E i).prod

/-- The sum of the ranges of the endomorphisms of the list. -/
def degeneracies (E : ι → Module.End R M) (l : List ι) : Submodule R M :=
  ⨆ i ∈ l, LinearMap.range (E i)

/-- An idempotent that absorbs each of the others absorbs their normalisation. -/
theorem mul_normalisation_mul {E : ι → Module.End R M} {a : Module.End R M} (ha : a * a = a) :
    ∀ {l : List ι}, (∀ j ∈ l, a * E j * a = E j * a) →
      a * (normalisation E l * a) = normalisation E l * a
  | [], _ => by simp [normalisation, ha]
  | j :: l, h => by
    have ih := mul_normalisation_mul (E := E) ha fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hp : normalisation E (j :: l) = (1 - E j) * normalisation E l := by simp [normalisation]
    calc a * (normalisation E (j :: l) * a)
        = a * ((1 - E j) * (a * (normalisation E l * a))) := by rw [hp, mul_assoc, ih]
      _ = (a * a - a * E j * a) * (normalisation E l * a) := by noncomm_ring
      _ = (1 - E j) * (a * (normalisation E l * a)) := by
        rw [ha, h j List.mem_cons_self]; noncomm_ring
      _ = normalisation E (j :: l) * a := by rw [hp, ih, mul_assoc]

/-- **The normalisation kills every degeneracy.** -/
theorem normalisation_mul_eq_zero {E : ι → Module.End R M} :
    ∀ {l : List ι}, (∀ i ∈ l, E i * E i = E i) →
      l.Pairwise (fun i j => E i * E j * E i = E j * E i) →
      ∀ i ∈ l, normalisation E l * E i = 0
  | [], _, _, _, hi => nomatch hi
  | j :: l, hE, hl, i, hi => by
    rw [List.pairwise_cons] at hl
    have hp : normalisation E (j :: l) = (1 - E j) * normalisation E l := by simp [normalisation]
    rw [hp, mul_assoc]
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [← mul_normalisation_mul (hE i List.mem_cons_self) hl.1, ← mul_assoc, sub_mul, one_mul,
        hE i List.mem_cons_self, sub_self, zero_mul]
    · rw [normalisation_mul_eq_zero (fun k hk => hE k (List.mem_cons_of_mem _ hk)) hl.2 i hi,
        mul_zero]

/-- The normalisation differs from the identity by degeneracies. -/
theorem sub_normalisation_mem (E : ι → Module.End R M) :
    ∀ (l : List ι) (x : M), x - normalisation E l x ∈ degeneracies E l
  | [], x => by simp [normalisation]
  | j :: l, x => by
    have hp : normalisation E (j :: l) x = normalisation E l x - E j (normalisation E l x) := by
      simp [normalisation]
    rw [hp, sub_sub_eq_add_sub, add_sub_right_comm]
    refine add_mem ?_ (le_iSup₂ (f := fun i _ => LinearMap.range (E i)) j List.mem_cons_self
      (LinearMap.mem_range_self _ _))
    exact (show degeneracies E l ≤ degeneracies E (j :: l) from iSup₂_le fun i hi =>
      le_iSup₂ (f := fun i _ => LinearMap.range (E i)) i (List.mem_cons_of_mem _ hi))
      (sub_normalisation_mem E l x)

/-- The normalisation vanishes on degeneracies. -/
theorem normalisation_apply_of_mem {E : ι → Module.End R M} {l : List ι}
    (hE : ∀ i ∈ l, E i * E i = E i) (hl : l.Pairwise fun i j => E i * E j * E i = E j * E i) {x : M}
    (hx : x ∈ degeneracies E l) : normalisation E l x = 0 := by
  refine (iSup₂_le fun i hi => ?_ :
    degeneracies E l ≤ LinearMap.ker (normalisation E l)) hx
  rintro _ ⟨y, rfl⟩
  exact LinearMap.congr_fun (normalisation_mul_eq_zero hE hl i hi) y

/-- A map intertwining the endomorphisms intertwines the normalisations. -/
theorem comp_normalisation {E : ι → Module.End R M} {E' : ι → Module.End R N} {f : M →ₗ[R] N} :
    ∀ {l : List ι}, (∀ i ∈ l, f ∘ₗ E i = E' i ∘ₗ f) →
      f ∘ₗ normalisation E l = normalisation E' l ∘ₗ f
  | [], _ => by simp [normalisation, Module.End.one_eq_id]
  | j :: l, h => by
    have ih := comp_normalisation (E := E) (E' := E') fun i hi => h i (List.mem_cons_of_mem _ hi)
    ext x
    have h1 := LinearMap.congr_fun (h j List.mem_cons_self) (normalisation E l x)
    have h2 := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply] at h1 h2
    have hp : ∀ y, normalisation E (j :: l) y = normalisation E l y - E j (normalisation E l y) :=
      fun y => by simp [normalisation]
    have hp' : ∀ y, normalisation E' (j :: l) y =
        normalisation E' l y - E' j (normalisation E' l y) := fun y => by simp [normalisation]
    simp only [LinearMap.comp_apply, hp, hp', map_sub, h1, h2]

/-- A map intertwining the endomorphisms takes degeneracies to degeneracies. -/
theorem degeneracies_le_comap {E : ι → Module.End R M} {E' : ι → Module.End R N} {f : M →ₗ[R] N}
    {l : List ι} (h : ∀ i ∈ l, f ∘ₗ E i = E' i ∘ₗ f) :
    degeneracies E l ≤ (degeneracies E' l).comap f := by
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_comap, show f (E i y) = E' i (f y) from LinearMap.congr_fun (h i hi) y]
  exact le_iSup₂ (f := fun i _ => LinearMap.range (E' i)) i hi (LinearMap.mem_range_self _ _)

variable {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}

/-- **Dividing by degeneracies keeps quasi-isomorphisms**: the normalisations are natural chain
maps, so the quotients are natural direct summands. -/
theorem IsHomologyIso.mapQ_degeneracies (hf : IsHomologyIso dM dN f) {E : ι → Module.End R M}
    {E' : ι → Module.End R N} {l : List ι}
    (hE : ∀ i ∈ l, E i * E i = E i) (hl : l.Pairwise fun i j => E i * E j * E i = E j * E i)
    (hE' : ∀ i ∈ l, E' i * E' i = E' i)
    (hl' : l.Pairwise fun i j => E' i * E' j * E' i = E' j * E' i)
    (hd : ∀ i ∈ l, dM ∘ₗ E i = E i ∘ₗ dM) (hd' : ∀ i ∈ l, dN ∘ₗ E' i = E' i ∘ₗ dN)
    (hfE : ∀ i ∈ l, f ∘ₗ E i = E' i ∘ₗ f) :
    IsHomologyIso ((degeneracies E l).mapQ _ dM (degeneracies_le_comap hd))
      ((degeneracies E' l).mapQ _ dN (degeneracies_le_comap hd'))
      ((degeneracies E l).mapQ _ f (degeneracies_le_comap hfE)) := by
  have cd : ∀ x, dM (normalisation E l x) = normalisation E l (dM x) := fun x =>
    LinearMap.congr_fun (comp_normalisation hd) x
  have cd' : ∀ x, dN (normalisation E' l x) = normalisation E' l (dN x) := fun x =>
    LinearMap.congr_fun (comp_normalisation hd') x
  have cf : ∀ x, f (normalisation E l x) = normalisation E' l (f x) := fun x =>
    LinearMap.congr_fun (comp_normalisation hfE) x
  have cdf : ∀ x, f (dM x) = dN (f x) := fun x => LinearMap.congr_fun hf.1 x
  have mk : ∀ x, Submodule.Quotient.mk (p := degeneracies E l) (normalisation E l x) =
      Submodule.Quotient.mk x := fun x =>
    ((Submodule.Quotient.eq _).2 (sub_normalisation_mem E l x)).symm
  have mk' : ∀ x, Submodule.Quotient.mk (p := degeneracies E' l) (normalisation E' l x) =
      Submodule.Quotient.mk x := fun x =>
    ((Submodule.Quotient.eq _).2 (sub_normalisation_mem E' l x)).symm
  refine ⟨?_, fun x hx => ?_, fun z hz => ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp [cdf]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp only [Submodule.mapQ_apply, Submodule.Quotient.eq] at hw
    have hw' := normalisation_apply_of_mem hE' hl' hw
    rw [map_sub, ← cd', ← cf, sub_eq_zero] at hw'
    obtain ⟨a, ha⟩ := hf.2.1 (normalisation E l x)
      (by rw [cd, normalisation_apply_of_mem hE hl hx]) ⟨_, hw'⟩
    exact ⟨Submodule.Quotient.mk a, by rw [Submodule.mapQ_apply, ha, mk]⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x, hx, c, hc⟩ := hf.2.2 (normalisation E' l z)
      (by rw [cd', normalisation_apply_of_mem hE' hl' hz])
    refine ⟨Submodule.Quotient.mk x, by rw [Submodule.mapQ_apply, hx, Submodule.Quotient.mk_zero],
      Submodule.Quotient.mk c, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, hc, Submodule.Quotient.mk_sub, mk']

end ChainFactorization.AnnulusFreeness
