/-
The Grothendieck ring of a semisimple multitensor category and realisations of
multiplicity-free fusion rules.

The first part is about classes of simple objects: the class of an object determines the
dimensions of the morphism spaces from the simple objects, so simple objects with the same class
are isomorphic and the classes of pairwise non-isomorphic simple objects are linearly
independent. The second part: a based ring isomorphism from a ring with multiplicity-free
fusion rules as its structure constants onto the Grothendieck ring yields a unital generating
realisation of the rules, and conversely.
-/
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.Semisimple.SchurFamily
import Canon.Lemmas.TensorCat.Functor

namespace TensorCat.GrothendieckRing

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u uS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [hC : IsMultitensor k C] [IsSemisimple C]

omit [IsAlgClosed k] in
include hC in
/-- In a semisimple multitensor category, simple objects with the same class in the
Grothendieck ring are isomorphic. -/
theorem nonempty_iso_of_mk_eq_of_simple {Y Z : C} [Simple Y] [Simple Z] (h : mk Y = mk Z) :
    Nonempty (Y ≅ Z) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.finite_hom (k := k) Z Z
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k Z
  have h1 := congrArg m h
  rw [hm, hm] at h1
  have h2 : Nontrivial (Z ⟶ Z) := ⟨⟨𝟙 Z, 0, id_nonzero Z⟩⟩
  have h3 : 0 < Module.finrank k (Z ⟶ Z) := Module.finrank_pos
  have h4 : ∃ f : Z ⟶ Y, f ≠ 0 := by
    by_contra hcon
    have h5 : Subsingleton (Z ⟶ Y) :=
      ⟨fun f g => by rw [not_exists_not.mp hcon f, not_exists_not.mp hcon g]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega
  obtain ⟨f, hf⟩ := h4
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

section Family

variable {S : Type uS} [DecidableEq S] (X : S → C) [∀ s, Simple (X s)]
  (o : HomOrthogonal X) (hc : ∀ Y : C, Simple Y → ∃ s, Nonempty (Y ≅ X s))

omit [IsSemisimple C] in
include o in
/-- The morphism spaces between the members of a Hom-orthogonal family of simple objects. -/
theorem finrank_hom_of_simple_family (s t : S) :
    Module.finrank k (X s ⟶ X t) = if s = t then 1 else 0 :=
  finrank_hom_family o (fun s f => FSymbol.exists_eq_smul_id_of_simple (X s) f)
    (fun s => id_nonzero (X s)) s t

include hC o in
/-- The classes of the members of a Hom-orthogonal family of simple objects are linearly
independent in the Grothendieck ring. -/
theorem eq_zero_of_sum_zsmul_mk_eq_zero [Fintype S] (c : S → ℤ)
    (h : ∑ s, c s • mk (X s) = 0) : c = 0 := by
  funext t
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X t)
  have h1 := congrArg m h
  simp only [map_sum, map_zsmul, map_zero, hm, finrank_hom_of_simple_family X o] at h1
  simpa using h1

include o hc in
/-- The class of an object is the combination of the classes of the simple objects with the
dimensions of the morphism spaces as coefficients. -/
theorem mk_eq_sum_finrank_zsmul [Fintype S] (Y : C) :
    mk Y = ∑ s, (Module.finrank k (X s ⟶ Y) : ℤ) • mk (X s) := by
  let := IsLocallyFinite.toAbelian k C
  let e := Fintype.equivFin S
  have hS : ∀ Z : C, Simple Z → ∃ i, Nonempty (Z ≅ X (e.symm i)) := fun Z hZ => by
    obtain ⟨s, hs⟩ := hc Z hZ
    exact ⟨e s, by simpa using hs⟩
  obtain ⟨c, hc'⟩ := exists_mk_eq_sum_nsmul (fun i => X (e.symm i)) hS
    (IsLocallyFinite.hasFiniteLength (k := k) Y)
  have h2 : mk Y = ∑ s, ((c (e s) : ℕ) : ℤ) • mk (X s) := by
    rw [hc', ← Equiv.sum_comp e]
    simp
  rw [h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X t)
  have h3 := congrArg m h2
  simp only [map_sum, map_zsmul, hm, finrank_hom_of_simple_family X o] at h3
  rw [h3]
  simp

include hC o hc in
/-- An object with the class of a member of a complete Hom-orthogonal family of simple objects
is isomorphic to that member. -/
theorem nonempty_iso_of_mk_eq_of_family [Fintype S] {Y : C} {s₀ : S} (h : mk Y = mk (X s₀)) :
    Nonempty (Y ≅ X s₀) := by
  have hs : ∀ s (f : X s ⟶ X s), ∃ c : k, f = c • 𝟙 (X s) := fun s f =>
    FSymbol.exists_eq_smul_id_of_simple (X s) f
  have h0 : ∀ s, 𝟙 (X s) ≠ 0 := fun s => id_nonzero (X s)
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) X hc Y
  have hfin : ∀ u, Module.finrank k (X u ⟶ Y) = if u = s₀ then 1 else 0 := by
    intro u
    obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X u)
    have h1 := congrArg m h
    rw [hm, hm, finrank_hom_of_simple_family X o] at h1
    exact_mod_cast h1
  have hn : D.n = 1 := by
    have h1 := D.sum_idx o hs h0 (fun _ => (1 : ℕ))
    simpa [hfin] using h1
  have hsub : Subsingleton (Fin D.n) := by
    rw [hn]
    infer_instance
  let j₀ : Fin D.n := ⟨0, by omega⟩
  have hj : D.idx j₀ = s₀ := by
    by_contra hne
    have h1 := D.finrank_hom o hs h0 (D.idx j₀)
    rw [hfin, if_neg hne] at h1
    exact (Fintype.card_eq_zero_iff.mp h1.symm).false ⟨j₀, rfl⟩
  have htot : D.π j₀ ≫ D.ι j₀ = 𝟙 Y := by
    rw [← D.total]
    exact (Fintype.sum_subsingleton (fun j => D.π j ≫ D.ι j) j₀).symm
  exact ⟨⟨D.π j₀, D.ι j₀, htot, D.ι_π j₀⟩ ≪≫ eqToIso (congrArg X hj)⟩

end Family

omit [IsAlgClosed k] in
include hC in
/-- A ring isomorphism onto the Grothendieck ring of a semisimple multitensor category that
maps an injective family `b` onto the classes of the simple objects yields a family of simple
objects with the classes `i (b s)` that contains exactly one object of each isomorphism class of
simple objects. -/
theorem exists_simple_family_of_ringEquiv {S : Type uS} {R : Type*} [Ring R] (b : S → R)
    (hb : Function.Injective b) (i : R ≃+* GrothendieckRing C)
    (hi : i '' Set.range b = simpleClasses C) :
    ∃ X : S → C, (∀ s, Simple (X s)) ∧ (∀ s, mk (X s) = i (b s)) ∧
      (∀ s t, Nonempty (X s ≅ X t) → s = t) ∧ ∀ Y : C, Simple Y → ∃ s, Nonempty (Y ≅ X s) := by
  have h1 : ∀ s, ∃ X : C, Simple X ∧ i (b s) = mk X := fun s => by
    have h2 : i (b s) ∈ simpleClasses C := hi ▸ ⟨b s, ⟨s, rfl⟩, rfl⟩
    exact h2
  choose X hX hXi using h1
  refine ⟨X, hX, fun s => (hXi s).symm, ?_, ?_⟩
  · rintro s t ⟨e⟩
    apply hb
    apply i.injective
    rw [hXi, hXi]
    exact mk_eq_of_iso e
  · intro Y hY
    have h2 : mk Y ∈ simpleClasses C := ⟨Y, hY, rfl⟩
    rw [← hi] at h2
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h2
    have := hX s
    exact ⟨s, nonempty_iso_of_mk_eq_of_simple (hC := hC) (by rw [← hs, hXi])⟩

end TensorCat.GrothendieckRing

namespace FSymbol.Realization

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

universe w x v u uS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [hC : IsMultitensor k C] [IsSemisimple C] {S : Type uS}
  [Fintype S] [DecidableEq S] {N : S → S → S → Prop}

variable [∀ s t u, Decidable (N s t u)] {R' : Type x} [Ring R'] (b : Module.Basis S ℤ R')

/-- **From a categorification to a realisation.** Let `b` be a basis of a ring `R'` whose
structure constants are the multiplicity-free fusion rules `N`, with unit `b e`. A ring
isomorphism from `R'` onto the Grothendieck ring of a semisimple multitensor category `C` that
maps the basis onto the classes of the simple objects yields a unital realisation of `N` in `C`
that generates `C` and whose objects have the classes `i (b s)`. -/
theorem exists_of_ringEquiv (i : R' ≃+* GrothendieckRing C)
    (hi : i '' Set.range b = GrothendieckRing.simpleClasses C)
    (hmul : ∀ s t u, b.repr (b s * b t) u = if N s t u then 1 else 0) (e : S) (he : b e = 1) :
    ∃ (R : Realization k C N) (ε : 𝟙_ C ≅ R.X e), R.IsUnital e ε ∧ R.Generates ∧
      ∀ s, GrothendieckRing.mk (R.X s) = i (b s) := by
  obtain ⟨X, hX, hXi, hinj, hc⟩ :=
    GrothendieckRing.exists_simple_family_of_ringEquiv (hC := hC) b b.injective i hi
  have o := homOrthogonal_of_simple (k := k) X hX hinj
  have hmult : ∀ s t u, (Module.finrank k (X u ⟶ X s ⊗ X t) : ℤ) = if N s t u then 1 else 0 := by
    intro s t u
    obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k (X u)
    have h1 : GrothendieckRing.mk (X s ⊗ X t) =
        ∑ u', b.repr (b s * b t) u' • GrothendieckRing.mk (X u') := by
      rw [GrothendieckRing.mk_tensor, hXi, hXi, ← map_mul]
      conv_lhs => rw [← b.sum_repr (b s * b t)]
      simp only [map_sum, map_zsmul, hXi]
    have h2 := congrArg m h1
    simp only [hm, map_sum, map_zsmul, GrothendieckRing.finrank_hom_of_simple_family X o] at h2
    rw [h2, ← hmul]
    simp
  have hone : ∀ s t u, N s t u → Module.finrank k (X u ⟶ X s ⊗ X t) = 1 := fun s t u h => by
    have h1 := hmult s t u
    rw [if_pos h] at h1
    exact_mod_cast h1
  have hzero : ∀ s t u, ¬N s t u → Module.finrank k (X u ⟶ X s ⊗ X t) = 0 := fun s t u h => by
    have h1 := hmult s t u
    rw [if_neg h] at h1
    exact_mod_cast h1
  have hunit : Nonempty (𝟙_ C ≅ X e) :=
    GrothendieckRing.nonempty_iso_of_mk_eq_of_family (hC := hC) X o hc
      (by rw [GrothendieckRing.mk_unit, hXi, he, map_one])
  have hl : ∀ s t, N e s t ↔ s = t := by
    intro s t
    have h1 := hmul e s t
    rw [he, one_mul, b.repr_self, Finsupp.single_apply] at h1
    by_cases h : N e s t <;> by_cases h' : s = t <;> simp_all
  have hr : ∀ s t, N s e t ↔ s = t := by
    intro s t
    have h1 := hmul s e t
    rw [he, mul_one, b.repr_self, Finsupp.single_apply] at h1
    by_cases h : N s e t <;> by_cases h' : s = t <;> simp_all
  obtain ⟨R, ε, hu, hg, rfl⟩ := exists_of_simples X hX hinj hc e hunit hl hr hone hzero
  exact ⟨R, ε, hu, hg, hXi⟩

/-- **From a realisation to a categorification.** Let `b` be a basis of a ring `R'` whose
structure constants are the multiplicity-free fusion rules `N`, with unit `b e`. A realisation
of `N` that generates the semisimple multitensor category `C`, with the object of `e`
isomorphic to the unit object, yields a ring isomorphism from `R'` onto the Grothendieck ring
of `C` that maps `b s` to the class of the object of `s` and the basis onto the classes of the
simple objects. -/
theorem exists_ringEquiv (R : Realization k C N) {e : S} (ε : 𝟙_ C ≅ R.X e)
    (hg : R.Generates)
    (hmul : ∀ s t u, b.repr (b s * b t) u = if N s t u then 1 else 0) (he : b e = 1) :
    ∃ i : R' ≃+* GrothendieckRing C, (∀ s, i (b s) = GrothendieckRing.mk (R.X s)) ∧
      i '' Set.range b = GrothendieckRing.simpleClasses C := by
  have o := R.homOrthogonal
  have hsimple := R.simple hg
  have hc : ∀ Y : C, Simple Y → ∃ s, Nonempty (Y ≅ R.X s) := fun Y _ =>
    (R.exists_iso_of_simple hg Y).imp fun _ ⟨e⟩ => ⟨e.symm⟩
  have hfus : ∀ s t u,
      (Module.finrank k (R.X u ⟶ R.X s ⊗ R.X t) : ℤ) = if N s t u then 1 else 0 := by
    intro s t u
    by_cases h : N s t u
    · rw [if_pos h]
      have hv : R.v s t u ≠ 0 := fun hv =>
        id_nonzero (R.X u) (by rw [← R.v_w s t u h, hv, Limits.zero_comp])
      have h1 : Module.finrank k (R.X u ⟶ R.X s ⊗ R.X t) = 1 :=
        _root_.finrank_eq_one (R.v s t u) hv fun f => ⟨_, (R.eq_coeff_smul_v f).symm⟩
      exact_mod_cast h1
    · rw [if_neg h]
      have h1 : Subsingleton (R.X u ⟶ R.X s ⊗ R.X t) := ⟨fun f f' => by
        rw [R.eq_coeff_smul_v f, R.eq_coeff_smul_v f', R.v_eq_zero s t u h, smul_zero,
          smul_zero]⟩
      have h2 : Module.finrank k (R.X u ⟶ R.X s ⊗ R.X t) = 0 :=
        Module.finrank_zero_of_subsingleton
      exact_mod_cast h2
  let φ : R' →ₗ[ℤ] GrothendieckRing C := b.constr ℤ fun s => GrothendieckRing.mk (R.X s)
  have hφ : ∀ s, φ (b s) = GrothendieckRing.mk (R.X s) := fun s => b.constr_basis ℤ _ s
  have hφb : ∀ s t, φ (b s * b t) = φ (b s) * φ (b t) := by
    intro s t
    rw [hφ, hφ, ← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) R.X o hc (R.X s ⊗ R.X t)]
    conv_lhs => rw [← b.sum_repr (b s * b t)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_zsmul, hφ, hmul, hfus]
  have hφmul : ∀ x y, φ (x * y) = φ x * φ y := by
    have h1 : (LinearMap.mul ℤ R').compr₂ φ =
        (LinearMap.mul ℤ (GrothendieckRing C)).compl₁₂ φ φ :=
      b.ext fun s => b.ext fun t => by simpa using hφb s t
    intro x y
    simpa using LinearMap.congr_fun₂ h1 x y
  let i₀ : R' →+* GrothendieckRing C :=
    { toFun := φ
      map_one' := by rw [← he, hφ, ← GrothendieckRing.mk_eq_of_iso ε, GrothendieckRing.mk_unit]
      map_mul' := hφmul
      map_zero' := map_zero φ
      map_add' := map_add φ }
  have hinj : Function.Injective i₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∑ s, b.repr x s • GrothendieckRing.mk (R.X s) = 0 := by
      rw [← hx]
      conv_rhs => rw [← b.sum_repr x]
      change _ = φ _
      simp only [map_sum, map_zsmul, hφ]
    have h2 := GrothendieckRing.eq_zero_of_sum_zsmul_mk_eq_zero (hC := hC) R.X o _ h1
    apply b.repr.injective
    ext s
    simpa using congrFun h2 s
  have hsurj : Function.Surjective i₀ := by
    intro y
    induction y using GrothendieckRing.induction_on with
    | h_mk Y =>
      refine ⟨∑ s, (Module.finrank k (R.X s ⟶ Y) : ℤ) • b s, ?_⟩
      change φ _ = _
      rw [GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) R.X o hc Y]
      simp only [map_sum, map_zsmul, hφ]
    | h_add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | h_neg x hx =>
      obtain ⟨x', rfl⟩ := hx
      exact ⟨-x', map_neg _ _⟩
  refine ⟨RingEquiv.ofBijective i₀ ⟨hinj, hsurj⟩, hφ, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨R.X s, hsimple s, hφ s⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨s, ⟨e'⟩⟩ := hc Y hY
    exact ⟨b s, ⟨s, rfl⟩, (hφ s).trans (GrothendieckRing.mk_eq_of_iso e'.symm)⟩

end FSymbol.Realization
