import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Modules with a finite resolution by finitely generated projective modules

`ComplementaryLemmas.ResolvedBy R n M` says that the `R`-module `M` has a resolution of length at most
`n` by finitely generated projective modules.  These modules are stable under direct sums and
direct summands, satisfy the two out of three property in short exact sequences, and are still of
this kind over a ring `A` when they are over an `A`-ring `B` that is itself of this kind over `A`.
-/

universe u v

namespace ComplementaryLemmas

/-- A linear map `f : M → Q` with a section splits off its kernel: `M ≃ ker f × Q`. -/
theorem exists_equiv_ker_prod_of_section {R : Type u} [Ring R] {M Q : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] Q) (s : Q →ₗ[R] M)
    (hs : f ∘ₗ s = LinearMap.id) : Nonempty (M ≃ₗ[R] LinearMap.ker f × Q) := by
  have hs' : ∀ q, f (s q) = q := fun q => DFunLike.congr_fun hs q
  refine ⟨LinearEquiv.ofBijective (LinearMap.prod (LinearMap.codRestrict (LinearMap.ker f)
    (LinearMap.id - s ∘ₗ f) fun x => ?_) f) ⟨?_, ?_⟩⟩
  · simp [hs']
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have h3 := congrArg Subtype.val h1
    have h4 : f x = 0 := h2
    simpa [h4] using h3
  · rintro ⟨⟨k, hk⟩, q⟩
    have hk' : f k = 0 := hk
    refine ⟨k + s q, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp [hs', hk']
    · simp [hs', hk']

/-- A surjection `f : M → Q` onto a projective module splits off its kernel:
`M ≃ ker f × Q`. -/
theorem exists_equiv_ker_prod {R : Type u} [Ring R] {M Q : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q] (f : M →ₗ[R] Q)
    (hf : Function.Surjective f) : Nonempty (M ≃ₗ[R] LinearMap.ker f × Q) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact exists_equiv_ker_prod_of_section f s hs

/-- **Schanuel's lemma**: for surjections `f : P → M` and `g : Q → M` from projective modules,
`ker f × Q ≃ ker g × P`. -/
theorem exists_equiv_ker_prod_ker_prod {R : Type u} [Ring R] {M P Q : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R P] [Module.Projective R Q] (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nonempty ((LinearMap.ker f × Q) ≃ₗ[R] LinearMap.ker g × P) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f g hf
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g f hg
  have hs' : ∀ q, f (s q) = g q := fun q => DFunLike.congr_fun hs q
  have ht' : ∀ p, g (t p) = f p := fun p => DFunLike.congr_fun ht p
  let φ : LinearMap.ker f × Q →ₗ[R] P := (LinearMap.ker f).subtype.coprod s
  refine ⟨LinearEquiv.ofBijective (LinearMap.prod (LinearMap.codRestrict (LinearMap.ker g)
    (LinearMap.snd R _ Q - t ∘ₗ φ) fun x => ?_) φ) ⟨?_, ?_⟩⟩
  · have := x.1.2
    rw [LinearMap.mem_ker] at this
    simp [φ, hs', ht', this]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have h3 := congrArg Subtype.val h1
    have h4 : φ x = 0 := h2
    have h5 : x.2 = 0 := by simpa [h4] using h3
    refine Prod.ext (Subtype.ext ?_) h5
    simpa [φ, h5] using h4
  · rintro ⟨⟨l, hl⟩, p⟩
    have hl' : g l = 0 := hl
    have h0 : f (p - s (l + t p)) = 0 := by simp [hs', ht', hl']
    refine ⟨(⟨p - s (l + t p), h0⟩, l + t p), Prod.ext (Subtype.ext ?_) ?_⟩
    · simp [φ]
    · simp [φ]

variable (R : Type u) [Ring R]

/-- The module `M` has a resolution `0 → Pₙ → ⋯ → P₀ → M → 0` by finitely generated projective
modules. -/
def ResolvedBy : ℕ → ∀ (M : Type v) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Module.Finite R M ∧ Module.Projective R M
  | n + 1, M, _, _ => ∃ (P : Type v) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      Module.Finite R P ∧ Module.Projective R P ∧ Function.Surjective f ∧
        ResolvedBy n (LinearMap.ker f)

namespace ResolvedBy

variable {R} {n m : ℕ} {M N K P Q : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q]

/-- Isomorphic modules have resolutions of the same lengths. -/
theorem of_equiv (e : M ≃ₗ[R] N) (h : ResolvedBy R n M) : ResolvedBy R n N := by
  cases n with
  | zero =>
    have := h.1
    have := h.2
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  | succ n =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    refine ⟨P, _, _, e.toLinearMap ∘ₗ f, h1, h2, e.surjective.comp h3, ?_⟩
    rwa [LinearEquiv.ker_comp]

/-- A finitely generated projective module has resolutions of every length. -/
theorem of_projective (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : ResolvedBy R n M := by
  induction n generalizing M with
  | zero => exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    refine ⟨M, _, _, LinearMap.id, inferInstance, inferInstance, Function.surjective_id, ?_⟩
    have : Subsingleton (LinearMap.ker (LinearMap.id : M →ₗ[R] M)) := by
      rw [LinearMap.ker_id]; infer_instance
    exact ih _

/-- A module with a resolution of length `n` has one of length `n + 1`. -/
theorem succ (h : ResolvedBy R n M) : ResolvedBy R (n + 1) M := by
  induction n generalizing M with
  | zero =>
    have := h.1
    have := h.2
    exact of_projective _ M
  | succ n ih =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    exact ⟨P, _, _, f, h1, h2, h3, ih h4⟩

/-- A module with a resolution of length `n` has resolutions of every greater length. -/
theorem mono (hnm : n ≤ m) (h : ResolvedBy R n M) : ResolvedBy R m M := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

/-- The direct sum of two modules with resolutions of length `n` has one of length `n`. -/
theorem prod (hM : ResolvedBy R n M) (hN : ResolvedBy R n N) : ResolvedBy R n (M × N) := by
  induction n generalizing M N with
  | zero =>
    have := hM.1
    have := hM.2
    have := hN.1
    have := hN.2
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := hM
    obtain ⟨Q, _, _, g, k1, k2, k3, k4⟩ := hN
    refine ⟨P × Q, _, _, f.prodMap g, inferInstance, inferInstance, h3.prodMap k3, ?_⟩
    refine (ih h4 k4).of_equiv (LinearEquiv.ofBijective (LinearMap.codRestrict _
      ((LinearMap.ker f).subtype.prodMap (LinearMap.ker g).subtype) fun x => ?_) ⟨?_, ?_⟩)
    · have h5 := x.1.2
      have h6 := x.2.2
      rw [LinearMap.mem_ker] at h5 h6 ⊢
      simp [h5, h6]
    · intro x y hxy
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (congrArg Subtype.val hxy)
      exact Prod.ext (Subtype.ext h5) (Subtype.ext h6)
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hxy
      exact ⟨(⟨x, h5⟩, ⟨y, h6⟩), rfl⟩

/-- A finitely generated projective summand can be taken away without changing the length of a
resolution. -/
theorem of_prod_projective [Module.Finite R Q] [Module.Projective R Q]
    (h : ResolvedBy R n (M × Q)) : ResolvedBy R n M := by
  cases n with
  | zero =>
    have := h.1
    have := h.2
    exact ⟨Module.Finite.of_surjective (LinearMap.fst R M Q) Prod.fst_surjective,
      Module.Projective.of_split (LinearMap.inl R M Q) (LinearMap.fst R M Q)
        (LinearMap.fst_comp_inl ..)⟩
  | succ n =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    refine ⟨P, _, _, LinearMap.fst R M Q ∘ₗ f, h1, h2, Prod.fst_surjective.comp h3, ?_⟩
    let g : LinearMap.ker (LinearMap.fst R M Q ∘ₗ f) →ₗ[R] Q :=
      (LinearMap.snd R M Q ∘ₗ f) ∘ₗ Submodule.subtype _
    have hg : Function.Surjective g := fun q => by
      obtain ⟨p, hp⟩ := h3 (0, q)
      exact ⟨⟨p, by simp [hp]⟩, by simp [g, hp]⟩
    obtain ⟨e⟩ := exists_equiv_ker_prod g hg
    refine ResolvedBy.of_equiv e.symm (ResolvedBy.prod (h4.of_equiv ?_) (of_projective n Q))
    refine LinearEquiv.ofBijective (LinearMap.codRestrict _ (LinearMap.codRestrict _
      (LinearMap.ker f).subtype fun x => ?_) fun x => ?_) ⟨?_, ?_⟩
    · have := x.2
      rw [LinearMap.mem_ker] at this
      simp [this]
    · have : f x = 0 := x.2
      exact congrArg Prod.snd this
    · intro x y hxy
      exact Subtype.ext (congrArg (fun z => (z.1.1 : P)) hxy)
    · rintro ⟨⟨x, hx⟩, hx'⟩
      refine ⟨⟨x, Prod.ext hx hx'⟩, rfl⟩

/-- If `M` has a resolution of length `n + 1`, then the kernel of every surjection onto `M` from a
finitely generated projective module has one of length `n`. -/
theorem ker (h : ResolvedBy R (n + 1) M) [Module.Finite R P] [Module.Projective R P]
    (f : P →ₗ[R] M) (hf : Function.Surjective f) : ResolvedBy R n (LinearMap.ker f) := by
  obtain ⟨Q, _, _, g, h1, h2, h3, h4⟩ := h
  obtain ⟨e⟩ := exists_equiv_ker_prod_ker_prod f g hf h3
  exact ((h4.prod (of_projective n P)).of_equiv e.symm).of_prod_projective

/-- A direct summand of a module with a resolution of length `n` has one of length `n`. -/
theorem of_prod (h : ResolvedBy R n (M × N)) : ResolvedBy R n M := by
  induction n generalizing M N with
  | zero =>
    have := h.1
    have := h.2
    exact ⟨Module.Finite.of_surjective (LinearMap.fst R M N) Prod.fst_surjective,
      Module.Projective.of_split (LinearMap.inl R M N) (LinearMap.fst R M N)
        (LinearMap.fst_comp_inl ..)⟩
  | succ n ih =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := id h
    let a : P →ₗ[R] M := LinearMap.fst R M N ∘ₗ f
    let b : P →ₗ[R] N := LinearMap.snd R M N ∘ₗ f
    have ha : Function.Surjective a := Prod.fst_surjective.comp h3
    have hb : Function.Surjective b := Prod.snd_surjective.comp h3
    refine ⟨P, _, _, a, h1, h2, ha, ih (N := LinearMap.ker b) ?_⟩
    refine (h.ker (a.prodMap b) (ha.prodMap hb)).of_equiv (LinearEquiv.ofBijective
      (LinearMap.prod (LinearMap.codRestrict _ (LinearMap.fst R P P ∘ₗ Submodule.subtype _)
        fun x => ?_) (LinearMap.codRestrict _ (LinearMap.snd R P P ∘ₗ Submodule.subtype _)
          fun x => ?_)) ⟨?_, ?_⟩)
    · exact (Prod.ext_iff.1 x.2).1
    · exact (Prod.ext_iff.1 x.2).2
    · intro x y hxy
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hxy
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h5) (congrArg Subtype.val h6))
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨⟨(x, y), Prod.ext hx hy⟩, rfl⟩

/-- In a short exact sequence `0 → K → M → N → 0`, if `K` and `N` have resolutions of length `n`,
so has `M`. -/
theorem of_exact (i : K →ₗ[R] M) (f : M →ₗ[R] N) (hi : Function.Injective i)
    (hf : Function.Surjective f) (hex : Function.Exact i f) (hK : ResolvedBy R n K)
    (hN : ResolvedBy R n N) : ResolvedBy R n M := by
  induction n generalizing K M N with
  | zero =>
    have := hN.2
    obtain ⟨e⟩ := exists_equiv_ker_prod f hf
    refine (ResolvedBy.prod (hK.of_equiv ?_) hN).of_equiv e.symm
    exact (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)
  | succ n ih =>
    obtain ⟨P, _, _, a, h1, h2, h3, h4⟩ := hK
    obtain ⟨Q, _, _, b, k1, k2, k3, k4⟩ := hN
    obtain ⟨b', hb'⟩ := Module.projective_lifting_property f b hf
    have hb : ∀ q, f (b' q) = b q := fun q => DFunLike.congr_fun hb' q
    have h0 : ∀ k, f (i k) = 0 := fun k => (hex _).2 ⟨k, rfl⟩
    let g : P × Q →ₗ[R] M := (i ∘ₗ a).coprod b'
    have hg : Function.Surjective g := fun x => by
      obtain ⟨q, hq⟩ := k3 (f x)
      obtain ⟨k, hk⟩ := (hex (x - b' q)).1 (by rw [map_sub, hb, hq, sub_self])
      obtain ⟨p, rfl⟩ := h3 k
      exact ⟨(p, q), by simp [g, hk]⟩
    refine ⟨P × Q, _, _, g, inferInstance, inferInstance, hg, ?_⟩
    refine ih (LinearMap.codRestrict (LinearMap.ker g) (LinearMap.inl R P Q ∘ₗ
      (LinearMap.ker a).subtype) fun x => ?_) (LinearMap.codRestrict (LinearMap.ker b)
        (LinearMap.snd R P Q ∘ₗ (LinearMap.ker g).subtype) fun x => ?_) ?_ ?_ ?_ h4 k4
    · have := x.2
      rw [LinearMap.mem_ker] at this
      simp [g, this]
    · have h5 : i (a x.1.1) + b' x.1.2 = 0 := x.2
      have h6 := congrArg f h5
      rw [map_add, h0, zero_add, hb, map_zero] at h6
      exact h6
    · intro x y hxy
      exact Subtype.ext (Prod.ext_iff.1 (congrArg Subtype.val hxy)).1
    · rintro ⟨y, hy⟩
      have hy' : b y = 0 := hy
      obtain ⟨k, hk⟩ := (hex (b' y)).1 (by rw [hb, hy'])
      obtain ⟨p, rfl⟩ := h3 k
      exact ⟨⟨(-p, y), by simp [g, hk]⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy⟩
      constructor
      · intro h
        have hy : y = 0 := congrArg Subtype.val h
        subst hy
        have h5 : i (a x) = 0 := by simpa [g] using hxy
        exact ⟨⟨x, hi (by rw [h5, map_zero])⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, h⟩
        have := (Prod.ext_iff.1 (congrArg Subtype.val h)).2
        exact Subtype.ext this.symm

/-- In a short exact sequence `0 → K → M → N → 0`, if `K` has a resolution of length `n` and `M` one
of length `n + 1`, then `N` has one of length `n + 1`. -/
theorem of_exact_right (i : K →ₗ[R] M) (f : M →ₗ[R] N) (hi : Function.Injective i)
    (hf : Function.Surjective f) (hex : Function.Exact i f) (hK : ResolvedBy R n K)
    (hM : ResolvedBy R (n + 1) M) : ResolvedBy R (n + 1) N := by
  obtain ⟨P, _, _, a, h1, h2, h3, h4⟩ := hM
  refine ⟨P, _, _, f ∘ₗ a, h1, h2, hf.comp h3, ?_⟩
  have h0 : ∀ k, f (i k) = 0 := fun k => (hex _).2 ⟨k, rfl⟩
  obtain ⟨e⟩ : Nonempty (K ≃ₗ[R] LinearMap.ker f) :=
    ⟨(LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)⟩
  refine of_exact (N := LinearMap.ker f) (LinearMap.codRestrict (LinearMap.ker (f ∘ₗ a))
    (LinearMap.ker a).subtype fun x => ?_) (LinearMap.codRestrict (LinearMap.ker f)
      (a ∘ₗ (LinearMap.ker (f ∘ₗ a)).subtype) fun x => ?_) ?_ ?_ ?_ h4 (hK.of_equiv e)
  · have := x.2
    rw [LinearMap.mem_ker] at this
    simp [this]
  · exact x.2
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext h
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := h3 y
    exact ⟨⟨p, hy⟩, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h⟩
    obtain rfl : y = x := congrArg Subtype.val h
    exact Subtype.ext hy

/-- In a short exact sequence `0 → K → M → N → 0`, if `M` has a resolution of length `n` and `N` one
of length `n + 1`, then `K` has one of length `n`. -/
theorem of_exact_left (i : K →ₗ[R] M) (f : M →ₗ[R] N) (hi : Function.Injective i)
    (hf : Function.Surjective f) (hex : Function.Exact i f) (hM : ResolvedBy R n M)
    (hN : ResolvedBy R (n + 1) N) : ResolvedBy R n K := by
  obtain ⟨P, _, _, b, h1, h2, h3, h4⟩ := hN
  let E : Submodule R (M × P) := LinearMap.ker (f ∘ₗ LinearMap.fst R M P - b ∘ₗ LinearMap.snd R M P)
  have hE : ∀ x : M × P, x ∈ E ↔ f x.1 = b x.2 := fun x => by simp [E, sub_eq_zero]
  have h5 : ResolvedBy R n E := by
    refine of_exact (LinearMap.codRestrict E (LinearMap.inr R M P ∘ₗ (LinearMap.ker b).subtype)
      fun x => (hE _).2 ?_) (LinearMap.fst R M P ∘ₗ E.subtype) ?_ ?_ ?_ h4 hM
    · have := x.2
      rw [LinearMap.mem_ker] at this
      simp [this]
    · intro x y hxy
      exact Subtype.ext (Prod.ext_iff.1 (congrArg Subtype.val hxy)).2
    · intro x
      obtain ⟨p, hp⟩ := h3 (f x)
      exact ⟨⟨(x, p), (hE _).2 hp.symm⟩, rfl⟩
    · rintro ⟨⟨x, p⟩, hx⟩
      have hx' := (hE _).1 hx
      constructor
      · intro h
        obtain rfl : x = 0 := h
        exact ⟨⟨p, by rw [LinearMap.mem_ker, ← hx', map_zero]⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, h⟩
        exact ((Prod.ext_iff.1 (congrArg Subtype.val h)).1).symm
  let g : E →ₗ[R] P := LinearMap.snd R M P ∘ₗ E.subtype
  have hg : Function.Surjective g := fun p => by
    obtain ⟨x, hx⟩ := hf (b p)
    exact ⟨⟨(x, p), (hE _).2 hx⟩, rfl⟩
  obtain ⟨e⟩ := exists_equiv_ker_prod g hg
  refine ResolvedBy.of_equiv (M := LinearMap.ker g) (LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.ker g) (LinearMap.codRestrict E (LinearMap.inl R M P ∘ₗ i)
      fun x => (hE _).2 ?_) fun x => rfl) ⟨?_, ?_⟩).symm (ResolvedBy.of_prod (h5.of_equiv e))
  · simp [(hex _).2 ⟨x, rfl⟩]
  · intro x y hxy
    exact hi (congrArg (fun z => (z.1.1.1 : M)) hxy)
  · rintro ⟨⟨⟨x, p⟩, hx⟩, hp⟩
    obtain rfl : p = 0 := hp
    obtain ⟨k, rfl⟩ := (hex x).1 (((hE _).1 hx).trans (map_zero b))
    exact ⟨k, rfl⟩

end ResolvedBy

/-- The module `M` has a finite resolution by finitely generated projective modules. -/
def Resolved (M : Type v) [AddCommGroup M] [Module R M] : Prop := ∃ n, ResolvedBy R n M

namespace Resolved

variable {R} {M N K : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup K] [Module R K]

/-- A module isomorphic to one with a finite resolution has a finite resolution. -/
theorem of_equiv (e : M ≃ₗ[R] N) : Resolved R M → Resolved R N := fun ⟨n, h⟩ => ⟨n, h.of_equiv e⟩

/-- A finitely generated projective module has a finite resolution. -/
theorem of_projective (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : Resolved R M := ⟨0, ResolvedBy.of_projective 0 M⟩

/-- The direct sum of two modules has a finite resolution exactly when both have one. -/
theorem prod_iff : Resolved R (M × N) ↔ Resolved R M ∧ Resolved R N :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.of_prod⟩, ⟨n, (h.of_equiv (LinearEquiv.prodComm R M N)).of_prod⟩⟩,
    fun ⟨⟨n, h⟩, ⟨m, k⟩⟩ => ⟨max n m, (h.mono (le_max_left n m)).prod (k.mono (le_max_right n m))⟩⟩

section Exact

variable (i : K →ₗ[R] M) (f : M →ₗ[R] N) (hi : Function.Injective i) (hf : Function.Surjective f)
  (hex : Function.Exact i f)

include hi hf hex

/-- Two out of three, the middle term. -/
theorem of_exact : Resolved R K → Resolved R N → Resolved R M := fun ⟨n, h⟩ ⟨m, k⟩ =>
  ⟨max n m, ResolvedBy.of_exact i f hi hf hex (h.mono (le_max_left n m))
    (k.mono (le_max_right n m))⟩

/-- Two out of three, the quotient. -/
theorem of_exact_right : Resolved R K → Resolved R M → Resolved R N := fun ⟨n, h⟩ ⟨m, k⟩ =>
  ⟨max n m + 1, ResolvedBy.of_exact_right i f hi hf hex (h.mono (le_max_left n m))
    (k.mono (Nat.le_succ_of_le (le_max_right n m)))⟩

/-- Two out of three, the submodule. -/
theorem of_exact_left : Resolved R M → Resolved R N → Resolved R K := fun ⟨n, h⟩ ⟨m, k⟩ =>
  ⟨max n m, ResolvedBy.of_exact_left i f hi hf hex (h.mono (le_max_left n m))
    (k.mono (Nat.le_succ_of_le (le_max_right n m)))⟩

end Exact

/-- A finite power of a module with a finite resolution has a finite resolution. -/
theorem pi (hM : Resolved R M) (n : ℕ) : Resolved R (Fin n → M) := by
  induction n with
  | zero => exact of_projective _
  | succ n ih => exact (prod_iff.2 ⟨hM, ih⟩).of_equiv (Fin.consLinearEquiv R fun _ => M)

/-- **Restriction of scalars.**  Let `B` be a ring over `A` that has a finite resolution as an
`A`-module.  Then every `B`-module with a finite resolution over `B` has one over `A`. -/
theorem restrictScalars {B : Type v} [Ring B] [Module R B] [Module B M] [IsScalarTower R B M]
    [IsScalarTower R B B] (hB : Resolved R B) (h : Resolved B M) : Resolved R M := by
  obtain ⟨n, h⟩ := h
  induction n generalizing M with
  | zero =>
    have := h.1
    have := h.2
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B M
    obtain ⟨e⟩ := exists_equiv_ker_prod f hf
    exact (prod_iff.1 ((hB.pi n).of_equiv (e.restrictScalars R))).2
  | succ n ih =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    let _ : Module R P := Module.compHom P (RingHom.smulOneHom : R →+* B)
    have : IsScalarTower R B P := ⟨fun r b p => by
      change (r • b) • p = (r • (1 : B)) • b • p
      rw [smul_smul, smul_one_mul]⟩
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' B P
    obtain ⟨e⟩ := exists_equiv_ker_prod g hg
    exact of_exact_right ((LinearMap.ker f).subtype.restrictScalars R) (f.restrictScalars R)
      Subtype.val_injective h3 (LinearMap.exact_subtype_ker_map f) (ih h4)
      (prod_iff.1 ((hB.pi n).of_equiv (e.restrictScalars R))).2

end Resolved

end ComplementaryLemmas
