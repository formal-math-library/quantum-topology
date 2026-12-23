import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite generation up to powers

A semilinear map that is bijective up to powers of `g` carries finite generation back up to powers
of `g`, and a module that is finitely generated up to powers of each member of a set spanning the
unit ideal is finitely generated.

* `Submodule.exists_finset_pow_smul_mem_span`, `Module.Finite.of_pow_smul_mem_span`.
-/

universe u v w x

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- If `μ` is bijective up to powers of `g` and its target is finitely generated, finitely many
elements generate its source up to powers of `g`. -/
theorem Submodule.exists_finset_pow_smul_mem_span {R' : Type w} [CommRing R'] {ψ : R →+* R'}
    {M' : Type x} [AddCommGroup M'] [Module R' M'] [Module.Finite R' M'] (μ : M →ₛₗ[ψ] M') (g : R)
    (hlift : ∀ y, ∃ (n : ℕ) (h : M), ψ g ^ n • y = μ h)
    (hscalar : ∀ c, ∃ (n : ℕ) (d : R), ψ g ^ n * c = ψ d)
    (hker : ∀ h, μ h = 0 → ∃ n : ℕ, g ^ n • h = 0) :
    ∃ t : Finset M, ∀ h, ∃ n : ℕ, g ^ n • h ∈ span R (t : Set M) := by
  classical
  choose N h hN using hlift
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R' M').FG)
  refine ⟨s.image h, fun x => ?_⟩
  let S := span R (↑(s.image h) : Set M)
  have key : ∀ y, ∃ n, ∃ w ∈ S, ψ g ^ n • y = μ w := fun y => by
    have hy : y ∈ span R' (s : Set M') := hs ▸ mem_top
    induction hy using span_induction with
    | mem y hy => exact ⟨N y, h y, subset_span (Finset.mem_image_of_mem h hy), hN y⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨n, w, hw, e⟩ := hy
      obtain ⟨n', w', hw', e'⟩ := hy'
      refine ⟨n + n', g ^ n' • w + g ^ n • w', add_mem (S.smul_mem _ hw) (S.smul_mem _ hw'), ?_⟩
      rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, ← e, ← e', map_pow, map_pow,
        smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n' n, smul_add]
    | smul c y _ hy =>
      obtain ⟨n, w, hw, e⟩ := hy
      obtain ⟨l, d, hd⟩ := hscalar c
      refine ⟨l + n, d • w, S.smul_mem _ hw, ?_⟩
      rw [LinearMap.map_smulₛₗ, ← e, ← hd, smul_smul, smul_smul, pow_add]
      ring_nf
  obtain ⟨n, w, hw, e⟩ := key (μ x)
  obtain ⟨l, hl⟩ := hker (g ^ n • x - w)
    (by rw [map_sub, LinearMap.map_smulₛₗ, map_pow, e, sub_self])
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hl
  exact ⟨l + n, hl ▸ S.smul_mem _ hw⟩

/-- A module that is finitely generated up to powers of each member of a set spanning the unit
ideal is finitely generated. -/
theorem Module.Finite.of_pow_smul_mem_span {T : Set R} (hT : Ideal.span T = ⊤)
    (h : ∀ g ∈ T, ∃ t : Finset M, ∀ m, ∃ n : ℕ, g ^ n • m ∈ Submodule.span R (t : Set M)) :
    Module.Finite R M := by
  classical
  obtain ⟨s, hsT, hs⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : R) ∈ Ideal.span T from hT ▸ Submodule.mem_top)
  choose t ht using fun g : s => h g (hsT g.2)
  refine ⟨⟨s.attach.biUnion t, eq_top_iff.2 fun m _ => ?_⟩⟩
  let S := Submodule.span R (↑(s.attach.biUnion t) : Set M)
  choose N hN using fun g : s => ht g m
  have hle : Ideal.span ((· ^ ∑ g : s, N g) '' (s : Set R)) ≤
      S.comap (LinearMap.toSpanSingleton R M m) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc⟩ := pow_dvd_pow g
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨g, hg⟩))
    show g ^ _ • m ∈ S
    rw [hc, mul_comm, mul_smul]
    refine S.smul_mem _ (Submodule.span_mono ?_ (hN ⟨g, hg⟩))
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t (Finset.mem_attach _ ⟨g, hg⟩))
  simpa [S] using hle ((Ideal.eq_top_iff_one _).1
    (Ideal.span_pow_eq_top _ ((Ideal.eq_top_iff_one _).2 hs) (∑ g : s, N g)))
