import Canon.Lemmas.AlgebraicSet.PurePart

/-!
# A plane and a line in space

In the affine plane the parts of different pure dimensions of a set are disjoint. In space they can
meet: the union of a coordinate plane and the line through the origin along the third axis has the
whole line as its part of dimension one and the whole plane as its part of dimension two, and the
origin lies in both.

## Main results

* `AdditionalLemmas.PureParts.purePart_union_left`: of two irreducible sets of different dimensions, the
  one of dimension `d` gives the part of dimension `d` of the union.
* `AdditionalLemmas.PureParts.purePart_plane_union_line`: the example.
-/

namespace AdditionalLemmas.PureParts

open MvPolynomial

variable {K σ τ : Type*} [Field K]

/-- Let `V` and `W` be irreducible, `V` of dimension `d`, `W` of another dimension, and `V` not in
the closure of `W`. The part of dimension `d` of the union is the closure of `V`, with the points
of `V` that lie on `W`. -/
theorem purePart_union_left {V W : Set (σ → K)} {d : ℕ} (hV : (vanishingIdeal K V).IsPrime)
    (hW : (vanishingIdeal K W).IsPrime)
    (hVd : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K V) = d)
    (hWd : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K W) ≠ d)
    (h : ¬ vanishingIdeal K W ≤ vanishingIdeal K V) :
    purePart K d (V ∪ W) = zeroLocus K (vanishingIdeal K V) := by
  ext x
  rw [mem_purePart, vanishingIdeal_union]
  constructor
  · rintro ⟨P, hP, hd, hx⟩
    rcases mem_minimalPrimes_of_mem_minimalPrimes_inf hP with hP | hP
    · rw [Ideal.minimalPrimes_eq_subsingleton_self] at hP
      rwa [← show P = _ from hP]
    · rw [Ideal.minimalPrimes_eq_subsingleton_self] at hP
      rw [show P = _ from hP] at hd
      exact absurd hd hWd
  · intro hx
    refine ⟨_, mem_minimalPrimes_inf_of_mem_minimalPrimes ?_ fun Q _ hWQ hQV =>
      absurd (hWQ.trans hQV) h, hVd, hx⟩
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    rfl

/-- The subspace of the points whose coordinates outside `s` are zero is Zariski closed. -/
theorem zeroLocus_vanishingIdeal_coordinates (s : Set σ) :
    zeroLocus K (vanishingIdeal K {x : σ → K | ∀ i ∉ s, x i = 0}) = {x | ∀ i ∉ s, x i = 0} := by
  refine Set.Subset.antisymm (fun x hx i hi => ?_) fun x hx p hp => hp x hx
  simpa using hx (X i) fun y hy => by simpa using hy i hi

/-- At a point whose other coordinates are zero, a polynomial has the value of the polynomial in
the coordinates `f` that remains when the other variables are set to zero. -/
theorem aeval_eq_aeval_killCompl {f : τ → σ} (hf : f.Injective) {x : σ → K}
    (hx : ∀ i ∉ Set.range f, x i = 0) (p : MvPolynomial σ K) :
    aeval x p = aeval (x ∘ f) (killCompl hf p) := by
  refine DFunLike.congr_fun (algHom_ext (f := aeval x)
    (g := (aeval (x ∘ f)).comp (killCompl hf)) fun i => ?_) p
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [AlgHom.comp_apply, ← rename_X f j, killCompl_rename_app]
    simp
  · simp [killCompl, hi, hx i hi]

/-- The polynomials that vanish on the subspace of the coordinates `f` are those that vanish when
the other variables are set to zero. -/
theorem vanishingIdeal_coordinates [Infinite K] {f : τ → σ} (hf : f.Injective) :
    vanishingIdeal K {x : σ → K | ∀ i ∉ Set.range f, x i = 0} =
      RingHom.ker (killCompl hf : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) := by
  ext p
  rw [RingHom.mem_ker]
  refine ⟨fun hp => MvPolynomial.funext fun y => ?_, fun hp x hx => ?_⟩
  · have hx (i) (hi : i ∉ Set.range f) : Function.extend f y 0 i = 0 :=
      Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, hj⟩
    have h := hp _ hx
    rw [aeval_eq_aeval_killCompl hf hx, Function.extend_comp hf] at h
    exact h.trans (map_zero _).symm
  · rw [aeval_eq_aeval_killCompl hf hx, hp, map_zero]

/-- The coordinate ring of the subspace of `n` coordinates is a domain of dimension `n`. -/
theorem isPrime_and_ringKrullDim [Infinite K] [Finite τ] {f : τ → σ} (hf : f.Injective) :
    (vanishingIdeal K {x : σ → K | ∀ i ∉ Set.range f, x i = 0}).IsPrime ∧
      ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K {x : σ → K | ∀ i ∉ Set.range f, x i = 0}) =
        Nat.card τ := by
  rw [vanishingIdeal_coordinates hf]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  have hs : Function.Surjective (killCompl hf : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :=
    fun p => ⟨rename f p, killCompl_rename_app hf p⟩
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- **A plane and a line in space.** The union of the plane `x₂ = 0` and the line `x₀ = x₁ = 0` has
the whole line as its part of dimension one and the whole plane as its part of dimension two, though
the origin lies on both. -/
theorem purePart_plane_union_line [Infinite K] :
    purePart K 1 ({x : Fin 3 → K | x 2 = 0} ∪ {x | x 0 = 0 ∧ x 1 = 0}) =
        {x | x 0 = 0 ∧ x 1 = 0} ∧
      purePart K 2 ({x : Fin 3 → K | x 2 = 0} ∪ {x | x 0 = 0 ∧ x 1 = 0}) = {x | x 2 = 0} := by
  let f : Fin 2 → Fin 3 := Fin.castSucc
  let g : Fin 1 → Fin 3 := fun _ => 2
  have hplane : {x : Fin 3 → K | x 2 = 0} = {x | ∀ i ∉ Set.range f, x i = 0} := by
    ext x
    simp [f, Fin.forall_fin_succ]
  have hline : {x : Fin 3 → K | x 0 = 0 ∧ x 1 = 0} = {x | ∀ i ∉ Set.range g, x i = 0} := by
    ext x
    simp [g, Fin.forall_fin_succ]
  obtain ⟨hp, hpd⟩ := isPrime_and_ringKrullDim (K := K) (Fin.castSucc_injective 2 : f.Injective)
  obtain ⟨hl, hld⟩ := isPrime_and_ringKrullDim (K := K) (Function.injective_of_subsingleton g)
  have hpz := zeroLocus_vanishingIdeal_coordinates (K := K) (Set.range f)
  have hlz := zeroLocus_vanishingIdeal_coordinates (K := K) (Set.range g)
  rw [← hplane] at hp hpd hpz
  rw [← hline] at hl hld hlz
  rw [Nat.card_fin] at hpd hld
  constructor
  · rw [Set.union_comm, purePart_union_left hl hp hld (by rw [hpd]; norm_num), hlz]
    intro h
    have h2 : X 2 ∈ vanishingIdeal K {x : Fin 3 → K | x 2 = 0} := fun x hx => by simpa using hx
    simpa using h h2 ![0, 0, 1] (by simp)
  · rw [purePart_union_left hp hl hpd (by rw [hld]; norm_num), hpz]
    intro h
    have h0 : X 0 ∈ vanishingIdeal K {x : Fin 3 → K | x 0 = 0 ∧ x 1 = 0} :=
      fun x hx => by simpa using hx.1
    simpa using h h0 ![1, 0, 0] (by simp)

end AdditionalLemmas.PureParts
