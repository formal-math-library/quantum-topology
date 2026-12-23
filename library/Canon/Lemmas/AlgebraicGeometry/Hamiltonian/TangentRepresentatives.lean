/-
Extensions of functions on a symplectic subvariety with tangent Hamiltonian fields.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.Basic

/-!
# Functions with tangent Hamiltonian fields

Let `I` be the ideal of a smooth subvariety of an affine Poisson variety.  If the bracket is
nondegenerate on the conormal space at each point of the subvariety, every function can be changed
by an element of `I` to one whose Hamiltonian field is tangent to the subvariety.

## Main results

* `Ideal.mem_mul_of_mem_sq`: the conormal space of a smooth subvariety is a space of covectors.
* `PoissonAlgebra.exists_sub_mem_and_bracket_mem`: functions with tangent Hamiltonian fields.
-/

noncomputable section

/-- If `A ⧸ I` is smooth, a function in `I` that vanishes to the second order at a point lies in
the product of the two ideals. -/
theorem Ideal.mem_mul_of_mem_sq (k : Type*) {A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {I m : Ideal A} [Algebra.FormallySmooth k (A ⧸ I)] (hIm : I ≤ m) {f : A} (hf : f ∈ I)
    (hf' : f ∈ m * m) : f ∈ m * I := by
  have hle : I ^ 2 ≤ I := Ideal.pow_le_self two_ne_zero
  let q : A ⧸ I ^ 2 →ₐ[k] A ⧸ I := Ideal.Quotient.factorₐ k hle
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hle
  have hqm (x : A) : q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl
  have hker (z : A ⧸ I ^ 2) (hz : q z = 0) : ∃ i ∈ I, Ideal.Quotient.mk _ i = z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, Ideal.Quotient.eq_zero_iff_mem.1 hz, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (q : A ⧸ I ^ 2 →+* A ⧸ I)) := by
    refine ⟨2, eq_bot_iff.2 ((pow_two (RingHom.ker _)).le.trans
      (Ideal.mul_le.2 fun z hz w hw ↦ ?_))⟩
    obtain ⟨i, hi, rfl⟩ := hker z hz
    obtain ⟨j, hj, rfl⟩ := hker w hw
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_two I ▸ Ideal.mul_mem_mul hi hj)
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (A ⧸ I)) q hq hnil
  have hs (z : A ⧸ I) : q (s z) = z := Algebra.FormallySmooth.liftOfSurjective_apply _ q hq hnil z
  have hδ (x : A) : ∃ i ∈ I, Ideal.Quotient.mk (I ^ 2) i =
      Ideal.Quotient.mk _ x - s (Ideal.Quotient.mk _ x) :=
    hker _ (by rw [map_sub, hs, hqm, sub_self])
  have key (x : A) (hx : x ∈ m * m) : ∃ i ∈ m * I, Ideal.Quotient.mk (I ^ 2) i =
      Ideal.Quotient.mk _ x - s (Ideal.Quotient.mk _ x) := by
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨i, hi, h⟩ := hδ a
      obtain ⟨j, hj, h'⟩ := hδ b
      refine ⟨a * j + b * i - i * j, sub_mem (add_mem (Ideal.mul_mem_mul ha hj)
        (Ideal.mul_mem_mul hb hi)) (Ideal.mul_mem_mul (hIm hi) hj), ?_⟩
      simp only [map_sub, map_add, map_mul, h, h']
      ring
    | add x _ y _ hx hy =>
      obtain ⟨i, hi, h⟩ := hx
      obtain ⟨j, hj, h'⟩ := hy
      exact ⟨i + j, add_mem hi hj, by simp only [map_add, h, h']; ring⟩
  obtain ⟨i, hi, h⟩ := key f hf'
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero, sub_zero, Ideal.Quotient.eq] at h
  rw [← sub_sub_cancel i f]
  exact sub_mem hi (Ideal.mul_mono_left hIm (pow_two I ▸ h))

namespace PoissonAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A]
  (P : PoissonAlgebra R A) {I : Ideal A}

/-- At a point where the bracket is nondegenerate on the conormal space of `I`, a multiple of the
Hamiltonian field of a function can be made tangent. -/
theorem exists_mul_bracket_sub_mem {m : Ideal A} [m.IsMaximal] (hIm : I ≤ m)
    (h : ∀ f ∈ I, (∀ g ∈ I, P.bracket f g ∈ m) → f ∈ m * I) (z : A) :
    ∃ b ∉ m, ∃ c ∈ I, ∀ i ∈ I, P.bracket c i - b * P.bracket z i ∈ I := by
  let := Ideal.Quotient.field m
  let V := I ⧸ (m • ⊤ : Submodule A I)
  have : Module.Finite (A ⧸ m) V := Module.Finite.of_restrictScalars_finite A _ _
  let e := Module.finBasis (A ⧸ m) V
  let π : I →ₗ[A] V := Submodule.mkQ _
  have hπ (x : I) : π x = 0 ↔ (x : A) ∈ m * I :=
    (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_smul_top_iff m I x)
  have hsmul (a : A) (v : V) : Ideal.Quotient.mk m a • v = a • v := rfl
  choose f hf using fun j ↦ (Submodule.mkQ_surjective _ (e j) : ∃ x, π x = e j)
  have hle : I ≤ Ideal.span (Set.range fun j ↦ (f j : A)) ⊔ m • I := fun i hi ↦ by
    choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (e.repr (π ⟨i, hi⟩) j)
    have h1 := (hπ (⟨i, hi⟩ - ∑ j, a j • f j)).1 (by
      rw [map_sub, map_sum, sub_eq_zero, ← e.sum_repr (π ⟨i, hi⟩)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← ha, hsmul, map_smul, hf])
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum] at h1
    rw [← add_sub_cancel (∑ j, (↑(a j • f j) : A)) i]
    exact Submodule.add_mem_sup (sum_mem fun j _ ↦ Ideal.mul_mem_left _ (a j)
      (Ideal.subset_span ⟨j, rfl⟩)) h1
  obtain ⟨s, hs, hsI⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian I) le_rfl hle
  replace hs : s ∉ m := fun h' ↦ (Ideal.ne_top_iff_one m).1 (Ideal.IsMaximal.ne_top ‹_›)
    (by simpa using sub_mem h' hs)
  replace hsI : ∀ i ∈ I, ∃ c : Fin _ → A, ∑ j, c j * (f j : A) = s * i := fun i hi ↦
    Ideal.mem_span_range_iff_exists_fun.1 (hsI (Submodule.smul_mem_pointwise_smul i s I hi))
  -- the values of a derivation on `I` are given by those at the functions `f j`
  have hder {K : Ideal A} (hK : I ≤ K) {D : A →ₗ[R] A} (hD : ∀ x y, D (x * y) = D x * y + x * D y)
      (hc : ∀ j, D (f j) ∈ K) (i : A) (hi : i ∈ I) : s * D i ∈ K := by
    obtain ⟨b, hb⟩ := hsI i hi
    rw [← add_sub_cancel_left (D s * i) (s * D i), ← hD, ← hb, map_sum]
    refine sub_mem (sum_mem fun j _ ↦ ?_) (Ideal.mul_mem_left _ _ (hK hi))
    rw [hD]
    exact add_mem (Ideal.mul_mem_left _ _ (hK (f j).2)) (Ideal.mul_mem_left _ _ (hc j))
  -- brackets with combinations of the functions `f j`
  have hcomb (a : Fin _ → A) (g : A) :
      P.bracket (∑ j, a j * (f j : A)) g - ∑ j, a j * P.bracket (f j : A) g ∈ I := by
    rw [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ ↦ ?_
    rw [P.bracket_swap, P.leibniz, P.bracket_swap g, P.bracket_swap g,
      show -(-P.bracket (a j) g * (f j : A) + a j * -P.bracket (f j : A) g) -
        a j * P.bracket (f j : A) g = P.bracket (a j) g * (f j : A) by ring]
    exact Ideal.mul_mem_left _ _ (f j).2
  let M : Matrix _ _ A := fun i j ↦ P.bracket (f i : A) (f j)
  have hM : M.det ∉ m := fun hd ↦ by
    have hd' : ((Ideal.Quotient.mk m).mapMatrix M).det = 0 := by
      rw [← RingHom.map_det]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hd
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd'
    choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (v j)
    have h1 := h (∑ j, a j * (f j : A)) (sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (f j).2)
      fun g hg ↦ (Ideal.IsPrime.mem_or_mem inferInstance (hder hIm (P.leibniz _) (fun j ↦ ?_)
        g hg)).resolve_left hs
    · refine hv (funext fun j ↦ ?_)
      have h2 := (hπ (∑ j, a j • f j)).2 (by
        rwa [AddSubmonoidClass.coe_finsetSum])
      rw [map_sum] at h2
      exact Fintype.linearIndependent_iff.1 e.linearIndependent v (by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h2
        rw [← ha, hsmul, map_smul, hf]) j
    · rw [← sub_add_cancel (P.bracket _ _) (∑ i, a i * P.bracket (f i : A) (f j))]
      refine add_mem (hIm (hcomb a _)) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      refine (map_sum _ _ _).trans (Eq.trans ?_ (congrFun hvM j))
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, ha]; rfl
  have hadj (j) : ∑ i, Matrix.vecMul (fun j ↦ P.bracket z (f j)) M.adjugate i * M i j =
      M.det * P.bracket z (f j) := by
    have := congrFun (Matrix.vecMul_vecMul (fun j ↦ P.bracket z (f j : A)) M.adjugate M) j
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at this
    exact this
  let c := ∑ i, Matrix.vecMul (fun j ↦ P.bracket z (f j)) M.adjugate i * (f i : A)
  have hc : c ∈ I := sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (f j).2
  refine ⟨s * M.det, fun h' ↦ (Ideal.IsPrime.mem_or_mem inferInstance h').elim hs hM, s * c,
    Ideal.mul_mem_left _ _ hc, fun i hi ↦ ?_⟩
  have h1 := hder le_rfl (D := P.bracket c - LinearMap.mulLeft R M.det ∘ₗ P.bracket z)
    (fun x y ↦ by simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      P.leibniz]; ring) (fun j ↦ by
        have := hcomb (Matrix.vecMul (fun j ↦ P.bracket z (f j)) M.adjugate) (f j)
        rwa [hadj] at this) i hi
  rw [P.bracket_swap, P.leibniz, P.bracket_swap i c]
  have h2 : s * (P.bracket c i - M.det * P.bracket z i) - P.bracket i s * c ∈ I :=
    sub_mem h1 (Ideal.mul_mem_left _ _ hc)
  convert h2 using 1
  ring

/-- **Functions with tangent Hamiltonian fields.**  If the bracket is nondegenerate on the conormal
space of `I` at each point of the subvariety, every function differs by an element of `I` from one
whose Hamiltonian field is tangent to the subvariety. -/
theorem exists_sub_mem_and_bracket_mem
    (h : ∀ (m : Ideal A) [m.IsMaximal], I ≤ m → ∀ f ∈ I, (∀ g ∈ I, P.bracket f g ∈ m) → f ∈ m * I)
    (z : A) : ∃ a, a - z ∈ I ∧ ∀ i ∈ I, P.bracket a i ∈ I := by
  let J : Ideal A :=
    { carrier := {b | ∃ c ∈ I, ∀ i ∈ I, P.bracket c i - b * P.bracket z i ∈ I}
      add_mem' := by
        rintro b b' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
        refine ⟨c + c', add_mem hc hc', fun i hi ↦ ?_⟩
        rw [map_add, LinearMap.add_apply, add_mul, add_sub_add_comm]
        exact add_mem (h i hi) (h' i hi)
      zero_mem' := ⟨0, zero_mem _, fun i _ ↦ by simp⟩
      smul_mem' := by
        rintro r b ⟨c, hc, h⟩
        refine ⟨r * c, Ideal.mul_mem_left _ _ hc, fun i hi ↦ ?_⟩
        rw [P.bracket_swap, P.leibniz, P.bracket_swap i c, smul_eq_mul,
          show -(P.bracket i r * c + r * -P.bracket c i) - r * b * P.bracket z i =
            r * (P.bracket c i - b * P.bracket z i) - P.bracket i r * c by ring]
        exact sub_mem (Ideal.mul_mem_left _ _ (h i hi)) (Ideal.mul_mem_left _ _ hc) }
  have hIJ : I ≤ J := fun b hb ↦ ⟨0, zero_mem _, fun i _ ↦ by
    simpa using neg_mem (Ideal.mul_mem_right _ _ hb)⟩
  obtain ⟨c, hc, hcz⟩ : (1 : A) ∈ J := by
    by_contra h1
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J fun hJ ↦ h1 (hJ ▸ Submodule.mem_top)
    obtain ⟨b, hb, hb'⟩ := P.exists_mul_bracket_sub_mem (hIJ.trans hJm) (h m (hIJ.trans hJm)) z
    exact hb (hJm hb')
  refine ⟨z - c, by simpa using hc, fun i hi ↦ ?_⟩
  rw [map_sub, LinearMap.sub_apply, ← neg_sub, ← one_mul (P.bracket z i)]
  exact neg_mem (hcz i hi)

end PoissonAlgebra
