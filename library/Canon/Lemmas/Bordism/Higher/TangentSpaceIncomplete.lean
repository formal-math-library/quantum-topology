import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Defining submersions in a normed space that is not complete

In a normed space that is not complete the inverse function theorem fails, and two local defining
submersions of one set at one point can have derivatives with different kernels. In `ℝ × V`,
with `V` the polynomial functions on the unit interval, the zero set of
`(t, u) ↦ u - t x u - t²` is the origin alone, because `t² / (1 - t x)` is a polynomial only for
`t = 0`. Its derivative at the origin kills the vector `(1, 0)`, and so is not injective, while
the identity is a defining submersion of the origin with injective derivative.

## Main results

* `HigherBord.exists_isLocalDefiningSubmersion_ker_ne`: two submersions of the origin with
  different kernels, at a point where the tangent space is zero.
-/

noncomputable section

open scoped ContDiff

namespace HigherBord

/-- For a continuous linear map `K` and a vector `c`, if the origin is the only zero of
`(t, u) ↦ u - t K u - t² c`, then this map and the identity are local defining submersions of the
origin, the derivatives of which at the origin have different kernels, and the tangent space of
the origin is zero. -/
theorem isLocalDefiningSubmersion_sub_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : V →L[ℝ] V) (c : V)
    (hzero : ∀ p : ℝ × V, p.2 - p.1 • K p.2 - (p.1 * p.1) • c = 0 → p = 0) :
    IsLocalDefiningSubmersion ({0} : Set (ℝ × V)) 0
        (fun p : ℝ × V => p.2 - p.1 • K p.2 - (p.1 * p.1) • c) ∧
      IsLocalDefiningSubmersion ({0} : Set (ℝ × V)) 0 (fun p : ℝ × V => p - 0) ∧
      LinearMap.ker
          (fderiv ℝ (fun p : ℝ × V => p.2 - p.1 • K p.2 - (p.1 * p.1) • c) 0 :
            ℝ × V →ₗ[ℝ] V) ≠
        LinearMap.ker (fderiv ℝ (fun p : ℝ × V => p - 0) 0 : ℝ × V →ₗ[ℝ] ℝ × V) ∧
      tangentSpace ({0} : Set (ℝ × V)) 0 = ⊥ := by
  have h1 : HasFDerivAt (fun p : ℝ × V => p.1) (ContinuousLinearMap.fst ℝ ℝ V) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × V => p.2) (ContinuousLinearMap.snd ℝ ℝ V) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt
  have h4 : HasFDerivAt (fun p : ℝ × V => K p.2) (K.comp (ContinuousLinearMap.snd ℝ ℝ V)) 0 :=
    (K.comp (ContinuousLinearMap.snd ℝ ℝ V)).hasFDerivAt
  have hd : HasFDerivAt (fun p : ℝ × V => p.2 - p.1 • K p.2 - (p.1 * p.1) • c)
      (ContinuousLinearMap.snd ℝ ℝ V) 0 :=
    ((h2.sub (h1.smul h4)).sub ((h1.mul h1).smul_const c)).congr_fderiv (by ext p <;> simp)
  have hid : fderiv ℝ (fun p : ℝ × V => p - 0) 0 = ContinuousLinearMap.id ℝ (ℝ × V) := by
    simp only [sub_zero]
    exact (hasFDerivAt_id (0 : ℝ × V)).fderiv
  have hs : IsLocalDefiningSubmersion ({0} : Set (ℝ × V)) 0 (fun p : ℝ × V => p - 0) :=
    ⟨Set.univ, isOpen_univ, trivial, by fun_prop, by ext p; simp,
      ContinuousLinearMap.id ℝ (ℝ × V), by rw [hid]; rfl⟩
  refine ⟨⟨Set.univ, isOpen_univ, trivial, by fun_prop, ?_,
    ContinuousLinearMap.inr ℝ ℝ V, by rw [hd.fderiv]; ext u; simp⟩, hs, ?_, ?_⟩
  · ext p
    simp only [Set.inter_univ, Set.mem_singleton_iff, Set.mem_preimage]
    refine ⟨?_, hzero p⟩
    rintro rfl
    simp
  · intro h
    have hv : ((1, 0) : ℝ × V) ∈ LinearMap.ker
        (fderiv ℝ (fun p : ℝ × V => p.2 - p.1 • K p.2 - (p.1 * p.1) • c) 0 : ℝ × V →ₗ[ℝ] V) := by
      rw [hd.fderiv]
      rfl
    rw [h, hid] at hv
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst (LinearMap.mem_ker.1 hv))
  · refine eq_bot_iff.2 fun v hv => ?_
    have h := tangentSpace_le_ker_of_isLocalDefiningSubmersion hs hv
    rw [hid] at h
    exact h

/-- In some normed space that is not assumed complete, two local defining submersions of one set
at one point have derivatives with different kernels; their intersection, the tangent space, is
then zero. -/
theorem exists_isLocalDefiningSubmersion_ker_ne :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (M : Set E) (G : Type)
      (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (F : E → G) (x : E),
      x ∈ M ∧ IsLocalDefiningSubmersion M x F ∧ IsLocalDefiningSubmersion M x (fun y : E => y - x) ∧
        LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) ≠
          LinearMap.ker (fderiv ℝ (fun y : E => y - x) x : E →ₗ[ℝ] E) ∧
        tangentSpace M x = ⊥ := by
  classical
  let I : Set ℝ := Set.Icc 0 1
  obtain ⟨V, _, _, K, c, hzero⟩ : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (K : V →L[ℝ] V) (c : V),
      ∀ p : ℝ × V, p.2 - p.1 • K p.2 - (p.1 * p.1) • c = 0 → p = 0 := by
    let S : Submodule ℝ C(I, ℝ) := Subalgebra.toSubmodule (polynomialFunctions I)
    let ev : Polynomial ℝ →ₐ[ℝ] C(I, ℝ) := Polynomial.toContinuousMapOnAlgHom I
    have hev : ∀ q, ev q ∈ S := fun q => ⟨q, trivial, rfl⟩
    let K : S →L[ℝ] S :=
      ((ContinuousLinearMap.mul ℝ C(I, ℝ) (ev Polynomial.X)).comp S.subtypeL).codRestrict S
        fun u => (polynomialFunctions I).mul_mem (hev _) u.2
    let c : S := ⟨1, (polynomialFunctions I).one_mem⟩
    have hzero : ∀ p : ℝ × S, p.2 - p.1 • K p.2 - (p.1 * p.1) • c = 0 → p = 0 := by
      rintro ⟨t, u⟩
      intro h
      obtain ⟨q, -, hq⟩ := u.2
      replace hq : ev q = (u : C(I, ℝ)) := hq
      let Q : Polynomial ℝ := q - t • (Polynomial.X * q) - Polynomial.C (t * t)
      have hQ : Q = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot Q ((Set.Icc_infinite zero_lt_one).mono ?_)
        intro s hs
        have h' : ((u - t • K u - (t * t) • c : S) : C(I, ℝ)) ⟨s, hs⟩ = 0 := by rw [h]; rfl
        simp only [K, c, Submodule.coe_sub, Submodule.coe_smul] at h'
        simp [ev] at h'
        have hu : (u : C(I, ℝ)) ⟨s, hs⟩ = Polynomial.eval s q := by rw [← hq]; simp [ev]
        rw [hu] at h'
        simp [Q, Polynomial.IsRoot]
        linarith
      rcases eq_or_ne t 0 with rfl | ht
      · have hq0 : q = 0 := by simpa [Q] using hQ
        have hu : (u : C(I, ℝ)) = 0 := by rw [← hq, hq0, map_zero]
        exact Prod.ext rfl (Subtype.ext hu)
      · exfalso
        have h1 := congrArg (fun P => Polynomial.coeff P (q.natDegree + 1)) hQ
        simp [Q, Polynomial.coeff_X_mul, Polynomial.coeff_eq_zero_of_natDegree_lt,
          ht] at h1
        subst h1
        have h2 := congrArg (fun P => Polynomial.coeff P 0) hQ
        simp [Q, ht] at h2
    exact ⟨S, inferInstance, inferInstance, K, c, hzero⟩
  exact ⟨ℝ × V, inferInstance, inferInstance, {0}, V, inferInstance, inferInstance,
    fun p => p.2 - p.1 • K p.2 - (p.1 * p.1) • c, 0, Set.mem_singleton _,
    isLocalDefiningSubmersion_sub_smul K c hzero⟩

end HigherBord
