/-
Derivatives of products of functions through finitely many vector fields.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Partial
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Canon.Lemmas.FieldTheory.BV.GradedPairing
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Finitely many vector fields generate the derivatives

The tangent spaces of a σ-compact manifold are spanned by the values of finitely many vector fields.
So the derivatives of functions along smooth maps to the manifold are combinations of their
derivatives along these fields, and the partial derivatives of products of functions of one point
are combinations of finitely many products of differential operators.

## Main results

* `BVTheory.exists_chain_rule`: the chain rule with finitely many vector fields.
* `BVTheory.exists_partialList_prod`: derivatives of products.
-/

open Bundle FurtherTheory EllipticTorus
open scoped Manifold ContDiff Matrix

noncomputable section

namespace BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The derivative of functions along a smooth vector field is an operator of order one. -/
theorem isDiffOpOfOrder_mfderiv_apply {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    IsDiffOpOfOrder (𝓡 n) 1 fun (g : M → ℝ) x => (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x (X x) : ℝ) := by
  set A : (M → ℝ) → M → ℝ := fun g x => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x (X x)
  have hd : ∀ {g : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x) := fun hg x =>
    (hg.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hmul : ∀ {f g : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g →
      commutator f A g = A f • g := fun {f g} hf hg => funext fun x => by
    have h : A (f • g) x = f x * A g x + g x * A f x := 
      congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L (X x)) ((hd hf x).mul (hd hg x)).mfderiv
    change A (f • g) x - f x * A g x = A f x * g x
    rw [h]
    ring
  have hs : ∀ g, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (A g) := fun g hg =>
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      ((ContMDiff.contMDiff_tangentMap hg (m := ∞) (by simp)).comp hX)
  refine ⟨hs, fun f g hf hg => funext fun x => ?_, fun c g hg => funext fun x => ?_,
    fun fs hl hfs g hg => ?_⟩
  · exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L (X x))
      ((hd hf x).add (hd hg x)).mfderiv
  · exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L (X x))
      ((hd hg x).const_smul c).mfderiv
  · obtain ⟨f, f', rfl⟩ := List.length_eq_two.1 hl
    have hf := hfs f (by simp)
    have hf' := hfs f' (by simp)
    change commutator f' A (f • g) - f • commutator f' A g = 0
    rw [hmul hf' (hf.smul hg), hmul hf' hg, smul_comm, sub_self]

variable (n M) [T2Space M] [SigmaCompactSpace M]

/-- **Finitely many vector fields suffice for the chain rule**: the derivative of a function along a
smooth map to the manifold is a combination of its derivatives along these fields, with coefficients
that do not depend on the function. -/
theorem exists_chain_rule :
    ∃ (N : ℕ) (X : Fin N → (M → ℝ) → M → ℝ), (∀ i, IsDiffOpOfOrder (𝓡 n) 1 (X i)) ∧
      ∀ (d : ℕ) (ρ : (Fin d → ℝ) → M), ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ∞ ρ → ∀ v : Fin d → ℝ,
        ∃ c : Fin N → (Fin d → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) ∧
          ∀ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g → ∀ z,
            fderiv ℝ (g ∘ ρ) z v = ∑ i, c i z * X i g (ρ z) := by
  obtain ⟨E, Φ, h⟩ := exists_fieldBundle (n := n) (M := M) (δ := fun _ : Unit => 0)
    (fun _ => EuclideanSpace ℝ (Fin n)) (fun _ => TangentSpace (𝓡 n)) (fun _ _ _ => rfl)
  obtain ⟨σ, hσ, hs⟩ := exists_components h ()
  have hself : ∀ x (v : TangentSpace (𝓡 n) x), σ x (Φ () x v) = v := fun x v => by
    obtain ⟨h1, h2⟩ := (h.mem_range_iff () x _).1 ⟨v, rfl⟩
    refine h.injective () x (funext fun a => ?_)
    rw [hσ, h1]
    split_ifs with ha
    exacts [rfl, (h2 a ha).symm]
  refine ⟨E.size, fun i g x => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x (σ x fun j => if i = j then 1 else 0),
    fun i => isDiffOpOfOrder_mfderiv_apply (hs _), fun d ρ hρ v => ⟨fun i z =>
      Φ () (ρ z) (mfderiv 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ρ z v) i, fun i => ?_, fun g hg z => ?_⟩⟩
  · have h1 : ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 n).tangent ∞ fun z =>
        tangentMap 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ρ ⟨z, v⟩ :=
      (ContMDiff.contMDiff_tangentMap hρ (m := ∞) (by simp)).comp
        (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := v)))
    exact contMDiff_iff_contDiff.1 (contMDiff_pi_space.1 ((h.smooth ()).comp h1) i)
  · have hg' := (hg.contMDiffAt (x := ρ z)).mdifferentiableAt (by simp)
    have hρ' := (hρ.contMDiffAt (x := z)).mdifferentiableAt (by simp)
    have e : fderiv ℝ (g ∘ ρ) z v = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g (ρ z)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ρ z v) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp z hg' hρ']
      rfl
    rw [e]
    conv_lhs => rw [← hself (ρ z) (mfderiv 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ρ z v),
      LinearMap.pi_apply_eq_sum_univ (σ (ρ z)), map_sum]
    simp only [map_smul]
    rfl

/-- **Derivatives of products of functions of one point.**  Finitely many products of differential
operators express the partial derivatives of order at most `r` of all products, along all smooth
maps from coordinate spaces. -/
theorem exists_partialList_prod (k r : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Fin k → (M → ℝ) → M → ℝ),
      (∀ w j, ∃ r', IsDiffOpOfOrder (𝓡 n) r' (Q w j)) ∧
      ∀ (d : ℕ) (ρ : Fin k → (Fin d → ℝ) → M),
        (∀ j, ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ∞ (ρ j)) → ∀ l : List (Fin d), l.length ≤ r →
          ∃ c : κ → (Fin d → ℝ) → ℝ, (∀ w, ContDiff ℝ ∞ (c w)) ∧
            ∀ g : Fin k → M → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g j)) → ∀ z,
              partialList l (fun z => ∏ j, g j (ρ j z)) z =
                ∑ w, c w z * ∏ j, Q w j (g j) (ρ j z) := by
  classical
  induction r with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ g => g, fun _ _ => ⟨0, fun _ h => h, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl, fun fs hl _ u _ => ?_⟩, fun d ρ hρ l hl => ⟨fun _ _ => 1,
        fun _ => contDiff_const, fun g _ z => ?_⟩⟩
    · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
      exact sub_self (f • u)
    · obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      simp [partialList]
  | succ r ih =>
    obtain ⟨κ, _, Q, hQ, h⟩ := ih
    obtain ⟨N, X, hX, hc⟩ := exists_chain_rule n M
    refine ⟨κ × Option (Fin k × Fin N), inferInstance, fun p => p.2.elim (Q p.1) fun q =>
      Function.update (Q p.1) q.1 fun g => X q.2 (Q p.1 q.1 g), ?_, fun d ρ hρ l hl => ?_⟩
    · rintro ⟨w, _ | ⟨j, i⟩⟩ j'
      · exact hQ w j'
      · rcases eq_or_ne j' j with rfl | hj
        · obtain ⟨r', hr'⟩ := hQ w j'
          refine ⟨1 + r', ?_⟩
          simp only [Option.elim, Function.update_self]
          exact (hX i).comp hr'
        · simp only [Option.elim, Function.update_of_ne hj]
          exact hQ w j'
    · rcases l with _ | ⟨b, l⟩
      · obtain ⟨c, hcs, e⟩ := h d ρ hρ [] (Nat.zero_le r)
        refine ⟨fun p => p.2.elim (c p.1) fun _ => 0, ?_, fun g hg z => ?_⟩
        · rintro ⟨w, _ | _⟩
          exacts [hcs w, contDiff_const]
        · rw [e g hg, Fintype.sum_prod_type]
          simp [Fintype.sum_option]
      · obtain ⟨c, hcs, e⟩ := h d ρ hρ l (by simpa using hl)
        choose γ hγ hγe using fun j => hc d (ρ j) (hρ j) (Pi.single b 1)
        refine ⟨fun p => p.2.elim (fun z => fderiv ℝ (c p.1) z (Pi.single b 1)) fun q z =>
          c p.1 z * γ q.1 q.2 z, ?_, fun g hg z => ?_⟩
        · rintro ⟨w, _ | q⟩
          exacts [((hcs w).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
            (hcs w).mul (hγ q.1 q.2)]
        · have hq : ∀ w j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q w j (g j)) := fun w j =>
            (hQ w j).choose_spec.contMDiff_apply _ (hg j)
          have hd : ∀ w j, HasFDerivAt (fun z => Q w j (g j) (ρ j z))
              (fderiv ℝ (Q w j (g j) ∘ ρ j) z) z := fun w j => DifferentiableAt.hasFDerivAt
            ((contMDiff_iff_contDiff.1 ((hq w j).comp (hρ j))).differentiable (by simp) z)
          have hw := fun w => ((hcs w).differentiable (by simp) z).hasFDerivAt.fun_mul
            (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => hd w j)
          change fderiv ℝ (partialList l fun z => ∏ j, g j (ρ j z)) z (Pi.single b 1) = _
          rw [funext (e g hg), (HasFDerivAt.fun_sum fun w _ => hw w).fderiv, Fintype.sum_prod_type]
          have hX' : ∀ w (q : Fin k × Fin N), ∏ j, Function.update (Q w) q.1
              (fun g => X q.2 (Q w q.1 g)) j (g j) (ρ j z) = X q.2 (Q w q.1 (g q.1)) (ρ q.1 z) *
                ∏ j ∈ Finset.univ.erase q.1, Q w j (g j) (ρ j z) := fun w q => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q.1), Function.update_self]
            exact congrArg _ (Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
          simp only [sum_apply, Fintype.sum_option, Option.elim, hX', Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
             hγe _ _ (hq w _), Finset.mul_sum]
          rw [add_comm, mul_comm (∏ j, Q w j (g j) (ρ j z))]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            ring)

end BVTheory
