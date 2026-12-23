/-
Affine spaces mapped injectively into a chart of projective space.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Projective

/-!
# Images of affine spaces in projective space

An injective polynomial map of `k^τ` into vectors with one coordinate constantly `1` gives an
irreducible closure in projective space of dimension `#τ`.

## Main results

* `AffineVariety.isIrreducible_closure_range_mk`: the closure is irreducible.
* `AffineVariety.projDim_closure_range_mk`: it has dimension `#τ`.
-/

open MvPolynomial

namespace AffineVariety

variable {k : Type*} [Field k] {σ τ : Type*}

attribute [local instance] zariskiTopology projectiveTopology

variable {Φ : σ → MvPolynomial τ k} {j : σ} (hj : Φ j = 1)

include hj in
/-- A vector with a coordinate `1` is not zero. -/
theorem polynomialMap_ne_zero (x : τ → k) : (fun i => eval x (Φ i)) ≠ 0 := fun h => by
  simpa [hj] using congr_fun h j

include hj in
/-- The induced map to projective space is continuous. -/
theorem continuous_polynomialMap_mk :
    Continuous fun x : τ → k =>
      Projectivization.mk k (fun i => eval x (Φ i)) (polynomialMap_ne_zero hj x) :=
  continuous_coinduced_rng.comp
    ((continuous_polynomialMap Φ).subtype_mk fun x => polynomialMap_ne_zero hj x)

variable [IsAlgClosed k] [Finite τ]

include hj in
/-- The closure of the image is irreducible. -/
theorem isIrreducible_closure_range_mk :
    IsIrreducible (closure (Set.range fun x : τ → k =>
      Projectivization.mk k (fun i => eval x (Φ i)) (polynomialMap_ne_zero hj x))) := by
  rw [← Set.image_univ]
  exact (isIrreducible_univ.image _ (continuous_polynomialMap_mk hj).continuousOn).closure

variable [Finite σ]

include hj in
/-- The closure of the image of an injective map has the dimension of its source. -/
theorem projDim_closure_range_mk
    (hinj : Function.Injective fun (x : τ → k) i => eval x (Φ i)) :
    projDim (closure (Set.range fun x : τ → k =>
      Projectivization.mk k (fun i => eval x (Φ i)) (polynomialMap_ne_zero hj x))) =
          Nat.card τ := by
  classical
  set S := closure (Set.range fun x : τ → k =>
    Projectivization.mk k (fun i => eval x (Φ i)) (polynomialMap_ne_zero hj x)) with hS
  have hSc : IsClosed S := isClosed_closure
  have hSi : IsIrreducible S := isIrreducible_closure_range_mk hj
  have hCc := isClosed_iff_coneOver.1 hSc
  have hCi := isIrreducible_coneOver hSc hSi
  -- the affine image is a proper closed subset of the cone
  have hmem : Set.range (fun (x : τ → k) i => eval x (Φ i)) ⊆ coneOver S := by
    rintro _ ⟨x, rfl⟩ h
    exact subset_closure ⟨x, rfl⟩
  have hlt : Nat.card τ < dimNat (coneOver S) := by
    rw [← dimNat_closure_range_eq Φ hinj]
    refine dimNat_lt isClosed_closure (isIrreducible_range Φ).closure hCc hCi
      ⟨closure_minimal hmem hCc, fun h => ?_⟩
    have h0 : (0 : σ → k) ∈ closure (Set.range fun (x : τ → k) i => eval x (Φ i)) :=
      h (zero_mem_coneOver S)
    have hsub : Set.range (fun (x : τ → k) i => eval x (Φ i)) ⊆ {v | eval v (X j - 1) = 0} := by
      rintro _ ⟨x, rfl⟩
      simp [hj]
    simpa using closure_minimal hsub (isClosed_setOf_eval_eq_zero _) h0
  -- the cone is the closure of the image of the multiples
  let Ψ : σ → MvPolynomial (Option τ) k := fun i => X none * rename some (Φ i)
  have heval : ∀ (y : Option τ → k) i,
      eval y (Ψ i) = y none * eval (fun t => y (some t)) (Φ i) := fun y i => by
    simp [Ψ, eval_rename, Function.comp_def]
  set C := closure (Set.range fun (y : Option τ → k) i => eval y (Ψ i)) with hC
  have hCcone : IsCone C := by
    intro c v hv
    have hcont : Continuous fun w : σ → k => c • w := by
      rw [show (fun w : σ → k => c • w) =
        fun w i => eval w (MvPolynomial.C c * X i) from _root_.funext fun w => _root_.funext
          fun i => by simp]
      exact continuous_polynomialMap _
    refine closure_minimal ?_ (isClosed_closure.preimage hcont) hv
    rintro _ ⟨y, rfl⟩
    refine subset_closure ⟨Function.update y none (c * y none), _root_.funext fun i => ?_⟩
    simp [heval, mul_assoc]
  have h0 : (0 : σ → k) ∈ C := subset_closure ⟨0, _root_.funext fun i => by simp [Ψ]⟩
  have hle : coneOver S ⊆ C := by
    rw [← hCcone.coneOver_pointsOf h0, coneOver_subset_iff]
    refine closure_minimal ?_ (isClosed_pointsOf isClosed_closure hCcone)
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k _ (polynomialMap_ne_zero hj x)
    change Projectivization.rep _ ∈ C
    rw [← ha]
    exact hCcone (a : k) _
        (subset_closure ⟨fun o => o.elim 1 x, _root_.funext fun i => by simp [heval]⟩)
  have hdim := dimNat_coneOver hSc hSi
  have hup := (dimNat_mono hCc hCi isClosed_closure (isIrreducible_range Ψ).closure hle).trans
    (dimNat_closure_range_le Ψ)
  rw [Finite.card_option] at hup
  omega

end AffineVariety
