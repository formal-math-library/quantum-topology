import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.FullyFaithful
import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.Points
import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.SymmetricTensors

/-!
# The cospectrum of a smooth coalgebra determines the coalgebra

A smooth coalgebra is the union of the subcoalgebras of tensors of bounded degree. So it is
determined, up to isomorphism, by its cospectrum.

## Main results

* `ComplementaryLemmas.SmoothCoalgebra.nonempty_coalgEquiv`
-/

universe u

open Coalgebra TensorProduct CategoryTheory DirectSum

noncomputable section

namespace ComplementaryLemmas.SmoothCoalgebra

section DirectSum

variable {R : Type u} [CommRing R] {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

variable (R N) in
/-- The part of degree at most `n` of an element of a graded module. -/
def truncation (n : ℕ) : (⨁ i, N i) →ₗ[R] ⨁ i, N i :=
  ∑ i ∈ Finset.range (n + 1), lof R ℕ N i ∘ₗ component R ℕ N i

theorem truncation_lof (n i : ℕ) (y : N i) :
    truncation R N n (lof R ℕ N i y) = if i ≤ n then lof R ℕ N i y else 0 := by
  have h (j : ℕ) (hj : j ≠ i) : lof R ℕ N j (component R ℕ N j (lof R ℕ N i y)) = 0 := by
    rw [component.of, dif_neg hj.symm, map_zero]
  rw [truncation, LinearMap.sum_apply]
  split_ifs with hi
  · refine (Finset.sum_eq_single i (fun j _ hj => h j hj) fun hj => ?_).trans
      (congrArg _ (component.lof_self R i y))
    exact (hj (Finset.mem_range_succ_iff.2 hi)).elim
  · exact Finset.sum_eq_zero fun j hj => h j fun hji => hi (hji ▸ Finset.mem_range_succ_iff.1 hj)

theorem component_truncation (n i : ℕ) (x : ⨁ i, N i) :
    component R ℕ N i (truncation R N n x) = if i ≤ n then component R ℕ N i x else 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    split_ifs <;> simp
  | of j y =>
    rw [← lof_eq_of R, truncation_lof]
    split_ifs with hj hi hi
    · rfl
    · rw [component.of, dif_neg fun h : j = i => hi (h ▸ hj)]
    · rw [component.of, dif_neg fun h : j = i => hj (h ▸ hi), map_zero]
    · exact map_zero _

theorem truncation_truncation {n m : ℕ} (h : n ≤ m) (x : ⨁ i, N i) :
    truncation R N m (truncation R N n x) = truncation R N n x :=
  DirectSum.ext_component R fun i => by
    rw [component_truncation, component_truncation]
    split_ifs with h₁ h₂ h₂
    · rfl
    · rfl
    · exact (h₁ (h₂.trans h)).elim
    · rfl

theorem exists_truncation_eq (x : ⨁ i, N i) : ∃ n, truncation R N n x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m, ?_⟩
    rw [map_add, ← hn, ← hm, truncation_truncation (le_max_left n m),
      truncation_truncation (le_max_right n m)]
  | of i y => exact ⟨i, (truncation_lof i i y).trans (if_pos le_rfl)⟩

end DirectSum

/-- A finitely generated projective module has coordinates. -/
theorem exists_coord (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] : ∃ (m : ℕ) (f : Fin m → N →ₗ[R] R) (x : Fin m → N),
      ∀ y, ∑ k, f k y • x k = y := by
  obtain ⟨m, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  exact ⟨m, fun k => LinearMap.proj k ∘ₗ g, fun k => f fun j => if k = j then 1 else 0, fun y =>
    (LinearMap.pi_apply_eq_sum_univ f (g y)).symm.trans (LinearMap.congr_fun hfg y)⟩

section Coalgebra

variable {R C M : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] (e : C ≃ₗ[R] DividedPowerCoalgebra R M)

/-- The part of degree at most `n` of an element of a coalgebra that is a divided power
coalgebra. -/
def proj (n : ℕ) : C →ₗ[R] C :=
  e.symm.toLinearMap ∘ₗ truncation R (fun i => TensorPower.symmetricTensors R i M) n ∘ₗ
    e.toLinearMap

omit [Coalgebra R C] in
theorem toTensorPower_map_proj (n a b : ℕ) (z : C ⊗[R] C) :
    DividedPowerCoalgebra.toTensorPower R M a b
      (TensorProduct.congr e e (TensorProduct.map (proj e n) (proj e n) z)) =
        if a ≤ n ∧ b ≤ n then
          DividedPowerCoalgebra.toTensorPower R M a b (TensorProduct.congr e e z) else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, ite_self]
  | add z w hz hw =>
    simp only [map_add, hz, hw]
    split_ifs <;> simp
  | tmul c d =>
    have h (a : ℕ) (c : C) : component R ℕ _ a (e (proj e n c)) =
        if a ≤ n then component R ℕ _ a (e c) else 0 := by
      rw [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
      exact component_truncation n a (e c)
    rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    refine (congrArg₂ (fun (x : TensorPower.symmetricTensors R a M)
      (y : TensorPower.symmetricTensors R b M) => (x : ⨂[R]^a M) ⊗ₜ[R] (y : ⨂[R]^b M))
        (h a c) (h b d)).trans ?_
    by_cases ha : a ≤ n <;> by_cases hb : b ≤ n <;> simp [ha, hb]
    rfl

theorem map_comul_proj [Module.Flat R M] [Module.Flat R C]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) {n i : ℕ} (hi : i ≤ n)
    (y : TensorPower.symmetricTensors R i M) :
    TensorProduct.map (proj e n) (proj e n) (comul (R := R) (e.symm (lof R ℕ _ i y))) =
      comul (R := R) (e.symm (lof R ℕ _ i y)) := by
  have := Module.Flat.directSum_iff.1 (Module.Flat.of_linearEquiv (R := R) e.symm)
  refine (TensorProduct.congr e e).injective (eq_of_toTensorPower fun a b => ?_)
  rw [toTensorPower_map_proj]
  split_ifs with h
  · rfl
  · exact (he.comul_lof_of_ne i a b (by omega) y).symm

theorem nonempty_finiteProjection [Module.Finite R M] [Module.Projective R M] [Module.Flat R C]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) (n : ℕ) :
    Nonempty (FiniteProjection (proj e n)) := by
  have h (i : ℕ) : ∃ (m : ℕ) (f : Fin m → TensorPower.symmetricTensors R i M →ₗ[R] R)
      (x : Fin m → TensorPower.symmetricTensors R i M), ∀ y, ∑ k, f k y • x k = y :=
    have ⟨_, _⟩ := finite_projective_symmetricTensors R M i
    exists_coord R _
  choose m f x hfx using h
  exact ⟨{
    ι := Σ i : Fin (n + 1), Fin (m i)
    coord := fun j => f j.1 j.2 ∘ₗ component R ℕ _ j.1 ∘ₗ e.toLinearMap
    vector := fun j => e.symm (lof R ℕ _ j.1 (x j.1 j.2))
    sum_coord := fun c => by
      have h (i : ℕ) : ∑ k, f i k (component R ℕ _ i (e c)) • e.symm (lof R ℕ _ i (x i k)) =
          e.symm (lof R ℕ _ i (component R ℕ _ i (e c))) := by
        conv_rhs => rw [← hfx i (component R ℕ _ i (e c))]
        simp only [map_sum, map_smul]
      refine (Fintype.sum_sigma _).trans ((Finset.sum_congr rfl
        fun (i : Fin (n + 1)) _ => h i).trans ?_)
      rw [Fin.sum_univ_eq_sum_range fun i => e.symm (lof R ℕ _ i (component R ℕ _ i (e c))),
        ← map_sum, proj, truncation]
      simp
    map_vector := fun j => by
      rw [proj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, e.apply_symm_apply]
      exact congrArg e.symm ((truncation_lof n j.1 _).trans (if_pos (Nat.lt_succ_iff.1 j.1.2)))
    map_comul := fun j => map_comul_proj e he (Nat.lt_succ_iff.1 j.1.2) _ }⟩

end Coalgebra

variable {R C D : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- A smooth coalgebra is the union of the subcoalgebras of tensors of bounded degree. -/
theorem nonempty_exhaustion [Module.Flat R C] [IsCocomm R C] (hC : IsSmooth R C) :
    Nonempty (Exhaustion R C) := by
  obtain ⟨M, _, _, _, _, e, he⟩ := hC
  have h {n : ℕ} {c : C} (hc : truncation R _ n (e c) = e c) : proj e n c = c :=
    (congrArg e.symm hc).trans (e.symm_apply_apply c)
  exact ⟨{
    proj := proj e
    proj_proj := fun {m n} hnm c => h (by
      have he : e (proj e n c) = truncation R _ n (e c) := e.apply_symm_apply _
      rw [he, truncation_truncation hnm])
    exists_proj_eq := fun c => (exists_truncation_eq (e c)).imp fun _ => h
    point := fun n => (nonempty_finiteProjection e he n).some.universalPoint }⟩

/-- **Smooth coalgebras with isomorphic cospectra are isomorphic.** -/
theorem nonempty_coalgEquiv [Module.Flat R C] [IsCocomm R C] [Module.Flat R D] [IsCocomm R D]
    (hC : IsSmooth R C) (hD : IsSmooth R D) (i : cospectrum R C ≅ cospectrum R D) :
    Nonempty (C ≃ₗc[R] D) := by
  obtain ⟨E⟩ := nonempty_exhaustion hC
  obtain ⟨E'⟩ := nonempty_exhaustion hD
  exact E.nonempty_coalgEquiv E' i

/-- Isomorphic coalgebras have isomorphic dual algebras. -/
def dualEquiv (F : C ≃ₗc[R] D) : WithConv (D →ₗ[R] R) ≃ₐ[R] WithConv (C →ₗ[R] R) :=
  .ofLinearEquiv
    ((WithConv.linearEquiv R _).trans ((F.toLinearEquiv.congrLeft R R).symm.trans
      (WithConv.linearEquiv R _).symm))
    (WithConv.ext (LinearMap.ext fun c => LinearMap.congr_fun F.counit_comp c))
    fun f g => WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib f g F.toCoalgHom)

theorem dualEquiv_apply (F : C ≃ₗc[R] D) (f : WithConv (D →ₗ[R] R)) (c : C) :
    dualEquiv F f c = f (F c) := rfl

end ComplementaryLemmas.SmoothCoalgebra
