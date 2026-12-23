import Canon.Algebra.Vertex.Virasoro.Decomposition
import Canon.Lemmas.Virasoro.HalfLaurent
import Canon.Lemmas.Virasoro.Vacuum

/-!
# Tests for decompositions into highest weight representations
-/

namespace VirasoroAlgebra

open scoped TensorProduct DirectSum

section General

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]
  {A Abar : Type*} [DecidableEq A] [DecidableEq Abar]
  {S : Set (A × Abar)} {M : A → Type*} {Mbar : Abar → Type*}
  [∀ α, AddCommGroup (M α)] [∀ α, Module ℂ (M α)] [∀ α, LieRingModule VirasoroAlgebra (M α)]
  [∀ α, LieModule ℂ VirasoroAlgebra (M α)]
  [∀ α, AddCommGroup (Mbar α)] [∀ α, Module ℂ (Mbar α)]
  [∀ α, LieRingModule VirasoroAlgebra (Mbar α)] [∀ α, LieModule ℂ VirasoroAlgebra (Mbar α)]
  {e : (⨁ s : S, M s.1.1 ⊗[ℂ] Mbar s.1.2) ≃ₗ[ℂ] H} {Ω : H} {zero : A} {zerobar : Abar}

/-- The pair of the labels of the basic representations occurs in the sum. -/
theorem IsHighestWeightDecomposition.mem
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) : (zero, zerobar) ∈ S :=
  hd.vacuum.1

/-- The vacuum of a decomposition is not the zero vector. -/
theorem IsHighestWeightDecomposition.vacuum_ne_zero
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) : Ω ≠ 0 := by
  obtain ⟨h, Ω₀, Ω₀', rfl, hΩ₀, hΩ₀'⟩ := hd.vacuum
  have := hd.irreducible _ h
  have := hd.irreducible_bar _ h
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have h1 : Ω₀ ⊗ₜ[ℂ] Ω₀' ≠ 0 :=
    tmul_ne_zero (ne_zero_of_vacuumModule_eq_top hΩ₀) (ne_zero_of_vacuumModule_eq_top hΩ₀')
  intro h0
  rw [LinearEquiv.map_eq_zero_iff, DirectSum.lof_eq_of] at h0
  exact h1 (DirectSum.of_injective (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _
    (h0.trans (map_zero _).symm))

/-- The zero vector is not the vacuum of a decomposition. -/
theorem not_isHighestWeightDecomposition_zero :
    ¬ IsHighestWeightDecomposition S M Mbar e 0 zero zerobar :=
  fun hd => hd.vacuum_ne_zero rfl

/-- The vacuum is a vector of the summand of the basic representations: its components in the
other summands vanish. -/
theorem IsHighestWeightDecomposition.symm_vacuum_apply
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) (s : S)
    (hs : s.1 ≠ (zero, zerobar)) : e.symm Ω s = 0 := by
  obtain ⟨h, Ω₀, Ω₀', rfl, -, -⟩ := hd.vacuum
  rw [LinearEquiv.symm_apply_apply, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ fun h' => hs (congrArg Subtype.val h')

/-- The component of the vacuum in the summand of the basic representations is not zero. -/
theorem IsHighestWeightDecomposition.symm_vacuum_apply_ne_zero
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) :
    e.symm Ω ⟨(zero, zerobar), hd.mem⟩ ≠ 0 := by
  obtain ⟨h, Ω₀, Ω₀', rfl, hΩ₀, hΩ₀'⟩ := hd.vacuum
  have := hd.irreducible _ h
  have := hd.irreducible_bar _ h
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  rw [LinearEquiv.symm_apply_apply]
  exact (DirectSum.lof_apply ℂ (M := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ _).trans_ne
    (tmul_ne_zero (ne_zero_of_vacuumModule_eq_top hΩ₀) (ne_zero_of_vacuumModule_eq_top hΩ₀'))

/-- The labels of the basic representations are determined by the vacuum. -/
theorem IsHighestWeightDecomposition.basic_unique {zero' : A} {zerobar' : Abar}
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar)
    (hd' : IsHighestWeightDecomposition S M Mbar e Ω zero' zerobar') :
    zero' = zero ∧ zerobar' = zerobar := by
  by_contra hne
  exact hd'.symm_vacuum_apply_ne_zero (hd.symm_vacuum_apply ⟨(zero', zerobar'), hd'.mem⟩
    fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)

/-- The basic holomorphic representation is the span of the states `L_{-n₁} ⋯ L_{-n_k} |0⟩` of
the state space: there is an injective linear map from `[φ_0]` to `H` which commutes with the
holomorphic modes and whose range is the span of these states. -/
theorem IsHighestWeightDecomposition.exists_range_eq_span
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) :
    ∃ j : M zero →ₗ[ℂ] H, Function.Injective j ∧
      (∀ (x : VirasoroAlgebra) (m : M zero),
        j ⁅x, m⁆ = ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), j m⁆) ∧
      LinearMap.range j = Submodule.span ℂ (Set.range fun l : List ℕ => l.foldr
        (fun (n : ℕ) w => ⁅((L (-((n : ℤ) + 1)), 0) : VirasoroAlgebra × VirasoroAlgebra), w⁆)
        Ω) := by
  obtain ⟨h, Ω₀, Ω₀', rfl, hΩ₀, hΩ₀'⟩ := hd.vacuum
  have := hd.irreducible_bar _ h
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  let j : M zero →ₗ[ℂ] H := e.toLinearMap ∘ₗ
    DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) ⟨(zero, zerobar), h⟩ ∘ₗ
    (TensorProduct.mk ℂ (M zero) (Mbar zerobar)).flip Ω₀'
  have hj : ∀ m, j m = e (DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2)
      ⟨(zero, zerobar), h⟩ (m ⊗ₜ[ℂ] Ω₀')) := fun m => rfl
  have hlie : ∀ (x : VirasoroAlgebra) (m : M zero),
      j ⁅x, m⁆ = ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), j m⁆ := fun x m => by
    rw [hj, hj]
    exact (hd.lie_left ⟨(zero, zerobar), h⟩ x m Ω₀').symm
  refine ⟨j, fun m m' hmm => ?_, hlie, ?_⟩
  · rw [hj, hj] at hmm
    have h1 := e.injective hmm
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h1
    exact tmul_left_injective (ne_zero_of_vacuumModule_eq_top hΩ₀')
      (DirectSum.of_injective (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ h1)
  · have hdesc : ∀ l : List ℕ, j (descendant Ω₀ l) = l.foldr
        (fun (n : ℕ) w => ⁅((L (-((n : ℤ) + 1)), 0) : VirasoroAlgebra × VirasoroAlgebra), w⁆)
        (j Ω₀) := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih =>
        rw [descendant_cons, hlie, ih]
        rfl
    rw [LinearMap.range_eq_map, ← hΩ₀, vacuumModule, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℂ) (congrArg Set.range (funext hdesc))

/-- The basic antiholomorphic representation is the span of the states
`L̄_{-n₁} ⋯ L̄_{-n_k} |0⟩` of the state space: there is an injective linear map from `[φ̄_0]`
to `H` which commutes with the antiholomorphic modes and whose range is the span of these
states. -/
theorem IsHighestWeightDecomposition.exists_range_eq_span_bar
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) :
    ∃ j : Mbar zerobar →ₗ[ℂ] H, Function.Injective j ∧
      (∀ (x : VirasoroAlgebra) (m : Mbar zerobar),
        j ⁅x, m⁆ = ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), j m⁆) ∧
      LinearMap.range j = Submodule.span ℂ (Set.range fun l : List ℕ => l.foldr
        (fun (n : ℕ) w => ⁅((0, L (-((n : ℤ) + 1))) : VirasoroAlgebra × VirasoroAlgebra), w⁆)
        Ω) := by
  obtain ⟨h, Ω₀, Ω₀', rfl, hΩ₀, hΩ₀'⟩ := hd.vacuum
  have := hd.irreducible _ h
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  let j : Mbar zerobar →ₗ[ℂ] H := e.toLinearMap ∘ₗ
    DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) ⟨(zero, zerobar), h⟩ ∘ₗ
    TensorProduct.mk ℂ (M zero) (Mbar zerobar) Ω₀
  have hj : ∀ m, j m = e (DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2)
      ⟨(zero, zerobar), h⟩ (Ω₀ ⊗ₜ[ℂ] m)) := fun m => rfl
  have hlie : ∀ (x : VirasoroAlgebra) (m : Mbar zerobar),
      j ⁅x, m⁆ = ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), j m⁆ := fun x m => by
    rw [hj, hj]
    exact (hd.lie_right ⟨(zero, zerobar), h⟩ x Ω₀ m).symm
  refine ⟨j, fun m m' hmm => ?_, hlie, ?_⟩
  · rw [hj, hj] at hmm
    have h1 := e.injective hmm
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h1
    exact tmul_right_injective (ne_zero_of_vacuumModule_eq_top hΩ₀)
      (DirectSum.of_injective (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ h1)
  · have hdesc : ∀ l : List ℕ, j (descendant Ω₀' l) = l.foldr
        (fun (n : ℕ) w => ⁅((0, L (-((n : ℤ) + 1))) : VirasoroAlgebra × VirasoroAlgebra), w⁆)
        (j Ω₀') := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih =>
        rw [descendant_cons, hlie, ih]
        rfl
    rw [LinearMap.range_eq_map, ← hΩ₀', vacuumModule, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℂ) (congrArg Set.range (funext hdesc))

/-- The conditions on the vacuum do not depend on the way in which it is written as a tensor
product of a vector of `[φ_0]` and a vector of `[φ̄_0]`. -/
theorem IsHighestWeightDecomposition.vacuumModule_eq_top
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) (h : (zero, zerobar) ∈ S)
    {Ω₀ : M zero} {Ω₀' : Mbar zerobar}
    (hΩ : e (DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) ⟨(zero, zerobar), h⟩
      (Ω₀ ⊗ₜ[ℂ] Ω₀')) = Ω) :
    vacuumModule Ω₀ = ⊤ ∧ vacuumModule Ω₀' = ⊤ := by
  obtain ⟨h', Ω₁, Ω₁', hΩ₁, hΩ₁top, hΩ₁'top⟩ := hd.vacuum
  have := hd.irreducible _ h
  have := hd.irreducible_bar _ h
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have h1 : Ω₀ ⊗ₜ[ℂ] Ω₀' = Ω₁ ⊗ₜ[ℂ] Ω₁' := by
    have h2 := e.injective (hΩ.trans hΩ₁.symm)
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h2
    exact DirectSum.of_injective (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ h2
  have hΩ₁ne := ne_zero_of_vacuumModule_eq_top hΩ₁top
  have hΩ₁'ne := ne_zero_of_vacuumModule_eq_top hΩ₁'top
  constructor
  · obtain ⟨φ, hφ⟩ := exists_dual_eq_one hΩ₁'ne
    have h3 : φ Ω₀' • Ω₀ = Ω₁ := by
      simpa [contractRight_tmul, hφ] using congrArg (contractRight φ) h1
    have hc : φ Ω₀' ≠ 0 := fun h0 => hΩ₁ne (by rw [← h3, h0, zero_smul])
    rw [← vacuumModule_smul hc, h3, hΩ₁top]
  · obtain ⟨φ, hφ⟩ := exists_dual_eq_one hΩ₁ne
    have h3 : φ Ω₀ • Ω₀' = Ω₁' := by
      simpa [contractLeft_tmul, hφ] using congrArg (contractLeft φ) h1
    have hc : φ Ω₀ ≠ 0 := fun h0 => hΩ₁'ne (by rw [← h3, h0, zero_smul])
    rw [← vacuumModule_smul hc, h3, hΩ₁'top]

/-- The central elements of the two copies act on the state space by numbers, the central
charges of the theory. -/
theorem IsHighestWeightDecomposition.exists_lie_C
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) :
    ∃ c cbar : ℂ, ∀ v : H, ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = c • v ∧
      ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = cbar • v := by
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  refine ⟨c, cbar, fun v => ?_⟩
  have h1 : (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (C, 0)) ∘ₗ e.toLinearMap =
      (c • LinearMap.id) ∘ₗ e.toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun s => TensorProduct.ext' fun m n => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hd.lie_left, (hc s.1 s.2).1 m, ← TensorProduct.smul_tmul', map_smul, map_smul]
  have h2 : (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, C)) ∘ₗ e.toLinearMap =
      (cbar • LinearMap.id) ∘ₗ e.toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun s => TensorProduct.ext' fun m n => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hd.lie_right, (hc s.1 s.2).2 n, TensorProduct.tmul_smul, map_smul, map_smul]
  obtain ⟨x, rfl⟩ := e.surjective v
  exact ⟨LinearMap.congr_fun h1 x, LinearMap.congr_fun h2 x⟩

/-- The central charges of a decomposition are determined by it. -/
theorem IsHighestWeightDecomposition.centralCharge_unique
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) {c cbar c' cbar' : ℂ}
    (h : ∀ s ∈ S, HasCentralCharge (M s.1) c ∧ HasCentralCharge (Mbar s.2) cbar)
    (h' : ∀ s ∈ S, HasCentralCharge (M s.1) c' ∧ HasCentralCharge (Mbar s.2) cbar') :
    c = c' ∧ cbar = cbar' := by
  have := hd.irreducible _ hd.mem
  have := hd.irreducible_bar _ hd.mem
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  obtain ⟨v, hv⟩ := exists_ne (0 : M zero)
  obtain ⟨v', hv'⟩ := exists_ne (0 : Mbar zerobar)
  exact ⟨smul_left_injective ℂ hv (((h _ hd.mem).1 v).symm.trans ((h' _ hd.mem).1 v)),
    smul_left_injective ℂ hv' (((h _ hd.mem).2 v').symm.trans ((h' _ hd.mem).2 v'))⟩

/-- The vacuum is the tensor product of highest weight vectors of weight zero: however it is
written as a tensor product of a vector of `[φ_0]` and a vector of `[φ̄_0]`, the two factors are
highest weight vectors and the weights `h_0` and `h̄_0` of the basic representations vanish. -/
theorem IsHighestWeightDecomposition.isHighestWeightVector_zero
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) (h : (zero, zerobar) ∈ S)
    {Ω₀ : M zero} {Ω₀' : Mbar zerobar}
    (hΩ : e (DirectSum.lof ℂ S (fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) ⟨(zero, zerobar), h⟩
      (Ω₀ ⊗ₜ[ℂ] Ω₀')) = Ω) :
    IsHighestWeightVector Ω₀ 0 ∧ IsHighestWeightVector Ω₀' 0 := by
  obtain ⟨hΩ₀, hΩ₀'⟩ := hd.vacuumModule_eq_top h hΩ
  have := hd.irreducible _ h
  have := hd.irreducible_bar _ h
  have : Nontrivial (M zero) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have : Nontrivial (Mbar zerobar) := LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  have hne := ne_zero_of_vacuumModule_eq_top hΩ₀
  have hne' := ne_zero_of_vacuumModule_eq_top hΩ₀'
  subst hΩ
  refine ⟨isHighestWeightVector_zero_of_lie_L hne fun n hn => ?_,
    isHighestWeightVector_zero_of_lie_L hne' fun n hn => ?_⟩
  · have h1 := (hd.lie_vacuum n (by omega)).1
    rw [hd.lie_left, LinearEquiv.map_eq_zero_iff, DirectSum.lof_eq_of] at h1
    exact tmul_left_injective hne' ((DirectSum.of_injective
      (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ (h1.trans (map_zero _).symm)).trans
      (TensorProduct.zero_tmul _ _).symm)
  · have h1 := (hd.lie_vacuum n (by omega)).2
    rw [hd.lie_right, LinearEquiv.map_eq_zero_iff, DirectSum.lof_eq_of] at h1
    exact tmul_right_injective hne ((DirectSum.of_injective
      (β := fun s : S => M s.1.1 ⊗[ℂ] Mbar s.1.2) _ (h1.trans (map_zero _).symm)).trans
      (TensorProduct.tmul_zero _ _).symm)

/-- The vacuum is determined by the decomposition up to a scalar. -/
theorem IsHighestWeightDecomposition.vacuum_unique {Ω' : H}
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar)
    (hd' : IsHighestWeightDecomposition S M Mbar e Ω' zero zerobar) : ∃ a : ℂ, Ω' = a • Ω := by
  obtain ⟨h, Ω₀, Ω₀', hΩ, -, -⟩ := hd.vacuum
  obtain ⟨h', Ω₁, Ω₁', hΩ₁, -, -⟩ := hd'.vacuum
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  have := hd.irreducible _ h
  have := hd.irreducible_bar _ h
  obtain ⟨hv, hv'⟩ := hd.isHighestWeightVector_zero h hΩ
  obtain ⟨hw, hw'⟩ := hd'.isHighestWeightVector_zero h hΩ₁
  obtain ⟨a, rfl⟩ := hv.eq_smul_of_isIrreducible hw (hc _ h).1
  obtain ⟨b, rfl⟩ := hv'.eq_smul_of_isIrreducible hw' (hc _ h).2
  refine ⟨a * b, ?_⟩
  rw [← hΩ₁, ← hΩ, TensorProduct.smul_tmul_smul, map_smul, map_smul]

/-- A holomorphic representation of the sum other than the basic one is the span of the states
`L_{-n₁} ⋯ L_{-n_k} |h_α⟩`. -/
theorem IsHighestWeightDecomposition.exists_vacuumModule_eq_top
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) {s : A × Abar} (hs : s ∈ S)
    (hs0 : s.1 ≠ zero) :
    ∃ (w : ℂ) (v : M s.1), IsHighestWeightVector v w ∧ vacuumModule v = ⊤ := by
  obtain ⟨w, v, hv, -⟩ := hd.highestWeight s hs hs0
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  have := hd.irreducible s hs
  exact ⟨w, v, hv, hv.vacuumModule_eq_top (hc s hs).1⟩

/-- The weight `h_α` is determined by the representation `[φ_α]`: all its highest weight
vectors have the same weight. -/
theorem IsHighestWeightDecomposition.weight_unique
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) {s : A × Abar} (hs : s ∈ S)
    {v v' : M s.1} {w w' : ℂ}
    (hv : IsHighestWeightVector v w) (hv' : IsHighestWeightVector v' w') : w = w' := by
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  have := hd.irreducible s hs
  exact hv.weight_eq_of_isIrreducible hv' (hc s hs).1

/-- The weight `h̄_ᾱ` is determined by the representation `[φ̄_ᾱ]`. -/
theorem IsHighestWeightDecomposition.weight_unique_bar
    (hd : IsHighestWeightDecomposition S M Mbar e Ω zero zerobar) {s : A × Abar} (hs : s ∈ S)
    {v v' : Mbar s.2} {w w' : ℂ}
    (hv : IsHighestWeightVector v w) (hv' : IsHighestWeightVector v' w') : w = w' := by
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  have := hd.irreducible_bar s hs
  exact hv.weight_eq_of_isIrreducible hv' (hc s hs).2

end General

section Examples

variable {A Abar : Type*} [DecidableEq A] [DecidableEq Abar]
  (S : Set (A × Abar)) (M : A → Type*) (Mbar : Abar → Type*)
  [∀ α, AddCommGroup (M α)] [∀ α, Module ℂ (M α)] [∀ α, LieRingModule VirasoroAlgebra (M α)]
  [∀ α, LieModule ℂ VirasoroAlgebra (M α)]
  [∀ α, AddCommGroup (Mbar α)] [∀ α, Module ℂ (Mbar α)]
  [∀ α, LieRingModule VirasoroAlgebra (Mbar α)] [∀ α, LieModule ℂ VirasoroAlgebra (Mbar α)]

/-- Irreducible modules with central charges `c` and `c̄`, of which the basic ones have highest
weight vectors `Ω₀`, `Ω̄₀` of weight zero and the other ones have highest weight vectors, make
up a decomposition of the direct sum of their outer tensor products, with the vacuum
`Ω₀ ⊗ Ω̄₀`: the modes `L_{-1}` and `L̄_{-1}` annihilate this vacuum, the descendants of `Ω₀` and
`Ω̄₀` span the basic representations and the highest weight vectors generate the other ones. -/
theorem isHighestWeightDecomposition_outerSumEquiv {zero : A} {zerobar : Abar}
    (h : (zero, zerobar) ∈ S)
    (hM : ∀ s ∈ S, LieModule.IsIrreducible ℂ VirasoroAlgebra (M s.1))
    (hMbar : ∀ s ∈ S, LieModule.IsIrreducible ℂ VirasoroAlgebra (Mbar s.2))
    {c cbar : ℂ} (hc : ∀ s ∈ S, HasCentralCharge (M s.1) c ∧ HasCentralCharge (Mbar s.2) cbar)
    {Ω₀ : M zero} {Ω₀' : Mbar zerobar} (hΩ₀ : IsHighestWeightVector Ω₀ 0)
    (hΩ₀' : IsHighestWeightVector Ω₀' 0)
    (hw : ∀ s ∈ S, s.1 ≠ zero → ∃ (w : ℂ) (v : M s.1), IsHighestWeightVector v w)
    (hw' : ∀ s ∈ S, s.2 ≠ zerobar → ∃ (w : ℂ) (v : Mbar s.2), IsHighestWeightVector v w) :
    IsHighestWeightDecomposition S M Mbar
      (outerSumEquiv (fun s : S => M s.1.1) (fun s : S => Mbar s.1.2))
      (DirectSum.lof ℂ S (fun s : S => OuterTensor (M s.1.1) (Mbar s.1.2)) ⟨(zero, zerobar), h⟩
        (OuterTensor.tmul Ω₀ Ω₀')) zero zerobar := by
  have := hM _ h
  have := hMbar _ h
  refine ⟨hM, hMbar, ⟨c, cbar, hc⟩, lie_left_outerSumEquiv _ _, lie_right_outerSumEquiv _ _,
    fun n hn => ⟨?_, ?_⟩, ⟨h, Ω₀, Ω₀', rfl, hΩ₀.vacuumModule_eq_top (hc _ h).1,
      hΩ₀'.vacuumModule_eq_top (hc _ h).2⟩, fun s hs hs0 => ?_, fun s hs hs0 => ?_⟩
  · have h1 := lie_left_outerSumEquiv (fun s : S => M s.1.1) (fun s : S => Mbar s.1.2)
      ⟨(zero, zerobar), h⟩ (L n) Ω₀ Ω₀'
    rw [hΩ₀.lie_L_eq_zero (hc _ h).1 hn, TensorProduct.zero_tmul, map_zero, map_zero] at h1
    exact h1
  · have h1 := lie_right_outerSumEquiv (fun s : S => M s.1.1) (fun s : S => Mbar s.1.2)
      ⟨(zero, zerobar), h⟩ (L n) Ω₀ Ω₀'
    rw [hΩ₀'.lie_L_eq_zero (hc _ h).2 hn, TensorProduct.tmul_zero, map_zero, map_zero] at h1
    exact h1
  · obtain ⟨w, v, hv⟩ := hw s hs hs0
    have := hM s hs
    exact ⟨w, v, hv, lieSpan_singleton_eq_top hv.1⟩
  · obtain ⟨w, v, hv⟩ := hw' s hs hs0
    have := hMbar s hs
    exact ⟨w, v, hv, lieSpan_singleton_eq_top hv.1⟩

end Examples

section Trivial

/-- A sum of copies of the trivial representation `ℂ ⊗ ℂ`, with the vacuum `1 ⊗ 1` of one of
them, is a decomposition: every nonzero vector of the trivial representation is a highest weight
vector of weight `0`.  For `S = {(0, 0)}` this is the trivial theory, whose state space is
spanned by the vacuum. -/
theorem isHighestWeightDecomposition_trivial (S : Set (ℕ × ℕ)) (h : (0, 0) ∈ S) :
    IsHighestWeightDecomposition S (fun _ => TrivialModule) (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : S => TrivialModule) (fun _ : S => TrivialModule))
      (DirectSum.lof ℂ S (fun _ : S => OuterTensor TrivialModule TrivialModule) ⟨(0, 0), h⟩
        (OuterTensor.tmul TrivialModule.one TrivialModule.one)) 0 0 :=
  isHighestWeightDecomposition_outerSumEquiv S (fun _ => TrivialModule) (fun _ => TrivialModule) h
    (fun _ _ => TrivialModule.isIrreducible) (fun _ _ => TrivialModule.isIrreducible)
    (fun _ _ => ⟨ZeroAction.hasCentralCharge ℂ, ZeroAction.hasCentralCharge ℂ⟩)
    (ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩)
    (ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩)
    (fun _ _ _ => ⟨0, TrivialModule.one,
      ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩⟩)
    (fun _ _ _ => ⟨0, TrivialModule.one,
      ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩⟩)

/-- In the trivial theory the zero vector is not a vacuum. -/
theorem not_isHighestWeightDecomposition_trivial_zero :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => TrivialModule) (fun _ => TrivialModule))
      0 0 0 :=
  not_isHighestWeightDecomposition_zero

/-- The zero module is not a basic holomorphic representation: it is not irreducible, although
it is spanned by the descendants of its zero vector. -/
theorem not_isHighestWeightDecomposition_punit_left :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => ZeroAction PUnit.{1})
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => ZeroAction PUnit.{1})
        (fun _ => TrivialModule)) 0 0 0 := by
  intro hd
  have := hd.irreducible (0, 0) rfl
  have h : Nontrivial (ZeroAction PUnit.{1}) :=
    LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  obtain ⟨x, y, hxy⟩ := h
  exact hxy (Subsingleton.elim x y)

/-- The zero module is not a basic antiholomorphic representation: it is not irreducible. -/
theorem not_isHighestWeightDecomposition_punit_right :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
      (fun _ => ZeroAction PUnit.{1})
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => TrivialModule)
        (fun _ => ZeroAction PUnit.{1})) 0 0 0 := by
  intro hd
  have := hd.irreducible_bar (0, 0) rfl
  have h : Nontrivial (ZeroAction PUnit.{1}) :=
    LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _
  obtain ⟨x, y, hxy⟩ := h
  exact hxy (Subsingleton.elim x y)

/-- The labels of the basic representations have to occur in the sum: the trivial theory is not
decomposed with the basic holomorphic label `1`. -/
theorem not_isHighestWeightDecomposition_trivial_one
    (Ω : ⨁ _ : ({(0, 0)} : Set (ℕ × ℕ)), OuterTensor TrivialModule TrivialModule) :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => TrivialModule) (fun _ => TrivialModule))
      Ω 1 0 :=
  fun hd => absurd (congrArg Prod.fst (Set.mem_singleton_iff.mp hd.mem)) one_ne_zero

/-- In a sum of two copies of the trivial representation the sum of the two vacua is not a
vacuum: it is not a vector of one summand. -/
theorem not_isHighestWeightDecomposition_trivial_add :
    ¬ IsHighestWeightDecomposition ({(0, 0), (1, 1)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0), (1, 1)} : Set (ℕ × ℕ)) => TrivialModule)
        (fun _ => TrivialModule))
      (DirectSum.lof ℂ _ (fun _ => OuterTensor TrivialModule TrivialModule)
          ⟨(0, 0), Set.mem_insert _ _⟩ (OuterTensor.tmul TrivialModule.one TrivialModule.one) +
        DirectSum.lof ℂ _ (fun _ => OuterTensor TrivialModule TrivialModule)
          ⟨(1, 1), Set.mem_insert_of_mem _ rfl⟩
          (OuterTensor.tmul TrivialModule.one TrivialModule.one)) 0 0 := by
  intro hd
  have h := hd.symm_vacuum_apply ⟨(1, 1), Set.mem_insert_of_mem _ rfl⟩
    (fun h' => one_ne_zero (congrArg Prod.fst h'))
  have h1 : (DirectSum.lof ℂ ({(0, 0), (1, 1)} : Set (ℕ × ℕ))
      (fun _ => OuterTensor TrivialModule TrivialModule) ⟨(1, 1), Set.mem_insert_of_mem _ rfl⟩
      (OuterTensor.tmul TrivialModule.one TrivialModule.one)) ⟨(1, 1), Set.mem_insert_of_mem _ rfl⟩
      = OuterTensor.tmul TrivialModule.one TrivialModule.one := DirectSum.lof_apply ℂ _ _
  have h0 : (DirectSum.lof ℂ ({(0, 0), (1, 1)} : Set (ℕ × ℕ))
      (fun _ => OuterTensor TrivialModule TrivialModule) ⟨(0, 0), Set.mem_insert _ _⟩
      (OuterTensor.tmul TrivialModule.one TrivialModule.one)) ⟨(1, 1), Set.mem_insert_of_mem _ rfl⟩
      = 0 := by
    rw [DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ fun h' => one_ne_zero (congrArg (fun s => s.1.1) h')
  have h2 : OuterTensor.tmul TrivialModule.one TrivialModule.one = 0 := by
    have h3 := h
    change (_ + _ : ⨁ _ : ({(0, 0), (1, 1)} : Set (ℕ × ℕ)),
      OuterTensor TrivialModule TrivialModule) _ = 0 at h3
    rw [DirectSum.add_apply, h0, h1, zero_add] at h3
    exact h3
  exact tmul_ne_zero TrivialModule.one_ne_zero TrivialModule.one_ne_zero h2

end Trivial

section HalfLaurent

/-- The sum `ℂ ⊗ ℂ ⊕ F ⊗ ℂ`, where `F` is the module of the functions `z ^ (k + 1 / 2)` with
`L_n = -z ^ (n + 1) d/dz`, is not a highest weight decomposition, whatever the vacuum: the
irreducible representation `F` has no highest weight vector, although it is generated by
eigenvectors of `L_0`. -/
theorem not_isHighestWeightDecomposition_sector
    (Ω : ⨁ s : ({(false, 0), (true, 0)} : Set (Bool × ℕ)),
      OuterTensor (HalfLaurent.sector s.1.1) TrivialModule) :
    ¬ IsHighestWeightDecomposition ({(false, 0), (true, 0)} : Set (Bool × ℕ))
      HalfLaurent.sector (fun _ => TrivialModule)
      (outerSumEquiv
        (fun s : ({(false, 0), (true, 0)} : Set (Bool × ℕ)) => HalfLaurent.sector s.1.1)
        (fun _ => TrivialModule)) Ω false 0 := by
  intro hd
  obtain ⟨w, v, hv, -⟩ := hd.highestWeight (true, 0) (Set.mem_insert_of_mem _ rfl)
    (fun h => Bool.noConfusion h)
  exact HalfLaurent.not_isHighestWeightVector v w hv

/-- The same for the antiholomorphic representations: the sum `ℂ ⊗ ℂ ⊕ ℂ ⊗ F` is not a highest
weight decomposition. -/
theorem not_isHighestWeightDecomposition_sector_bar
    (Ω : ⨁ s : ({(0, false), (0, true)} : Set (ℕ × Bool)),
      OuterTensor TrivialModule (HalfLaurent.sector s.1.2)) :
    ¬ IsHighestWeightDecomposition ({(0, false), (0, true)} : Set (ℕ × Bool))
      (fun _ => TrivialModule) HalfLaurent.sector
      (outerSumEquiv (fun _ => TrivialModule)
        (fun s : ({(0, false), (0, true)} : Set (ℕ × Bool)) => HalfLaurent.sector s.1.2))
      Ω 0 false := by
  intro hd
  obtain ⟨w, v, hv, -⟩ := hd.highestWeight_bar (0, true) (Set.mem_insert_of_mem _ rfl)
    (fun h => Bool.noConfusion h)
  exact HalfLaurent.not_isHighestWeightVector v w hv

/-- The module `F` of the functions `z ^ (k + 1 / 2)` is not a basic representation: `F ⊗ ℂ` is
not a highest weight decomposition with basic representations `F` and `ℂ`, whatever the vacuum.
Every nonzero vector generates `F` as a module, but the descendants of a vector under the
lowering modes do not span it. -/
theorem not_isHighestWeightDecomposition_halfLaurent
    (Ω : ⨁ _ : ({(0, 0)} : Set (ℕ × ℕ)), OuterTensor HalfLaurent TrivialModule) :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => HalfLaurent)
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => HalfLaurent) (fun _ => TrivialModule))
      Ω 0 0 := by
  intro hd
  obtain ⟨-, Ω₀, -, -, hΩ₀, -⟩ := hd.vacuum
  exact HalfLaurent.vacuumModule_ne_top Ω₀ hΩ₀

end HalfLaurent

section FockQuotient

/-- A decomposition with representations of infinite dimension.  For a momentum `μ` let `F μ`
be the irreducible quotient of the module that the vacuum generates in the Fock space of one
free boson: it has central charge `1` and a highest weight vector of weight `μ ^ 2 / 2`.  For
every set `S` of pairs of momenta that contains `(0, 0)` the sum of the `F μ ⊗ F μ̄` is a highest
weight decomposition with the vacuum `|0⟩ ⊗ |0⟩`. -/
theorem isHighestWeightDecomposition_fockQuotient (S : Set (ℂ × ℂ)) (h : (0, 0) ∈ S) :
    IsHighestWeightDecomposition S FockQuotient FockQuotient
      (outerSumEquiv (fun s : S => FockQuotient s.1.1) (fun s : S => FockQuotient s.1.2))
      (DirectSum.lof ℂ S (fun s : S => OuterTensor (FockQuotient s.1.1) (FockQuotient s.1.2))
        ⟨(0, 0), h⟩ (OuterTensor.tmul (FockQuotient.vacuum 0) (FockQuotient.vacuum 0))) 0 0 :=
  isHighestWeightDecomposition_outerSumEquiv S FockQuotient FockQuotient h
    (fun _ _ => FockQuotient.isIrreducible _) (fun _ _ => FockQuotient.isIrreducible _)
    (fun _ _ => ⟨FockQuotient.hasCentralCharge _, FockQuotient.hasCentralCharge _⟩)
    FockQuotient.isHighestWeightVector_vacuum_zero FockQuotient.isHighestWeightVector_vacuum_zero
    (fun _ _ _ => ⟨_, FockQuotient.vacuum _, FockQuotient.isHighestWeightVector_vacuum _⟩)
    (fun _ _ _ => ⟨_, FockQuotient.vacuum _, FockQuotient.isHighestWeightVector_vacuum _⟩)

/-- In a decomposition into the representations `F μ ⊗ F μ̄` the weights are
`h_μ = μ ^ 2 / 2`: every highest weight vector of `F μ` has this weight. -/
theorem IsHighestWeightDecomposition.weight_fockQuotient {H : Type*} [AddCommGroup H]
    [Module ℂ H] [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] {S : Set (ℂ × ℂ)}
    {e : (⨁ s : S, FockQuotient s.1.1 ⊗[ℂ] FockQuotient s.1.2) ≃ₗ[ℂ] H} {Ω : H} {zero zerobar : ℂ}
    (hd : IsHighestWeightDecomposition S FockQuotient FockQuotient e Ω zero zerobar)
    {s : ℂ × ℂ} (hs : s ∈ S) {v : FockQuotient s.1} {w : ℂ} (hv : IsHighestWeightVector v w) :
    w = s.1 ^ 2 / 2 :=
  hd.weight_unique hs hv (FockQuotient.isHighestWeightVector_vacuum s.1)

/-- The basic representations of a decomposition into the representations `F μ ⊗ F μ̄` are
those of momentum zero: the weights `μ ^ 2 / 2` of the basic ones vanish. -/
theorem IsHighestWeightDecomposition.eq_zero_fockQuotient {H : Type*} [AddCommGroup H]
    [Module ℂ H] [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] {S : Set (ℂ × ℂ)}
    {e : (⨁ s : S, FockQuotient s.1.1 ⊗[ℂ] FockQuotient s.1.2) ≃ₗ[ℂ] H} {Ω : H} {zero zerobar : ℂ}
    (hd : IsHighestWeightDecomposition S FockQuotient FockQuotient e Ω zero zerobar) :
    zero = 0 ∧ zerobar = 0 := by
  obtain ⟨h, Ω₀, Ω₀', hΩ, -, -⟩ := hd.vacuum
  obtain ⟨hv, hv'⟩ := hd.isHighestWeightVector_zero h hΩ
  have h1 := FockQuotient.weight_eq zero hv
  have h2 := FockQuotient.weight_eq zerobar hv'
  constructor
  · exact (pow_eq_zero_iff two_ne_zero).1 (by linear_combination -2 * h1)
  · exact (pow_eq_zero_iff two_ne_zero).1 (by linear_combination -2 * h2)

/-- The state `|1⟩ ⊗ |0⟩` is not a vacuum of `F 1 ⊗ F 0`, although its factors span `F 1` and
`F 0` by their descendants: `L_0` does not annihilate it. -/
theorem not_isHighestWeightDecomposition_fockQuotient_one :
    ¬ IsHighestWeightDecomposition ({(1, 0)} : Set (ℂ × ℂ)) FockQuotient FockQuotient
      (outerSumEquiv (fun s : ({(1, 0)} : Set (ℂ × ℂ)) => FockQuotient s.1.1)
        (fun s : ({(1, 0)} : Set (ℂ × ℂ)) => FockQuotient s.1.2))
      (DirectSum.lof ℂ ({(1, 0)} : Set (ℂ × ℂ))
        (fun s : ({(1, 0)} : Set (ℂ × ℂ)) => OuterTensor (FockQuotient s.1.1) (FockQuotient s.1.2))
        ⟨(1, 0), rfl⟩ (OuterTensor.tmul (FockQuotient.vacuum 1) (FockQuotient.vacuum 0)))
      1 0 :=
  fun hd => one_ne_zero hd.eq_zero_fockQuotient.1

/-- The state `|0⟩ ⊗ |1⟩` is not a vacuum of `F 0 ⊗ F 1`: `L̄_0` does not annihilate it. -/
theorem not_isHighestWeightDecomposition_fockQuotient_one_bar :
    ¬ IsHighestWeightDecomposition ({(0, 1)} : Set (ℂ × ℂ)) FockQuotient FockQuotient
      (outerSumEquiv (fun s : ({(0, 1)} : Set (ℂ × ℂ)) => FockQuotient s.1.1)
        (fun s : ({(0, 1)} : Set (ℂ × ℂ)) => FockQuotient s.1.2))
      (DirectSum.lof ℂ ({(0, 1)} : Set (ℂ × ℂ))
        (fun s : ({(0, 1)} : Set (ℂ × ℂ)) => OuterTensor (FockQuotient s.1.1) (FockQuotient s.1.2))
        ⟨(0, 1), rfl⟩ (OuterTensor.tmul (FockQuotient.vacuum 0) (FockQuotient.vacuum 1)))
      0 1 :=
  fun hd => one_ne_zero hd.eq_zero_fockQuotient.2

/-- The state `L_{-2} |0⟩ ⊗ |0⟩` is not a vacuum of `F 0 ⊗ F 0`: the descendants of `L_{-2} |0⟩`
under the lowering modes do not give back `|0⟩`. -/
theorem not_isHighestWeightDecomposition_fockQuotient_descendant :
    ¬ IsHighestWeightDecomposition ({(0, 0)} : Set (ℂ × ℂ)) FockQuotient FockQuotient
      (outerSumEquiv (fun s : ({(0, 0)} : Set (ℂ × ℂ)) => FockQuotient s.1.1)
        (fun s : ({(0, 0)} : Set (ℂ × ℂ)) => FockQuotient s.1.2))
      (DirectSum.lof ℂ ({(0, 0)} : Set (ℂ × ℂ))
        (fun s : ({(0, 0)} : Set (ℂ × ℂ)) => OuterTensor (FockQuotient s.1.1) (FockQuotient s.1.2))
        ⟨(0, 0), rfl⟩ (OuterTensor.tmul ⁅L (-2), FockQuotient.vacuum 0⁆ (FockQuotient.vacuum 0)))
      0 0 :=
  fun hd => FockQuotient.vacuumModule_lie_L_neg_two_vacuum_ne_top 0
    (hd.vacuumModule_eq_top rfl rfl).1

/-- A chiral theory, of central charges `c = 1` and `c̄ = 0`: the vacuum representation `F 0`
tensored with the trivial antiholomorphic representation. -/
theorem isHighestWeightDecomposition_chiral :
    IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => FockQuotient 0)
      (fun _ => TrivialModule)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => FockQuotient 0) (fun _ => TrivialModule))
      (DirectSum.lof ℂ ({(0, 0)} : Set (ℕ × ℕ))
        (fun _ => OuterTensor (FockQuotient 0) TrivialModule) ⟨(0, 0), rfl⟩
        (OuterTensor.tmul (FockQuotient.vacuum 0) TrivialModule.one)) 0 0 :=
  isHighestWeightDecomposition_outerSumEquiv ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => FockQuotient 0)
    (fun _ => TrivialModule) (zero := 0) (zerobar := 0) rfl
    (fun _ _ => FockQuotient.isIrreducible 0) (fun _ _ => TrivialModule.isIrreducible)
    (fun _ _ => ⟨FockQuotient.hasCentralCharge 0, ZeroAction.hasCentralCharge ℂ⟩)
    FockQuotient.isHighestWeightVector_vacuum_zero
    (ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩)
    (fun _ hs h0 => absurd (congrArg Prod.fst (Set.mem_singleton_iff.mp hs)) h0)
    (fun _ hs h0 => absurd (congrArg Prod.snd (Set.mem_singleton_iff.mp hs)) h0)

/-- An antichiral theory, of central charges `c = 0` and `c̄ = 1`: the trivial holomorphic
representation tensored with the vacuum representation `F 0`. -/
theorem isHighestWeightDecomposition_antichiral :
    IsHighestWeightDecomposition ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
      (fun _ => FockQuotient 0)
      (outerSumEquiv (fun _ : ({(0, 0)} : Set (ℕ × ℕ)) => TrivialModule) (fun _ => FockQuotient 0))
      (DirectSum.lof ℂ ({(0, 0)} : Set (ℕ × ℕ))
        (fun _ => OuterTensor TrivialModule (FockQuotient 0)) ⟨(0, 0), rfl⟩
        (OuterTensor.tmul TrivialModule.one (FockQuotient.vacuum 0))) 0 0 :=
  isHighestWeightDecomposition_outerSumEquiv ({(0, 0)} : Set (ℕ × ℕ)) (fun _ => TrivialModule)
    (fun _ => FockQuotient 0) (zero := 0) (zerobar := 0) rfl
    (fun _ _ => TrivialModule.isIrreducible) (fun _ _ => FockQuotient.isIrreducible 0)
    (fun _ _ => ⟨ZeroAction.hasCentralCharge ℂ, FockQuotient.hasCentralCharge 0⟩)
    (ZeroAction.isHighestWeightVector_iff.mpr ⟨TrivialModule.one_ne_zero, rfl⟩)
    FockQuotient.isHighestWeightVector_vacuum_zero
    (fun _ hs h0 => absurd (congrArg Prod.fst (Set.mem_singleton_iff.mp hs)) h0)
    (fun _ hs h0 => absurd (congrArg Prod.snd (Set.mem_singleton_iff.mp hs)) h0)

/-- The central charge is common to the holomorphic representations: the trivial representation,
of central charge `0`, and `F μ`, of central charge `1`, do not occur together in a
decomposition, whatever the vacuum. -/
theorem not_isHighestWeightDecomposition_mixed (μ : ℂ)
    (Ω : ⨁ s : ({(false, 0), (true, 0)} : Set (Bool × ℕ)),
      OuterTensor (FockQuotient.mixed μ s.1.1) TrivialModule) :
    ¬ IsHighestWeightDecomposition ({(false, 0), (true, 0)} : Set (Bool × ℕ))
      (FockQuotient.mixed μ) (fun _ => TrivialModule)
      (outerSumEquiv
        (fun s : ({(false, 0), (true, 0)} : Set (Bool × ℕ)) => FockQuotient.mixed μ s.1.1)
        (fun _ => TrivialModule)) Ω false 0 := by
  intro hd
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  exact FockQuotient.not_hasCentralCharge_mixed μ c
    ⟨(hc (false, 0) (Set.mem_insert _ _)).1, (hc (true, 0) (Set.mem_insert_of_mem _ rfl)).1⟩

/-- The central charge is common to the antiholomorphic representations as well. -/
theorem not_isHighestWeightDecomposition_mixed_bar (μ : ℂ)
    (Ω : ⨁ s : ({(0, false), (0, true)} : Set (ℕ × Bool)),
      OuterTensor TrivialModule (FockQuotient.mixed μ s.1.2)) :
    ¬ IsHighestWeightDecomposition ({(0, false), (0, true)} : Set (ℕ × Bool))
      (fun _ => TrivialModule) (FockQuotient.mixed μ)
      (outerSumEquiv (fun _ => TrivialModule)
        (fun s : ({(0, false), (0, true)} : Set (ℕ × Bool)) => FockQuotient.mixed μ s.1.2))
      Ω 0 false := by
  intro hd
  obtain ⟨c, cbar, hc⟩ := hd.centralCharge
  exact FockQuotient.not_hasCentralCharge_mixed μ cbar
    ⟨(hc (0, false) (Set.mem_insert _ _)).2, (hc (0, true) (Set.mem_insert_of_mem _ rfl)).2⟩

end FockQuotient

end VirasoroAlgebra
