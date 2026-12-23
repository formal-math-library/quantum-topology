import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.GroupTheory.Perm.Sign

/-!
# The volume form of `M ⊕ M^∨`

The alternation of `(φ₁, …, φᵣ, m₁, …, mᵣ) ↦ ∏ φᵢ(mᵢ)` is an alternating form of degree `2r` on
`M × Dual R M`, natural in everything, whose value on a basis and its dual basis is `r!`. Where
`r!` is invertible it trivialises the determinant of `E ⊕ E^∨` of a vector bundle of rank `r`.
-/

open Function

namespace ClassicalLanglands.SquareRoot

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r : ℕ)

/-- The product of the pairings of the first `r` arguments with the last `r`. -/
def pairingProduct :
    MultilinearMap R (fun _ : Fin r ⊕ Fin r ↦ M × Module.Dual R M) R where
  toFun v := ∏ i, (v (Sum.inl i)).2 (v (Sum.inr i)).1
  map_update_add' v x a b := by
    classical
    obtain ⟨j, hj⟩ : ∃ j, x = Sum.inl j ∨ x = Sum.inr j := by rcases x with j | j <;> simp
    rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
      Fintype.prod_eq_mul_prod_compl j]
    have h : ∀ c, ∏ i ∈ {j}ᶜ, (update v x c (Sum.inl i)).2 (update v x c (Sum.inr i)).1 =
        ∏ i ∈ {j}ᶜ, (v (Sum.inl i)).2 (v (Sum.inr i)).1 := fun c ↦
      Finset.prod_congr rfl fun i hi ↦ by
        have : i ≠ j := by simpa using hi
        rw [update_of_ne (by rcases hj with rfl | rfl <;> simp [this]),
          update_of_ne (by rcases hj with rfl | rfl <;> simp [this])]
    rw [h, h, h]
    rcases hj with rfl | rfl <;> simp [add_mul]
  map_update_smul' v x c a := by
    classical
    obtain ⟨j, hj⟩ : ∃ j, x = Sum.inl j ∨ x = Sum.inr j := by rcases x with j | j <;> simp
    rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j]
    have h : ∀ c, ∏ i ∈ {j}ᶜ, (update v x c (Sum.inl i)).2 (update v x c (Sum.inr i)).1 =
        ∏ i ∈ {j}ᶜ, (v (Sum.inl i)).2 (v (Sum.inr i)).1 := fun c ↦
      Finset.prod_congr rfl fun i hi ↦ by
        have : i ≠ j := by simpa using hi
        rw [update_of_ne (by rcases hj with rfl | rfl <;> simp [this]),
          update_of_ne (by rcases hj with rfl | rfl <;> simp [this])]
    rw [h, h]
    rcases hj with rfl | rfl <;> simp [mul_assoc]

/-- The volume form of `M ⊕ M^∨` of degree `2r`. -/
def symplecticVolume : (M × Module.Dual R M) [⋀^Fin (r + r)]→ₗ[R] R :=
  (MultilinearMap.alternatization (pairingProduct R M r)).domDomCongr finSumFinEquiv

variable {R M r}

/-- The volume form is the signed sum of the products of pairings. -/
theorem symplecticVolume_apply (v : Fin (r + r) → M × Module.Dual R M) :
    symplecticVolume R M r v = ∑ σ : Equiv.Perm (Fin r ⊕ Fin r),
      Equiv.Perm.sign σ • ∏ i, (v (finSumFinEquiv (σ (Sum.inl i)))).2
        (v (finSumFinEquiv (σ (Sum.inr i)))).1 := by
  simp only [symplecticVolume, AlternatingMap.domDomCongr_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]
  rfl

/-- The volume form is natural in maps that respect the pairing, over a map of rings. -/
theorem map_symplecticVolume {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    (ρ : R →+* R') (F : M × Module.Dual R M → M' × Module.Dual R' M')
    (hF : ∀ x y, (F x).2 (F y).1 = ρ (x.2 y.1)) (v : Fin (r + r) → M × Module.Dual R M) :
    symplecticVolume R' M' r (F ∘ v) = ρ (symplecticVolume R M r v) := by
  simp only [symplecticVolume_apply, map_sum, comp_apply, hF, Units.smul_def, map_zsmul, map_prod]

/-- A basis and its dual basis, as `2r` vectors of `M × Dual R M`. -/
noncomputable def dualPairVectors (b : Module.Basis (Fin r) R M) :
    Fin (r + r) → M × Module.Dual R M :=
  Sum.elim (fun i ↦ (0, b.coord i)) (fun i ↦ (b i, 0)) ∘ finSumFinEquiv.symm

/-- On a basis and its dual basis the volume form is `r!`. -/
theorem symplecticVolume_dualPairVectors (b : Module.Basis (Fin r) R M) :
    symplecticVolume R M r (dualPairVectors b) = (r.factorial : R) := by
  classical
  rw [symplecticVolume_apply]
  simp only [dualPairVectors, comp_apply, Equiv.symm_apply_apply]
  let term := fun σ : Equiv.Perm (Fin r ⊕ Fin r) ↦ Equiv.Perm.sign σ • ∏ i,
    (Sum.elim (fun i ↦ ((0 : M), b.coord i)) (fun i ↦ (b i, 0)) (σ (Sum.inl i))).2
      (Sum.elim (fun i ↦ ((0 : M), b.coord i)) (fun i ↦ (b i, 0)) (σ (Sum.inr i))).1
  change ∑ σ, term σ = _
  have hinj : Injective fun τ : Equiv.Perm (Fin r) ↦ Equiv.sumCongr τ τ := fun τ τ' h ↦
    Equiv.ext fun i ↦ by simpa using Equiv.congr_fun h (Sum.inl i)
  have hzero : ∀ σ, σ ∉ Finset.univ.map ⟨_, hinj⟩ → term σ = 0 := by
    intro σ hσ
    by_contra hne
    have hterm : ∀ i, (Sum.elim (fun i ↦ ((0 : M), b.coord i)) (fun i ↦ (b i, 0))
        (σ (Sum.inl i))).2 (Sum.elim (fun i ↦ ((0 : M), b.coord i)) (fun i ↦ (b i, 0))
          (σ (Sum.inr i))).1 ≠ 0 := fun i hi ↦
      hne (by simp only [term]; rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, smul_zero])
    have hshape : ∀ i, ∃ a, σ (Sum.inl i) = Sum.inl a ∧ σ (Sum.inr i) = Sum.inr a := fun i ↦ by
      have h := hterm i
      rcases e₁ : σ (Sum.inl i) with a | a <;> rcases e₂ : σ (Sum.inr i) with c | c <;>
        rw [e₁, e₂] at h <;> simp [Module.Basis.coord_apply, Finsupp.single_apply] at h ⊢
      exact h.1
    choose a ha ha' using hshape
    have hainj : Injective a := fun i j hij ↦
      Sum.inl_injective (σ.injective (by rw [ha, ha, hij]))
    refine hσ (Finset.mem_map.2 ⟨Equiv.ofBijective a
      ⟨hainj, Finite.injective_iff_surjective.1 hainj⟩, Finset.mem_univ _, ?_⟩)
    refine Equiv.ext fun x ↦ ?_
    rcases x with i | i <;> simp [ha, ha'] <;> rfl
  rw [← Finset.sum_subset (Finset.subset_univ _) fun σ _ h ↦ hzero σ h, Finset.sum_map,
    Finset.sum_eq_card_nsmul (b := (1 : R))]
  · simp [Fintype.card_perm]
  · intro τ _
    simp [term, Equiv.Perm.sign_sumCongr]

/-- If `r!` is invertible and `M` is free of rank `r`, the volume form trivialises
`⋀^(2r) (M × M^∨)`. -/
theorem bijective_symplecticVolume (b : Module.Basis (Fin r) R M)
    (hr : IsUnit (r.factorial : R)) :
    Bijective (exteriorPower.alternatingMapLinearEquiv (symplecticVolume R M r)) := by
  classical
  set v₀ := dualPairVectors b
  let e : Module.Basis (Fin (r + r)) R (M × Module.Dual R M) :=
    ((b.dualBasis.prod b).map (LinearEquiv.prodComm R _ _)).reindex finSumFinEquiv
  have he : ⇑e = v₀ := funext fun x ↦ by
    rcases h : finSumFinEquiv.symm x with i | i <;> simp [e, v₀, dualPairVectors, h]
  have hv₀ : exteriorPower.alternatingMapLinearEquiv (symplecticVolume R M r)
      (exteriorPower.ιMulti R (r + r) v₀) = (r.factorial : R) := by
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, symplecticVolume_dualPairVectors]
  obtain ⟨u, hu⟩ := hr
  let inv : R →ₗ[R] ⋀[R]^(r + r) (M × Module.Dual R M) :=
    LinearMap.toSpanSingleton R _ ((↑u⁻¹ : R) • exteriorPower.ιMulti R (r + r) v₀)
  have hleft : inv ∘ₗ exteriorPower.alternatingMapLinearEquiv (symplecticVolume R M r) =
      LinearMap.id := by
    refine exteriorPower.linearMap_ext (e.ext_alternating fun σ hσ ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply]
    let π : Equiv.Perm (Fin (r + r)) :=
      Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.1 hσ⟩
    have hπ : (fun i ↦ e (σ i)) = v₀ ∘ π := by rw [← he]; rfl
    rw [hπ, AlternatingMap.map_perm, Units.smul_def, map_zsmul, map_zsmul, hv₀, ← hu]
    simp [inv, smul_smul]
  refine ⟨(LeftInverse.injective (g := inv) fun x ↦ LinearMap.congr_fun hleft x), fun c ↦
    ⟨inv c, ?_⟩⟩
  simp [inv, hv₀, ← hu]

end ClassicalLanglands.SquareRoot
