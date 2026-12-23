/-
Coordinates of the reduced space of an isotropic subspace.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Coordinates of a reduced space

Let two graded subspaces of coordinate vectors be orthogonal to each other.  The orthogonal of each
of them contains the other one, and the quotients are dual.  A homogeneous basis of one quotient and
the dual basis of the other are coordinates of the reduced space.

## Main results

* `FieldTheoryResults.BVBFV.exists_homogeneousBasis`: homogeneous bases of a flag of graded subspaces.
* `FieldTheoryResults.BVBFV.exists_reducedCoordinates`: the coordinates of the reduced space.
-/

open Module

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}

/-- A graded subspace is spanned by homogeneous vectors if its homogeneous vectors are spanned. -/
theorem span_eq_of_homogeneous {T : Submodule ℝ (ρ → ℝ)} {b : Set (ρ → ℝ)}
    (hT : ∀ v ∈ T, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ T)
    (hb : b ⊆ T ∩ {v | ∃ d, ∀ r, deg r ≠ d → v r = 0})
    (hs : (T : Set (ρ → ℝ)) ∩ {v | ∃ d, ∀ r, deg r ≠ d → v r = 0} ⊆ Submodule.span ℝ b) :
    Submodule.span ℝ b = T := by
  refine le_antisymm (Submodule.span_le.2 (hb.trans Set.inter_subset_left)) fun v hv => ?_
  have h : v = ∑ d ∈ Finset.univ.image deg, fun r => (Pi.single d 1 : ℕ → ℝ) (deg r) * v r := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun d _ => hs ⟨hT v hv _, d, fun r hr =>
    mul_eq_zero_of_left (Pi.single_eq_of_ne hr _) _⟩

/-- **Two graded subspaces, one inside the other, have homogeneous bases that are parts of one
homogeneous basis.** -/
theorem exists_homogeneousBasis {T Y : Submodule ℝ (ρ → ℝ)} (hTY : T ≤ Y)
    (hT : ∀ v ∈ T, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ T)
    (hY : ∀ v ∈ Y, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ Y) :
    ∃ (κ : Type) (b : Basis κ ℝ (ρ → ℝ)) (d : κ → ℕ) (s t : Set κ),
      (∀ i r, deg r ≠ d i → b i r = 0) ∧ s ⊆ t ∧ Submodule.span ℝ (b '' s) = T ∧
        Submodule.span ℝ (b '' t) = Y := by
  obtain ⟨b₁, hb₁, -, hs₁, hl₁⟩ := exists_linearIndepOn_id_extension (linearIndepOn_empty ℝ id)
    (Set.empty_subset ((T : Set (ρ → ℝ)) ∩ {v | ∃ d, ∀ r, deg r ≠ d → v r = 0}))
  obtain ⟨b₂, hb₂, h₁₂, hs₂, hl₂⟩ := exists_linearIndepOn_id_extension hl₁
    (hb₁.trans (Set.inter_subset_inter_left _ (SetLike.coe_subset_coe.2 hTY)))
  obtain ⟨b₃, hb₃, h₂₃, hs₃, hl₃⟩ := exists_linearIndepOn_id_extension hl₂
    (hb₂.trans (Set.inter_subset_inter_left _ (Set.subset_univ _)))
  have hli : LinearIndependent ℝ (Subtype.val : b₃ → ρ → ℝ) := hl₃
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : b₃ → ρ → ℝ)) := by
    rw [Subtype.range_coe]
    exact (span_eq_of_homogeneous (T := ⊤) (fun _ _ _ => Submodule.mem_top) hb₃ hs₃).ge
  have himage : ∀ b ⊆ b₃, Basis.mk hli htop '' (Subtype.val ⁻¹' b) = b := fun b hb => by
    rw [Basis.coe_mk, Subtype.image_preimage_coe, Set.inter_eq_right.2 hb]
  choose d hd using fun i : b₃ => (hb₃ i.2).2
  refine ⟨b₃, Basis.mk hli htop, d, Subtype.val ⁻¹' b₁, Subtype.val ⁻¹' b₂,
    fun i r hr => ?_, Set.preimage_mono h₁₂, ?_, ?_⟩
  · rw [Basis.mk_apply]
    exact hd i r hr
  · rw [himage b₁ (h₁₂.trans h₂₃), span_eq_of_homogeneous hT hb₁ hs₁]
  · rw [himage b₂ h₂₃, span_eq_of_homogeneous hY hb₂ hs₂]

/-- A graded subspace is spanned by finitely many homogeneous vectors. -/
theorem exists_homogeneousFamily {T : Submodule ℝ (ρ → ℝ)}
    (hT : ∀ v ∈ T, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ T) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (v : Fin k → ρ → ℝ), (∀ i r, deg r ≠ d i → v i r = 0) ∧
      Submodule.span ℝ (Set.range v) = T := by
  obtain ⟨κ, b, d, s, -, hb, -, hs, -⟩ := exists_homogeneousBasis le_rfl hT hT
  have := Module.Finite.finite_basis b
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨k, fun i => d (e.symm i), fun i => b (e.symm i), fun i => hb _, ?_⟩
  rw [← hs, show (fun i => b (e.symm i)) = (fun i : s => b i) ∘ e.symm from rfl,
    e.symm.surjective.range_comp, Set.image_eq_range]

/-- **Coordinates of the reduced space.**  If two graded subspaces are orthogonal to each other,
there are dual homogeneous families in their orthogonals that span these modulo the subspaces. -/
theorem exists_reducedCoordinates {T : Bool → Submodule ℝ (ρ → ℝ)}
    (hT : ∀ b, ∀ v ∈ T b, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ T b)
    (h : ∀ v ∈ T true, ∀ w ∈ T false, v ⬝ᵥ w = 0) :
    ∃ (k : ℕ) (deg' : Fin k → ℕ) (Q : Bool → Fin k → ρ → ℝ),
      (∀ b x r, deg r ≠ deg' x → Q b x r = 0) ∧
      (∀ x y, Q true x ⬝ᵥ Q false y = if x = y then 1 else 0) ∧
      (∀ b x, ∀ v ∈ T (!b), Q b x ⬝ᵥ v = 0) ∧
      ∀ b v, (∀ w ∈ T (!b), v ⬝ᵥ w = 0) → (∀ x, v ⬝ᵥ Q (!b) x = 0) → v ∈ T b := by
  classical
  let Y : Submodule ℝ (ρ → ℝ) :=
    { carrier := {v | ∀ w ∈ T false, v ⬝ᵥ w = 0}
      add_mem' := fun hv hv' w hw => by rw [add_dotProduct, hv w hw, hv' w hw, add_zero]
      zero_mem' := fun w _ => zero_dotProduct w
      smul_mem' := fun c v hv w hw => by rw [smul_dotProduct, hv w hw, smul_zero] }
  have hY : ∀ v ∈ Y, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ Y := fun v hv c w hw =>
    (Finset.sum_congr rfl fun r _ => by ring).trans (hv _ (hT false w hw c))
  obtain ⟨κ, b, d, s, t, hb, hst, hs, ht⟩ := exists_homogeneousBasis (Y := Y) h (hT true) hY
  -- the dual basis
  let g : κ → ρ → ℝ := fun i => (dotProductEquiv ℝ ρ).symm (b.coord i)
  have hg : ∀ v i, v ⬝ᵥ g i = b.repr v i := fun v i => (dotProduct_comm _ _).trans
    (LinearMap.congr_fun ((dotProductEquiv ℝ ρ).apply_symm_apply (b.coord i)) v)
  have hgd : ∀ i r, deg r ≠ d i → g i r = 0 := fun i r hr => by
    let S : (ρ → ℝ) →ₗ[ℝ] ρ → ℝ :=
      LinearMap.pi fun r' => (Pi.single (deg r) 1 : ℕ → ℝ) (deg r') • LinearMap.proj r'
    have h1 : b.coord i ∘ₗ S = (Pi.single (deg r) 1 : ℕ → ℝ) (d i) • b.coord i := b.ext fun j => by
      have h2 : S (b j) = (Pi.single (deg r) 1 : ℕ → ℝ) (d j) • b j := funext fun r' => by
        by_cases h3 : deg r' = d j
        · simp [S, h3]
        · simp [S, hb j r' h3]
      by_cases hij : j = i
      · subst hij
        simp [h2]
      · simp [h2, hij]
    have h4 := LinearMap.congr_fun h1 (Pi.single r 1)
    rw [Pi.single_eq_of_ne hr.symm, zero_smul] at h4
    refine Eq.trans (congrArg (b.repr · i) (funext fun r' => ?_)) h4
    by_cases h5 : r' = r
    · simp [S, h5]
    · simp [S, h5]
  have := Module.Finite.finite_basis b
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // i ∈ t ∧ i ∉ s}
  refine ⟨k, fun x => d (e.symm x), fun a x => cond a (b (e.symm x)) (g (e.symm x)), ?_,
    fun x y => ?_, ?_, ?_⟩
  · rintro (_ | _) x r hr
    · exact hgd _ r hr
    · exact hb _ r hr
  · refine (hg (b (e.symm x)) (e.symm y)).trans ?_
    rw [Basis.repr_self, Finsupp.single_apply]
    exact if_congr (Subtype.val_injective.eq_iff.trans e.symm.injective.eq_iff) rfl rfl
  · rintro (_ | _) x v hv
    · refine (dotProduct_comm _ _).trans ((hg v _).trans (Finsupp.notMem_support_iff.1 fun h' =>
        (e.symm x).2.2 (b.mem_span_image.1 ?_ h')))
      rwa [hs]
    · exact (ht ▸ Submodule.subset_span ⟨_, (e.symm x).2.1, rfl⟩ : b (e.symm x) ∈ Y) v hv
  · rintro (_ | _) v hv hQ
    · by_contra hv'
      obtain ⟨φ, hφ, hT'⟩ := Submodule.exists_le_ker_of_notMem hv'
      have hφ' : ∀ u, (dotProductEquiv ℝ ρ).symm φ ⬝ᵥ u = φ u :=
        LinearMap.congr_fun ((dotProductEquiv ℝ ρ).apply_symm_apply φ)
      have h1 : (dotProductEquiv ℝ ρ).symm φ ∈ Y := fun u hu => (hφ' u).trans (hT' hu)
      have h2 : Y ≤ LinearMap.ker (dotProductEquiv ℝ ρ v) := by
        rw [← ht, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        by_cases his : i ∈ s
        · exact hv _ (hs ▸ Submodule.subset_span ⟨i, his, rfl⟩)
        · simpa using hQ (e ⟨i, hi, his⟩)
      exact hφ ((hφ' v).symm.trans ((dotProduct_comm _ _).trans (h2 h1)))
    · show v ∈ T true
      rw [← hs, b.mem_span_image]
      intro i hi
      by_contra his
      refine Finsupp.mem_support_iff.1 hi ((hg v i).symm.trans ?_)
      simpa using hQ (e ⟨i, b.mem_span_image.1 (ht ▸ (hv : v ∈ Y)) hi, his⟩)

end FieldTheoryResults.BVBFV
