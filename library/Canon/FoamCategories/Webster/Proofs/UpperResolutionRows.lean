/-
Resolutions of slope one for every row of red strands.
-/
import Canon.FoamCategories.Webster.Proofs.OneStrandSplit
import Canon.FoamCategories.Webster.Proofs.StratumGraded
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FloerLinks.Webster.StratumResolvable
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Resolutions in `C↑` of every row from those of one red strand

The last red strand stratifies a block with at least two red strands. A simple module of a
stratum is a quotient of a standardized outer product of modules over a row with one strand
fewer and over one strand, with kernel in the higher strata; the standardized modules of
resolvable modules are resolvable, so downward induction along the strata and induction on the
number of red strands give resolutions of every module, with bounds of slope one.

## Main statements

* `FloerLinks.Webster.hasUpperResolutions_of_noRed`
* `FloerLinks.Webster.hasUpperResolutions_of_lastRed`
* `FloerLinks.Webster.hasUpperResolutions_of_oneRed`
-/

noncomputable section

namespace FloerLinks.Webster

open CategoryTheory Limits
open _root_.KLR _root_.KLR.CupCap QuantumGroup FoamCat.Webster
open scoped TensorProduct Classical

universe u v

/-- A linear map of a tensor product keeps the degrees when it does on the pure tensors. -/
theorem map_mem_of_tmul_mem {k : Type v} [Field k] {A₁ A₂ B : Type*} [Ring A₁] [Ring A₂] [Ring B]
    [Algebra k A₁] [Algebra k A₂] [Algebra k B] {𝒜₁ : ℤ → Submodule k A₁}
    {𝒜₂ : ℤ → Submodule k A₂} {ℬ : ℤ → Submodule k B} (f : A₁ ⊗[k] A₂ →ₙₐ[k] B)
    (h : ∀ i j, ∀ a ∈ 𝒜₁ i, ∀ b ∈ 𝒜₂ j, f (a ⊗ₜ b) ∈ ℬ (i + j))
    (n : ℤ) (t : A₁ ⊗[k] A₂) (ht : t ∈ Submodule.tensorGrading 𝒜₁ 𝒜₂ n) : f t ∈ ℬ n := by
  refine (Submodule.span_le.2 ?_ : _ ≤ (ℬ n).comap (f : A₁ ⊗[k] A₂ →ₗ[k] B)) ht
  rintro _ ⟨i, j, rfl, a, ha, b, hb, rfl⟩
  exact h i j a ha b hb

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

/-- A block without red strands has resolutions: its modules are projective. -/
theorem hasUpperResolutions_of_noRed (ls : Fin 0 → I → ℕ) (ν : Multiset I) :
    HasUpperResolutions C Q D ls ν := by
  have hss : IsSemisimpleRing (TensorProductAlgebra Q ls ν) := by
    rcases eq_or_ne ν 0 with rfl | hν
    · exact (RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q ls 0))
        (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).isSemisimpleRing
    · have := TensorProductAlgebra.subsingleton_of_no_red Q ls hν
      infer_instance
  refine hasUpperResolutions_of_hasProjectiveDimensionLT C Q D ls ν 0 fun M => ?_
  exact projective_iff_hasProjectiveDimensionLT_one.1
    ((IsProjective.iff_projective _).1 (Module.projective_of_isSemisimpleRing _ _))

variable [NeZero D]

/-- **The step along the last red strand.** A block has resolutions in `C↑` when the blocks of
the red strands before the last one and those of the last one have. -/
theorem hasUpperResolutions_of_lastRed {l : ℕ} (ls : Fin (l + 2) → I → ℕ) (ν : Multiset I)
    (hX : ∀ ν₁, HasUpperResolutions C Q D (fun a : Fin (l + 1) => ls (Fin.castAdd 1 a)) ν₁)
    (hY : ∀ ν₂, HasUpperResolutions C Q D (fun b : Fin 1 => ls (Fin.natAdd (l + 1) b)) ν₂) :
    HasUpperResolutions C Q D ls ν := by
  let S := lastRedStratification Q ls
    (hasLastRedBases ls (Fact.out (p := IsParameterPolynomials C Q)) ν)
  let 𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν
  obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
  have hanti : ∀ n n' (Z : Mod C Q D ls ν), n' ≤ n → IsLow C Q D ls ν n Z →
      IsLow C Q D ls ν n' Z := fun _ _ _ hn h => h.anti hn
  suffices h : ∀ j q : ℕ, q + j = S.length → ∃ c : ℕ, ∀ (m : ℤ) (M : Mod C Q D ls ν),
      IsLow C Q D ls ν m M → (∀ a ∈ S.ideal q, ∀ v : M.obj, a • v = 0) →
        FloerLinks.IsResolvable (IsLow C Q D ls ν) D (m - c) M by
    obtain ⟨c, hc⟩ := h S.length 0 (zero_add _)
    refine ⟨c, fun m M hM => hc m M hM fun a ha v => ?_⟩
    rw [StandardStratification.ideal, StandardStratification.chainIdeal_zero] at ha
    rw [(Submodule.mem_bot _).1 ha, zero_smul]
  intro j
  induction j with
  | zero =>
    intro q hq
    refine ⟨0, fun m M _ hM => isResolvable_of_isZero (isLow_of_isZero C Q D ls ν) _
      ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
        (GradedModuleCatB.hom_ext_apply fun v => ?_)))⟩
    show v = 0
    rw [← one_smul (TensorProductAlgebra Q ls ν) v]
    refine hM 1 ?_ v
    rw [StandardStratification.ideal, show q = S.length by omega, S.chainIdeal_length]
    exact Submodule.mem_top
  | succ j ih =>
    intro q hq
    obtain ⟨cK, hcK⟩ := ih (q + 1) (by omega)
    let q' : Fin S.length := ⟨q, by omega⟩
    let _ : GradedAlgebra (quotientGrading 𝒜 (S.ideal q)) := quotientGradedAlgebra 𝒜 fun n x hx =>
      component_mem_chainIdeal 𝒜 (fun i => rankIdem_mem_grading (C := C) Q D ls ν i) q n hx
    obtain ⟨ι, _, ν₁, ν₂, f, hf, horth, hone, hspan, hsplit⟩ :=
      exists_stratum_juxtapositions (C := C) Q D ls ν _ q'
    have := finite_block C Q ls ν
    have hproj : ∀ {n : ℕ} (ls' : Fin n → I → ℕ) (ν' : Multiset I) (P : Mod C Q D ls' ν'),
        Projective P → GradedModuleCatB.isFGProjective
          (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls' ν') P.obj :=
      fun ls' ν' P hP => ⟨(finiteModules_iff_finite C Q D ls' ν' _).1 P.2,
        (projective_mod_iff C Q D ls' ν' P).1 hP⟩
    exact exists_bound_of_stratum S q' (D := D) (b := b) (c₀ := q * (D + b) + b)
      (fun x => map_mem_of_tmul_mem (f x) (hf x)) horth hone hspan
      (fun x => ⟨_, hsplit x⟩) (fun x => isSplit_oneRed Q _ (ν₂ x))
      (fun x => exists_grading_lower_bound C Q D _ (ν₂ x)) hb
      (fun m M hM hd => isResolvable_of_hasProjectiveDimensionLT hb q m M hM hd)
      (fun x => hproj _ (ν₁ x)) (fun x => hproj _ (ν₂ x))
      (isLow_biprod C Q D ls ν) (isLow_of_isZero C Q D ls ν)
      (fun x => hX (ν₁ x)) (fun x => hY (ν₂ x)) hcK

/-- **Every row from one red strand.** If the blocks with one red strand have resolutions in
`C↑`, so have the blocks of every row of red strands. -/
theorem hasUpperResolutions_of_oneRed
    (h1 : ∀ (ls : Fin 1 → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν) :
    ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν
  | 0, ls, ν => hasUpperResolutions_of_noRed C Q D ls ν
  | 1, ls, ν => h1 ls ν
  | _ + 2, ls, ν => hasUpperResolutions_of_lastRed C Q D ls ν
      (fun _ => hasUpperResolutions_of_oneRed h1 _ _) fun _ => h1 _ _

end FloerLinks.Webster

end
