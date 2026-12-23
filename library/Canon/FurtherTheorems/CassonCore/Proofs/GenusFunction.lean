/-
The secondary function of the closed surface in the word model.
-/
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.FurtherTheorems.CassonCore.Proofs.GenusForm
import Canon.FurtherTheorems.CassonCore.Proofs.TwistRelation

/-!
# The secondary function of the closed surface in the word model

In each genus from three on, a function with the form of the closed surface and a multiple of
Meyer's signature as coboundary vanishes at the twist of all handles.  With the function of the core
this gives a function whose coboundary is the form `ω³` on the tensors and a multiple of the
signature.
Such functions are unique, so they agree in all genera, and by the lantern relation the value at the
twist of the first `h` handles is `-216 h`; then the multiple of the signature is `-108`.  Combining
again, every genus from two on has a function with the form of the closed surface less
`108 (2 g + 1)` times the signature as coboundary that is defined on the closed surface.

## Main results

* `FurtherTheorems.CassonCore.exists_triple_fun`: the function for the form `ω³`.
* `FurtherTheorems.CassonCore.exists_genus_fun`: the function for the closed surface.
-/

open Matrix

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel (Realises act_one tensor_one)

variable {g : ℕ}

/-- The tensor of an automorphism that is trivial modulo the third term of the lower central series
vanishes. -/
theorem tensor_of_mem_secondTrivial {θ : wordStabilizer g} (hθ : θ ∈ secondTrivial g) :
    tensor (θ : Aut g) = 0 := by
  refine eq_of_pairing_eq fun a => ?_
  obtain ⟨h1, h2, -⟩ := thirdLift_of_mem_two (inv_mem hθ (FreeGroup.of a))
  have e : (θ : Aut g)⁻¹ (FreeGroup.of a) = ((θ⁻¹ : wordStabilizer g) : Aut g) (FreeGroup.of a) *
      (FreeGroup.of a)⁻¹ * FreeGroup.of a := by simp
  rw [← cl_of, pairing_tensor, displacement, (crossed_of_mem_secondTrivial hθ).1, e, secondFun_mul,
    ← thirdLift_second, h1, h2]
  simp

/-- A function that is additive next to the automorphisms that are trivial modulo the third term is
invariant on them. -/
theorem apply_conj_of_additive {f : wordStabilizer g → ℚ} {N : Subgroup (wordStabilizer g)}
    [N.Normal] (hf : ∀ θ ∈ N, ∀ α, f (θ * α) = f θ + f α ∧ f (α * θ) = f α + f θ)
    {θ : wordStabilizer g} (hθ : θ ∈ N) (q : wordStabilizer g) : f (q * θ * q⁻¹) = f θ := by
  have h := (hf _ (Subgroup.Normal.conj_mem inferInstance θ hθ q) q).1
  rw [inv_mul_cancel_right, (hf θ hθ q).2] at h
  linarith

/-- The value at the twist of a block does not depend on the place of the block. -/
theorem apply_blockTwist_eq {f : wordStabilizer g → ℚ}
    (hf : ∀ θ ∈ secondTrivial g, ∀ α, f (θ * α) = f θ + f α ∧ f (α * θ) = f α + f θ) :
    ∀ (p : ℕ) {h : ℕ} (hph : p + h ≤ g),
      f (blockTwist p h hph) = f (blockTwist 0 h (by omega))
  | 0, h, _ => rfl
  | p + 1, h, hph => by
    obtain ⟨γ, hγ⟩ := isConj_blockTwist (g := g) hph
    have := apply_conj_of_additive hf (blockTwist_mem_secondTrivial hph) γ
    rw [hγ] at this
    rw [← this, apply_blockTwist_eq hf p]

/-- **The lantern relation for the values at the twists** of a function that is additive next to the
automorphisms that are trivial modulo the third term. -/
theorem apply_blockTwist_lantern {f : wordStabilizer g → ℚ}
    (hf : ∀ θ ∈ secondTrivial g, ∀ α, f (θ * α) = f θ + f α ∧ f (α * θ) = f α + f θ) {m : ℕ}
    (hm : m + 2 ≤ g) : f (blockTwist 0 (m + 2) (by omega)) + f (blockTwist 0 m (by omega)) +
      2 * f (blockTwist 0 1 (by omega)) =
    2 * f (blockTwist 0 (m + 1) (by omega)) + f (blockTwist 0 2 (by omega)) := by
  obtain ⟨β, e⟩ := blockTwist_lantern hm
  have hT : ∀ {p k : ℕ} (hpk : p + k ≤ g), blockTwist p k hpk ∈ secondTrivial g :=
    fun hpk => blockTwist_mem_secondTrivial hpk
  have h := congrArg f e
  rw [(hf _ (hT _) _).2, (hf _ (hT _) _).2, (hf _ (hT _) _).2, (hf _ (hT _) _).2,
    (hf _ (hT _) _).1, apply_conj_of_additive hf (hT _), apply_blockTwist_eq hf m,
    apply_blockTwist_eq hf (m + 1), apply_blockTwist_eq hf m] at h
  linarith

/-- The form `ω³` on the tensors of two automorphisms. -/
def tripleCocycle (α β : wordStabilizer g) : ℤ :=
  tripleForm (alternate (tensor (α : Aut g)⁻¹)) (alternate (tensor (β : Aut g)))

/-- Adding handles does not change the form. -/
theorem tripleCocycle_addHandles {n : ℕ} (α β : wordStabilizer g) :
    tripleCocycle (addHandles g n α) (addHandles g n β) = tripleCocycle α β := by
  rw [tripleCocycle, ← Subgroup.coe_inv, ← map_inv, tensor_addHandles, tensor_addHandles,
    alternate_act, alternate_act, tripleForm_act omega_inclusionMatrix]
  rfl

/-- A function with the form `ω³` and a multiple of Meyer's signature as coboundary is additive next
to the automorphisms that are trivial modulo the third term. -/
theorem additive_of_tripleCocycle {r : ℚ} {f : wordStabilizer g → ℚ}
    (hf : ∀ α β, f α + f β - f (α * β) = tripleCocycle α β + r * sigma α β) :
    ∀ θ ∈ secondTrivial g, ∀ α, f (θ * α) = f θ + f α ∧ f (α * θ) = f α + f θ := fun θ hθ α => by
  have h1 := hf θ α
  have h2 := hf α θ
  rw [tripleCocycle, ← Subgroup.coe_inv, tensor_of_mem_secondTrivial (inv_mem hθ), map_zero,
    map_zero, LinearMap.zero_apply, sigma_eq_zero_left (crossed_of_mem_secondTrivial hθ).1] at h1
  rw [tripleCocycle, tensor_of_mem_secondTrivial hθ, map_zero, map_zero,
    sigma_eq_zero_right (crossed_of_mem_secondTrivial hθ).1] at h2
  simp only [Int.cast_zero, mul_zero, add_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The function of the core, changed by a coboundary so that its pairing is that of the contracted
tensors. -/
theorem exists_contraction_fun (g : ℕ) : ∃ d : wordStabilizer g → ℚ,
    (∀ α β : wordStabilizer g, 36 * (d α + d β - d (α * β)) =
      omega (contractFirst (alternate (tensor (α : Aut g)⁻¹)))
        (contractFirst (alternate (tensor (β : Aut g)))) + 108 * sigma α β) ∧
    ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1) := by
  obtain ⟨d, hd, hval⟩ := exists_isCoreFun_blockTwist g
  set e := generatorSum g
  let ρ : wordStabilizer g →* Module.End ℤ (Vec g) :=
    { toFun := fun α => Matrix.toLin' (classMatrix (α : Aut g))
      map_one' := by simp [Matrix.toLin'_one, Module.End.one_eq_id]
      map_mul' := fun α β => by simp [Matrix.toLin'_mul, classMatrix_mul, Module.End.mul_eq_comp] }
  let k' : wordStabilizer g → Vec g := fun z =>
    crossed (z : Aut g) + (classMatrix (z : Aut g) *ᵥ e - e)
  let s : wordStabilizer g → ℤ := fun z =>
    omega (crossed (z : Aut g)) (classMatrix (z : Aut g) *ᵥ e)
    - omega e (crossed (z : Aut g)) - omega e (classMatrix (z : Aut g) *ᵥ e)
  have hs : ∀ α β, omega (k' α⁻¹) (k' β) = pairCocycle α β + (s α + s β - s (α * β)) :=
    fun α β => shifted_pairing_eq ρ omega (fun x u v => omega_mulVec x u v) omega_self
      (fun z => crossed (z : Aut g)) (fun x y => crossed_mul x y) e α β
  have hk' : ∀ z : wordStabilizer g,
      contractFirst (alternate (tensor (z : Aut g))) = (-6 : ℤ) • k' z := fun z => by
    rw [contractFirst_alternate]
    module
  refine ⟨fun α => d α + s α, fun α β => ?_, fun p h hph => ?_⟩
  · rw [← Subgroup.coe_inv, hk', hk', map_smul, map_smul, LinearMap.smul_apply, smul_smul, hs]
    have := hd α β
    push_cast
    simp only [smul_eq_mul]
    push_cast
    linarith
  · have h0 : s (blockTwist p h hph) = 0 := by
      obtain ⟨h1, h2⟩ := crossed_of_mem_secondTrivial (blockTwist_mem_secondTrivial hph)
      simp only [s, h1, h2, Matrix.one_mulVec, map_zero, LinearMap.zero_apply, omega_self, sub_zero]
    show d _ + (s _ : ℚ) = _
    rw [h0, hval, Int.cast_zero, add_zero]

/-- In genus three or more the form `ω³` is the coboundary of a function, up to a multiple of
Meyer's signature, and the value at the twist of all handles is known. -/
theorem exists_triple_fun_self (hg : 3 ≤ g) : ∃ (r : ℚ) (f : wordStabilizer g → ℚ),
    (∀ α β, f α + f β - f (α * β) = tripleCocycle α β + r * sigma α β) ∧
    f (blockTwist 0 g (zero_add g).le) = -216 * g := by
  obtain ⟨r, f, hf, h0⟩ := exists_genusForm_eq hg
  obtain ⟨d, hd, hval⟩ := exists_contraction_fun g
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q * (2 * g - 2) = 1 := ⟨_, inv_mul_cancel₀ (by
    have : (3 : ℚ) ≤ g := by exact_mod_cast hg
    linarith)⟩
  refine ⟨q * (r + 324), fun α => q * (f α + 108 * d α), fun α β => ?_, ?_⟩
  · have h1 := hf α β
    rw [genusForm_apply] at h1
    push_cast at h1
    have h2 := hd α β
    rw [tripleCocycle]
    linear_combination q * h1 + 3 * q * h2 +
      (tripleForm (alternate (tensor (α : Aut g)⁻¹)) (alternate (tensor (β : Aut g))) : ℚ) * hq
  · show q * (f _ + 108 * d _) = _
    rw [← relatorConj_eq_blockTwist, h0, relatorConj_eq_blockTwist, hval]
    linear_combination -216 * (g : ℚ) * hq

/-- Two functions with the form `ω³` as coboundary, up to multiples of Meyer's signature, are equal
in genus three or more. -/
theorem triple_fun_unique (hg : 3 ≤ g) {r r' : ℚ} {f f' : wordStabilizer g → ℚ}
    (hf : ∀ α β, f α + f β - f (α * β) = tripleCocycle α β + r * sigma α β)
    (hf' : ∀ α β, f' α + f' β - f' (α * β) = tripleCocycle α β + r' * sigma α β) : f = f' := by
  obtain ⟨d, hd⟩ := exists_isCoreFun g
  have h : IsCoreFun (3 + r - r') fun α => d α + f α - f' α := fun α β => by
    have h1 := hf α β
    have h2 := hf' α β
    have h3 := hd α β
    linear_combination h1 - h2 + h3
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨hr, -⟩ := genusThree_core h.comp_addHandles
  have h0 := eq_zero_of_map_mul (f := fun α => f α - f' α) (by omega) fun α β => by
    have h1 := hf α β
    have h2 := hf' α β
    linear_combination h2 - h1 - (sigma α β : ℚ) * hr
  exact funext fun α => sub_eq_zero.1 (congrFun h0 α)

/-- The value at the twist of three or more of the first handles. -/
theorem triple_fun_blockTwist {m : ℕ} (hm : 3 ≤ m) (hmg : 0 + m ≤ g) {r : ℚ}
    {f : wordStabilizer g → ℚ}
    (hf : ∀ α β, f α + f β - f (α * β) = tripleCocycle α β + r * sigma α β) :
    f (blockTwist 0 m hmg) = -216 * m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((zero_add m).symm.trans_le hmg)
  obtain ⟨r', f', hf', h⟩ := exists_triple_fun_self hm
  have e := triple_fun_unique (f := fun α => f (addHandles m n α)) (r := r) hm (fun α β => by
    simpa [tripleCocycle_addHandles, sigma_addHandles] using
      hf (addHandles m n α) (addHandles m n β)) hf'
  rw [← addHandles_blockTwist (zero_add m).le, ← h]
  exact congrFun e _

/-- **The second function of the core**: its coboundary is the form `ω³` on the tensors less `108`
times Meyer's signature, and its value at the twist of the first `h` handles is `-216 h`. -/
theorem exists_triple_fun (g : ℕ) : ∃ f : wordStabilizer g → ℚ,
    (∀ α β, f α + f β - f (α * β) = tripleCocycle α β + -108 * sigma α β) ∧
    ∀ (h : ℕ) (hh : 0 + h ≤ g), f (blockTwist 0 h hh) = -216 * h := by
  obtain ⟨r, f, hf, -⟩ := exists_triple_fun_self (g := g + 5) (by omega)
  have hadd := additive_of_tripleCocycle hf
  have h3 := triple_fun_blockTwist (m := 3) (by omega) (by omega) hf
  have h4 := triple_fun_blockTwist (m := 4) (by omega) (by omega) hf
  have h5 := triple_fun_blockTwist (m := 5) (by omega) (by omega) hf
  have l2 := apply_blockTwist_lantern hadd (m := 2) (by omega)
  have l3 := apply_blockTwist_lantern hadd (m := 3) (by omega)
  norm_num at h3 h4 h5 l2 l3
  have h1 : f (blockTwist 0 1 (by omega)) = -216 := by linarith
  have h2 : f (blockTwist 0 2 (by omega)) = -432 := by linarith
  let ρ : wordStabilizer (g + 5) →* Module.End ℤ (Tens (g + 5)) :=
    { toFun := fun α => act (classMatrix (α : Aut (g + 5)))
      map_one' := LinearMap.ext fun T => by
        rw [Subgroup.coe_one, classMatrix_one, act_one, Module.End.one_apply]
      map_mul' := fun α β => LinearMap.ext fun T => by
        rw [Module.End.mul_apply, act_act, ← classMatrix_mul, Subgroup.coe_mul] }
  have hr := apply_blockTwist_sub (g := g + 5) (by omega) ρ
    (fun α => ⟨fun h => LinearMap.ext fun T => by
        rw [MonoidHom.coe_mk, OneHom.coe_mk, h, act_one, Module.End.one_apply],
      fun h => LinearMap.ext fun T => by
        funext r p q
        rw [MonoidHom.coe_mk, OneHom.coe_mk, h, act_apply]
        simp [Matrix.one_apply]⟩)
    ((tripleForm.compl₁₂ alternate alternate).compr₂ (Int.castAddHom ℚ).toIntLinearMap)
    (fun x u v => congrArg (Int.cast (R := ℚ)) (by
      simp only [LinearMap.compl₁₂_apply, MonoidHom.coe_mk, OneHom.coe_mk, ρ]
      rw [alternate_act, alternate_act, tripleForm_act (omega_mulVec x)]))
    (k := fun α => tensor (α : Aut (g + 5))) (fun α β => tensor_mul α β) hf
  obtain rfl : r = -108 := by linarith
  refine ⟨fun α => f (addHandles g 5 α), fun α β => ?_, fun h hh => ?_⟩
  · simpa [tripleCocycle_addHandles, sigma_addHandles] using
      hf (addHandles g 5 α) (addHandles g 5 β)
  · show f (addHandles g 5 _) = _
    rw [addHandles_blockTwist]
    rcases h with _ | _ | _ | h
    · rw [blockTwist_zero]
      simpa using (hadd 1 (one_mem _) 1).1
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · exact triple_fun_blockTwist (by omega) _ hf

/-- An automorphism that is inner on the closed surface acts trivially on the classes. -/
theorem classMatrix_of_realises {κ : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hκ : Realises κ w) : classMatrix (κ : Aut g) = 1 := by
  refine Matrix.ext_of_mulVec_single fun a => ?_
  have h := (secondFun_of_mem_normalClosure (hκ (FreeGroup.of a))).1
  rw [cl_mul, cl_inv, cl_mul, cl_mul, cl_inv, neg_add_eq_zero, cl_apply] at h
  rw [Matrix.one_mulVec, ← cl_of, ← h]
  abel

/-- **The secondary function of the closed surface in the word model**: its coboundary is the form
of the closed surface less `108 (2 g + 1)` times Meyer's signature, and it is unchanged by the
automorphisms that are inner on the closed surface. -/
theorem exists_genus_fun (hg : 2 ≤ g) : ∃ f : wordStabilizer g → ℚ,
    (∀ α β : wordStabilizer g, f α + f β - f (α * β) =
      genusForm (tensor (α : Aut g)⁻¹) (tensor (β : Aut g)) +
        -(108 * (2 * g + 1)) * sigma α β) ∧
    ∀ κ w, Realises κ w → ∀ α, f (α * κ) = f α := by
  obtain ⟨u, hu, hval⟩ := exists_triple_fun g
  obtain ⟨d, hd, hval'⟩ := exists_contraction_fun g
  let f : wordStabilizer g → ℚ := fun α => (2 * g - 2) * u α - 108 * d α
  have hf : ∀ α β : wordStabilizer g, f α + f β - f (α * β) =
      genusForm (tensor (α : Aut g)⁻¹) (tensor (β : Aut g)) +
        -(108 * (2 * g + 1)) * sigma α β := fun α β => by
    have h1 := hu α β
    have h2 := hd α β
    rw [genusForm_apply]
    push_cast
    rw [tripleCocycle] at h1
    simp only [f]
    linear_combination (2 * (g : ℚ) - 2) * h1 - 3 * h2
  have hadd : ∀ κ w, Realises κ w → ∀ α, f (κ * α) = f κ + f α ∧ f (α * κ) = f α + f κ := by
    intro κ w hκ α
    have h1 := hf κ α
    have h2 := hf α κ
    obtain ⟨γ, hγ⟩ := exists_alternate_tensor_eq_outer _ _ (realises_inv hκ)
    obtain ⟨γ', hγ'⟩ := exists_alternate_tensor_eq_outer _ _ (realises_inv (realises_inv hκ))
    rw [← Subgroup.coe_inv, (genusForm_eq_zero_of_outer hγ' _).1,
      sigma_eq_zero_left (classMatrix_of_realises hκ)] at h1
    rw [(genusForm_eq_zero_of_outer hγ _).2, sigma_eq_zero_right (classMatrix_of_realises hκ)] at h2
    simp only [Int.cast_zero, mul_zero, add_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  refine ⟨f, hf, fun κ w hκ α => ?_⟩
  rw [(hadd κ w hκ α).2, eq_zero_of_realises hg hadd ?_ hκ, add_zero]
  rw [relatorConj_eq_blockTwist]
  simp only [f]
  rw [hval, hval']
  ring

end FurtherTheorems.CassonCore
