/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.CutOffs
import Canon.Lemmas.FurtherTheory.GiventalAction.TranslationAdd
import Canon.Lemmas.FurtherNotions.GiventalAction.Translation
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality

/-!
# The translate of a family of classes as an alternating sum

For a series `a` without terms below degree two the translate `ₐΘ` of a family of cohomology classes
on the Deligne–Mumford spaces is the finite sum of the push-forwards of `Θ(v, a(ψ), …, a(ψ))` along
the maps which forget the new points, with the factors `(-1)^m / m!`.

## Main results

* `ModuliIntersectionData.isTranslation_iff_translateSum`: `IsTranslation (-a)` is this sum.
-/

open Finset StableMappingClass.Recon

namespace ModuliIntersectionData

variable {M : ModuliIntersectionData.{1}} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The translate `ₐΘ`**: for `a` without terms below degree two, `Θ'` is the translate of `Θ` by
`-a` if and only if `Θ'_{g,n}(v) = ∑ m, (-1)^m / m! p_{m*} Θ_{g,n+m}(v, a(ψ_{n+1}), …, a(ψ_{n+m}))`
for stable `(g, n)`.  The sum ends at the dimension `3g - 3 + n`. -/
theorem isTranslation_iff_translateSum (hM : M.IsDeligneMumford) {a : ℕ → V}
    (ha : ∀ k < 2, a k = 0) {Θ Θ' : M.ClassFamily V} (hΘ : Θ ∈ M.naturalFamilies V) :
    M.IsTranslation (-a) Θ Θ' ↔ ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
      ∃ β : ℕ → ComplexCohomology (M.space g n),
        (∀ m, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
          (∑ k : Fin m → Fin (3 * g + n + m - 2), Θ g (n + m) (Fin.append v fun j => a (k j)) *
            (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod) (β m)) ∧
        (∀ m, 3 * g + n - 2 ≤ m → β m = 0) ∧
        Θ' g n v = ∑ m ∈ range (3 * g + n - 2), ((-1 : ℂ) ^ m / m.factorial) • β m := by
  have hsq : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hneg : ∀ k < 2, (-a) k = 0 := fun k hk => by rw [Pi.neg_apply, ha k hk, neg_zero]
  have hterm : ∀ {g n : ℕ} (_ : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ),
      M.translationTerm (-a) Θ g n m v = (-1 : ℂ) ^ m • M.translationTerm a Θ g n m v := by
    intro g n h v m
    obtain ⟨⟨W, hW⟩, -⟩ := hΘ g (n + m) (by omega)
    rw [translationTerm, translationTerm, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e : (Fin.append v fun j => (-a) (k j)) = fun i =>
        Fin.append (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin m => (-1 : ℂ)) i •
          Fin.append v (fun j => a (k j)) i := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [e, hW, hW, MultilinearMap.map_smul_univ, Fin.prod_univ_add, smul_mul_assoc]
    simp
  have hflip : ∀ {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) (β),
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm (-a) Θ g n m v) ((-1 : ℂ) ^ m • β) ↔
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm a Θ g n m v) β := fun h v m β => by
    rw [hterm h v m]
    simp [IsPushforward, map_smul]
  have hz : ∀ {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) (β), 3 * g + n - 2 ≤ m →
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm (-a) Θ g n m v) β → β = 0 := fun h v m β hm hβ =>
    eq_zero_of_integral_mul hM h fun γ => by
      rw [hβ γ, hM.translationTerm_eq_zero (-a) hneg Θ h
        (FurtherTheory.Translation.eq_zero_of_mem hΘ (by omega)) hm v, zero_mul, map_zero]
  constructor
  · intro hT g n h v
    obtain ⟨β, hβ, e⟩ := FurtherNotions.GiventalAction.exists_map_eq_sum hT h v LinearMap.id
      (N := 3 * g + n - 2) fun m β hm hβ => hz h v m β hm hβ
    refine ⟨fun m => (-1 : ℂ) ^ m • β m, fun m => (hflip h v m _).1 ?_, fun m hm => ?_, ?_⟩
    · rw [smul_smul, hsq, one_smul]
      exact hβ m
    · exact (congrArg _ (hz h v m _ hm (hβ m))).trans (smul_zero _)
    · refine e.trans (sum_congr rfl fun m _ => ?_)
      rw [smul_smul, div_mul_eq_mul_div, hsq, one_div, LinearMap.id_apply]
  · refine fun hT => FurtherNotions.GiventalAction.isTranslation_of_sum hM (hneg 0 two_pos) hΘ
      fun g n h v => ?_
    obtain ⟨β, hβ, h0, e⟩ := hT g n h v
    refine ⟨3 * g + n - 2, fun m => (-1 : ℂ) ^ m • β m, fun m => (hflip h v m _).2 (hβ m),
      fun m hm => (congrArg _ (h0 m hm)).trans (smul_zero _), e.trans (sum_congr rfl fun m _ => ?_)⟩
    rw [smul_smul, div_eq_inv_mul]

end ModuliIntersectionData
