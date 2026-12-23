/-
The cone of a morphism of p-DG modules.
-/
import Canon.Algebra.PDG.Module
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Cones of morphisms of p-DG modules

The cone of a morphism `u : M → N` is the push-out of `u` along the embedding of `M` into the
contractible module `H ⊗ M`, `m ↦ ∂^(p-1) ⊗ m`, shifted so that this embedding has degree zero.
As `H ⊗ M` has the components `∂ⁱ ⊗ M`, `i < p`, of which the last is glued to `N`, it is
`N × (Fin (p - 1) → M)`.

## Main definitions

* `PDG.Mod.cone u`: the cone.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N : Mod A}

namespace Mod

/-- The differentials of `N` and of `M` on each component of a cone. -/
def coneDiag (M N : Mod A) :
    N.carrier × (Fin (p - 1) → M.carrier) →ₗ[k] N.carrier × (Fin (p - 1) → M.carrier) :=
  N.d.prodMap (LinearMap.pi fun i => M.d.comp (LinearMap.proj i))

/-- The step `∂ⁱ ⊗ m ↦ ∂ⁱ⁺¹ ⊗ m` of a cone, the last component going to `N` by `u`. -/
def coneStep (u : M ⟶ N) :
    N.carrier × (Fin (p - 1) → M.carrier) →ₗ[k] N.carrier × (Fin (p - 1) → M.carrier) where
  toFun x := (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0,
    fun i => if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩)
  map_add' x y := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]
      split_ifs <;> simp
  map_smul' c x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [← algebraMap_smul A.carrier c (x.2 i), map_smul, algebraMap_smul]
      · simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      split_ifs <;> simp

/-- The step commutes with the differentials of the components. -/
theorem commute_coneDiag_coneStep (u : M ⟶ N) : Commute (coneDiag M N) (coneStep u) := by
  refine LinearMap.ext fun x => Prod.ext ?_ (funext fun i => ?_)
  · simp only [Module.End.mul_apply, coneDiag, coneStep, LinearMap.prodMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [u.map_d]
  · simp only [Module.End.mul_apply, coneDiag, coneStep, LinearMap.prodMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    split_ifs <;> simp

/-- The iterates of the step vanish on the first components. -/
theorem coneStep_pow_snd (u : M ⟶ N) (j : ℕ) (x : N.carrier × (Fin (p - 1) → M.carrier))
    (i : Fin (p - 1)) (hi : (i : ℕ) < j) : ((coneStep u ^ j) x).2 i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rfl
    · exact ih _ (by simp only; omega)

/-- The step is `p`-nilpotent. -/
theorem coneStep_pow (u : M ⟶ N) (hp : 1 ≤ p) : coneStep u ^ p = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine LinearMap.ext fun x => ?_
  have h : ∀ i, ((coneStep u ^ q) x).2 i = 0 := fun i => coneStep_pow_snd u q x i (by omega)
  rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply]
  generalize (coneStep u ^ q) x = y at h ⊢
  simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [h]
  · simp [h]

/-- The iterates of the diagonal differential are those of the components. -/
theorem coneDiag_pow (M N : Mod A) (j : ℕ) (x : N.carrier × (Fin (p - 1) → M.carrier)) :
    (coneDiag M N ^ j) x = ((N.d ^ j) x.1, fun i => (M.d ^ j) (x.2 i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [coneDiag, LinearMap.prodMap_apply, pow_succ', Module.End.mul_apply]
    rfl

/-- The pieces of the cone: `∂ⁱ ⊗ m` has the degree of `m` lowered by `(p - 1 - i) δ`. -/
def coneGrading (M N : Mod A) (e : ℤ) :
    Submodule k (N.carrier × (Fin (p - 1) → M.carrier)) :=
  (N.grading e).prod (Submodule.pi Set.univ fun i : Fin (p - 1) =>
    M.grading (e + ((p : ℤ) - 1 - i) * δ))

/-- The cone is the direct sum of its pieces. -/
theorem isInternal_coneGrading (M N : Mod A) : DirectSum.IsInternal (coneGrading M N) := by
  classical
  obtain ⟨hNi, hNt⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
  obtain ⟨hMi, hMt⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun e => Submodule.disjoint_def.2 fun x hx hx' => ?_) (eq_top_iff.2 fun x _ => ?_)
  · obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
    refine Prod.ext ?_ (funext fun i => ?_)
    · refine Submodule.disjoint_def.1 (hNi e) _ h₁ ?_
      have hle : (⨆ (j) (_ : j ≠ e), coneGrading M N j) ≤
          (⨆ (j) (_ : j ≠ e), N.grading j).comap (LinearMap.fst k _ _) :=
        iSup₂_le fun j hj y hy =>
          le_iSup₂ (f := fun j (_ : j ≠ e) => N.grading j) j hj (Submodule.mem_prod.1 hy).1
      exact hle hx'
    · refine Submodule.disjoint_def.1 (hMi (e + ((p : ℤ) - 1 - i) * δ)) _
        (Submodule.mem_pi.1 h₂ i (Set.mem_univ i)) ?_
      have hle : (⨆ (j) (_ : j ≠ e), coneGrading M N j) ≤
          (⨆ (j) (_ : j ≠ e + ((p : ℤ) - 1 - i) * δ), M.grading j).comap
            ((LinearMap.proj i).comp (LinearMap.snd k _ _)) :=
        iSup₂_le fun j hj y hy =>
          le_iSup₂ (f := fun j (_ : j ≠ e + ((p : ℤ) - 1 - i) * δ) => M.grading j)
            (j + ((p : ℤ) - 1 - i) * δ) (by omega)
            (Submodule.mem_pi.1 (Submodule.mem_prod.1 hy).2 i (Set.mem_univ i))
      exact hle hx'
  · have hx : x = LinearMap.inl k N.carrier (Fin (p - 1) → M.carrier) x.1 +
        ∑ i, LinearMap.inr k N.carrier (Fin (p - 1) → M.carrier) (Pi.single i (x.2 i)) := by
      rw [← map_sum, Finset.univ_sum_single]
      simp
    rw [hx]
    refine add_mem ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · refine Submodule.iSup_induction _ (motive := fun n => LinearMap.inl k _ _ n ∈ _)
        (hNt ▸ Submodule.mem_top : x.1 ∈ ⨆ e, N.grading e)
        (fun e n hn => Submodule.mem_iSup_of_mem e ?_) (by simp only [map_zero, zero_mem]) fun a b ha hb => ?_
      · exact Submodule.mem_prod.2 ⟨hn, by simp⟩
      · simpa using add_mem ha hb
    · refine Submodule.iSup_induction _
        (motive := fun m => LinearMap.inr k N.carrier _ (Pi.single i m) ∈ _)
        (hMt ▸ Submodule.mem_top : x.2 i ∈ ⨆ e, M.grading e)
        (fun e m hm => Submodule.mem_iSup_of_mem (e - ((p : ℤ) - 1 - i) * δ) ?_)
        (by simp only [Pi.single_zero, map_zero, zero_mem])
        fun a b ha hb => ?_
      · refine Submodule.mem_prod.2 ⟨by simp, Submodule.mem_pi.2 fun j _ => ?_⟩
        rcases eq_or_ne j i with rfl | hj
        · simpa using hm
        · simp [hj]
      · simpa [Pi.single_add, map_add] using add_mem ha hb

variable [Fact p.Prime] [CharP k p]

/-- The cone of a morphism `u : M → N` of p-DG modules, the push-out of `u` along the embedding
`M → H ⊗ M`, `m ↦ ∂^(p-1) ⊗ m`: on `N × (Fin (p - 1) → M)`, whose component `i` stands for
`∂ⁱ ⊗ M`, the differential is that of each component plus the step `∂ⁱ ⊗ m ↦ ∂ⁱ⁺¹ ⊗ m`, with
`∂^(p-1) ⊗ m` read as `u m`.

See more: khovanov-qi-approach-categorification-some p.15
Convention: `H ⊗ M` is shifted so that the embedding has degree zero, as in the source's `(H ⊗ M){2 - 2p}`; the component `i` has its degrees lowered by `(p - 1 - i) δ`. -/
def cone (u : M ⟶ N) : Mod A where
  carrier := N.carrier × (Fin (p - 1) → M.carrier)
  grading := coneGrading M N
  d := coneDiag M N + coneStep u
  isInternal := isInternal_coneGrading M N
  smul_mem i j a x ha hx := by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
    refine Submodule.mem_prod.2 ⟨N.smul_mem ha h₁, Submodule.mem_pi.2 fun l _ => ?_⟩
    have := M.smul_mem ha (Submodule.mem_pi.1 h₂ l (Set.mem_univ l))
    rwa [← add_assoc] at this
  map_mem e x hx := by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
    have hm := fun l => Submodule.mem_pi.1 h₂ l (Set.mem_univ l)
    refine add_mem (Submodule.mem_prod.2 ⟨N.map_mem e _ h₁, Submodule.mem_pi.2 fun l _ => ?_⟩)
      (Submodule.mem_prod.2 ⟨?_,
        Submodule.mem_pi.2 fun l _ => ?_⟩)
    · have := M.map_mem _ _ (hm l)
      rwa [add_right_comm] at this
    · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun l _ => ?_
      split_ifs with h
      · have hl : (l : ℤ) + 2 = p := by omega
        have := u.map_mem _ _ (hm l)
        rwa [show e + ((p : ℤ) - 1 - l) * δ = e + δ by rw [← hl]; ring] at this
      · exact zero_mem _
    · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · exact zero_mem _
      · have := hm ⟨l - 1, by omega⟩
        rwa [show e + ((p : ℤ) - 1 - ((l - 1 : ℕ) : ℤ)) * δ = e + δ + ((p : ℤ) - 1 - l) * δ by
          rw [Nat.cast_sub (by omega : 1 ≤ (l : ℕ))]; push_cast; ring] at this
  leibniz a x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [LinearMap.add_apply, coneDiag, coneStep, LinearMap.prodMap_apply, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, LinearMap.coe_mk, AddHom.coe_mk, N.leibniz, Pi.smul_apply,
        map_smul, smul_add, Finset.smul_sum, smul_ite, smul_zero]
      abel
    · simp only [LinearMap.add_apply, coneDiag, coneStep, LinearMap.prodMap_apply, Prod.smul_fst,
        Prod.smul_snd, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply, Pi.add_apply, M.leibniz,
        smul_add, smul_dite, smul_zero]
      abel
  pow_eq_zero := by
    obtain ⟨r, hr⟩ := (commute_coneDiag_coneStep u).exists_add_pow_prime_eq (Fact.out : p.Prime)
    rw [hr, coneStep_pow u (Fact.out : p.Prime).one_le, add_zero,
      show (p : Module.End k (N.carrier × (Fin (p - 1) → M.carrier))) = 0 by
        rw [← map_natCast (algebraMap k (Module.End k (N.carrier × (Fin (p - 1) → M.carrier)))),
          CharP.cast_eq_zero, map_zero],
      zero_mul, zero_mul, zero_mul, add_zero]
    exact LinearMap.ext fun x => by
      simp [coneDiag_pow, N.pow_eq_zero, M.pow_eq_zero]
      rfl

end Mod

end PDG
