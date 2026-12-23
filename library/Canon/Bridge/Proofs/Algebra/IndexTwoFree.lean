import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Index two subgroups of free groups

The kernel of a non-trivial homomorphism of a free group on `n` generators to the group of order
two is free on `2 n - 1` generators: for a generator `s` outside the kernel it is free on `s ^ 2`,
on the other generators corrected by `s` and on their conjugates by `s`.

## Main results

* `FreeGroup.nonempty_ker_mulEquiv`.
-/

noncomputable section

namespace FreeGroup.IndexTwo

variable {ι : Type*} [DecidableEq ι] (i₀ : ι)

/-- The generators of the subgroup: two for each generator but one, and one more. -/
abbrev Gen := ({i : ι // i ≠ i₀} × Bool) ⊕ Unit

/-- Right multiplication by a generator, on the two cosets. -/
def rightMul (i : ι) : Equiv.Perm (Bool × FreeGroup (Gen i₀)) :=
  if h : i = i₀ then
    { toFun := fun p => if p.1 then (false, p.2 * of (Sum.inr ())) else (true, p.2)
      invFun := fun p => if p.1 then (false, p.2) else (true, p.2 * (of (Sum.inr ()))⁻¹)
      left_inv := by rintro ⟨(_ | _), k⟩ <;> simp
      right_inv := by rintro ⟨(_ | _), k⟩ <;> simp }
  else
    { toFun := fun p => (p.1, p.2 * of (Sum.inl (⟨i, h⟩, p.1)))
      invFun := fun p => (p.1, p.2 * (of (Sum.inl (⟨i, h⟩, p.1)))⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

/-- The action on the two cosets. -/
def action : FreeGroup ι →* Equiv.Perm (Bool × FreeGroup (Gen i₀)) :=
  lift fun i => (rightMul i₀ i)⁻¹

/-- The action from the right. -/
def act (g : FreeGroup ι) (p : Bool × FreeGroup (Gen i₀)) : Bool × FreeGroup (Gen i₀) :=
  action i₀ g⁻¹ p

/-- The generators of the subgroup as elements of the free group. -/
def inclusion : FreeGroup (Gen i₀) →* FreeGroup ι :=
  lift (Sum.elim (fun a => if a.2 then of i₀ * of a.1.1 * (of i₀)⁻¹ else of a.1.1)
    fun _ => of i₀ * of i₀)

/-- The element that a point of the two cosets stands for. -/
def value (p : Bool × FreeGroup (Gen i₀)) : FreeGroup ι :=
  inclusion i₀ p.2 * if p.1 then of i₀ else 1

theorem act_one (p : Bool × FreeGroup (Gen i₀)) : act i₀ 1 p = p := by simp [act]

theorem act_mul (g h : FreeGroup ι) (p : Bool × FreeGroup (Gen i₀)) :
    act i₀ (g * h) p = act i₀ h (act i₀ g p) := by
  simp [act, mul_inv_rev, Equiv.Perm.mul_apply]

theorem act_of (i : ι) (p : Bool × FreeGroup (Gen i₀)) :
    act i₀ (of i) p = rightMul i₀ i p := by
  simp [act, action]

theorem act_inv_act (g : FreeGroup ι) (p : Bool × FreeGroup (Gen i₀)) :
    act i₀ g (act i₀ g⁻¹ p) = p := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem value_act (g : FreeGroup ι) :
    ∀ p, value i₀ (act i₀ g p) = value i₀ p * g := by
  induction g using FreeGroup.induction_on with
  | C1 => intro p; simp [act_one]
  | of i =>
    rintro ⟨c, k⟩
    rw [act_of]
    by_cases h : i = i₀
    · subst h
      cases c <;> simp [rightMul, value, inclusion, mul_assoc]
    · cases c <;> simp [rightMul, h, value, inclusion, mul_assoc]
  | inv_of i hi =>
    intro p
    have h := hi (act i₀ (of i)⁻¹ p)
    rw [act_inv_act] at h
    exact (mul_inv_eq_iff_eq_mul.2 h).symm
  | mul g h hg hh =>
    intro p
    rw [act_mul, hh, hg, mul_assoc]

theorem act_inclusion (k : FreeGroup (Gen i₀)) :
    ∀ l, act i₀ (inclusion i₀ k) (false, l) = (false, l * k) := by
  induction k using FreeGroup.induction_on with
  | C1 => intro l; simp [act_one]
  | of a =>
    intro l
    have hinv : ∀ q, act i₀ (of i₀)⁻¹ q = (rightMul i₀ i₀).symm q := fun q => by
      simp [act, action]
    rcases a with ⟨⟨j, hj⟩, (_ | _)⟩ | u
    · simp [inclusion, act_of, rightMul, hj]
    · simp [inclusion, act_mul, act_of, hinv, rightMul, hj]
    · simp [inclusion, act_mul, act_of, rightMul]
  | inv_of a ha =>
    intro l
    have h := ha (l * (of a)⁻¹)
    rw [inv_mul_cancel_right] at h
    have h' := congrArg (act i₀ (inclusion i₀ (of a))⁻¹) h
    rw [← act_mul, mul_inv_cancel, act_one] at h'
    rw [_root_.map_inv]
    exact h'.symm
  | mul g h hg hh =>
    intro l
    rw [_root_.map_mul, act_mul, hg, hh, mul_assoc]

theorem injective_inclusion : Function.Injective (inclusion i₀) := fun k k' e => by
  have h := act_inclusion i₀ k 1
  rw [e, act_inclusion] at h
  simpa using (Prod.ext_iff.1 h).2.symm

/-- Change of generators so that all but one lie in the kernel. -/
def adjust (φ : FreeGroup ι →* Multiplicative (ZMod 2)) : FreeGroup ι ≃* FreeGroup ι :=
  MonoidHom.toMulEquiv
    (lift fun j => if j = i₀ ∨ φ (of j) = 1 then of j else of j * of i₀)
    (lift fun j => if j = i₀ ∨ φ (of j) = 1 then of j else of j * (of i₀)⁻¹)
    (FreeGroup.ext_hom _ _ fun j => by
      by_cases h : j = i₀ ∨ φ (of j) = 1 <;> simp [h])
    (FreeGroup.ext_hom _ _ fun j => by
      by_cases h : j = i₀ ∨ φ (of j) = 1 <;> simp [h])

/-- The kernel is the image of the subgroup. -/
theorem ker_eq_range (φ : FreeGroup ι →* Multiplicative (ZMod 2)) (h₀ : φ (of i₀) ≠ 1) :
    φ.ker = ((adjust i₀ φ).toMonoidHom.comp (inclusion i₀)).range := by
  have hne : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = φ (of i₀) := fun x hx =>
    (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) x.toAdd (φ (of i₀)).toAdd hx h₀
  have hsq : φ (of i₀) * φ (of i₀) = 1 :=
    (by decide : ∀ a : ZMod 2, a + a = 0) (φ (of i₀)).toAdd
  set ψ := φ.comp (adjust i₀ φ).toMonoidHom
  have hψ : ∀ j, ψ (of j) = if j = i₀ then φ (of i₀) else 1 := fun j => by
    by_cases hj : j = i₀
    · subst hj; simp [ψ, adjust]
    · by_cases hφ : φ (of j) = 1
      · simp [ψ, adjust, hj, hφ]
      · have hm : φ (of j) * φ (of i₀) = 1 := by rw [hne _ hφ, hsq]
        simp [ψ, adjust, hj, hφ, hm]
  have hincl : ∀ k, ψ (inclusion i₀ k) = 1 := by
    refine fun k => DFunLike.congr_fun (FreeGroup.ext_hom (ψ.comp (inclusion i₀)) 1 ?_) k
    rintro (⟨⟨j, hj⟩, (_ | _)⟩ | u)
    · simp [inclusion, hψ, hj]
    · simp [inclusion, hψ, hj]
    · simp [inclusion, hψ, hsq]
  ext g
  constructor
  · intro hg
    obtain ⟨g, rfl⟩ := (adjust i₀ φ).surjective g
    obtain ⟨⟨c, k⟩, hck⟩ : ∃ p, value i₀ p = g :=
      ⟨act i₀ g (false, 1), by rw [value_act]; simp [value]⟩
    cases c
    · exact ⟨k, by simp [← hck, value]⟩
    · refine absurd ?_ h₀
      have : ψ g = 1 := hg
      rw [← hck] at this
      simpa [value, hincl, hψ] using this
  · rintro ⟨k, rfl⟩
    exact hincl k

end FreeGroup.IndexTwo

namespace FreeGroup

/-- The kernel of a non-trivial homomorphism of a free group on `n` generators to the group of
order two is free on `2 n - 1` generators. -/
theorem nonempty_ker_mulEquiv {n : ℕ} {G : Type*} [Group G] (e : G ≃* FreeGroup (Fin n))
    (φ : G →* Multiplicative (ZMod 2)) (hφ : φ ≠ 1) :
    Nonempty (φ.ker ≃* FreeGroup (Fin (2 * n - 1))) := by
  set ψ := φ.comp e.symm.toMonoidHom with hψ
  obtain ⟨i₀, h₀⟩ : ∃ i, ψ (of i) ≠ 1 := by
    by_contra! h
    refine hφ (MonoidHom.ext fun g => ?_)
    have := DFunLike.congr_fun (FreeGroup.ext_hom ψ 1 h) (e g)
    simpa [hψ] using this
  have hinj : Function.Injective
      ((IndexTwo.adjust i₀ ψ).toMonoidHom.comp (IndexTwo.inclusion i₀)) :=
    (IndexTwo.adjust i₀ ψ).injective.comp (IndexTwo.injective_inclusion i₀)
  have hker : φ.ker.map e.toMonoidHom = ψ.ker := by
    ext g
    simp [hψ]
  have hcard : Fintype.card (IndexTwo.Gen i₀) = 2 * n - 1 := by
    have := i₀.pos
    simp [IndexTwo.Gen]
    omega
  exact ⟨(((e.subgroupMap φ.ker).trans
    (MulEquiv.subgroupCongr (hker.trans (IndexTwo.ker_eq_range i₀ ψ h₀)))).trans
      (MonoidHom.ofInjective hinj).symm).trans
        (freeGroupCongr (Fintype.equivFinOfCardEq hcard))⟩

end FreeGroup
