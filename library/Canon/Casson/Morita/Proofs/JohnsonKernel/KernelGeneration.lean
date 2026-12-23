/-
The kernel of the action on the classes dies with its part in the group of the pushes.
-/
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushProduct
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.FixingGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.GenusOne
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.PushClass
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdBracket

/-!
# What generates the kernel of the action on the classes

A quotient of the stabiliser of the surface word in which the twists of blocks and the elements of
the group of the pushes that act trivially on the classes die, and which loses nothing of the
action, kills everything acting trivially on the classes.  The inner automorphisms die, since the
push of a loop over all handles is in the group of the pushes; the group fixing `a 0` follows by
induction on the genus, and the edge system does the rest.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_realises_eq_one`
* `FiniteTypeFoundations.JohnsonKernel.map_eq_one_of_pushGroup`
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut Vec cl blockTwist classMatrix)

variable {g n : ℕ}

/-- An automorphism inner modulo the surface word acts trivially on the classes. -/
theorem homologyHom_realises {θ : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : Realises θ w) : homologyHom g θ = 1 := by
  let c : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Vec g) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (cl x)) fun x y => by simp
  have hle : wordClosure g ≤ c.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
      simp [c, MoritaCore.cl_surfaceRelator])))
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨x, rfl⟩ := MoritaCore.exists_cl_eq v
  have h : cl ((w * x * w⁻¹)⁻¹ * (θ : Aut g) x) = 0 :=
    Multiplicative.ofAdd.injective (MonoidHom.mem_ker.1 (hle (hw x)))
  rw [homologyHom_apply, ← MoritaCore.cl_apply]
  show _ = cl x
  simp only [MoritaCore.cl_mul, MoritaCore.cl_inv] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- **The inner automorphisms die** where the twists of blocks and the part of the group of the
pushes acting trivially on the classes die. -/
theorem map_realises_eq_one {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)
    (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) (hker : π.ker ≤ (homologyHom (n + 2)).ker)
    (hY : ∀ u ∈ pushGroup n, homologyHom (n + 2) u = 1 → π u = 1) (θ : wordStabilizer (n + 2))
    (w : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))) (hw : Realises θ w) : π θ = 1 := by
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n)
  set u := alpha 0 ^ (2 * n + 1) *
    (List.ofFn fun k : Fin (n + 1) => pushCommutator (n := n) k).prod * alpha 0
  have hu : u ∈ pushGroup n := by
    refine mul_mem (mul_mem (pow_mem hx _) (Subgroup.list_prod_mem _ fun a ha => ?_)) hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨hA, hB⟩ := hm k (Nat.le_of_lt_succ k.2)
    exact mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA
  have hπu : π (handlePush (n + 1) * alpha 0) = π u := by
    simp only [u, map_mul, map_pow, map_handlePush_eq n π hπ]
  have hu1 : homologyHom (n + 2) u = 1 := by
    have h1 : handlePush (n + 1) * alpha 0 * u⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, hπu]
    have h2 := MonoidHom.mem_ker.1 (hker h1)
    rw [map_mul, map_inv, homologyHom_realises (realises_handlePush (n + 1)), one_mul,
      inv_eq_one] at h2
    exact h2
  have ha : genA 0 ∈ realisedWords π.ker := by
    simpa using inv_mem (show (genA 0)⁻¹ ∈ realisedWords π.ker from
      ⟨_, MonoidHom.mem_ker.2 (hπu.trans (hY u hu hu1)), realises_handlePush (n + 1)⟩)
  obtain ⟨α, hα, hαw⟩ : w ∈ realisedWords π.ker := realisedWords_eq_top ha ▸ trivial
  have htriv : ∀ z, ((α⁻¹ * θ : wordStabilizer (n + 2)) : Aut (n + 2)) z * z⁻¹ ∈
      wordClosure (n + 2) := fun z => by
    have h := mk_apply_congr α⁻¹ ((realises_iff.1 hw z).trans (realises_iff.1 hαw z).symm)
    rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one,
      Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    exact h
  obtain ⟨j, hj⟩ := mem_zpowers_relatorConj_of_trivial (by omega) _ htriv
  have e := congrArg π hj
  rw [map_zpow, ← MoritaCore.blockTwist_self, hπ, one_zpow, map_mul, map_inv,
    MonoidHom.mem_ker.1 hα, inv_one, one_mul] at e
  exact e.symm

/-- **The kernel of the action dies with its part in the group of the pushes.** -/
theorem map_eq_one_of_pushGroup : ∀ (n : ℕ) {G : Type*} [Group G]
    (π : wordStabilizer (n + 2) →* G), (∀ p h hph, π (blockTwist p h hph) = 1) →
    π.ker ≤ (homologyHom (n + 2)).ker →
    (∀ u ∈ pushGroup n, homologyHom (n + 2) u = 1 → π u = 1) →
    ∀ θ, homologyHom (n + 2) θ = 1 → π θ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ π hπ hker hY θ hθ
  have hinner := map_realises_eq_one π hπ hker hY
  have hfix : ∀ ψ ∈ fixingGroup n, homologyHom (n + 2) ψ = 1 → π ψ = 1 := by
    intro ψ hψ h1
    obtain ⟨φ, hφ, u, hu, rfl⟩ := exists_eq_tail_mul hψ
    have hφ1 : homologyHom (n + 1) φ = 1 := LinearEquiv.ext fun v => by
      have h := LinearEquiv.congr_fun h1 (withHandle 0 0 v)
      rw [homologyHom_mul_apply,
        show homologyHom (n + 2) u (withHandle 0 0 v) = _ from (homologyHom_pushGroup hu).2.2 v,
        homologyHom_tail] at h
      exact (withHandle_inj h).2.2
    have htail : homologyHom (n + 2) (tail (n + 1) φ) = 1 := LinearEquiv.ext fun x => by
      obtain ⟨p, q, v, rfl⟩ := exists_withHandle x
      rw [homologyHom_tail, hφ1]
      rfl
    rw [map_mul, htail, one_mul] at h1
    rw [map_mul, hY u hu h1, mul_one]
    have hπ' : ∀ p h hph, (π.comp (tail (n + 1))) (blockTwist p h hph) = 1 := fun p h hph => by
      rw [MonoidHom.comp_apply, tail_exchange_blockTwist.2, hπ]
    rcases n with _ | m
    · have hM : classMatrix (φ : Aut 1) = 1 := Matrix.ext_of_mulVec_single fun a => by
        rw [← homologyHom_apply, hφ1, Matrix.one_mulVec]
        rfl
      obtain ⟨j, hj⟩ := mem_zpowers_relatorConj_of_classMatrix_eq_one hφ hM
      have e := congrArg (π.comp (tail 1)) hj
      rw [map_zpow, ← MoritaCore.blockTwist_self, hπ', one_zpow] at e
      exact e.symm
    · refine ih m (Nat.lt_succ_self m) (π.comp (tail (m + 2))) hπ' (fun x hx => ?_)
        (fun v hv hv1 => ?_) φ hφ1
      · have h := MonoidHom.mem_ker.1 (hker (MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hx)))
        refine MonoidHom.mem_ker.2 (LinearEquiv.ext fun v => ?_)
        have h' := LinearEquiv.congr_fun h (withHandle 0 0 v)
        rw [homologyHom_tail] at h'
        exact (withHandle_inj h').2.2
      · have hmem := exchange_inv_conj_tail_mem hv
        have h1' : homologyHom (m + 3) (tail (m + 2) v) = 1 := LinearEquiv.ext fun x => by
          obtain ⟨p, q, z, rfl⟩ := exists_withHandle x
          rw [homologyHom_tail, hv1]
          rfl
        have h := hY _ hmem (by rw [map_mul, map_mul, map_inv, h1', mul_one, inv_mul_cancel])
        rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, right_eq_mul] at h
        exact h
  let ρ := π.rangeRestrict
  exact congrArg Subtype.val (map_eq_one_of_fixing ρ π.rangeRestrict_surjective
    (fun x hx => hker (MonoidHom.mem_ker.2 (congrArg Subtype.val (MonoidHom.mem_ker.1 hx))))
    (fun p h hph => Subtype.ext (hπ p h hph)) (fun θ w hw => Subtype.ext (hinner θ w hw))
    (fun ψ hψ h => Subtype.ext (hfix ψ hψ h)) hθ)

end FiniteTypeFoundations.JohnsonKernel
