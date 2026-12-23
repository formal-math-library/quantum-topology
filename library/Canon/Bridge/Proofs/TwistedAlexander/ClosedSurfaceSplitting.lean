/-
A residually finite group cut along a closed surface that satisfies the two conditions has a
finitely generated kernel.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.TwistedAlexander.Detection.Endgame
import Canon.Lemmas.TwistedAlexander.Detection.Splitting
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceGroupCovers
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceRetraction
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs

/-!
# Cutting along a closed surface

Closed surface groups are residually free, hence residually `2`, and their finite covers are
surface groups of positive genus unless the surface is a sphere.  So every such cover retracts,
and when a residually finite group splits along the push-offs of a closed surface group and the
two conditions hold, the kernel of the height is finitely generated.

* `TwistedAlexanderB.Detection.exists_leftInverse_of_closedSurface`
* `TwistedAlexanderB.Detection.IsSplitting.fg_ker_of_closedSurface`
-/

open MonoidAlgebra

namespace TwistedAlexanderB.Detection

/-- The group of a closed surface is residually `2`. -/
theorem exists_isPGroup_apply_ne_one_of_isOfType {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x : S) (a : FundamentalGroup S x) (ha : a ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : FundamentalGroup S x →* P),
      IsPGroup 2 P ∧ σ a ≠ 1 := by
  obtain ⟨e⟩ := hS.nonempty_mulEquiv_surfaceGroup x
  obtain ⟨f, hf⟩ := Canon.SurfaceWord.exists_hom_freeGroup_orientableWord g
    (e.map_ne_one_iff.2 ha)
  obtain ⟨P, _, _, σ, hP, hσ⟩ := exists_isPGroup_apply_ne_one 2 hf
  exact ⟨P, _, inferInstance, (σ.comp f).comp e.toMonoidHom, hP, hσ⟩

/-- **The retraction onto a closed surface group.**  A homomorphism from a group isomorphic to
that of a closed surface has a left inverse if it gives bijections on homomorphisms to finite
solvable groups and satisfies the two conditions at their kernels. -/
theorem exists_leftInverse_of_closedSurface {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x : S) {A B : Type} [Group A] [Group B] [Group.FG B]
    (φ : FundamentalGroup S x ≃* A) (f : A →* B)
    (hbij : ∀ (Q : Type) [Group Q] [Finite Q] [Group.IsSolvable Q],
      Function.Bijective fun β : B →* Q => β.comp f)
    (hcond : ∀ (Q : Type) [Group Q] [Finite Q] [Group.IsSolvable Q] (β : B →* Q),
      f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
        ⁅β.ker, β.ker⁆.comap f ≤ ⁅β.ker.comap f, β.ker.comap f⁆) :
    ∃ r : B →* A, r.comp f = MonoidHom.id A := by
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup
    hS x
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (PresentedGroup {Surface.surfaceRelator 0}) :=
      subsingleton_of_forall_eq 1 fun w =>
        Subgroup.mem_bot.1 (PresentedGroup.generated_by _ ⊥ (fun i => isEmptyElim i) w)
    have : Subsingleton A := (φ.symm.trans e).toEquiv.subsingleton
    exact ⟨1, MonoidHom.ext fun a => Subsingleton.elim _ _⟩
  refine exists_leftInverse_of_surfaceRelator f hbij hcond (e.symm.trans φ) (fun a ha => ?_)
    (fun L _ _ χ => ?_) (mem_augIdeal_pow_of_zsmul_mem_isOfType hS x φ)
    fun L _ _ => exists_dual_pair_of_isOfType hS hg x φ L
  · obtain ⟨P, _, _, σ, hP, hσ⟩ := exists_isPGroup_apply_ne_one_of_isOfType hS x (φ.symm a)
      (φ.symm.map_ne_one_iff.2 ha)
    exact ⟨P, _, inferInstance, σ.comp φ.symm.toMonoidHom, hP, hσ⟩
  · obtain ⟨E, _, _, e', hE, ⟨ψ⟩⟩ := exists_isOfType_mulEquiv_subgroup hS x φ L
    exact exists_lift_int_surface hE e' ψ χ

variable {S : Type} [TopologicalSpace S] {g : ℕ} {π B : Type} [Group π] [Group B] [Group.FG B]
  [Group.ResiduallyFinite π]

/-- One of the two inclusions is bijective. -/
private theorem bijective_left_of_closedSurface (hS : Surface.IsOfType S g 0 0) (s₀ : S)
    (p m : FundamentalGroup S s₀ →* B)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))
    (ι : B →* π) (hι : Function.Injective ι) (t : π)
    (hconj : ∀ a, t * ι (p a) * t⁻¹ = ι (m a)) : Function.Bijective p := by
  obtain ⟨r, hr⟩ := exists_leftInverse_of_closedSurface hS s₀ (MulEquiv.refl _) p
    (fun Q _ _ _ => (TwistedAlexanderB.bijective_comp_of_isSolvable p m h Q).1)
    fun Q _ _ _ β => (TwistedAlexanderB.sup_commutator_eq_top_of_isSolvable p m h β).1
  refine bijective_of_leftInverse p m (exists_isPGroup_apply_ne_one_of_isOfType hS s₀) h ι hι t
    hconj hr fun Q _ _ b₀ g₀ h₀ => ?_
  have hm : ∀ a : b₀.ker.comap p, m a ∈ b₀.ker := fun a => by
    rw [MonoidHom.mem_ker, ← h₀, show b₀ (p a) = 1 from a.2, mul_one, mul_inv_cancel]
  let p' := p.subgroupComap b₀.ker
  let m' : b₀.ker.comap p →* b₀.ker := (m.comp (b₀.ker.comap p).subtype).codRestrict _ hm
  have h' := fun (Q : Type) (_ : Group Q) (_ : Finite Q) (β : b₀.ker →* Q) (g : Q) =>
    TwistedAlexanderB.conditions_restrict_ker p m h b₀ g₀ h₀ m' (fun _ => rfl) β g
  have : (b₀.ker.comap p).FiniteIndex := by rw [MonoidHom.comap_ker]; infer_instance
  obtain ⟨E, _, _, e', hE, ⟨ψ⟩⟩ := exists_isOfType_mulEquiv hS s₀ (b₀.ker.comap p)
  exact exists_leftInverse_of_closedSurface hE e' ψ p'
    (fun Q _ _ _ => (TwistedAlexanderB.bijective_comp_of_isSolvable p' m' h' Q).1)
    fun Q _ _ _ β => (TwistedAlexanderB.sup_commutator_eq_top_of_isSolvable p' m' h' β).1

/-- **The kernel of the height of a group cut along a closed surface is finitely generated** when
the two conditions hold at all homomorphisms of the base to finite groups in which the push-offs
are conjugate. -/
theorem IsSplitting.fg_ker_of_closedSurface (hS : Surface.IsOfType S g 0 0) (s₀ : S)
    {φ : π →* Multiplicative ℤ} {p m : FundamentalGroup S s₀ →* B} {j : B →* π} {t : π}
    (hs : IsSplitting φ p m j t)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆)) :
    φ.ker.FG := by
  have hA := exists_isPGroup_apply_ne_one_of_isOfType hS s₀
  have hι := hs.injective
    (injective_of_bijective_comp p
      (fun Q _ _ _ => (TwistedAlexanderB.bijective_comp_of_isSolvable p m h Q).1) hA)
    (injective_of_bijective_comp m
      (fun Q _ _ _ => (TwistedAlexanderB.bijective_comp_of_isSolvable p m h Q).2) hA)
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup
    hS s₀
  have : Group.FG (FundamentalGroup S s₀) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom.comp (PresentedGroup.mk _))
      (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))
  exact hs.fg_ker (bijective_left_of_closedSurface hS s₀ p m h j hι t hs.conj).2
    (bijective_left_of_closedSurface hS s₀ m p
      (fun H _ _ β g hg => (h H β g⁻¹ fun v => by rw [← hg v]; group).symm)
      j hι t⁻¹ fun v => by rw [← hs.conj v]; group).2

end TwistedAlexanderB.Detection
