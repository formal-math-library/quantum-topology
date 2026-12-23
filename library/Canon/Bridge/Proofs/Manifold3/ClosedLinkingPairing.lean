/-
The nonsingular linking pairing of a closed oriented 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold.LinkingForm
import Canon.Lemmas.Manifold3.LinkingPairingValue
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The linking pairing of a closed oriented 3-manifold

A closed connected oriented 3-manifold has a symmetric linking pairing with trivial radical.
When the first homology is finite the pairing is an isomorphism of the torsion onto its
`ℚ/ℤ`-dual, a finite group of the same order.

* `AddMonoidHom.card_addCircle_rat_dvd`, `AddMonoidHom.card_addCircle_rat_le`: the size of the
  `ℚ/ℤ`-dual.
* `AddMonoidHom.bijective_of_forall_eq_zero`: trivial radical and finiteness give a bijection
  onto the dual.
* `Manifold3.exists_isLinkingPairing_of_closed`: the linking pairing of a closed manifold over
  `ℝ^3`.
-/

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory AlgebraicTopology

noncomputable section

/-- The number of homomorphisms of a finite abelian group to `ℚ/ℤ` divides its order. -/
theorem AddMonoidHom.card_addCircle_rat_dvd (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (A →+ AddCircle (1 : ℚ)) ∧ Nat.card (A →+ AddCircle (1 : ℚ)) ∣ Nat.card A := by
  cases nonempty_fintype A
  let e : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) := QuotientAddGroup.map _ _
    (Rat.castHom ℝ).toAddMonoidHom fun x hx => by
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨z, by simp⟩
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).1 hx
      rw [zsmul_one] at hz
      exact (AddCircle.coe_eq_zero_iff _).2
        ⟨z, by rw [zsmul_one]; exact Rat.cast_injective (α := ℝ) (by simpa using hz)⟩
  let E : (A →+ AddCircle (1 : ℚ)) →+ AddChar A ℂ := AddMonoidHom.mk' (fun f =>
    { toFun := fun a => (AddCircle.toCircle (e (f a)) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [AddCircle.toCircle_add] }) fun f g => by
    ext a
    simp [AddCircle.toCircle_add, AddChar.add_apply]
  have hE : Function.Injective E := fun f g hfg => AddMonoidHom.ext fun a =>
    he (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective (DFunLike.congr_fun hfg a)))
  refine ⟨Finite.of_injective E hE, (AddSubgroup.card_dvd_of_injective E hE).trans ?_⟩
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

/-- A finite abelian group has no more homomorphisms to `ℚ/ℤ` than elements. -/
theorem AddMonoidHom.card_addCircle_rat_le (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (A →+ AddCircle (1 : ℚ)) ∧ Nat.card (A →+ AddCircle (1 : ℚ)) ≤ Nat.card A :=
  (AddMonoidHom.card_addCircle_rat_dvd A).imp_right (Nat.le_of_dvd Nat.card_pos)

/-- A map with trivial kernel from a finite abelian group into its `ℚ/ℤ`-dual is bijective. -/
theorem AddMonoidHom.bijective_of_forall_eq_zero {A : Type*} [AddCommGroup A] [Finite A]
    (l : A →+ A →+ AddCircle (1 : ℚ)) (h : ∀ a, (∀ b, l a b = 0) → a = 0) :
    Function.Bijective l := by
  have hl : Function.Injective l := (injective_iff_map_eq_zero l).2 fun a ha =>
    h a fun b => by rw [ha, AddMonoidHom.zero_apply]
  obtain ⟨hfin, hle⟩ := AddMonoidHom.card_addCircle_rat_le A
  exact (Nat.bijective_iff_injective_and_card l).2
    ⟨hl, (Nat.card_le_card_of_injective l hl).antisymm hle⟩

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- A closed connected oriented 3-manifold over `ℝ^3` has a symmetric linking pairing with
trivial radical. -/
theorem exists_isLinkingPairing_of_closed (o : Manifold.Orientation (𝓡 3) M) :
    ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
      IsLinkingPairing o l ∧ (∀ a b, l a b = l b a) ∧ (∀ a, (∀ b, l a b = 0) → a = 0) ∧
        ∀ a b, Manifold.IsLinkingValue o a.1 b.1 (l a b) := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := inferInstanceAs (ConnectedSpace M)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) B.carrier
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : ConnectedSpace B.toOther.carrier := inferInstanceAs (ConnectedSpace M)
  obtain ⟨L, N, hN, hMN⟩ := Canon.lickorish_wallace_proved B.toOther
  have hp : B.toOther.IsPresentedBy L := ⟨N, hN, hMN.symm⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B.carrier)
  obtain ⟨ψ, hψ, hker, ⟨lk, hlk⟩, hval⟩ := hp.exists_linkingForm x₀
  let Φ : Canon.AbelianizedFundamentalGroup B.carrier x₀ ≃+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    Canon.abelianizedHomologyEquiv x₀
  let g : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
      Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup B.carrier x₀) :=
    AddMonoidHom.mk' (fun a => ⟨Φ.symm a.1, by
      obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 a.2
      exact ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩,
        show k • Φ.symm a.1 = 0 from
          (map_zsmul Φ.symm k a.1).symm.trans (by rw [hka, map_zero])⟩⟩)
      fun a b => Subtype.ext (map_add Φ.symm _ _)
  let l := (lk.comp g).compl₂ g
  have hlv : ∀ a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      Manifold.IsLinkingValue o (a : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) b (l a b) := fun a b => by
    have h := (Canon.isLinkingValue_iff (M := B) hlk (g a) (g b) _).2 rfl
    rw [show Canon.abelianizedHomologyEquiv x₀ (g a).1 = (a :
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) from Φ.apply_symm_apply _,
      show Canon.abelianizedHomologyEquiv x₀ (g b).1 = (b :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) from Φ.apply_symm_apply _] at h
    exact h
  have hl : IsLinkingPairing o l := isLinkingPairing_of_isLinkingValue hlv
  have hsymm : ∀ a b, l a b = l b a := fun a b =>
    hl.apply_eq ((Manifold.isLinkingValue_iff_swap o _ _ _).1 (hlv b a))
  refine ⟨l, hl, hsymm, fun a ha => ?_, hlv⟩
  obtain ⟨x, hx⟩ := hψ (g a).1
  obtain ⟨⟨k, hk⟩, hka⟩ := (g a).2
  obtain ⟨u, hu⟩ := (hker (k • x)).1 (by rw [map_zsmul, hx]; exact hka)
  have hzero : ψ x = 0 := by
    refine Canon.eq_zero_of_forall_dvd L.isSymm_linkingMatrix hψ hker
      (nonZeroDivisors.ne_zero hk) hu fun y w n hn hw => ?_
    have hy : n • ψ y = 0 := by rw [← map_zsmul, ← hw]; exact (hker _).2 ⟨w, rfl⟩
    let b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
      ⟨Φ (ψ y), isOfFinAddOrder_iff_zsmul_eq_zero.2
        ⟨n, hn, by rw [← map_zsmul Φ, hy, map_zero]⟩⟩
    have hgb : ψ y = (g b).1 := (Φ.symm_apply_apply _).symm
    have h0 : lk (g b) (g a) = 0 := (hsymm b a).trans (ha b)
    rw [hval lk hlk (g b) (g a) y x u k hgb hx (nonZeroDivisors.ne_zero hk) hu,
      AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    refine ⟨-z, ?_⟩
    rw [zsmul_one, eq_div_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hk))] at hz
    rw [dotProduct_comm]
    exact_mod_cast show ((y ⬝ᵥ u : ℤ) : ℚ) = k * (-z : ℤ) by push_cast at hz ⊢; linarith
  refine Subtype.ext (Φ.symm.injective ?_)
  exact ((map_zero Φ.symm).trans (hzero.symm.trans hx)).symm

end Manifold3

end
