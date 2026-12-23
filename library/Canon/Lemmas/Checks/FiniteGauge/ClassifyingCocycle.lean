/-
Every cohomology class on the base of a universal bundle is the class of a group cocycle.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.EilenbergMacLane.Cochain
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.HomotopyGroup.Contractible
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Singular cocycles of a classifying space are group cocycles

Finite gauge theory starts from a singular cocycle `α` on the base `B` of a universal principal
`Γ`-bundle `E`.  The library starts from a cocycle `ω` of the group `Γ` instead, which the
transports of `E` turn into a singular cocycle of `B`.  Nothing is lost: every singular cocycle of
positive degree on `B`, with values in any commutative group, differs from the cocycle of some `ω`
by a coboundary.

The space `B` is aspherical with fundamental group `Γ`, so the nerve of `Γ` has a realisation by
singular simplices of `B` and every singular simplex is homotopic to the realisation of its edges
(`EilenbergMacLane.exists_realization`, `EilenbergMacLane.exists_homotopy`); `ω` is the restriction
of `α` to the realisation.

## Main results

* `Checks.GaugeTheory.exists_isMulCocycleOf`: the same for any path transport on an aspherical
  space which identifies the group with the fundamental group.
* `Checks.GaugeTheory.exists_groupCocycle`: singular cocycles on the base of a universal bundle.
-/

universe u

open AlgebraicTopology CategoryTheory EilenbergMacLane FiniteGauge groupCohomology Simplicial
open SingularSimplex

noncomputable section

namespace Checks.GaugeTheory

section Transport

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {G : Type u} [Group G]
  {τ : PathTransport X G} {A : Type u} [CommGroup A]

/-- **Singular cocycles of an aspherical space are group cocycles up to coboundaries.**  Let a path
transport with values in `G` separate the homotopy classes of paths and take every value on the
loops at a point, and let the higher homotopy groups of the space be trivial.  Then every singular
cocycle of positive degree is the cocycle that the path transport makes of a group cocycle `ω`, plus
a coboundary. -/
theorem exists_isMulCocycleOf
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
    {x₀ : X} (hsurj : ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g)
    (hπ : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x)) {n : ℕ}
    {φ : singularCochain X (Additive A) (n + 1)}
    (hφ : singularCoboundary ℤ X (Additive A) (n + 1) φ = 0) :
    ∃ ω : (Fin (n + 1) → G) → A, IsMulCocycleOf (1 : G →* MulAut A) ω ∧
      ∃ β : singularCochain X (Additive A) n,
        φ = τ.cochain ω + singularCoboundary ℤ X (Additive A) n β := by
  obtain ⟨R, hR0, hR, hface⟩ := exists_realization hinj hsurj hπ
  obtain ⟨H, hH, hHface⟩ := exists_homotopy hinj hsurj hπ hR0 hR hface
  let _ : Module ℤᵐᵒᵖ (Additive A) := Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom
  have _ : IsCentralScalar ℤ (Additive A) := ⟨fun _ _ => rfl⟩
  let k := TrivSqZeroExt ℤ (Additive A)
  let i : Additive A →+ k := (TrivSqZeroExt.inrHom ℤ (Additive A)).toAddMonoidHom
  let p : k →+ Additive A := (TrivSqZeroExt.sndHom ℤ (Additive A)).toAddMonoidHom
  have hφ' : singularCoboundary k X k (n + 1) (fun s => i (φ s)) = 0 := funext fun s => by
    have h := congrArg i (congrFun hφ s)
    rw [singularCoboundary_apply_eq_sum, map_sum] at h
    simp only [map_zsmul] at h
    exact h.trans (map_zero i)
  have h := coboundary_homotopyOperator_add hH hHface (fun s => i (φ s))
  rw [hφ', map_zero, add_zero] at h
  have hβ : φ = τ.cochain (fun g => (φ (ofMap (R (n + 1) (Fin.partialProd g)))).toMul) +
      singularCoboundary ℤ X (Additive A) n
        (fun s => -p (homotopyOperator k H n (fun s => i (φ s)) s)) := funext fun s => by
    have h' := congrArg p (congrFun h s)
    rw [singularCoboundary_apply_eq_sum, map_sum, Pi.sub_apply, map_sub] at h'
    simp only [map_zsmul] at h'
    rw [Pi.add_apply, singularCoboundary_apply_eq_sum]
    simp only [smul_neg, Finset.sum_neg_distrib]
    rw [h']
    change φ s = φ _ + -(φ _ - φ s)
    abel
  refine ⟨_, fun x => ?_, _, hβ⟩
  have h0 := congrArg (singularCoboundary ℤ X (Additive A) (n + 1)) hβ
  rw [hφ, map_add, singularCoboundary_sq_apply, add_zero, τ.singularCoboundary_cochain] at h0
  have h1 := congrFun h0 (ofMap (R (n + 2) (Fin.partialProd x)))
  rw [τ.cochain_apply] at h1
  simp only [(hR (n + 2)).edge, Fin.partialProd_right_inv] at h1
  exact (congrArg Additive.toMul h1).symm

end Transport

section Universal

variable {Γ B : Type u} [Group Γ] [TopologicalSpace B] (E : PrincipalBundleB Γ B)
  [ContractibleSpace E.TotalSpace] (T : ∀ b, E.proj ⁻¹' {b})

/-- In the base of a universal bundle, two paths with the same ends and the same transport are
homotopic: the total space is simply connected. -/
theorem homotopic_of_transport_eq {x y : B} (γ γ' : Path x y)
    (h : E.transport T γ = E.transport T γ') : γ.Homotopic γ' := by
  have key : ∀ l : Path x x, E.transport T l = 1 → l.Homotopic (Path.refl x) := fun l hl => by
    have h1 : E.isQuotientCoveringMap.isCoveringMap.monodromy (.mk l) (T x) =
        E.isQuotientCoveringMap.isCoveringMap.monodromy (.mk (Path.refl x)) (T x) := by
      refine Subtype.ext ?_
      have e1 := E.op_transport_smul_monodromy T l
      have e2 := E.op_transport_smul_monodromy T (Path.refl x)
      rw [hl, MulOpposite.op_one, one_smul] at e1
      rw [E.transport_refl, MulOpposite.op_one, one_smul] at e2
      exact e1.trans e2.symm
    exact Quotient.exact
      (E.isQuotientCoveringMap.isCoveringMap.monodromy_injective_of_simplyConnected (T x) h1)
  have h1 := key (γ.trans γ'.symm) (by
    have h2 := E.transport_trans T γ' γ'.symm
    rw [E.transport_eq_of_homotopic T ⟨(Path.Homotopy.reflTransSymm γ').symm⟩,
      E.transport_refl] at h2
    rw [E.transport_trans, h, ← h2])
  have h2 : ((γ.trans γ'.symm).trans γ').Homotopic γ' :=
    (h1.hcomp (Path.Homotopic.refl γ')).trans ⟨Path.Homotopy.reflTrans γ'⟩
  have h3 : (γ.trans (γ'.symm.trans γ')).Homotopic γ :=
    ((Path.Homotopic.refl γ).hcomp ⟨(Path.Homotopy.reflSymmTrans γ').symm⟩).trans
      ⟨Path.Homotopy.transRefl γ⟩
  exact h3.symm.trans (Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ h2)

/-- In the base of a universal bundle, every element of the group is the transport along a loop at
any given point: the total space is path connected. -/
theorem exists_transport_eq (x : B) (g : Γ) : ∃ γ : Path x x, E.transport T γ = g := by
  obtain ⟨γ, hγ⟩ := E.isQuotientCoveringMap.isCoveringMap.monodromy_surjective_of_pathConnected
    (T x) ⟨MulOpposite.op g⁻¹ • (T x : E.TotalSpace),
      (E.isQuotientCoveringMap.map_smul _).trans (T x).2⟩
  induction γ using Quotient.inductionOn with | _ γ =>
  refine ⟨γ, (E.transport_eq_iff T γ g).2 ?_⟩
  refine (congrArg (fun e : E.proj ⁻¹' {x} => MulOpposite.op g • (e : E.TotalSpace)) hγ).trans ?_
  rw [smul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]

/-- **Every singular cocycle on the base of a universal bundle is cohomologous to the cocycle of a
group cocycle**, for every choice `T` of a point in every fibre of the universal bundle. -/
theorem exists_groupCocycle {A : Type u} [CommGroup A] {n : ℕ}
    {α : singularCochain B (Additive A) (n + 1)}
    (hα : singularCoboundary ℤ B (Additive A) (n + 1) α = 0) :
    ∃ ω : (Fin (n + 1) → Γ) → A, IsMulCocycleOf (1 : Γ →* MulAut A) ω ∧
      ∃ β : singularCochain B (Additive A) n,
        α = E.transportCochain T ω + singularCoboundary ℤ B (Additive A) n β := by
  have hs := E.isQuotientCoveringMap.surjective
  have _ : PathConnectedSpace B := hs.pathConnectedSpace E.isQuotientCoveringMap.continuous
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B)
  refine exists_isMulCocycleOf (τ := E.toPathTransport T) (x₀ := x₀)
    (fun x y γ γ' h => homotopic_of_transport_eq E T γ γ' h)
    (exists_transport_eq E T x₀) (fun x n hn => ?_) hα
  obtain ⟨e, rfl⟩ := hs x
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : Nonempty (Fin n) := inferInstance
  exact E.isQuotientCoveringMap.isCoveringMap.subsingleton_homotopyGroup_base e
    (HomotopyGroup.subsingleton_of_contractibleSpace e)

end Universal

end Checks.GaugeTheory
