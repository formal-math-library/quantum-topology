import Canon.FoamCategories.Webster.Proofs.CupFirst.Kernel
import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleProjective
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Modules induced from the box and the strands beside it are projective

Let a module over the algebra of the strands beside a box be an image of the diagrams on coloured
strands, that algebra acting beside the box, sorted below by sequences that keep the red orders of
the two parts. If at each of these sequences only what is killed in the box or vanishes beside it
goes to zero, then by the shuffles of the two parts the module is projective.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_of_juxtaposedKilled`: the module is projective.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit toSeq_mul_redUnit redUnit_mul_toSeq cornerMap_eq_zero_iff
  extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- **A module induced from the box and the other strands is projective.** -/
theorem projective_of_juxtaposedKilled {M : Type*} [AddCommGroup M]
    [Module (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) M] [Module k M]
    [IsScalarTower k (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) M]
    {R : Submodule k (Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)}
    (Γ : RedAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k] M) (hΓ : Function.Surjective Γ)
    (hlin : ∀ b r, Γ (boxJoin 0 lamPlus hQ.toOther μ g
        (1 ⊗ₜ (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)) * r) =
      topValue Q lamPlus hν hQ b • Γ r)
    {ι : Type*} [Fintype ι] (s : ι → Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l))
    (hs : ∀ i, KeepsOrders (s i))
    (hstable : ∀ i r, Γ r = 0 → Γ (r * Canon.KLR.weightCast _
      (embedContent_add (0 : Fin (l + 1)) μ g) (Canon.KLR.e _ (s i))) = 0)
    (hsum : ∀ r, Γ r = ∑ i, Γ (r * Canon.KLR.weightCast _
      (embedContent_add (0 : Fin (l + 1)) μ g) (Canon.KLR.e _ (s i))))
    (hker : ∀ i r, Γ (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
        (restTop lamPlus μ g hQ * r * Canon.KLR.e _ (s i))) = 0 ↔
      restTop lamPlus μ g hQ * r * Canon.KLR.e _ (s i) ∈
        juxtaposedKilled hQ.toOther lamPlus 0 μ g R) :
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) M := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set u := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have htop : Function.Surjective (topValue Q lamPlus hν hQ (μ := μ)) :=
    ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.surjective.comp
      (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)).comp cornerValue_surjective
  have hU : ∀ b, φ (Canon.KLR.juxtapose _ _ _
      (1 ⊗ₜ embedIso _ μ (redValue_restColour 0 lamPlus) b)) =
        boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ b) := fun b => by rw [boxJoin_tmul, map_one]
  have htop1 : ∀ r, Γ (boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ u) * r) = Γ r := fun r => by
    have h := hlin 1 r
    rw [mul_one, huu] at h
    rw [h, show topValue Q lamPlus hν hQ 1 = 1 by
      rw [topValue, LinearMap.comp_apply, ← cornerValue_redUnit_mul, mul_one, cornerValue_redUnit,
        AlgHom.toLinearMap_apply, map_one], one_smul]
  -- multiplication below at one sequence
  choose Γinv hΓinv using hΓ
  have hwd : ∀ i r, Γ (Γinv (Γ r) * φ (Canon.KLR.e _ (s i))) =
      Γ (r * φ (Canon.KLR.e _ (s i))) := fun i r => by
    have h := hstable i (Γinv (Γ r) - r) (by rw [map_sub, hΓinv, sub_self])
    rwa [sub_mul, map_sub, sub_eq_zero] at h
  let P : ι → M →ₗ[TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν] M := fun i =>
    { toFun := fun m => Γ (Γinv m * φ (Canon.KLR.e _ (s i)))
      map_add' := fun m m' => by
        rw [show m + m' = Γ (Γinv m + Γinv m') by rw [map_add, hΓinv, hΓinv], hwd, add_mul,
          map_add]
      map_smul' := fun a m => by
        obtain ⟨b, rfl⟩ := htop a
        rw [RingHom.id_apply, ← hlin,
          show topValue Q lamPlus hν hQ b • m = Γ (boxJoin 0 lamPlus hQ.toOther μ g
            (1 ⊗ₜ (u * b * u)) * Γinv m) by rw [hlin, hΓinv], hwd, mul_assoc] }
  have hP : ∀ i r, P i (Γ r) = Γ (r * φ (Canon.KLR.e _ (s i))) := hwd
  clear_value P
  have hproj : ∀ i, Module.Projective
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) (LinearMap.range (P i)) := by
    intro i
    set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus) with hρ
    set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus)
    let Θ := ((P i).rangeRestrict.restrictScalars k) ∘ₗ Γ ∘ₗ φ.toLinearMap
    have hfix : ∀ r, (Θ (r * Canon.KLR.e _ (s i))).1 = Γ (φ (r * Canon.KLR.e _ (s i))) :=
        fun r => by
      show P i (Γ (φ (r * Canon.KLR.e _ (s i)))) = _
      rw [hP, ← map_mul, mul_assoc, Canon.KLR.e_mul_self]
    clear_value Θ
    refine projective_of_shuffle
      ((boxKilledColours hQ.toOther lamPlus 0 g R).map σ.toLinearMap) ?_
      ((restKilled hQ.toOther lamPlus 0 μ).map ρ.toLinearMap) ?_
      (ρ u) (by rw [← map_mul, huu]) (topValue Q lamPlus hν hQ ∘ₗ ρ.symm.toLinearMap)
      (htop.comp ρ.symm.surjective) ?_ ?_ (s i) ?_ Θ ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ a
      obtain ⟨a, rfl⟩ := σ.surjective a
      exact ⟨x * a, mul_mem_boxKilledColours hx a, map_mul σ x a⟩
    · rintro _ ⟨y, hy, rfl⟩ a b
      obtain ⟨a, rfl⟩ := ρ.surjective a
      obtain ⟨b, rfl⟩ := ρ.surjective b
      exact ⟨a * y * b, mul_mul_mem_restKilled hy a b, by
        show ρ (a * y * b) = _
        rw [map_mul, map_mul]; rfl⟩
    · intro a b
      show topValue Q lamPlus hν hQ (ρ.symm (a * ρ u * b)) =
        topValue Q lamPlus hν hQ (ρ.symm a) * topValue Q lamPlus hν hQ (ρ.symm b)
      rw [map_mul ρ.symm, map_mul ρ.symm, AlgEquiv.symm_apply_apply]
      show (TensorProductAlgebra.otherEquiv hQ _ hν).symm.toAlgHom.comp
        (Canon.TensorProductAlgebra.ofStendhal _ _ _) (cornerValue hQ.toOther _ μ _) = _
      rw [cornerValue_mul, map_mul]
      rfl
    · intro r
      obtain ⟨r, rfl⟩ := ρ.surjective r
      show topValue Q lamPlus hν hQ (ρ.symm (ρ r)) = 0 ↔ _
      rw [AlgEquiv.symm_apply_apply, ← map_mul, ← map_mul]
      refine Iff.trans ?_ ⟨fun h => Submodule.mem_map_of_mem h, fun h => ?_⟩
      · refine (map_eq_zero_iff (TensorProductAlgebra.otherEquiv hQ _ hν).symm
          (AlgEquiv.injective _)).trans ?_
        exact cornerMap_eq_zero_iff
      · obtain ⟨y, hy, he⟩ := h
        exact ρ.injective he ▸ hy
    · intro f
      obtain ⟨z, hz⟩ := (hs i f).2
      rw [← hz, embedSeq, ← embedIso_e hQ.toOther μ (redValue_restColour 0 lamPlus), ← hρ,
        ← map_mul, ← map_mul]
      exact ⟨congrArg ρ (redUnit_mul_toSeq z), congrArg ρ (toSeq_mul_redUnit z)⟩
    · rintro ⟨_, m, rfl⟩
      refine ⟨φ.symm (Γinv m), Subtype.ext ((hfix _).trans ?_)⟩
      show Γ _ = P i m
      rw [map_mul φ, map_mul φ, AlgEquiv.apply_symm_apply, hU, mul_assoc, htop1]
      exact (hP i (Γinv m)).symm.trans (congrArg (P i) (hΓinv m))
    · intro r
      rw [← Submodule.coe_eq_zero, hfix]
      exact hker i r
    · intro b r
      obtain ⟨b, rfl⟩ := ρ.surjective b
      refine Subtype.ext ?_
      refine (congrArg (fun x => (Θ x).1) (mul_assoc _ _ _).symm).trans ((hfix _).trans ?_)
      rw [Submodule.coe_smul, hfix, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        AlgEquiv.symm_apply_apply, ← hlin]
      simp only [map_mul, ← mul_assoc]
      rw [← map_mul ρ, ← map_mul ρ, hU, hU]
  refine Module.Projective.of_split (M := Π₀ i, LinearMap.range (P i))
    (DFinsupp.linearEquivFunOnFintype.symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => (P i).rangeRestrict)
    (DFinsupp.lsum ℕ fun i => Submodule.subtype _) (LinearMap.ext fun m => ?_)
  rw [LinearMap.comp_apply, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
    DFinsupp.sum_eq_sum_fintype _ (fun _ => map_zero _)]
  show ∑ i, P i m = m
  conv_rhs => rw [← hΓinv m, hsum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (P i) (hΓinv m).symm).trans (hP i _)

end FloerLinks.Webster.CupFirst

end
