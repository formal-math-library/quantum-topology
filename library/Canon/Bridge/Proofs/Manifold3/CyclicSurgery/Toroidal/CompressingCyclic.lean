/-
A compressing slope with a cyclic filling of the far side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingStep
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.NearStep

/-!
# Cyclic fillings of the far side

Let a torus cut a filling with cyclic group, and let some class of the torus keep infinite order
in a quotient of the near side in which the filled slope dies.  If the torus carries the group of
the filled near side, then the kernel there is exactly the powers of the compressing slope, so the
group of the filling maps onto the group of the far side with this slope killed.  In both cases
the far side has a cyclic filling along the compressing slope.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_isCompressingFor_isCyclic`
* `Manifold3.CyclicSurgery.exists_cyclic_filling`
-/

noncomputable section

open Set Topology Function
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace Manifold3.CyclicSurgery

/-- If a class keeps infinite order in a quotient of the torus which kills the class of the
coprime pair `c`, that quotient kills only the powers of `c`. -/
theorem exists_eq_zsmul_of_map_eq_one {H : Type} [Group H]
    (f : FundamentalGroup (Circle × Circle) (1, 1) →* H) {c t u : ℤ × ℤ} (hc : IsCoprime c.1 c.2)
    (hfc : f (slopeClass c) = 1) (hft : f (slopeClass t) = 1)
    (hu : ∀ n : ℤ, f (slopeClass u) ^ n = 1 → n = 0) : ∃ m : ℤ, t = m • c := by
  have hid : (t.1 * c.2 - t.2 * c.1) • u =
      (u.1 * c.2 - u.2 * c.1) • t + (u.2 * t.1 - u.1 * t.2) • c := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
  have h := congrArg (fun s => f (slopeClass s)) hid
  simp only [slopeClass_add, slopeClass_zsmul, map_mul, map_zpow, hft, hfc, one_zpow,
    mul_one] at h
  have hd := hu _ h
  obtain ⟨x, y, hxy⟩ := hc
  refine ⟨x * t.1 + y * t.2, Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination -t.1 * hxy + y * hd
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination -t.2 * hxy - x * hd

/-- **A compressing slope with cyclic quotient of the far side.** In the setting of
`IsTorusCut.exists_isCompressingFor`, if some class of the torus keeps infinite order in a
quotient of the near side in which `r` dies, the far side with the compressing slope killed has
cyclic group. -/
theorem IsTorusCut.exists_isCompressingFor_isCyclic {M : Type} [TopologicalSpace M]
    {e : (Circle × Circle) × ℝ → M} {A B : Set M}
    {W : Type} [TopologicalSpace W] {e' : (Circle × Circle) × ℝ → W} {A' B' : Set W}
    [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [PathConnectedSpace W]
    (hc : IsTorusCut e A B) (hB : ∀ x, Injective (FundamentalGroup.map hc.rightTorus x))
    (hc' : IsTorusCut e' A' B') (jA : C(A, A')) (φ : B ≃ₜ B')
    (hjA : ∀ x, jA (hc.leftTorus x) = hc'.leftTorus x)
    (hφ : ∀ x, φ (hc.rightTorus x) = hc'.rightTorus x)
    (hsurj : ∀ a₀ : A, Surjective (FundamentalGroup.map jA a₀))
    (τ₀ : C(Circle × Circle, A)) (r : ℤ × ℤ)
    (hker : ∀ (a₀ : A) {G : Type} [Group G] (ψ : FundamentalGroup A a₀ →* G),
      Canon.KillsLoopsThrough ψ (τ₀.comp (circlesCurve r.1 r.2)) →
        (FundamentalGroup.map jA a₀).ker ≤ ψ.ker)
    (γ : Path (hc.leftTorus (1, 1)) (τ₀ (1, 1))) (w₀ : W)
    (hW : IsCyclic (FundamentalGroup W w₀))
    (hu : ∃ (H : Type) (_ : Group H) (ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H)
      (u : ℤ × ℤ),
      ψ (fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))) = 1 ∧
      ∀ n : ℤ, ψ (FundamentalGroup.map hc.leftTorus (1, 1) (slopeClass u)) ^ n = 1 → n = 0) :
    ∃ c : ℤ × ℤ,
      IsCompressingFor (FundamentalGroup.map hc.leftTorus (1, 1))
        (fundamentalGroupMulEquivOfPath γ.symm
          (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))) c ∧
      IsCyclic (FundamentalGroup B (hc.rightTorus (1, 1)) ⧸ Subgroup.normalClosure
        {FundamentalGroup.map hc.rightTorus (1, 1) (slopeClass c)}) := by
  obtain ⟨c, hcomp, hdich⟩ :=
    hc.exists_isCompressingFor hB hc' jA φ hjA hφ hsurj τ₀ r hker γ w₀ hW
  refine ⟨c, hcomp, ?_⟩
  set ι := FundamentalGroup.map hc.leftTorus ((1 : Circle), (1 : Circle))
  set ιB := FundamentalGroup.map hc.rightTorus ((1 : Circle), (1 : Circle))
  set ρ := fundamentalGroupMulEquivOfPath γ.symm
    (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))
  let q := QuotientGroup.mk' (Subgroup.normalClosure {ιB (slopeClass c)})
  have hq : q (ιB (slopeClass c)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rcases hdich with hs | hQ
  · obtain ⟨H, _, ψ, u, hψ, hu⟩ := hu
    let q₀ := QuotientGroup.mk' (Subgroup.normalClosure {ρ})
    have hρ : q₀ ρ = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    have hsurj₀ : Surjective (q₀.comp ι) := fun a => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ a
      exact hs _ q₀ hρ ⟨a, rfl⟩
    have hker₀ : (q₀.comp ι).ker ≤ (q.comp ιB).ker := by
      intro P hP
      obtain ⟨t, rfl⟩ := exists_slopeClass_eq P
      have h0 : ψ (ι (slopeClass t)) = 1 := Subgroup.normalClosure_le_normal (N := ψ.ker)
        (singleton_subset_iff.2 hψ) ((QuotientGroup.eq_one_iff _).1 hP)
      obtain ⟨m, rfl⟩ := exists_eq_zsmul_of_map_eq_one (ψ.comp ι) hcomp.isCoprime
        (hcomp.kills H ψ hψ) h0 hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, slopeClass_zsmul, map_zpow, map_zpow, hq,
        one_zpow]
    let f₀ := MonoidHom.liftOfRightInverse (q₀.comp ι) _ (surjInv_eq hsurj₀) ⟨q.comp ιB, hker₀⟩
    obtain ⟨J, hJ, hι, hfac⟩ := hc.exists_leftHom hc' jA hjA hsurj τ₀ r hker γ
    obtain ⟨χ, hχ⟩ := hfac _ (f₀.comp q₀) ((congrArg f₀ hρ).trans (map_one _))
    obtain ⟨Φ, hΦsurj, hΦ⟩ := hc.exists_rightHom hc' φ hφ
    obtain ⟨Ψ, -, hΨ⟩ := hc'.exists_monoidHom χ (q.comp Φ) fun P => by
      rw [← hι, MonoidHom.comp_apply, hΦ]
      exact (DFunLike.congr_fun hχ (ι P)).trans (MonoidHom.liftOfRightInverse_comp_apply
        (q₀.comp ι) _ (surjInv_eq hsurj₀) ⟨q.comp ιB, hker₀⟩ P)
    have : IsCyclic (FundamentalGroup W (e' ((1, 1), 0))) :=
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath w₀ _)).isCyclic.1 hW
    refine isCyclic_of_surjective Ψ fun b => ?_
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
    obtain ⟨b', rfl⟩ := hΦsurj b
    exact ⟨_, hΨ b'⟩
  · have hone := hQ _ q hq
    have : Subsingleton (FundamentalGroup B (hc.rightTorus (1, 1)) ⧸
        Subgroup.normalClosure {ιB (slopeClass c)}) := subsingleton_of_forall_eq 1 fun b => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
      exact DFunLike.congr_fun hone b
    exact isCyclic_of_subsingleton

/-- A slope with cyclic quotient gives a cyclic filling. -/
theorem exists_cyclic_filling {B : Type} [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [PathConnectedSpace B] [ChartedSpace (EuclideanHalfSpace 3) B]
    (TB : BoundaryTori B 1) (τ : C(Circle × Circle, B)) (hτ : ∀ x, TB.torus 0 x = τ x)
    {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2)
    (hcyc : IsCyclic (FundamentalGroup B (τ (1, 1)) ⧸
      Subgroup.normalClosure {FundamentalGroup.map τ (1, 1) (slopeClass c)})) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y), IsCyclic (FundamentalGroup Y y) ∧
      IsDehnFilling B (fun _ : Unit => range τ) (fun _ u => τ (u ^ c.1, u ^ c.2)) Y := by
  obtain ⟨Y, _, _, j, hY, hsurj, h1⟩ := exists_filling_slopeClass TB τ hτ hc
  refine ⟨Y, inferInstance, j (τ (1, 1)), isCyclic_of_surjective
    (QuotientGroup.lift _ (FundamentalGroup.map j (τ (1, 1)))
      (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 h1))) fun a => ?_, hY⟩
  obtain ⟨b, rfl⟩ := hsurj a
  exact ⟨QuotientGroup.mk b, QuotientGroup.lift_mk _ _ _⟩

end Manifold3.CyclicSurgery
