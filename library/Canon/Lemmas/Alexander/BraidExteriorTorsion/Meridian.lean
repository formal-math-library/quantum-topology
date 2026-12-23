/-
Lemmas only: in a covering with commutative group one meridian of each component determines the
translations of all meridians.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion
import Canon.Lemmas.Knot.MilnorSecondOrder

/-!
# The translations of the meridians of a covering

In a covering with commutative group and path connected total space of a space homeomorphic to
the exterior of a link in the 3-sphere, all meridians of one component lift to one and the same
translation.  So a homomorphism that takes the value `t` on the translation of one meridian of
each component takes it on those of all meridians, as the theorems on the torsion of the exterior
of a closed braid ask.

* `IsQuotientCoveringMap.fundamentalGroupToMulOpposite_fromPath`: the translation of a loop with a
  given lift.
* `Knot.Tube.forall_meridian_translation`: from one meridian of each component to all.
* `Knot.Tube.exists_meridian_translation_of_circle`: the translation of the meridian circle of an
  oriented tube is one of a meridian.
-/

open scoped Manifold
open Topology FundamentalGroup

/-- A loop that lifts to a path from `e` to `g • e` is sent to `g`. -/
theorem IsQuotientCoveringMap.fundamentalGroupToMulOpposite_fromPath {X E G : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [Group G] [MulAction G E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) {e : E} {g : G} (γ : Path (p e) (p e))
    (c : Path e (g • e)) (hc : ∀ t, p (c t) = γ t) :
    hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (fromPath (Path.Homotopic.Quotient.mk γ)) =
      MulOpposite.op g := by
  have hg : p (g • e) = p e := hp.map_smul g
  obtain rfl : γ = (c.map hp.continuous).cast rfl hg.symm :=
    Path.ext (funext fun t => (hc t).symm)
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  let e' : p ⁻¹' {p e} := ⟨g • e, hg⟩
  change (e' : E) = _
  rw [← hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := e')
    (γ := Path.Homotopic.Quotient.mk ((c.map hp.continuous).cast rfl hg.symm))
    (Γ := Path.Homotopic.Quotient.mk c) rfl]

namespace Knot.Tube

variable {m : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A F G M : Type*} [TopologicalSpace A] [TopologicalSpace F] [PathConnectedSpace F]
  [CommGroup G] [MulAction G F] [MulOneClass M] {q : F → A}

/-- **One meridian of each component suffices.**  If `ψ` is `z i` on a translation to which some
meridian of the component `i` lifts, it is `z i` on every translation to which one lifts. -/
theorem forall_meridian_translation (N : Knot.Tube K) (hq : IsQuotientCoveringMap q G)
    (h : A ≃ₜ ↥N.exterior) (ψ : G →* M) (z : Fin m → M)
    (hψ : ∀ i, ∃ (e : F) (g : G) (γ : Path (h (q e)) (h (q e))) (c : Path e (g • e)),
      (∀ t, h (q (c t)) = γ t) ∧ K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion (h (q e))
        (fromPath (Path.Homotopic.Quotient.mk γ))) ∧ ψ g = z i)
    (e : F) (g : G) (γ : Path (h (q e)) (h (q e))) (c : Path e (g • e))
    (hc : ∀ t, h (q (c t)) = γ t)
    (i : Fin m) (hi : K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion (h (q e))
      (fromPath (Path.Homotopic.Quotient.mk γ)))) :
    ψ g = z i := by
  have hp : IsQuotientCoveringMap (h ∘ q) G := hq.homeomorph_comp h
  have := hp.toContinuousConstSMul
  obtain ⟨e₀, g₀, γ₀, c₀, hc₀, hi₀, hz⟩ := hψ i
  -- carry the given meridian to the base point of `e`
  let δ : Path e₀ e := PathConnectedSpace.somePath e₀ e
  let δ' : Path (h (q e₀)) (h (q e)) := δ.map hp.continuous
  let γ₁ : Path (h (q e)) (h (q e)) := δ'.symm.trans (γ₀.trans δ')
  let c₁ : Path e (g₀ • e) := δ.symm.trans (c₀.trans (δ.map (continuous_const_smul g₀)))
  have hc₁ : ∀ t, h (q (c₁ t)) = γ₁ t := fun t => by
    simp only [c₁, γ₁, δ', Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · rfl
    · exact hc₀ _
    · exact hp.map_smul g₀
  have hγ₁ : fundamentalGroupMulEquivOfPath δ' (fromPath (Path.Homotopic.Quotient.mk γ₀)) =
      fromPath (Path.Homotopic.Quotient.mk γ₁) := by
    simp only [fundamentalGroupMulEquivOfPath]
    rw [CategoryTheory.Iso.conj_apply]
    rfl
  have hi₁ : K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion (h (q e))
      (fromPath (Path.Homotopic.Quotient.mk γ₁))) := by
    rw [← hγ₁, map_fundamentalGroupMulEquivOfPath]
    exact hi₀.map_path _
  -- the two classes are conjugate in the exterior
  obtain ⟨u, hu⟩ := hi₁.exists_conj hi
  let η : FundamentalGroup ↥N.exterior (h (q e)) ≃*
      FundamentalGroup ↥K.complement (N.exteriorInclusion (h (q e))) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv (h (q e))
  have hη : ∀ a, η a = FundamentalGroup.map N.exteriorInclusion (h (q e)) a := fun a => by
    induction a using Quotient.inductionOn with
    | _ γ => rfl
  rw [← hη, ← hη, ← η.apply_symm_apply u, ← map_inv, ← map_mul, ← map_mul] at hu
  have hμ := congrArg (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩) (η.injective hu)
  rw [map_mul, map_mul, map_inv, mul_comm _ (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ _),
    mul_inv_cancel_right, hp.fundamentalGroupToMulOpposite_fromPath γ c hc,
    hp.fundamentalGroupToMulOpposite_fromPath γ₁ c₁ hc₁] at hμ
  rw [MulOpposite.op_injective hμ, hz]

omit [PathConnectedSpace F] in
/-- A lift of the meridian circle of the `i`-th component of a tube that preserves orientation
gives a translation to which a meridian of that component lifts. -/
theorem exists_meridian_translation_of_circle (N : Knot.Tube K)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3)) (h : A ≃ₜ ↥N.exterior)
    (hq : Continuous q) {i : Fin m} (Λ : C(ℝ, F)) (g : G)
    (hΛ : ∀ x : ℝ, ((h (q (Λ x)) : ↥N.exterior) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N i (0, Complex.exp (2 * Real.pi * x * Complex.I)))
    (hg : Λ 1 = g • Λ 0) :
    ∃ (e : F) (γ : Path (h (q e)) (h (q e))) (c : Path e (g • e)),
      (∀ t, h (q (c t)) = γ t) ∧ K.IsMeridian i (FundamentalGroup.map N.exteriorInclusion (h (q e))
        (fromPath (Path.Homotopic.Quotient.mk γ))) := by
  let γ : Path (h (q (Λ 0))) (h (q (Λ 0))) :=
    { toFun := fun t => h (q (Λ t))
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Subtype.ext (by rw [hΛ, hΛ]; simp [Complex.exp_two_pi_mul_I]) }
  let c : Path (Λ 0) (g • Λ 0) :=
    { toFun := fun t => Λ t
      continuous_toFun := by fun_prop
      source' := rfl
      target' := hg }
  refine ⟨Λ 0, γ, c, fun _ => rfl, ?_⟩
  have hb : N.exteriorInclusion (h (q (Λ 0))) = N.basePoint i :=
    Subtype.ext ((hΛ 0).trans (by simp [Tube.basePoint]))
  have key : ∀ (y : ↥K.complement) (η : Path y y) (hy : N.basePoint i = y),
      (∀ t, η t = N.torusLoop i 1 0 t) →
      K.IsMeridian i (fromPath (Path.Homotopic.Quotient.mk η)) := fun y η hy hη => by
    subst hy
    exact ⟨N, hN, Path.refl _, by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl, Tube.meridianClass,
        show η = N.torusLoop i 1 0 from Path.ext (funext hη)]⟩
  refine key _ (γ.map N.exteriorInclusion.continuous) hb.symm fun t => Subtype.ext ?_
  refine (hΛ t).trans ?_
  change _ = N i (((0 : ℤ) : ℝ) * (2 * Real.pi * t),
    Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * t) * Complex.I))
  simp

end Knot.Tube
