/-
The periods of a split at a boundary torus of a cusped manifold are malnormal.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.InFilling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Data
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Ideal.GroupMap
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HolonomyLift.Manifold
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Hyperbolic.CuspMalnormal
import Canon.Lemmas.Hyperbolic.CurveLift

/-!
# Malnormal periods

Each period represents its monomial circle on the torus, and in the group of a complete structure
such a circle represents a power product of the generators of the cusp, up to conjugation and
inversion.  As the group of the cusp is abelian and malnormal, one conjugation does for all
periods, so these are injective and malnormal.

## Main results

* `CyclicSurgery.malnormal_of_isConj`: the algebra.
* `CyclicSurgery.Split.representsLoop_periodHom`: what a period represents.
* `CyclicSurgery.Split.periodHom_malnormal`: the periods.
-/

open Set Topology FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- An abelian homomorphism whose values are conjugate, one by one, to the inverses of those of
an injective one with malnormal image is injective with malnormal image. -/
theorem malnormal_of_isConj {A G : Type*} [CommGroup A] [Group G] {Q P : A →* G}
    (hQ : Function.Injective Q) (hmal : ∀ v ≠ 1, ∀ h, h * Q v * h⁻¹ ∈ Q.range → h ∈ Q.range)
    (hconj : ∀ v, IsConj (Q v)⁻¹ (P v)) :
    Function.Injective P ∧ ∀ v ≠ 1, ∀ h, h * P v * h⁻¹ ∈ P.range → h ∈ P.range := by
  have hinj : Function.Injective P := (injective_iff_map_eq_one P).2 fun v hv => by
    obtain ⟨c, hc⟩ := isConj_iff.1 (hv ▸ hconj v)
    exact hQ (by rw [map_one]; exact inv_eq_one.1 (conj_eq_one_iff.1 hc))
  refine ⟨hinj, fun v₀ hv₀ h hh => ?_⟩
  obtain ⟨a, ha⟩ := isConj_iff.1 (hconj v₀)
  have hcomm : ∀ u w, Q u * Q w = Q w * Q u := fun u w => by rw [← map_mul, ← map_mul, mul_comm]
  have key : ∀ v, P v = a * (Q v)⁻¹ * a⁻¹ := by
    intro v
    by_cases hv : v = 1
    · simp [hv]
    have hy : a⁻¹ * P v * a * Q v₀ * (a⁻¹ * P v * a)⁻¹ = Q v₀ := by
      have h1 : P v * P v₀ * (P v)⁻¹ = P v₀ := by
        rw [← map_mul, ← map_inv, ← map_mul, mul_inv_cancel_comm]
      rw [← ha] at h1
      calc a⁻¹ * P v * a * Q v₀ * (a⁻¹ * P v * a)⁻¹
          = a⁻¹ * (P v * (a * (Q v₀)⁻¹ * a⁻¹) * (P v)⁻¹)⁻¹ * a := by group
        _ = Q v₀ := by rw [h1]; group
    obtain ⟨w, hw⟩ := hmal v₀ hv₀ (a⁻¹ * P v * a) (hy.symm ▸ ⟨v₀, rfl⟩)
    obtain ⟨b, hb⟩ := isConj_iff.1 (hconj v)
    have hbw : a⁻¹ * b * (Q v)⁻¹ * (a⁻¹ * b)⁻¹ = Q w := by
      rw [hw, ← hb]; group
    obtain ⟨c, hc⟩ := hmal v hv (a⁻¹ * b) ⟨w⁻¹, by rw [map_inv, ← hbw]; group⟩
    have : Q w = (Q v)⁻¹ := by
      rw [← hbw, ← hc, ← map_inv Q v, hcomm, mul_inv_cancel_right]
    calc P v = a * (a⁻¹ * P v * a) * a⁻¹ := by group
      _ = a * (Q v)⁻¹ * a⁻¹ := by rw [← hw, this]
  obtain ⟨w, hw⟩ := hh
  rw [key, key] at hw
  obtain ⟨c, hc⟩ := hmal v₀ hv₀ (a⁻¹ * h * a) ⟨w, by
    calc Q w = (a⁻¹ * (a * (Q w)⁻¹ * a⁻¹) * a)⁻¹ := by group
      _ = _ := by rw [hw]; group⟩
  exact ⟨c⁻¹, by rw [key, map_inv, inv_inv, hc]; group⟩

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- A period represents its monomial circle on the torus. -/
theorem representsLoop_periodHom (a b : ℤ) :
    RepresentsLoop (S.periodHom x₀ (.ofAdd (a, b)))
      (S.torus.comp ⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩) := by
  set μ := S.torus.comp ⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩
  have hO : (S.mark (0, 0) : M) = μ 1 := by simp [μ, mark, plane, lattice]
  let q : Path (x₀ : M) (μ 1) :=
    ((PathConnectedSpace.somePath x₀ (S.mark (0, 0))).map continuous_subtype_val).cast rfl hO.symm
  have hg : S.globalClass x₀ (0, 0) ((0, 0) + (a, 2 * S.num * b)) =
      fromPath (qmk ((q.trans (circleLoop μ)).trans q.symm)) := by
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun t => ?_)))
    have hloop : ∀ t : unitInterval, circleLoop μ t = S.plane
        (Path.segment (lattice (0, 0)) (lattice ((0, 0) + (a, 2 * S.num * b))) t) := fun t => by
      rw [segment_apply_eq]
      show S.torus (Circle.exp (2 * Real.pi * t) ^ a, Circle.exp (2 * Real.pi * t) ^ b) =
        S.torus (_, _)
      rw [← Circle.exp_zsmul, ← Circle.exp_zsmul]
      have : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
      congr 3
      · simp [lattice]; ring
      · simp [lattice]; field_simp
    have hend : S.mark ((0, 0) + (a, 2 * S.num * b)) = S.mark (0, 0) := S.mark_add _ a b
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply, q,
      Path.cast_coe]
    split_ifs
    · rfl
    · exact (hloop _).symm
    · rw [hend]
      rfl
  have hrep : RepresentsLoop (S.globalClass x₀ (0, 0) ((0, 0) + (a, 2 * S.num * b))) μ := by
    refine ⟨q, ?_⟩
    rw [hg, mk_trans_trans_symm]
    have e := fundamentalGroupMulEquivOfPath_symm_apply q.symm (fromPath (qmk (circleLoop μ)))
    rw [Path.symm_symm] at e
    exact e
  convert hrep.conj (S.globalClass x₀ (0, 0) (0, 1)) using 1
  have h1 : (S.globalClass x₀ (0, 0) (0, 1))⁻¹ = S.globalClass x₀ (0, 1) (0, 0) :=
    inv_eq_of_mul_eq_one_left ((S.globalClass_mul x₀ (0, 0) (0, 1) (0, 0)).trans
      (left_eq_mul.1 (S.globalClass_mul x₀ (0, 0) (0, 0) (0, 0)).symm))
  rw [h1, ← S.globalClass_add x₀ (0, 0) (0, 1) a b]
  show S.globalClass x₀ (0, 1) ((0, 1) + (a, 2 * S.num * b)) = _
  rw [S.globalClass_mul, S.globalClass_mul]

end Split

namespace Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Malnormal periods.** A split straight at the boundary torus of a manifold whose interior
has a complete structure of finite volume has injective, malnormal periods. -/
theorem periodHom_malnormal (S : Split M) [PathConnectedSpace S.surface] (x₀ : S.surface)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    (Ψ : Circle × Circle ≃ₜ Circle × Circle) (hS : ∀ q, S.torus q = T.torus 0 (Ψ q)) :
    Function.Injective (S.periodHom x₀) ∧
      ∀ v ≠ 1, ∀ h, h * S.periodHom x₀ v * h⁻¹ ∈ (S.periodHom x₀).range →
        h ∈ (S.periodHom x₀).range := by
  obtain ⟨-, hπ, c, hslope, -⟩ := C.exists_cuspBasis_holonomyFamily hor T hvol
  obtain ⟨θ, hθ⟩ := C.exists_fundamentalGroup_mulEquiv (x₀ : M)
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap (Ψ : C(_, _))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap (Ψ.symm : C(_, _))
  have hBA : B * A = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hB.symm.comp hA.symm
    rwa [show (Ψ.symm : C(Circle × Circle, Circle × Circle)).comp (Ψ : C(_, _)) =
      ContinuousMap.id _ from ContinuousMap.ext Ψ.symm_apply_apply] at h)
  let act : Matrix (Fin 2) (Fin 2) ℤ → ℤ × ℤ → ℤ × ℤ := fun D v =>
    (D 0 0 * v.1 + D 0 1 * v.2, D 1 0 * v.1 + D 1 1 * v.2)
  have hact : ∀ D D' : Matrix (Fin 2) (Fin 2) ℤ, D * D' = 1 → ∀ v, act D (act D' v) = v := by
    intro D D' h v
    have h' : ∀ i j, D i 0 * D' 0 j + D i 1 * D' 1 j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
      fun i j => by rw [← h, Matrix.mul_apply, Fin.sum_univ_two]
    have e00 := h' 0 0
    have e01 := h' 0 1
    have e10 := h' 1 0
    have e11 := h' 1 1
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
    refine Prod.ext ?_ ?_
    · show D 0 0 * (_ + _) + D 0 1 * (_ + _) = v.1
      linear_combination v.1 * e00 + v.2 * e01
    · show D 1 0 * (_ + _) + D 1 1 * (_ + _) = v.2
      linear_combination v.1 * e10 + v.2 * e11
  have hadd : ∀ v w, act A (v + w) = act A v + act A w := fun v w => by
    simp only [act, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    ring_nf
  let Q : Multiplicative (ℤ × ℤ) →* FundamentalGroup M (x₀ : M) :=
    θ.toMonoidHom.comp (MonoidHom.mk'
      (fun v => c.meridian 0 ^ (act A v.toAdd).1 * c.longitude 0 ^ (act A v.toAdd).2)
      fun v w => by rw [toAdd_mul, hadd, c.zpow_mul_zpow_add 0])
  have hzero : ∀ v : Multiplicative (ℤ × ℤ), act A v.toAdd = 0 → v = 1 := fun v hv => by
    have h := hact B A hBA v.toAdd
    rw [hv] at h
    exact Multiplicative.toAdd.injective (h.symm.trans (by simp [act]))
  have hQ : Function.Injective Q := (injective_iff_map_eq_one Q).2 fun v hv =>
    hzero v (c.zpow_mul_zpow_injective 0 (a₁ := act A v.toAdd) (a₂ := 0)
      (θ.injective (hv.trans (by simp))))
  have hmem : ∀ d : ℤ × ℤ, θ (c.meridian 0 ^ d.1 * c.longitude 0 ^ d.2) ∈ Q.range := fun d =>
    ⟨.ofAdd (act B d), congrArg θ (by
      show c.meridian 0 ^ (act A (act B d)).1 * c.longitude 0 ^ (act A (act B d)).2 = _
      rw [hact A B (mul_eq_one_comm.1 hBA)])⟩
  refine malnormal_of_isConj hQ (fun v hv h hh => ?_) fun v => ?_
  · obtain ⟨w, hw⟩ := hh
    obtain ⟨γ, rfl⟩ := θ.surjective h
    obtain ⟨e, he⟩ := c.exists_eq_of_conj_eq 0 hπ (γ := γ) (d' := act A w.toAdd)
      (fun h0 => hv (hzero v h0)) (θ.injective (by
        rw [map_mul, map_mul, map_inv]
        exact hw.symm))
    exact he ▸ hmem e
  · obtain ⟨a, b, rfl⟩ : ∃ a b, v = Multiplicative.ofAdd (a, b) :=
      ⟨v.toAdd.1, v.toAdd.2, rfl⟩
    refine (hθ ⟨T.curve 0 (act A (a, b)).1 (act A (a, b)).2, T.continuous_curve 0 _ _⟩ _
      (hslope _ _).represents).isConj ((S.representsLoop_periodHom x₀ a b).of_homotopic ?_)
    have h := (ContinuousMap.Homotopic.refl
      (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M))).comp
      (hA.comp (ContinuousMap.Homotopic.refl
        (⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩ : C(Circle, Circle × Circle))))
    rw [monomialMap_comp_loop A (a, b)] at h
    convert h using 1
    · exact ContinuousMap.ext fun u => hS _
    · exact ContinuousMap.ext fun u => rfl

end Split

end CyclicSurgery

end
