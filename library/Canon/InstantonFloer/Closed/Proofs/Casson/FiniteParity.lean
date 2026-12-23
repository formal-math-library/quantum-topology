/-
The parity of a degree from a path of meetings.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.ConeParity
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteComplex

/-!
# The parity of a degree from a path of meetings

Along a path of perturbations and connections from the trivial connection to an irreducible
critical point let exact cones have the complexes of a path of meetings as their finite parts.
Then the degree of the point has the parity of `(-1) ^ g` times the sign of the homology
determinant times the local sign of the last meeting.

## Main results

* `FarTopology.InstantonClosed.Casson.degree_parity_of_finitePath`: the parity.
-/

open Set Matrix Canon Canon.CassonHeegaard SU2Rep InstantonFloer.Closed Function
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

open Cylinder

variable {g N : ℕ}

/-- Maps of Euclidean spaces whose matrices depend continuously have continuous values. -/
theorem continuous_toEuclideanLin_apply {X m n : Type*} [TopologicalSpace X] [Fintype n]
    [DecidableEq n] {A : X → Matrix m n ℝ} (hA : Continuous A) (v : EuclideanSpace ℝ n) :
    Continuous fun x => toEuclideanLin (A x) v := by
  simp only [toLpLin_apply]
  exact (PiLp.continuous_toLp 2 _).comp (hA.matrix_mulVec continuous_const)

/-- **At the trivial meeting with nonzero homology determinant** the middle map and its transpose
are injective. -/
theorem ConeData.injective_trivial {V₀ V₁ : Type*} [NormedAddCommGroup V₀]
    [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    {c : ConeData V₀ V₁ (EuclideanSpace ℝ (Fin 3)) (Slots g) (Slots g) (EuclideanSpace ℝ (Fin 3))}
    {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hD : c.D = toEuclideanLin (pairDifferential (restriction wU) (restriction wV) 1 1))
    (h : (homologyMatrix wU wV).det ≠ 0) : Injective c.Dt ∧ Injective c.D := by
  have hdet : (pairDifferential (restriction wU) (restriction wV) 1 1).det ≠ 0 := by
    rw [pairDifferential, det_trivialBlock]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (pow_ne_zero _ (Int.cast_ne_zero.2 h))
  have key : ∀ M : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ, M.det ≠ 0 →
      Injective (toEuclideanLin M) := fun M hM x y hxy => by
    rw [toLpLin_apply, toLpLin_apply] at hxy
    refine WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM)) ?_)
    exact WithLp.toLp_injective 2 hxy
  rw [ConeData.Dt_eq_toEuclideanLin hD, hD]
  exact ⟨key _ (by rwa [det_transpose]), key _ hdet⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P Q : PerturbationFamily e} {π : P.Element} {π' : Q.Element} [ConnectedSpace M]
  {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁]
  [InnerProductSpace ℝ V₁]

set_option maxSynthPendingDepth 3

/-- **The parity of a degree from a path of meetings.**  The finite parts of the cones are the
complexes of the meetings; at the trivial connection the constants pair negatively. -/
theorem degree_parity_of_finitePath (hπ : IsSmall P π)
    (hPQ : ∀ A : Form M, IsConnection A → Q.gradient π' A = P.gradient π A)
    {p : ℝ → Q.Element} (hp : Continuous p) {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ i, Continuous fun q : ℝ × M => B q.1 i q.2) (hp0 : p 0 = 0) (hp1 : p 1 = π')
    (hB0 : B 0 = 0) (A : IrreducibleCriticalPoint P π) (hB1 : B 1 = A.1)
    (E : PairFields e ≃ₗ[ℝ] V₀ × V₁)
    (hE : ∀ v v', ⟪v, v'⟫ = ⟪(E v).1, (E v').1⟫ + ⟪(E v).2, (E v').2⟫)
    (c : ℝ → ConeData V₀ V₁ (EuclideanSpace ℝ (Fin 3)) (Slots g) (Slots g)
      (EuclideanSpace ℝ (Fin 3)))
    (hcH : ∀ t v, E (hessianEnd Q (p t) (hB t) v) = (c t).hessian (E v))
    (hex : ∀ t ∈ Icc (0 : ℝ) 1, (c t).IsExact)
    (h₀ : ∀ f, Continuous fun t => (c t).Φ₀ f) (h₁ : ∀ f, Continuous fun t => (c t).Φ₁ f)
    (h₂ : ∀ f, Continuous fun t => (c t).Φ₂ f) (h₃ : ∀ f, Continuous fun t => (c t).Φ₃ f)
    (T : Fin N → TwistCurve g) {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    {u : ℝ → Fin N → ℝ} {a b : ℝ → SUTwoTuple (Fin g)} (hu : Continuous u) (ha : Continuous a)
    (hb : Continuous b) (hu0 : u 0 = 0) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hJ : ∀ t, (c t).J = toEuclideanLin (pairOrbit (a t) (b t)))
    (hD : ∀ t, (c t).D = toEuclideanLin
      (pairDifferential (layerWord T (u t) ∘ restriction wU) (restriction wV) (a t) (b t)))
    (hR : ∀ t, (c t).R = toEuclideanLin (relatorDifferential (restriction wV (b t))))
    (hdet : (homologyMatrix wU wV).det ≠ 0)
    {κ : V₀ →ₗ[ℝ] V₀} (hκd : ∀ γ, (c 0).d (κ γ) = 0) (hκ : ∀ γ, (c 0).d γ = 0 → κ γ = γ)
    (hκs : ∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫) {k : ℝ} (hk : k < 0)
    (hΨ : (c 0).Ψ₃ ∘ₗ κ ∘ₗ (c 0).Φ₀ = k • LinearMap.id)
    (hd : ∀ γ, (c 1).d γ = 0 → γ = 0)
    {i : ZMod 8} (hi : HasDegree (IrreducibleCriticalClass.mk A) i) {s : ℤ}
    (hs : HasLocalSign (layerWord T (u 1) ∘ restriction wU) (restriction wV) (a 1) (b 1) s) :
    (-1 : ℤ) ^ (i.val + 1) = (-1) ^ g * (homologyMatrix wU wV).det.sign * s := by
  have hone : restriction wV (1 : SUTwoTuple (Fin g)) = 1 := funext fun j =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift (1 : SUTwoTuple (Fin g))) (g := 1)
      fun k => by simp) (wV j)
  have hD0 : (c 0).D =
      toEuclideanLin (pairDifferential (restriction wU) (restriction wV) 1 1) := by
    rw [hD, hu0, ha0, hb0, show layerWord T (0 : Fin N → ℝ) ∘ restriction wU = restriction wU from
      funext fun x => layerWord_zero T _]
  obtain ⟨hJ0, hR0⟩ := pairOrbit_one_and_relatorDifferential_one (g := g)
  obtain ⟨hDt, hDi⟩ := ConeData.injective_trivial hD0 hdet
  refine degree_parity_of_conePath hπ hPQ hp hB hc hp0 hp1 hB0 A hB1 E hE c hcH hex h₀
    h₁ h₂ h₃
    (fun f => ?_) (fun f => ?_) (fun f => ?_) (LinearEquiv.refl ℝ _) ?_ ?_ hDt hDi hκd hκ hκs
    (ConeData.injective_corner (hD 1) (hJ 1) (hR 1) hs) hd hi ?_ ?_
  · simp only [hJ]
    exact continuous_toEuclideanLin_apply (continuous_pairOrbit.comp (ha.prodMk hb)) f
  · simp only [hD]
    exact continuous_toEuclideanLin_apply (continuousOn_univ.1
      (continuousOn_pairDifferential_layerWord T wU wV hu.continuousOn ha.continuousOn
        hb.continuousOn)) f
  · simp only [hR]
    exact continuous_toEuclideanLin_apply
      ((continuous_relatorDifferential.comp (continuous_restriction wV)).comp hb) f
  · rw [hJ, ha0, hb0, hJ0, map_zero]
  · rw [hR, hb0, hone, hR0, map_zero]
  · rw [hΨ]
    simpa using ConeData.sign_det_trivial hD0 (neg_pos.2 hk)
  · simpa using ConeData.sign_det_corner (hD 1) (hJ 1) (hR 1) hs

end FarTopology.InstantonClosed.Casson

end
