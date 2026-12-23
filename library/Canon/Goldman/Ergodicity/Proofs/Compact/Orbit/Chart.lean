/-
Box charts of the representations with coordinates adapted to the commutators of the handles.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.AnalyticFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ChartFromCoordinates
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential

/-!
# Box charts of representations

Near a representation of a surface group all of whose handles fix only central vectors the
representations are parametrised over a ball of `(Fin g → ℝ ^ k) × ℝ ^ l` by a family analytic in
a faithful representation, with each cocycle exactly one velocity, in which the second coordinate
determines the commutators of the handles and, with the coordinate `u i`, the pair of handle `i`.
The inverse is given by an analytic map on the tuples in the algebra, so maps of tuples act in
the chart.

The coordinates are linear forms of the pairs that are injective on the kernels of the linearised
commutators, and linear forms of the commutators.  The kernels are smallest at the base point, so
in the chart the directions that fix the second coordinate fix all the commutators.

## Main results

* `Goldman.CompactErgodicity.eq_of_fderiv_apply_sub_eq_zero`: constancy along a segment.
* `Goldman.CompactErgodicity.exists_handleForms`: the forms on the pairs.
* `Goldman.CompactErgodicity.velocity_pair_of_chart`: the motions that fix the commutators.
* `Goldman.CompactErgodicity.exists_boxChart`: the chart.
-/

open Filter Function Set Metric Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

/-- A map whose derivative kills the difference of two points of a convex set takes the same value
at them. -/
theorem eq_of_fderiv_apply_sub_eq_zero {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {N : Set X} (hN : Convex ℝ N) {x y : X}
    (hx : x ∈ N) (hy : y ∈ N) (hd : ∀ w ∈ N, DifferentiableAt ℝ f w)
    (h0 : ∀ w ∈ N, fderiv ℝ f w (y - x) = 0) : f x = f y := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ N := fun t ht =>
    hN.add_smul_sub_mem hx hy ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (x + s • (y - x))) 0 t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [h0 _ (hseg t ht), comp_def] using
      (hd _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hl
  have h := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa using h.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear forms on the target of a second map that complete a surjective linear map to an
isomorphism, where the two maps have no common kernel. -/
theorem exists_bijective_prod_comp {V Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {D : V →L[ℝ] Y}
    (hD : Surjective D) (Dc : V →L[ℝ] Z) (h : ∀ v, D v = 0 → Dc v = 0 → v = 0) :
    ∃ (l : ℕ) (Λ : Z →L[ℝ] EuclideanSpace ℝ (Fin l)), Bijective (D.prod (Λ.comp Dc)) := by
  obtain ⟨r, hr⟩ := (Dc.toLinearMap ∘ₗ
    (LinearMap.ker D.toLinearMap).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun v hv =>
        Subtype.ext (h v v.2 hv)))
  let LV : LinearMap.ker D.toLinearMap ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.ker D.toLinearMap))) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  refine ⟨_, LinearMap.toContinuousLinearMap (LV.toLinearMap ∘ₗ r), ?_⟩
  have hinj : Injective (D.prod ((LinearMap.toContinuousLinearMap
      (LV.toLinearMap ∘ₗ r)).comp Dc)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (D v, LV (r (Dc v))) = 0 from hv)
    rw [show r (Dc v) = ⟨v, h1⟩ from LinearMap.congr_fun hr ⟨v, h1⟩,
      LinearEquiv.map_eq_zero_iff] at h2
    exact congrArg Subtype.val h2
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [← LinearMap.finrank_range_add_finrank_ker D.toLinearMap, LinearMap.range_eq_top.2 hD,
    finrank_top, finrank_prod, finrank_euclideanSpace_fin]

variable [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {ρ : G →* A}
  (hρ : Continuous ρ) (hinj : Injective ρ)
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

include hρ hinj in
/-- Linear forms of the pairs in the algebra that identify the kernel of the linearised
commutator at each handle with `ℝ ^ k`. -/
theorem exists_handleForms {φ : π →* G} {k : ℕ}
    (hk : ∀ i, finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
      (genValues e φ (.inl i)) (genValues e φ (.inr i)))) = k) :
    ∃ Q : Fin g → A × A →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ i q, ∃! p : E × E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e φ (.inl i)) (genValues e φ (.inr i)) p = 0 ∧
        Q i (repDeriv ρ p.1 * ρ (genValues e φ (.inl i)),
          repDeriv ρ p.2 * ρ (genValues e φ (.inr i))) = q := by
  suffices h : ∀ i, ∃ Q : A × A →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ q, ∃! p : E × E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e φ (.inl i)) (genValues e φ (.inr i)) p = 0 ∧
        Q (repDeriv ρ p.1 * ρ (genValues e φ (.inl i)),
          repDeriv ρ p.2 * ρ (genValues e φ (.inr i))) = q from
    ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  intro i
  set a := genValues e φ (.inl i)
  set b := genValues e φ (.inr i)
  set K := LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) a b)
  have hJ : ∀ (x : G) (v : E), repDeriv ρ v * ρ x = 0 → v = 0 := fun x v hv =>
    repDeriv_injective hρ hinj
      ((((ρ.toHomUnits x).isUnit.mul_left_eq_zero).1 hv).trans (map_zero _).symm)
  let J : E × E →ₗ[ℝ] A × A := LinearMap.prodMap
    (LinearMap.mulRight ℝ (ρ a) ∘ₗ (repDeriv ρ).toLinearMap)
    (LinearMap.mulRight ℝ (ρ b) ∘ₗ (repDeriv ρ).toLinearMap)
  obtain ⟨r, hr⟩ := (J ∘ₗ K.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun p hp => by
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hp
      exact Subtype.ext (Prod.ext (hJ _ _ h1) (hJ _ _ h2))))
  let L : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hk i, finrank_euclideanSpace_fin])
  have hL : ∀ p : K, L (r (J p)) = L p := fun p => congrArg L (LinearMap.congr_fun hr p)
  refine ⟨LinearMap.toContinuousLinearMap (L.toLinearMap ∘ₗ r), fun q =>
    ⟨L.symm q, ⟨(L.symm q).2, (hL _).trans (L.apply_symm_apply q)⟩, fun p hp => ?_⟩⟩
  exact congrArg Subtype.val
    (L.injective (((hL ⟨p, hp.1⟩).symm.trans hp.2).trans (L.apply_symm_apply q).symm))

include hρ in
/-- The derivative of the value of a commutator in the representation. -/
theorem hasFDerivAt_rep_commutator {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b : P → G} {p : P} (ha : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ a p)
    (hb : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ b p) :
    HasFDerivAt (fun q => ρ ⁅a q, b q⁆) ((ContinuousLinearMap.mul ℝ A).flip (ρ ⁅a p, b p⁆) ∘L
      repDeriv ρ ∘L (LinearMap.toContinuousLinearMap
        (handleMap (chartAdRep 𝓘(ℝ, E)) (a p) (b p))) ∘L
        (rightLogDeriv 𝓘(ℝ, E) a p).prod (rightLogDeriv 𝓘(ℝ, E) b p)) p := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hc : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ⁅a q, b q⁆) p := by
    simp only [commutatorElement_def]
    exact ((ha.mul hb).mul ha.inv).mul hb.inv
  refine (hasFDerivAt_rep_comp_right hρ hc).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  exact congrArg (fun x => repDeriv ρ x * _) (rightLogDeriv_commutator ha hb v)

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ A] in
/-- **The motions that fix the commutators.**  Let every cocycle at a point of a family over
`(Fin g → ℝ ^ k) × ℝ ^ l` be a velocity, with the coordinates of a parameter read from the
velocity by forms of the pairs and of the commutators.  Where each kernel of a linearised
commutator has dimension at least `k`, the motions of the first coordinate fix the commutators
and those of `u i` fill the kernel at handle `i`. -/
theorem velocity_pair_of_chart {k l : ℕ} {z : (Fin g → EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin l)}
    {τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G)}
    (hvel : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
      ∃ w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ)
    {Q : Fin g → A × A →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {Λ : (Fin g → A) →L[ℝ] EuclideanSpace ℝ (Fin l)}
    (h1 : ∀ v i, v.1 i = Q i
      (repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z v) *
          ρ (genValues e (τ z) (.inl i)),
        repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z v) *
          ρ (genValues e (τ z) (.inr i))))
    (h2 : ∀ v, v.2 = Λ fun i => repDeriv ρ (handleMap (chartAdRep 𝓘(ℝ, E))
        (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z v,
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z v)) *
      ρ ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆)
    (hk : ∀ i, k ≤ finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
      (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))))) :
    (∀ u i, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
        (genValues e (τ z) (.inr i))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (u, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (u, 0)) = 0) ∧
      ∀ i, ∀ p : E × E, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
          (genValues e (τ z) (.inr i)) p = 0 →
        let w := Q i (repDeriv ρ p.1 * ρ (genValues e (τ z) (.inl i)),
          repDeriv ρ p.2 * ρ (genValues e (τ z) (.inr i)))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) =
            p := by
  classical
  let K : Fin g → Submodule ℝ (E × E) := fun i => LinearMap.ker (handleMap
    (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i)))
  let S : (Fin g → EuclideanSpace ℝ (Fin k)) →ₗ[ℝ] (Fin g → E × E) :=
    LinearMap.pi fun i => ((rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i))
        z).toLinearMap.prod (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i))
        z).toLinearMap) ∘ₗ LinearMap.inl ℝ _ _
  let R : (∀ i, K i) →ₗ[ℝ] (Fin g → E × E) :=
    LinearMap.pi fun i => (K i).subtype ∘ₗ LinearMap.proj i
  have hR : Injective R := fun p q h => funext fun i => Subtype.ext (congrFun h i)
  have hle : LinearMap.range R ≤ LinearMap.range S := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨u, hu, huv⟩ := exists_cocycle_of_forall_handleMap_eq_zero e (τ z)
      (fun i => (p i : E × E)) fun i => LinearMap.mem_ker.1 (p i).2
    obtain ⟨v, hv⟩ := hvel u hu
    have hv' : ∀ i, (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z v,
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z v) = (p i : E × E) :=
      fun i => Prod.ext ((hv _).trans (huv i).1) ((hv _).trans (huv i).2)
    have hv2 : v.2 = 0 := by
      rw [h2 v]
      refine (congrArg Λ (funext fun i => ?_)).trans (map_zero Λ)
      rw [hv', LinearMap.mem_ker.1 (p i).2]
      simp
    exact ⟨v.1, funext fun i => by
      rw [show v = (v.1, 0) from Prod.ext rfl hv2] at hv'
      exact hv' i⟩
  have heq : LinearMap.range R = LinearMap.range S := by
    refine Submodule.eq_of_le_of_finrank_le hle ((LinearMap.finrank_range_le S).trans ?_)
    rw [LinearMap.finrank_range_of_inj hR, finrank_pi_fintype, finrank_pi_fintype]
    exact Finset.sum_le_sum fun i _ => by
      rw [finrank_euclideanSpace_fin]; exact hk i
  refine ⟨fun u i => ?_, fun i p hp => ?_⟩
  · obtain ⟨q, hq⟩ := heq.ge ⟨u, rfl⟩
    exact LinearMap.mem_ker.1 (show S u i ∈ K i from (congrFun hq i) ▸ (q i).2)
  · intro w
    obtain ⟨u, hu⟩ := hle ⟨Pi.single i (⟨p, hp⟩ : K i), rfl⟩
    have hu' : ∀ j, (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl j)) z (u, 0),
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr j)) z (u, 0)) =
          ((Pi.single i (⟨p, hp⟩ : K i) : ∀ j, K j) j : E × E) := congrFun hu
    suffices u = Pi.single i w by
      have h := hu' i
      rw [this, Pi.single_eq_same] at h
      exact h
    funext j
    have h := h1 (u, 0) j
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (hu' j)
    dsimp only at ha hb
    rw [ha, hb] at h
    rcases eq_or_ne j i with rfl | hji
    · simpa [w] using h
    · simpa [Pi.single_eq_of_ne hji, Prod.mk_zero_zero] using h

variable [ConnectedSpace G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x, x ≠ 0 → 0 < Bc x x)

include hρ hinj hB hsym hpos in
/-- **Box charts.**  At a representation `φ` in an open `U` with minimal infinitesimal
centraliser and handles fixing only central vectors there is a family `τ` over a ball of
`(Fin g → ℝ ^ k) × ℝ ^ l` through `φ`, in `U` and analytic in `ρ`, with each cocycle exactly one
velocity.  The coordinate `m` is determined by the commutators, which are `M i m`, and with `u i`
it determines the pair of handle `i`, on which the motions of `u i` alone fill the kernel of the
linearised commutator.
An analytic map `χ` on an open set `W` of tuples in the algebra is inverse to the chart, and every
representation with values in `W` is in it. -/
theorem exists_boxChart {U : Set (π →* G)} (hUo : IsOpen[homTopology π G] U) {φ : π →* G}
    (hφU : φ ∈ U) (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (hgen : ∀ i z, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) z = z →
      chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) z = z → z ∈ centerSubmodule 𝓘(ℝ, E) G) :
    ∃ (k l : ℕ) (δ : ℝ)
      (τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G))
      (M : Fin g → EuclideanSpace ℝ (Fin l) → G) (W : Set (Fin g ⊕ Fin g → A))
      (χ : (Fin g ⊕ Fin g → A) → (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)),
      0 < δ ∧ τ 0 = φ ∧
      (∀ z ∈ ball 0 δ, τ z ∈ U ∧ τ z ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) ∧
      (∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt
        𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
        (fun q => τ q γ) z) ∧
      (∀ γ, AnalyticOnNhd ℝ (fun z => ρ (τ z γ)) (ball 0 δ)) ∧
      (∀ z ∈ ball 0 δ, ∀ u : π → E,
        (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
          ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ) ∧
      (∀ z ∈ ball 0 δ, ∀ i,
        ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2) ∧
      (∀ z ∈ ball (0 : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) δ,
        ∀ z' ∈ ball (0 : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) δ,
        (∀ i, M i z.2 = M i z'.2) → z.2 = z'.2) ∧
      (∀ z ∈ ball 0 δ, ∀ z' ∈ ball 0 δ, z.2 = z'.2 → ∀ i, z.1 i = z'.1 i →
        genValues e (τ z) (.inl i) = genValues e (τ z') (.inl i) ∧
          genValues e (τ z) (.inr i) = genValues e (τ z') (.inr i)) ∧
      (∀ z ∈ ball 0 δ, ∀ i, ∀ p : E × E,
        handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
            p = 0 →
          ∃! w : EuclideanSpace ℝ (Fin k),
            (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
              rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) =
                p) ∧
      IsOpen W ∧ AnalyticOnNhd ℝ χ W ∧
      (∀ z ∈ ball 0 δ, (fun s => ρ (genValues e (τ z) s)) ∈ W ∧
        χ (fun s => ρ (genValues e (τ z) s)) = z) ∧
      ∀ ψ : π →* G, (fun s => ρ (genValues e ψ s)) ∈ W →
        χ (fun s => ρ (genValues e ψ s)) ∈ ball 0 δ ∧
          τ (χ (fun s => ρ (genValues e ψ s))) = ψ := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨n, N, τ₀, hNo, -, h0N, hτ₀0, hτ₀min, hτ₀sm, hτ₀an, hτ₀nhds, hτ₀vel⟩ :=
    exists_analyticFamily hρ hinj e Bc hB hsym
      (fun a ha => by_contra fun h => (hpos a h).ne' (ha a)) hφ
  set k := finrank ℝ (E × E) -
    finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G))
  obtain ⟨Q, hQ⟩ := exists_handleForms hρ hinj e
    fun i => finrank_ker_handleMap_of_fixed_le_center Bc hB hsym hpos (hgen i)
  let Qm : (Fin g ⊕ Fin g → A) →L[ℝ] (Fin g → EuclideanSpace ℝ (Fin k)) :=
    ContinuousLinearMap.pi fun i => (Q i).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin g ⊕ Fin g => A) (Sum.inl i)).prod (ContinuousLinearMap.proj (Sum.inr i)))
  let cm : (Fin g ⊕ Fin g → A) → Fin g → A := fun v i =>
    v (.inl i) * v (.inr i) * Ring.inverse (v (.inl i)) * Ring.inverse (v (.inr i))
  let val : (π →* G) → (Fin g ⊕ Fin g → A) := fun ψ s => ρ (genValues e ψ s)
  have hunit : ∀ x : G, IsUnit (ρ x) := fun x => (ρ.toHomUnits x).isUnit
  have hcm : ∀ ψ i, cm (val ψ) i = ρ ⁅genValues e ψ (.inl i), genValues e ψ (.inr i)⁆ := by
    have hinv : ∀ x : G, Ring.inverse (ρ x) = ρ x⁻¹ := fun x => by
      show Ring.inverse ((ρ.toHomUnits x : Aˣ) : A) = _
      rw [Ring.inverse_unit, ← map_inv]
      rfl
    intro ψ i
    simp [cm, val, hinv, commutatorElement_def]
  have hcman : ∀ v : Fin g ⊕ Fin g → A, (∀ s, IsUnit (v s)) → AnalyticAt ℝ cm v := fun v hv => by
    have hp : ∀ s, AnalyticAt ℝ (fun v : Fin g ⊕ Fin g → A => v s) v := fun s =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => A) s).analyticAt v
    have hi : ∀ s, AnalyticAt ℝ (fun v : Fin g ⊕ Fin g → A => Ring.inverse (v s)) v := fun s =>
      AnalyticAt.comp (g := Ring.inverse) (analyticAt_inverse (hv s).unit) (hp s)
    exact AnalyticAt.pi fun i => (((hp _).mul (hp _)).mul (hi _)).mul (hi _)
  -- the derivatives of the coordinates along a family are given by the velocities
  have hd : ∀ {P : Type _} [NormedAddCommGroup P] [NormedSpace ℝ P] (ψ : P → π →* G) (p : P),
      (∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ψ q γ) p) →
      ∃ (D : P →L[ℝ] (Fin g → EuclideanSpace ℝ (Fin k))) (Dc : P →L[ℝ] (Fin g → A)),
        HasFDerivAt (fun q => Qm (val (ψ q))) D p ∧ HasFDerivAt (fun q => cm (val (ψ q))) Dc p ∧
        (∀ v i, D v i = Q i
          (repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (ψ q) (.inl i)) p v) *
              ρ (genValues e (ψ p) (.inl i)),
            repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (ψ q) (.inr i)) p v) *
              ρ (genValues e (ψ p) (.inr i)))) ∧
        ∀ v i, Dc v i = repDeriv ρ (handleMap (chartAdRep 𝓘(ℝ, E))
            (genValues e (ψ p) (.inl i)) (genValues e (ψ p) (.inr i))
            (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (ψ q) (.inl i)) p v,
              rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (ψ q) (.inr i)) p v)) *
          ρ ⁅genValues e (ψ p) (.inl i), genValues e (ψ p) (.inr i)⁆ := by
    intro P _ _ ψ p h
    exact ⟨_, _,
      Qm.hasFDerivAt.comp p (hasFDerivAt_pi.2 fun s => hasFDerivAt_rep_comp_right hρ (h _)),
      hasFDerivAt_pi.2 fun i =>
        (hasFDerivAt_rep_commutator hρ (h _) (h _)).congr_of_eventuallyEq
          (Eventually.of_forall fun q => hcm (ψ q) i),
      fun v i => rfl, fun v i => rfl⟩
  -- the forms on the commutators
  obtain ⟨D, Dc, hD, hDc, hD1, hD2⟩ := hd τ₀ 0 fun γ => hτ₀sm γ 0 h0N
  rw [hτ₀0] at hD1 hD2
  have hDsurj : Surjective D := fun q => by
    choose p hp using fun i => (hQ i (q i)).exists
    obtain ⟨u, hu, huv⟩ := exists_cocycle_of_forall_handleMap_eq_zero e φ p fun i => (hp i).1
    obtain ⟨w, hw, -⟩ := hτ₀vel 0 h0N u (by rwa [hτ₀0])
    refine ⟨w, funext fun i => (hD1 w i).trans ?_⟩
    rw [← (hp i).2, ← (huv i).1, ← (huv i).2]
    simp [genValues, hw, surfaceA, surfaceB]
  have hDinj : ∀ v, D v = 0 → Dc v = 0 → v = 0 := fun v h1 h2 => by
    refine (hτ₀vel 0 h0N (fun _ => 0) fun a b => by simp).unique
      (rightLogDeriv_eq_zero_of_generators e (fun γ => hτ₀sm γ 0 h0N) fun s => ?_) fun γ => by simp
    have hm : ∀ i, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e φ (.inl i))
        (genValues e φ (.inr i))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ₀ q) (.inl i)) 0 v,
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ₀ q) (.inr i)) 0 v) = 0 := fun i =>
      repDeriv_injective hρ hinj ((((hunit _).mul_left_eq_zero).1
        ((hD2 v i).symm.trans (congrFun h2 i))).trans (map_zero _).symm)
    have hp : ∀ i, (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ₀ q) (.inl i)) 0 v,
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ₀ q) (.inr i)) 0 v) = (0 : E × E) :=
      fun i => (hQ i 0).unique ⟨hm i, (hD1 v i).symm.trans (congrFun h1 i)⟩
        ⟨map_zero _, (congrArg (Q i) (Prod.ext (by simp) (by simp))).trans (map_zero _)⟩
    rcases s with i | i
    exacts [congrArg Prod.fst (hp i), congrArg Prod.snd (hp i)]
  obtain ⟨l, Λ, hbij⟩ := exists_bijective_prod_comp hDsurj Dc hDinj
  -- the chart
  let χ : (Fin g ⊕ Fin g → A) → (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) :=
    fun v => (Qm v - Qm (val φ), Λ (cm v) - Λ (cm (val φ)))
  have hχd : ∀ {P : Type _} [NormedAddCommGroup P] [NormedSpace ℝ P] {ψ : P → π →* G} {p : P}
      {D : P →L[ℝ] (Fin g → EuclideanSpace ℝ (Fin k))} {Dc : P →L[ℝ] (Fin g → A)},
      HasFDerivAt (fun q => Qm (val (ψ q))) D p → HasFDerivAt (fun q => cm (val (ψ q))) Dc p →
      HasFDerivAt (fun q => χ (val (ψ q))) (D.prod (Λ.comp Dc)) p :=
    fun h h' => (h.sub_const _).prodMk ((Λ.hasFDerivAt.comp _ h').sub_const _)
  obtain ⟨δ, τ, W, hδ, hτ0, hτU, hsm, han, hvel, hW, hχW, hinv, hright⟩ :=
    exists_chart_of_coordinates hρ hinj e hNo h0N hτ₀0 hτ₀min hτ₀sm hτ₀an hτ₀nhds hτ₀vel
      (χ := χ) (fun v hv => ((Qm.analyticAt v).sub analyticAt_const).prod
        (((Λ.analyticAt _).comp (hcman v hv)).sub analyticAt_const))
      (by simp [χ, val]) (by
        show Bijective (fderiv ℝ (fun z => χ (val (τ₀ z))) 0)
        rw [(hχd hD hDc).fderiv]
        exact hbij) hUo hφU
  -- at each point of the chart
  have hpt : ∀ z ∈ ball (0 : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) δ,
      (∀ v i, v.1 i = Q i
        (repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z v) *
            ρ (genValues e (τ z) (.inl i)),
          repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z v) *
            ρ (genValues e (τ z) (.inr i)))) ∧
      (∀ u i, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
        (genValues e (τ z) (.inr i))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (u, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (u, 0)) = 0) ∧
      ∀ i, ∀ p : E × E, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
          (genValues e (τ z) (.inr i)) p = 0 →
        let w := Q i (repDeriv ρ p.1 * ρ (genValues e (τ z) (.inl i)),
          repDeriv ρ p.2 * ρ (genValues e (τ z) (.inr i)))
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) =
            p := fun z hz => by
    obtain ⟨D, Dc, hD, hDc, hD1, hD2⟩ := hd τ z fun γ => hsm γ z hz
    have hid : ∀ v, (D v, Λ (Dc v)) = v := fun v => DFunLike.congr_fun
      ((hχd hD hDc).unique ((hasFDerivAt_id z).congr_of_eventuallyEq
        (Eventually.mono (isOpen_ball.mem_nhds hz) fun q hq => (hinv q hq).2))) v
    have h1 := fun v i => ((congrFun (congrArg Prod.fst (hid v)) i).symm.trans (hD1 v i))
    exact And.intro h1 (velocity_pair_of_chart e (fun u hu => (hvel z hz u hu).exists) h1
      (fun v => (congrArg Prod.snd (hid v)).symm.trans (congrArg Λ (funext fun i => hD2 v i)))
      fun i => le_finrank_ker_handleMap Bc hB hsym hpos)
  have hcomm : ∀ z ∈ ball 0 δ, ∀ z' ∈ ball 0 δ, z.2 = z'.2 → ∀ i,
      ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ =
        ⁅genValues e (τ z') (.inl i), genValues e (τ z') (.inr i)⁆ := by
    intro z hz z' hz' h2 i
    refine hinj (eq_of_fderiv_apply_sub_eq_zero
      (f := fun q => ρ ⁅genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)⁆) (convex_ball 0 δ)
      hz hz'
      (fun w hw => (hasFDerivAt_rep_commutator hρ (hsm _ w hw) (hsm _ w hw)).differentiableAt)
      fun w hw => ?_)
    rw [(hasFDerivAt_rep_commutator hρ (a := fun q => genValues e (τ q) (.inl i))
      (b := fun q => genValues e (τ q) (.inr i)) (hsm _ w hw) (hsm _ w hw)).fderiv]
    show repDeriv ρ (handleMap _ _ _ (_, _)) * _ = 0
    rw [show z' - z = (z'.1 - z.1, 0) from Prod.ext rfl (sub_eq_zero.2 h2.symm)]
    exact (congrArg (fun x => repDeriv ρ x * _) ((hpt w hw).2.1 (z'.1 - z.1) i)).trans (by simp)
  have h0 : ∀ z ∈ ball (0 : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) δ,
      ((0 : Fin g → EuclideanSpace ℝ (Fin k)), z.2) ∈ ball 0 δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_le_of_lt (by simp [Prod.norm_def]) hz
  refine ⟨k, l, δ, τ,
    fun i m => ⁅genValues e (τ (0, m)) (.inl i), genValues e (τ (0, m)) (.inr i)⁆,
    W, χ, hδ, hτ0, hτU, hsm, han, hvel, fun z hz => hcomm z hz (0, z.2) (h0 z hz) rfl,
    fun z hz z' hz' h => ?_, fun z hz z' hz' h2 i h1 => ?_, fun z hz i p hp => ?_, hW, hχW,
    hinv, hright⟩
  · rw [← congrArg Prod.snd (hinv z hz).2, ← congrArg Prod.snd (hinv z' hz').2]
    refine congrArg (fun c => Λ c - Λ (cm (val φ))) (funext fun i => ?_)
    rw [hcm, hcm, hcomm z hz (0, z.2) (h0 z hz) rfl, hcomm z' hz' (0, z'.2) (h0 z' hz') rfl]
    exact congrArg ρ (h i)
  · have hzero : ∀ w ∈ ball 0 δ,
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) w (z' - z),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) w (z' - z)) =
            (0 : E × E) := by
      intro w hw
      rw [show z' - z = (z'.1 - z.1, 0) from Prod.ext rfl (sub_eq_zero.2 h2.symm)]
      have h := (hpt w hw).2.2 i _ ((hpt w hw).2.1 (z'.1 - z.1) i)
      simp only [← (hpt w hw).1 (z'.1 - z.1, 0) i, Pi.sub_apply, h1, sub_self, Pi.single_zero,
        Prod.mk_zero_zero, map_zero] at h
      exact h.symm
    have hs : ∀ s, (∀ w ∈ ball 0 δ, rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) w
        (z' - z) = 0) → genValues e (τ z) s = genValues e (τ z') s := fun s hs =>
      hinj (eq_of_fderiv_apply_sub_eq_zero (f := fun q => ρ (genValues e (τ q) s))
        (convex_ball 0 δ) hz hz'
        (fun w hw => (hasFDerivAt_rep_comp_right hρ (hsm _ w hw)).differentiableAt) fun w hw => by
        rw [(hasFDerivAt_rep_comp_right hρ (x := fun q => genValues e (τ q) s)
          (hsm _ w hw)).fderiv]
        show repDeriv ρ (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) w (z' - z)) * _ = 0
        rw [hs w hw]
        simp)
    exact ⟨hs _ fun w hw => congrArg Prod.fst (hzero w hw),
      hs _ fun w hw => congrArg Prod.snd (hzero w hw)⟩
  · refine ⟨_, (hpt z hz).2.2 i p hp, fun w hw => ?_⟩
    have h := (hpt z hz).1 (Pi.single i w, 0) i
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hw
    dsimp only at ha hb
    rw [ha, hb] at h
    simpa using h

end Goldman.CompactErgodicity
