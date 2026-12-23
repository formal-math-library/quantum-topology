/-
Regular neighbourhoods of simple closed curves in three-manifolds.
-/
import Canon.EulerStructure.Translate
import Canon.Lemmas.EulerStructure.Bijection.Proofs.TwistedFrame
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Regular neighbourhoods of simple closed curves

A smooth simple closed curve in a three-manifold has a regular neighbourhood: a solid torus, or a
solid Klein bottle if the curve turns the orientation over.  The curve is moved by a frame, which
after one turn comes back up to the sign of its last vector, and retracted to the manifold.

## Main results

* `SmoothEulerStructure.exists_isRegularNeighborhood_of_core`: neighbourhoods from germs.
* `SmoothEulerStructure.exists_isRegularNeighborhood_of_retraction`: curves in a retract.
-/

open Set Filter Metric Function Module
open HandleCalculus.Wall (squash)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Φ : ℝ × ℂ → M} {τ : ℂ ≃ₗᵢ[ℝ] ℂ}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A map which is invariant under one turn is invariant under all. -/
theorem apply_turn (hturn : ∀ s z, Φ (s + 2 * Real.pi, τ z) = Φ (s, z)) (k : ℤ) (p : ℝ × ℂ) :
    Φ (p.1 + k * (2 * Real.pi), (τ ^ k) p.2) = Φ p := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← hturn (p.1 + ((n : ℤ) : ℝ) * (2 * Real.pi)), add_comm (n : ℤ) 1, zpow_one_add]
    congr 2
    push_cast
    ring
  | pred n ih =>
    rw [← hturn, ← ih]
    congr 2
    · push_cast
      ring
    · show (τ * τ ^ (-n - 1 : ℤ)) p.2 = (τ ^ (-n : ℤ)) p.2
      rw [← zpow_one_add, add_sub_cancel]

/-- **Regular neighbourhoods from germs.**  A map which is invariant under a turn and is near a
simple closed curve a local diffeomorphism gives the curve a regular neighbourhood. -/
theorem exists_isRegularNeighborhood_of_core [T2Space M] (hτ : τ = 1 ∨ τ = Complex.conjLIE)
    (hd : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ Φ (s, 0))
    (hturn : ∀ s z, Φ (s + 2 * Real.pi, τ z) = Φ (s, z))
    (hinj : ∀ s t, Φ (s, 0) = Φ (t, 0) → ∃ k : ℤ, t = s + k * (2 * Real.pi)) :
    ∃ V, IsRegularNeighborhood I V ∧ ∀ s, V (s, 0) = Φ (s, 0) := by
  have hπ := Real.pi_pos
  -- near the curve points within half a turn have different images
  let K : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, q.1 + q.2)) ''
    (Icc 0 (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hnear : ∀ x ∈ K, ∀ᶠ q : (ℂ × ℂ) × ℝ × ℝ in 𝓝 (0, x),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ Φ (q.2.1, q.1.1) ∧
        (Φ (q.2.1, q.1.1) = Φ (q.2.2, q.1.2) → (q.2.1, q.1.1) = (q.2.2, q.1.2)) := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨Ψ, hΨs, hΨ⟩ := hd s
    have h1 : ∀ᶠ q : (ℂ × ℂ) × ℝ × ℝ in 𝓝 (0, s, s + t), (q.2.1, q.1.1) ∈ Ψ.source :=
      ContinuousAt.eventually_mem (f := fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.1, q.1.1)) (by fun_prop)
        (Ψ.open_source.mem_nhds hΨs)
    refine (h1.mono fun q hq => ⟨Ψ, hq, hΨ⟩).and ?_
    by_cases hc : Φ (s, 0) = Φ (s + t, 0)
    · obtain ⟨k, hk⟩ := hinj s (s + t) hc
      rw [add_right_inj] at hk
      subst hk
      obtain rfl : k = 0 := by
        have h2 : (-1 : ℝ) < k := by nlinarith [ht.1]
        have h3 : (k : ℝ) < 1 := by nlinarith [ht.2]
        have h2' : -1 < k := by exact_mod_cast h2
        have h3' : k < 1 := by exact_mod_cast h3
        omega
      have h2 : ∀ᶠ q : (ℂ × ℂ) × ℝ × ℝ in 𝓝 (0, s, s + ((0 : ℤ) : ℝ) * (2 * Real.pi)),
          (q.2.2, q.1.2) ∈ Ψ.source :=
        ContinuousAt.eventually_mem (f := fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.2, q.1.2)) (by fun_prop)
          (Ψ.open_source.mem_nhds (by simpa using hΨs))
      filter_upwards [h1, h2] with q hq hq' h
      exact Ψ.injOn hq hq' ((hΨ hq).symm.trans (h.trans (hΨ hq')))
    · have h2 : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ => Φ (q.2.1, q.1.1)) (𝓝 (0, s, s + t))
          (𝓝 (Φ (s, 0))) :=
        ContinuousAt.comp (f := fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.1, q.1.1)) (g := Φ)
          (hd s).contMDiffAt.continuousAt (by fun_prop)
      have h3 : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ => Φ (q.2.2, q.1.2)) (𝓝 (0, s, s + t))
          (𝓝 (Φ (s + t, 0))) :=
        ContinuousAt.comp (f := fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.2, q.1.2)) (g := Φ)
          (hd (s + t)).contMDiffAt.continuousAt (by fun_prop)
      filter_upwards [(h2.prodMk_nhds h3).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hc)]
        with q h h' using absurd h' h
  obtain ⟨ε, hε, hΦ⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ × ℂ)) (P := fun z x =>
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ Φ (x.1, z.1) ∧
        (Φ (x.1, z.1) = Φ (x.2, z.2) → (x.1, z.1) = (x.2, z.2))) hnear)
  have hfloor : ∀ t : ℝ, t + (-⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
    fun t => by
      have h1 := Int.floor_le (t / (2 * Real.pi))
      have h2 := (Int.lt_floor_add_one (t / (2 * Real.pi))).le
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_le_iff₀ Real.two_pi_pos] at h2
      push_cast
      exact ⟨by linarith, by linarith⟩
  have hround : ∀ t : ℝ, t + (-round (t / (2 * Real.pi)) : ℤ) * (2 * Real.pi) ∈
      Icc (-Real.pi) Real.pi := fun t => by
    have h1 := abs_le.1 (abs_sub_round (t / (2 * Real.pi)))
    have h2 : t / (2 * Real.pi) * (2 * Real.pi) = t := div_mul_cancel₀ _ Real.two_pi_pos.ne'
    push_cast
    constructor <;> nlinarith [h1.1, h1.2]
  -- so this holds all along the curve
  have hd' : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ Φ p := fun p hp => by
    set k : ℤ := -⌊p.1 / (2 * Real.pi)⌋
    have h1 := (hΦ (y := ((τ ^ k) p.2, 0)) (by simpa using hp) _
      ⟨(p.1 + k * (2 * Real.pi), 0), ⟨hfloor p.1, by simp [hπ.le]⟩, rfl⟩).1
    have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × ℂ => (p.1 + k * (2 * Real.pi), (τ ^ k) p.2)) := by
      have h := ((Diffeomorph.mk (Equiv.addRight (k * (2 * Real.pi)))
        (contDiff_id.add contDiff_const).contMDiff (contDiff_id.sub contDiff_const).contMDiff :
          ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).isLocalDiffeomorph).prodMap
        ((τ ^ k).toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have h3 := IsLocalDiffeomorphAt.comp _ _ (h2 p) h1
    rwa [show Φ ∘ (fun p : ℝ × ℂ => (p.1 + k * (2 * Real.pi), (τ ^ k) p.2)) = Φ from
      funext (apply_turn hturn k)] at h3
  have hΦ' : ∀ p q : ℝ × ℂ, ‖p.2‖ < ε → ‖q.2‖ < ε → Φ p = Φ q →
      ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), (τ ^ k) p.2) := fun p q hp hq h => by
    set j : ℤ := -⌊p.1 / (2 * Real.pi)⌋
    set l : ℤ := -round ((q.1 - (p.1 + j * (2 * Real.pi))) / (2 * Real.pi))
    have h1 := (hΦ (y := ((τ ^ j) p.2, (τ ^ l) q.2)) (by simpa using ⟨hp, hq⟩) _
      ⟨(p.1 + j * (2 * Real.pi), _), ⟨hfloor p.1, hround (q.1 - (p.1 + j * (2 * Real.pi)))⟩, rfl⟩).2
    have h2 : Φ (p.1 + j * (2 * Real.pi), (τ ^ j) p.2) = Φ (p.1 + j * (2 * Real.pi) +
        (q.1 - (p.1 + j * (2 * Real.pi)) + l * (2 * Real.pi)), (τ ^ l) q.2) := by
      rw [apply_turn hturn j p, h, ← apply_turn hturn l q]
      congr 2
      ring
    obtain ⟨h3, h4⟩ := Prod.mk_inj.1 (h1 h2)
    refine ⟨j - l, Prod.ext (by push_cast; linarith) ((τ ^ l).injective ?_)⟩
    show (τ ^ l) q.2 = (τ ^ l * τ ^ (j - l)) p.2
    rw [← zpow_add, add_sub_cancel]
    exact h4.symm
  have hs : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × ℂ => (p.1, squash ε p.2)) := by
    have h := (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (HandleCalculus.Wall.isLocalDiffeomorph_squash (E := ℂ) hε)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hlt := HandleCalculus.Wall.norm_squash_lt (E := ℂ) hε
  have hτs : ∀ (k : ℤ) (z : ℂ), squash ε ((τ ^ k) z) = (τ ^ k) (squash ε z) := fun k z => by
    simp only [squash, (τ ^ k).norm_map, map_smul]
  refine ⟨Φ ∘ fun p => (p.1, squash ε p.2), ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hs p)
    (hd' _ (hlt p.2)), τ, hτ, fun p q => ⟨fun h => ?_, ?_⟩⟩, fun s => ?_⟩
  · obtain ⟨k, hk⟩ := hΦ' (p.1, squash ε p.2) (q.1, squash ε q.2) (hlt p.2) (hlt q.2) h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 hk
    exact ⟨k, Prod.ext h1 (HandleCalculus.Wall.injective_squash hε (h2.trans (hτs k p.2).symm))⟩
  · rintro ⟨k, rfl⟩
    show Φ (p.1, squash ε p.2) = Φ (p.1 + k * (2 * Real.pi), squash ε ((τ ^ k) p.2))
    rw [hτs]
    exact (apply_turn hturn k (p.1, squash ε p.2)).symm
  · show Φ (s, squash ε 0) = _
    rw [HandleCalculus.Wall.squash_zero]

/-- **Simple closed curves in a retract**: a smooth simple closed curve in a three-manifold that is
a smooth retract of an open set of a Euclidean space has a regular neighbourhood. -/
theorem exists_isRegularNeighborhood_of_retraction [T2Space M] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {N : ℕ}
    {ι : Y → EuclideanSpace ℝ (Fin N)} {U : Set (EuclideanSpace ℝ (Fin N))}
    {r : EuclideanSpace ℝ (Fin N) → Y} (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 3) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    {c : ℝ → Y} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c)
    (hcT : ∀ s t, c s = c t ↔ ∃ k : ℤ, t = s + k * (2 * Real.pi))
    (hc' : ∀ s, Injective (mfderiv 𝓘(ℝ) (𝓡 3) c s)) {j : Y → M}
    (hj : IsLocalDiffeomorph (𝓡 3) I ∞ j) (hji : Injective j) :
    ∃ V, IsRegularNeighborhood I V ∧ ∀ s, V (s, 0) = j (c s) := by
  let D : Y → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    mfderiv (𝓡 N) (𝓡 3) r (ι x)
  let A : Y → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun x =>
    mfderiv (𝓡 3) (𝓡 N) ι x
  have hrd : ∀ x, MDifferentiableAt (𝓡 N) (𝓡 3) r (ι x) := fun x =>
    (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have hDA : ∀ x v, D x (A x v) = v := fun x v => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) (r ∘ ι) x =
        (mfderiv (𝓡 N) (𝓡 3) r (ι x)).comp (mfderiv (𝓡 3) (𝓡 N) ι x) :=
      mfderiv_comp x (hrd x) (hι.mdifferentiableAt (by simp))
    rw [show r ∘ ι = id from funext hinv, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hper : ∀ s, c (s + 2 * Real.pi) = c s := fun s => ((hcT _ _).2 ⟨1, by simp⟩).symm
  -- the curve in the Euclidean space, and the projections to the tangent spaces along it
  let c₀ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => ι (c s)
  have hc₀ : ContDiff ℝ ∞ c₀ := contMDiff_iff_contDiff.1 (hι.comp hc)
  let P : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s =>
    fderiv ℝ (fun x => ι (r x)) (c₀ s)
  have hρ : ContDiffOn ℝ ∞ (fun x => ι (r x)) U :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
  have hP : ContDiff ℝ ∞ P :=
    contDiffOn_univ.1 ((hρ.fderiv_of_isOpen hU (by simp)).comp hc₀.contDiffOn fun s _ => hmem _)
  have hPeq : ∀ s u, P s u = A (c s) (D (c s) u) := fun s u => by
    have h1 : mfderiv (𝓡 N) (𝓡 N) (ι ∘ r) (ι (c s)) =
        (mfderiv (𝓡 3) (𝓡 N) ι (r (ι (c s)))).comp (mfderiv (𝓡 N) (𝓡 3) r (ι (c s))) :=
      mfderiv_comp _ (hι.mdifferentiableAt (by simp)) (hrd _)
    rw [mfderiv_eq_fderiv, hinv] at h1
    exact DFunLike.congr_fun h1 u
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => mfderiv 𝓘(ℝ) (𝓡 3) c s (1 : ℝ)
  set w : ℝ → EuclideanSpace ℝ (Fin N) := deriv c₀ with hwdef
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_deriv.1 hc₀).2
  have hwv : ∀ s, w s = A (c s) (v s) := fun s => by
    have h1 : mfderiv 𝓘(ℝ) (𝓡 N) c₀ s =
        (mfderiv (𝓡 3) (𝓡 N) ι (c s)).comp (mfderiv 𝓘(ℝ) (𝓡 3) c s) :=
      mfderiv_comp s (hι.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    rw [hwdef, ← fderiv_apply_one_eq_deriv, h1]
    rfl
  have hAinj : ∀ x, Injective (A x) := fun x a b hab => by rw [← hDA x a, hab, hDA]
  have hw0 : ∀ s, w s ≠ 0 := fun s h => one_ne_zero (α := ℝ) <| hc' s <|
    ((hAinj _) (((hwv s).symm.trans h).trans (map_zero _).symm)).trans (map_zero _).symm
  have hPP : ∀ s, P s * P s = P s := fun s => ContinuousLinearMap.ext fun u => by
    show P s (P s u) = P s u
    rw [hPeq, hPeq, hDA]
  have hPw : ∀ s, P s (w s) = w s := fun s => by rw [hPeq, hwv, hDA]
  have hrank : ∀ s, finrank ℝ (LinearMap.range (P s).toLinearMap) = 3 := fun s => by
    have h : (P s).toLinearMap = (A (c s)).toLinearMap.comp (D (c s)).toLinearMap :=
      LinearMap.ext (hPeq s)
    rw [h, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 fun y => ⟨_, hDA (c s) y⟩),
      LinearMap.finrank_range_of_inj (hAinj _), finrank_euclideanSpace_fin]
  obtain ⟨k, n, hn, hnT, hind⟩ := exists_twisted_frame hP hPP hrank hw hw0 hPw (T := 2 * Real.pi)
    (fun s => by simp only [P, c₀, hper]) (fun s => by
      rw [hwdef, ← deriv_comp_add_const]
      simp only [c₀, hper])
  -- the curve moved by the frame
  let g : ℝ × ℂ → EuclideanSpace ℝ (Fin N) := fun p => c₀ p.1 + p.2.re • k + p.2.im • n p.1
  have hg : ContDiff ℝ ∞ g := ((hc₀.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hn.comp contDiff_fst))
  have hg0 : ∀ s, g (s, 0) = ι (c s) := fun s => by simp [g, c₀]
  obtain ⟨τ, hτ, hgτ⟩ : ∃ τ : ℂ ≃ₗᵢ[ℝ] ℂ, (τ = 1 ∨ τ = Complex.conjLIE) ∧
      ∀ s z, g (s + 2 * Real.pi, τ z) = g (s, z) := by
    rcases hnT with h | h
    · exact ⟨1, Or.inl rfl, fun s z => by simp [g, c₀, hper, h]⟩
    · exact ⟨Complex.conjLIE, Or.inr rfl, fun s z => by simp [g, c₀, hper, h]⟩
  have hd : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (r ∘ g) (s, 0) := fun s => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by rw [hg0]; exact hmem _))] with q hq
      exact (hr.contMDiffAt (hU.mem_nhds hq)).comp q hg.contMDiff.contMDiffAt
    · have h1 : HasFDerivAt (fun p : ℝ × ℂ => c₀ p.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (w s)) (s, 0) :=
        (HasFDerivAt.comp (g := c₀) (f := Prod.fst) (s, (0 : ℂ))
          (hc₀.differentiable (by simp) s).hasDerivAt.hasFDerivAt hasFDerivAt_fst).congr_fderiv
            (by ext <;> simp [w])
      have h2 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re • k)
          ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight k) (s, 0) :=
        ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight k).hasFDerivAt
      have h3 : HasFDerivAt (fun p : ℝ × ℂ => p.2.im • n p.1)
          ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (n s)) (s, 0) :=
        ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.smul
          ((hn.differentiable (by simp) s).hasFDerivAt.comp (s, (0 : ℂ))
            hasFDerivAt_fst)).congr_fderiv (by ext <;> simp)
      have h4 : HasMFDerivAt (𝓡 N) (𝓡 3) r (g (s, 0)) (D (c s)) := by
        rw [hg0]
        exact (hrd _).hasMFDerivAt
      let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (D (c s)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (w s) +
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight k +
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (n s))
      have h5 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (r ∘ g) (s, 0) = L :=
        (h4.comp (s, 0) ((h1.add h2).add h3).hasMFDerivAt).mfderiv
      have h6 : Injective L := (injective_iff_map_eq_zero _).2 fun x hx => by
        have h7 : P s (x.1 • w s + x.2.re • k + x.2.im • n s) = 0 :=
          (hPeq s _).trans ((congrArg (A (c s)) hx).trans (map_zero _))
        rw [map_add, map_add, map_smul, map_smul, map_smul, hPw] at h7
        obtain ⟨h8, h9, h10⟩ := hind s _ _ _ h7
        exact Prod.ext h8 (Complex.ext h9 h10)
      rw [h5]
      exact ⟨h6, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L.toLinearMap) (by simp)).1 h6⟩
  obtain ⟨V, hV, hV0⟩ := exists_isRegularNeighborhood_of_core (I := I) (Φ := j ∘ r ∘ g) hτ
    (fun s => IsLocalDiffeomorphAt.comp _ _ (hd s) (hj _))
    (fun s z => by simp only [comp_apply, hgτ])
    fun s t h => (hcT s t).1 (hji (by simpa only [comp_apply, hg0, hinv] using h))
  exact ⟨V, hV, fun s => (hV0 s).trans (by simp only [comp_apply, hg0, hinv])⟩

end SmoothEulerStructure
