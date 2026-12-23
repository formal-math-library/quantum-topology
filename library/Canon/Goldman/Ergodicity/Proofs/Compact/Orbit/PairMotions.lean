/-
Words of twist flows as motions of representations of a surface group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairFlows
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Lemmas.Goldman.Symplectic.HomChart
import Canon.Lemmas.Lie.RepresentationDifferential

/-!
# Motions of representations

Let `ι` be a faithful unitary representation of the compact group `G` and let the fields `Λ M w`
be fixed, at `M = ι k`, by the adjoint action of `k`.  The tuples `ι ∘ genValues e ψ` of
representations `ψ` of a surface group are then kept by the words of twist flows of neighbouring
handles, so each word is a motion of representations, undone by the inverse word and smooth along
smooth families.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_pairMotion`: the motions.
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ}
  [CompactSpace G] [T2Space G] {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι)

variable (hinj : Injective ι)
  (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)

include hι hinj in
/-- The exponential of a differential is a value of the representation. -/
theorem exp_smul_repDeriv_mem (X : E) (t : ℝ) :
    NormedSpace.exp (t • repDeriv (E := E) ι X) ∈ MonoidHom.mrange ι := by
  obtain ⟨ex, hex, -⟩ := exists_smooth_exponential (E := E) hι hinj
  exact ⟨ex (t • X), by rw [hex, map_smul]⟩

include hι hinj hunit in
/-- The differential of a unitary representation is skew-adjoint. -/
theorem star_repDeriv (X : E) : star (repDeriv (E := E) ι X) = -repDeriv ι X := by
  set Y := repDeriv (E := E) ι X
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  let σ := LinearMap.toContinuousLinearMap
    (starLinearEquiv ℝ (A := Matrix (Fin N) (Fin N) ℂ)).toLinearMap
  have hs : HasDerivAt (fun t : ℝ => star (NormedSpace.exp (t • Y))) (star Y) 0 :=
    σ.hasFDerivAt.comp_hasDerivAt 0 hd
  have hu := (hs.mul hd).unique ((hasDerivAt_const (0 : ℝ)
    (1 : Matrix (Fin N) (Fin N) ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      obtain ⟨k, hk⟩ := exp_smul_repDeriv_mem hι hinj X t
      simp only [Pi.mul_apply, show NormedSpace.exp (t • Y) = ι k from hk.symm]
      exact Matrix.mem_unitaryGroup_iff'.1 (hunit k)))
  exact eq_neg_of_add_eq_zero_left (by simpa using hu)

include hunit in
omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem star_rep (k : G) : star (ι k) = ι k⁻¹ :=
  left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (hunit k))
    (by rw [← map_mul, mul_inv_cancel, map_one])

variable {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)

include hι hinj hunit hΛ in
/-- A word keeps the tuples of values and the value of the relator. -/
theorem exists_tuple_eq_move (x : Fin g ⊕ Fin g → G)
    (w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ)) :
    ∃ y : Fin g ⊕ Fin g → G,
      ι ∘ y = w.foldr (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y) (ι ∘ x) ∧
      FreeGroup.lift y (freeRelator g) = FreeGroup.lift x (freeRelator g) := by
  let S := MonoidHom.mrange ι
  have hSu : S ≤ unitary _ := by rintro _ ⟨k, rfl⟩; exact hunit k
  have hS : ∀ u ∈ S, star u ∈ S := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k⁻¹, (star_rep hunit k).symm⟩
  have hexp := exp_smul_repDeriv_mem (E := E) hι hinj
  have hfix : ∀ k ∈ S, ∀ v, Commute k (repDeriv ι (Λ k v)) := by
    rintro _ ⟨k, rfl⟩ v
    have h := congrArg (· * ι k) ((congrArg (repDeriv ι) (hΛ k v)).symm.trans
      (repDeriv_chartAd hι k _))
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h
    exact h.symm
  have hx : ∀ k, (ι ∘ x) k ∈ S := fun k => ⟨_, rfl⟩
  choose y hy using pairMove_mem (F := fun v M => Λ M v) hSu hS hexp hx w
  have hcomm : ∀ z : Fin g ⊕ Fin g → G,
      (List.ofFn fun k => ι (z (.inl k)) * ι (z (.inr k)) * star (ι (z (.inl k))) *
        star (ι (z (.inr k)))).prod = ι (FreeGroup.lift z (freeRelator g)) := fun z => by
    rw [freeRelator, map_commutatorPrefix, commutatorPrefix_self, map_list_prod, List.map_ofFn]
    simp [comp_def, commutatorElement_def, star_rep hunit, map_mul]
  have h := prod_commutator_pairMove (F := fun v M => Λ M v) hSu hS hexp hfix hx w
  simp only [← hy, comp_apply, hcomm] at h
  exact ⟨y, funext hy, hinj h⟩

include hι hinj hunit hΛ in
/-- A word keeps the tuples of values of representations. -/
theorem exists_genValues_eq_move (ψ : π →* G)
    (w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ)) :
    ∃ φ : π →* G, ι ∘ genValues e φ =
      w.foldr (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y)
        (ι ∘ genValues e ψ) := by
  obtain ⟨y, hy, hR⟩ := exists_tuple_eq_move hι hinj hunit hΛ (genValues e ψ) w
  refine ⟨homOfValues e y (hR.trans (lift_genValues_freeRelator e ψ)), ?_⟩
  rw [genValues_homOfValues, hy]

include hι hinj hunit hΛ in
/-- **Words of twist flows as motions.**  There is one map of representations for each word, the
word on the values of the generators; inverse words undo, and along smooth families the maps are
smooth in the times and the parameter. -/
theorem exists_pairMotion (hΛa : AnalyticOnNhd ℝ Λ univ) :
    ∃ Φ : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ) →
        (π →* G) → (π →* G),
      (∀ w ψ, ι ∘ genValues e (Φ w ψ) =
        w.foldr (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y)
          (ι ∘ genValues e ψ)) ∧
      (∀ ψ, Φ [] ψ = ψ) ∧ (∀ v w ψ, Φ (v ++ w) ψ = Φ v (Φ w ψ)) ∧
      (∀ w ψ, Φ (w.reverse.map fun q => (q.1, -q.2)) (Φ w ψ) = ψ) ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ)
        (l : Fin n → {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E))
        (s : P → Fin n → ℝ) (τ : P → (π →* G)) (q : P), ContDiffAt ℝ ∞ s q →
        (∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun z => τ z γ) q) →
        ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞
          (fun z => Φ (List.ofFn fun k => (l k, s z k)) (τ z) γ) q := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  choose Φ hΦ using fun w ψ => exists_genValues_eq_move hι hinj hunit e hΛ ψ w
  have hext : ∀ {φ φ' : π →* G}, ι ∘ genValues e φ = ι ∘ genValues e φ' → φ = φ' := fun h =>
    genValues_injective e (hinj.comp_left h)
  have hskew := star_repDeriv (E := E) hι hinj hunit
  have hF : ∀ v : E, AnalyticOnNhd ℝ (fun M => Λ M v) univ := fun v M hM =>
    ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)
  refine ⟨Φ, hΦ, fun ψ => hext (by simp [hΦ]),
    fun v w ψ => hext (by simp [hΦ, List.foldr_append]),
    fun w ψ => hext ?_, ?_⟩
  · rw [hΦ, hΦ]
    exact move_back_move (pairFlow_neg_pairFlow hskew) w _
  intro P _ _ n l s τ q hs hτ γ
  have hg : ∀ k, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞
      (fun z => genValues e (Φ (List.ofFn fun k => (l k, s z k)) (τ z)) k) q := fun k => by
    have hv : ∀ j, ContDiffAt ℝ ∞ (fun z => ι (genValues e (τ z) j)) q := fun j =>
      ((contMDiff_rep hι _).comp q (hτ _)).contDiffAt
    have hm : ContDiffAt ℝ ∞
        (fun z => (List.ofFn fun k => (l k, s z k)).foldr
          (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y)
          (ι ∘ genValues e (τ z))) q :=
      ((analyticOnNhd_move (analyticOnNhd_pairFlow hF) n l _ (mem_univ _)).contDiffAt).comp
        (f := fun z => (s z, ι ∘ genValues e (τ z))) q (hs.prodMk (contDiffAt_pi.2 hv))
    have hk : ContDiffAt ℝ ∞
        (fun z => ι (genValues e (Φ (List.ofFn fun k => (l k, s z k)) (τ z)) k)) q :=
      (contDiffAt_pi.1 hm k).congr_of_eventuallyEq
        (Eventually.of_forall fun z => congrFun (hΦ _ (τ z)) k)
    refine contMDiffAt_of_rep_comp hι hinj ?_ hk
    rw [(hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuousAt_iff]
    exact hk.continuousAt
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
  obtain rfl : γ = e.symm (PresentedGroup.mk _ w) := e.eq_symm_apply.2 hw.symm
  simp only [apply_symm_mk]
  clear hw
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiffAt_const
  | of s => simpa using hg s
  | inv_of s _ => simpa using (hg s).inv
  | mul v v' hv hv' =>
    simp only [map_mul]
    exact hv.mul hv'

end Goldman.CompactErgodicity.Orbit
