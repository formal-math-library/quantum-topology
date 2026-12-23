/-
Turns of families, of changes of frame and of sums with spheres.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Turns of the moves of representatives

The half turn carries continuous families of representatives to continuous families with the ends
exchanged, changes of frame by a time to changes by the opposite time, and sums with spheres to
sums with spheres, the complex coordinates on the cokernels being the same.

## Main results

* `FarFloer.Signs.isContinuousFamily_turnRep`: families.
* `FarFloer.Signs.turnBorder_transport_reframe`: changes of frame.
* `FarFloer.Signs.isSphereSum_turnRep`: sums with spheres.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.StripTurn (turn turn_turn turn_apply turn_mem_strip_iff contDiff_turn)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A change of frame commutes with the turn of right-hand sides, the time changing its sign. -/
theorem turnOut_reframe (r q : StripRep d X) (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    turnOut d (r.reframe q c f) = (turnRep r).reframe (turnRep q) (-c) (turnOut d f) := by
  funext p
  simp [StripRep.reframe, turn_apply]
  ring_nf

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A change of frame commutes with the turn of unknowns, the time changing its sign. -/
theorem turnBack_reframe (r q : StripRep d X) (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    turnBack d (r.reframe q c f) = (turnRep r).reframe (turnRep q) (-c) (turnBack d f) := by
  funext p
  simp [StripRep.reframe, turn_apply]
  ring_nf

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A turned border carried by a change of frame. -/
theorem turnBorder_transport_reframe (r q : StripRep d X) (c : ℝ) (b : StripBorder d) :
    turnBorder (b.transport (r.reframe q c) (q.reframe r (-c))) =
      (turnBorder b).transport ((turnRep r).reframe (turnRep q) (-c))
        ((turnRep q).reframe (turnRep r) c) := by
  have hback : ∀ u, q.reframe r (-c) (turnBack d u) =
      turnBack d ((turnRep q).reframe (turnRep r) c u) := fun u => by
    have h := turnBack_reframe q r (-c) (turnBack d u)
    rw [neg_neg, turnBack_turnBack] at h
    rw [← h, turnBack_turnBack]
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [turnBorder, Border.transport, turnOut_reframe, hback]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A uniform end turns into the other end. -/
theorem hasUniformEnd_turnRep {r : ℝ → StripRep d X} {z : X} {σ : ℤˣ}
    (h : StripRep.HasUniformEnd r z σ) :
    StripRep.HasUniformEnd (fun τ => turnRep (r τ)) z (-σ) := fun ε hε => by
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR τ hτ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t) (-t')
    (by simpa using ht) (by simpa using ht')
  simp only [frameInChart_turnRep, map_turnRep, potential_turnRep, turn_apply]
  exact ⟨h1, h2, h3, by rwa [neg_sub_neg, norm_sub_rev]⟩

/-- **A continuous family turns into one** with the ends exchanged. -/
theorem isContinuousFamily_turnRep {r : ℝ → StripRep d X} {x y : X}
    (h : StripRep.IsContinuousFamily r x y) :
    StripRep.IsContinuousFamily (fun τ => turnRep (r τ)) y x := by
  obtain ⟨h1, h2, hx, hy⟩ := h
  have ht := (contDiff_turn (n := 0)).continuous
  refine ⟨h1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, turn a.2.1, a.2.2))
      (continuous_fst.prodMk ((ht.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn
      fun a ha => ⟨ha.1, turn_mem_strip_iff.2 ha.2.1, ha.2.2⟩,
    (h2.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, turn a.2))
      (continuous_fst.prodMk (ht.comp continuous_snd)).continuousOn
      fun a ha => ⟨ha.1, turn_mem_strip_iff.2 ha.2⟩).neg, hasUniformEnd_turnRep hy, ?_⟩
  simpa using hasUniformEnd_turnRep hx

section Sphere

/-- The sphere turned by a half turn about its two poles. -/
def negSphere : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨(Homeomorph.neg ℂ).onePointCongr, (Homeomorph.neg ℂ).onePointCongr.continuous⟩

/-- The distance of turned points. -/
theorem distFrom_turn (c q : ℝ × ℝ) :
    StripRep.distFrom (turn c) q = StripRep.distFrom c (turn q) := by
  simp only [StripRep.distFrom, turn_apply]
  rw [← norm_neg]
  congr 1
  simp [Complex.equivRealProd_symm_apply]
  ring

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A turned map with a sphere attached. -/
theorem attachSphere_turn (u : ℝ × ℝ → X) (S : OnePoint ℂ → X) (c : ℝ × ℝ) (ρ : ℝ) (q : ℝ × ℝ) :
    StripRep.attachSphere (fun p => u (turn p)) (fun w => S (negSphere w)) (turn c) ρ q =
      StripRep.attachSphere u S c ρ (turn q) := by
  have hz : Complex.equivRealProd.symm q - Complex.equivRealProd.symm (turn c) =
      -(Complex.equivRealProd.symm (turn q) - Complex.equivRealProd.symm c) := by
    simp [turn_apply, Complex.equivRealProd_symm_apply]
    ring
  simp only [StripRep.attachSphere, hz, norm_neg]
  split_ifs
  · rfl
  · congr 1
    simp [turn_apply, Prod.ext_iff]
    constructor <;> ring
  · refine congrArg S ?_
    show (Homeomorph.neg ℂ).onePointCongr _ = _
    simp
    ring

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A sphere spliced into a map is spliced into the turned map. -/
theorem isSpliced_turn {u w : ℝ × ℝ → X} {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ}
    (h : StripRep.IsSpliced u w S c ρ) :
    StripRep.IsSpliced (fun p => u (turn p)) (fun p => w (turn p)) (S.comp negSphere)
      (turn c) ρ := by
  obtain ⟨hρ, hdisc, hinf, H, hH, hH'⟩ := h
  refine ⟨hρ, fun q hq => ?_, ?_, fun τ p => H τ (turn p), ?_, fun q hq => ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hdisc (turn q) (by rwa [← distFrom_turn])
    simp only [turn_fst] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  · show S ((Homeomorph.neg ℂ).onePointCongr OnePoint.infty) = u (turn (turn c))
    rw [turn_turn]
    exact hinf
  · exact hH.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, turn a.2))
      (continuous_fst.prodMk ((contDiff_turn (n := 0)).continuous.comp
        continuous_snd)).continuousOn fun a ha => ⟨ha.1, turn_mem_strip_iff.2 ha.2⟩
  · obtain ⟨h0, h1, h2⟩ := hH' (turn q) (turn_mem_strip_iff.2 hq)
    refine ⟨h0.trans ?_, h1, fun hd τ hτ => h2 (by rwa [← distFrom_turn]) τ hτ⟩
    exact (attachSphere_turn u S c ρ q).symm

variable {r r' : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {n : ℕ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- A turned representative with a smooth frame has one. -/
theorem isFramed_turnRep (h : r.IsFramed) : (turnRep r).IsFramed :=
  ⟨fun _ hq => h.1 _ (turn_mem_strip_iff.2 hq),
    h.2.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (turn a.1, a.2))
      ((contDiff_turn.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun _ ha => ⟨turn_mem_strip_iff.2 ha.1, ha.2⟩⟩

/-- **A sum with spheres turns into one** for the reversed path. -/
theorem isSphereSum_turnRep (h : r.IsSphereSum J r' M p v) :
    (turnRep r).IsSphereSum (revPath J) (turnRep r') (fun q => M (turn q))
      (fun k => turn (p k)) v where
  almostComplex s hs x w := h.almostComplex (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x w
  isFramed := ⟨isFramed_turnRep h.isFramed.1, isFramed_turnRep h.isFramed.2⟩
  exists_sphere := by
    obtain ⟨S, c, ρ, hS, hp, hout⟩ := h.exists_sphere
    refine ⟨S.comp negSphere, turn c, ρ, isSpliced_turn hS,
      fun k => by rw [distFrom_turn, turn_turn]; exact hp k, fun q hq hd => ?_⟩
    exact hout (turn q) (turn_mem_strip_iff.2 hq) (by rwa [← distFrom_turn])
  injective := (Function.Involutive.injective turn_turn).comp h.injective
  contDiffOn := h.contDiffOn.comp contDiff_turn.contDiffOn fun _ hq => turn_mem_strip_iff.2 hq
  map_complexStructure q hq w := by
    have := h.map_complexStructure (turn q) (turn_mem_strip_iff.2 hq) w
    rwa [turn_fst] at this
  bijective q hq hne := h.bijective _ (turn_mem_strip_iff.2 hq) fun ⟨k, hk⟩ =>
    hne ⟨k, by simp only [hk, turn_turn]⟩
  surjective := h.surjective
  eq_zero_iff k w := by
    simp only [turn_turn]
    exact h.eq_zero_iff k w
  simpleZero k := by
    obtain ⟨S, c, ρ, ⟨-, hdisc, -⟩, hp, -⟩ := h.exists_sphere
    have hq : turn (p k) ∈ HeegaardFloer.strip := turn_mem_strip_iff.2
      ⟨Ioo_subset_Icc_self (hdisc _ (hp k).le).1, mem_univ _⟩
    have hd : ∀ a, fderivWithin ℝ (fun q => M (turn q)) HeegaardFloer.strip (turn (p k)) a =
        -fderivWithin ℝ M HeegaardFloer.strip (p k) a := fun a => by
      rw [show (fun q => M (turn q)) = M ∘ turn from rfl, fderivWithin_turn_apply hq, turn_turn]
    obtain ⟨w, h1, h2, h3⟩ := h.simpleZero k
    refine ⟨w, by rwa [turn_turn], ?_, ?_⟩
    · rw [hd, neg_apply, map_neg, neg_ne_zero]
      exact h2
    · rw [hd, hd, neg_apply, neg_apply, map_neg, map_neg, h3, mul_neg]
  apply_complexStructure k w := by
    have := h.apply_complexStructure k w
    have hs : 1 - (turn (p k)).1 = (p k).1 := by rw [turn_fst, sub_sub_cancel]
    show v k (r'.coframe (turn (turn (p k))) (J (1 - (turn (p k)).1) (r'.map (turn (turn (p k))))
      (r'.frame (turn (turn (p k))) w))) = _
    generalize hq : turn (turn (p k)) = a
    rw [turn_turn] at hq
    subst hq
    rw [hs]
    exact this
  operator_comp ξ hξ := by
    have he : turnBack d (fun q => M (turn q) (ξ q)) = fun q => M q (turnBack d ξ q) := by
      funext q
      simp [turn_turn]
    rw [operator_turnRep r' J, he, h.operator_comp _ (turnBack_mem_stripSections hξ),
      operator_turnRep r J]
    funext q
    simp

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A turned border of a sum with spheres. -/
theorem turnBorder_sphereSumBorder (m k : ℕ) (ψ : Fin m → ℝ × ℝ → Fin d → ℂ)
    (Q₀ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ) (A : Matrix (Fin k) (Fin m) ℝ)
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ) :
    turnBorder (StripRep.sphereSumBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d) M Q p v) =
      StripRep.sphereSumBorder (turnBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d))
        (fun q => M (turn q)) (fun u => Q (turnBack d u)) (fun i => turn (p i)) v := by
  simp only [StripRep.sphereSumBorder, turnBorder, Border.ofComplex, Border.append,
    Border.transport]
  refine congrArg₂ (fun a c => (⟨m + 0 * 2, k + n * 2, a, c, _⟩ : StripBorder d)) ?_ ?_
  · funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Border.ψ]
      funext q
      simp
    | right j => exact (Fin.cast (Nat.zero_mul 2) j).elim0
  · funext u i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]

end Sphere

end FarFloer.Signs

end
