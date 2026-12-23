/-
Bands replaced on the windows of a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.StrandFrame
import Canon.Bridge.Proofs.Skein.Marked.StraightCurves

/-!
# Bands replaced on windows

Maps of the strips of the components of framed curves, replaced on the windows along the strands
of a crossing by maps given in space, stay smooth and periodic, keep the cores, and stay
transversal to the framings when the maps in space have a component across the strands.

## Main definitions and results

* `Skein.MarkedBridge.IsTransversalAt`: a band transversal to a vector at a point of its core.
* `Skein.MarkedBridge.IsWindows.contMDiffOn_glue`, `IsWindows.glue_periodic`,
  `IsWindows.glue_core`, `IsWindows.isTransversalAt_glue`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open StripSurgery KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The strip of a component: the plane for a loop, the rectangle for an arc. -/
def stripDom : Fin n ⊕ Fin m → Set (ℝ × ℝ) :=
  Sum.elim (fun _ => univ) fun _ => bandRect

/-- The framing vectors of a system of framed curves. -/
def curveVector (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Fin n ⊕ Fin m → ℝ → Vec3 :=
  Sum.elim (fun i t => (loop i t).vector) fun j t => (arc j t).vector

/-- At the point of parameter `t` of its core the map of a strip is transversal to the vector. -/
def IsTransversalAt (D : Set (ℝ × ℝ)) (G : ℝ × ℝ → F × ℝ) (t : ℝ) (w : Vec3) : Prop :=
  LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) (1, 0) : Vec3),
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) (0, 1) : Vec3), w]

theorem IsTransversalAt.congr {D : Set (ℝ × ℝ)} {G G' : ℝ × ℝ → F × ℝ} {t : ℝ} {w : Vec3}
    (h : IsTransversalAt D G t w) (hmem : (t, 0) ∈ D) (hev : G' =ᶠ[𝓝[D] (t, 0)] G) :
    IsTransversalAt D G' t w := by
  unfold IsTransversalAt at h ⊢
  rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hmem)]
  exact h

theorem mem_stripDom {k : Fin n ⊕ Fin m} {t s : ℝ} (ht : t ∈ coreDom k)
    (hs : s ∈ Icc (-1 : ℝ) 1) : (t, s) ∈ stripDom k := by
  cases k
  exacts [mem_univ _, ⟨ht, hs⟩]

theorem stripDom_subset (k : Fin n ⊕ Fin m) : stripDom k ⊆ coreDom k ×ˢ univ := by
  cases k with
  | inl i => exact fun p _ => ⟨mem_univ _, mem_univ _⟩
  | inr j => exact fun p hp => ⟨hp.1, mem_univ _⟩

theorem uniqueDiffOn_stripDom (k : Fin n ⊕ Fin m) : UniqueDiffOn ℝ (stripDom k) := by
  cases k with
  | inl i => exact uniqueDiffOn_univ
  | inr j => exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

theorem isTransversalAt_inl_iff {c : Fin n → ℝ × ℝ → F × ℝ} {i : Fin n} {t : ℝ} {w : Vec3} :
    IsTransversalAt (stripDom (m := m) (Sum.inl i)) (c i) t w ↔
      LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w] := by
  unfold IsTransversalAt
  rw [show stripDom (m := m) (Sum.inl i) = univ from rfl, mfderivWithin_univ]
  rfl

theorem isTransversalAt_inr_iff {a : Fin m → ℝ × ℝ → F × ℝ} {j : Fin m} {t : ℝ} {w : Vec3} :
    IsTransversalAt (stripDom (n := n) (Sum.inr j)) (a j) t w ↔
      LinearIndependent ℝ ![bandVel (a j) (t, 0), bandAcross (a j) (t, 0), w] :=
  Iff.rfl

variable [IsManifold (𝓡∂ 2) ∞ F] {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
  {K : Fin n ⊕ Fin m → ℝ → F × ℝ} {ι : Fin 2 → Fin n ⊕ Fin m} {τ v : Fin 2 → ℝ}
  {B : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ} {f : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The glued maps of loops are periodic. -/
theorem IsWindows.glue_periodic (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (i : Fin n) (t s : ℝ) :
    glueWindows φ ι τ v B f (Sum.inl i) (t + 1, s) =
      glueWindows φ ι τ v B f (Sum.inl i) (t, s) := by
  simp only [glueWindows, coord_add_one, hB]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The glued maps are smooth. -/
theorem IsWindows.contMDiffOn_glue (h : IsWindows φ K ι τ v) (hφ : Injective φ)
    (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hBs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (B k) (coreDom k ×ˢ univ))
    (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B (ι w) (τ w + v w * X, s))
    (hfs : ∀ w X s, |X| < 39 / 10 → ContDiffAt ℝ ∞ (f w) (X, s)) (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (glueWindows φ ι τ v B f k)
      (coreDom k ×ˢ univ) := by
  rintro ⟨t, s⟩ hp
  rcases glueWindows_eventually h hφ hB hagree hp.1 s with ⟨w, -, hX, hev⟩ | ⟨-, hev⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        f w ((p.1 - τ w - round (t - τ w)) / v w, p.2)) (t, s) :=
      ContDiffAt.comp (f := fun p : ℝ × ℝ => (((p.1 - τ w - round (t - τ w)) / v w, p.2) : ℝ × ℝ))
        (t, s) (hfs w (coord (τ w) (v w) t) s hX)
        (((contDiffAt_fst.sub contDiffAt_const).sub contDiffAt_const).div_const _
          |>.prodMk contDiffAt_snd)
    exact (hsm.contMDiffAt.comp (t, s) h1.contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hp)
  · exact (hBs k (t, s) hp).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)

omit [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The glued maps keep the cores. -/
theorem IsWindows.glue_core (h : IsWindows φ K ι τ v) (hφ : Injective φ)
    (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B (ι w) (τ w + v w * X, s))
    (hcore : ∀ w X, |X| < 39 / 10 → f w (X, 0) = crossStrip w (X, 0))
    (hB0 : ∀ k, ∀ t ∈ coreDom k, B k (t, 0) = K k t) {k : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDom k) : glueWindows φ ι τ v B f k (t, 0) = K k t := by
  by_cases hw : ∃ w, ι w = k ∧ |coord (τ w) (v w) t| < 39 / 10
  · obtain ⟨w, rfl, hX⟩ := hw
    rw [glueWindows_of_mem h hφ ht hX, hcore w _ hX, h.core_eq' ht hX.le]
  · push Not at hw
    rw [glueWindows_of_forall h hB hagree ht (fun w hk => by linarith [hw w hk]), hB0 k t ht]

/-- The glued maps are transversal to the framings. -/
theorem IsWindows.isTransversalAt_glue (h : IsWindows φ K ι τ v) (hφ : Injective φ)
    (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B (ι w) (τ w + v w * X, s))
    (hfs : ∀ w X, |X| < 39 / 10 → DifferentiableAt ℝ (f w) (X, 0))
    (hcore : ∀ w X, |X| < 39 / 10 → f w (X, 0) = crossStrip w (X, 0))
    (hside : ∀ w X, |X| < 39 / 10 → fderiv ℝ (f w) (X, 0) (0, 1) (sideAxis w) ≠ 0)
    {W : Fin n ⊕ Fin m → ℝ → Vec3} (hWper : ∀ i t, W (Sum.inl i) (t + 1) = W (Sum.inl i) t)
    (hvert : ∀ w X, |X| ≤ 39 / 10 → ∃ d : ℝ, d ≠ 0 ∧ W (ι w) (τ w + v w * X) =
      d • mfderiv (𝓡 3) thickeningModel φ (crossStrip w (X, 0)) vertical)
    {k : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ coreDom k)
    (hBT : (∀ w, ι w = k → 39 / 10 ≤ |coord (τ w) (v w) t|) →
      IsTransversalAt (stripDom k) (B k) t (W k t)) :
    IsTransversalAt (stripDom k) (glueWindows φ ι τ v B f k) t (W k t) := by
  have hmem : (t, (0 : ℝ)) ∈ stripDom k := mem_stripDom ht (by norm_num)
  rcases glueWindows_eventually h hφ hB hagree ht 0 with ⟨w, rfl, hX, hev⟩ | ⟨hoff, hev⟩
  · obtain ⟨d, hd, hdW⟩ := hvert w _ hX.le
    rw [h.apply_eq hWper ht hX.le, hdW]
    have e : (t - (τ w + round (t - τ w))) / v w = coord (τ w) (v w) t := by
      simp [coord, sub_sub]
    have hev' : glueWindows φ ι τ v B f (ι w) =ᶠ[𝓝[stripDom (ι w)] (t, 0)]
        fun p => φ (f w ((p.1 - (τ w + round (t - τ w))) / v w, p.2)) := by
      refine (hev.filter_mono (nhdsWithin_mono _ (stripDom_subset _))).trans
        (Eventually.of_forall fun p => ?_)
      simp only [sub_sub]
    rw [← e]
    refine (linearIndependent_strand_iff hsm (fun p => (hbij p).1)
      (uniqueDiffOn_stripDom _ _ hmem) (h.v_ne w) hmem hev' (w := w) ?_ ?_ hd).2 ?_
    · rw [e]
      exact hfs w _ hX
    · rw [e]
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hX] with X hX'
      exact hcore w X hX'
    · rw [e]
      exact hside w _ hX
  · exact (hBT hoff).congr hmem (hev.filter_mono (nhdsWithin_mono _ (stripDom_subset _)))

end Skein.MarkedBridge
