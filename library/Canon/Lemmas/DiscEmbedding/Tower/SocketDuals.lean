/-
Dual discs at the sockets of a first stage.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.Tower.DualSphereDiscs

/-!
# Dual discs at the sockets of a first stage

A dual disc of a first stage at one kept point slides over the kept part of the disc to the way
back of the circle along a tube, from there along this circle to its crossing with the circle
round the tube, and along that one: each disc with a dual disc gives dual discs along both sockets
of all its couples.

## Main results

* `DiscEmbedding.HasDualDiscs.slide_of_preconnected`: sliding in a connected sheet.
* `DiscEmbedding.PairedDiscs.hasDualDiscs_socket`: dual discs along the sockets.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- **Dual discs slide in a connected sheet**, charts being given about each of its points. -/
theorem HasDualDiscs.slide_of_preconnected {O : Set M} {C : ℂ × ℂ → M} {z z' : ℂ}
    (hd : HasDualDiscs J O C z) {N : Set ℂ} (hN : IsPreconnected N)
    (hloc : ∀ y ∈ N, ∃ U, IsSheetChart J O C U ∧ (y, (0 : ℂ)) ∈ U) (hz : z ∈ N) (hz' : z' ∈ N) :
    HasDualDiscs J O C z' := by
  refine (hN.induction₂ (fun y y' => HasDualDiscs J O C y ↔ HasDualDiscs J O C y') (fun y hy => ?_)
    (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm) hz hz').1 hd
  obtain ⟨U, hU, hyU⟩ := hloc y hy
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 ((Continuous.prodMk_left (0 : ℂ)).tendsto'
    y (y, 0) rfl (hU.isOpen.mem_nhds hyU))
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y hρ)] with y' hy'
  exact ⟨fun h => h.slide hU isOpen_ball isPreconnected_ball (fun a ha => hsub ha)
      (mem_ball_self hρ) hy',
    fun h => h.slide hU isOpen_ball isPreconnected_ball (fun a ha => hsub ha)
      hy' (mem_ball_self hρ)⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M]

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {X : Set M} {ε δ : ℝ}

omit [T2Space M] [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- The middle lines of the sockets miss what the discs are attached to. -/
theorem socket_line_notMem (hX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hε : 0 < ε)
    (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius) (s : Bool)
    (k : {k // k ∈ P.couples}) (x : ℝ) : P.socket ε δ s k ((x : ℂ), 0) ∉ X := by
  cases s
  · simpa [socket_false] using P.longitude_line_notMem hX htube hε hεr k.2 x
  · simpa [socket_true] using P.meridian_line_notMem htube k.2 hδ hδr (x : ℂ)

/-- **Dual discs along the sockets.**  The sockets have dual discs at all points near their
middle lines once the disc of their first sheet has one at a point strictly off the holes. -/
theorem hasDualDiscs_socket (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hXc : IsClosed X)
    (hX : P.AttachedTo X) (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {k : {k // k ∈ P.couples}} {x : ℂ} (hx : ‖x‖ < 1)
    (hkept : ∀ k' ∈ P.couples, k'.1.1 = k.1.1.1 → ∀ b,
      2 * ε < ‖x - (k'.1.2 + endShift P.halfLength b)‖)
    (hd : HasDualDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.toFun k.1.1.1) x)
    (s : Bool) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| < r →
      HasDualDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.socket ε δ s k) z := by
  classical
  have h16 : 16 * ε ≤ P.radius := by linarith
  set O := J.interior M \ (X ∪ ⋃ j, P.stage ε j)
  set i := k.1.1.1
  -- the way back in the first sheet
  set y : ℂ := k.1.1.2 + (PairTube.loopAxis ε P.halfLength (1 / 2) : ℂ)
  have hmid : (1 / 2 : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := ⟨by norm_num, by norm_num⟩
  obtain ⟨hy, hykept⟩ := P.loopAxis_outside hε hεr k.2 hmid
  have hchart : ∀ a : ℂ, ‖a‖ < 1 → (∀ k' ∈ P.couples, k'.1.1 = i → ∀ b,
      2 * ε < ‖a - (k'.1.2 + endShift P.halfLength b)‖) →
      ∃ U, IsSheetChart J O (P.toFun i) U ∧ (a, (0 : ℂ)) ∈ U := fun a ha hak => by
    have hdom := P.mk_zero_mem_domain ha.le
    exact DiscEmbedding.exists_sheetChart (P.isLocalDiffeomorphAt_toFun i hdom)
      (P.mem_interior i _ hdom) hXc
      (fun h => ha.ne ((hX i a (mem_closedBall_zero_iff.2 ha.le)).1 h))
      (P.eventually_mem_stages_iff hε h16 ha hak)
  -- to the way back, over a part of the kept disc with a little wider holes
  obtain ⟨η, ⟨hη1, hη2, hη3⟩, hεη⟩ : ∃ η, (16 * η ≤ P.radius ∧ (∀ k' ∈ P.couples, k'.1.1 = i →
      ∀ b, 2 * η ≤ ‖x - (k'.1.2 + endShift P.halfLength b)‖) ∧ ∀ k' ∈ P.couples, k'.1.1 = i →
      ∀ b, 2 * η ≤ ‖y - (k'.1.2 + endShift P.halfLength b)‖) ∧ ε < η := by
    have hev : ∀ {a : ℂ}, (∀ k' ∈ P.couples, k'.1.1 = i → ∀ b,
        2 * ε < ‖a - (k'.1.2 + endShift P.halfLength b)‖) → ∀ᶠ η in 𝓝[>] ε,
        ∀ k' ∈ P.couples, k'.1.1 = i → ∀ b,
          2 * η ≤ ‖a - (k'.1.2 + endShift P.halfLength b)‖ := fun ha => by
      refine P.couples.eventually_all.2 fun k' hk' => ?_
      by_cases hi : k'.1.1 = i
      · refine (eventually_all.2 fun b => ?_).mono fun η h _ => h
        exact (((continuous_const.mul continuous_id).tendsto' ε (2 * ε) rfl).eventually_le_const
          (ha k' hk' hi b)).filter_mono nhdsWithin_le_nhds
      · exact .of_forall fun _ h => absurd h hi
    have h16η : ∀ᶠ η in 𝓝[>] ε, 16 * η ≤ P.radius :=
      (((continuous_const.mul continuous_id).tendsto' ε (16 * ε) rfl).eventually_le_const
        (by linarith)).filter_mono nhdsWithin_le_nhds
    exact ((h16η.and ((hev hkept).and (hev hykept))).and self_mem_nhdsWithin).exists
  have hy' : HasDualDiscs J O (P.toFun i) y := by
    refine hd.slide_of_preconnected (P.isPreconnected_kept_inner (hε.trans hεη) hη1 i)
      (fun a ha => hchart a ha.2 fun k' hk' hi b => ?_) ⟨⟨hx.le, hη2⟩, hx⟩ ⟨⟨hy.le, hη3⟩, hy⟩
    linarith [ha.1.2 k' hk' hi b]
  -- onto the circle along the tube
  have hline : ∀ (b : Bool) (a : ℝ), P.socket ε δ b k ((a : ℂ), 0) ∉ X := fun b a =>
    P.socket_line_notMem hX htube hε hεr hδ hδr b k a
  obtain ⟨r, hr, hflat⟩ := exists_flat_union (fun b : Bool => (hsock k b).1) hXc
    (fun b p => (hsock k b).2 p) hline
  have hoff : ∀ (b : Bool) (a : ℂ), |a.im| < r →
      ∃ U, IsSheetChart J O (P.socket ε δ b k) U ∧ (a, (0 : ℂ)) ∈ U := fun b a ha => by
    have hev : ∀ᶠ q in 𝓝 (a, (0 : ℂ)), P.socket ε δ b k q ∈ X ∪ ⋃ j, P.stage ε j ↔ q.2 = 0 := by
      filter_upwards [((continuous_abs.comp (continuous_im.comp continuous_fst)).tendsto'
          (a, (0 : ℂ)) |a.im| rfl).eventually_lt_const ha,
        (continuous_snd.norm.tendsto' (a, (0 : ℂ)) 0 (by simp)).eventually_lt_const hr]
        with q hq1 hq2
      exact hflat b q.1 q.2 hq1 hq2
    obtain ⟨U, hU, haU⟩ := DiscEmbedding.exists_sheetChart (X := ∅)
      ((hsock k b).1.isLocalDiffeomorphAt _) ((hsock k b).1.mem_interior _) isClosed_empty
      (notMem_empty _) hev
    exact ⟨U, by simpa using hU, haU⟩
  have hNr : IsPreconnected {a : ℂ | |a.im| < r} := by
    have hconv : Convex ℝ {a : ℂ | |a.im| < r} := by
      rw [show {a : ℂ | |a.im| < r} = Complex.imLm ⁻¹' Ioo (-r) r from
        Set.ext fun a => by simp [abs_lt]]
      exact (convex_Ioo _ _).linear_preimage _
    exact hconv.isPreconnected
  have hre : ∀ a : ℝ, (a : ℂ) ∈ {a : ℂ | |a.im| < r} := fun a => by simpa using hr
  obtain ⟨U₁, hU₁, hyU₁⟩ := hchart y hy hykept
  obtain ⟨U₂, hU₂, hzU₂⟩ := hoff false ((1 / 2 : ℝ) : ℂ) (by simpa using hr)
  have hfalse : ∀ z : ℂ, |z.im| < r → HasDualDiscs J O (P.socket ε δ false k) z := by
    intro z hz
    refine (hy'.transfer hU₁ hU₂ hyU₁ hzU₂ ?_).slide_of_preconnected hNr
      (fun a ha => hoff false a ha) (hre _) hz
    have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    show P.socket ε δ false k (((1 / 2 : ℝ) : ℂ), 0) = P.toFun i (y, 0)
    have he : P.socket ε δ false k (((1 / 2 : ℝ) : ℂ), 0) =
        P.loopMap ε k.1 (((1 / 2 : ℝ) : ℂ), 0) := by
      simp [socket_false, longitude, PairTube.bandCircle,
        OpenPartialHomeomorph.univBall_apply_zero]
    rw [he, P.loopMap_line_sheet hε h16 k.2 (by rw [hf]; exact hmid), hf]
  cases s
  · exact ⟨r, hr, hfalse⟩
  -- from the crossing along the circle round the tube
  obtain ⟨U₀, hU₀, hU₀0⟩ := hoff false ((0 : ℝ) : ℂ) (by simpa using hr)
  obtain ⟨U₃, hU₃, hU₃0⟩ := hoff true ((1 / 2 : ℝ) : ℂ) (by simpa using hr)
  refine ⟨r, hr, fun z hz =>
    ((hfalse _ (hre 0)).transfer hU₀ hU₃ hU₀0 hU₃0 ?_).slide_of_preconnected hNr
      (fun a ha => hoff true a ha) (hre _) hz⟩
  have h1 : P.socket ε δ false k (((0 : ℝ) : ℂ), 0) = P.longitude ε δ k.1 (0, 0) := by
    simp [socket_false]
  rw [h1, P.longitude_eq_tubeMap hε h16 k.2 hδ hδr (by simp)]
  simp [socket_true, meridian, PairTube.bandCircle, OpenPartialHomeomorph.univBall_apply_zero]

end PairedDiscs

end DiscEmbedding
