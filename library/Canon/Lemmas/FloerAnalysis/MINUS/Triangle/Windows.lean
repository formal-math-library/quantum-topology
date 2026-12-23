/-
Windows of a sequence of triangles and the multiplicity they carry.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Deficit
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DeficitDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.TurnCoord
import Canon.Lemmas.FloerAnalysis.TRI.EndTranslates

/-!
# Windows of a sequence of triangles

Let holomorphic triangles converge in the strip off the puncture, off finitely many points of
concentration, to a triangle, and in windows that move to the three vertices to discs of the three
pairs of families.  Then the multiplicities of the triangle and of the discs at a marked point
and the numbers of those points of concentration near which the triangles meet each small open
set in the region of the marked point sum to no more than the multiplicities of the sequence.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.MeetsNear`: every small open set of the region is met.
* `FloerAnalysis.MultiAnalyticData.IsEndWindows`: windows at one vertex with limit discs.

## Main results

* `FloerAnalysis.MultiAnalyticData.add_sum_le_of_windows`: the count.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- A point of the closed strip that is not in the open one lies over the circle. -/
theorem norm_discChart_eq_one {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hpo : p ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ‖discChart r (p.1 + p.2 * I)‖ = 1 := by
  refine (norm_discChart_le hr (re_coord_mem hp)).antisymm (not_lt.1 fun h => hpo ?_)
  rw [discChart, norm_mul, hr, one_mul] at h
  have h1 := re_stripInv_pos h
  have h2 := re_stripInv_lt_one h
  rw [stripInv_stripMap (re_coord_mem hp), re_coord] at h1 h2
  exact ⟨⟨h1, h2⟩, mem_univ _⟩

/-- A map of the disc is continuous on the closed strip in every turned chart. -/
theorem continuousOn_cornerForm_diskExtension {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) {r : ℂ} (hr : ‖r‖ = 1) :
    ContinuousOn (cornerForm r (diskExtension u)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  StripDisc.continuousOn_diskExtension.comp
    (fun _ hp => (contDiffAt_discChart_coord hp.1).continuousAt.continuousWithinAt)
    fun _ hp => mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem hp))

/-- Far back in the chart at `-1` the coordinates in the strip are near the puncture. -/
theorem exists_forall_norm_stripInv_lt {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im ≤ -T →
      ‖stripInv (discChart (-I) w)‖ < ρ := by
  have hv : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ {-I, I} :=
    ⟨by simp, fun h => by
      rcases h with h | h <;> simpa using congrArg Complex.re h⟩
  have h0 : stripInv (-1) = 0 := by rw [← stripMap_zero_eq, stripInv_stripMap (by simp)]
  have hc := continuousOn_stripInv (-1) hv
  rw [ContinuousWithinAt, h0, Metric.tendsto_nhds] at hc
  obtain ⟨U, hU, hUo, hU1⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hc ρ hρ))
  have hlim : Tendsto (discChart (-I)) (comap im atBot) (𝓝 (-1)) := by
    have h := tendsto_discChart_atBot (-I)
    rwa [show (-I : ℂ) * -I = -1 by simp] at h
  obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim (hUo.mem_nhds hU1))
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  refine ⟨max (-a) 1, fun w hw hwim => ?_⟩
  have hd := discChart_notMem_vertices hw (by linarith [le_max_right (-a) 1])
  simpa using hU (discChart (-I) w) (hsub (ha w.im (by linarith [le_max_left (-a) 1])))
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) hw),
      fun h => hd (h.imp id fun h => Or.inr h)⟩

namespace MultiAnalyticData

open FamilySpace (Family)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- Near the point `z` the maps `h` meet, eventually and in every square, every nonempty open
set in the region of `w₀`. -/
def MeetsNear (_Δ : MultiAnalyticData D) (w₀ : D.Surface)
    (h : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d) (z : ℝ × ℝ) : Prop :=
  ∀ P : Set D.Surface, IsOpen P →
    (connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀ ∩ P).Nonempty →
    ∀ δ > 0, ∀ᶠ m in atTop, ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ p ∈ P, p ∈ SymmetricProductSpace.points (h m y)

/-- Windows of the maps `u m` of the disc in the chart turned by `r` that move to its end `σ` and
drift apart, with discs of the pair `(a, b)`, holomorphic in the set of the data, as limits off
the finite sets `B i`, near each point of which the region of a point of `Q` is met. -/
structure IsEndWindows (Q : Set D.Surface) {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W) (a b : Fin n) (r : ℂ) (σ : ℝ)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {m : ℕ}
    (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
    (x y : Fin m → SymmetricProductSpace D.Surface D.d)
    (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- The windows drift apart. -/
  drift : ∀ i j, i ≠ j → Tendsto (fun k => |c k i - c k j|) atTop atTop
  /-- They move to the end. -/
  moves : ∀ i, Tendsto (fun k => σ * c k i) atTop atTop
  /-- The limits are discs. -/
  whitney : ∀ i, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) (x i) (y i)
    (w i)
  /-- They are holomorphic in the set of the data. -/
  holo : ∀ i, Bubble.IsHolomorphicIn Δ.nearDiagonal (w i)
  /-- The points of concentration are finitely many. -/
  finite : ∀ i, (B i).Finite
  /-- They lie on the strip. -/
  subset : ∀ i, B i ⊆ Icc (0 : ℝ) 1 ×ˢ univ
  /-- Off them the maps converge. -/
  tendsto : ∀ i, TendstoLocallyUniformlyOn
    (fun k z => e (Bubble.shiftTime (cornerForm r (diskExtension (u k))) (c k i) z))
    (fun z => e (stripForm (w i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B i)
  /-- Near each of them every small open set of one of the regions is met. -/
  meets : ∀ i, ∀ z ∈ B i, ∃ w₀ ∈ Q, Δ.MeetsNear w₀
    (fun k => Bubble.shiftTime (cornerForm r (diskExtension (u k))) (c k i)) z

variable {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)

include hfam in
/-- A holomorphic triangle solves the equation on the open strip in every turned chart. -/
theorem isStripSolution_interior {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {r : ℂ} (hr : ‖r‖ = 1) :
    IsStripSolution univ univ (fun p => J (discChart r (p.1 + p.2 * I)))
      (Ioo (0 : ℝ) 1 ×ˢ univ) (cornerForm r (diskExtension u)) := by
  obtain ⟨-, -, hsm, heq⟩ := hu
  refine ⟨isOpen_Ioo.prod isOpen_univ, fun p hp =>
    (contMDiffAt_cornerForm hr hsm hp.1.1).contMDiffWithinAt, fun p hp => ?_,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  exact mfderiv_cornerForm_equation hr (fun z hz x w =>
    (hfam.2.1 z ⟨ball_subset_closedBall hz, fun hv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ x w)
    hsm heq hp.1.1

set_option maxHeartbeats 1600000 in
include hfam in
/-- **The count.**  The multiplicities at a marked point of the triangle and of the discs in the
windows, with the numbers of points of concentration near which its region is met, sum to at most
a bound on those of the triangles of the sequence. -/
theorem add_sum_le_of_windows {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e)
    {w₀ : D.Surface} (hw₀ : w₀ ∈ Δ.marked)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : ℕ → TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ k, u k ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (ψ k)) {b : ℕ}
    (hb : ∀ k, ∃ a ≤ (b : ℤ), IsTriangleMultiplicity w₀ (ψ k) a)
    {x' y' v' : SymmetricProductSpace D.Surface D.d}
    {c₀ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v'}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀) {n₀ : ℤ}
    (hn₀ : IsTriangleMultiplicity w₀ c₀ n₀) {B₀ : Set (ℝ × ℝ)} (hB₀ : B₀.Finite)
    (hB₀S : B₀ ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ {0})
    (hlim₀ : TendstoLocallyUniformlyOn
      (fun k z => e (cornerForm 1 (diskExtension (u k)) z))
      (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B₀ ∪ {0})))
    {m₁ m₂ m₃ : ℕ} {s₁ : ℕ → Fin m₁ → ℝ} {s₂ : ℕ → Fin m₂ → ℝ} {s₃ : ℕ → Fin m₃ → ℝ}
    {B₁ : Fin m₁ → Set (ℝ × ℝ)} {B₂ : Fin m₂ → Set (ℝ × ℝ)} {B₃ : Fin m₃ → Set (ℝ × ℝ)}
    {a₁ b₁ : Fin m₁ → SymmetricProductSpace D.Surface D.d}
    {a₂ b₂ : Fin m₂ → SymmetricProductSpace D.Surface D.d}
    {a₃ b₃ : Fin m₃ → SymmetricProductSpace D.Surface D.d}
    {d₁ : Fin m₁ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {d₂ : Fin m₂ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {d₃ : Fin m₃ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Q₁ Q₂ Q₃ : Set D.Surface} (h₁ : Δ.IsEndWindows Q₁ e i j 1 (-1) u s₁ B₁ a₁ b₁ d₁)
    (h₂ : Δ.IsEndWindows Q₂ e j l (-I) (-1) u s₂ B₂ a₂ b₂ d₂)
    (h₃ : Δ.IsEndWindows Q₃ e i l 1 1 u s₃ B₃ a₃ b₃ d₃)
    {n₁ : Fin m₁ → ℤ} {n₂ : Fin m₂ → ℤ} {n₃ : Fin m₃ → ℤ}
    (hn₁ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) w₀ (Quot.mk _ ⟨d₁ k, h₁.whitney k⟩) (n₁ k))
    (hn₂ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨d₂ k, h₂.whitney k⟩) (n₂ k))
    (hn₃ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨d₃ k, h₃.whitney k⟩) (n₃ k)) :
    n₀ + {z ∈ B₀ | Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (u k))) z}.ncard +
      ∑ a, (n₁ a + {z ∈ B₁ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm 1 (diskExtension (u k))) (s₁ k a)) z}.ncard) +
      ∑ a, (n₂ a + {z ∈ B₂ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm (-I) (diskExtension (u k))) (s₂ k a)) z}.ncard) +
      ∑ a, (n₃ a + {z ∈ B₃ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm 1 (diskExtension (u k))) (s₃ k a)) z}.ncard) ≤
      b := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hΩ
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G, hGo, hwG, hGoff, hGcomp, hGV, hGT, hGD⟩ := Δ.exists_nhds_marked hw₀
  -- the windows as one family
  let κ := Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂
  set r : κ → ℂ := Sum.elim (fun _ => 1) (fun _ => -I) with hr_def
  set c : ℕ → κ → ℝ := fun k => Sum.elim (fun o => o.elim 0 (Sum.elim (s₁ k) (s₃ k))) (s₂ k)
    with hc_def
  set h : κ → ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d := fun q k =>
    Bubble.shiftTime (cornerForm (r q) (diskExtension (u k))) (c k q) with hh
  set g : κ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    Sum.elim (fun o => o.elim (cornerForm 1 (diskExtension U))
      (Sum.elim (fun k => stripForm (d₁ k)) fun k => stripForm (d₃ k)))
      (fun k => stripForm (d₂ k)) with hg_def
  set B : κ → Set (ℝ × ℝ) := Sum.elim (fun o => o.elim B₀ (Sum.elim B₁ B₃)) B₂ with hB_def
  set X : κ → Set (ℝ × ℝ) := Sum.elim (fun o => o.elim {0} fun _ => ∅) fun _ => ∅ with hX_def
  have hr : ∀ q, ‖r q‖ = 1 := fun q => by rcases q with o | k <;> simp [hr_def]
  have hcore : ∀ k, h (Sum.inl none) k = cornerForm 1 (diskExtension (u k)) := fun k => by
    funext z
    simp [hh, hr_def, hc_def, Bubble.shiftTime]
  -- a small connected set off the values at the points of concentration
  set F : Set D.Surface :=
    ⋃ q, ⋃ z ∈ B q, {p | p ∈ SymmetricProductSpace.points (g q z)} with hF
  have hBf : ∀ q, (B q).Finite := fun q => by
    rcases q with (_ | k | k) | k
    exacts [hB₀, h₁.finite k, h₃.finite k, h₂.finite k]
  have hFf : F.Finite := finite_iUnion fun q => (hBf q).biUnion fun z _ => Multiset.finite_toSet _
  obtain ⟨P, hPo, hPne, hPc, hPsub⟩ :=
    Bubble.exists_isPreconnected_closure_avoid hGo ⟨w₀, hwG⟩ hFf
  have hPG : P ⊆ G := fun p hp => (hPsub (subset_closure hp)).1
  have hPcomp : (connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀ ∩ P).Nonempty :=
    hPne.imp fun p hp => ⟨hGcomp (hPG hp), hp⟩
  -- the regular point
  obtain ⟨hUW, hUc, hUsm, hUeq⟩ := hU
  let ι := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃
  set pa : ι → Fin n := Sum.elim (fun _ => i) (Sum.elim (fun _ => j) fun _ => i)
  set pb : ι → Fin n := Sum.elim (fun _ => j) (Sum.elim (fun _ => l) fun _ => l)
  set da : ι → SymmetricProductSpace D.Surface D.d := Sum.elim a₁ (Sum.elim a₂ a₃)
  set db : ι → SymmetricProductSpace D.Surface D.d := Sum.elim b₁ (Sum.elim b₂ b₃)
  set du : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim d₁ (Sum.elim d₂ d₃)
  have hdw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve (pa k))) (torus (range ∘ D.curve (pb k)))
      (da k) (db k) (du k) := fun k => by
    rcases k with k | k | k
    exacts [h₁.whitney k, h₂.whitney k, h₃.whitney k]
  obtain ⟨p, hpP, hregU, hregd⟩ := Δ.exists_mem_le_ncard_triangle_and_discs hfam
    (u := U) (ψ := c₀) ⟨hUW, hUc, hUsm, hUeq⟩ hdw (φ := fun k => Quot.mk _ ⟨du k, hdw k⟩)
    (fun k => rfl) (fun k => by
      rcases k with k | k | k
      exacts [h₁.holo k, h₂.holo k, h₃.holo k])
    hPo hPne (fun p hp => hGoff p (hPG hp))
  have hpG := hPG hpP
  have hpoff : ∀ a k, p ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle (hGoff p hpG) a k
  -- finitely many points of each map on each divisor of `P`
  have hcount : ∀ k, ∀ q ∈ P,
      {ζ ∈ ball (0 : ℂ) 1 | q ∈ SymmetricProductSpace.points (diskExtension (u k) ζ)}.Finite ∧
        {ζ ∈ ball (0 : ℂ) 1 |
          q ∈ SymmetricProductSpace.points (diskExtension (u k) ζ)}.ncard ≤ b := fun k q hq => by
    obtain ⟨a, hab', ha⟩ := hb k
    obtain ⟨hfin, hle⟩ := Δ.finite_and_ncard_le_of_triangle hfam (hu k) (hGoff q (hPG hq))
      (hGV q (hPG hq)) (hGT i j l (ψ k) ha q (hPG hq))
    exact ⟨hfin, by exact_mod_cast hle.trans hab'⟩
  have hinjT : ∀ (q : κ) (τ : ℝ),
      InjOn (fun z : ℝ × ℝ => discChart (r q) (z.1 + (z.2 + τ : ℝ) * I)) Ω := by
    intro q τ z hz z' hz' heq
    have h' := injOn_discChart (fun h0 : r q = 0 => by simpa [h0] using hr q)
      (show ((z.1 : ℂ) + (z.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
        simpa using hz.1)
      (show ((z'.1 : ℂ) + (z'.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
        simpa using hz'.1) heq
    exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')
  have hball : ∀ (q : κ) (τ : ℝ), ∀ z ∈ Ω,
      discChart (r q) (z.1 + (z.2 + τ : ℝ) * I) ∈ ball (0 : ℂ) 1 := fun q τ z hz =>
    mem_ball_zero_iff.2 (norm_discChart_lt (hr q) (by simpa using hz.1))
  -- the count
  have hgc : ∀ q, ContinuousOn (g q) S := fun q => by
    rcases q with (_ | k | k) | k
    exacts [continuousOn_cornerForm_diskExtension U norm_one,
      StripDisc.continuousOn_stripForm _, StripDisc.continuousOn_stripForm _,
      StripDisc.continuousOn_stripForm _]
  have hgA : ∀ q, {z ∈ Ω | p ∈ SymmetricProductSpace.points (g q z)}.Finite := fun q => by
    rcases q with (_ | k | k) | k
    · refine Finite.of_finite_image ((Δ.finite_and_ncard_le_of_triangle hfam
        ⟨hUW, hUc, hUsm, hUeq⟩ (hGoff p hpG) (hGV p hpG) (hGT i j l c₀ hn₀ p hpG)).1.subset ?_)
        ((hinjT (Sum.inl none) 0).mono fun z hz => hz.1)
      rintro ζ ⟨z, hz, rfl⟩
      refine ⟨hball (Sum.inl none) 0 z hz.1, ?_⟩
      simpa [hg_def, hr_def, cornerForm] using hz.2
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff i) (hpoff j) (hGV p hpG)
        (hGD i j _ (hn₁ k) p hpG) (h₁.whitney k) rfl (h₁.holo k)).1
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff i) (hpoff l) (hGV p hpG)
        (hGD i l _ (hn₃ k) p hpG) (h₃.whitney k) rfl (h₃.holo k)).1
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff j) (hpoff l) (hGV p hpG)
        (hGD j l _ (hn₂ k) p hpG) (h₂.whitney k) rfl (h₂.holo k)).1
  have hmain := Bubble.sum_ncard_add_le_windows he hV (h := h)
    (fun q k => ?_) (fun q k w hw => ?_) hPc (fun p' hp' => hGV p' (hPG hp'))
    (fun q k z hz hzΩ p' hp' hpz => ?_) (fun q k p' hp' => ?_) (X := X) (B := B)
    (fun q => by rcases q with (_ | k | k) | k <;> simp [hX_def])
    (fun q => by
      rcases q with (_ | k | k) | k <;> simp [hX_def, disjoint_left])
    hBf (fun q => ?_) (g := g) (fun q => (hgc q).mono sdiff_subset) (fun q => ?_)
    (fun q z hz p' hp' hpz => (hPsub hp').2 (mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨z, hz, hpz⟩⟩))
    (B' := fun q => {z ∈ B q | Δ.MeetsNear w₀ (h q) z}) (fun _ _ hz => hz.1) (fun q z hz => ?_)
    hpP (m := b) (fun K hK hKX => ?_) hgA
  · -- reading off the multiplicities
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sum_type] at hmain
    rw [show h (Sum.inl none) = fun k => cornerForm 1 (diskExtension (u k)) from funext hcore]
      at hmain
    simp only [hh, hr_def, hc_def, hB_def, hg_def, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
      Option.elim_some] at hmain
    have hmain' : _ ≤ (b : ℤ) := Int.ofNat_le.2 hmain
    push_cast at hmain'
    have h0 : n₀ ≤
        ({z ∈ Ω | p ∈ SymmetricProductSpace.points (cornerForm 1 (diskExtension U) z)}.ncard :
          ℤ) := by
      refine (hregU n₀ (hGT i j l c₀ hn₀ p hpG)).trans (Int.ofNat_le.2 ?_)
      refine (ncard_le_ncard ?_ ((hgA (Sum.inl none)).image
        fun z => discChart 1 (z.1 + z.2 * I))).trans (ncard_image_le (hgA (Sum.inl none)))
      intro ζ hζ
      have hn := mem_ball_zero_iff.1 hζ.1
      have hpt : discChart 1 (((stripInv ζ).re : ℂ) + (stripInv ζ).im * I) = ζ := by
        rw [re_add_im, discChart, one_mul, stripMap_stripInv hn]
      refine ⟨((stripInv ζ).re, (stripInv ζ).im),
        ⟨⟨⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩, mem_univ _⟩, ?_⟩, hpt⟩
      simpa [hg_def, cornerForm, discChart, stripMap_stripInv hn] using hζ.2
    have e₁ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₁) _ =>
      add_le_add (hregd (Sum.inl k) _ (hGD i j _ (hn₁ k) p hpG)) (le_refl ({z ∈ B₁ k | Δ.MeetsNear w₀ (fun m =>
        Bubble.shiftTime (cornerForm 1 (diskExtension (u m))) (s₁ m k)) z}.ncard : ℤ))
    have e₂ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₂) _ =>
      add_le_add (hregd (Sum.inr (Sum.inl k)) _ (hGD j l _ (hn₂ k) p hpG))
        (le_refl ({z ∈ B₂ k | Δ.MeetsNear w₀ (fun m =>
          Bubble.shiftTime (cornerForm (-I) (diskExtension (u m))) (s₂ m k)) z}.ncard : ℤ))
    have e₃ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₃) _ =>
      add_le_add (hregd (Sum.inr (Sum.inr k)) _ (hGD i l _ (hn₃ k) p hpG))
        (le_refl ({z ∈ B₃ k | Δ.MeetsNear w₀ (fun m =>
          Bubble.shiftTime (cornerForm 1 (diskExtension (u m))) (s₃ m k)) z}.ncard : ℤ))
    simp only [du, Sum.elim_inl, Sum.elim_inr] at e₁ e₂ e₃
    rw [hΩ] at h0
    linarith
  · exact (continuousOn_cornerForm_diskExtension (u k) (hr q)).comp
      (f := fun y : ℝ × ℝ => (y.1, y.2 + c k q)) (Continuous.continuousOn (by fun_prop))
      fun z hz => ⟨hz.1, mem_univ _⟩
  · -- holomorphic where the values are in the set of the data
    have hsol := (Δ.isStripSolution_interior hfam (hu k) (hr q)).translate_preimage (c k q)
    have hfun : (fun z : ℝ × ℝ => cornerForm (r q) (diskExtension (u k)) (z + (0, c k q))) =
        h q k := funext fun z => congrArg (cornerForm (r q) (diskExtension (u k)))
          (Prod.ext (by simp) rfl)
    rw [hfun] at hsol
    have hmem : Complex.equivRealProdCLM w ∈
        (fun z : ℝ × ℝ => z + ((0 : ℝ), c k q)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ) ∩
          Ioo (0 : ℝ) 1 ×ˢ univ := by
      simp [Complex.equivRealProdCLM_apply, hw.1, hw.2]
    obtain ⟨hd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hsol hmem
    refine ⟨hd, fun hwV => hCR fun ξ => ?_⟩
    refine (hfam.2.1 _ ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (hr q) ?_),
      fun hv => ?_⟩).1.2.2.1 0 (left_mem_Icc.2 zero_le_one) _ hwV ξ
    · simpa [Complex.equivRealProdCLM_apply] using Ioo_subset_Icc_self hw
    · have hlt := norm_discChart_lt (hr q)
        (w := ((Complex.equivRealProdCLM w + ((0 : ℝ), c k q)).1 : ℂ) +
          (Complex.equivRealProdCLM w + ((0 : ℝ), c k q)).2 * I)
        (by simpa [Complex.equivRealProdCLM_apply] using hw)
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with hv | hv | hv <;> rw [hv] at hlt <;> simp at hlt
  · -- no divisor of `P` over the circle
    have hn1 := norm_discChart_eq_one (hr q) (p := (z.1, z.2 + c k q)) ⟨hz.1, mem_univ _⟩
      fun h' => hzΩ ⟨h'.1, mem_univ _⟩
    refine (triangle_boundary_off (D.notMem_circle (hGoff p' (hPG hp')) i)
      (D.notMem_circle (hGoff p' (hPG hp')) j) (D.notMem_circle (hGoff p' (hPG hp')) l)
      (hu k).choose).1 ⟨_, mem_closedBall_zero_iff.2 hn1.le⟩ hn1 ?_
    simp only [hh, Bubble.shiftTime, cornerForm] at hpz
    rwa [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hn1.le)] at hpz
  · refine Finite.of_finite_image ((hcount k p' hp').1.subset ?_)
      ((hinjT q (c k q)).mono fun z hz => hz.1)
    rintro ζ ⟨z, hz, rfl⟩
    refine ⟨hball q _ z hz.1, ?_⟩
    simpa [hh, Bubble.shiftTime, cornerForm] using hz.2
  · rcases q with (_ | k | k) | k
    · exact hB₀S
    all_goals simp only [hB_def, hX_def, Sum.elim_inl, Sum.elim_inr, Option.elim_some,
      sdiff_empty]
    exacts [h₁.subset k, h₃.subset k, h₂.subset k]
  · rcases q with (_ | k | k) | k
    · simpa [hcore, hg_def, hB_def, hX_def] using hlim₀
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def] using h₁.tendsto k
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def] using h₃.tendsto k
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def] using h₂.tendsto k
  · exact fun δ hδ => hz.2 P hPo hPcomp δ hδ
  · -- distinct windows share no point of a triangle
    obtain ⟨R, hR⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall
      (0 : ℝ)
    have h0K : (0 : ℝ × ℝ) ∉ K (Sum.inl none) := fun h' =>
      ((hKX (Sum.inl none)) h').2 (by simp [hX_def])
    obtain ⟨ρ, hρ, hρK⟩ := nhds_basis_ball.mem_iff.1
      ((hK (Sum.inl none)).isClosed.isOpen_compl.mem_nhds h0K)
    obtain ⟨T₀, hT₀⟩ := exists_forall_norm_stripInv_lt (lt_min hρ one_pos)
    have habs : ∀ {α : Type} {σ : ℝ} {s : ℕ → α → ℝ} (a : α), σ = 1 ∨ σ = -1 →
        Tendsto (fun k => σ * s k a) atTop atTop → Tendsto (fun k => |s k a|) atTop atTop :=
      fun a hσ hs => tendsto_atTop_mono (fun k => by
        rcases hσ with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _) hs
    have hdrift : ∀ o o', o ≠ o' →
        Tendsto (fun k => |c k (Sum.inl o) - c k (Sum.inl o')|) atTop atTop := by
      have h13 : ∀ a a', Tendsto (fun k => |s₁ k a - s₃ k a'|) atTop atTop := fun a a' =>
        tendsto_atTop_mono (fun k => le_trans (by linarith) (neg_le_abs _))
          ((h₁.moves a).atTop_add_atTop (h₃.moves a'))
      rintro (_ | a | a) (_ | a' | a') hne <;>
        simp only [hc_def, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
          zero_sub, sub_zero, abs_neg]
      · exact absurd rfl hne
      · exact habs a' (Or.inr rfl) (h₁.moves a')
      · exact habs a' (Or.inl rfl) (h₃.moves a')
      · exact habs a (Or.inr rfl) (h₁.moves a)
      · exact h₁.drift a a' fun e' => hne (by rw [e'])
      · exact h13 a a'
      · exact habs a (Or.inl rfl) (h₃.moves a)
      · exact (h13 a' a).congr fun k => abs_sub_comm _ _
      · exact h₃.drift a a' fun e' => hne (by rw [e'])
    have hev₁ : ∀ᶠ k in atTop, ∀ o o', o ≠ o' →
        2 * R < |c k (Sum.inl o) - c k (Sum.inl o')| :=
      eventually_all.2 fun o => eventually_all.2 fun o' => by
        by_cases hoo : o = o'
        · exact Eventually.of_forall fun k h' => absurd hoo h'
        · exact ((hdrift o o' hoo).eventually_gt_atTop _).mono fun k h' _ => h'
    have hev₂ : ∀ᶠ k in atTop, ∀ a, R + |T₀| < -1 * s₂ k a :=
      eventually_all.2 fun a => (h₂.moves a).eventually_gt_atTop _
    have hev₄ : ∀ᶠ k in atTop, ∀ a a', a ≠ a' → 2 * R < |s₂ k a - s₂ k a'| :=
      eventually_all.2 fun a => eventually_all.2 fun a' => by
        by_cases haa : a = a'
        · exact Eventually.of_forall fun k h' => absurd haa h'
        · exact ((h₂.drift a a' haa).eventually_gt_atTop _).mono fun k h' _ => h'
    have hev₃ : ∀ᶠ k in atTop, ∀ o, R + 1 < |c k (Sum.inl (some o))| :=
      eventually_all.2 fun o => ((hdrift (some o) none (Option.some_ne_none o)).congr fun k =>
        by simp [hc_def]).eventually_gt_atTop _
    filter_upwards [hev₁, hev₂, hev₃, hev₄] with k hk₁ hk₂ hk₃ hk₄ s hs
    set Y : (Σ _ : κ, ℝ × ℝ) → ℂ :=
      fun q => discChart (r q.1) (q.2.1 + (q.2.2 + c k q.1 : ℝ) * I) with hY
    have hbd : ∀ q ∈ s, |q.2.2| ≤ R := fun q hq => by
      simpa using hR ⟨q.2, mem_iUnion.2 ⟨q.1, (hs q hq).1.1⟩, rfl⟩
    have hre : ∀ q ∈ s, ((q.2.1 : ℂ) + (q.2.2 + c k q.1 : ℝ) * I).re ∈ Icc (0 : ℝ) 1 :=
      fun q hq => by simpa using Ioo_subset_Icc_self (hs q hq).1.2.1
    -- the two charts are apart
    have hapart : ∀ o a z z', (⟨Sum.inl o, z⟩ : Σ _ : κ, ℝ × ℝ) ∈ s →
        (⟨Sum.inr a, z'⟩ : Σ _ : κ, ℝ × ℝ) ∈ s →
        Y ⟨Sum.inl o, z⟩ ≠ Y ⟨Sum.inr a, z'⟩ := by
      intro o a z z' hz hz' heq
      have hw : min ρ 1 ≤ ‖(z.1 : ℂ) + (z.2 + c k (Sum.inl o) : ℝ) * I‖ := by
        rcases o with _ | o
        · have h' : z ∉ ball (0 : ℝ × ℝ) ρ := fun h' => hρK h' (hs _ hz).1.1
          rw [mem_ball, dist_zero_right, not_lt, Prod.norm_def] at h'
          refine (min_le_left _ _).trans (h'.trans (max_le ?_ ?_))
          · simpa [hc_def, Real.norm_eq_abs] using abs_re_le_norm ((z.1 : ℂ) + z.2 * I)
          · simpa [hc_def, Real.norm_eq_abs] using abs_im_le_norm ((z.1 : ℂ) + z.2 * I)
        · refine (min_le_right _ _).trans (le_trans ?_ (abs_im_le_norm _))
          have h1 := hk₃ o
          have h2 : |z.2| ≤ R := hbd _ hz
          have h3 := abs_sub_abs_le_abs_sub (c k (Sum.inl (some o))) (-z.2)
          rw [abs_neg, sub_neg_eq_add, add_comm (c k _)] at h3
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add]
          linarith
      have hlt := hT₀ _ (hre _ hz') (by
        have h1 := hk₂ a
        have h2 : |z'.2| ≤ R := hbd _ hz'
        have := le_abs_self T₀
        simp [hc_def]
        linarith [(abs_le.1 h2).2])
      simp only [hY, hr_def, Sum.elim_inl, Sum.elim_inr] at heq
      rw [← heq, discChart, one_mul, stripInv_stripMap (hre _ hz)] at hlt
      exact hlt.not_ge hw
    have hinj : InjOn Y s := by
      rintro ⟨q, z⟩ hq ⟨q', z'⟩ hq' heq
      have key : q = q' := by
        by_contra hne
        rcases q with o | a <;> rcases q' with o' | a'
        · have h' := congrArg stripInv heq
          simp only [hY, hr_def, Sum.elim_inl, discChart, one_mul] at h'
          rw [stripInv_stripMap (hre _ hq), stripInv_stripMap (hre _ hq')] at h'
          have h'' : z.2 + c k (Sum.inl o) = z'.2 + c k (Sum.inl o') := by
            simpa using congrArg Complex.im h'
          have := hk₁ o o' fun e' => hne (by rw [e'])
          rw [show c k (Sum.inl o) - c k (Sum.inl o') = z'.2 - z.2 by linarith] at this
          have h2 : |z.2| ≤ R := hbd _ hq
          have h3 : |z'.2| ≤ R := hbd _ hq'
          linarith [abs_sub z'.2 z.2]
        · exact hapart o a' z z' hq hq' heq
        · exact hapart o' a z' z hq' hq heq.symm
        · have haa : a ≠ a' := fun e' => hne (by rw [e'])
          simp only [hY, hr_def, Sum.elim_inr, discChart] at heq
          have h' := congrArg stripInv (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) heq)
          rw [stripInv_stripMap (hre _ hq), stripInv_stripMap (hre _ hq')] at h'
          have h'' : z.2 + c k (Sum.inr a) = z'.2 + c k (Sum.inr a') := by
            simpa using congrArg Complex.im h'
          have h1 : 2 * R < |s₂ k a - s₂ k a'| := hk₄ a a' haa
          simp only [hc_def, Sum.elim_inr] at h''
          rw [show s₂ k a - s₂ k a' = z'.2 - z.2 by linarith] at h1
          have h2 : |z.2| ≤ R := hbd _ hq
          have h3 : |z'.2| ≤ R := hbd _ hq'
          linarith [abs_sub z'.2 z.2]
      subst key
      obtain rfl := hinjT q (c k q) (hs _ hq).1.2 (hs _ hq').1.2 heq
      rfl
    rw [← Finset.card_image_of_injOn hinj, ← ncard_coe_finset]
    refine (ncard_le_ncard (fun ζ hζ => ?_) (hcount k p hpP).1).trans (hcount k p hpP).2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hζ)
    refine ⟨hball q.1 _ q.2 (hs q hq).1.2, ?_⟩
    simpa [hY, hh, Bubble.shiftTime, cornerForm] using (hs q hq).2

end MultiAnalyticData

end FloerAnalysis
