/-
The Euler measure and the point measures at a tuple from the turns in the bands.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField
import Canon.Lemmas.FloerAnalysis.SpinPairing.QuadrantMean
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceField

/-!
# The Euler measure at a tuple

On a surface with two flows, one each way, let a lift to spinors of the field be given off discs
about the base point and about the points of a tuple.  The tangent vectors of normal coordinate
`1` make a field with zeros of index `-2` at chosen quadrants of the points, and the velocities of
the circles turn against it as the lift turns along the edges of the bands.  So the Euler measure
of a periodic domain and twice its point measures at the tuple add up to a sum over the bands
(`FloerAnalysis.SpinPairing.eulerMeasure_add_pointMeasures`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The Euler measure and the point measures at a tuple.**  Let a lift to spinors of the field
off discs about the base point and the points of a tuple have turns `-2 m i - δ o i` and `-δ o j`
along the edges of the bands, and turn `τ` times from lifts on the discs of the tuple.  Then the
Euler measure of a periodic domain plus twice its point measures at the tuple is `-2` times the
sum of the turns `m i` weighted with its jumps. -/
theorem eulerMeasure_add_pointMeasures {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    {F : LowerFlow w g} {G : LowerFlow (fun q => -w q) g}
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)
    (B' : G.Bands fun q => -L q) [CompactSpace S] [Nonempty S]
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = F.level)
    (hlev : G.level = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hsign₂ : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u)
    {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b j (Circle.exp θ))
    (hca : ∀ i, range (fun s => ι (a i s)) = F.circle i)
    (hcb : ∀ j, range (fun s => ι (b j s)) = G.circle j) {P : S → ℤ}
    (hP : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ p, P q = P p)
    {A A' : Fin g → ℤ}
    (hA : ∀ i θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump P (a i) θ (A i))
    (hA' : ∀ j θ, (∀ i, b j (Circle.exp θ) ∉ range (a i)) → HasJump P (b j) θ (A' j))
    {Φ : Fin g → ℝ → ℝ} {ρ : Fin g → ℤ}
    (hΦ : ∀ i, (ρ i = 1 ∨ ρ i = -1) ∧ Surjective (Φ i) ∧
      (∀ θ (k : ℤ), Φ i (θ + k * (2 * π)) = Φ i θ + ρ i * k * (2 * π)) ∧
      StrictMono (fun t => (ρ i : ℝ) * Φ i t) ∧
      (∀ θ, ι (a i (Circle.exp (Φ i θ))) = B.param i (0, θ)) ∧
      ∀ θ, invFun ι (B.param i (0, θ)) ∉ ⋃ k, range (b k) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (invFun ι (B.param i (δ, θ))) -
          P (invFun ι (B.param i (-δ, θ))) = τ * ρ i * B.o i * A i)
    {Φ' : Fin g → ℝ → ℝ} {ρ' : Fin g → ℤ}
    (hΦ' : ∀ j, (ρ' j = 1 ∨ ρ' j = -1) ∧ Surjective (Φ' j) ∧
      (∀ θ (k : ℤ), Φ' j (θ + k * (2 * π)) = Φ' j θ + ρ' j * k * (2 * π)) ∧
      StrictMono (fun t => (ρ' j : ℝ) * Φ' j t) ∧
      (∀ θ, ι (b j (Circle.exp (Φ' j θ))) = B'.param j (0, θ)) ∧
      ∀ θ, invFun ι (B'.param j (0, θ)) ∉ ⋃ k, range (a k) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (invFun ι (B'.param j (δ, θ))) -
          P (invFun ι (B'.param j (-δ, θ))) = τ * ρ' j * B'.o j * A' j)
    {z : S} (hza : ∀ i, z ∉ range (a i)) (hzb : ∀ j, z ∉ range (b j)) (hPz : P z = 0)
    {x : Fin g → S} (σ : Equiv.Perm (Fin g))
    (hxa : ∀ k, x k ∈ range (a k)) (hxb : ∀ k, x k ∈ range (b (σ k)))
    {c : Option (Fin g) → S} (hcn : c none = z) (hcs : ∀ k, c (some k) = x k)
    {r₁ : Option (Fin g) → ℝ} (hr₁ : ∀ k, 0 < r₁ k)
    (hr₁t : ∀ k, closedBall (chartAt ℂ (c k) (c k)) (r₁ k) ⊆ (chartAt ℂ (c k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k))
        ((chartAt ℂ (c l)).symm '' closedBall (chartAt ℂ (c l) (c l)) (r₁ l)))
    (hband : ∀ k, ∀ p ∈ (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k),
      (∀ i, ι p ∈ B.band i → k = some i) ∧
      (∀ j, ι p ∈ B'.band j → k = some (σ.symm j)) ∧
      (∀ i, ι p ∉ range (fun θ => B.param i (B.ε i, θ)) ∪ range fun θ => B.param i (-B.ε i, θ)) ∧
      ∀ j, ι p ∉ range (fun θ => B'.param j (B'.ε j, θ)) ∪ range fun θ => B'.param j (-B'.ε j, θ))
    {s : M → ℂ × ℂ} (hs : ContinuousOn s F.level)
    (hsp : ∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (r₁ k),
      IsSpinor (L (ι p) (w (ι p))) (s (ι p)) ∧ s (ι p) ≠ 0)
    {m : Fin g → ℤ}
    (hm : ∀ i, ∀ δ : ℤ, δ = 1 ∨ δ = -1 →
      Winds (fun θ => normal (s (B.param i ((δ : ℝ) * B.ε i, θ)))
        (F.levelVector i L (sideLoop (B.R i) ((δ : ℝ) * B.ε i) θ) (sideVel (B.R i) θ)))
        (-2 * m i - δ * B.o i))
    (hm' : ∀ j, ∀ δ : ℤ, δ = 1 ∨ δ = -1 →
      Winds (fun θ => normal (s (B'.param j ((δ : ℝ) * B'.ε j, θ)))
        (G.levelVector j (fun q => -L q) (sideLoop (B'.R j) ((δ : ℝ) * B'.ε j) θ)
          (sideVel (B'.R j) θ))) (-(δ * B'.o j)))
    {r : Option (Fin g) → M → ℂ × ℂ}
    (hr : ∀ k, ContinuousOn (fun p : S => r k (ι p))
      ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k)))
    (hrp : ∀ k, ∀ p ∈ (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k),
      IsSpinor (L (ι p) (w (ι p))) (r k (ι p)) ∧ r k (ι p) ≠ 0)
    {μ : Option (Fin g) → ℤ} (hμs : ∀ k, μ (some k) = τ)
    (hμ : ∀ k, Winds (fun θ => spinorFactor
      (r k (ι ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + r₁ k * rim θ))))
      (s (ι ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + r₁ k * rim θ))))) (μ k)) :
    eulerMeasure (range ∘ a) (range ∘ b) P +
        2 * ∑ k, pointMeasureAt (range ∘ a) (range ∘ b) P (x k) =
      ((-2 * ∑ i, B.o i * (τ * ρ i * B.o i * A i) * m i : ℤ) : ℚ) := by
  classical
  have : T2Space S := hemb.t2Space
  have hlevel : ∀ p, ι p ∈ F.level := fun p => hrange.le (mem_range_self p)
  set Bk : Option (Fin g) → Set S := fun k =>
    (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (r₁ k)
  have hBD : ∀ k, Bk k ⊆ (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k) :=
    fun k => image_mono ball_subset_closedBall
  have hBn : ∀ k, Bk (some k) ∈ 𝓝 (x k) := fun k => by
    rw [← hcs k]
    exact ((chartAt ℂ (c (some k))).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hr₁t _))).mem_nhds ⟨_, mem_ball_self (hr₁ _),
        (chartAt ℂ (c (some k))).left_inv (mem_chart_source ℂ _)⟩
  choose q hq sA sB hsA hsB hqa hqb hpm using fun k => exists_quadrant B B' hemb hrange hlev ha hb
    hab hca hcb hP (hΦ k).2.2.2.2.2 (hΦ' (σ k)).2.2.2.2.2 (hxa k) (hxb k) (hBn k)
  set q' : Option (Fin g) → S := fun k => k.elim z q
  have hqB : ∀ k, q' k ∈ Bk k := by
    rintro (_ | k)
    · exact ⟨_, mem_ball_self (hr₁ none),
        ((chartAt ℂ (c none)).left_inv (mem_chart_source ℂ _)).trans hcn⟩
    · exact (hq k).1
  have hqinj : Injective q' := fun k l h => not_ne_iff.1 fun hne =>
    disjoint_left.1 (hd hne) (hBD k (hqB k)) (hBD l (h ▸ hqB l))
  obtain ⟨Y, hYc, hY0, hYn, hYi⟩ := exists_field_of_lift hι hLc hτ hsign hr₁ hr₁t hd hqB (s := s)
    (hs.comp hemb.continuous.continuousOn fun p _ => hlevel p) hsp hr hrp hμ
  have hYc' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ (range q')ᶜ) := fun φ hφ =>
    hYc φ hφ
  have hYneg : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component (-Y) φ) (φ.source ∩ (range q')ᶜ) := fun φ hφ =>
    (hYc' φ hφ).neg.congr fun p _ => by simp [TransverseField.component]
  have hsB₀ : ∀ (i : Fin g) (δ θ : ℝ), |δ| ≤ B.ε i → B.param i (δ, θ) ∈ F.level :=
    fun i δ θ h => F.exit_mem_level (B.crossing i δ θ h)
  have hsB' : ∀ (j : Fin g) (δ θ : ℝ), |δ| ≤ B'.ε j → B'.param j (δ, θ) ∈ F.level :=
    fun j δ θ h => hlev ▸ G.exit_mem_level (B'.crossing j δ θ h)
  have hTa : ∀ i, Winds (fun φ => HeegaardFloer.velocity (a i) (Circle.exp φ) /
      Y (a i (Circle.exp φ))) (ρ i * τ * (-2 * m i + sA i * B.o i)) := fun i => by
    obtain ⟨hρ, hsurj, hper, hmono, hval, -⟩ := hΦ i
    have hneg : -sA i = 1 ∨ -sA i = -1 := by rcases hsA i with h | h <;> simp [h]
    have hle : |((-sA i : ℤ) : ℝ) * B.ε i| ≤ B.ε i := by
      rcases hneg with h | h <;> simp [h, abs_of_pos (B.ε_pos i)]
    have hedge : ∀ (p : S) θ, ι p = B.param i (((-sA i : ℤ) : ℝ) * B.ε i, θ) → p ∉ ⋃ k, Bk k :=
      fun p θ hp h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        refine (hband k p (hBD k hk)).2.2.1 i (hp ▸ ?_)
        rcases hneg with h | h
        · exact Or.inl ⟨θ, by simp [h]⟩
        · exact Or.inr ⟨θ, by simp [h]⟩
    have hw := winds_velocity_band B hι hemb hdι hrange hLc hLi hτ hsign i (hsa i)
      (ha.velocity_ne_zero i) hρ hsurj hper hmono hval hYc' hY0 hneg
      (fun p t θ ht hp => by
        rintro ⟨k, rfl⟩
        have ht' : |((-sA i : ℤ) : ℝ) * t| ≤ B.ε i := by
          rcases hneg with h | h <;> simp [h, abs_of_nonneg ht.1, ht.2]
        obtain rfl := (hband k _ (hBD k (hqB k))).1 i (hp ▸ mem_image_of_mem _
          ⟨abs_le.1 ht', mem_univ θ⟩)
        obtain ⟨δ, θ', hδ, hpos, hq⟩ := hqa i
        have e := (B.eq_of_param i (p := (δ, θ')) (p' := (((-sA i : ℤ) : ℝ) * t, θ))
          ⟨abs_le.1 hδ, mem_univ _⟩ ⟨abs_le.1 ht', mem_univ _⟩ (hq.symm.trans hp)).1
        simp only [] at e
        rcases hsA i with h | h <;> simp [h] at e hpos <;> linarith [ht.1])
      (s := s) (hs.comp_continuous ((B.continuousOn_param i).comp_continuous (by fun_prop)
        fun θ => ⟨abs_le.1 hle, mem_univ _⟩) fun θ => hsB₀ i _ θ hle)
      (fun θ => by
        obtain ⟨p, hp⟩ := hrange.ge (hsB₀ i _ θ hle)
        exact hp ▸ hsp p (hedge p θ hp))
      (fun p θ hp => hYn p (hedge p θ hp)) (hm i (-sA i) hneg)
    refine (congrArg (Winds _) ?_).mp hw
    ring
  have hTb : ∀ j, Winds (fun φ => HeegaardFloer.velocity (b j) (Circle.exp φ) /
      Y (b j (Circle.exp φ))) (ρ' j * τ * (sB (σ.symm j) * B'.o j)) := fun j => by
    obtain ⟨hρ, hsurj, hper, hmono, hval, -⟩ := hΦ' j
    have hs' : -sB (σ.symm j) = 1 ∨ -sB (σ.symm j) = -1 := by
      rcases hsB (σ.symm j) with h | h <;> simp [h]
    set i := σ.symm j with hij
    have hle : |((-sB i : ℤ) : ℝ) * B'.ε j| ≤ B'.ε j := by
      rcases hs' with h | h <;> simp [h, abs_of_pos (B'.ε_pos j)]
    have hedge : ∀ (p : S) θ, ι p = B'.param j (((-sB i : ℤ) : ℝ) * B'.ε j, θ) → p ∉ ⋃ k, Bk k :=
      fun p θ hp h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        refine (hband k p (hBD k hk)).2.2.2 j (hp ▸ ?_)
        rcases hs' with h | h
        · exact Or.inl ⟨θ, by simp [h]⟩
        · exact Or.inr ⟨θ, by simp [h]⟩
    have hw := winds_velocity_band B' hι hemb hdι (hrange.trans hlev.symm) hLc.neg
      (fun q => neg_injective.comp (hLi q)) hτ hsign₂ j (hsb j) (hb.velocity_ne_zero j) hρ hsurj
      hper hmono hval hYneg (fun p hp => neg_ne_zero.2 (hY0 p hp)) hs'
      (fun p t θ ht hp => by
        rintro ⟨k, rfl⟩
        have ht' : |((-sB i : ℤ) : ℝ) * t| ≤ B'.ε j := by
          rcases hs' with h | h <;> simp [h, abs_of_nonneg ht.1, ht.2]
        obtain rfl := (hband k _ (hBD k (hqB k))).2.1 j (hp ▸ mem_image_of_mem _
          ⟨abs_le.1 ht', mem_univ θ⟩)
        obtain ⟨δ, θ', hδ, hpos, hq⟩ := hqb i
        have hj : σ i = j := σ.apply_symm_apply j
        rw [hj] at hq hδ
        have e := (B'.eq_of_param j (p := (δ, θ')) (p' := (((-sB i : ℤ) : ℝ) * t, θ))
          ⟨abs_le.1 hδ, mem_univ _⟩ ⟨abs_le.1 ht', mem_univ _⟩ (hq.symm.trans hp)).1
        simp only [] at e
        rcases hsB i with h | h <;> simp [h] at e hpos <;> linarith [ht.1])
      (s := s) (hs.comp_continuous ((B'.continuousOn_param j).comp_continuous (by fun_prop)
        fun θ => ⟨abs_le.1 hle, mem_univ _⟩) fun θ => hsB' j _ θ hle)
      (fun θ => by
        obtain ⟨p, hp⟩ := hrange.ge (hsB' j _ θ hle)
        have h := hsp p (hedge p θ hp)
        rw [← hp]
        simpa using h)
      (fun p θ hp => ?hYs) (hm' j _ hs')
    case hYs =>
      have h : surfaceVel ι L p (-Y p) = -surfaceVel ι L p (Y p) := by
        simpa using surfaceVel_smul (ι := ι) (L := L) p (-1) (Y p)
      show normal (s (ι p)) (-(surfaceVel ι L p (-Y p))) = 1
      rw [h, neg_neg]
      exact hYn p (hedge p θ hp)
    have h1 : Winds (fun _ => (-1 : ℂ)) 0 :=
      ⟨fun _ => π * Complex.I, continuous_const, fun _ => Complex.exp_pi_mul_I, by simp⟩
    convert h1.mul hw using 1
    · funext φ
      simp [div_neg]
    · ring
  set Z : Finset S := Finset.univ.image q'
  have hZ : (Z : Set S) = range q' := by simp [Z]
  have hZoff : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b) := hZ ▸ range_subset_iff.2 (by
    rintro (_ | k)
    · intro h
      rcases h with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [hza i hi, hzb i hi]
    · exact (hq k).2)
  have hT := eulerMeasure_eq_sum_of_field ha hb hab hsa hsb (g := P)
    (fun R hR p hp => by
      rw [regionValue, dif_pos ⟨p, hp⟩]
      obtain ⟨y, hy, rfl⟩ := hR
      exact (hP y hy p hp).trans (hP y hy _ (Set.Nonempty.some_mem ⟨p, hp⟩)).symm)
    hZoff (fun φ hφ => by rw [hZ]; exact hYc φ hφ)
    (fun p hp => hY0 p fun h => hp (Finset.mem_coe.1 (hZ.ge h)))
    (j := extend q' (fun k => -2 * τ * μ k) 0)
    (fun p hp => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      rw [hqinj.extend_apply]
      exact hYi k)
    hTa hTb hA hA'
  rw [hT, Finset.sum_image fun k _ l _ h => hqinj h, Fintype.sum_option]
  simp only [hqinj.extend_apply, hμs]
  rw [show q' none = z from rfl, hPz, ← Equiv.sum_comp σ fun j =>
    A' j * (ρ' j * τ * (sB (σ.symm j) * B'.o j))]
  simp only [show ∀ k, q' (some k) = q k from fun _ => rfl, Equiv.symm_apply_apply, hpm]
  push_cast
  simp only [Finset.mul_sum, mul_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases hτ with rfl | rfl <;> rcases B.o_eq k with h | h <;> rcases B'.o_eq (σ k) with h' | h' <;>
    simp only [h, h'] <;> push_cast <;> ring

end FloerAnalysis.SpinPairing
