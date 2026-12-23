/-
Births carried past motions.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictures
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Stack

/-!
# Births and motions

A born picture continued by a motion of all its parallels is a born picture, and so is one below
which the old parallels move.  So a birth followed by the motion of the arc's ends and of the old
parallels has the map of the motion of the old parallels followed by the birth at the last time.

## Main definitions and results

* `Lasagna.Shape.bornPicture_glue_outer`, `Lasagna.Shape.bornPicture_glue_inner`: the unions.
* `Lasagna.Shape.bornPicture_const`: a picture that stands still is a bare annulus.
* `Lasagna.Theory.totalMap_birth_comm`: births carried past motions.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m}
  {Γ : ℝ → ℝ → ℂ} {s₀ r₁ r₂ ε c x y z : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

namespace Shape

/-- The annuli of parallels of two kinds are those of each kind. -/
theorem motionShape_sum {τ : Type} (cmp' : τ → Fin m) (dir' : τ → ℝ) (W' : τ → ℝ → ℂ) (r : ℝ)
    (φ : ℝ → ℝ) : motionShape (Sum.elim cmp cmp') (Sum.elim dir dir') (Sum.elim W W') r φ =
      motionShape cmp dir W r φ ∪ motionShape cmp' dir' W' r φ := by
  ext q
  constructor
  · rintro ⟨a | b, u, hu, s, hs, rfl⟩
    exacts [.inl ⟨a, u, hu, s, hs, rfl⟩, .inr ⟨b, u, hu, s, hs, rfl⟩]
  · rintro (⟨a, u, hu, s, hs, rfl⟩ | ⟨b, u, hu, s, hs, rfl⟩)
    exacts [⟨.inl a, u, hu, s, hs, rfl⟩, ⟨.inr b, u, hu, s, hs, rfl⟩]

/-- The annuli of the two ends of a moving arc. -/
theorem motionShape_ends (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2) {r : ℝ} (hr : r < 1)
    (hφ : ContDiff ℝ ∞ φ) :
    motionShape (fun _ : Bool => i) (fun b => if b then (1 : ℝ) else -1)
        (fun b s => Γ s (if b then 0 else 1)) r φ =
      graph i (fun ρ => Γ (φ ρ) 0) 1 (Icc r 1) ∪ graph i (fun ρ => Γ (φ ρ) 1) (-1) (Icc r 1) := by
  have one : ∀ t d : ℝ, d * d = 1 →
      IsMotion (fun _ : Unit => i) (fun _ => d) fun _ s => Γ s t := fun t d hd =>
    ⟨fun _ => hΓ.comp (contDiff_id.prodMk contDiff_const), fun _ => hd, fun _ _ _ _ _ _ => rfl⟩
  have key : ∀ t d : ℝ, d * d = 1 → graph i (fun ρ => Γ (φ ρ) t) d (Icc r 1) =
      motionShape (fun _ : Unit => i) (fun _ => d) (fun _ s => Γ s t) r φ := fun t d hd => by
    rw [motionShape_eq (one t d hd) hr hφ, iUnion_const]
    rfl
  rw [key 0 1 (one_mul 1), key 1 (-1) (by norm_num)]
  ext q
  constructor
  · rintro ⟨b, u, hu, s, hs, rfl⟩
    cases b
    · exact .inr ⟨(), u, hu, s, hs, rfl⟩
    · exact .inl ⟨(), u, hu, s, hs, rfl⟩
  · rintro (⟨_, u, hu, s, hs, rfl⟩ | ⟨_, u, hu, s, hs, rfl⟩)
    · exact ⟨true, u, hu, s, hs, rfl⟩
    · exact ⟨false, u, hu, s, hs, rfl⟩

/-- **A born picture continued by a motion** is a born picture. -/
theorem bornPicture_glue_outer (h : IsBornMotion cmp dir W i Γ s₀) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (h₁ : IsSchedule r₁ φ₁ x y) (h₂ : IsSchedule r₂ φ₂ y z) (hφ : ContDiff ℝ ∞ φ)
    (hlow : ∀ ρ ≤ r₂, φ ρ = φ₁ (ρ / r₂)) (hhigh : ∀ ρ, r₂ ≤ ρ → φ ρ = φ₂ ρ) :
    bornPicture cmp dir W i Γ (r₁ * r₂) ε (r₂ * c) φ =
      motionShape (pairComp cmp i) (pairDir dir) (pairPath W Γ) r₂ φ₂ ∪
        scale r₂ (bornPicture cmp dir W i Γ r₁ ε c φ₁) := by
  have hc' : 0 < r₂ * c := mul_pos hr₂.1 hc
  have hc1' : r₂ * c ≤ 1 := by nlinarith [hr₂.1, hr₂.2]
  obtain ⟨a1, a2⟩ := bornEnd_spec hc hc1
  obtain ⟨b1, b2⟩ := bornEnd_spec hc' hc1'
  have hlt : bornEnd c < bornEnd (r₂ * c) := by
    refine (strictMonoOn_bornHeight.lt_iff_lt (show 1 / 2 ≤ bornEnd c by linarith)
      (show 1 / 2 ≤ bornEnd (r₂ * c) by linarith)).1 (lt_of_mul_lt_mul_left ?_ hc'.le)
    rw [b2, mul_assoc, a2, mul_one]
    exact hr₂.2
  have hR : ∀ v, c * bornHeight (1 - v) ≤ 1 → r₂ * c * bornHeight (1 - v) ≤ r₂ := fun v hv => by
    rw [mul_assoc]; exact mul_le_of_le_one_right hr₂.1.le hv
  have hM : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ∀ d, Differentiable ℝ (movingCurve Γ ε d ψ) :=
    fun hψ d => (contDiff_movingCurve h hψ ε d).differentiable (by simp)
  -- the middle is the scaled curve
  have mid : arc i (movingCurve Γ ε (r₂ * c) φ) (bornInterval c) =
      scale r₂ (arc i (movingCurve Γ ε c φ₁) (bornInterval c)) := by
    rw [scale_arc _ _ _ _ (hM h₁.contDiff c)]
    have hd : Differentiable ℝ fun u => (r₂ * (movingCurve Γ ε c φ₁ u).1,
        (movingCurve Γ ε c φ₁ u).2) :=
      ((hM h₁.contDiff c).fst.const_mul r₂).prodMk (hM h₁.contDiff c).snd
    refine arc_congr i (hM hφ _) hd (by linarith) fun v hv => ?_
    simp only [movingCurve]
    rw [hlow _ (hR v ((mem_bornInterval hc hc1 v).1 hv)), mul_assoc,
      mul_div_cancel_left₀ _ hr₂.1.ne']
  -- the tails are graphs over the outer radii
  have tail : ∀ (t σ' : ℝ) (a b : ℝ), a < b → (σ' = 1 ∨ σ' = -1) →
      (∀ v ∈ Icc a b, bornTime ε (1 - v) = t ∧ r₂ ≤ r₂ * c * bornHeight (1 - v) ∧
        0 < σ' * -(deriv bornHeight (1 - v))) →
      uIcc (r₂ * c * bornHeight (1 - a)) (r₂ * c * bornHeight (1 - b)) = Icc r₂ 1 →
      arc i (movingCurve Γ ε (r₂ * c) φ) (Icc a b) =
        graph i (fun ρ => Γ (φ₂ ρ) t) σ' (Icc r₂ 1) := by
    intro t σ' a b hab hσ hv himg
    have hH : ∀ v, HasDerivAt (fun v => r₂ * c * bornHeight (1 - v))
        (-(r₂ * c * deriv bornHeight (1 - v))) v := fun v => by
      simpa using ((((contDiff_bornHeight.differentiable (by simp)) _).hasDerivAt).comp v
        ((hasDerivAt_id v).const_sub 1)).const_mul (r₂ * c)
    have hw : Differentiable ℝ fun ρ => Γ (φ₂ ρ) t :=
      (h.contDiff.comp (h₂.contDiff.prodMk contDiff_const)).differentiable (by simp)
    rw [arc_eq_graph i (H := fun v => r₂ * c * bornHeight (1 - v)) (w := fun ρ => Γ (φ₂ ρ) t)
      (hM hφ _) (fun v => (hH v).differentiableAt) hw hab (fun v hv' => ?_) hσ fun v hv' => ?_,
      himg]
    · obtain ⟨e, e', -⟩ := hv v hv'
      simp only [movingCurve, e, hhigh _ e']
    · rw [(hH v).deriv]
      have := mul_pos hc' (hv v hv').2.2
      linarith
  have upper : arc i (movingCurve Γ ε (r₂ * c) φ) (Icc (bornEnd c) (bornEnd (r₂ * c))) =
      graph i (fun ρ => Γ (φ₂ ρ) 0) 1 (Icc r₂ 1) := by
    refine tail 0 1 _ _ hlt (.inl rfl) (fun v hv => ⟨bornTime_of_le hε hε' (by linarith [hv.1]),
      ?_, by linarith [deriv_bornHeight_neg (show 1 - v < 1 / 2 by linarith [hv.1])]⟩) ?_
    · have := strictMonoOn_bornHeight.monotoneOn (show 1 / 2 ≤ bornEnd c by linarith)
        (show 1 / 2 ≤ v by linarith [hv.1]) hv.1
      rw [bornHeight_one_sub, mul_assoc]
      exact le_mul_of_one_le_right hr₂.1.le (by nlinarith)
    · rw [bornHeight_one_sub, bornHeight_one_sub, b2, mul_assoc, a2, mul_one,
        uIcc_of_le hr₂.2.le]
  have lower : arc i (movingCurve Γ ε (r₂ * c) φ) (Icc (1 - bornEnd (r₂ * c)) (1 - bornEnd c)) =
      graph i (fun ρ => Γ (φ₂ ρ) 1) (-1) (Icc r₂ 1) := by
    refine tail 1 (-1) _ _ (by linarith) (.inr rfl) (fun v hv =>
      ⟨bornTime_of_ge hε (by linarith [hv.2]), ?_,
        by linarith [deriv_bornHeight_pos (show 1 / 2 < 1 - v by linarith [hv.2])]⟩) ?_
    · have := strictMonoOn_bornHeight.monotoneOn (show 1 / 2 ≤ bornEnd c by linarith)
        (show 1 / 2 ≤ 1 - v by linarith [hv.2]) (by linarith [hv.2])
      rw [mul_assoc]
      exact le_mul_of_one_le_right hr₂.1.le (by nlinarith)
    · rw [sub_sub_cancel, sub_sub_cancel, b2, mul_assoc, a2, mul_one, uIcc_of_ge hr₂.2.le]
  have hsplit : arc i (movingCurve Γ ε (r₂ * c) φ) (bornInterval (r₂ * c)) =
      graph i (fun ρ => Γ (φ₂ ρ) 0) 1 (Icc r₂ 1) ∪ graph i (fun ρ => Γ (φ₂ ρ) 1) (-1) (Icc r₂ 1) ∪
        scale r₂ (arc i (movingCurve Γ ε c φ₁) (bornInterval c)) := by
    rw [← mid, ← upper, ← lower, bornInterval, bornInterval,
      show Icc (1 - bornEnd (r₂ * c)) (bornEnd (r₂ * c)) =
        Icc (bornEnd c) (bornEnd (r₂ * c)) ∪ Icc (1 - bornEnd (r₂ * c)) (1 - bornEnd c) ∪
          Icc (1 - bornEnd c) (bornEnd c) by
        rw [union_assoc, Icc_union_Icc_eq_Icc (by linarith) (by linarith), union_comm,
          Icc_union_Icc_eq_Icc (by linarith) hlt.le],
      arc_union, arc_union]
  rw [bornPicture, motionShape_glue h.motion hr₁ hr₂ h₁ h₂ hφ hlow hhigh, hsplit, bornPicture,
    scale_union]
  simp only [pairComp, pairDir, pairPath]
  rw [motionShape_sum, motionShape_ends h.contDiff hr₂.2 h₂.contDiff]
  ac_rfl

/-- **A born picture below which the old parallels move** is a born picture. -/
theorem bornPicture_glue_inner (h : IsBornMotion cmp dir W i Γ s₀) (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hrc : r₂ ≤ 3 / 4 * c)
    (h₁ : IsSchedule r₁ φ₁ x y) (h₂ : IsSchedule r₂ φ₂ y z) (hφ : ContDiff ℝ ∞ φ)
    (hlow : ∀ ρ ≤ r₂, φ ρ = φ₁ (ρ / r₂)) (hhigh : ∀ ρ, r₂ ≤ ρ → φ ρ = φ₂ ρ) :
    bornPicture cmp dir W i Γ (r₁ * r₂) ε c φ =
      bornPicture cmp dir W i Γ r₂ ε c φ₂ ∪ scale r₂ (motionShape cmp dir W r₁ φ₁) := by
  have e : movingCurve Γ ε c φ = movingCurve Γ ε c φ₂ := funext fun v => by
    simp only [movingCurve]
    rw [hhigh _ (hrc.trans (by nlinarith [le_bornHeight (1 - v)]))]
  rw [bornPicture, bornPicture, motionShape_glue h.motion hr₁ hr₂ h₁ h₂ hφ hlow hhigh, e]
  ac_rfl

/-- **A picture that stands still is a bare annulus** beside the strands. -/
theorem bornPicture_const {k : (Fin m → ℕ) × (Fin m → ℕ)} (h : IsBornMotion cmp dir W i Γ s₀)
    (f : σ ≃ Strand k) (hf : ∀ a, (f a).1 = cmp a ∧ (f a).direction = dir a ∧ W a y = (f a).point)
    (hΓ : Γ y = bornArc k i) {r : ℝ} (hr : r < 1) :
    bornPicture cmp dir W i Γ r ε c (fun _ => y) =
      strands k (constPath k) (Icc r 1) ∪ bornShape k i ε c := by
  have e : motionShape cmp dir W r (fun _ => y) = strands k (constPath k) (Icc r 1) := by
    rw [motionShape_eq h.motion hr contDiff_const, strands_eq_iUnion, ← f.surjective.iUnion_comp]
    refine iUnion_congr fun a => ?_
    obtain ⟨h1, h2, h3⟩ := hf a
    rw [h1, h2, show W a ∘ (fun _ : ℝ => y) = constPath k (f a) from funext fun _ => h3]
  rw [bornPicture, e]
  refine congrArg _ (congrArg (fun M => arc i M _) (funext fun v => ?_))
  simp only [movingCurve, hΓ]
  rfl

end Shape

open Shape

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {K Km K₁ K' : SphereLink} {R : Type} [CommRing R] {N : ℕ}

/-- **Births carried past motions.**  A birth among moving parallels, then the motion of all to
the last time, has the map of the motion of the old parallels, then the birth at the last
time. -/
theorem Theory.totalMap_birth_comm (A : Theory.{0} R N) (hF : A.IgnoresSweptFields T) [Fintype σ]
    (h : IsBornMotion cmp dir W i Γ s₀) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hup : IsMotion (pairComp cmp i) (pairDir dir)
      fun a s => pairPath W Γ a (s₀ + (1 - s₀) * s))
    (hre₀ : (deriv (Γ s₀) (1 / 2)).re ≠ 0) (hre₁ : (deriv (Γ 1) (1 / 2)).re ≠ 0)
    (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hK : IsPlaced T K cmp (fun a => W a 0) dir) (hK₁ : IsPlaced T K₁ cmp (fun a => W a 1) dir)
    (hKm : IsPlaced T Km (pairComp cmp i) (fun a => pairPath W Γ a s₀) (pairDir dir))
    (hK' : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a 1) (pairDir dir))
    {θ : ℝ → ℝ} (hθ : IsSchedule (1 / 2) θ 0 s₀) (hθ' : ∀ ρ, 3 / 4 ≤ ρ → θ ρ = s₀)
    (B : Diagram (fun _ : Unit => K) Km) (hbB : ∀ q, (B.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hB : B.surface.HasShape T (bornPicture cmp dir W i Γ (1 / 2) ε 1 θ))
    (B' : Diagram (fun _ : Unit => K₁) K') (hbB' : ∀ q, (B'.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hB' : B'.surface.HasShape T (bornPicture cmp dir W i Γ (1 / 2) ε 1 fun _ => 1))
    {e : (⨁ d, A.space Km d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap (pairComp cmp i) (pairDir dir)
      (fun a s => pairPath W Γ a (s₀ + (1 - s₀) * s)) T 0 1 e)
    {e₁ : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K₁ d}
    (he₁ : A.IsMotionMap cmp dir W T 0 1 e₁) :
    e ∘ₗ A.totalMap B = A.totalMap B' ∘ₗ e₁ := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hKm' : IsPlaced T Km (pairComp cmp i)
      (fun a => pairPath W Γ a (s₀ + (1 - s₀) * 0)) (pairDir dir) := by
    rwa [mul_zero, add_zero]
  have hK'' : IsPlaced T K' (pairComp cmp i)
      (fun a => pairPath W Γ a (s₀ + (1 - s₀) * 1)) (pairDir dir) := by
    rwa [mul_one, add_sub_cancel]
  -- the birth, then the motion
  obtain ⟨O, hbO, hO⟩ := exists_motionDiagram h.motion h2 (isSchedule_const h0) hK hK
  obtain ⟨φ₂, hφ₂, -⟩ := exists_isSchedule h2.2 h0 h1
  obtain ⟨U, hbU, hU⟩ := exists_motionDiagram hup h2 hφ₂ hKm' hK''
  have haff : IsSchedule (1 / 2) (fun ρ => s₀ + (1 - s₀) * φ₂ ρ) s₀ 1 := by
    obtain ⟨δ, hδ, a, b⟩ := hφ₂.exists_margin
    refine ⟨contDiff_const.add (contDiff_const.mul hφ₂.contDiff),
      fun ρ => ?_, δ, hδ, fun ρ hρ => by simp [a ρ hρ], fun ρ hρ => by simp [b ρ hρ]⟩
    have := hφ₂.mem ρ
    constructor <;> nlinarith [this.1, this.2, hs₀.1, hs₀.2]
  obtain ⟨φa, hφa, hla, hha⟩ := IsSchedule.glue h2 h2 (isSchedule_const h0) hθ
  have hpa := bornPicture_glue_inner (ε := ε) (c := 1) h h2 h2 one_pos (by norm_num)
    (isSchedule_const h0) hθ hφa.contDiff hla hha
  have lateA : ∀ ρ, 3 / 4 ≤ ρ → φa ρ = s₀ := fun ρ hρ => by
    rw [hha ρ (by linarith), hθ' ρ hρ]
  obtain ⟨Ga, hbGa, hGa⟩ := exists_bornDiagram h (r := 1 / 2 * (1 / 2)) (c := 1) (ε := ε)
    (by norm_num) (by norm_num) le_rfl hε hε' hφa (fun ρ hρ => (lateA ρ (by linarith)).ge)
    (by rwa [lateA _ (by norm_num)]) hK hKm
  have ea := A.totalMap_comp O B Ga hbO hbB hbGa hO hB hGa hpa
  obtain ⟨φA, hφA, hlA, hhA⟩ := IsSchedule.glue (show (1 / 2 * (1 / 2) : ℝ) ∈ Ioo (0 : ℝ) 1 by
    norm_num) h2 hφa haff
  have hpA := bornPicture_glue_outer (c := 1) h hε hε' (show (1 / 2 * (1 / 2) : ℝ) ∈ Ioo (0 : ℝ) 1
    by norm_num) h2 one_pos le_rfl hφa haff hφA.contDiff hlA hhA
  have lA : ∀ ρ, 3 / 4 * (1 / 2 * 1) ≤ ρ → s₀ ≤ φA ρ := fun ρ hρ => by
    rcases le_total ρ (1 / 2) with h' | h'
    · rw [hlA ρ h', lateA _ (by linarith)]
    · rw [hhA ρ h']; nlinarith [(hφ₂.mem ρ).1, hs₀.2]
  obtain ⟨GA, hbGA, hGA⟩ := exists_bornDiagram h (r := 1 / 2 * (1 / 2) * (1 / 2))
    (c := 1 / 2 * 1) (ε := ε) (by norm_num) (by norm_num) (by norm_num) hε hε' hφA lA
    (by rwa [hlA _ (by norm_num), lateA _ (by norm_num)]) hK hK'
  have eA := A.totalMap_comp Ga U GA hbGa hbU hbGA hGa hU hGA hpA
  rw [he _ h2 _ hφ₂ U hbU hU, ea, A.isMotionMap_id h.motion h0 hK _ h2 _ (isSchedule_const h0) O
    hbO hO, LinearMap.comp_id] at eA
  -- the motion, then the birth
  obtain ⟨ψ₁, hψ₁, -⟩ := exists_isSchedule h2.2 h0 h1
  obtain ⟨V, hbV, hV⟩ := exists_motionDiagram h.motion h2 hψ₁ hK hK₁
  obtain ⟨ψb, hψb, hlb, hhb⟩ := IsSchedule.glue h2 h2 hψ₁ (isSchedule_const h1)
  have hpb := bornPicture_glue_inner (ε := ε) (c := 1) h h2 h2 one_pos (by norm_num)
    hψ₁ (isSchedule_const h1) hψb.contDiff hlb hhb
  have lateB : ∀ ρ, 3 / 4 ≤ ρ → ψb ρ = 1 := fun ρ hρ => hhb ρ (by linarith)
  obtain ⟨Gb, hbGb, hGb⟩ := exists_bornDiagram h (r := 1 / 2 * (1 / 2)) (c := 1) (ε := ε)
    (by norm_num) (by norm_num) le_rfl hε hε' hψb
    (fun ρ hρ => hs₀.2.trans (lateB ρ (by linarith)).ge)
    (by rwa [lateB _ (by norm_num)]) hK hK'
  have eb := A.totalMap_comp V B' Gb hbV hbB' hbGb hV hB' hGb hpb
  obtain ⟨U', hbU', hU'⟩ := exists_motionDiagram hup h2 (isSchedule_const h1) hK'' hK''
  obtain ⟨ψB, hψB, hlB, hhB⟩ := IsSchedule.glue (show (1 / 2 * (1 / 2) : ℝ) ∈ Ioo (0 : ℝ) 1 by
    norm_num) h2 hψb (isSchedule_const h1)
  have hpB := bornPicture_glue_outer (c := 1) h hε hε' (show (1 / 2 * (1 / 2) : ℝ) ∈ Ioo (0 : ℝ) 1
    by norm_num) h2 one_pos le_rfl hψb (isSchedule_const h1) hψB.contDiff hlB hhB
  have lB : ∀ ρ, 3 / 4 * (1 / 2 * 1) ≤ ρ → ψB ρ = 1 := fun ρ hρ => by
    rcases le_total ρ (1 / 2) with h' | h'
    · rw [hlB ρ h', lateB _ (by linarith)]
    · rw [hhB ρ h']
  obtain ⟨GB, hbGB, hGB⟩ := exists_bornDiagram h (r := 1 / 2 * (1 / 2) * (1 / 2))
    (c := 1 / 2 * 1) (ε := ε) (by norm_num) (by norm_num) (by norm_num) hε hε' hψB
    (fun ρ hρ => hs₀.2.trans (lB ρ hρ).ge) (by rwa [lB _ le_rfl]) hK hK'
  have eB := A.totalMap_comp Gb U' GB hbGb hbU' hbGB hGb
    (S₂ := motionShape (pairComp cmp i) (pairDir dir) (pairPath W Γ) (1 / 2) fun _ => 1)
    (by
      convert hU' using 1
      refine congrArg (ofCurves _) ?_
      funext a u
      simp [motionCurve]) hGB hpB
  rw [A.isMotionMap_id hup h1 hK'' _ h2 _ (isSchedule_const h1) U' hbU'
    hU', LinearMap.id_comp, eb, he₁ _ h2 _ hψ₁ V hbV hV] at eB
  rw [← eA, ← eB]
  exact (A.totalMap_eq_of_bornSchedules hF h (by norm_num) (by norm_num) (by norm_num) hε hε'
    hφA hψB lA (fun ρ hρ => hs₀.2.trans (lB ρ hρ).ge) GA GB hbGA hbGB hGA hGB).symm

end Lasagna

end
