import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.CobordismSingularities.MarkedCircles
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.CobordismSingularities.Structured.FibrewiseEmbedding
import Canon.Lemmas.CobordismSingularities.Structured.ForgetSmoothing
import Canon.Lemmas.CobordismSingularities.Structured.LinkValues
import Canon.Lemmas.CobordismSingularities.Structured.MovingPoint
import Canon.Lemmas.CobordismSingularities.Structured.MovingPointStill
import Canon.Lemmas.CobordismSingularities.Structured.ProductPlacing
import Canon.Lemmas.CobordismSingularities.Structured.SimpleSmoothing
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingClosed
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingExists
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingLifts
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingSection
import Canon.Lemmas.Topology.OrthonormalFrameRotate
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Tests for smoothed families of frames

* Over one parameter the fibrewise injective immersions of `ℝ^r` with all its tangent vectors are
  the smooth injective immersions.  Turning the unit circle by an angle that depends continuously
  on the parameter is one, and so is `t ↦ t + t ^ 3` on a line, by its derivative.
* The double covering of the circle merges points, cubing on the line kills a vector,
  `t ↦ t + t |t|` is not smooth and a jump is not continuous in the parameter: none of them is one.
* A simplex of smoothed frames gives moved fibres that form a simplex of closed bordisms, with a
  point over exactly the points of the links at the base points of its frames.
* The fibres follow a family of frames parameter by parameter: read through the family composed
  with a map of extended simplices they are the preimages of those read through the family.
* The orthogonal group acts on the frames alone, freely, and forgetting the smoothing is
  equivariant.
* Over empty links the only smoothing is the empty one, and every family of frames has it; the
  base points of a family with a smoothing may move.
* The point of the link of the half-interval, left where it is, is a smoothed frame with a
  nonempty fibre; moved off to infinity along a parameter it is moved smoothly and injectively
  and is no smoothing.
* A point that moves with its label continuously and not smoothly is smoothed by moving every
  point of it to the origin.
* In the circles with marked points the moved fibres and their walls are at the middle times of
  the looped direction, and the circle left where it is, a fibre with nonzero vectors, is a
  smoothing.
* Over every framed datum every frame has a smoothing; that of a domain wall has a moved point
  on each side.
* Points stay apart and a nonzero vector goes to a nonzero one; no point or vector enters an omitted
  coordinate; every stratum of a smoothed fibre is embedded.  The fibre viewed through a frame is
  the link read through it.
* The moved fibre at a vertex is a closed cell of the bordisms of the shorter datum.  Every frame
  of every datum lifts; over a framed datum every family does, equivariantly; over data of length
  one forgetting the smoothing is a weak equivalence, though at the end of the half-interval no
  bijection.
-/

namespace CobordismSingularities.SmoothingSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

open SimpleData

variable {n k l : ℕ}

/-! ### Fibrewise injective immersions -/

/-- A family that does not depend on the parameter is smooth when its map is. -/
theorem isSmoothFamily_of_contDiff {A : Type} [TopologicalSpace A] (U : Set A) {r r' : ℕ}
    {f : (Fin r → ℝ) → Fin r' → ℝ} (hf : ContDiff ℝ ∞ f) : IsSmoothFamily U fun _ : A => f :=
  ⟨fun _ _ => hf, fun _ => ((hf.continuous_iteratedFDeriv (mod_cast le_top)).comp
    continuous_snd).continuousOn⟩

/-- **Smooth injective immersions.**  Over one parameter the fibrewise injective immersions of
`ℝ^r` with all its tangent vectors are the smooth maps to some `ℝ^r'` that are injective with
injective derivatives and vanish at the omitted coordinates, each with its derivative on the
vectors. -/
theorem isFibrewiseInjectiveImmersion_iff (omitted : ℕ → ℕ) (r : ℕ)
    (S : Set ((ExtSimplex 0 × PointVector) × PointVector)) :
    IsFibrewiseInjectiveImmersion omitted
        {p | ∃ e u : Fin r → ℝ, p.2 = (extendZero r e, extendZero r u)} S ↔
      ∃ (r' : ℕ) (f : (Fin r → ℝ) → Fin r' → ℝ), ContDiff ℝ ∞ f ∧ Function.Injective f ∧
        (∀ e, Function.Injective (fderiv ℝ f e)) ∧ (∀ e q, extendZero r' (f e) (omitted q) = 0) ∧
        S = {w | ∃ e u : Fin r → ℝ, w.1.2 = (extendZero r e, extendZero r u) ∧
          w.2 = (extendZero r' (f e), extendZero r' (fderiv ℝ f e u))} := by
  have hz : ∀ K, extendZero K (0 : Fin K → ℝ) = 0 := fun K => funext fun i => by simp [extendZero]
  have hres : ∀ {K} (v : Fin K → ℝ) (i : Fin K), extendZero K v i = v i := fun v i => by
    simp [extendZero]
  constructor
  · rintro ⟨σ, rfl, -, hinj, hfree, hsm⟩
    obtain ⟨U, -, hU, r₀, r', Ψ, hΨ, hr⟩ := hsm (ExtSimplex.vertex 0)
    let L : (Fin r → ℝ) →L[ℝ] Fin r₀ → ℝ := ContinuousLinearMap.pi fun i =>
      if h : (i : ℕ) < r then ContinuousLinearMap.proj ⟨i, h⟩ else 0
    have hL : ∀ e (e₀ : Fin r₀ → ℝ), extendZero r e = extendZero r₀ e₀ → e₀ = L e := fun e e₀ h =>
      funext fun i => by
        rw [← hres e₀ i, ← h]
        by_cases hi : (i : ℕ) < r <;> simp [extendZero, L, hi]
    let f := Ψ (ExtSimplex.vertex 0) ∘ L
    have hf : ContDiff ℝ ∞ f := (hΨ.1 _ hU).comp L.contDiff
    have hd : ∀ e u, fderiv ℝ f e u = fderiv ℝ (Ψ (ExtSimplex.vertex 0)) (L e) (L u) := by
      intro e u
      rw [((((hΨ.1 _ hU).differentiable (by simp)) (L e)).hasFDerivAt.comp e
        L.hasFDerivAt).fderiv]
      rfl
    have hσ : ∀ e u, σ (ExtSimplex.vertex 0, (extendZero r e, extendZero r u)) =
        (extendZero r' (f e), extendZero r' (fderiv ℝ f e u)) := fun e u => by
      obtain ⟨e₀, u₀, h1, h2⟩ := hr (ExtSimplex.vertex 0, (extendZero r e, extendZero r u))
        ⟨e, u, rfl⟩ hU
      rw [h2, hL e e₀ (congrArg Prod.fst h1 :), hL u u₀ (congrArg Prod.snd h1 :), hd]
      rfl
    have key : ∀ {e u e' u'}, f e = f e' → fderiv ℝ f e u = fderiv ℝ f e' u' → e = e' ∧ u = u' := by
      intro e u e' u' h1 h2
      have h := hinj (x₁ := (ExtSimplex.vertex 0, (extendZero r e, extendZero r u))) ⟨e, u, rfl⟩
        (x₂ := (ExtSimplex.vertex 0, (extendZero r e', extendZero r u'))) ⟨e', u', rfl⟩
        (Prod.ext rfl (((hσ e u).trans (by rw [h1, h2])).trans (hσ e' u').symm))
      exact ⟨extendZero_injective r (congrArg (fun p => p.2.1) h),
        extendZero_injective r (congrArg (fun p => p.2.2) h)⟩
    refine ⟨r', f, hf, fun e e' h => (key (u := 0) (u' := 0) h (by simp)).1,
      fun e u u' h => (key rfl h).2, fun e q => ?_, ?_⟩
    · have := (hfree (ExtSimplex.vertex 0, (extendZero r e, extendZero r 0)) ⟨e, 0, rfl⟩ q).1
      rwa [hσ] at this
    · ext w
      constructor
      · rintro ⟨⟨s, p⟩, ⟨e, u, rfl⟩, rfl⟩
        obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim (α := ExtSimplex 0) _ _
        exact ⟨e, u, rfl, hσ e u⟩
      · rintro ⟨e, u, h1, h2⟩
        refine ⟨w.1, ⟨e, u, h1⟩, Prod.ext rfl ?_⟩
        have : w.1 = (ExtSimplex.vertex 0, (extendZero r e, extendZero r u)) :=
          Prod.ext (Subsingleton.elim (α := ExtSimplex 0) _ _) h1
        rw [h2, this]
        exact hσ e u
  · rintro ⟨r', f, hf, hinj, himm, hfree, rfl⟩
    let P : (ℕ → ℝ) → Fin r → ℝ := fun x i => x i
    have hP : ∀ e, P (extendZero r e) = e := fun e => funext fun i => hres e i
    have hPc : Continuous P := continuous_pi fun i => continuous_apply _
    have hE : Continuous (extendZero r') := continuous_pi fun i => by
      by_cases hi : i < r' <;> simp only [extendZero, hi, dif_pos, dif_neg, not_false_iff]
      · exact continuous_apply _
      · exact continuous_const
    refine ⟨fun p => (extendZero r' (f (P p.2.1)), extendZero r' (fderiv ℝ f (P p.2.1) (P p.2.2))),
      ?_, ?_, ?_, ?_, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, r', fun _ => f,
        isSmoothFamily_of_contDiff _ hf, ?_⟩⟩
    · ext w
      constructor
      · rintro ⟨e, u, h1, h2⟩
        exact ⟨w.1, ⟨e, u, h1⟩, Prod.ext rfl (by simp only [h1, h2, hP])⟩
      · rintro ⟨p, ⟨e, u, h⟩, rfl⟩
        exact ⟨e, u, h, by simp only [h, hP]⟩
    · refine Continuous.continuousOn ((hE.comp (hf.continuous.comp (hPc.comp
        (continuous_fst.comp continuous_snd)))).prodMk (hE.comp ?_))
      exact ((hf.continuous_fderiv (by simp)).comp (hPc.comp
        (continuous_fst.comp continuous_snd))).clm_apply
        (hPc.comp (continuous_snd.comp continuous_snd))
    · rintro p ⟨e, u, h⟩ q ⟨e', u', h'⟩ hpq
      have h1 := congrArg Prod.fst hpq
      have h2 := extendZero_injective r' (congrArg (fun x => x.2.1) hpq)
      have h3 := extendZero_injective r' (congrArg (fun x => x.2.2) hpq)
      simp only [h, h', hP] at h2 h3
      obtain rfl := hinj h2
      obtain rfl := himm _ h3
      exact Prod.ext h1 (h.trans h'.symm)
    · rintro p ⟨e, u, h⟩ q
      simp only [h, hP]
      refine ⟨hfree e q, ?_⟩
      by_cases hq : omitted q < r'
      · have h0 : (fun e => f e ⟨omitted q, hq⟩) = fun _ => 0 := funext fun e => by
          simpa [extendZero, hq] using hfree e q
        have h1 := (hasFDerivAt_pi'.1 ((hf.differentiable (by simp)) e).hasFDerivAt
          ⟨omitted q, hq⟩).fderiv
        rw [h0] at h1
        simpa [extendZero, hq] using (congrArg (fun A => A u) h1).symm
      · simp [extendZero, hq]
    · rintro p ⟨e, u, h⟩ -
      exact ⟨e, u, h, by simp only [h, hP]⟩

/-- The origin, over every parameter, left where it is. -/
theorem isFibrewiseInjectiveImmersion_origin (omitted : ℕ → ℕ) (l : ℕ) :
    IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex l × PointVector | p.2 = 0}
      {w | w.1.2 = 0 ∧ w.2 = 0} := by
  refine ⟨fun _ => (0 : PointVector), ?_, continuousOn_const, fun p hp q hq h => ?_,
    fun _ _ _ => ⟨rfl, rfl⟩, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 0, 0, fun _ _ => 0,
      isSmoothFamily_origin _ 0 0, fun p hp _ => ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w.1, h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, rfl⟩
  · exact Prod.ext (congrArg Prod.fst h :) (Eq.trans hp hq.symm)
  · have e : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v => funext fun i => by simp [extendZero]
    exact ⟨0, 0, hp.trans (Prod.ext (e 0).symm (e 0).symm),
      Prod.ext (funext fun i => by simp [extendZero]) (funext fun i => by simp [extendZero])⟩

/-- No point is moved into an omitted coordinate. -/
theorem not_isFibrewiseInjectiveImmersion_omitted (omitted : ℕ → ℕ) (l i : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex l × PointVector | p.2 = 0}
      {w | w.1.2 = 0 ∧ w.2 = (Pi.single (omitted i) 1, 0)} := by
  rintro ⟨σ, hS, -, -, hfree, -⟩
  have hw : ((ExtSimplex.vertex 0, (0 : PointVector)), (Pi.single (omitted i) 1, (0 : ℕ → ℝ))) ∈
      {w : (ExtSimplex l × PointVector) × PointVector |
        w.1.2 = 0 ∧ w.2 = (Pi.single (omitted i) 1, 0)} := ⟨rfl, rfl⟩
  rw [hS] at hw
  obtain ⟨p, hp, he⟩ := hw
  have h := (hfree p hp i).1
  rw [show σ p = (Pi.single (omitted i) 1, 0) from (congrArg Prod.snd he :)] at h
  simp at h

/-- No vector is moved into an omitted coordinate, also where its point stays out. -/
theorem not_isFibrewiseInjectiveImmersion_omitted_vector (omitted : ℕ → ℕ) (l i : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | p.2 = (0, Pi.single 0 1)}
      {w | w.1.2 = (0, Pi.single 0 1) ∧ w.2 = (0, Pi.single (omitted i) 1)} := by
  rintro ⟨σ, hS, -, -, hfree, -⟩
  have hw : ((ExtSimplex.vertex 0, ((0 : ℕ → ℝ), (Pi.single 0 1 : ℕ → ℝ))),
      ((0 : ℕ → ℝ), (Pi.single (omitted i) 1 : ℕ → ℝ))) ∈
      {w : (ExtSimplex l × PointVector) × PointVector |
        w.1.2 = (0, Pi.single 0 1) ∧ w.2 = (0, Pi.single (omitted i) 1)} := ⟨rfl, rfl⟩
  rw [hS] at hw
  obtain ⟨p, hp, he⟩ := hw
  have h := (hfree p hp i).2
  rw [show σ p = (0, Pi.single (omitted i) 1) from (congrArg Prod.snd he :)] at h
  simp at h

/-- On vectors it is linear: the zero vector does not go to another one. -/
theorem not_isFibrewiseInjectiveImmersion_vector (omitted : ℕ → ℕ) (l i : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex l × PointVector | p.2 = 0}
      {w | w.1.2 = 0 ∧ w.2 = (0, Pi.single i 1)} := by
  rintro ⟨σ, hS, -, -, -, hsm⟩
  have hw : ((ExtSimplex.vertex 0, (0 : PointVector)),
      ((0 : ℕ → ℝ), (Pi.single i 1 : ℕ → ℝ))) ∈
      {w : (ExtSimplex l × PointVector) × PointVector |
        w.1.2 = 0 ∧ w.2 = (0, Pi.single i 1)} := ⟨rfl, rfl⟩
  rw [hS] at hw
  obtain ⟨p, hp, he⟩ := hw
  obtain ⟨U, -, hs, r, r', Ψ, -, hr⟩ := hsm p.1
  obtain ⟨e, u, hpe, hσ⟩ := hr p hp hs
  have hu : u = 0 := funext fun j => by
    have h := congrFun (congrArg Prod.snd (hpe.symm.trans hp) :) j.val
    simpa [extendZero] using h
  have h := congrFun (congrArg Prod.snd (hσ.symm.trans (congrArg Prod.snd he :)) :) i
  rw [hu, map_zero] at h
  simp [extendZero] at h

/-- The whole family is moved: the empty graph is none of the origin. -/
theorem not_isFibrewiseInjectiveImmersion_partial (omitted : ℕ → ℕ) (l : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex l × PointVector | p.2 = 0} ∅ := by
  rintro ⟨σ, hS, -⟩
  exact (Set.eq_empty_iff_forall_notMem.1 hS.symm)
    (((ExtSimplex.vertex 0, 0) : ExtSimplex l × PointVector), σ (ExtSimplex.vertex 0, 0))
    ⟨_, rfl, rfl⟩

/-- The points over a parameter are kept apart: two points do not go to one. -/
theorem not_isFibrewiseInjectiveImmersion_merge (omitted : ℕ → ℕ) (l : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex l × PointVector |
        p.2 = 0 ∨ p.2 = (Pi.single 0 1, 0)}
      {w | (w.1.2 = 0 ∨ w.1.2 = (Pi.single 0 1, 0)) ∧ w.2 = 0} := by
  rintro ⟨σ, hS, -, hinj, -, -⟩
  have hval : ∀ p : ExtSimplex l × PointVector, (p.2 = 0 ∨ p.2 = (Pi.single 0 1, 0)) → σ p = 0 := by
    intro p hp
    have hw : (p, σ p) ∈ (fun p => (p, σ p)) '' {p : ExtSimplex l × PointVector |
        p.2 = 0 ∨ p.2 = (Pi.single 0 1, 0)} := ⟨p, hp, rfl⟩
    rw [← hS] at hw
    exact hw.2
  have h := hinj (x₁ := (ExtSimplex.vertex 0, 0)) (Or.inl rfl)
    (x₂ := (ExtSimplex.vertex 0, (Pi.single 0 1, 0))) (Or.inr rfl)
    (Prod.ext rfl ((hval _ (Or.inl rfl)).trans (hval _ (Or.inr rfl)).symm))
  have := congrFun (congrArg (fun x : ExtSimplex l × PointVector => x.2.1) h :) 0
  simp at this

/-- **A curved immersion.** On the line of the first coordinate with all its tangent vectors the map
`t ↦ t + t ^ 3`, an injective immersion, carries the vector `v` at `t` to `(1 + 3 t ^ 2) v`, by the
derivative at `t`. -/
theorem isFibrewiseInjectiveImmersion_curved (omitted : ℕ → ℕ) (ho : ∀ q, omitted q ≠ 0) (l : ℕ) :
    IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | ∃ t v : ℝ, p.2 = (Pi.single 0 t, Pi.single 0 v)}
      {w | ∃ t v : ℝ, w.1.2 = (Pi.single 0 t, Pi.single 0 v) ∧
        w.2 = (Pi.single 0 (t + t ^ 3), Pi.single 0 ((1 + 3 * t ^ 2) * v))} := by
  have hcub : ContDiff ℝ ∞ fun e : Fin 1 → ℝ => (fun _ : Fin 1 => e 0 + e 0 ^ 3) :=
    contDiff_pi' fun _ => (contDiff_apply ℝ ℝ 0).add ((contDiff_apply ℝ ℝ 0).pow 3)
  have he : ∀ t : ℝ, (Pi.single 0 t : ℕ → ℝ) = extendZero 1 fun _ => t := fun t =>
    funext fun i => by rcases i with _ | i <;> simp [extendZero]
  refine ⟨fun p => (Pi.single 0 (p.2.1 0 + p.2.1 0 ^ 3),
      Pi.single 0 ((1 + 3 * p.2.1 0 ^ 2) * p.2.2 0)), ?_, ?_, ?_, ?_,
    fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 1, 1, fun _ e _ => e 0 + e 0 ^ 3,
      isSmoothFamily_of_contDiff _ hcub, ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨t, v, h1, h2⟩
      exact ⟨w.1, ⟨t, v, h1⟩, Prod.ext rfl (by simp [h1, h2])⟩
    · rintro ⟨p, ⟨t, v, ht⟩, rfl⟩
      exact ⟨t, v, ht, by simp [ht]⟩
  · have h0 : Continuous fun p : ExtSimplex l × PointVector => p.2.1 0 := by fun_prop
    have h1 : Continuous fun p : ExtSimplex l × PointVector => p.2.2 0 := by fun_prop
    exact (((continuous_single (A := fun _ : ℕ => ℝ) 0).comp (h0.add (h0.pow 3))).prodMk
      ((continuous_single (A := fun _ : ℕ => ℝ) 0).comp
        ((continuous_const.add (continuous_const.mul (h0.pow 2))).mul h1))).continuousOn
  · rintro p ⟨t, v, ht⟩ q ⟨t', v', ht'⟩ h
    have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
    have h2 := congrFun (congrArg (fun x : ExtSimplex l × PointVector => x.2.1) h :) 0
    have h3 := congrFun (congrArg (fun x : ExtSimplex l × PointVector => x.2.2) h :) 0
    simp [ht, ht'] at h2 h3
    obtain rfl : t = t' := by
      nlinarith [sq_nonneg (t - t'), sq_nonneg (t + t'), sq_nonneg t, sq_nonneg t']
    obtain rfl : v = v' := by
      have hpos : (1 + 3 * t ^ 2 : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos h3
    exact Prod.ext h1 (ht.trans ht'.symm)
  · intro p _ q
    simp [ho q]
  · rintro p ⟨t, v, ht⟩ -
    refine ⟨fun _ => t, fun _ => v, ht.trans (Prod.ext (he t) (he v)), ?_⟩
    have hd : fderiv ℝ (fun e : Fin 1 → ℝ => (fun _ : Fin 1 => e 0 + e 0 ^ 3)) (fun _ => t)
        (fun _ => v) = fun _ => (1 + 3 * t ^ 2) * v := by
      have h : HasFDerivAt (fun e : Fin 1 → ℝ => (fun _ : Fin 1 => e 0 + e 0 ^ 3))
          (ContinuousLinearMap.pi fun _ : Fin 1 => (1 + 3 * t ^ 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
          (fun _ => t) := by
        refine hasFDerivAt_pi.2 fun _ => ?_
        have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 => ℝ) 0 fun _ => t
        refine (h0.add (h0.pow 3)).congr_fderiv ?_
        ext u
        simp
        ring
      rw [h.fderiv]
      ext i
      simp
    simp only [hd, ht]
    exact Prod.ext (by simp [← he]) (by simp [← he])

/-- **A smooth map that is no immersion.**  On the line of the first coordinate with all its
tangent vectors cubing is injective on points and kills the vectors at the origin. -/
theorem not_isFibrewiseInjectiveImmersion_cube (omitted : ℕ → ℕ) (l : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | ∃ t v : ℝ, p.2 = (Pi.single 0 t, Pi.single 0 v)}
      {w | ∃ t v : ℝ, w.1.2 = (Pi.single 0 t, Pi.single 0 v) ∧
        w.2 = (Pi.single 0 (t ^ 3), Pi.single 0 (3 * t ^ 2 * v))} := by
  rintro ⟨σ, hS, -, hinj, -, -⟩
  have hval : ∀ v : ℝ, σ (ExtSimplex.vertex 0, (Pi.single 0 0, Pi.single 0 v)) = 0 := fun v => by
    have hw : (((ExtSimplex.vertex 0 : ExtSimplex l),
        ((Pi.single 0 0 : ℕ → ℝ), (Pi.single 0 v : ℕ → ℝ))), (0 : PointVector)) ∈
        {w : (ExtSimplex l × PointVector) × PointVector |
          ∃ t v : ℝ, w.1.2 = (Pi.single 0 t, Pi.single 0 v) ∧
            w.2 = (Pi.single 0 (t ^ 3), Pi.single 0 (3 * t ^ 2 * v))} :=
      ⟨0, v, rfl, by simp [← Prod.zero_eq_mk]⟩
    rw [hS] at hw
    obtain ⟨p, -, he⟩ := hw
    obtain rfl := (congrArg Prod.fst he :)
    exact (congrArg Prod.snd he :)
  have h := hinj (x₁ := (ExtSimplex.vertex 0, (Pi.single 0 0, Pi.single 0 0))) ⟨0, 0, rfl⟩
    (x₂ := (ExtSimplex.vertex 0, (Pi.single 0 0, Pi.single 0 1))) ⟨0, 1, rfl⟩
    (Prod.ext rfl ((hval 0).trans (hval 1).symm))
  have := congrFun (congrArg (fun x : ExtSimplex l × PointVector => x.2.2) h :) 0
  simp at this

/-- **An immersion that is not smooth.**  On the line of the first coordinate with all its tangent
vectors the map `t ↦ t + t |t|` is an injective immersion of class `C¹`, with derivative
`1 + 2 |t|`, and is not smooth at the origin. -/
theorem not_isFibrewiseInjectiveImmersion_once (omitted : ℕ → ℕ) (l : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | ∃ t v : ℝ, p.2 = (Pi.single 0 t, Pi.single 0 v)}
      {w | ∃ t v : ℝ, w.1.2 = (Pi.single 0 t, Pi.single 0 v) ∧
        w.2 = (Pi.single 0 (t + t * |t|), Pi.single 0 ((1 + 2 * |t|) * v))} := by
  rintro ⟨σ, hS, -, -, -, hsm⟩
  obtain ⟨U, -, hs, r, r', Ψ, hΨ, hr⟩ := hsm (ExtSimplex.vertex 0)
  let f := Ψ (ExtSimplex.vertex 0)
  have key : ∀ t : ℝ, ∃ e u : Fin r → ℝ, extendZero r e = Pi.single 0 t ∧
      extendZero r u = Pi.single 0 1 ∧ extendZero r' (fderiv ℝ f e u) 0 = 1 + 2 * |t| := fun t => by
    have hw : (((ExtSimplex.vertex 0 : ExtSimplex l),
        ((Pi.single 0 t : ℕ → ℝ), (Pi.single 0 1 : ℕ → ℝ))),
        ((Pi.single 0 (t + t * |t|) : ℕ → ℝ), (Pi.single 0 (1 + 2 * |t|) : ℕ → ℝ))) ∈
        {w : (ExtSimplex l × PointVector) × PointVector |
          ∃ t v : ℝ, w.1.2 = (Pi.single 0 t, Pi.single 0 v) ∧
            w.2 = (Pi.single 0 (t + t * |t|), Pi.single 0 ((1 + 2 * |t|) * v))} :=
      ⟨t, 1, rfl, by simp⟩
    rw [hS] at hw
    obtain ⟨p, hp, he⟩ := hw
    obtain rfl := (congrArg Prod.fst he :)
    obtain ⟨e, u, h1, h2⟩ := hr _ hp hs
    refine ⟨e, u, (congrArg Prod.fst h1 :).symm, (congrArg Prod.snd h1 :).symm, ?_⟩
    have := congrFun (congrArg Prod.snd (h2.symm.trans (congrArg Prod.snd he :)) :) 0
    simpa using this
  obtain ⟨e₁, -, h₁, -⟩ := key 1
  obtain ⟨-, u, -, hu, -⟩ := key 0
  have hd : ∀ t : ℝ, extendZero r' (fderiv ℝ f (t • e₁) u) 0 = 1 + 2 * |t| := fun t => by
    obtain ⟨e, u', h1, h2, h3⟩ := key t
    obtain rfl := extendZero_injective r (h2.trans hu.symm)
    have : e = t • e₁ := funext fun i => by
      have h4 := congrFun h1 i
      have h5 := congrFun h₁ i
      simp only [extendZero, i.isLt, dif_pos, Fin.eta] at h4 h5
      rw [h4, Pi.smul_apply, h5]
      by_cases hi : (i : ℕ) = 0 <;> simp [hi]
    rw [← this, h3]
  have hr' : 0 < r' := by
    by_contra h
    have := hd 0
    simp [extendZero, h] at this
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (t • e₁) u ⟨0, hr'⟩) 0 := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (hΨ.1 _ hs).fderiv_right (by simp)
    have h2 : Differentiable ℝ fun t : ℝ => fderiv ℝ f (t • e₁) :=
      (h1.differentiable (by simp)).comp (differentiable_id.smul_const e₁)
    exact (differentiableAt_pi.1 ((h2 0).clm_apply (differentiableAt_const u))) ⟨0, hr'⟩
  refine not_differentiableAt_abs_zero ?_
  have habs : (fun t : ℝ => |t|) = fun t => (fderiv ℝ f (t • e₁) u ⟨0, hr'⟩ - 1) / 2 :=
    funext fun t => by
      have := hd t
      simp only [extendZero, hr', dif_pos] at this
      rw [this]
      ring
  show DifferentiableAt ℝ (fun t : ℝ => |t|) 0
  rw [habs]
  exact (hdiff.sub_const 1).div_const 2

/-- **Linear families.**  Injective linear maps of `ℝ^r` that depend continuously on the parameter
immerse every family of manifolds in `ℝ^r`. -/
theorem isFibrewiseInjectiveImmersion_linear (omitted : ℕ → ℕ) {l r r' : ℕ}
    {A : ExtSimplex l → (Fin r → ℝ) →L[ℝ] Fin r' → ℝ} (hA : Continuous A)
    (hinj : ∀ s, Function.Injective (A s))
    (hfree : ∀ s e q, extendZero r' (A s e) (omitted q) = 0)
    {D : Set (ExtSimplex l × PointVector)}
    (hD : ∀ p ∈ D, ∃ e u : Fin r → ℝ, p.2 = (extendZero r e, extendZero r u)) :
    IsFibrewiseInjectiveImmersion omitted D
      {w | w.1 ∈ D ∧ ∃ e u : Fin r → ℝ, w.1.2 = (extendZero r e, extendZero r u) ∧
        w.2 = (extendZero r' (A w.1.1 e), extendZero r' (A w.1.1 u))} := by
  let P : (ℕ → ℝ) → Fin r → ℝ := fun x i => x i
  have hP : ∀ e, P (extendZero r e) = e := fun e => funext fun i => by simp [P, extendZero]
  have hPc : Continuous P := continuous_pi fun i => continuous_apply _
  have hE : Continuous (extendZero r') := continuous_pi fun i => by
    by_cases hi : i < r' <;> simp only [extendZero, hi, dif_pos, dif_neg, not_false_iff]
    · exact continuous_apply _
    · exact continuous_const
  refine ⟨fun p => (extendZero r' (A p.1 (P p.2.1)), extendZero r' (A p.1 (P p.2.2))),
    ?_, ?_, ?_, ?_, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, r', fun s e => A s (id e),
      isSmoothFamily_comp hA contDiff_id, ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨hw, e, u, h1, h2⟩
      exact ⟨w.1, hw, Prod.ext rfl (by simp only [h1, h2, hP])⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, u, h⟩ := hD _ hp
      exact ⟨hp, e, u, h, by simp only [h, hP]⟩
  · exact Continuous.continuousOn ((hE.comp ((hA.comp continuous_fst).clm_apply
      (hPc.comp (continuous_fst.comp continuous_snd)))).prodMk (hE.comp
        ((hA.comp continuous_fst).clm_apply (hPc.comp (continuous_snd.comp continuous_snd)))))
  · rintro ⟨s, p⟩ hp ⟨s', q⟩ hq hpq
    obtain ⟨e, u, h⟩ := hD _ hp
    obtain ⟨e', u', h'⟩ := hD _ hq
    obtain rfl : s = s' := congrArg Prod.fst hpq
    have h2 := extendZero_injective r' (congrArg (fun x => x.2.1) hpq)
    have h3 := extendZero_injective r' (congrArg (fun x => x.2.2) hpq)
    dsimp only at h h'
    simp only [h, h', hP] at h2 h3
    obtain rfl := hinj s h2
    obtain rfl := hinj s h3
    exact Prod.ext rfl (h.trans h'.symm)
  · intro p hp q
    exact ⟨hfree _ _ q, hfree _ _ q⟩
  · rintro p hp -
    obtain ⟨e, u, h⟩ := hD _ hp
    refine ⟨e, u, h, ?_⟩
    simp only [h, hP, id_eq]
    exact Prod.ext rfl (congrArg (fun B : (Fin r → ℝ) →L[ℝ] Fin r' → ℝ => extendZero r' (B u))
      (A p.1).fderiv.symm)

/-- **A closed manifold in motion.**  The unit circle with all its tangent vectors, turned by an
angle that depends continuously on the parameter, is immersed fibrewise in the plane. -/
theorem isFibrewiseInjectiveImmersion_circle {l : ℕ} (θ : C(ExtSimplex l, ℝ)) :
    IsFibrewiseInjectiveImmersion (fun q => 2 + q)
      {p : ExtSimplex l × PointVector | ∃ a t, p.2 = (extendZero 2 ![Real.cos a, Real.sin a],
        extendZero 2 ![-(t * Real.sin a), t * Real.cos a])}
      {w | ∃ a t, w.1.2 = (extendZero 2 ![Real.cos a, Real.sin a],
          extendZero 2 ![-(t * Real.sin a), t * Real.cos a]) ∧
        w.2 = (extendZero 2 ![Real.cos (a + θ w.1.1), Real.sin (a + θ w.1.1)],
          extendZero 2 ![-(t * Real.sin (a + θ w.1.1)), t * Real.cos (a + θ w.1.1)])} := by
  let A : ExtSimplex l → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := fun s => ContinuousLinearMap.pi
    ![Real.cos (θ s) • ContinuousLinearMap.proj 0 - Real.sin (θ s) • ContinuousLinearMap.proj 1,
      Real.sin (θ s) • ContinuousLinearMap.proj 0 + Real.cos (θ s) • ContinuousLinearMap.proj 1]
  have hA : ∀ s e, A s e = ![Real.cos (θ s) * e 0 - Real.sin (θ s) * e 1,
      Real.sin (θ s) * e 0 + Real.cos (θ s) * e 1] := fun s e => by
    ext i
    fin_cases i <;> simp [A]
  have hp : ∀ s a, A s ![Real.cos a, Real.sin a] = ![Real.cos (a + θ s), Real.sin (a + θ s)] :=
    fun s a => by
      rw [hA, Real.cos_add, Real.sin_add]
      ext i
      fin_cases i <;> simp <;> ring
  have ht : ∀ s a t, A s ![-(t * Real.sin a), t * Real.cos a] =
      ![-(t * Real.sin (a + θ s)), t * Real.cos (a + θ s)] := fun s a t => by
    rw [hA, Real.cos_add, Real.sin_add]
    ext i
    fin_cases i <;> simp <;> ring
  have h := isFibrewiseInjectiveImmersion_linear (fun q => 2 + q) (A := A)
    (D := {p : ExtSimplex l × PointVector | ∃ a t, p.2 = (extendZero 2 ![Real.cos a, Real.sin a],
      extendZero 2 ![-(t * Real.sin a), t * Real.cos a])})
    (continuous_clm_apply.2 fun e => ?_) (fun s e e' h => ?_) (fun s e q => dif_neg (by omega))
    (fun p ⟨a, t, h⟩ => ⟨_, _, h⟩)
  · refine (congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)).mp h
    · rintro ⟨⟨a, t, h⟩, e, u, h1, h2⟩
      have he := extendZero_injective 2 (congrArg Prod.fst (h1.symm.trans h) :)
      have hu := extendZero_injective 2 (congrArg Prod.snd (h1.symm.trans h) :)
      exact ⟨a, t, h, h2.trans (by rw [he, hu, hp, ht])⟩
    · rintro ⟨a, t, h, h2⟩
      exact ⟨⟨a, t, h⟩, _, _, h, h2.trans (by rw [hp, ht])⟩
  · simp only [hA]
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · rw [hA, hA] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    have hcs := Real.cos_sq_add_sin_sq (θ s)
    ext i
    fin_cases i
    · show e 0 = e' 0
      linear_combination Real.cos (θ s) * h0 + Real.sin (θ s) * h1 - (e 0 - e' 0) * hcs
    · show e 1 = e' 1
      linear_combination -Real.sin (θ s) * h0 + Real.cos (θ s) * h1 - (e 1 - e' 1) * hcs

/-- **An immersion that is not injective.**  The double covering of the unit circle with all its
tangent vectors by itself takes opposite points to one. -/
theorem not_isFibrewiseInjectiveImmersion_double (omitted : ℕ → ℕ) (l : ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | ∃ a t, p.2 = (extendZero 2 ![Real.cos a, Real.sin a],
        extendZero 2 ![-(t * Real.sin a), t * Real.cos a])}
      {w | ∃ a t, w.1.2 = (extendZero 2 ![Real.cos a, Real.sin a],
          extendZero 2 ![-(t * Real.sin a), t * Real.cos a]) ∧
        w.2 = (extendZero 2 ![Real.cos (2 * a), Real.sin (2 * a)],
          extendZero 2 ![-(2 * t * Real.sin (2 * a)), 2 * t * Real.cos (2 * a)])} := by
  rintro ⟨σ, hS, -, hinj, -, -⟩
  have hval : ∀ a : ℝ, σ (ExtSimplex.vertex 0, (extendZero 2 ![Real.cos a, Real.sin a],
      extendZero 2 ![-(0 * Real.sin a), 0 * Real.cos a])) =
      (extendZero 2 ![Real.cos (2 * a), Real.sin (2 * a)],
        extendZero 2 ![-(2 * 0 * Real.sin (2 * a)), 2 * 0 * Real.cos (2 * a)]) := fun a => by
    have hw : (((ExtSimplex.vertex 0 : ExtSimplex l), (extendZero 2 ![Real.cos a, Real.sin a],
          extendZero 2 ![-(0 * Real.sin a), 0 * Real.cos a])),
        (extendZero 2 ![Real.cos (2 * a), Real.sin (2 * a)],
          extendZero 2 ![-(2 * 0 * Real.sin (2 * a)), 2 * 0 * Real.cos (2 * a)])) ∈
        {w : (ExtSimplex l × PointVector) × PointVector |
          ∃ a t, w.1.2 = (extendZero 2 ![Real.cos a, Real.sin a],
              extendZero 2 ![-(t * Real.sin a), t * Real.cos a]) ∧
            w.2 = (extendZero 2 ![Real.cos (2 * a), Real.sin (2 * a)],
              extendZero 2 ![-(2 * t * Real.sin (2 * a)), 2 * t * Real.cos (2 * a)])} :=
      ⟨a, 0, rfl, rfl⟩
    rw [hS] at hw
    obtain ⟨p, -, he⟩ := hw
    obtain rfl := (congrArg Prod.fst he :)
    exact (congrArg Prod.snd he :)
  have e : ∀ a b : ℝ, Real.cos (2 * a) = Real.cos (2 * b) → Real.sin (2 * a) = Real.sin (2 * b) →
      ((extendZero 2 ![Real.cos (2 * a), Real.sin (2 * a)],
        extendZero 2 ![-(2 * 0 * Real.sin (2 * a)), 2 * 0 * Real.cos (2 * a)]) : PointVector) =
      (extendZero 2 ![Real.cos (2 * b), Real.sin (2 * b)],
        extendZero 2 ![-(2 * 0 * Real.sin (2 * b)), 2 * 0 * Real.cos (2 * b)]) :=
    fun a b h1 h2 => by rw [h1, h2]
  have h := hinj
    (x₁ := (ExtSimplex.vertex 0, (extendZero 2 ![Real.cos 0, Real.sin 0],
      extendZero 2 ![-(0 * Real.sin 0), 0 * Real.cos 0]))) ⟨0, 0, rfl⟩
    (x₂ := (ExtSimplex.vertex 0, (extendZero 2 ![Real.cos Real.pi, Real.sin Real.pi],
      extendZero 2 ![-(0 * Real.sin Real.pi), 0 * Real.cos Real.pi])))
    ⟨Real.pi, 0, rfl⟩ (Prod.ext rfl ((hval 0).trans
    ((e 0 Real.pi (by simp) (by simp)).trans (hval Real.pi).symm)))
  have := congrFun (congrArg (fun x : ExtSimplex l × PointVector => x.2.1) h :) 0
  simp [extendZero] at this
  norm_num at this

/-- **No jumps.**  The image must depend continuously on the parameter: a point that jumps when a
coordinate of the parameter becomes positive is not immersed fibrewise. -/
theorem not_isFibrewiseInjectiveImmersion_jump (omitted : ℕ → ℕ) :
    ¬ IsFibrewiseInjectiveImmersion omitted {p : ExtSimplex 1 × PointVector | p.2 = 0}
      {w | w.1.2 = 0 ∧ w.2 = (Pi.single 0 (if w.1.1.1 0 ≤ 0 then 0 else 1), 0)} := by
  rintro ⟨σ, hS, hc, -⟩
  let γ : ℝ → ExtSimplex 1 := fun t => ⟨![t, 1 - t], by simp⟩
  have hγ : Continuous γ := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop) _
  have hval : ∀ t, (σ (γ t, 0)).1 0 = if t ≤ 0 then 0 else 1 := fun t => by
    have hw : ((γ t, (0 : PointVector)),
        ((Pi.single 0 (if t ≤ 0 then 0 else 1) : ℕ → ℝ), (0 : ℕ → ℝ))) ∈
        {w : (ExtSimplex 1 × PointVector) × PointVector | w.1.2 = 0 ∧
          w.2 = (Pi.single 0 (if w.1.1.1 0 ≤ 0 then 0 else 1), 0)} := ⟨rfl, rfl⟩
    rw [hS] at hw
    obtain ⟨p, -, he⟩ := hw
    obtain rfl := (congrArg Prod.fst he :)
    rw [show σ (γ t, 0) = _ from (congrArg Prod.snd he :)]
    simp
  have hcont : Continuous fun t => (σ (γ t, 0)).1 0 := (continuous_apply 0).comp
    (continuous_fst.comp (hc.comp_continuous (hγ.prodMk continuous_const) fun _ => rfl))
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont 0 (1 / 2) (by norm_num)
  have := h (δ / 2) (by simp [abs_of_pos hδ]; linarith)
  rw [hval, hval, if_neg (by linarith), if_pos le_rfl] at this
  norm_num at this

/-- `ℝ^r`, with all its tangent vectors and left where it is, is a fibrewise injective immersion
in the sequences that vanish from the index `r` on. -/
theorem isFibrewiseInjectiveImmersion_inclusion (r l : ℕ) :
    IsFibrewiseInjectiveImmersion (fun q => r + q)
      {p : ExtSimplex l × PointVector | ∃ e u : Fin r → ℝ, p.2 = (extendZero r e, extendZero r u)}
      {w | w.2 = w.1.2 ∧ ∃ e u : Fin r → ℝ, w.1.2 = (extendZero r e, extendZero r u)} := by
  refine ⟨Prod.snd, ?_, continuous_snd.continuousOn,
    fun p _ q _ h => Prod.ext (congrArg Prod.fst h :) (congrArg Prod.snd h :), ?_,
    fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, r,
      fun _ e => ContinuousLinearMap.id ℝ (Fin r → ℝ) e + 0,
      isSmoothFamily_add _ continuousOn_const, ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨h, he⟩
      exact ⟨w.1, he, Prod.ext rfl h.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨rfl, hp⟩
  · rintro p ⟨e, u, he⟩ q
    rw [he]
    exact ⟨dif_neg (by simp), dif_neg (by simp)⟩
  · rintro p ⟨e, u, he⟩ -
    exact ⟨e, u, he, by simp [he]⟩

/-- Projecting the line to a point is no fibrewise injective immersion. -/
theorem not_isFibrewiseInjectiveImmersion_collapse (omitted : ℕ → ℕ) (l : ℕ)
    (S : Set ((ExtSimplex l × PointVector) × PointVector))
    (hS : ∀ w ∈ S, w.2 = 0) :
    ¬ IsFibrewiseInjectiveImmersion omitted
      {p : ExtSimplex l × PointVector | ∃ t : ℝ, p.2 = (extendZero 1 fun _ => t, 0)} S := by
  rintro ⟨σ, rfl, -, hinj, -⟩
  have hm : ∀ t : ℝ, ((ExtSimplex.vertex 0, (extendZero 1 fun _ => t, (0 : ℕ → ℝ))) :
      ExtSimplex l × PointVector) ∈
        {p : ExtSimplex l × PointVector | ∃ t : ℝ, p.2 = (extendZero 1 fun _ => t, 0)} :=
    fun t => ⟨t, rfl⟩
  have h := hinj (hm 0) (hm 1)
    (Prod.ext rfl ((hS _ ⟨_, hm 0, rfl⟩).trans (hS _ ⟨_, hm 1, rfl⟩).symm))
  have := congrFun (congrArg (fun p => p.2.1) h) 0
  simp [extendZero] at this

/-- A fibrewise injective immersion is an immersion over every parameter: a nonzero vector at a
point with a zero vector goes to a nonzero vector. -/
theorem ne_zero_of_isFibrewiseInjectiveImmersion {omitted : ℕ → ℕ} {l : ℕ}
    {D : Set (ExtSimplex l × PointVector)} {S : Set ((ExtSimplex l × PointVector) × PointVector)}
    (h : IsFibrewiseInjectiveImmersion omitted D S) {s : ExtSimplex l} {x u : ℕ → ℝ}
    {y w : PointVector}
    (h0 : ((s, (x, 0)), y) ∈ S) (hu : ((s, (x, u)), w) ∈ S) (hne : u ≠ 0) :
    y.2 = 0 ∧ w.1 = y.1 ∧ w.2 ≠ 0 := by
  obtain ⟨σ, rfl, -, hinj, -, hsm⟩ := h
  obtain ⟨_, hp, he⟩ := h0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨_, hq, he⟩ := hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨U, -, hs, r, r', Ψ, -, hr⟩ := hsm s
  obtain ⟨e, v, h1, h2⟩ := hr _ hp hs
  obtain ⟨e', v', h1', h2'⟩ := hr _ hq hs
  have hv : v = 0 := extendZero_injective r ((congrArg Prod.snd h1).symm.trans
    (funext fun i => by simp [extendZero]))
  have hee : e' = e := extendZero_injective r
    ((congrArg Prod.fst h1').symm.trans (congrArg Prod.fst h1))
  subst hv hee
  have hz : (σ (s, (x, 0))).2 = 0 := by
    rw [h2, map_zero]; funext i; simp [extendZero]
  have hw : (σ (s, (x, u))).1 = (σ (s, (x, 0))).1 := by rw [h2, h2']
  refine ⟨hz, hw, fun h => hne ?_⟩
  exact congrArg (fun p => p.2.2) (hinj hq hp (Prod.ext rfl (Prod.ext hw (h.trans hz.symm))))

/-- A fibrewise injective immersion is injective on the points of every fibre: two points with
zero vectors and the same image point are equal. -/
theorem eq_of_isFibrewiseInjectiveImmersion {omitted : ℕ → ℕ} {l : ℕ}
    {D : Set (ExtSimplex l × PointVector)} {S : Set ((ExtSimplex l × PointVector) × PointVector)}
    (h : IsFibrewiseInjectiveImmersion omitted D S) {s : ExtSimplex l} {x x' : ℕ → ℝ}
    {y y' : PointVector}
    (hx : ((s, (x, 0)), y) ∈ S) (hx' : ((s, (x', 0)), y') ∈ S) (he : y.1 = y'.1) :
    x = x' := by
  obtain ⟨σ, rfl, -, hinj, -, hsm⟩ := h
  obtain ⟨_, hp, he₁⟩ := hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₁
  obtain ⟨_, hq, he₂⟩ := hx'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₂
  obtain ⟨U, -, hs, r, r', Ψ, -, hr⟩ := hsm s
  obtain ⟨e, v, h1, h2⟩ := hr _ hp hs
  obtain ⟨e', v', h1', h2'⟩ := hr _ hq hs
  have hv : ∀ {w : Fin r → ℝ}, (0 : ℕ → ℝ) = extendZero r w → w = 0 := fun hw =>
    extendZero_injective r (hw.symm.trans (funext fun i => by simp [extendZero]))
  obtain rfl := hv (congrArg Prod.snd h1)
  obtain rfl := hv (congrArg Prod.snd h1')
  have hz : (σ (s, (x, 0))).2 = (σ (s, (x', 0))).2 := by
    rw [h2, h2', map_zero, map_zero]
  exact congrArg (fun p => p.2.1) (hinj hp hq (Prod.ext rfl (Prod.ext he hz)))

/-- A move of the points of a fibre leaves the slots of a multiplied bordism free. -/
theorem not_isSmoothingMap_slot (k l : ℕ) :
    ¬ IsSmoothingMap k {p : ExtSimplex l × PointVector | p.2 = 0}
      {w | w.1.2 = 0 ∧ w.2 = (Pi.single (bodySlot k 0) 1, 0)} :=
  not_isFibrewiseInjectiveImmersion_omitted (bodySlot k) l 0

/-! ### Smoothed frames -/

section SmoothFrames

variable (X : StructuredSingularityDatum n (k + 1)) (L : SimplexCategoryᵒᵖ)
  (p : X.smoothFrames.obj L)

/-- A simplex of the space of frames is a continuous family of pairs of a point and a frame there
over the extended simplex; its faces are restrictions, and `g` sends a frame `b` at a point to the
frame `j ↦ ∑ i, g j i • b i` at the same point. -/
theorem singularFrames_apply {L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L) (a : X.singularFrames.obj L) :
    X.singularFrames.obj L = C(ExtSimplex L.unop.len, X.TopFrame) ∧
      (∀ s, (show C(_, X.TopFrame) from X.singularFrames.map θ a) s =
        (show C(_, X.TopFrame) from a) (ExtSimplex.map θ.unop.toOrderHom s)) ∧
      ∀ s, (show C(_, X.TopFrame) from (ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (X := X.singularFrames)).app L (g, a)) s =
        (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g) s •
          (show C(_, X.TopFrame) from a) s :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Restriction to a face restricts the frames and the moves. -/
theorem smoothFrames_map {L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (s : ExtSimplex L'.unop.len)
    (j : Fin (k + 1)) (e q : PointVector) :
    (X.smoothFrames.map θ p).1.1 s = p.1.1 (ExtSimplex.map θ.unop.toOrderHom s) ∧
      (((s, e), q) ∈ (X.smoothFrames.map θ p).1.2 j ↔
        ((ExtSimplex.map θ.unop.toOrderHom s, e), q) ∈ p.1.2 j) :=
  ⟨rfl, Iff.rfl⟩

/-- A move is defined exactly at the points and vectors of the links at the base points of the
frames, and has one value there. -/
theorem smoothFrames_domain (j : Fin (k + 1)) (s : ExtSimplex L.unop.len) (e : PointVector) :
    ((∃ q, ((s, e), q) ∈ p.1.2 j) ↔
        ((p.1.1 s).proj, e) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) ∧
      ∀ q q', ((s, e), q) ∈ p.1.2 j → ((s, e), q') ∈ p.1.2 j → q = q' := by
  obtain ⟨σ, hS, -⟩ := p.2.1 j
  rw [hS]
  refine ⟨⟨?_, fun h => ⟨σ (s, e), (s, e), h, rfl⟩⟩, ?_⟩
  · rintro ⟨q, w, hw, he⟩
    obtain rfl : w = (s, e) := (congrArg Prod.fst he :)
    exact hw
  · rintro q q' ⟨w, -, he⟩ ⟨w', -, he'⟩
    obtain rfl : w = (s, e) := (congrArg Prod.fst he :)
    obtain rfl : w' = (s, e) := (congrArg Prod.fst he' :)
    exact (congrArg Prod.snd he :).symm.trans (congrArg Prod.snd he' :)

/-- The moved fibres avoid the slots of a multiplied bordism and do not meet each other inside a
stratum. -/
theorem smoothFrames_free (j : Fin (k + 1)) (s : ExtSimplex L.unop.len) (e e' q : PointVector)
    (he : ((s, e), q) ∈ p.1.2 j) :
    (∀ i, q.1 (bodySlot k i) = 0 ∧ q.2 (bodySlot k i) = 0) ∧
      (((s, e'), q) ∈ p.1.2 j → e = e') := by
  obtain ⟨σ, hS, -, hinj, hfree, -⟩ := p.2.1 j
  rw [hS] at he ⊢
  obtain ⟨w, hw, hwe⟩ := he
  obtain rfl : w = (s, e) := (congrArg Prod.fst hwe :)
  have hq : σ (s, e) = q := (congrArg Prod.snd hwe :)
  refine ⟨fun i => hq ▸ hfree _ hw i, ?_⟩
  rintro ⟨w', hw', hwe'⟩
  obtain rfl : w' = (s, e') := (congrArg Prod.fst hwe' :)
  exact congrArg Prod.snd (hinj hw hw' (Prod.ext rfl (hq.trans (congrArg Prod.snd hwe' :).symm)))

/-- The moved fibres, read through the frames, are a simplex of closed bordisms of the shorter
datum. -/
theorem smoothFrames_isTuple :
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (StructuredSingularityDatum.linkIntervalsOver n k L.unop.len)
      (X.viewedFibre p).1.2.1 (X.viewedFibre p).1.2.2 :=
  (X.viewedFibre p).2

/-- The moved fibres lie at the times `1/2` of the looped directions, and so do the
identifications of their walls, without components there. -/
theorem smoothed_half (j : Fin (k + 1)) :
    (∀ z ∈ X.smoothedCylinder p.1.1 p.1.2 j, ∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2) ∧
      ∀ (i : Fin k) (j' : Fin ((i : ℕ) + 1)), ∀ w ∈ X.smoothedWalls p.1.1 p.1.2 i j',
        ∀ d : Fin n, (d : ℕ) < k → w.1.1.1.2.1 d = 1 / 2 ∧ w.1.1.2.2 d = 0 :=
  ⟨fun _ hz => hz.2.1, fun _ _ _ hw => hw.2.1⟩

/-- The group rotates the frames and keeps the moves. -/
theorem smul_apply
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L) :
    (((ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (X := X.smoothFrames)).app L (g, p) :
        X.smoothFrames.obj L)).1.2 = p.1.2 ∧
      ∀ s, (((ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (X := X.smoothFrames)).app L (g, p) :
        X.smoothFrames.obj L)).1.1 s =
        (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g) s •
          p.1.1 s :=
  ⟨rfl, fun _ => rfl⟩

/-- The action is free. -/
theorem smul_eq_self
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (h : ((ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (X := X.smoothFrames)).app L (g, p) :
        X.smoothFrames.obj L) = p) :
    (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g) =
      ContinuousMap.const _ 1 := by
  refine ContinuousMap.ext fun s => ?_
  have hs : (show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g) s •
      p.1.1 s = p.1.1 s :=
    congrArg (fun q : X.smoothFrames.obj L => q.1.1 s) h
  exact inv_injective (OrthonormalFrameB.rotate_left_injective (p.1.1 s)
    (hs.trans ((one_smul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (p.1.1 s)).symm.trans
      (by rw [ContinuousMap.const_apply]; rfl))))

end SmoothFrames

/-- Forgetting the smoothing of the standard frame of a line gives a frame with positive vector. -/
theorem exists_forgetSmoothing_standard :
    ∃ p : (emptyDatum 1).smoothFrames _⦋0⦌,
      (p.1.1 (ExtSimplex.vertex 0)).basis ⟨0, Nat.one_pos⟩ =
        EuclideanSpace.single ⟨0, Nat.one_pos⟩ 1 ∧
        ((show C(ExtSimplex 0, (emptyDatum 1).TopFrame) from
          (emptyDatum 1).forgetSmoothing.app (op ⦋0⦌) p) (ExtSimplex.vertex 0)).basis
            ⟨0, Nat.one_pos⟩ =
            EuclideanSpace.single ⟨0, Nat.one_pos⟩ 1 :=
  ⟨⟨(ContinuousMap.const _ (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ)),
      fun _ => ∅), (isSmoothing_emptyDatum_iff 1 0 _ _).2 rfl⟩,
    EuclideanSpace.basisFun_apply _ ℝ _, EuclideanSpace.basisFun_apply _ ℝ _⟩

/-- The frames of a line bundle over a point are two: frames over one base point are told apart, so
the space of frames is not the base. -/
theorem exists_singularFrames_ne :
    ∃ (X : StructuredSingularityDatum 2 1) (a b : X.singularFrames.obj (op ⦋0⦌)),
      Subsingleton (X.bundle (Fin.last 1)).Base ∧ a ≠ b := by
  let a : (emptyDatum 1).TopFrame :=
    OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ)
  let g : Matrix.orthogonalGroup (Fin (1 + 1 - (0 + 1))) ℝ :=
    ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  refine ⟨emptyDatum 1, ContinuousMap.const (ExtSimplex 0) (g • a),
    ContinuousMap.const (ExtSimplex 0) a, inferInstanceAs (Subsingleton PUnit), fun h => ?_⟩
  have h0 : g • a = a :=
    congrArg (fun f : C(ExtSimplex 0, (emptyDatum 1).TopFrame) => f (ExtSimplex.vertex 0)) h
  have h1 := inv_injective (OrthonormalFrameB.rotate_left_injective a
    (h0.trans (one_smul (Matrix.orthogonalGroup (Fin (1 + 1 - (0 + 1))) ℝ) a).symm))
  have h2 := congrArg (fun g : Matrix.orthogonalGroup (Fin (1 + 1 - (0 + 1))) ℝ => g.1 0 0) h1
  norm_num [g] at h2

/-- **The space of frames.** The vertices of the space of frames are exactly the frames, pairs of a
point and an orthonormal basis of the fibre there, and the orthogonal group acts freely and
transitively on those over one point. -/
theorem singularFrames_torsor {n k : ℕ} (X : StructuredSingularityDatum n (k + 1)) :
    Function.Bijective (fun (a : X.singularFrames.obj (op ⦋0⦌)) =>
      (show C(ExtSimplex 0, X.TopFrame) from a) (ExtSimplex.vertex 0)) ∧
      ∀ a b : X.TopFrame, a.proj = b.proj →
        ∃! g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ, g • a = b := by
  refine ⟨⟨fun a b h => ContinuousMap.ext fun t => ?_, fun a => ⟨ContinuousMap.const _ a, rfl⟩⟩,
    fun a b hp => ?_⟩
  · rw [show (t : ExtSimplex 0) = ExtSimplex.vertex 0 from
      Subsingleton.elim (α := ExtSimplex 0) _ _]
    exact h
  · obtain ⟨x, e⟩ := a
    obtain ⟨y, e'⟩ := b
    obtain rfl : x = y := hp
    refine ⟨frameMatrix e e', congrArg (OrthonormalFrameB.mk x) (rotateBasis_frameMatrix e e'),
      fun g hg => OrthonormalFrameB.smul_left_injective _ (hg.trans
        (congrArg (OrthonormalFrameB.mk x) (rotateBasis_frameMatrix e e')).symm)⟩

/-! ### One simplex suffices -/

section OneSimplex

variable (X : StructuredSingularityDatum n (k + 1)) (β : C(ExtSimplex l, X.TopFrame))
  (S : SmoothingGraph k l)

/-- Asking for a simplex along every map and through every rotation adds nothing to asking for it
along the frames themselves. -/
theorem isSmoothing_iff_all :
    X.IsSmoothing β S ↔ (∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j)) ∧
      ∀ (l' : ℕ) (f : Fin (l' + 1) → Fin (l + 1))
        (γ : C(ExtSimplex l', Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)),
        X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
          (StructuredSingularityDatum.linkIntervalsOver n k l')
          (fun j _ => X.smoothedCylinder (fun s => γ s • β (ExtSimplex.map f s)) (S.spatial f) j)
          fun i j _ =>
            X.smoothedWalls (fun s => γ s • β (ExtSimplex.map f s)) (S.spatial f) i j := by
  refine ⟨fun h => ⟨h.1, fun _ f γ => StructuredSingularityDatum.IsSmoothing.isTuple X h f γ⟩,
    fun h => ⟨h.1, ?_⟩⟩
  simpa [ExtSimplex.map_id, SmoothingGraph.spatial_id] using h.2 l id (ContinuousMap.const _ 1)

end OneSimplex

/-! ### Families of fibres -/

/-- The moved fibres follow the frames parameter by parameter: those of a family composed with a
map of extended simplices are the preimages of those of the family, walls included. -/
theorem smoothed_map {l' : ℕ} (X : StructuredSingularityDatum n (k + 1))
    (α : ExtSimplex l → X.TopFrame) (S : SmoothingGraph k l)
    (f : Fin (l' + 1) → Fin (l + 1)) (j : Fin (k + 1)) :
    X.smoothedCylinder (fun s => α (ExtSimplex.map f s)) (S.spatial f) j =
        GraphInf.map f ⁻¹' X.smoothedCylinder α S j ∧
      ∀ (i : Fin k) (j' : Fin ((i : ℕ) + 1)),
        X.smoothedWalls (fun s => α (ExtSimplex.map f s)) (S.spatial f) i j' =
          WallGraph.map f ⁻¹' X.smoothedWalls α S i j' := by
  have hI : boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l') =
      {q | (q.1, ExtSimplex.map f q.2) ∈
        boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)} := by
    ext q
    simp only [boxFamily, StructuredSingularityDatum.linkIntervalsOver, IntSimplex.spatial,
      Set.mem_ofPred_eq, ← ExtSimplex.map_comp]
    rfl
  exact ⟨Set.ext fun z => and_congr (Set.ext_iff.1 hI _) Iff.rfl,
    fun i j' => Set.ext fun w => and_congr (Set.ext_iff.1 hI _) Iff.rfl⟩

/-! ### The fibre itself -/

section Fibre

variable (X : StructuredSingularityDatum n (k + 1)) (α : X.TopFrame)

/-- The graphs that leave the vectors of the fibre at the base point of a frame where they are. -/
def stillGraph : SmoothingGraph k 0 :=
  fun j => {w | (α.proj, w.1.2) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ∧ w.2 = w.1.2}

/-- Left where it is, the fibre read through a frame is the link of the datum read through it. -/
theorem smoothedCylinder_stillGraph (j : Fin (k + 1)) :
    X.smoothedCylinder (fun _ => α) (stillGraph X α) j =
      X.toStructuredShape.frameCylinder (Fin.last k) α j := by
  have hI : StructuredSingularityDatum.linkIntervalsOver n k 0 = linkIntervals n k := by
    funext d
    show (linkIntervals n k d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _
  ext z
  constructor
  · rintro ⟨hb, hh, e, ⟨-, he⟩, b, v, hv, hl⟩
    refine ⟨hI ▸ hb, hh, b, v, hv, ?_⟩
    dsimp only at he
    rw [he]
    exact hl
  · rintro ⟨hb, hh, b, v, hv, hl⟩
    exact ⟨hI.symm ▸ hb, hh, _, ⟨⟨_, hl, rfl⟩, rfl⟩, b, v, hv, hl⟩

/-- Left where they are, the identifications of the walls inside the fibre at the vectors of the
fibre are those of the datum read through the frame. -/
theorem smoothedWalls_stillGraph (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.smoothedWalls (fun _ => α) (stillGraph X α) i j ⊆
      X.toStructuredShape.frameWalls (Fin.last k) α i j := by
  have hI : StructuredSingularityDatum.linkIntervalsOver n k 0 = linkIntervals n k := by
    funext d
    show (linkIntervals n k d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _
  rintro w ⟨hb, hh, eS, e, ⟨-, hS⟩, hW, ⟨-, he⟩⟩
  refine ⟨hI ▸ hb, hh, ?_⟩
  dsimp only at hS he
  rw [hS, he]
  exact hW

end Fibre

/-! ### Empty links -/

/-- Over empty links the empty move is a smoothing of every family of frames and no other is. -/
theorem emptyDatum_smoothing (n l : ℕ) (β : C(ExtSimplex l, (emptyDatum n).TopFrame))
    (S : SmoothingGraph 0 l) : (emptyDatum n).IsSmoothing β S ↔ S = fun _ => ∅ :=
  isSmoothing_emptyDatum_iff n l β S

/-! ### A point -/

section Point

/-- The frame of the bundle of rank `0` under the point. -/
noncomputable def pointFrame : pointDatum.TopFrame :=
  OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ)

/-- Every frame under the point is this one. -/
theorem eq_pointFrame (g : Matrix.orthogonalGroup (Fin (1 - (0 + 1))) ℝ) :
    g • pointFrame = pointFrame := by
  rw [show g = 1 from Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega)), one_smul]

/-- The point left at the origin. -/
def restGraph : SmoothingGraph 0 0 := fun _ => {w | w.1.2 = 0 ∧ w.2 = 0}

/-- **A nonempty fibre.** The point, left where it is, smooths its frame. -/
theorem isSmoothing_restGraph :
    pointDatum.IsSmoothing (ContinuousMap.const _ pointFrame) restGraph := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [show pointDatum.smoothingDomain (ContinuousMap.const _ pointFrame) 0 =
      {p : ExtSimplex 0 × PointVector | p.2 = 0} from
        Set.ext fun p => linkVectors_pointShape _ p.2]
    exact isFibrewiseInjectiveImmersion_origin _ 0
  · refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    have hr : restGraph = stillGraph pointDatum pointFrame := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      ext w
      exact ⟨fun h => ⟨(linkVectors_pointShape _ _).2 h.1, h.2.trans h.1.symm⟩, fun h =>
        ⟨(linkVectors_pointShape _ _).1 h.1, h.2.trans ((linkVectors_pointShape _ _).1 h.1)⟩⟩
    have hI : StructuredSingularityDatum.linkIntervalsOver 1 0 0 = linkIntervals 1 0 :=
      funext fun d =>
      (congrArg (linkIntervals 1 0 d).spatial
        (funext fun _ => Subsingleton.elim _ _ : (fun _ : Fin 1 => (0 : Fin 1)) = id)).trans
          (IntSimplex.spatial_id _)
    show IsBundleStratum 0 _ fun _ : Fin 1 =>
      pointDatum.smoothedCylinder (fun _ => pointFrame) restGraph 0
    rw [hr, hI]
    simp only [smoothedCylinder_stillGraph]
    exact (StructuredShape.isStratified_zero_iff _ _ _ _).1
      (pointDatum.isLink (Fin.last 0) pointFrame)

/-- There are smoothed frames with a nonempty fibre. -/
theorem exists_smoothFrame_point :
    ∃ p : pointDatum.smoothFrames _⦋0⦌, (p.1.2 0).Nonempty :=
  ⟨⟨(ContinuousMap.const _ pointFrame, restGraph), isSmoothing_restGraph⟩,
    ((ExtSimplex.vertex 0, 0), 0), rfl, rfl⟩

/-- The point moved, over the parameter `s`, to `s₀` on the free coordinate `4`. -/
noncomputable def runawayGraph : SmoothingGraph 0 1 :=
  fun _ => {w | w.1.2 = 0 ∧ w.2 = (w.1.1.1 0 • Pi.single 4 1, 0)}

/-- The runaway move is a move of points and vectors. -/
theorem isSmoothingMap_runaway :
    IsSmoothingMap 0 {p : ExtSimplex 1 × PointVector | p.2 = 0} (runawayGraph 0) := by
  have h0 : ∀ r, (0 : ℕ → ℝ) = extendZero r (0 : Fin r → ℝ) := fun r =>
    funext fun i => by simp [extendZero]
  have hc : Continuous fun p : ExtSimplex 1 × (Fin 0 → ℝ) =>
      p.1.1 0 • (Pi.single 4 1 : Fin 5 → ℝ) :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).smul continuous_const
  refine ⟨fun p => (p.1.1 0 • Pi.single 4 1, 0), ?_,
    ((((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).prodMk continuous_const).continuousOn,
    fun p hp q hq h => Prod.ext (congrArg Prod.fst h :) (Eq.trans hp hq.symm),
    fun p _ q => ?_, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 0, 5,
      fun s _ => s.1 0 • Pi.single 4 1, ⟨fun _ _ => contDiff_const, fun m => ?_⟩,
      fun p hp _ => ⟨0, 0, Eq.trans hp (Prod.ext (h0 0) (h0 0)), ?_⟩⟩⟩
  · ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w.1, h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, rfl⟩
  · have hq : bodySlot 0 q = 2 * q + 1 := by simp [bodySlot]; omega
    have h4 : bodySlot 0 q ≠ 4 := by omega
    simp [h4]
  · rcases m with _ | m
    · refine ((continuousMultilinearCurryFin0 ℝ (Fin 0 → ℝ)
        (Fin 5 → ℝ)).symm.continuous.comp hc).continuousOn.congr fun p _ => ?_
      exact congrFun iteratedFDeriv_zero_eq_comp p.2
    · refine (continuousOn_const (c := 0)).congr fun p _ => ?_
      beta_reduce
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => by simp [extendZero])
    by_cases hi : i < 5
    · simp [extendZero, hi, Pi.single_apply, Fin.ext_iff]
    · have h4 : i ≠ 4 := by omega
      simp [extendZero, hi, h4]

/-- **A move that is no smoothing.** Moved off to infinity the point forms no simplex of
bordisms, whose bodies lie in a bounded set. -/
theorem not_isSmoothing_runaway :
    ¬ pointDatum.IsSmoothing (ContinuousMap.const _ pointFrame) runawayGraph := by
  rintro ⟨-, h⟩
  obtain ⟨r, σ, -, hσ⟩ := (StructuredShape.isTuple_zero_iff _ _ _ _).1 h
  obtain ⟨-, -, hG⟩ := hσ 0
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (σ 0).isBounded
  let t : ℝ := |C| + 1
  let s : ExtSimplex 1 := ⟨![t, 1 - t], by simp⟩
  let z : pointDatum.below.toStructuredShape.Graph 0 1 :=
    ((((t • Pi.single 4 1 : ℕ → ℝ), (fun _ => (7 / 8 : ℝ), s)), (0, 0)),
      (⟨PUnit.unit, WithLp.toLp 2 fun _ => (0 : ℝ)⟩ : (pointShape.bundle 0).Total))
  obtain ⟨x, hx, hzx⟩ := hG.exists_mem (z := z) (by
    refine ⟨fun d => ?_, fun d hd => absurd hd (Nat.not_lt_zero _), 0,
      ⟨rfl, Prod.ext ?_ rfl⟩, 0, 0, ?_, rfl, rfl⟩
    · obtain rfl : d = 0 := Fin.fin_one_eq_zero d
      simp [z, StructuredSingularityDatum.linkIntervalsOver, linkIntervals, upperInterval,
        IntSimplex.spatial]
      norm_num
    · simp [z, s]
    · funext d
      simp [z, linkDirection, Fin.fin_one_eq_zero d])
  have h4 : extendZero r x.1 4 = t := by
    rw [← show z.1.1.1 = extendZero r x.1 from congrArg Prod.fst hzx]
    simp [z]
  by_cases hr : 4 < r
  · have h5 : x.1 ⟨4, hr⟩ = t := by simpa [extendZero, hr] using h4
    have h6 := (norm_le_pi_norm x.1 ⟨4, hr⟩).trans (hC _ ⟨x, hx, rfl⟩)
    rw [h5, Real.norm_eq_abs] at h6
    linarith [le_abs_self t, le_abs_self C]
  · simp [extendZero, hr, t] at h4
    linarith [abs_nonneg C]

end Point

/-! ### A moving point -/

section Moving

open MovingPoint

/-- **A fibre moved.** The point that moves with its label, continuously and not smoothly, is
smoothed along the frames over the line by moving every point of it to the origin. -/
theorem isSmoothing_movingPoint : movingDatum.IsSmoothing movingFrames originGraph := by
  have hD : ∀ p : ExtSimplex 1 × PointVector,
      p ∈ movingDatum.smoothingDomain movingFrames 0 ↔ p.2 = (place (p.1.1 0), 0) := fun p =>
    linkVectors_movingShape (p.1.1 0) p.2
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun _ => 0, ?_, continuousOn_const, fun p hp q hq h => ?_, fun _ _ _ => ⟨rfl, rfl⟩,
      fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 1, 1, fun _ _ => 0, isSmoothFamily_origin _ 1 1,
        fun p hp _ => ⟨fun _ => |p.1.1 0|, 0, ?_, ?_⟩⟩⟩
    · ext w
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w.1, (hD _).2 h1, Prod.ext rfl h2.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hD _).1 hp, rfl⟩
    · have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
      exact Prod.ext h1 (((hD p).1 hp).trans (h1 ▸ ((hD q).1 hq).symm))
    · exact ((hD p).1 hp).trans (Prod.ext (place_eq _) (funext fun i => by simp [extendZero]))
    · exact Prod.ext (funext fun i => by simp [extendZero]) (funext fun i => by simp [extendZero])
  · let I := StructuredSingularityDatum.linkIntervalsOver 1 0 1
    let τ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial ℝ (EuclideanSpace ℝ (Fin 1))) 0 1 1
        (fun d => (morphismIndex 1 0 d).len) 1 :=
      StrSimplex.box I (0 : ℝ) (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm
    refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    have h : IsBundleStratum (j := 0) 0 I fun _ : Fin 1 => τ.graphInf :=
      (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩,
        Subsingleton.pairwise⟩
    have e : τ.graphInf = movingDatum.smoothedCylinder movingFrames originGraph 0 := by
      ext z
      refine (StrSimplex.mem_graphInf_box _ _ _ z).trans ⟨?_, ?_⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), (place (z.1.1.2.2.1 0), 0),
          ⟨rfl, Prod.ext h1 h3⟩, z.1.2.2 0, 0, eq_linkDirection _, rfl, h4.trans ?_⟩
        exact congrArg (fun v => (⟨(0 : ℝ), WithLp.toLp 2 v⟩ : (movingShape.bundle 0).Total))
          (funext fun d => congrArg z.1.2.2 (Fin.fin_one_eq_zero d))
      · rintro ⟨h2, -, e, ⟨-, h1⟩, b, v, hv, -, h4⟩
        refine ⟨congrArg Prod.fst h1, h2, congrArg Prod.snd h1, h4.trans ?_⟩
        exact congrArg (fun u => (⟨(0 : ℝ), WithLp.toLp 2 u⟩ : (movingShape.bundle 0).Total))
          (funext fun d => by
            show b = z.1.2.2 d
            rw [hv]
            simp [linkDirection, Fin.fin_one_eq_zero d])
    exact e ▸ h

/-- **Why a smoothing is asked for.** The moving point left at the place `|x|` over the label `x`
is moved by a fibrewise injective immersion and is no smoothing: it is not smooth in the
parameter. -/
theorem isSmoothingMap_stay_not_isSmoothing :
    IsSmoothingMap 0 (movingDatum.smoothingDomain movingFrames 0)
        {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = w.1.2} ∧
      ¬ movingDatum.IsSmoothing movingFrames
        fun _ => {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = w.1.2} :=
  ⟨isSmoothingMap_stay, not_isSmoothing_stay⟩

end Moving

/-! ### Circles with marked points -/

section Circles

/-- The standard frame at the deepest label of the circle with one marked point. -/
noncomputable def circleFrame : (markedCirclesDatum 0 1).toStructured.TopFrame :=
  ⟨WithTopology.toTopology ⊥ PUnit.unit, EuclideanSpace.basisFun _ ℝ⟩

/-- Read through the standard frame, the link is the framed one. -/
theorem link_subset_circleFrame (j : Fin 2) :
    (markedCirclesDatum 0 1).link 1 PUnit.unit j ⊆
      (markedCirclesDatum 0 1).toStructured.toStructuredShape.frameCylinder 1 circleFrame j := by
  intro z hz
  have hL := (markedCirclesDatum 0 1).isLink 1 PUnit.unit
  obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 j z hz).1 d hd).2
  exact ⟨((hL.1.1 j).subset_box 0 hz :), fun d hd => ((hL.2 j z hz).1 d hd).1, b, v, hzv, z, hz,
    rfl, hzv, rfl⟩

/-- There are moved regular points, at the time `1/2` of the looped direction. -/
theorem exists_mem_smoothedCylinder_circle :
    ∃ S : SmoothingGraph 1 0, ∃ z ∈ (markedCirclesDatum 0 1).toStructured.smoothedCylinder
      (fun _ => circleFrame) S 0, z.1.1.2.1 0 = 1 / 2 := by
  obtain ⟨z, hz⟩ := markedCirclesDatum_regular 0 1 one_pos PUnit.unit
  obtain ⟨hb, hh, hv⟩ := link_subset_circleFrame 0 hz
  refine ⟨fun _ => {w | w.2 = w.1.2}, z, ⟨?_, hh, _, rfl, hv⟩, hh 0 Nat.zero_lt_one⟩
  have hI : StructuredSingularityDatum.linkIntervalsOver 2 1 0 = linkIntervals 2 1 := by
    funext d
    show (linkIntervals 2 1 d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _
  exact hI ▸ hb

/-- The walls at the marked points have moved vectors, at the time `1/2` of the looped
direction. -/
theorem exists_mem_smoothedWalls_circle :
    ∃ S : SmoothingGraph 1 0, ∃ w ∈ (markedCirclesDatum 0 1).toStructured.smoothedWalls
      (fun _ => circleFrame) S 0 0, w.1.1.1.2.1 0 = 1 / 2 := by
  let X := (markedCirclesDatum 0 1).toStructured
  have himg : ((fun z => z.1.1.1) '' (markedCirclesDatum 0 1).link 1 PUnit.unit 1).Nonempty := by
    rw [markedCirclesDatum_singular 0 1 PUnit.unit]
    exact Set.Nonempty.image _ ⟨0, Set.mem_Iio.2 one_pos⟩
  obtain ⟨zS, hS⟩ := himg.of_image
  have hS' := link_subset_circleFrame 1 hS
  obtain ⟨zF, hF⟩ := markedCirclesDatum_point_link 0 1 zS.2.proj.ofTopology
  have hL := (markedCirclesDatum 0 1).isLink 0 zS.2.proj.ofTopology
  obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 0 zF hF).1 d hd).2
  obtain ⟨ι, hW, -⟩ := (X.isLink 1 circleFrame).2.2.1
    ⟨0, Nat.zero_lt_one⟩ 0 (0 : Fin 1)
  let p : FamilyVector 2 0 × PointVector := (zS.1, (zF.1.1.1, zF.1.2.1))
  have hp : (p, ι p) ∈ X.toStructuredShape.frameWalls 1 circleFrame
      ⟨0, Nat.zero_lt_one⟩ 0 := by
    refine hW.symm.subset ?_
    exact ⟨p, ⟨zS, hS', ⟨((zF.1.1.1, zF.1.2.1), (b, ⟨zS.2.proj, v⟩)), zF.2⟩,
      ⟨zF, hF, rfl, hzv, rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨hb, hh, hw⟩ := hp
  refine ⟨fun _ => {w | w.2 = w.1.2}, (p, ι p),
    ⟨?_, hh, _, _, rfl, hw, rfl⟩, (hh 0 Nat.zero_lt_one).1⟩
  have hI : StructuredSingularityDatum.linkIntervalsOver 2 1 0 = linkIntervals 2 1 := by
    funext d
    show (linkIntervals 2 1 d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _
  exact hI ▸ hb

/-- **A fibre left in place.**  A fibre whose vectors lie in the coordinates before all slots is
smoothed by leaving it where it is: the moved fibre is then the link read through the frame. -/
theorem isSmoothing_stillGraph (X : StructuredSingularityDatum n (k + 1)) (α : X.TopFrame) (r : ℕ)
    (hr : ∀ j q, (α.proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ∀ p, r ≤ p → q.1 p = 0 ∧ q.2 p = 0)
    (hfree : ∀ q, r ≤ bodySlot k q) :
    X.IsSmoothing (ContinuousMap.const (ExtSimplex 0) α) (stillGraph X α) := by
  refine ⟨fun j => ⟨Prod.snd, ?_, continuous_snd.continuousOn,
    fun p _ q _ h => Prod.ext (congrArg Prod.fst h :) (congrArg Prod.snd h :),
    fun p hp q => hr j p.2 hp _ (hfree q), fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, r,
      fun _ => id, ⟨fun _ _ => contDiff_id, fun q => ?_⟩, fun p hp _ => ?_⟩⟩, ?_⟩
  · ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w.1, h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, rfl⟩
  · exact (((contDiff_id (𝕜 := ℝ) (E := Fin r → ℝ) (n := ∞)).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).comp continuous_snd).continuousOn
  · have e : ∀ v : ℕ → ℝ, (∀ p, r ≤ p → v p = 0) → v = extendZero r fun i : Fin r => v i := by
      intro v hv
      funext p
      by_cases hp : p < r
      · simp [extendZero, hp]
      · simp [extendZero, hp, hv p (not_lt.1 hp)]
    refine ⟨fun i => p.2.1 i, fun i => p.2.2 i, Prod.ext (e _ fun q hq => (hr j _ hp q hq).1)
      (e _ fun q hq => (hr j _ hp q hq).2), ?_⟩
    simp only [fderiv_id, id_eq]
    exact Prod.ext (e _ fun q hq => (hr j _ hp q hq).1) (e _ fun q hq => (hr j _ hp q hq).2)
  · have hI : StructuredSingularityDatum.linkIntervalsOver n k 0 = linkIntervals n k := by
      funext d
      show (linkIntervals n k d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
      rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
      exact IntSimplex.spatial_id _
    have h := X.isLink (Fin.last k) α
    have hW : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
        X.smoothedWalls (fun _ => α) (stillGraph X α) i j =
          X.toStructuredShape.frameWalls (Fin.last k) α i j := by
      refine fun i j => (smoothedWalls_stillGraph X α i j).antisymm fun w hw => ?_
      obtain ⟨hbox, hh, hlw⟩ := hw
      obtain ⟨ι, hι, -, -, hproj, -⟩ := h.2.2.1 i j 0
      have hw' : w ∈ X.toStructuredShape.frameWalls (Fin.last k) α i j := ⟨hbox, hh, hlw⟩
      rw [show X.toStructuredShape.frameWalls (Fin.last k) α i j = _ from hι] at hw'
      obtain ⟨q, ⟨zS, hzS, zE, hzE, hpe, rfl⟩, rfl⟩ := hw'
      obtain ⟨ε, -, hε, hcol⟩ := h.2.2.2.1 i j 0
      obtain ⟨⟨e, b, ⟨x, u⟩⟩, y⟩ := zE
      obtain ⟨⟨zP, zV⟩, ⟨xS, uS⟩⟩ := zS
      obtain rfl : x = xS := hpe
      obtain ⟨y', hy'⟩ := X.exists_link_value i.castSucc j hzE b uS
      have hr0 := (hproj _ ⟨_, hzS, _, hzE, rfl, rfl⟩).2.2
      have hl := hzS
      obtain ⟨-, -, b₁, v₁, -, hl⟩ := hl
      refine ⟨hI ▸ hbox, hh, (zP.1, zV.1), ι ((zP, zV), e), ⟨⟨_, hl, rfl⟩, rfl⟩, hlw, ?_, rfl⟩
      obtain ⟨y₀, hy₀⟩ := X.exists_link_value i.castSucc j hzE 0 uS
      have hz₀ := (hcol ((((ι ((zP, zV), e)).1, zP.2), ((ι ((zP, zV), e)).2, zV.2)), y₀) (by
          exact lt_of_eq_of_lt hr0.1 (hε _ hbox))).2
        ⟨_, hzS, _, hy₀, ι ((zP, zV), e), hι.symm.subset ⟨_, ⟨_, hzS, _, hzE, rfl, rfl⟩, rfl⟩, 0, 0,
          le_rfl, rfl, by simp, by simp, rfl⟩
      obtain ⟨-, -, b₂, v₂, -, hl₂⟩ := hz₀
      exact ⟨_, hl₂, rfl⟩
    have hS : (fun j (_ : Fin 1) =>
        X.smoothedCylinder (ContinuousMap.const (ExtSimplex 0) α) (stillGraph X α) j) =
        fun j _ => X.toStructuredShape.frameCylinder (Fin.last k) α j :=
      funext fun j => funext fun _ => smoothedCylinder_stillGraph X α j
    have hT : (fun i j (_ : Fin 1) =>
        X.smoothedWalls (ContinuousMap.const (ExtSimplex 0) α) (stillGraph X α) i j) =
        fun i j _ => X.toStructuredShape.frameWalls (Fin.last k) α i j :=
      funext fun i => funext fun j => funext fun _ => hW i j
    rw [hI, hS, hT]
    exact h.isTuple X.below.isDatumShape

/-- **A fibre of positive dimension.**  The circle with a marked point, left where it is, is a
smoothed frame of the marked circles. -/
theorem isSmoothing_circle :
    (markedCirclesDatum 0 1).toStructured.IsSmoothing
      (ContinuousMap.const (ExtSimplex 0) circleFrame)
      (stillGraph (markedCirclesDatum 0 1).toStructured circleFrame) := by
  refine isSmoothing_stillGraph _ _ 3 (fun j q hq p hp => ?_) fun q => ?_
  · obtain ⟨w, ⟨z, hz, hze, -⟩, hwe⟩ := hq
    have hq' : (z.1.1.1, z.1.2.1) = q := hze.trans (congrArg Prod.snd hwe :)
    subst hq'
    have hp' : ¬ p < 3 := not_lt.2 hp
    rcases j with ⟨_ | _ | j, hj⟩
    · obtain ⟨x, -, -, u, -, -, rfl⟩ := hz
      exact ⟨dif_neg hp', dif_neg hp'⟩
    · obtain ⟨x, -, -, u, -, -, rfl⟩ := hz
      exact ⟨dif_neg hp', dif_neg hp'⟩
    · exact absurd hj (by simp)
  · have h := bodySlot_sub_add_one 1 q
    norm_num at h
    omega

/-- In the circle with a marked point the fibre left in place and viewed through the frame is not
empty, and lies at the time `1/2` of the looped direction and after `3/4` in the radial one. -/
theorem exists_mem_viewedFibre_circle :
    ∃ z ∈ ((markedCirclesDatum 0 1).toStructured.viewedFibre
      ⟨(ContinuousMap.const (ExtSimplex 0) circleFrame,
        stillGraph (markedCirclesDatum 0 1).toStructured circleFrame), isSmoothing_circle⟩).1.2.1
        0 0,
      z.1.1.2.1 0 = 1 / 2 ∧ 3 / 4 < z.1.1.2.1 1 := by
  obtain ⟨z, hz⟩ := markedCirclesDatum_regular 0 1 one_pos PUnit.unit
  obtain ⟨hb, hh, b, v, hv, hl⟩ := link_subset_circleFrame 0 hz
  have h3 := hb (1 : Fin 2)
  have hI : StructuredSingularityDatum.linkIntervalsOver 2 1 0 = linkIntervals 2 1 := by
    funext d
    show (linkIntervals 2 1 d).spatial (fun _ : Fin 1 => (0 : Fin 1)) = _
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _
  refine ⟨z, ⟨hI ▸ hb, hh, _, ⟨⟨_, hl, rfl⟩, rfl⟩, b, v, hv, hl⟩, hh 0 Nat.zero_lt_one, ?_⟩
  simp [linkIntervals, upperInterval] at h3
  exact h3.1

end Circles

/-! ### Moving base points -/

section Path

/-- The line as space of labels under the empty link. -/
noncomputable def lineShape : StructuredShape 1 1 :=
  ⟨fun j => { Base := ℝ, Fiber := Trivial ℝ (EuclideanSpace ℝ (Fin (1 - (j : ℕ)))) },
    fun _ _ => ∅, fun _ _ _ => ∅⟩

/-- The datum with the line as labels and empty links. -/
noncomputable def lineDatum : StructuredSingularityDatum 1 1 where
  length_le := le_rfl
  bundle := lineShape.1
  link := lineShape.2.1
  linkWall := lineShape.2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
    show IsBundleStratum 0 _ fun _ : Fin 1 => lineShape.frameCylinder 0 α 0
    rw [show (lineShape.frameCylinder 0 α 0 : Set _) = ∅ from
      Set.eq_empty_of_forall_notMem fun z ⟨_, _, _, _, _, hz⟩ => hz.elim]
    exact isBundleStratum_empty _
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
      fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_,
        fun α _ => ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
    · have : IsEmpty ↥(Prod.fst '' (StructuredShape.link
          ⟨lineShape.1, lineShape.2.1, lineShape.2.2⟩ 0 j)) := ⟨fun ⟨_, _, h, _⟩ => h.elim⟩
      exact ⟨isEmptyElim, continuous_of_const isEmptyElim, (Set.range_eq_empty _).symm⟩
    · have e : ∀ q, (q : _ × PointVector) ∉ lineShape.linkVectors 0 j :=
        fun q ⟨w, hw, _⟩ => hw.elim
      exact ⟨fun _ => (0 : PointVector), fun _ => (0 : PointVector), continuousOn_const,
        continuousOn_const, fun x _ => ⟨fun q hq => (e _ hq).elim, fun q hq => (e _ hq).elim⟩,
        fun _ _ => 0, isSmoothFamily_origin _ 0 0, fun x _ q hq => (e _ hq).elim⟩

/-- **Moving base points.** A family of frames may have a smoothing while its base points move. -/
theorem exists_smoothing_path :
    ∃ (X : StructuredSingularityDatum 1 1) (β : C(ExtSimplex 1, X.TopFrame))
      (S : SmoothingGraph 0 1), X.IsSmoothing β S ∧ ∃ s s', (β s).proj ≠ (β s').proj := by
  let p : ExtSimplex 1 → ℝ := fun s => s.1 0
  have hp : Continuous p := (continuous_apply 0).comp continuous_subtype_val
  let α : ExtSimplex 1 → lineDatum.TopFrame := fun s =>
    (⟨p s, EuclideanSpace.basisFun (Fin 0) ℝ⟩ :
      OrthonormalFrameB 0 (Trivial ℝ (EuclideanSpace ℝ (Fin 0))))
  have hα : Continuous α := OrthonormalFrameB.isInducing_toProd.continuous_iff.2
    (hp.prodMk (continuous_pi fun a => a.elim0))
  refine ⟨lineDatum, ⟨α, hα⟩, fun _ => ∅, ⟨fun j => ?_, ?_⟩, ExtSimplex.vertex 0,
    ExtSimplex.vertex 1, ?_⟩
  · have hD : lineDatum.smoothingDomain α j = ∅ :=
      Set.eq_empty_of_forall_notMem fun q ⟨w, hw, _⟩ => hw.elim
    show IsSmoothingMap 0 (lineDatum.smoothingDomain α j) ∅
    rw [hD]
    exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _, Set.injOn_empty _,
      fun q hq => hq.elim, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 0, 0, fun _ _ => 0,
        isSmoothFamily_origin _ 0 0, fun q hq => hq.elim⟩⟩
  · refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    show IsBundleStratum 0 _ fun _ : Fin 1 => lineDatum.smoothedCylinder α (fun _ => ∅) 0
    rw [show (lineDatum.smoothedCylinder α (fun _ => ∅) 0 : Set _) = ∅ from
      Set.eq_empty_of_forall_notMem fun z ⟨_, _, _, hz, _⟩ => hz.elim]
    exact isBundleStratum_empty _
  · intro h
    have h' : (ExtSimplex.vertex 0 : ExtSimplex 1).1 0 = (ExtSimplex.vertex 1 : ExtSimplex 1).1 0 :=
      h
    simp [ExtSimplex.vertex] at h'

/-- A simplex of smoothed frames may lie over moving base points: forgetting the smoothing gives a
family of frames whose base points move. -/
theorem exists_smoothFrames_path :
    ∃ (X : StructuredSingularityDatum 1 1) (p : X.smoothFrames.obj (op ⦋1⦌))
      (s s' : ExtSimplex 1),
      ((show C(ExtSimplex 1, X.TopFrame) from X.forgetSmoothing.app (op ⦋1⦌) p) s).proj ≠
        ((show C(ExtSimplex 1, X.TopFrame) from X.forgetSmoothing.app (op ⦋1⦌) p) s').proj := by
  obtain ⟨X, β, S, h, s, s', hne⟩ := exists_smoothing_path
  exact ⟨X, ⟨(β, S), h⟩, s, s', hne⟩

end Path

/-! ### Domain walls -/

/-- Over a framed datum every frame has a smoothing. -/
theorem exists_forgetSmoothing_vertex {n k : ℕ} (X : SingularityDatum n (k + 1))
    (a : X.toStructured.singularFrames.obj (op ⦋0⦌)) :
    ∃ p : X.toStructured.smoothFrames _⦋0⦌, X.toStructured.forgetSmoothing.app _ p = a := by
  let β : C(ExtSimplex 0, X.toStructured.TopFrame) := a
  let α : X.toStructured.TopFrame := β (ExtSimplex.vertex 0)
  let g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ :=
    frameMatrix (EuclideanSpace.basisFun _ ℝ) α.basis
  have hg : g • X.labelFrame α.proj.ofTopology = α :=
    congrArg (OrthonormalFrameB.mk α.proj) (rotateBasis_frameMatrix _ _)
  refine ⟨⟨(extSing.smulSimplex (n := op ⦋0⦌) _ _ (ContinuousMap.const (ExtSimplex 0) g)
    (ContinuousMap.const _ (X.labelFrame α.proj.ofTopology)), X.linkSmoothing α.proj.ofTopology),
    StructuredSingularityDatum.IsSmoothing.smul X.toStructured (X.isSmoothing_linkSmoothing _)
      (ContinuousMap.const (ExtSimplex 0) g)⟩, ?_⟩
  refine ContinuousMap.ext fun t => ?_
  show g • X.labelFrame α.proj.ofTopology = β t
  rw [hg, show (t : ExtSimplex 0) = ExtSimplex.vertex 0 from
    Subsingleton.elim (α := ExtSimplex 0) _ _]

/-- The moved fibre of a domain wall has a point on each side. -/
theorem exists_mem_smoothedCylinder_wall (d : ℕ) (s : Bool) :
    ∃ p : (wallDatum d).toStructured.smoothFrames _⦋0⦌,
      (show C(ExtSimplex 0, (wallDatum d).toStructured.TopFrame) from
        (wallDatum d).toStructured.forgetSmoothing.app _ p) (ExtSimplex.vertex 0) =
          (wallDatum d).labelFrame PUnit.unit ∧
      ∃ z ∈ (wallDatum d).toStructured.smoothedCylinder p.1.1 p.1.2 0,
        z.2.proj.ofTopology = s ∧ z.1.1.1 0 = if s then 0 else 1 := by
  refine ⟨(wallDatum d).linkFrame PUnit.unit, rfl, ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin 2, wallPointSide β = s := ⟨if s then 0 else 1, by cases s <;> rfl⟩
  let t : Fin (d + 1) → ℝ := fun i => if (i : ℕ) = 0 then 7 / 8 else 1 / 2
  have hb : ((t, ExtSimplex.vertex 0) : (Fin (d + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (d + 1) 0) := by
    intro i
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hi, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let z : StratumGraph (d + 1) 0 Bool 0 := (((shiftInf ((β : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)),
    (shiftInf 0 0, 0)), ⟨WithTopology.toTopology ⊥ s, wallFrame d s 0⟩)
  refine ⟨linkGraph 0 0 z, ?_, rfl, ?_⟩
  · refine ((wallDatum d).smoothedCylinder_linkSmoothing PUnit.unit 0).symm.subset ⟨z, ?_, rfl⟩
    exact Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, hb, rfl, by subst hβ; rfl⟩⟩
  · show linkEmb 0 0 (shiftInf ((β : ℕ) : ℝ) 0) 0 = _
    have h := linkEmb_apply_linkCoord (le_refl 0) (shiftInf ((β : ℕ) : ℝ) 0) 0
    rw [show linkCoord 0 0 0 = 0 from rfl] at h
    rw [h]
    subst hβ
    fin_cases β <;> simp [wallPointSide, shiftInf]

/-- Over every vertex of frames of a framed datum the fibres have a smoothing. -/
theorem exists_isSmoothing_vertex {n k : ℕ} (X : SingularityDatum n (k + 1))
    (a : X.toStructured.singularFrames.obj (op ⦋0⦌)) :
    ∃ S, X.toStructured.IsSmoothing (a : C(ExtSimplex 0, X.toStructured.TopFrame)) S := by
  obtain ⟨p, hp⟩ := exists_forgetSmoothing_vertex X a
  subst hp
  exact ⟨p.1.2, p.2⟩

/-! ### Forgetting the smoothing -/

section Forget

variable (X : StructuredSingularityDatum n (k + 1))

/-- The fibre that is moved along a smoothed frame is that over the base point of the forgotten
frame. -/
theorem forgetSmoothing_fibre (L : SimplexCategoryᵒᵖ) (p : X.smoothFrames.obj L) (j : Fin (k + 1))
    (s : ExtSimplex L.unop.len) (e : PointVector) :
    (∃ q, ((s, e), q) ∈ p.1.2 j) ↔
      (((show C(ExtSimplex L.unop.len, X.TopFrame) from X.forgetSmoothing.app L p) s).proj, e) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j :=
  (smoothFrames_domain X L p j s e).1

/-- **An embedding.**  The fibres being compact, a smoothing embeds every stratum of the fibre
over every parameter as a closed subspace of the sequences. -/
theorem exists_isClosedEmbedding_smoothed {l : ℕ} {β : C(ExtSimplex l, X.TopFrame)}
    {S : SmoothingGraph k l} (h : X.IsSmoothing β S) (s : ExtSimplex l) (j : Fin (k + 1)) :
    ∃ f : {e : ℕ → ℝ | ∃ z ∈ X.link (Fin.last k) j, z.1.2.2.proj = (β s).proj ∧ z.1.1.1 = e} →
        ℕ → ℝ, Topology.IsClosedEmbedding f ∧
      ∀ e, ((s, ((Subtype.val e : ℕ → ℝ), 0)), (f e, (0 : ℕ → ℝ))) ∈ S j :=
  h.exists_isClosedEmbedding X s j

/-- **Through the frames.**  Read through rotated frames, a fibre is the fibre read through the
frames with the last directions of its vectors rotated. -/
theorem viewedFibre_rotate {l : ℕ}
    (g : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (p : X.SmoothFrame l)
    (j : Fin (k + 1)) (z : X.below.toStructuredShape.Graph j l) :
    z ∈ (X.viewedFibre ⟨(extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ g p.1.1, p.1.2),
        StructuredSingularityDatum.IsSmoothing.smul X p.2 g⟩).1.2.1 j 0 ↔
      (((z.1.1, z.1.2.1, timeRotation k (g z.1.1.2.2)⁻¹ z.1.2.2), z.2) :
        X.below.toStructuredShape.Graph j l) ∈ (X.viewedFibre p).1.2.1 j 0 :=
  StructuredSingularityDatum.mem_smoothedCylinder_smul g p.1.1

/-- **A closed cell.**  The moved fibre at a vertex is trivial on every looped face: it is an
object of the looped bordisms of the shorter datum. -/
theorem isTrivialOn_smoothed (p : X.smoothFrames _⦋0⦌) :
    (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.below.bord)
      (⟨(StructuredSingularityDatum.linkIntervalsOver n k 0,
        fun j _ => X.smoothedCylinder p.1.1 p.1.2 j,
        fun i j _ => X.smoothedWalls p.1.1 p.1.2 i j), p.2.2⟩ :
        X.below.toStructuredShape.Tuple 1 (fun d => (morphismIndex n k d).len) 0) :=
  X.isTrivialOn_smoothedFibre p

/-- The moved fibre at a frame, viewed through it, is the link read through that frame, moved off
the slots: that of its strata and that of the identifications of its walls. -/
theorem viewedFibre_moved (α : X.TopFrame) :
    (X.viewedFibre ⟨(ContinuousMap.const (ExtSimplex 0) α, X.movedFibre α),
      X.isSmoothing_movedFibre α⟩).1.2 =
      (fun j _ => moveGraph k '' X.toStructuredShape.frameCylinder (Fin.last k) α j,
        fun i j _ => moveWall k '' X.toStructuredShape.frameWalls (Fin.last k) α i j) :=
  Prod.ext (funext fun j => funext fun _ => X.smoothedCylinder_movedFibre α j)
    (funext fun i => funext fun j => funext fun _ => X.smoothedWalls_movedFibre α i j)

/-- **Every frame lifts**, over every datum. -/
theorem exists_lift_frame (a : X.singularFrames.obj (op ⦋0⦌)) :
    ∃ p : X.smoothFrames _⦋0⦌, X.forgetSmoothing.app (op ⦋0⦌) p = a :=
  X.exists_smoothFrames_vertex a

end Forget

/-- **Every family of frames of a framed datum lifts**, by a section that commutes with the
rotations. -/
theorem exists_section {n k : ℕ} (X : SingularityDatum n (k + 1)) :
    ∃ f : X.toStructured.singularFrames ⟶ X.toStructured.smoothFrames,
      f ≫ X.toStructured.forgetSmoothing = 𝟙 _ ∧
      IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) f :=
  X.exists_section_forgetSmoothing

/-- Forgetting the smoothing is no bijection: the point has two places over one frame. -/
theorem exists_ne_lifts :
    ∃ p q : pointDatum.smoothFrames _⦋0⦌,
      p ≠ q ∧ pointDatum.forgetSmoothing.app _ p = pointDatum.forgetSmoothing.app _ q :=
  exists_ne_forgetSmoothing_eq

/-- **The choice is immaterial in length one.**  Over every datum of length one, whatever its
bundles and finite fibres, every frame has a smoothing and two smoothings of one frame are the
ends of an edge, so forgetting is bijective on components over each frame. -/
theorem lifts_connected_length_one {n : ℕ} (X : StructuredSingularityDatum n 1) :
    Function.Surjective (X.forgetSmoothing.app (op ⦋0⦌)) ∧
      ∀ p q : X.smoothFrames _⦋0⦌,
        X.forgetSmoothing.app (op ⦋0⦌) p = X.forgetSmoothing.app (op ⦋0⦌) q →
          ∃ e : X.smoothFrames _⦋1⦌, X.smoothFrames.δ 1 e = p ∧ X.smoothFrames.δ 0 e = q :=
  ⟨exists_lift_frame X, fun _ _ => X.exists_edge_of_forget_eq⟩

/-- **The choice is contractible in length one.**  Over every datum of length one smoothings given
on the boundary of a simplex extend along every family of frames on the simplex.  So forgetting
them lifts against all monomorphisms and is a weak homotopy equivalence. -/
theorem lifts_contractible_length_one {n : ℕ} (X : StructuredSingularityDatum n 1) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp X.forgetSmoothing ∧
      IsWeakEquivalence X.forgetSmoothing :=
  ⟨X.rlp_forgetSmoothing_lengthOne, X.isWeakEquivalence_forgetSmoothing_lengthOne⟩

/-- **Equivariance, with values.**  Over the standard frame of a plane, reflecting a smoothed
frame in the second axis negates the first vector of the forgotten frame. -/
theorem exists_forgetSmoothing_reflect_first :
    ∃ (g : Matrix.orthogonalGroup (Fin (2 + 1 - (0 + 1))) ℝ)
      (p : (emptyDatum 2).smoothFrames _⦋0⦌),
      g.1 = Matrix.diagonal (fun i : Fin (2 + 1 - (0 + 1)) => if (i : ℕ) = 0 then (-1 : ℝ) else 1) ∧
      ((show C(ExtSimplex 0, (emptyDatum 2).TopFrame) from
          (emptyDatum 2).forgetSmoothing.app (op ⦋0⦌) p) (ExtSimplex.vertex 0)).basis
            ⟨0, by omega⟩ = EuclideanSpace.single ⟨0, by omega⟩ 1 ∧
      ((show C(ExtSimplex 0, (emptyDatum 2).TopFrame) from
          (emptyDatum 2).forgetSmoothing.app (op ⦋0⦌)
            ((ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.orthogonalGroup (Fin (2 + 1 - (0 + 1))) ℝ))
              (X := (emptyDatum 2).smoothFrames)).app _ (ContinuousMap.const _ g, p)))
          (ExtSimplex.vertex 0)).basis ⟨0, by omega⟩ =
            EuclideanSpace.single ⟨0, by omega⟩ (-1) := by
  let i₀ : Fin (2 + 1 - (0 + 1)) := ⟨0, by omega⟩
  let g : Matrix.orthogonalGroup (Fin (2 + 1 - (0 + 1))) ℝ :=
    ⟨Matrix.diagonal (fun i : Fin (2 + 1 - (0 + 1)) => if (i : ℕ) = 0 then (-1 : ℝ) else 1), by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      funext i
      split <;> norm_num⟩
  refine ⟨g, ⟨(ContinuousMap.const _ (OrthonormalFrameB.mk PUnit.unit
      (EuclideanSpace.basisFun _ ℝ)), fun _ => ∅), (isSmoothing_emptyDatum_iff 2 0 _ _).2 rfl⟩,
    rfl, EuclideanSpace.basisFun_apply _ ℝ _, ?_⟩
  show rotateBasis g (EuclideanSpace.basisFun _ ℝ) i₀ = EuclideanSpace.single i₀ (-1)
  rw [rotateBasis_apply, Finset.sum_eq_single i₀]
  · ext i
    rw [show g.1 i₀ i₀ = (-1 : ℝ) from by simp [g, i₀], EuclideanSpace.basisFun_apply]
    by_cases h : i = i₀ <;> simp [h]
  · intro b _ hb
    rw [show g.1 i₀ b = 0 from Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_smul]
  · exact fun h => absurd (Finset.mem_univ i₀) h

end CobordismSingularities.SmoothingSanity
