/-
The flows of a good handle reach every direction that keeps its commutator.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.GoodBridge
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The flows of a good handle

Let families of flows of tuples of matrices twist the entry `a` by the fields at the entry `b`
and the entry `b` by the fields at the entry `a`.  One time of a flow of `b` moves `b` to any
`b exp x`, `x` fixed by a regular `a`; the velocities of the flows of `a` there, brought back, keep
the commutator and have as first components the vectors fixed by the values `b exp x`.  So at a
good handle the velocities along words span the kernel of the linearised commutator.

## Main results

* `Goldman.CompactErgodicity.Orbit.mem_reach_of_good`
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open NormedSpace (exp)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [FiniteDimensional ℝ E] in
/-- The velocities of two curves with constant commutator are in the kernel of its
linearisation. -/
theorem commutator_velocity_eq_zero {x y : ℝ → G}
    (hx : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ x 0) (hy : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ y 0) {k : G}
    (h : ∀ s, ⁅x s, y s⁆ = k) :
    rightLogDeriv 𝓘(ℝ, E) x 0 1 -
        chartAd 𝓘(ℝ, E) (x 0 * y 0 * (x 0)⁻¹) (rightLogDeriv 𝓘(ℝ, E) x 0 1) +
      (chartAd 𝓘(ℝ, E) (x 0) (rightLogDeriv 𝓘(ℝ, E) y 0 1) -
        chartAd 𝓘(ℝ, E) ⁅x 0, y 0⁆ (rightLogDeriv 𝓘(ℝ, E) y 0 1)) = 0 := by
  have hinv : ∀ {z : ℝ → G}, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ z 0 →
      rightLogDeriv 𝓘(ℝ, E) (fun s => (z s)⁻¹) 0 1 =
        -chartAd 𝓘(ℝ, E) (z 0)⁻¹ (rightLogDeriv 𝓘(ℝ, E) z 0 1) := fun {z} hz => by
    have h1 := rightLogDeriv_mul 𝓘(ℝ, E) hz.inv hz
    simp only [inv_mul_cancel, rightLogDeriv_const] at h1
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h1.symm (1 : ℝ))
  have h1 : rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s * (x s)⁻¹ * (y s)⁻¹) 0 1 =
      rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s * (x s)⁻¹) 0 1 +
        chartAd 𝓘(ℝ, E) (x 0 * y 0 * (x 0)⁻¹) (rightLogDeriv 𝓘(ℝ, E) (fun s => (y s)⁻¹) 0 1) :=
    DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) ((hx.mul hy).mul hx.inv) hy.inv) (1 : ℝ)
  have h2 : rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s * (x s)⁻¹) 0 1 =
      rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s) 0 1 +
        chartAd 𝓘(ℝ, E) (x 0 * y 0) (rightLogDeriv 𝓘(ℝ, E) (fun s => (x s)⁻¹) 0 1) :=
    DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) (hx.mul hy) hx.inv) (1 : ℝ)
  have h3 : rightLogDeriv 𝓘(ℝ, E) (fun s => x s * y s) 0 1 = rightLogDeriv 𝓘(ℝ, E) x 0 1 +
      chartAd 𝓘(ℝ, E) (x 0) (rightLogDeriv 𝓘(ℝ, E) y 0 1) :=
    DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) hx hy) (1 : ℝ)
  have hconst : (fun s => x s * y s * (x s)⁻¹ * (y s)⁻¹) = fun _ => k :=
    funext fun s => by rw [← commutatorElement_def, h]
  have hAA : ∀ (g g' : G) (v : E), chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) g' v) =
      chartAd 𝓘(ℝ, E) (g * g') v := fun g g' v => by rw [chartAd_mul]; rfl
  rw [hconst, rightLogDeriv_const, h2, h3, hinv hx, hinv hy, map_neg, map_neg,
    hAA (x 0 * y 0) (x 0)⁻¹, hAA (x 0 * y 0 * (x 0)⁻¹) (y 0)⁻¹, ← commutatorElement_def] at h1
  rw [h] at h1 ⊢
  simp only [zero_apply] at h1
  rw [h1]
  abel

variable [T2Space G] [CompactSpace G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  {K : Type*} [Fintype K] [DecidableEq K] {κ : Type*}
  {φ : κ → ℝ → (K → Matrix (Fin N) (Fin N) ℂ) → K → Matrix (Fin N) (Fin N) ℂ}

/-- **The flows of a good handle.**  At a tuple with a good handle `(a, b)` at the entries
`ka`, `kb` the velocities along words span every direction that keeps the commutator of the
handle and fixes the other entries. -/
theorem mem_reach_of_good (hι : Continuous ι) (hinj : Injective ι) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    {F : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E} (hFan : AnalyticOnNhd ℝ F univ)
    (hFfix : ∀ k w, chartAd 𝓘(ℝ, E) k (F (ι k) w) = F (ι k) w)
    {ka kb : K} (hne : ka ≠ kb) {qa qb : E → κ}
    (hqa : ∀ w t y, φ (qa w) t y =
      update y ka (y ka * exp (t • repDeriv (E := E) ι (F (y kb) w))))
    (hqb : ∀ w t y, φ (qb w) t y =
      update y kb (y kb * exp (t • repDeriv (E := E) ι (F (y ka) w))))
    {x : K → Matrix (Fin N) (Fin N) ℂ} {a b : G} (hxa : x ka = ι a) (hxb : x kb = ι b)
    (hFspan : ∀ y, chartAd 𝓘(ℝ, E) a y = y → ∃ w, F (ι a) w = y)
    (hgood : ∀ c, (∀ v, chartAd 𝓘(ℝ, E) a v = v → ∀ k, ι k = exp (repDeriv ι v) →
        ∀ w, Bc c (F (ι (b * k)) w) = 0) →
      ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h)
    {ξ η : E} (hker : ξ - chartAd 𝓘(ℝ, E) (a * b * a⁻¹) ξ +
      (chartAd 𝓘(ℝ, E) a η - chartAd 𝓘(ℝ, E) ⁅a, b⁆ η) = 0) :
    Pi.single ka (repDeriv ι ξ * ι a) + Pi.single kb (repDeriv ι η * ι b) ∈
      Submodule.span ℝ (range fun q : List (κ × ℝ) × κ =>
        fderiv ℝ
          (fun y : K → Matrix (Fin N) (Fin N) ℂ =>
            ((q.1.reverse.map fun r => (r.1, -r.2))).foldr (fun r y => φ r.1 r.2 y) y)
          (q.1.foldr (fun r y => φ r.1 r.2 y) x)
          (deriv (fun t => φ q.2 t (q.1.foldr (fun r y => φ r.1 r.2 y) x)) 0)) := by
  let move : List (κ × ℝ) → (K → Matrix (Fin N) (Fin N) ℂ) → K → Matrix (Fin N) (Fin N) ℂ :=
    fun w y => w.foldr (fun r y => φ r.1 r.2 y) y
  let back : List (κ × ℝ) → List (κ × ℝ) := fun w => w.reverse.map fun r => (r.1, -r.2)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨ex, hex, hexs, hex0, -, hexadd, hexcomm, -⟩ :=
    exists_smooth_exponential (E := E) hι hinj
  set D := repDeriv (E := E) ι with hD
  have hAdD : ∀ k v, D (chartAd 𝓘(ℝ, E) k v) * ι k = ι k * D v := fun k v => by
    rw [hD, repDeriv_chartAd hι, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hexp : ∀ (A' V : Matrix (Fin N) (Fin N) ℂ),
      HasDerivAt (fun t : ℝ => A' * exp (t • V)) (A' * V) 0 := fun A' V => by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℝ) V (0 : ℝ)).const_mul A'
  have hupd : ∀ (y : K → Matrix (Fin N) (Fin N) ℂ) (k : K) (f : ℝ → Matrix (Fin N) (Fin N) ℂ)
      (f' : Matrix (Fin N) (Fin N) ℂ), HasDerivAt f f' 0 →
      HasDerivAt (fun t => update y k (f t)) (Pi.single k f') 0 := fun y k f f' hf =>
    hasDerivAt_pi.2 fun j => by
      rcases eq_or_ne j k with rfl | hj
      · simpa using hf
      · simpa [hj] using hasDerivAt_const (0 : ℝ) (y j)
  -- the span, read as velocities at the handle
  let ρ : Representation ℝ G E :=
    { toFun := fun k => (chartAd 𝓘(ℝ, E) k).toLinearMap
      map_one' := by ext z; simp [chartAd_one]
      map_mul' := fun a b => by ext z; simp [chartAd_mul] }
  let emb : E × E →ₗ[ℝ] K → Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun p => Pi.single ka (D p.1 * ι a) + Pi.single kb (D p.2 * ι b)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Pi.single_add]
        abel
      map_smul' := fun t p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, Pi.single_smul,
          RingHom.id_apply, smul_add] }
  set S := Submodule.span ℝ (range fun q : List (κ × ℝ) × κ =>
    fderiv ℝ (move (back q.1)) (move q.1 x) (deriv (fun t => φ q.2 t (move q.1 x)) 0))
  let L : Submodule ℝ (E × E) := S.comap emb ⊓ LinearMap.ker (handleMap ρ a b)
  have hmem : ∀ {p}, p ∈ LinearMap.ker (handleMap ρ a b) ↔
      p.1 - chartAd 𝓘(ℝ, E) (a * b * a⁻¹) p.1 +
        (chartAd 𝓘(ℝ, E) a p.2 - chartAd 𝓘(ℝ, E) ⁅a, b⁆ p.2) = 0 := fun {p} => Iff.rfl
  let Bl : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun a b => Bc a b) (by simp) (by simp) (by simp) (by simp)
  suffices L = LinearMap.ker (handleMap ρ a b) from
    ((this ▸ hmem.2 hker : (ξ, η) ∈ L)).1
  refine eq_ker_handleMap_of_good (B := Bl) hB ⟨hsym⟩ hpos inf_le_right (fun v hv => ?_)
    (S := {Y | ∃ v, chartAd 𝓘(ℝ, E) a v = v ∧ ∃ k, ι k = exp (D v) ∧
      ∃ w, F (ι (b * k)) w = Y})
    ?_ fun c hc => hgood c fun v hv k hk w => hc _ ⟨v, hv, k, hk, w, rfl⟩
  · -- the velocity of the flow of `b`
    change chartAd 𝓘(ℝ, E) a v = v at hv
    obtain ⟨w, hw⟩ := hFspan v hv
    have h : HasDerivAt (fun t => φ (qb w) t x)
        (Pi.single kb (D (chartAd 𝓘(ℝ, E) b v) * ι b)) 0 := by
      simp only [hqb, hxa, hxb, hw, hAdD]
      exact hupd _ _ _ _ (hexp _ _)
    refine ⟨Submodule.subset_span ⟨([], qb w), ?_⟩, hmem.2 ?_⟩
    · show fderiv ℝ (fun y => y) x (deriv (fun t => φ (qb w) t x) 0) = emb (0, _)
      rw [fderiv_fun_id, h.deriv]
      simp [emb]
      rfl
    · change 0 - chartAd 𝓘(ℝ, E) (a * b * a⁻¹) 0 + (chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) b v) -
        chartAd 𝓘(ℝ, E) ⁅a, b⁆ (chartAd 𝓘(ℝ, E) b v)) = 0
      have hv' : chartAd 𝓘(ℝ, E) a⁻¹ v = v := by
        conv_lhs => rw [← hv]
        rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel, chartAd_one]
        rfl
      rw [← ContinuousLinearMap.comp_apply (chartAd 𝓘(ℝ, E) ⁅a, b⁆), ← chartAd_mul,
        show ⁅a, b⁆ * b = a * b * a⁻¹ by rw [commutatorElement_def]; group]
      simp only [chartAd_mul, ContinuousLinearMap.comp_apply, hv']
      simp
  · -- a velocity of the flow of `a`, brought back
    rintro Y ⟨v, hv, k, hk, w', hY⟩
    obtain ⟨w, hw⟩ := hFspan v hv
    let x₁ : K → Matrix (Fin N) (Fin N) ℂ := update x kb (ι (b * k))
    have hx₁ : φ (qb w) 1 x = x₁ := by
      simp only [hqb, hxa, hxb, hw, one_smul, x₁, map_mul, hk]
    let cu : ℝ → G := fun s => a * ex (s • Y)
    let cv : ℝ → G := fun s => b * k * ex ((-1 : ℝ) • F (ι (cu s)) w)
    have hcu0 : cu 0 = a := by simp [cu, hex0]
    have hka : ex v = k := hinj (by rw [hex, hk])
    have hcv0 : cv 0 = b := by
      have h1 := hexadd 1 (-1) v
      rw [add_neg_cancel, zero_smul, hex0, one_smul, hka] at h1
      simp only [cv, hcu0, hw, mul_assoc, ← h1, mul_one]
    have hcus : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ cu :=
      contMDiff_const.mul (hexs.comp (contDiff_id.smul contDiff_const).contMDiff)
    have hcvs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ cv 0 := by
      refine contMDiffAt_const.mul (hexs.contMDiffAt.comp (0 : ℝ) (ContDiffAt.contMDiffAt ?_))
      have h1 : (fun s : ℝ => ι (cu s)) = fun s => ι a * exp (s • D Y) :=
        funext fun s => by simp [cu, hex, D]
      have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => ι (cu s)) 0 := by
        rw [h1]
        exact contDiffAt_const.mul ((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp _
          (contDiffAt_id.smul contDiffAt_const))
      exact contDiffAt_const.smul
        (((hFan _ (mem_univ _)).contDiffAt.comp _ h2).clm_apply contDiffAt_const)
    set ru := rightLogDeriv 𝓘(ℝ, E) cu 0 1
    set rv := rightLogDeriv 𝓘(ℝ, E) cv 0 1
    have hdu : HasDerivAt (fun s => ι (cu s)) (D ru * ι a) 0 :=
      hcu0 ▸ (hasFDerivAt_rep_comp_right hι hcus.contMDiffAt).hasDerivAt
    have hdv : HasDerivAt (fun s => ι (cv s)) (D rv * ι b) 0 :=
      hcv0 ▸ (hasFDerivAt_rep_comp_right hι hcvs).hasDerivAt
    have hdu' : HasDerivAt (fun s => ι (cu s)) (ι a * D Y) 0 := by
      simpa [cu, hex, D] using hexp (ι a) (D Y)
    have hru : ru = chartAd 𝓘(ℝ, E) a Y := by
      refine repDeriv_injective hι hinj ?_
      have h1 : D ru * ι a = D (chartAd 𝓘(ℝ, E) a Y) * ι a :=
        (hdu.unique hdu').trans (hAdD a Y).symm
      have h2 := congrArg (· * ι a⁻¹) h1
      simpa [mul_assoc, ← map_mul] using h2
    -- the commutator is constant along the curves
    have hfixY : chartAd 𝓘(ℝ, E) (b * k) Y = Y := hY ▸ hFfix (b * k) w'
    have hcomm : ∀ s, ⁅cu s, cv s⁆ = ⁅a, b⁆ := fun s => by
      have c1 : Commute (ex (s • Y)) (b * k) :=
        (hexcomm _ _ (by rw [map_smul, hfixY])).symm
      have c2 : Commute (cu s) (ex ((-1 : ℝ) • F (ι (cu s)) w)) :=
        hexcomm _ _ (by rw [map_smul, hFfix])
      have c3 : Commute a k := hka ▸ hexcomm _ _ hv
      calc ⁅cu s, cv s⁆ = cu s * (b * k) * (ex ((-1 : ℝ) • F (ι (cu s)) w) * (cu s)⁻¹) *
            ((ex ((-1 : ℝ) • F (ι (cu s)) w))⁻¹ * (b * k)⁻¹) := by
            simp only [cv, commutatorElement_def]; group
        _ = cu s * (b * k) * (cu s)⁻¹ * (b * k)⁻¹ := by rw [← c2.inv_left.eq]; group
        _ = a * (ex (s • Y) * (b * k)) * (ex (s • Y))⁻¹ * a⁻¹ * (b * k)⁻¹ := by
            simp only [cu]; group
        _ = a * b * (k * a⁻¹) * k⁻¹ * b⁻¹ := by rw [c1.eq]; group
        _ = ⁅a, b⁆ := by rw [← c3.inv_left.eq, commutatorElement_def]; group
    have hrel := commutator_velocity_eq_zero hcus.contMDiffAt hcvs hcomm
    rw [hcu0, hcv0] at hrel
    refine ⟨(ru, rv), ⟨?_, hmem.2 hrel⟩, hru⟩
    -- the derivative of the flow back
    let q := [(qb w, (1 : ℝ))]
    have hq : move q x = x₁ := hx₁
    have hvel : HasDerivAt (fun t => φ (qa w') t x₁) (Pi.single ka (ι a * D Y)) 0 := by
      simp only [hqa, x₁, update_self, update_of_ne hne, hxa, hY]
      exact hupd _ _ _ _ (hexp _ _)
    have hback : DifferentiableAt ℝ (move (back q)) x₁ := by
      have h : move (back q) = fun y => update y kb (y kb * exp ((-1 : ℝ) • D (F (y ka) w))) :=
        funext fun y => by simp [move, back, q, hqb, D]
      rw [h]
      refine differentiableAt_pi.2 fun j => ?_
      rcases eq_or_ne j kb with rfl | hj
      · simp only [update_self]
        have hd : DifferentiableAt ℝ (fun y : K → Matrix (Fin N) (Fin N) ℂ => D (F (y ka) w)) x₁ :=
          D.differentiableAt.comp _ (((ContinuousLinearMap.apply ℝ E w).differentiableAt).comp
            _ ((hFan _ (mem_univ _)).differentiableAt.comp _ (differentiableAt_apply ka _)))
        exact (differentiableAt_apply _ _).mul ((NormedSpace.exp_analytic (𝕂 := ℝ)
          _).differentiableAt.comp _ (hd.const_smul (-1 : ℝ)))
      · simp only [update_of_ne hj]
        exact differentiableAt_apply _ _
    have hcurve : HasDerivAt (fun s => update (update x ka (ι (cu s))) kb (ι (cv s)))
        (emb (ru, rv)) 0 :=
      hasDerivAt_pi.2 fun j => by
        rcases eq_or_ne j kb with rfl | hj
        · simpa [emb, hne.symm] using hdv
        rcases eq_or_ne j ka with rfl | hj'
        · simpa [emb, hj] using hdu
        · simpa [emb, hj, hj'] using hasDerivAt_const (0 : ℝ) (x j)
    have hline : HasDerivAt (fun s => update x₁ ka (ι (cu s))) (Pi.single ka (ι a * D Y)) 0 :=
      hupd _ _ _ _ hdu'
    have heq : ∀ s, move (back q) (update x₁ ka (ι (cu s))) =
        update (update x ka (ι (cu s))) kb (ι (cv s)) := fun s => by
      simp [move, back, q, hqb, x₁, hne.symm, update_comm hne, cv, map_mul, hex, D, mul_assoc]
    have hchain := hback.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by simp [x₁, hcu0, hne, hxa])
    rw [show move (back q) ∘ (fun s => update x₁ ka (ι (cu s))) =
      fun s => update (update x ka (ι (cu s))) kb (ι (cv s)) from funext heq] at hchain
    refine Submodule.subset_span ⟨(q, qa w'), ?_⟩
    show fderiv ℝ (move (back q)) (move q x) (deriv (fun t => φ (qa w') t (move q x)) 0) = _
    rw [hq, hvel.deriv]
    exact hchain.unique hcurve

end Goldman.CompactErgodicity.Orbit
