/-
A strand moved into a zigzag through the cup of a further pair.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Separation
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Braids
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TimeShift

/-!
# The zigzag

An old strand `P` goes once round the others, by way of the arc of the cup, as the radius grows
from `1/3` to `1`: a braid.  Moving its points in the radius alone, by a function of the place
that vanishes near the other strands, makes the zigzag, whose radius is `1/2 + height / 6π`.

## Main definitions and results

* `Lasagna.Cup.zigCurve P β`: the zigzag, parametrised along the direction of `P`.
* `Lasagna.Cup.otherShape P J`: the other strands at their places.
* `Lasagna.Cup.exists_zigzagDiagram`: its diagram has an injective map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna.Cup

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The parameters whose product with `σ` lies between `a` and `b`. -/
def signedIcc (σ a b : ℝ) : Set ℝ := (fun t => σ * t) '' Icc a b

theorem mem_signedIcc {σ a b u : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    u ∈ signedIcc σ a b ↔ σ * u ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases hσ with rfl | rfl <;> simpa using ht
  · intro h
    exact ⟨σ * u, h, by rcases hσ with rfl | rfl <;> simp⟩

theorem signedIcc_union {σ a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    signedIcc σ a b ∪ signedIcc σ b c = signedIcc σ a c := by
  rw [signedIcc, signedIcc, ← image_union, Icc_union_Icc_eq_Icc hab hbc]
  rfl

theorem exists_signedIcc_eq {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hab : a < b) :
    ∃ lo hi, lo < hi ∧ signedIcc σ a b = Icc lo hi ∧
      (lo = σ * a ∧ hi = σ * b ∨ lo = σ * b ∧ hi = σ * a) := by
  rcases hσ with rfl | rfl
  · exact ⟨a, b, hab, by simp [signedIcc], .inl ⟨by ring, by ring⟩⟩
  · exact ⟨-b, -a, by linarith, by simp [signedIcc], .inr ⟨by ring, by ring⟩⟩

variable (P : Strand k)

/-- The zigzag of `P`, parametrised along its direction. -/
def zigCurve (β u : ℝ) : ℝ × ℂ :=
  (1 / 2 + height β (P.direction * u) / (6 * Real.pi), strandPlace P (P.direction * u))

/-- The strands of which `P` alone moves, round the arc. -/
def straightStrand : Strand k → ℝ → ℂ :=
  Function.update (Shape.constPath k) P
    fun ρ => strandPlace P (6 * Real.pi * (ρ - 1 / 2) - Real.pi)

/-- The strands other than `P` at their places. -/
def otherShape (J : Set ℝ) : Shape m :=
  ⋃ a : Strand k, ⋃ _ : a ≠ P, Shape.graph a.1 (Shape.constPath k a) a.direction J

/-- The shape of strands of which `P` alone moves. -/
theorem strands_eq_other (w : Strand k → ℝ → ℂ) (hw : ∀ a, a ≠ P → w a = Shape.constPath k a)
    (J : Set ℝ) :
    Shape.strands k w J = otherShape P J ∪ Shape.graph P.1 (w P) P.direction J := by
  rw [Shape.strands_eq_iUnion, otherShape]
  ext q
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    rcases eq_or_ne a P with rfl | hne
    · exact .inr ha
    · exact .inl ⟨a, hne, by rwa [← hw a hne]⟩
  · rintro (⟨a, hne, ha⟩ | h)
    · exact ⟨a, by rwa [hw a hne]⟩
    · exact ⟨P, h⟩

/-- The velocity of the zigzag. -/
theorem hasDerivAt_zigCurve (β u : ℝ) : HasDerivAt (zigCurve P β)
    (P.direction * deriv (height β) (P.direction * u) / (6 * Real.pi),
      P.direction • deriv (strandPlace P) (P.direction * u)) u := by
  have hs : HasDerivAt (fun u => P.direction * u) P.direction u := by
    simpa using (hasDerivAt_id u).const_mul P.direction
  have h1 := ((((contDiff_height β).differentiable (by simp)) _).hasDerivAt.comp u hs).div_const
    (6 * Real.pi) |>.const_add (1 / 2)
  have h2 := (((contDiff_strandPlace P).differentiable (by simp)) _).hasDerivAt.scomp u hs
  refine (h1.prodMk h2).congr_deriv (Prod.ext ?_ rfl)
  show deriv (height β) (P.direction * u) * P.direction / (6 * Real.pi) = _
  ring

theorem contDiff_zigCurve (β : ℝ) : ContDiff ℝ ∞ (zigCurve P β) :=
  (contDiff_const.add (((contDiff_height β).comp (contDiff_const.mul contDiff_id)).div_const
    _)).prodMk ((contDiff_strandPlace P).comp (contDiff_const.mul contDiff_id))

variable {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16))
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)

theorem deriv_strandPlace_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 16) :
    deriv (strandPlace P) t = deriv (strandPoint P) t := by
  have := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Icc_mem_nhds (show -(Real.pi / 4) < t by linarith)
    (show t < 5 * Real.pi / 4 by linarith)] with x hx using strandPlace_of_mem P hx

include hβ hre in
/-- Where the radius of the zigzag is stationary, its velocity has a real part. -/
theorem zigCurve_re_ne_zero {u : ℝ} (h : (deriv (zigCurve P β) u).1 = 0) :
    (deriv (zigCurve P β) u).2.re ≠ 0 := by
  rw [(hasDerivAt_zigCurve P β u).deriv] at h ⊢
  simp only [div_eq_zero_iff, mul_eq_zero, P.direction_ne_zero, Real.pi_ne_zero, false_or,
    OfNat.ofNat_ne_zero, or_false] at h
  have ht := abs_le_of_deriv_height_nonpos hβ.1 h.le
  simp only [Complex.smul_re, smul_eq_mul, deriv_strandPlace_of_abs_le P (ht.trans hβ.2)]
  exact mul_ne_zero P.direction_ne_zero (hre _ ht)

/-- A graph of the zigzag where it ascends. -/
theorem arc_zigCurve_of_const {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : ∀ t ∈ Icc a b, strandPlace P t = z)
    (hd : ∀ t ∈ Icc a b, 0 < deriv (height β) t) :
    Shape.arc P.1 (zigCurve P β) (signedIcc P.direction a b) =
      Shape.graph P.1 (fun _ => z) P.direction
        (Icc (1 / 2 + height β a / (6 * Real.pi)) (1 / 2 + height β b / (6 * Real.pi))) := by
  obtain ⟨lo, hi, hlt, e, hends⟩ := exists_signedIcc_eq P.direction_eq hab
  have hdH : ∀ u, HasDerivAt (fun u => (zigCurve P β u).1)
      (P.direction * deriv (height β) (P.direction * u) / (6 * Real.pi)) u := fun u =>
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_zigCurve P β u)
  have hmem : ∀ u ∈ Icc lo hi, P.direction * u ∈ Icc a b := fun u hu =>
    (mem_signedIcc P.direction_eq).1 (e ▸ hu)
  rw [e, Shape.arc_eq_graph P.1 ((contDiff_zigCurve P β).differentiable (by simp))
    (H := fun u => (zigCurve P β u).1) (fun u => (hdH u).differentiableAt)
    (differentiable_const z) hlt (fun u hu => Prod.ext rfl (hz _ (hmem u hu))) P.direction_eq
    fun u hu => by
      rw [(hdH u).deriv, mul_div_assoc', ← mul_assoc]
      have := hd _ (hmem u hu)
      rcases P.direction_eq with h | h <;> rw [h] at this ⊢ <;> positivity]
  have hσ : ∀ x, P.direction * (P.direction * x) = x := fun x => by
    rcases P.direction_eq with h | h <;> simp [h]
  have hm : StrictMonoOn (height β) (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (contDiff_height β).continuous.continuousOn fun t ht => hd t (interior_subset ht)
  have hle : 1 / 2 + height β a / (6 * Real.pi) ≤ 1 / 2 + height β b / (6 * Real.pi) := by
    gcongr
    exact (hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab).le
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [zigCurve, hσ]
  · rw [uIcc_of_le hle]
  · rw [uIcc_of_ge hle]

include hβ hre in
/-- **The zigzag with the other strands** has a diagram with an injective map, and does not meet
itself. -/
theorem exists_zigzagDiagram (A : Theory.{v} R N) (T : Knot.Tube L) {h : ℂ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hstep : ∀ t, h (strandPlace P t) = step β t)
    (hzero : ∀ a : Strand k, a.1 = P.1 → ∀ᶠ z in 𝓝 a.point, h z = 0) :
    InjOn (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi)) ∧
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T k),
      (∀ x, (D.ball ()).toFun x = (1 / 3 : ℝ) • x) ∧
      D.surface.HasShape T (otherShape P (Icc (1 / 3) 1) ∪ Shape.arc P.1 (zigCurve P β)
        (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi))) ∧
      Function.Injective (A.totalMap D) := by
  obtain ⟨hβ0, hβ'⟩ := hβ
  have hπ := Real.pi_gt_three
  set W := straightStrand P with hW
  have hWP : W P = fun ρ => strandPlace P (6 * Real.pi * (ρ - 1 / 2) - Real.pi) :=
    Function.update_self ..
  have hWne : ∀ a, a ≠ P → W a = Shape.constPath k a := fun a ha => Function.update_of_ne ha ..
  have hWd : ∀ a, ContDiff ℝ ∞ (W a) := fun a => by
    rcases eq_or_ne a P with rfl | ha
    · rw [hWP]
      exact (contDiff_strandPlace a).comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)
    · rw [hWne a ha]; exact contDiff_const
  have hlow : ∀ a, ∀ ρ : ℝ, ρ < 1 / 2 + 1 / 24 → W a ρ = a.point := fun a ρ hρ => by
    rcases eq_or_ne a P with rfl | ha
    · rw [hWP]
      exact strandPlace_of_outside a (.inl (by nlinarith))
    · rw [hWne a ha]; rfl
  have hW1 : ∀ a, W a 1 = a.point := fun a => by
    rcases eq_or_ne a P with rfl | ha
    · rw [hWP]
      exact strandPlace_of_outside a (.inr (by linarith))
    · rw [hWne a ha]; rfl
  have hWinj : ∀ a b, ∀ ρ : ℝ, a.1 = b.1 → W a ρ = W b ρ → a = b := fun a b ρ hab e => by
    rcases eq_or_ne a P with rfl | ha <;> rcases eq_or_ne b a with hb | hb
    · exact hb.symm
    · rw [hWP, hWne b hb] at e
      exact absurd e (strandPlace_ne a hab.symm hb _)
    · exact hb.symm
    · rcases eq_or_ne b P with rfl | hb'
      · rw [hWP, hWne a ha] at e
        exact absurd e.symm (strandPlace_ne b hab ha _)
      · rw [hWne a ha, hWne b hb'] at e
        exact Strand.point_injective hab e
  have hWball : ∀ a ρ, ‖W a ρ‖ < 1 := fun a ρ => by
    rcases eq_or_ne a P with rfl | ha
    · rw [hWP]; exact norm_strandPlace_lt_one a _
    · rw [hWne a ha]; exact norm_point_lt_one a
  have hbraid : IsBraidPath (1 : CablePerm k) W := ⟨hWd, fun a => ⟨hlow a _ (by norm_num), by
    rw [hW1, CablePerm.onStrands_one]⟩, fun a ρ _ => hWball a ρ, fun a b ρ _ => hWinj a b ρ⟩
  -- the braid and its map
  have hh2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨E, hEb, hE⟩ := Shape.exists_strandDiagram T hh2 W hWd (Equiv.refl _)
    (fun _ => ⟨rfl, rfl⟩) (fun a => hlow a _ (by norm_num)) hW1 fun a b ρ _ => hWinj a b ρ
  obtain ⟨L₀, hL₀b, hrad, hL₀⟩ := exists_radial_hasShape T k
    (r := 2 / 3) ⟨by norm_num, by norm_num⟩
  have hprof := Shape.isProfile_layers (k := k) (l := k) (β := Empty) (r := 1 / 3) (by norm_num)
    W hWd id (fun _ => ⟨rfl, rfl⟩) (fun a => hlow a _ (by norm_num)) hW1
    (fun a b ρ _ => hWinj a b ρ) Empty.elim (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun _ j => j.elim) (fun j => j.elim) fun a => .inl ⟨a, rfl⟩
  have hprofS : Shape.ofCurves (Shape.layerComp Empty.elim)
      (Shape.layerCurves (1 / 3) k W (fun j : Empty => j.elim) (fun j => j.elim) (fun j => j.elim)) =
      Shape.strands k W (Icc (1 / 3) 1) := by
    rw [Shape.ofCurves_layers (by norm_num) (fun j : Empty => j.elim)
      (fun a => (hWd a).differentiable (by simp)) (fun j => j.elim), iUnion_of_empty, union_empty]
  obtain ⟨D₁, hD₁b, hD₁⟩ := hprof.exists_diagram T h3
  rw [hprofS] at hD₁
  have hD₁inj : Function.Injective (A.totalMap D₁) := by
    rw [A.totalMap_comp L₀ E D₁ hL₀b hEb (fun x => by rw [hD₁b]; norm_num) hL₀ hE hD₁ ?_,
      A.totalMap_of_isRadial L₀ hrad, LinearMap.comp_id]
    · exact A.injective_totalMap_strands hbraid hEb hE
    rw [Shape.scale_strands_const k (by norm_num : (0 : ℝ) < 1 / 2),
      show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, mul_one,
      Shape.strands_congr k (w := Shape.constPath k) (w' := W) fun a ρ hρ => by
        filter_upwards [Iio_mem_nhds (show ρ < 1 / 2 + 1 / 24 by linarith [hρ.2])] with x hx
        exact (hlow a x hx).symm,
      union_comm, Shape.strands_Icc_union k (by norm_num) (by norm_num)]
  -- the move
  let Q : Set (ℝ × ℂ) := univ ×ˢ interior {z | h z = 0}
  let K : Set (ℝ × ℂ) := ⋃ a ∈ {a : Strand k | a.1 = P.1}, (fun ρ => (ρ, W a ρ)) '' Icc (1 / 3) 1
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun s q => (q.1 - s / 3 * h q.2, q.2)
  have hK : IsCompact K := (Set.toFinite _).isCompact_biUnion fun a _ =>
    isCompact_Icc.image (continuous_id.prodMk (hWd a).continuous)
  have hQ : ∀ a : Strand k, a.1 = P.1 → ∀ ρ : ℝ, (ρ, a.point) ∈ Q := fun a ha ρ =>
    ⟨trivial, mem_interior_iff_mem_nhds.2 (hzero a ha)⟩
  have hder : ∀ s q, HasFDerivAt (f s) ((ContinuousLinearMap.fst ℝ ℝ ℂ -
      (s / 3) • (fderiv ℝ h q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) q := fun s q =>
    (hasFDerivAt_fst.sub (((hh.differentiable (by simp) q.2).hasFDerivAt.comp q
      hasFDerivAt_snd).const_mul (s / 3))).prodMk hasFDerivAt_snd
  have hWt : ∀ ρ : ℝ, ρ = 1 / 2 + (6 * Real.pi * (ρ - 1 / 2) - Real.pi + Real.pi) /
      (6 * Real.pi) := fun ρ => by field_simp; ring
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ Ioo (1 / 3 : ℝ) 1 ×ˢ univ ∨ y ∈ Q := by
    intro s hs y hy
    simp only [K, mem_iUnion, mem_image] at hy
    obtain ⟨a, ha, ρ, hρ, rfl⟩ := hy
    rcases eq_or_ne a P with rfl | hne
    swap
    · exact .inr (by rw [hWne a hne]; exact hQ a ha ρ)
    rcases eq_or_lt_of_le hρ.1 with e | h1
    · exact .inr (by rw [hlow a ρ (by linarith)]; exact hQ a rfl ρ)
    rcases eq_or_lt_of_le hρ.2 with e | h2
    · exact .inr (by rw [e, hW1]; exact hQ a rfl 1)
    refine .inl ⟨?_, trivial⟩
    set t := 6 * Real.pi * (ρ - 1 / 2) - Real.pi with ht
    obtain ⟨g1, g2⟩ := height_mem hβ0 hβ' (t := t) ⟨by rw [ht]; nlinarith, by rw [ht]; nlinarith⟩
    have e : (f s (ρ, W a ρ)).1 =
        (1 - s) * ρ + s * (1 / 2 + height β t / (6 * Real.pi)) := by
      show ρ - s / 3 * h (W a ρ) = _
      rw [hWP, hstep, height, ← ht]
      have := hWt ρ
      rw [← ht] at this
      rw [sub_div, show (2 * Real.pi * step β t) / (6 * Real.pi) = step β t / 3 by
        field_simp; ring]
      clear_value t
      linear_combination s * this
    rw [e]
    refine (convex_Ioo (1 / 3 : ℝ) 1) ⟨h1, h2⟩ ⟨?_, ?_⟩ (by linarith [hs.2]) hs.1 (by ring) <;>
      have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
    · rw [← sub_lt_iff_lt_add', lt_div_iff₀ h6]; linarith
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ h6]; linarith
  obtain ⟨Θ, τf, hΘ, -, -, -, hτ1, hτ, hev⟩ := Manifold.exists_supportedFamily_extending hK isOpen_univ
    (subset_univ _) (f := f)
    (((contDiff_fst.comp contDiff_snd).sub ((contDiff_fst.div_const 3).mul
      (hh.comp (contDiff_snd.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
    (fun y _ => by simp [f]) (O := Ioo (1 / 3 : ℝ) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
    (V := Q) (isOpen_univ.prod isOpen_interior)
    (fun s y hy => Prod.ext (by
      have : y.2 ∈ {z | h z = 0} := interior_subset hy.1.2
      simp only [mem_ofPred_eq] at this
      simp [f, this]) rfl)
    (fun s _ x _ y _ e => by
      have e2 : x.2 = y.2 := (congrArg Prod.snd e :)
      have e1 : x.1 - s / 3 * h x.2 = y.1 - s / 3 * h y.2 := congrArg Prod.fst e
      rw [e2] at e1
      exact Prod.ext (by linarith) e2)
    (fun s _ y _ => by
      rw [(hder s y).fderiv]
      refine ⟨fun u v e => ?_, fun v => ⟨(v.1 + s / 3 * fderiv ℝ h y.2 v.2, v.2), ?_⟩⟩
      · simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq,
          ContinuousLinearMap.coe_snd'] at e
        obtain ⟨e1, e2⟩ := e
        simp [e2] at e1
        exact Prod.ext e1 e2
      · simp)
    hmaps
  have hΘK : ∀ y ∈ K, ∀ t, Θ t =ᶠ[𝓝 y] f (τf t) := fun y hy t =>
    (hev.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => hz t
  let F : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun j => if j = P.1 then Θ else fun _ p => p
  have hF : ∀ j, Manifold.IsSupportedFamily (Ioo (1 / 3 : ℝ) 1 ×ˢ univ) (F j) := fun j => by
    by_cases hj : j = P.1
    · simpa [F, hj] using hΘ
    · simpa [F, hj] using Manifold.IsSupportedFamily.refl _
  have hmemK : ∀ a : Strand k, a.1 = P.1 → ∀ ρ ∈ Icc (1 / 3 : ℝ) 1, (ρ, W a ρ) ∈ K :=
    fun a ha ρ hρ => mem_iUnion₂.2 ⟨a, ha, ρ, hρ, rfl⟩
  have hfix : ∀ a : Strand k, a ≠ P → ∀ ρ ∈ Icc (1 / 3 : ℝ) 1, ∀ t,
      F a.1 t =ᶠ[𝓝 (ρ, a.point)] id := fun a hne ρ hρ t => by
    by_cases ha : a.1 = P.1
    · have hy := hmemK a ha ρ hρ
      rw [hWne a hne] at hy
      have h1 : Θ t =ᶠ[𝓝 (ρ, a.point)] f (τf t) := hΘK _ hy t
      simp only [F, ha, if_true]
      refine h1.trans ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (show ∀ᶠ z in 𝓝 ((ρ, a.point) : ℝ × ℂ).2, h z = 0 from hzero a ha)] with q hq
      simp [f, hq]
    · exact Eventually.of_forall fun q => by simp [F, ha]
  have hI : ∀ t j p v, (j, p, v) ∈ Shape.strands k W (Icc (1 / 3) 1) →
      (fderiv ℝ (F j t) p v).1 = 0 → (fderiv ℝ (F j t) p v).2.re ≠ 0 := by
    intro t j p v ⟨a, ρ, hρ, c, hc, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rcases eq_or_ne a P with rfl | hne
    swap
    · intro h0
      simp only [hWne a hne, Shape.constPath] at h0
      rw [(hfix a hne ρ hρ t).fderiv_eq, fderiv_id] at h0
      simp [a.direction_ne_zero, hc.ne'] at h0
    have hd : HasDerivAt (W a) ((6 * Real.pi) •
        deriv (strandPlace a) (6 * Real.pi * (ρ - 1 / 2) - Real.pi)) ρ := by
      rw [hWP]
      have hi : HasDerivAt (fun x : ℝ => 6 * Real.pi * (x - 1 / 2) - Real.pi) (6 * Real.pi) ρ := by
        have h1 := (((hasDerivAt_id' ρ).sub_const (1 / 2)).const_mul (6 * Real.pi)).sub_const
          Real.pi
        rwa [mul_one] at h1
      exact (((contDiff_strandPlace a).differentiable (by simp)) _).hasDerivAt.scomp ρ hi
    set s := 6 * Real.pi * (ρ - 1 / 2) - Real.pi
    have hchain : fderiv ℝ h (strandPlace a s) (deriv (strandPlace a) s) = deriv (step β) s := by
      have h1 := ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (((contDiff_strandPlace a).differentiable (by simp)) s).hasDerivAt)
      rw [show h ∘ strandPlace a = step β from funext hstep] at h1
      exact h1.deriv.symm
    have hy := hmemK a rfl ρ hρ
    rw [show F a.1 t = Θ t by simp [F], (hΘK _ hy t).fderiv_eq, (hder _ _).fderiv]
    have hWs : W a ρ = strandPlace a s := by rw [hWP]
    simp only [ContinuousLinearMap.prod_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
      hd.deriv, hWs, map_smul, hchain, smul_eq_mul]
    intro h0
    have h1 : c * a.direction * (1 - τf t * 2 * Real.pi * deriv (step β) s) = 0 := by
      linear_combination h0
    rw [mul_eq_zero, or_iff_right (mul_ne_zero hc.ne' a.direction_ne_zero)] at h1
    have hpos : 0 < deriv (step β) s := by
      by_contra hle
      rw [not_lt] at hle
      have h2 : 0 ≤ τf t := by
        exact (hτ t).1
      nlinarith [mul_nonneg (mul_nonneg h2 Real.pi_pos.le) (neg_nonneg.2 hle)]
    have hs := abs_le_of_deriv_step_pos hβ0 hpos
    rw [deriv_strandPlace_of_abs_le a (hs.trans hβ')]
    simp only [Complex.smul_re, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hc.ne' a.direction_ne_zero)
      (mul_ne_zero (by positivity) (hre _ hs))
  obtain ⟨hmov, hmovS⟩ := hprof.map hF 1 fun j p v hS => hI 1 j p v (hprofS ▸ hS)
  -- the straight curve and its image
  let S₁ : ℝ → ℝ × ℂ := fun u =>
    (1 / 2 + (P.direction * u + Real.pi) / (6 * Real.pi), strandPlace P (P.direction * u))
  have hS₁d : Differentiable ℝ S₁ := ((contDiff_const.add (((contDiff_const.mul contDiff_id).add
    contDiff_const).div_const _)).prodMk ((contDiff_strandPlace P).comp
      (contDiff_const.mul contDiff_id))).differentiable (by simp)
  have hS₁K : ∀ u ∈ signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi),
      S₁ u ∈ K ∧ Θ 1 (S₁ u) = zigCurve P β u := by
    intro u hu
    rw [mem_signedIcc P.direction_eq] at hu
    set t := P.direction * u
    have hρ : 1 / 2 + (t + Real.pi) / (6 * Real.pi) ∈ Icc (1 / 3 : ℝ) 1 := by
      have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
      constructor
      · rw [← sub_le_iff_le_add', le_div_iff₀ h6]; linarith [hu.1]
      · rw [← le_sub_iff_add_le', div_le_iff₀ h6]; linarith [hu.2]
    have hmem : S₁ u ∈ K := by
      have := hmemK P rfl _ hρ
      simp only [hWP] at this
      rwa [show 6 * Real.pi * (1 / 2 + (t + Real.pi) / (6 * Real.pi) - 1 / 2) - Real.pi = t by
        field_simp; ring] at this
    refine ⟨hmem, ?_⟩
    rw [(hΘK _ hmem 1).self_of_nhds, hτ1]
    refine Prod.ext ?_ rfl
    show 1 / 2 + (t + Real.pi) / (6 * Real.pi) - 1 / 3 * h (strandPlace P t) = _
    rw [hstep, zigCurve, height]
    field_simp
    ring
  refine ⟨fun u hu v hv e => ?_, ?_⟩
  · rw [← (hS₁K u hu).2, ← (hS₁K v hv).2] at e
    have e' := congrArg Prod.fst ((hΘ.bijective 1).1 e)
    simp only [S₁, add_right_inj, div_left_inj' (by positivity : (6 : ℝ) * Real.pi ≠ 0),
      add_left_inj] at e'
    exact mul_left_cancel₀ P.direction_ne_zero e'
  obtain ⟨D, hDb, hD⟩ := hmov.exists_diagram T h3
  rw [hmovS, hprofS] at hD
  refine ⟨D, hDb, ?_, ?_⟩
  · suffices e : Shape.map (fun j => F j 1) (Shape.strands k W (Icc (1 / 3) 1)) =
        otherShape P (Icc (1 / 3) 1) ∪ Shape.arc P.1 (zigCurve P β)
          (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi)) by rwa [e] at hD
    rw [strands_eq_other P W hWne, Shape.map, image_union]
    refine congrArg₂ (· ∪ ·) (Shape.map_eq_self (Φ := fun j => F j 1) ?_) ?_
    · intro j p v hq
      simp only [otherShape, mem_iUnion] at hq
      obtain ⟨a, hne, ρ, hρ, c, -, e⟩ := hq
      simp only [Prod.mk.injEq, Shape.constPath] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact hfix a hne ρ hρ 1
    · obtain ⟨lo, hi, hlt, e, hends⟩ :=
        exists_signedIcc_eq (a := -(2 * Real.pi)) (b := 2 * Real.pi) P.direction_eq (by linarith)
      show Shape.map (fun j => F j 1) _ = _
      have hdS : ∀ u, HasDerivAt (fun u => (S₁ u).1) (P.direction / (6 * Real.pi)) u := fun u => by
        have := ((((hasDerivAt_id u).const_mul P.direction).add_const Real.pi).div_const
          (6 * Real.pi)).const_add (1 / 2)
        simpa [S₁] using this
      have hgr : Shape.arc P.1 S₁ (Icc lo hi) =
          Shape.graph P.1 (W P) P.direction (Icc (1 / 3) 1) := by
        rw [Shape.arc_eq_graph P.1 hS₁d (H := fun u => (S₁ u).1)
          (fun u => (hdS u).differentiableAt) ((hWd P).differentiable (by simp)) hlt
          (fun u _ => by
            rw [hWP]
            refine Prod.ext rfl (congrArg (strandPlace P) ?_)
            show P.direction * u = _
            simp only [S₁]
            field_simp
            ring)
          P.direction_eq fun u _ => by
            rw [(hdS u).deriv, ← mul_div_assoc]
            rcases P.direction_eq with h | h <;> rw [h] <;> norm_num <;> positivity]
        have hσ : ∀ x, P.direction * (P.direction * x) = x := fun x => by
          rcases P.direction_eq with h | h <;> simp [h]
        have e1 : 1 / 2 + (-(2 * Real.pi) + Real.pi) / (6 * Real.pi) = 1 / 3 := by field_simp; ring
        have e2 : 1 / 2 + (2 * Real.pi + Real.pi) / (6 * Real.pi) = 1 := by field_simp; ring
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [S₁, hσ, e1, e2]
        · rw [uIcc_of_le (by norm_num)]
        · rw [uIcc_of_ge (by norm_num)]
      rw [← hgr, Shape.map_arc _ _ _ _ (((hF P.1).contDiff 1).differentiable (by simp)) hS₁d, e]
      refine Shape.arc_congr P.1 ((((hF P.1).contDiff 1).differentiable (by simp)).comp hS₁d)
        ((contDiff_zigCurve P β).differentiable (by simp)) hlt fun u hu => ?_
      simpa [F] using (hS₁K u (e ▸ hu)).2
  · rw [A.totalMap_eq_of_shapeMove D₁ D (by norm_num) hD₁b hDb hD₁ hD hF rfl
      (fun j p v hS => (hprof.pos_and_re (by norm_num) (hprofS ▸ hS)).1)
      fun t _ j p v hS => hI t j p v hS]
    exact hD₁inj

end Lasagna.Cup

end
