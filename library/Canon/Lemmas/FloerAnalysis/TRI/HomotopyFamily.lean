/-
Perturbations of a path of families over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySpace
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAugmentation

/-!
# Paths of families over the triangle and their perturbations

Two families over the triangle with the same paths at the vertices are families of one corner size
and are joined by a path `J τ` of families of that size, constant for `τ ≤ 0` and for `τ ≥ 1`.
Its structure at `(z, τ)` is conjugated by `1 + Σ_j β_j(z, τ) Y_j`, where the finitely many fields
`Y_j` vanish on the closure of `V` and span all endomorphisms near the tori, and `β` is a small
series of bump functions, supported off the ends and in `0 < τ < 1`, with countably many
parameters.  For every value of the parameters this is again such a path with the same two ends,
and it depends continuously on the parameters and on `τ`.

## Main definitions and results

* `FloerAnalysis.TriangleHomotopy.IsPerturbation`: the hypotheses.
* `FloerAnalysis.TriangleHomotopy.member J Y h θ`: the path of the parameters `θ`.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.continuous_member`: continuity.
* `FloerAnalysis.TriangleHomotopy.exists_isPerturbation`: such data exist for any two families.
-/

open Set Filter Function Metric HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

section Analysis

variable {A V W G : Type*} [TopologicalSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of the composites of a smooth function with the graphs of smooth maps that
depend continuously with all derivatives on a parameter are continuous in the parameter and the
point together. -/
theorem continuousOn_iteratedFDerivWithin_graph {β : A → V → W} (hβ : ∀ a, ContDiff ℝ ∞ (β a))
    (hβc : ∀ i : ℕ, Continuous fun b : A × V => iteratedFDeriv ℝ i (β b.1) b.2)
    {g : W × V → G} {S : Set (W × V)} (hS : UniqueDiffOn ℝ S) (hg : ContDiffOn ℝ ∞ g S)
    {s : Set V} (hs : UniqueDiffOn ℝ s) (hmem : ∀ a, ∀ v ∈ s, (β a v, v) ∈ S) (k : ℕ) :
    ContinuousOn (fun b : A × V => iteratedFDerivWithin ℝ k (fun v => g (β b.1 v, v)) s b.2)
      (univ ×ˢ s) := by
  have hf : ∀ a, ContDiff ℝ ∞ fun v => (β a v, v) := fun a => (hβ a).prodMk contDiff_id
  have hfc : ∀ i : ℕ, Continuous fun b : A × V =>
      iteratedFDeriv ℝ i (fun v => (β b.1 v, v)) b.2 := fun i => by
    refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => V) W V).continuous.comp
      ((hβc i).prodMk
        ((contDiff_id.continuous_iteratedFDeriv (n := ∞) (by exact_mod_cast le_top)).comp
          continuous_snd))).congr fun b => ?_
    exact (iteratedFDeriv_prodMk (hβ b.1).contDiffAt contDiffAt_id
      (show ((i : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).symm
  refine ContinuousOn.congr (f := fun b : A × V =>
    (ftaylorSeriesWithin ℝ g S (β b.1 b.2, b.2)).taylorComp
      (ftaylorSeries ℝ (fun v => (β b.1 v, v)) b.2) k) ?_ fun b hb => ?_
  · unfold FormalMultilinearSeries.taylorComp
    refine continuousOn_finsetSum _ fun c _ => ?_
    have hL := (c.compAlongOrderedFinpartitionL ℝ V (W × V) G).continuous_uncurry_of_multilinear
    refine hL.comp_continuousOn
      (ContinuousOn.prodMk ?_ (continuousOn_pi.2 fun i => (hfc _).continuousOn))
    refine (hg.continuousOn_iteratedFDerivWithin (m := c.length) (by exact_mod_cast le_top) hS).comp
      (Continuous.continuousOn ?_) fun b hb => hmem b.1 b.2 hb.2
    exact ((continuous_eval_const (fun _ : Fin 0 => (0 : V))).comp (hfc 0)).congr fun b =>
      iteratedFDeriv_zero_apply _
  · show iteratedFDerivWithin ℝ k (g ∘ fun v => (β b.1 v, v)) s b.2 = _
    rw [iteratedFDerivWithin_comp (f := fun v => (β b.1 v, v)) (n := ∞)
      (hg _ (hmem b.1 b.2 hb.2)) (hf b.1).contDiffAt.contDiffWithinAt
      hS hs hb.2 (fun v hv => hmem b.1 v hv) (by exact_mod_cast le_top)]
    refine congrArg (fun p => FormalMultilinearSeries.taylorComp _ p k) (funext fun i => ?_)
    exact iteratedFDerivWithin_eq_iteratedFDeriv hs
      ((hf b.1).contDiffAt.of_le (by exact_mod_cast le_top)) hb.2

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The same for the slices at a real number: their derivatives are continuous in the parameter,
the number and the point together. -/
theorem continuousOn_iteratedFDerivWithin_graph_slice {β : A → ℝ × Q → W}
    (hβ : ∀ a, ContDiff ℝ ∞ (β a))
    (hβc : ∀ i : ℕ, Continuous fun b : A × (ℝ × Q) => iteratedFDeriv ℝ i (β b.1) b.2)
    {g : W × (ℝ × Q) → G} {S : Set (W × (ℝ × Q))} (hS : UniqueDiffOn ℝ S)
    (hg : ContDiffOn ℝ ∞ g S) {T : Set Q} (hT : UniqueDiffOn ℝ T)
    (hmem : ∀ a, ∀ r : ℝ, ∀ q ∈ T, (β a (r, q), (r, q)) ∈ S) (k : ℕ) :
    ContinuousOn (fun b : (A × ℝ) × Q => iteratedFDerivWithin ℝ k
      (fun q => g (β b.1.1 (b.1.2, q), (b.1.2, q))) T b.2) (univ ×ˢ T) := by
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ T) := uniqueDiffOn_univ.prod hT
  have hjoint := continuousOn_iteratedFDerivWithin_graph hβ hβc hS hg hu
    (fun a v hv => hmem a v.1 v.2 hv.2) k
  refine ((ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin k =>
    ContinuousLinearMap.inr ℝ ℝ Q).continuous.comp_continuousOn
    (hjoint.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
      fun b hb => ⟨mem_univ _, mem_univ _, hb.2⟩)).congr fun b hb => ?_
  exact iteratedFDerivWithin_section uniqueDiffOn_univ hT (F := fun v => g (β b.1.1 v, v))
    (hg.comp ((hβ b.1.1).prodMk contDiff_id).contDiffOn fun v hv => hmem b.1.1 v.1 v.2 hv.2) k
    (mem_univ b.1.2) hb.2

omit [NormedSpace ℝ Q] in
/-- A function that is continuous in a parameter and a point of a compact set together tends,
uniformly on the compact set, to its value at a parameter. -/
theorem tendstoUniformlyOn_of_continuousOn_uncurry {M : Type*} [UniformSpace M] {F : A → Q → M}
    {K : Set Q} (hK : IsCompact K) (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ K)) (a₀ : A) :
    TendstoUniformlyOn F (F a₀) (𝓝 a₀) K := by
  intro u hu
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod hF (mem_univ a₀) (tendsto_swap_uniformity hu)
  rw [nhdsWithin_univ] at hv
  exact mem_of_superset hv fun a ha q hq => hv' a ha q hq

end Analysis

namespace TriangleHomotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a₁ a₂ a₃ : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {m : ℕ}

/-- The open set of `(z, τ)` where a path of families may be perturbed. -/
def support (T : ℝ) : Set (ℂ × ℝ) :=
  (ball 0 1 ∩ offEnds T) ×ˢ Ioo 0 1

/-- It is open. -/
theorem isOpen_support (T : ℝ) : IsOpen (support T) := by
  refine (isOpen_ball.inter ?_).prod isOpen_Ioo
  have h : ∀ a : ℂ, Continuous fun z : ℂ => ‖1 + a * z‖ := fun a => by fun_prop
  have h' : ∀ a : ℂ, Continuous fun z : ℂ => ‖1 - a * z‖ := fun a => by fun_prop
  exact ((isOpen_lt (h _) ((h' _).const_mul _)).inter
    ((isOpen_lt ((h _).comp (continuous_const_mul Complex.I))
      (((h' _).comp (continuous_const_mul Complex.I)).const_mul _)).inter
      (isOpen_lt (h' _) ((h _).const_mul _))) :)

/-- The path of the parameters `θ`: at `τ` and at the point `z` the structure of `J τ` conjugated
by `1 + Σ β_j Y_j` with `β` the value of the series at `(z, τ)`. -/
def member (J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (h : ℕ → ℂ × ℝ → ℝ) (θ : ℕ → Fin m → ℝ) (τ : ℝ) :
    Family (Fin d → ℂ) (SymmetricProductSpace S d) :=
  fun z x => perturbed Y (series h θ (z, τ)) (J τ z) x

/-- The data of a space of perturbations of the path `J` of families of corner size `T`: a smooth
path, constant for `τ ≤ 0` and for `τ ≥ 1`, fields that vanish on the closure of `V` and span on
the open set `O`, and bump functions small enough for taming. -/
structure IsPerturbation (a₁ a₂ a₃ : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (T : ℝ) (J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (δ : ℝ) (h : ℕ → ℂ × ℝ → ℝ) (O : Set (SymmetricProductSpace S d)) : Prop where
  isTriangleFamily : ∀ τ, IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T (J τ)
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞
    (fun v : ℝ × (ℂ × (Fin d → ℂ)) => familyCoefficients (J v.1) x₀ v.2)
    (univ ×ˢ familyDomain (Fin d → ℂ) x₀)
  eq_bot : ∀ τ ≤ 0, EqOn (J τ) (J 0) puncturedTriangle
  eq_top : ∀ τ, 1 ≤ τ → EqOn (J τ) (J 1) puncturedTriangle
  bumps : IsBumpFamily (support T) δ h
  contDiffOn_field : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  field_eq_zero : ∀ i, ∀ x ∈ closure V, Y i 0 x = 0
  isOpen : IsOpen O
  span : ∀ x ∈ O, ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∃ α : Fin m → ℝ,
    ∑ i, α i • (Y i 0 x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = L
  isInvertible : ∀ β : Fin m → ℝ, ‖β‖ < 2 * δ → ∀ x, (conjugator Y β x).IsInvertible
  tame : ∀ β : Fin m → ℝ, ‖β‖ < 2 * δ → ∀ q ∈ support T,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => perturbed Y β (J q.2 q.1)
  delta_pos : 0 < δ

/-- The families of a path with smooth coefficients act smoothly on the tangent bundle. -/
theorem contMDiffOn_of_path {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ x₀, ContDiffOn ℝ ∞
      (fun v : ℝ × (ℂ × (Fin d → ℂ)) => familyCoefficients (J v.1) x₀ v.2)
      (univ ×ˢ familyDomain (Fin d → ℂ) x₀)) (τ : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, J τ a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (puncturedTriangle ×ˢ univ) := by
  refine Scaling.contMDiffOn_of_coefficients_param (P := ℂ) (s := puncturedTriangle) (J := J τ)
    fun x₀ => ?_
  have hi : ContDiff ℝ ∞ fun q : ℂ × (Fin d → ℂ) => (τ, q) := contDiff_const.prodMk contDiff_id
  exact ((hJ x₀).comp hi.contDiffOn fun q hq => ⟨mem_univ τ, hq⟩ :)

namespace IsPerturbation

variable {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace S d)}
  (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O) (θ : ℕ → Fin m → ℝ)

include H

/-- The series is small. -/
theorem norm_series_lt (q : ℂ × ℝ) : ‖series h θ q‖ < 2 * δ :=
  (H.bumps.norm_series_le θ q).trans_lt (by linarith [H.delta_pos])

/-- The automorphisms of a member are invertible. -/
theorem isInvertible_series (q : ℂ × ℝ) (x : SymmetricProductSpace S d) :
    (conjugator Y (series h θ q) x).IsInvertible :=
  H.isInvertible _ (H.norm_series_lt θ q) x

/-- Off the support of the series a member is the unperturbed path. -/
theorem member_eq_self {z : ℂ} {τ : ℝ} (hq : (z, τ) ∉ support T) :
    member J Y h θ τ z = J τ z :=
  funext fun _ => perturbed_eq_self fun i =>
    Or.inl (congrFun (H.bumps.series_eq_zero θ hq) i)

/-- For `τ ≤ 0` and for `τ ≥ 1` a member is the unperturbed path. -/
theorem member_eq_of_notMem {τ : ℝ} (hτ : τ ∉ Ioo (0 : ℝ) 1) : member J Y h θ τ = J τ :=
  funext fun _ => H.member_eq_self θ fun hq => hτ hq.2

/-- On the closure of `V` a member is the unperturbed path. -/
theorem member_apply_eq_self (τ : ℝ) (z : ℂ) {x : SymmetricProductSpace S d}
    (hx : x ∈ closure V) : member J Y h θ τ z x = J τ z x :=
  perturbed_eq_self fun i => Or.inr (H.field_eq_zero i x hx)

/-- The coefficients of the conjugates of the structures of the path are smooth. -/
theorem contDiffOn_perturbed (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (fun b : (Fin m → ℝ) × (ℝ × (ℂ × (Fin d → ℂ))) =>
        coefficients (fun _ => perturbed Y b.1 (J b.2.1 b.2.2.1)) x₀ (0, b.2.2.2))
      (ball 0 (2 * δ) ×ˢ (univ ×ˢ familyDomain (Fin d → ℂ) x₀)) := by
  have hJ : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℂ) × (Fin d → ℂ) => coefficients (fun _ => J q.1.1 q.1.2) x₀ (0, q.2))
      ((univ ×ˢ puncturedTriangle) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
    ((H.contDiffOn x₀).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      fun q hq => ⟨mem_univ _, hq.1.2, hq.2⟩).congr fun q _ => rfl
  have hm : ContDiff ℝ ∞ fun b : (Fin m → ℝ) × (ℝ × (ℂ × (Fin d → ℂ))) =>
      (b.1, ((b.2.1, b.2.2.1), b.2.2.2)) :=
    contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hP := contDiffOn_coefficients_perturbed (P := ℝ × ℂ) (J := fun q => J q.1 q.2)
    (D := univ ×ˢ puncturedTriangle) (x₀ := x₀) H.contDiffOn_field hJ
    (U := ball 0 (2 * δ)) fun β hβ => H.isInvertible β (mem_ball_zero_iff.1 hβ)
  exact (hP.comp hm.contDiffOn fun b hb => ⟨hb.1, ⟨hb.2.1, hb.2.2.1⟩, hb.2.2.2⟩).congr
    fun b _ => rfl

/-- The coefficients of the members are smooth in finitely many moved parameters, `τ`, the point
of the triangle and the coordinates together. -/
theorem contDiffOn_member_moved {n : ℕ} (y : Fin n → ℕ × Fin m)
    (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (fun b : ((Fin n → ℝ) × ℝ) × (ℂ × (Fin d → ℂ)) =>
        familyCoefficients (member J Y h (moved θ y b.1.1) b.1.2) x₀ b.2)
      (univ ×ˢ familyDomain (Fin d → ℂ) x₀) := by
  have hs : ContDiff ℝ ∞ fun b : ((Fin n → ℝ) × ℝ) × (ℂ × (Fin d → ℂ)) =>
      series h (moved θ y b.1.1) (b.2.1, b.1.2) :=
    (H.bumps.contDiff_series_moved θ y).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))
  exact ((H.contDiffOn_perturbed x₀).comp
    (hs.prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn fun b hb =>
    ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), mem_univ _, hb.2⟩).congr fun b _ => rfl

/-- The coefficients of a member are smooth in `τ`, the point and the coordinates together. -/
theorem contDiffOn_member (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (fun v : ℝ × (ℂ × (Fin d → ℂ)) =>
        familyCoefficients (member J Y h θ v.1) x₀ v.2)
      (univ ×ˢ familyDomain (Fin d → ℂ) x₀) := by
  have hm : ContDiff ℝ ∞ fun v : ℝ × (ℂ × (Fin d → ℂ)) => (series h θ (v.2.1, v.1), v) :=
    ((H.bumps.contDiff_series θ).comp
      ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_id
  exact ((H.contDiffOn_perturbed x₀).comp hm.contDiffOn fun v hv =>
    ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), hv⟩).congr fun v _ => rfl

/-- **Every member consists of families over the triangle of the given corner size.** -/
theorem isTriangleFamily_member (τ : ℝ) :
    IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T (member J Y h θ τ) := by
  obtain ⟨-, hn, he1, he2, he3⟩ := H.isTriangleFamily τ
  have hend : ∀ {z : ℂ}, (z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨
      z ∈ outgoingEnd T) → member J Y h θ τ z = J τ z := fun hz =>
    H.member_eq_self θ fun hq => notMem_ends_of_offEnds hq.1.2 hz
  refine ⟨contMDiffOn_of_path (H.contDiffOn_member θ) τ, fun z hz => ?_,
    fun z hz h1 => (hend (Or.inl h1)).trans (he1 z hz h1),
    fun z hz h2 => (hend (Or.inr (Or.inl h2))).trans (he2 z hz h2),
    fun z hz h3 => (hend (Or.inr (Or.inr h3))).trans (he3 z hz h3)⟩
  by_cases hq : (z, τ) ∈ support T
  · have hp := H.tame _ (H.norm_series_lt θ (z, τ)) (z, τ) hq
    exact ⟨⟨(hn z hz).1.1, hp⟩, (hn z hz).2.1, hp⟩
  · rw [H.member_eq_self θ hq]
    exact hn z hz

/-- **The members depend continuously on the parameters and on `τ`.** -/
theorem continuous_member :
    Continuous fun a : (ℕ → Fin m → ℝ) × ℝ => member J Y h a.1 a.2 := by
  refine continuous_iff_continuousAt.2 fun a₀ => tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  set L : ℝ × (ℂ × (Fin d → ℂ)) →L[ℝ] ℂ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℂ (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × (Fin d → ℂ)))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℂ × (Fin d → ℂ))) with hL
  have hβc : ∀ i : ℕ, Continuous fun b : (ℕ → Fin m → ℝ) × (ℝ × (ℂ × (Fin d → ℂ))) =>
      iteratedFDeriv ℝ i (series h b.1 ∘ L) b.2 := fun i => by
    refine (((ContinuousMultilinearMap.compContinuousLinearMapL (F := Fin m → ℝ)
      fun _ : Fin i => L).continuous.comp ((H.bumps.continuous_iteratedFDeriv_series i).comp
        (continuous_fst.prodMk (L.continuous.comp continuous_snd))))).congr fun b => ?_
    exact (L.iteratedFDeriv_comp_right (H.bumps.contDiff_series b.1) b.2
      (by exact_mod_cast le_top)).symm
  have hD : UniqueDiffOn ℝ (familyDomain (Fin d → ℂ) x₀) :=
    uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hcont : ContinuousOn (Function.uncurry fun a : (ℕ → Fin m → ℝ) × ℝ =>
      familyDeriv (member J Y h a.1 a.2) x₀ k) (univ ×ˢ K) :=
    ((continuousOn_iteratedFDerivWithin_graph_slice (β := fun θ => series h θ ∘ L)
      (fun θ => (H.bumps.contDiff_series θ).comp L.contDiff) hβc
      (isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_univ.prod hD)) (H.contDiffOn_perturbed x₀) hD
      (fun θ r q hq => ⟨mem_ball_zero_iff.2 (H.norm_series_lt θ _), mem_univ r, hq⟩) k).mono
      (prod_mono Subset.rfl hKs)).congr fun b _ => rfl
  exact tendstoUniformlyOn_of_continuousOn_uncurry hK hcont a₀

/-- The members as a continuous map into the space of families of corner size `T`. -/
theorem continuous_member_subtype :
    Continuous fun a : (ℕ → Fin m → ℝ) × ℝ =>
      (⟨member J Y h a.1 a.2, H.isTriangleFamily_member a.1 a.2⟩ :
        {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
          IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T J}) :=
  H.continuous_member.subtype_mk _

end IsPerturbation

/-- The corner size may be increased. -/
theorem isTriangleFamily_mono {J : Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T J) {T' : ℝ} (hT : T ≤ T') :
    IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T' J := by
  have hexp : Real.exp (Real.pi * T) ≤ Real.exp (Real.pi * T') :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT Real.pi_pos.le)
  have hin : ∀ {z : ℂ}, z ∈ incomingEnd T' → z ∈ incomingEnd T := fun hz =>
    (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_lt hz
  have hout : ∀ {z : ℂ}, z ∈ outgoingEnd T' → z ∈ outgoingEnd T := fun hz =>
    (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_lt hz
  obtain ⟨hs, hn, he1, he2, he3⟩ := hJ
  exact ⟨hs, hn, fun z hz h => he1 z hz (hin h), fun z hz h => he2 z hz (hin h),
    fun z hz h => he3 z hz (hout h)⟩

/-- **Any two families over the triangle are the two ends of a path with such a space of
perturbations**, whose fields span near a given compact set off the closure of `V`. -/
theorem exists_isPerturbation [CompactSpace S] {L : Set (SymmetricProductSpace S d)}
    (hL : IsCompact L) (hLV : Disjoint L (closure V)) {T₀ T₁ : ℝ}
    {K₀ K₁ : Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (h₀ : IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T₀ K₀)
    (h₁ : IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T₁ K₁) :
    ∃ (J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)) (m : ℕ)
      (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (δ : ℝ) (h : ℕ → ℂ × ℝ → ℝ) (O : Set (SymmetricProductSpace S d)),
      IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac (max T₀ T₁) J Y δ h O ∧ L ⊆ O ∧
        EqOn (J 0) K₀ puncturedTriangle ∧ EqOn (J 1) K₁ puncturedTriangle := by
  classical
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set T := max T₀ T₁
  have h0mem : (0 : ℂ) ∈ puncturedTriangle :=
    ⟨mem_closedBall_self zero_le_one, by simp [eq_comm]⟩
  have hdab := (h₀.2.1 0 h0mem).1.1
  have hV : IsOpen V := hdab.2.2.1
  have hdiag := hdab.2.2.2.1
  have hg := hdab.2.2.2.2.2.2
  obtain ⟨hs₀, hn₀, he₀⟩ := isTriangleFamily_mono h₀ (le_max_left T₀ T₁)
  obtain ⟨hs₁, hn₁, he₁⟩ := isTriangleFamily_mono h₁ (le_max_right T₀ T₁)
  obtain ⟨K, hKs, hKn, hK0, hK1, hKe⟩ := exists_joining_family hdiag hg
    (fun z hz => (hn₀ z hz).1.2) (fun z hz => (hn₁ z hz).1.2) hs₀ hs₁
  set J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d) := fun τ z => K (z, τ) with hJ
  have hcoef : ∀ x₀, ContDiffOn ℝ ∞
      (fun v : ℝ × (ℂ × (Fin d → ℂ)) => familyCoefficients (J v.1) x₀ v.2)
      (univ ×ˢ familyDomain (Fin d → ℂ) x₀) := fun x₀ =>
    ((contDiffOn_coefficients_family hKs x₀).comp
      (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun v hv => ⟨⟨hv.2.1, mem_univ _⟩, hv.2.2⟩).congr fun v _ => rfl
  have hfam : ∀ τ, IsTriangleFamily a₁ a₂ a₃ B V g Jab Jbc Jac T (J τ) := fun τ => by
    refine ⟨contMDiffOn_of_path hcoef τ,
      fun z hz => ⟨⟨hdab, hKn z hz τ⟩, (hn₀ z hz).2.1, hKn z hz τ⟩, fun z hz h => ?_,
      fun z hz h => ?_, fun z hz h => ?_⟩
    · exact (hKe z hz ((he₀.1 z hz h).trans (he₁.1 z hz h).symm) τ).trans (he₀.1 z hz h)
    · exact (hKe z hz ((he₀.2.1 z hz h).trans (he₁.2.1 z hz h).symm) τ).trans (he₀.2.1 z hz h)
    · exact (hKe z hz ((he₀.2.2 z hz h).trans (he₁.2.2 z hz h).symm) τ).trans (he₀.2.2 z hz h)
  obtain ⟨m, Y, O, hY, hY0, hO, hLO, hspan⟩ := exists_spanning_fields (E := Fin d → ℂ) hL
    isClosed_closure hLV
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isInvertible hY)
  have hinv : ∀ β : Fin m → ℝ, ‖β‖ < r → ∀ x, (conjugator Y β x).IsInvertible := fun β hβ x =>
    hball (by rwa [dist_zero_right]) 0 (left_mem_Icc.2 zero_le_one) x
  -- taming on a compact set about the support
  set W : Set (ℂ × ℝ) := (closedBall 0 1 \
    (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T)) ×ˢ Icc 0 1 with hW
  have hWD : ∀ q ∈ W, q.1 ∈ puncturedTriangle := fun q hq => sdiff_ends_subset T hq.1
  have hsW : support T ⊆ W := prod_mono (fun z hz => ⟨ball_subset_closedBall hz.1, fun h =>
    notMem_ends_of_offEnds hz.2 (or_assoc.1 h)⟩) Ioo_subset_Icc_self
  set Jt : (Fin m → ℝ) → ℂ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    fun β q => if q ∈ W then perturbed Y β (J q.2 q.1) else J q.2 q.1 with hJt
  have hsmooth : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : (Fin m → ℝ) × ((ℂ × ℝ) × (Fin d → ℂ)) =>
        coefficients (fun _ => Jt b.1 b.2.1) x₀ (0, b.2.2))
      (ball 0 r ×ˢ (W ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ => by
    refine (contDiffOn_coefficients_perturbed hY (J := fun q : ℂ × ℝ => J q.2 q.1) (D := W) ?_
      fun β hβ => hinv β (mem_ball_zero_iff.1 hβ)).congr fun b hb => ?_
    · exact ((contDiffOn_coefficients_family hKs x₀).mono
        (prod_mono (fun q hq => ⟨hWD q hq, mem_univ _⟩) Subset.rfl)).congr fun q _ => rfl
    · simp only [hJt, if_pos hb.2.1]
  have h0 : ∀ q, Jt 0 q = J q.2 q.1 := fun q => by
    simp only [hJt]
    split_ifs
    · exact funext fun x => perturbed_eq_self fun i => Or.inl rfl
    · rfl
  have htame := eventually_isNearlySymmetricPathFor_family hV hdiag hg (D := W) (K := W)
    ((isCompact_sdiff_ends T).prod isCompact_Icc) Subset.rfl isOpen_ball
    (mem_ball_self hr) (Jt := Jt) ?_ hsmooth ?_ ?_
  rotate_left
  · intro β hβ q hq x v
    simp only [hJt, if_pos hq]
    exact perturbed_sq (hinv β (mem_ball_zero_iff.1 hβ) x)
      ((hKn q.1 (hWD q hq) q.2).1.1 0 (left_mem_Icc.2 zero_le_one) x) v
  · intro q hq
    rw [h0]
    exact hKn q.1 (hWD q hq) q.2
  · intro β q x hqx
    rw [h0]
    simp only [hJt]
    split_ifs with hq
    · rcases hqx with h | h
      · exact absurd hq h
      · exact perturbed_eq_self fun i => Or.inr (hY0 i x (subset_closure h))
    · rfl
  obtain ⟨r', hr', htame'⟩ := Metric.eventually_nhds_iff.1 htame
  obtain ⟨h, hh⟩ := exists_isBumpFamily (V := ℂ × ℝ) (isOpen_support T)
    (show 0 < min r r' / 4 by positivity)
  refine ⟨J, m, Y, min r r' / 4, h, O, ⟨hfam, hcoef,
    fun τ hτ z hz => (hK0 z hz τ hτ).trans (hK0 z hz 0 le_rfl).symm,
    fun τ hτ z hz => (hK1 z hz τ hτ).trans (hK1 z hz 1 le_rfl).symm, hh, hY, hY0, hO, hspan,
    fun β hβ => hinv β (by linarith [min_le_left r r']), fun β hβ q hq => ?_, by positivity⟩, hLO,
    fun z hz => hK0 z hz 0 le_rfl, fun z hz => hK1 z hz 1 le_rfl⟩
  have := htame' (y := β) (by rw [dist_zero_right]; linarith [min_le_right r r']) q (hsW hq)
  rwa [show Jt β q = perturbed Y β (J q.2 q.1) from if_pos (hsW hq)] at this

end TriangleHomotopy

end FloerAnalysis
