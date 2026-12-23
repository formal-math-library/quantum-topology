/-
Frames along maps into a symmetric product, and the turning of the tori along paths in them.
-/
import Canon.Lemmas.HeegaardFloer.ClassMaslov

/-!
# Turning of a torus along a path

Along a map `f` into a complex manifold of dimension `d` let `Ψ` be a continuous frame of the
tangent bundle.  A path on which `f` lies in the torus of a family of curves has a turn: the
increase of twice the argument of the determinant of the velocities of the curves in the frame.
Turns are unique, add under concatenation, do not see reparametrisation or a constant change of
the frame, and change under a change of frame by the increase of twice the argument of the
quotient of the determinants.

## Main definitions and results

* `FloerAnalysis.Polygon.IsFrameOn`: continuous frames along a map; they pull back and glue.
* `FloerAnalysis.Polygon.HasEdgeTurn`: the turn of a torus along a path.
* `FloerAnalysis.Polygon.isTrivialization_iff_isFrameOn`: for disks, frames are trivialisations.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.TrivializationFamily
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A real function whose exponential `e^{ig}` is one on an interval has equal values at the
ends. -/
theorem eq_of_exp_eq_one {g : ℝ → ℝ} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hg : ContinuousOn g (Icc t₀ t₁)) (h : ∀ t ∈ Icc t₀ t₁, Complex.exp (g t * I) = 1) :
    g t₁ = g t₀ := by
  have hint : ∀ t ∈ Icc t₀ t₁, g t / (2 * π) ∈ range ((↑) : ℤ → ℝ) := fun t ht => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h t ht)
    refine ⟨n, ?_⟩
    have h' := congrArg Complex.im hn
    simp at h'
    rw [h']
    field_simp
  have h' := isPreconnected_Icc.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
    (isDiscrete_iff_discreteTopology.2 (DiscreteTopology.of_continuous_injective
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.continuous
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.injective))
    (hg.div_const _) hint (right_mem_Icc.2 h01) (left_mem_Icc.2 h01)
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp at h'
  exact h'

/-- The point of the circle with the double argument of a non-zero number. -/
theorem turn_eq_exp_arg {z : ℂ} (hz : z ≠ 0) :
    turn z = Complex.exp ((2 * arg z : ℝ) * I) := by
  rw [turn, show ((2 * arg z : ℝ) : ℂ) * I = (2 : ℕ) * (arg z * I) by push_cast; ring,
    Complex.exp_nat_mul]
  congr 1
  rw [div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 hz), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The point of the circle with the double argument of an exponential. -/
theorem turn_exp (w : ℂ) : turn (Complex.exp w) = Complex.exp ((2 * w.im : ℝ) * I) := by
  rw [turn, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  apply Complex.ext <;> simp

section Frames

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {E : Type*} [TopologicalSpace E]

/-- The family `Ψ` is a *frame* along `f` on `K`: an invertible linear map on the tangent space
at `f a` for every point `a` of `K`, continuous in the charts. -/
def IsFrameOn (f : E → X) (K : Set E) (Ψ : E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ a ∈ K, (Ψ a).det ≠ 0 ∧ ∀ x₀, f a ∈ dom d x₀ →
    ContinuousWithinAt (fun b => (Ψ b).comp (change d x₀ (f b) (f b))) K a

/-- Frames restrict along continuous maps. -/
theorem IsFrameOn.pullback {f : E → X} {K : Set E} {Ψ : E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (h : IsFrameOn f K Ψ) {F : Type*} [TopologicalSpace F] {p : F → E} {L : Set F}
    (hp : ContinuousOn p L) (hpK : MapsTo p L K) {g : F → X} (hg : ∀ b ∈ L, g b = f (p b)) :
    IsFrameOn g L (Ψ ∘ p) := by
  intro a ha
  refine ⟨(h _ (hpK ha)).1, fun x₀ hx₀ => ?_⟩
  rw [hg a ha] at hx₀
  refine (((h _ (hpK ha)).2 x₀ hx₀).comp (f := p) (hp a ha) hpK).congr (fun b hb => ?_) ?_
  · simp only [Function.comp_apply, hg b hb]
  · simp only [Function.comp_apply, hg a ha]

/-- Composing a frame with a fixed invertible map gives a frame. -/
theorem IsFrameOn.const_comp {f : E → X} {K : Set E} {Ψ : E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (h : IsFrameOn f K Ψ) {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hB : B.det ≠ 0) :
    IsFrameOn f K fun a => B.comp (Ψ a) := by
  intro a ha
  refine ⟨?_, fun x₀ hx₀ => ?_⟩
  · rw [show (B.comp (Ψ a)).det = B.det * (Ψ a).det from LinearMap.det_comp _ _]
    exact mul_ne_zero hB (h a ha).1
  · simp only [ContinuousLinearMap.comp_assoc]
    exact continuousWithinAt_const.clm_comp ((h a ha).2 x₀ hx₀)

/-- Frames on two closed sets that agree on the intersection glue to one on the union. -/
theorem IsFrameOn.union {f : E → X} {K L : Set E} (hK : IsClosed K) (hL : IsClosed L)
    {Ψ Φ Ψ' : E → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsFrameOn f K Ψ) (hΦ : IsFrameOn f L Φ)
    (hKe : EqOn Ψ' Ψ K) (hLe : EqOn Ψ' Φ L) : IsFrameOn f (K ∪ L) Ψ' := by
  intro a ha
  refine ⟨?_, fun x₀ hx₀ => ?_⟩
  · rcases ha with h | h
    · rw [hKe h]
      exact (hΨ a h).1
    · rw [hLe h]
      exact (hΦ a h).1
  · rw [continuousWithinAt_union]
    constructor
    · by_cases h : a ∈ K
      · exact ((hΨ a h).2 x₀ hx₀).congr (fun b hb => by rw [hKe hb]) (by rw [hKe h])
      · exact continuousWithinAt_of_notMem_closure (by rwa [hK.closure_eq])
    · by_cases h : a ∈ L
      · exact ((hΦ a h).2 x₀ hx₀).congr (fun b hb => by rw [hLe hb]) (by rw [hLe h])
      · exact continuousWithinAt_of_notMem_closure (by rwa [hL.closure_eq])

/-- A trivialisation along a disk is the same as a frame on the closed disk. -/
theorem isTrivialization_iff_isFrameOn {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} :
    IsTrivialization u Ψ ↔ IsFrameOn (diskExtension u) (closedBall 0 1) Ψ := by
  set f := diskExtension u with hf
  have hfc : ContinuousOn f (closedBall 0 1) := MultiplicityUnique.continuousOn_diskExtension u
  have hev : ∀ {a : ℂ} {x : X}, a ∈ closedBall (0 : ℂ) 1 → f a ∈ dom d x →
      ∀ᶠ b in 𝓝[closedBall 0 1] a, f b ∈ dom d x := fun {a x} ha hx =>
    (hfc a ha).preimage_mem_nhdsWithin ((chartAt (Fin d → ℂ) x).open_source.mem_nhds hx)
  constructor
  · intro h a ha
    refine ⟨MaslovUnique.det_ne_zero h ha, fun x₀ hx₀ => ?_⟩
    have h1 := (h a ha).2
    have h2 : ContinuousWithinAt (fun b => change d x₀ (f a) (f b)) (closedBall 0 1) a :=
      ((continuousOn_change x₀ (f a)).continuousAt
        (((chartAt (Fin d → ℂ) x₀).open_source.inter
          (chartAt (Fin d → ℂ) (f a)).open_source).mem_nhds
            ⟨hx₀, mem_chart_source _ _⟩)).comp_continuousWithinAt (f := f) (hfc a ha)
    refine (h1.clm_comp h2).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev ha hx₀, hev ha (mem_chart_source _ (f a))] with b hb₀ hb
      refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg (Ψ b).comp ?_)).symm
      rw [← change_comp hb₀ hb (mem_chart_source _ (f b))]
      exact congrArg (fun A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => A.comp (change d x₀ (f a) (f b)))
        (mfderiv_chartAt_symm hb)
    · refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg (Ψ a).comp ?_)).symm
      exact (congrArg (fun A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => A.comp (change d x₀ (f a) (f a)))
        (mfderiv_chartAt_symm (mem_chart_source _ (f a)))).trans
        (change_comp hx₀ (mem_chart_source _ (f a)) (mem_chart_source _ (f a)))
  · intro h a ha
    refine ⟨?_, ?_⟩
    · let e := LinearMap.equivOfDetNeZero (Ψ a).toLinearMap (h a ha).1
      exact ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap,
        ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩
    · refine ((h a ha).2 (f a) (mem_chart_source _ _)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev ha (mem_chart_source _ (f a))] with b hb
        exact congrArg _ (mfderiv_chartAt_symm hb)
      · exact congrArg _ (mfderiv_chartAt_symm (mem_chart_source _ (f a)))

end Frames

section Turns

/-- The number `δ` is the *turn* of the torus of the curves `c` along the path `P` in it, in the
frame `Φ` along the path: the increase on `[t₀, t₁]` of a continuous function that is twice the
argument of the determinant of the images of the velocities. -/
def HasEdgeTurn (q : (Fin d → S) → X) (c : Fin d → Circle → S) (P : ℝ → X)
    (Φ : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t₀ t₁ δ : ℝ) : Prop :=
  ∃ (σ : ℝ → Fin d → Circle) (ϑ : ℝ → ℝ), ContinuousOn ϑ (Icc t₀ t₁) ∧ δ = ϑ t₁ - ϑ t₀ ∧
    ∀ t ∈ Icc t₀ t₁, q (fun j => c j (σ t j)) = P t ∧ frameDet q c (σ t) (Φ t) ≠ 0 ∧
      Complex.exp (ϑ t * I) = turn (frameDet q c (σ t) (Φ t))

variable {q : (Fin d → S) → X} {c : Fin d → Circle → S} {P P' : ℝ → X}
  {Φ Φ' : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ t₂ δ δ' : ℝ}

/-- The exponential of a turn compares the two ends. -/
theorem HasEdgeTurn.exp_mul_turn (h : HasEdgeTurn q c P Φ t₀ t₁ δ) (h01 : t₀ ≤ t₁)
    (hinj : Function.Injective fun σ : Fin d → Circle => q fun j => c j (σ j))
    {σ₀ σ₁ : Fin d → Circle} (h₀ : q (fun j => c j (σ₀ j)) = P t₀)
    (h₁ : q (fun j => c j (σ₁ j)) = P t₁) :
    Complex.exp (δ * I) * turn (frameDet q c σ₀ (Φ t₀)) = turn (frameDet q c σ₁ (Φ t₁)) := by
  obtain ⟨σ, ϑ, -, rfl, hσ⟩ := h
  obtain ⟨e₀, -, f₀⟩ := hσ t₀ (left_mem_Icc.2 h01)
  obtain ⟨e₁, -, f₁⟩ := hσ t₁ (right_mem_Icc.2 h01)
  rw [hinj (h₀.trans e₀.symm), hinj (h₁.trans e₁.symm), ← f₀, ← f₁, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A turn only depends on the path and the frame on the interval. -/
theorem HasEdgeTurn.congr (h : HasEdgeTurn q c P Φ t₀ t₁ δ) (hP : EqOn P' P (Icc t₀ t₁))
    (hΦ : EqOn Φ' Φ (Icc t₀ t₁)) : HasEdgeTurn q c P' Φ' t₀ t₁ δ := by
  obtain ⟨σ, ϑ, hc, hδ, hσ⟩ := h
  exact ⟨σ, ϑ, hc, hδ, fun t ht => by rw [hP ht, hΦ ht]; exact hσ t ht⟩

/-- A path has at most one turn in a frame. -/
theorem HasEdgeTurn.unique (h : HasEdgeTurn q c P Φ t₀ t₁ δ) (h01 : t₀ ≤ t₁)
    (hinj : Function.Injective fun σ : Fin d → Circle => q fun j => c j (σ j))
    (h' : HasEdgeTurn q c P Φ t₀ t₁ δ') : δ = δ' := by
  obtain ⟨σ, ϑ, hc, rfl, hσ⟩ := h
  obtain ⟨σ', ϑ', hc', rfl, hσ'⟩ := h'
  have key := eq_of_exp_eq_one (g := fun t => ϑ t - ϑ' t) h01 (hc.sub hc') fun t ht => by
    obtain ⟨e, -, f⟩ := hσ t ht
    obtain ⟨e', -, f'⟩ := hσ' t ht
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, f, f', hinj (e.trans e'.symm), ← f',
      div_self (Complex.exp_ne_zero _)]
  linarith [key]

/-- A turn is unchanged by a reparametrisation that carries ends to ends, monotone or not. -/
theorem HasEdgeTurn.reparam (h : HasEdgeTurn q c P Φ t₀ t₁ δ) {s₀ s₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc s₀ s₁)) (hmaps : MapsTo φ (Icc s₀ s₁) (Icc t₀ t₁))
    (h₀ : φ s₀ = t₀) (h₁ : φ s₁ = t₁) : HasEdgeTurn q c (P ∘ φ) (Φ ∘ φ) s₀ s₁ δ := by
  obtain ⟨σ, ϑ, hc, hδ, hσ⟩ := h
  exact ⟨σ ∘ φ, ϑ ∘ φ, hc.comp hφ hmaps, by simp [h₀, h₁, hδ], fun t ht => hσ _ (hmaps ht)⟩

/-- A constant path in a constant frame has turn zero. -/
theorem HasEdgeTurn.of_const {x : X} {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {σ : Fin d → Circle}
    (hσ : q (fun j => c j (σ j)) = x) (hA : frameDet q c σ A ≠ 0) :
    HasEdgeTurn q c (fun _ => x) (fun _ => A) t₀ t₁ 0 :=
  ⟨fun _ => σ, fun _ => 2 * arg (frameDet q c σ A), continuousOn_const, by simp,
    fun _ _ => ⟨hσ, hA, (turn_eq_exp_arg hA).symm⟩⟩

/-- Turns add when paths are concatenated. -/
theorem HasEdgeTurn.trans (h : HasEdgeTurn q c P Φ t₀ t₁ δ) (h' : HasEdgeTurn q c P Φ t₁ t₂ δ')
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hinj : Function.Injective fun σ : Fin d → Circle => q fun j => c j (σ j)) :
    HasEdgeTurn q c P Φ t₀ t₂ (δ + δ') := by
  classical
  obtain ⟨σ, ϑ, hc, rfl, hσ⟩ := h
  obtain ⟨σ', ϑ', hc', rfl, hσ'⟩ := h'
  obtain ⟨e, -, f⟩ := hσ t₁ (right_mem_Icc.2 h01)
  obtain ⟨e', -, f'⟩ := hσ' t₁ (left_mem_Icc.2 h12)
  have hs : σ t₁ = σ' t₁ := hinj (e.trans e'.symm)
  set r := ϑ t₁ - ϑ' t₁ with hr
  have hexp : Complex.exp ((r : ℝ) * I) = 1 := by
    rw [hr, Complex.ofReal_sub, sub_mul, Complex.exp_sub, f, f', hs, ← f',
      div_self (Complex.exp_ne_zero _)]
  set Θ : ℝ → ℝ := fun t => if t ≤ t₁ then ϑ t else ϑ' t + r with hΘ
  have hright : ∀ t, t₁ ≤ t → Θ t = ϑ' t + r := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | ht'
    · simp [hΘ, hr]
    · simp [hΘ, not_le.2 ht']
  have hleft : ∀ t, t ≤ t₁ → Θ t = ϑ t := fun t ht => if_pos ht
  refine ⟨fun t => if t ≤ t₁ then σ t else σ' t, Θ, ?_, ?_, fun t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h01 h12]
    exact (hc.congr fun t ht => hleft t ht.2).union_of_isClosed
      ((hc'.add continuousOn_const).congr fun t ht => hright t ht.1) isClosed_Icc isClosed_Icc
  · rw [hleft t₀ h01, hright t₂ h12, hr]
    ring
  · by_cases hle : t ≤ t₁
    · simp only [if_pos hle, hleft t hle]
      exact hσ t ⟨ht.1, hle⟩
    · obtain ⟨a, b, e⟩ := hσ' t ⟨(not_le.1 hle).le, ht.2⟩
      simp only [if_neg hle, hright t (not_le.1 hle).le, Complex.ofReal_add, add_mul,
        Complex.exp_add, hexp, mul_one]
      exact ⟨a, b, e⟩

/-- The determinant in a composed frame. -/
theorem frameDet_comp (σ : Fin d → Circle) (B A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    frameDet q c σ (B.comp A) = B.det * frameDet q c σ A := by
  rw [frameDet_eq, frameDet_eq, show (B.comp A).det = B.det * A.det from LinearMap.det_comp _ _,
    mul_assoc]

/-- A constant change of the frame keeps the turn. -/
theorem HasEdgeTurn.const_comp (h : HasEdgeTurn q c P Φ t₀ t₁ δ)
    {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hB : B.det ≠ 0) :
    HasEdgeTurn q c P (fun t => B.comp (Φ t)) t₀ t₁ δ := by
  obtain ⟨σ, ϑ, hc, hδ, hσ⟩ := h
  refine ⟨σ, fun t => ϑ t + 2 * arg B.det, hc.add continuousOn_const,
    by rw [hδ]; ring, fun t ht => ?_⟩
  obtain ⟨a, b, e⟩ := hσ t ht
  rw [frameDet_comp, turn_mul, ← e, turn_eq_exp_arg hB, ← Complex.exp_add]
  refine ⟨a, mul_ne_zero hB b, ?_⟩
  congr 1
  push_cast
  ring

/-- Turns in two frames whose determinants differ by the factor `e^L` differ by twice the
increase of the imaginary part of `L`. -/
theorem HasEdgeTurn.sub_eq (h : HasEdgeTurn q c P Φ t₀ t₁ δ)
    (h' : HasEdgeTurn q c P Φ' t₀ t₁ δ') (h01 : t₀ ≤ t₁)
    (hinj : Function.Injective fun σ : Fin d → Circle => q fun j => c j (σ j))
    {L : ℝ → ℂ} (hL : ContinuousOn L (Icc t₀ t₁))
    (hdet : ∀ t ∈ Icc t₀ t₁, (Φ' t).det = Complex.exp (L t) * (Φ t).det) :
    δ' - δ = 2 * ((L t₁).im - (L t₀).im) := by
  obtain ⟨σ, ϑ, hc, rfl, hσ⟩ := h
  obtain ⟨σ', ϑ', hc', rfl, hσ'⟩ := h'
  have key := eq_of_exp_eq_one (g := fun t => ϑ' t - ϑ t - 2 * (L t).im) h01
    ((hc'.sub hc).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL)))
    fun t ht => by
      obtain ⟨e, -, f⟩ := hσ t ht
      obtain ⟨e', -, f'⟩ := hσ' t ht
      rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub,
        Complex.exp_sub, f, f', ← turn_exp, hinj (e'.trans e.symm), frameDet_eq, hdet t ht,
        mul_assoc, turn_mul, ← frameDet_eq, ← f]
      field_simp [Complex.exp_ne_zero]
      rw [turn_exp]
      exact div_self (Complex.exp_ne_zero _)
  linarith [key]

end Turns

end FloerAnalysis.Polygon
