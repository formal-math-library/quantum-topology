/-
The index of maps of a polygon into a symmetric product, with edges on the tori of families of
curves.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonTurns

/-!
# The index of a polygon

The unit disk with vertices `exp (i t 0), …, exp (i t n)`, the last one equal to the first, is a
polygon with `n` edges.  For a map of it with the edge `i` on the torus of the curves `c i`, and
angles `θ i` that carry the lines of `c i` to those of `c (i + 1)` at the vertex between them, the
turns of the edges and the angles add up to an integral multiple of `2π`.  This integer is the
index: it exists, is unique and is constant along homotopies that fix the vertices.  Bigons,
triangles and rectangles are special cases, the angle being `2 Θ` or `-2 Θ` for a corner angle
`Θ` at an outgoing or an incoming vertex.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.TrivializationFamily
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The real number `θ` turns the lines of the curves `c` into those of `c'` at `x`: in every
frame the double arguments of the two determinants differ by `θ`. -/
def IsCornerTurn (q : (Fin d → S) → X) (c c' : Fin d → Circle → S) (x : X) (θ : ℝ) : Prop :=
  ∀ σ σ' : Fin d → Circle, q (fun j => c j (σ j)) = x → q (fun j => c' j (σ' j)) = x → ∀ A,
    turn (frameDet q c' σ' A) = turn (frameDet q c σ A) * Complex.exp (θ * I)

/-- The map `u` of the disk is a polygon with vertices `x i` at the angles `t i` and the edge
from `t i` to `t (i + 1)` on the torus of the curves `c i`, for `i < n`. -/
def IsPolygonMap (q : (Fin d → S) → X) (n : ℕ) (t : ℕ → ℝ) (c : ℕ → Fin d → Circle → S)
    (x : ℕ → X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∀ i ≤ n, diskExtension u (Complex.exp (t i * I)) = x i) ∧
    ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)),
      diskExtension u (Complex.exp (s * I)) ∈ torus.model q fun k => range (c i k)

/-- The integer `μ` is the index of the polygon `u`, with the angles `θ i` at the ends of the
edges: in a trivialisation along `u` the turns of the edges and the angles add up to `2π μ`. -/
def HasPolygonIndex (q : (Fin d → S) → X) (n : ℕ) (t : ℕ → ℝ) (c : ℕ → Fin d → Circle → S)
    (θ : ℕ → ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (δ : ℕ → ℝ), IsTrivialization u Ψ ∧
    (∀ i < n, HasEdgeTurn q (c i) (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ (Complex.exp (s * I))) (t i) (t (i + 1)) (δ i)) ∧
    2 * π * μ = ∑ i ∈ Finset.range n, δ i + ∑ i ∈ Finset.range n, θ i

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- At a common point of two tori the corner angle turns the first family into the second and
its opposite turns the second into the first. -/
theorem exists_cornerAngle_turn {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {x : X} (hxa : x ∈ torus.model q fun k => range (a k))
    (hxb : x ∈ torus.model q fun k => range (b k)) :
    ∃ Θ : ℝ, IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θ ∧
      IsCornerTurn q a b x (2 * Θ) ∧ IsCornerTurn q b a x (-(2 * Θ)) := by
  obtain ⟨p, hp, hqp⟩ := hxa
  obtain ⟨p', hp', hqp'⟩ := hxb
  choose sa hsa using hp
  choose sb hsb using hp'
  have hea : q (fun j => a j (sa j)) = x := by rw [funext hsa]; exact hqp
  have heb : q (fun j => b j (sb j)) = x := by rw [funext hsb]; exact hqp'
  obtain ⟨Θ, hΘ, hturn⟩ := exists_isCornerAngle (hq.mdifferentiable one_ne_zero) hfib ha hb
    (hea.trans heb.symm)
  have hia := (isClosedEmbedding_torus hq hfib ha).injective
  have hib := (isClosedEmbedding_torus hq hfib hb).injective
  refine ⟨Θ, hea ▸ hΘ, fun σ σ' hσ hσ' A => ?_, fun σ σ' hσ hσ' A => ?_⟩
  · rw [hia (hσ.trans hea.symm), hib (hσ'.trans heb.symm)]
    exact hturn A
  · rw [hib (hσ.trans heb.symm), hia (hσ'.trans hea.symm), hturn A, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
    simp

include hq hfib hbij in
/-- Along an arc of the boundary of a disk that lies on a torus, the torus has a turn in any
trivialisation. -/
theorem exists_edgeTurn {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : IsTrivialization u Ψ) {t₀ t₁ : ℝ}
    (hmem : ∀ s ∈ Icc t₀ t₁,
      diskExtension u (Complex.exp (s * I)) ∈ torus.model q fun k => range (c k)) :
    ∃ δ, HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ (Complex.exp (s * I))) t₀ t₁ δ := by
  have hframe : IsFrameOn (fun p : ℝ × ℂ => diskExtension u p.2)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) (fun p => Ψ p.2) :=
    (isTrivialization_iff_isFrameOn.1 hΨ).pullback continuous_snd.continuousOn
      (fun p hp => hp.2) fun p _ => rfl
  obtain ⟨σ, ϑ, hϑc, hϑ⟩ := exists_boundaryAngle_family hq hfib hbij hc
    (f := fun p : ℝ × ℂ => diskExtension u p.2)
    ((MultiplicityUnique.continuousOn_diskExtension u).comp continuous_snd.continuousOn
      fun p hp => hp.2) hframe (t₀ := t₀) (t₁ := t₁)
    (fun b hb => ⟨hb.1, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩)
    fun b hb => hmem b.2 hb.2
  exact ⟨ϑ (0, t₁) - ϑ (0, t₀), fun s => σ (0, s), fun s => ϑ (0, s),
    hϑc.comp (by fun_prop) fun s hs => ⟨left_mem_Icc.2 zero_le_one, hs⟩, rfl,
    fun s hs => hϑ (0, s) ⟨left_mem_Icc.2 zero_le_one, hs⟩⟩

include hq hfib hbij in
/-- Polygons that are homotopic through polygons with the same vertices have a common index. -/
theorem exists_polygonIndex_family {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i ≤ n, IsCurveFamily (c i))
    (hcn : c n = c 0) {x : ℕ → X} {θ : ℕ → ℝ}
    (hθ : ∀ i < n, IsCornerTurn q (c i) (c (i + 1)) (x (i + 1)) (θ i))
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v (IsPolygonMap q n t c x)) :
    ∃ μ : ℤ, HasPolygonIndex q n t c θ u μ ∧ HasPolygonIndex q n t c θ v μ := by
  classical
  obtain ⟨H⟩ := huv
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  set w : ℝ → C(closedBall (0 : ℂ) 1, X) :=
    fun s => H.toHomotopy.curry (projIcc 0 1 zero_le_one s) with hw
  set f : ℝ × ℂ → X := fun p => diskExtension (w p.1) p.2 with hf
  have hfc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict f = fun p => H (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩) :=
      funext fun p => by
        simp only [Set.domRestrict_apply, hf, hw, diskExtension, dif_pos p.2.2]
        rfl
    rw [this]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩ r ⟨hr0, hr1⟩
    refine ⟨⟨mul_nonneg hr0 hs.1, mul_le_one₀ hr1 hs.1 hs.2⟩, ?_⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_one₀ hr1 (norm_nonneg z) hz
  obtain ⟨Ψ, hΨ⟩ := exists_frame (d := d) (isCompact_Icc.prod (isCompact_closedBall 0 1)) hray hfc
  have hexpK : ∀ {s r : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, Complex.exp (r * I)) ∈ K := fun hs =>
    ⟨hs, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩
  have hP : ∀ s, IsPolygonMap q n t c x (w s) := fun s => H.prop _
  have hedge : ∀ i, i < n → ∃ (σ : ℝ × ℝ → Fin d → Circle) (ϑ : ℝ × ℝ → ℝ),
      ContinuousOn ϑ (Icc (0 : ℝ) 1 ×ˢ Icc (t i) (t (i + 1))) ∧
      ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc (t i) (t (i + 1)),
        q (fun j => c i j (σ b j)) = f (b.1, Complex.exp (b.2 * I)) ∧
        frameDet q (c i) (σ b) (Ψ (b.1, Complex.exp (b.2 * I))) ≠ 0 ∧
        Complex.exp (ϑ b * I) = turn (frameDet q (c i) (σ b) (Ψ (b.1, Complex.exp (b.2 * I)))) :=
    fun i hi => exists_boundaryAngle_family hq hfib hbij (hc i hi.le) hfc hΨ
      (fun b hb => hexpK hb.1) fun b hb => (hP b.1).2 i hi b.2 hb.2
  choose! σ ϑ hϑc hϑ using hedge
  set δ : ℝ → ℕ → ℝ := fun s i => ϑ i (s, t (i + 1)) - ϑ i (s, t i) with hδ
  have hturns : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i < n, HasEdgeTurn q (c i)
      (fun r => f (s, Complex.exp (r * I))) (fun r => Ψ (s, Complex.exp (r * I)))
      (t i) (t (i + 1)) (δ s i) := fun s hs i hi =>
    ⟨fun r => σ i (s, r), fun r => ϑ i (s, r),
      (hϑc i hi).comp (by fun_prop) fun r hr => ⟨hs, hr⟩, rfl, fun r hr => hϑ i hi (s, r) ⟨hs, hr⟩⟩
  have hinj : ∀ i ≤ n, Function.Injective fun σ : Fin d → Circle => q fun j => c i j (σ j) :=
    fun i hi => (isClosedEmbedding_torus hq hfib (hc i hi)).injective
  have hparam : ∀ {i : ℕ} {y : X}, y ∈ torus.model q (fun k => range (c i k)) →
      ∃ σ : Fin d → Circle, q (fun j => c i j (σ j)) = y := fun ⟨p, hp, hqp⟩ => by
    choose r hr using hp
    exact ⟨r, by rw [funext hr]; exact hqp⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hexp_n : Complex.exp (t n * I) = Complex.exp (t 0 * I) := by
    rw [htn, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  have hxn : x n = x 0 := by
    rw [← (hP 0).1 n le_rfl, ← (hP 0).1 0 (Nat.zero_le _), hexp_n]
  set Φ : ℝ → ℝ := fun s => ∑ i ∈ Finset.range n, δ s i + ∑ i ∈ Finset.range n, θ i with hΦ
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, Φ s = 2 * π * m := fun s hs => by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨0, by simp [hΦ, hn]⟩
    have hstart : ∀ i ≤ n, ∃ σ : Fin d → Circle, q (fun j => c i j (σ j)) = x i := fun i hi => by
      rcases lt_or_eq_of_le hi with hi' | rfl
      · exact hparam ((hP 0).1 i hi ▸ (hP 0).2 i hi' (t i) (left_mem_Icc.2 (ht i hi')))
      · rw [hxn, hcn]
        exact hparam ((hP 0).1 0 (Nat.zero_le _) ▸ (hP 0).2 0 hn (t 0) (left_mem_Icc.2 (ht 0 hn)))
    choose! σs hσs using hstart
    set T : ℕ → ℂ := fun i => turn (frameDet q (c i) (σs i) (Ψ (s, Complex.exp (t i * I))))
      with hT
    have key : ∀ m ≤ n,
        Complex.exp (((∑ i ∈ Finset.range m, (δ s i + θ i) : ℝ) : ℂ) * I) * T 0 = T m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < n := hm
        obtain ⟨σe, hσe⟩ := hparam ((hP s).2 m hm' (t (m + 1)) (right_mem_Icc.2 (ht m hm')))
        have hPs : ∀ i ≤ n, f (s, Complex.exp (t i * I)) = x i := (hP s).1
        have e := (hturns s hs m hm').exp_mul_turn (ht m hm') (hinj m hm'.le) (σ₀ := σs m)
          (σ₁ := σe) ((hσs m hm'.le).trans (hPs m hm'.le).symm) hσe
        have e' := hθ m hm' σe (σs (m + 1)) (hσe.trans (hPs (m + 1) hm)) (hσs (m + 1) hm)
          (Ψ (s, Complex.exp (t (m + 1) * I)))
        simp only [hT] at ih ⊢
        rw [e', ← e, ← ih hm'.le, Finset.sum_range_succ, Complex.ofReal_add, Complex.ofReal_add,
          add_mul, add_mul, Complex.exp_add, Complex.exp_add]
        ring
    have hTn : T n = T 0 := by
      have : σs n = σs 0 := hinj 0 (Nat.zero_le _) (by
        have e := hσs n le_rfl
        rw [hcn, hxn] at e
        exact e.trans (hσs 0 (Nat.zero_le _)).symm)
      simp only [hT, hexp_n, this, hcn]
    have hT0 : T 0 ≠ 0 := by
      obtain ⟨e, b, g⟩ := hϑ 0 hn (s, t 0) ⟨hs, left_mem_Icc.2 (ht 0 hn)⟩
      have : σs 0 = σ 0 (s, t 0) :=
        hinj 0 (Nat.zero_le _) ((hσs 0 (Nat.zero_le _)).trans (((hP s).1 0 (Nat.zero_le _)).symm.trans e.symm))
      simp only [hT, this]
      rw [← g]
      exact Complex.exp_ne_zero _
    have hone := key n le_rfl
    rw [hTn, mul_eq_right₀ hT0] at hone
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hone
    refine ⟨m, ?_⟩
    have h := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at h
    simp [Finset.sum_add_distrib] at h
    simp only [hΦ]
    linarith
  have hΦc : ContinuousOn (fun s => Φ s / (2 * π)) (Icc (0 : ℝ) 1) := by
    refine ((continuousOn_finsetSum _ fun i hi => ?_).add continuousOn_const).div_const _
    have hi' := Finset.mem_range.1 hi
    exact ((hϑc i hi').comp (by fun_prop) fun s hs => ⟨hs, right_mem_Icc.2 (ht i hi')⟩).sub
      ((hϑc i hi').comp (by fun_prop) fun s hs => ⟨hs, left_mem_Icc.2 (ht i hi')⟩)
  choose m hm using hint
  have hmc : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Φ s / (2 * π) = m s hs := fun s hs => by
    rw [hm s hs]
    field_simp
  have hconst : m 1 h1 = m 0 h0 := by
    have h := isPreconnected_Icc.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
      (isDiscrete_iff_discreteTopology.2 (DiscreteTopology.of_continuous_injective
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.continuous
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.injective)) hΦc
      (fun s hs => ⟨m s hs, (hmc s hs).symm⟩) h1 h0
    rw [hmc 1 h1, hmc 0 h0] at h
    exact_mod_cast h
  have hstage : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), HasPolygonIndex q n t c θ (w s) (m s hs) :=
    fun s hs => ⟨fun z => Ψ (s, z), δ s,
      isTrivialization_iff_isFrameOn.2 (IsFrameOn.pullback (f := f) (p := fun z => (s, z)) hΨ
        (by fun_prop) (fun z hz => ⟨hs, hz⟩) fun z _ => rfl),
      hturns s hs, (hm s hs).symm⟩
  have hw0 : w 0 = u := by
    simp only [hw, projIcc_left]
    exact ContinuousMap.ext fun z => H.apply_zero z
  have hw1 : w 1 = v := by
    simp only [hw, projIcc_right]
    exact ContinuousMap.ext fun z => H.apply_one z
  exact ⟨m 0 h0, hw0 ▸ hstage 0 h0, hw1 ▸ hconst ▸ hstage 1 h1⟩

include hq hfib in
omit [RiemannSurface S] in
/-- The turns of the edges in any trivialisation along a polygon give its index. -/
theorem HasPolygonIndex.sum_turns_eq {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i < n, IsCurveFamily (c i))
    {θ : ℕ → ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} (h : HasPolygonIndex q n t c θ u μ)
    {Ψ' : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {δ' : ℕ → ℝ} (hΨ' : IsTrivialization u Ψ')
    (hδ' : ∀ i < n, HasEdgeTurn q (c i) (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ' (Complex.exp (s * I))) (t i) (t (i + 1)) (δ' i)) :
    2 * π * μ = ∑ i ∈ Finset.range n, δ' i + ∑ i ∈ Finset.range n, θ i := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := h
  have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, (Ψ' z).det / (Ψ z).det ≠ 0 := fun z hz =>
    div_ne_zero (MaslovUnique.det_ne_zero hΨ' hz) (MaslovUnique.det_ne_zero hΨ hz)
  obtain ⟨L, hLc, hL⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall 0 1)
    (convex_closedBall _ _) (MaslovUnique.continuousOn_det_div_det hΨ hΨ') h0
  set h : ℝ → ℝ := fun s => (L (Complex.exp (s * I))).im with hh
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hd : ∀ i ∈ Finset.range n, δ' i - δ i = 2 * h (t (i + 1)) - 2 * h (t i) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    rw [(hδ i hi').sub_eq (hδ' i hi') (ht i hi')
      (isClosedEmbedding_torus hq hfib (hc i hi')).injective
      (L := fun s => L (Complex.exp (s * I))) (hLc.comp (by fun_prop) fun s _ => hmem s)
      fun s _ => by rw [← hL _ (hmem s), div_mul_cancel₀ _
        (MaslovUnique.det_ne_zero hΨ (hmem s))]]
    simp only [hh]
    ring
  have hsum : ∑ i ∈ Finset.range n, δ' i - ∑ i ∈ Finset.range n, δ i = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hd,
      Finset.sum_range_sub (fun i => 2 * h (t i))]
    simp only [hh, htn, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, sub_self]
  linarith

include hq hfib in
omit [RiemannSurface S] in
/-- A polygon has at most one index. -/
theorem HasPolygonIndex.unique {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i < n, IsCurveFamily (c i))
    {θ : ℕ → ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {μ μ' : ℤ}
    (h : HasPolygonIndex q n t c θ u μ) (h' : HasPolygonIndex q n t c θ u μ') : μ = μ' := by
  obtain ⟨Ψ', δ', hΨ', hδ', hμ'⟩ := h'
  have hμ := h.sum_turns_eq hq hfib ht htn hc hΨ' hδ'
  have h2 : (2 * π) * ((μ : ℝ) - μ') = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith [Real.pi_pos]
  · exact_mod_cast (show (μ : ℝ) = μ' by linarith)

include hq hfib hbij in
/-- Every polygon has exactly one index. -/
theorem existsUnique_polygonIndex {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i ≤ n, IsCurveFamily (c i))
    (hcn : c n = c 0) {x : ℕ → X} {θ : ℕ → ℝ}
    (hθ : ∀ i < n, IsCornerTurn q (c i) (c (i + 1)) (x (i + 1)) (θ i))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsPolygonMap q n t c x u) :
    ∃! μ, HasPolygonIndex q n t c θ u μ := by
  obtain ⟨μ, hμ, -⟩ := exists_polygonIndex_family hq hfib hbij ht htn hc hcn hθ
    (ContinuousMap.HomotopicWith.refl u hu)
  exact ⟨μ, hμ, fun μ' h => h.unique hq hfib ht htn (fun i hi => hc i hi.le) hμ⟩

include hq hfib hbij in
/-- Polygons that are homotopic through polygons have the same index. -/
theorem polygonIndex_congr {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i ≤ n, IsCurveFamily (c i))
    (hcn : c n = c 0) {x : ℕ → X} {θ : ℕ → ℝ}
    (hθ : ∀ i < n, IsCornerTurn q (c i) (c (i + 1)) (x (i + 1)) (θ i))
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v (IsPolygonMap q n t c x)) {μ μ' : ℤ}
    (hu : HasPolygonIndex q n t c θ u μ) (hv : HasPolygonIndex q n t c θ v μ') : μ = μ' := by
  obtain ⟨ν, hν, hν'⟩ := exists_polygonIndex_family hq hfib hbij ht htn hc hcn hθ huv
  have hc' : ∀ i < n, IsCurveFamily (c i) := fun i hi => hc i hi.le
  exact (hu.unique hq hfib ht htn hc' hν).trans (hν'.unique hq hfib ht htn hc' hv)

end FloerAnalysis.Polygon
