/-
The disorientation of a closed manifold with tubes.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Stripes
import Canon.Lemmas.FurtherTheory.Disorientation.Descent
import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.Lemmas.FurtherTheory.Disorientation.Tubes
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Disorientations with tubes

Tubes attached to an oriented closed manifold (`FurtherTheory.Disorientation.exists_tubes`) have the
unit spheres of their shells as the seams of a disorientation: the inversion reverses orientation,
so that the orientation of the manifold, reversed inside the unit spheres, fits.

## Main definition

* `ClarkMorrisonWalker.SmoothSurface.tubes`: this disorientation.
-/

open Set Topology Module Manifold Filter Metric FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Type} {Z : Type}

/-- The function whose level sets at the integers are the unit spheres of the shells. -/
def tubeHeight : (Σ _ : Z, shell E) ⊕ W → ℝ :=
  Sum.elim (fun a => (‖(a.2 : E)‖ ^ 2 - 1) / 4) fun _ => 1 / 2

omit [InnerProductSpace ℝ E] in
theorem tubeHeight_eq_intCast_iff (p : (Σ _ : Z, shell E) ⊕ W) (n : ℤ) :
    tubeHeight p = n ↔ n = 0 ∧ ∃ a, p = .inl a ∧ ‖(a.2 : E)‖ = 1 := by
  rcases p with a | y
  · have h1 := a.2.2.1
    have h2 := a.2.2.2
    show (‖(a.2 : E)‖ ^ 2 - 1) / 4 = n ↔ _
    constructor
    · intro h
      have h3 : (n : ℝ) < 1 := by
        rw [← h]
        nlinarith
      have h4 : (-1 : ℝ) < n := by
        rw [← h]
        nlinarith
      have h5 : n < 1 := by exact_mod_cast h3
      have h6 : -1 < n := by exact_mod_cast h4
      obtain rfl : n = 0 := by omega
      refine ⟨rfl, a, rfl, ?_⟩
      rw [Int.cast_zero] at h
      have h7 : ‖(a.2 : E)‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7
    · rintro ⟨rfl, b, hb, h⟩
      obtain rfl := Sum.inl_injective hb
      rw [h]
      norm_num
  · refine iff_of_false (fun h => ?_) (by simp)
    have h1 : (1 / 2 : ℝ) = n := h
    have h2 : (1 : ℝ) = 2 * n := by linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega

attribute [local instance] sigmaChartedSpace

/-- The disjoint union of the shells is a manifold. -/
theorem isManifold_shells (n : WithTop ℕ∞) : IsManifold 𝓘(ℝ, E) n (Σ _ : Z, shell E) :=
  isManifold_sigmaChartedSpace _ _

attribute [local instance] isManifold_shells

variable [TopologicalSpace W] [ChartedSpace E W]

theorem contMDiff_tubeHeight :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (tubeHeight : (Σ _ : Z, shell E) ⊕ W → ℝ) := by
  refine ContMDiff.sumElim ?_ contMDiff_const
  rintro ⟨z, x⟩
  refine (isLocalDiffeomorph_sigmaMk (fun _ : Z => shell E) 𝓘(ℝ, E) z x).contMDiffAt_comp_iff.1 ?_
  exact (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 4).contMDiff.contMDiffAt.comp x
    contMDiff_subtype_val.contMDiffAt

/-- The differential of the height at a point of a shell. -/
theorem mfderiv_tubeHeight (z : Z) (x : shell E) (v : E) :
    @Eq ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (tubeHeight : (Σ _ : Z, shell E) ⊕ W → ℝ)
      (.inl ⟨z, x⟩) v) (inner ℝ (x : E) v / 2) := by
  have h1 : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - 1) / 4)
      ((1 / 4 : ℝ) • (2 • innerSL ℝ (x : E))) x := by
    have h := ((hasStrictFDerivAt_norm_sq (x : E)).hasFDerivAt.sub_const 1).const_mul (1 / 4 : ℝ)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show _ = _
    ring
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : shell E → E) x
      (ContinuousLinearMap.id ℝ E) := by
    rw [← mfderiv_opens_subtype_val (I := 𝓘(ℝ, E)) (shell E) x]
    exact ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := (h1.hasMFDerivAt.comp x h2).mfderiv
  have hF := (contMDiff_tubeHeight (E := E) (W := W) (Z := Z)).mdifferentiable (by simp)
    (.inl ⟨z, x⟩)
  have h4 := mfderiv_comp x ((mdifferentiableAt_comp_inl _ _).2 hF)
    ((isLocalDiffeomorph_sigmaMk (fun _ : Z => shell E) 𝓘(ℝ, E)
      (n := 1) z).contMDiff.mdifferentiable one_ne_zero x)
  rw [mfderiv_sigmaMk, mfderiv_comp_inl] at h4
  refine (DFunLike.congr_fun (h4.symm.trans h3) v).trans ?_
  show (1 / 4 : ℝ) * (2 • inner ℝ (x : E) v) = _
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- The height has no critical point on the unit spheres and takes larger and smaller values near
each of their points. -/
theorem tubeHeight_regular (p : (Σ _ : Z, shell E) ⊕ W) (n : ℤ) (h : tubeHeight p = n) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) tubeHeight p ≠ 0 ∧ p ∈ closure {q | tubeHeight p < tubeHeight q} ∧
      p ∈ closure {q | tubeHeight q < tubeHeight p} := by
  obtain ⟨-, ⟨z, x⟩, rfl, hx⟩ := (tubeHeight_eq_intCast_iff p n).1 h
  replace hx : ‖(x : E)‖ = 1 := hx
  have hnhds : 𝓝 (x : E) = map Subtype.val (𝓝 x) :=
    ((shell E).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x).symm
  have ht : Tendsto (fun t : ℝ => t • (x : E)) (𝓝 1) (𝓝 (x : E)) := by
    have h : Continuous fun t : ℝ => t • (x : E) := by fun_prop
    simpa using h.tendsto 1
  have hn : ∀ t : ℝ, 0 < t → ‖t • (x : E)‖ = t := fun t ht => by
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have key : ∀ A : Set ℝ, (∃ᶠ t in 𝓝 (1 : ℝ), 0 < t ∧ (t ^ 2 - 1) / 4 ∈ A) →
      (Sum.inl ⟨z, x⟩ : (Σ _ : Z, shell E) ⊕ W) ∈ closure (tubeHeight ⁻¹' A) := by
    intro A hA
    rw [mem_closure_iff_frequently, nhds_inl, Sigma.nhds_mk, frequently_map, frequently_map]
    have h1 : ∃ᶠ y in 𝓝 (x : E), (‖y‖ ^ 2 - 1) / 4 ∈ A :=
      ht.frequently (hA.mono fun t ht => by rw [hn t ht.1]; exact ht.2)
    rw [hnhds, frequently_map] at h1
    exact h1
  have h0 : tubeHeight (Sum.inl ⟨z, x⟩ : (Σ _ : Z, shell E) ⊕ W) = 0 := by
    show (‖(x : E)‖ ^ 2 - 1) / 4 = 0
    rw [hx]
    norm_num
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := mfderiv_tubeHeight (W := W) z x x
    rw [h, real_inner_self_eq_norm_sq, hx] at h1
    replace h1 : (0 : ℝ) = 1 ^ 2 / 2 := h1
    norm_num at h1
  · rw [h0]
    refine key (Ioi 0) (Frequently.filter_mono (f := 𝓝[>] 1) ?_ nhdsWithin_le_nhds)
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) < t := ht
    exact ⟨by linarith, by rw [mem_Ioi]; nlinarith⟩
  · rw [h0]
    refine key (Iio 0) (Frequently.filter_mono (f := 𝓝[<] 1) ?_ nhdsWithin_le_nhds)
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    exact ⟨ht.1, by rw [mem_Iio]; nlinarith [ht.1, ht.2]⟩

section gluing

variable [FiniteDimensional ℝ E] {N : Type} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] {V : TopologicalSpace.Opens N} {D : Z × Bool → E → N}
  {G : OpenGluing (Σ _ : Z, shell E) V} {o : Manifold.Orientation 𝓘(ℝ, E) N}
  {w : Orientation ℝ E (Fin (finrank ℝ E))}

variable (Z w) in
/-- The orientation of the shells. -/
def shellOrientation :
    Manifold.Orientation 𝓘(ℝ, E) (Σ _ : Z, shell E) :=
  sigmaOrientation fun _ => (Orientation.ofModel 𝓘(ℝ, E) w).restrictOpens (shell E)

/-- Outside the unit spheres the gluing map preserves orientation, inside it reverses it. -/
theorem preservesAt_gluing (hU : ∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1)
    (hσ : ∀ a, ‖(a.2 : E)‖ ≠ 1 → (G.σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2))
    (hG : G.IsSmooth 𝓘(ℝ, E) ∞) (hD : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D k))
    (ho : ∀ k, (Orientation.ofModel 𝓘(ℝ, E) w).Preserves o (D k)) (a : Σ _ : Z, shell E)
    (ha : ‖(a.2 : E)‖ ≠ 1) :
    (shellOrientation Z w).PreservesAt
      (if 1 < ‖(a.2 : E)‖ then o.restrictOpens V else -o.restrictOpens V) G.σ a := by
  obtain ⟨z, x⟩ := a
  replace ha : ‖(x : E)‖ ≠ 1 := ha
  have hx0 : (x : E) ≠ 0 := fun h => by
    have := x.2.1
    rw [h, norm_zero] at this
    norm_num at this
  let o' : Manifold.Orientation 𝓘(ℝ, E) N := if 1 < ‖(x : E)‖ then o else -o
  have ho' : o'.restrictOpens V =
      if 1 < ‖(x : E)‖ then o.restrictOpens V else -o.restrictOpens V := by
    simp only [o']
    split_ifs
    · rfl
    · rfl
  have hmk : MDifferentiableAt (M' := Σ _ : Z, shell E) 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk z) x :=
    (isLocalDiffeomorph_sigmaMk (fun _ : Z => shell E) 𝓘(ℝ, E) (n := 1) z).contMDiff.mdifferentiable
      one_ne_zero x
  have hσd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G.σ ⟨z, x⟩ :=
    (hG.1 _ ((hU _).2 ha)).mdifferentiableAt (by simp)
  have h1 : (Orientation.ofModel 𝓘(ℝ, E) w).PreservesAt o'
      (D (z, decide (1 < ‖(x : E)‖)) ∘ turn) x := by
    have h2 := (turn_eventuallyEq ha).2
    simp only [o']
    by_cases h : 1 < ‖(x : E)‖
    · rw [if_pos h] at h2 ⊢
      exact (ho _ _).congr_of_eventuallyEq (h2.symm.fun_comp _)
    · rw [if_neg h] at h2 ⊢
      exact (Orientation.PreservesAt.comp_inversion hx0 (ho _ _)
        ((hD _ _).mdifferentiableAt (by simp))).congr_of_eventuallyEq (h2.symm.fun_comp _)
  have h3 : ((Orientation.ofModel 𝓘(ℝ, E) w).restrictOpens (shell E)).PreservesAt o'
      (fun y : shell E => (G.σ ⟨z, y⟩ : N)) x := by
    refine (Orientation.PreservesAt.comp (g := D (z, decide (1 < ‖(x : E)‖)) ∘ turn) h1
      ((Orientation.ofModel 𝓘(ℝ, E) w).restrictOpens_preserves (shell E) x) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    · exact ((hD _ _).mdifferentiableAt (by simp)).comp _
        ((isLocalDiffeomorphAt_turn hx0 ha).mdifferentiableAt (by simp))
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (turn_eventuallyEq ha).1,
        (isOpen_ne_fun (continuous_norm.comp continuous_subtype_val) continuous_const).mem_nhds
          (show ‖(x : E)‖ ≠ 1 from ha)] with y hy hy'
      exact (congrArg (fun b => D (z, b) (turn (y : E))) hy.symm).trans (hσ ⟨z, y⟩ hy').symm
  have h4 : ((Orientation.ofModel 𝓘(ℝ, E) w).restrictOpens (shell E)).PreservesAt
      (o'.restrictOpens V) (fun y : shell E => G.σ ⟨z, y⟩) x :=
    Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'.restrictOpens_preserves V _) h3
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) (hσd.comp x hmk)
  rw [← ho']
  exact Orientation.PreservesAt.of_comp_right (preserves_sigmaMk
    (fun _ : Z => (Orientation.ofModel 𝓘(ℝ, E) w).restrictOpens (shell E)) z x) h4 hσd hmk

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- What is equal at glued points is equal at all points with the same image. -/
theorem eq_of_proj_eq {X : Type*} {f : (Σ _ : Z, shell E) ⊕ V → X}
    (hf : ∀ a ∈ G.U, f (.inl a) = f (.inr (G.σ a))) {p q : (Σ _ : Z, shell E) ⊕ V}
    (h : G.proj p = G.proj q) : f p = f q := by
  rcases p with a | y <;> rcases q with b | y'
  · exact congrArg (f ∘ .inl) (G.inl_injective h)
  · obtain ⟨ha, rfl⟩ := G.inl_eq_inr_iff.1 h
    exact hf a ha
  · obtain ⟨hb, rfl⟩ := G.inl_eq_inr_iff.1 h.symm
    exact (hf b hb).symm
  · exact congrArg (f ∘ .inr) (G.inr_injective h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The points of the unit spheres are not glued. -/
theorem eq_of_proj_eq_of_tubeHeight (hU : ∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1)
    {p q : (Σ _ : Z, shell E) ⊕ V} (h : G.proj p = G.proj q) {n : ℤ} (hp : tubeHeight p = n) :
    p = q := by
  obtain ⟨-, a, rfl, ha⟩ := (tubeHeight_eq_intCast_iff p n).1 hp
  rcases q with b | y
  · exact congrArg _ (G.inl_injective h)
  · exact absurd ha ((hU a).1 (G.inl_eq_inr_iff.1 h).1)

/-- The orientations on the two sides of the unit spheres, seen in the glued manifold, are those of
the manifold. -/
theorem congr_stripesOrientation_tubeHeight_eq (hU : ∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1)
    (hσ : ∀ a, ‖(a.2 : E)‖ ≠ 1 → (G.σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2))
    (hG : G.IsSmooth 𝓘(ℝ, E) ∞) (hD : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D k))
    (ho : ∀ k, (Orientation.ofModel 𝓘(ℝ, E) w).Preserves o (D k))
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G.proj) (a : Σ _ : Z, shell E) (ha : a ∈ G.U) :
    Orientation.congr (V := E) (W := E) (diffEquiv hπ (.inl a)).toLinearEquiv
        (stripesOrientation ((shellOrientation Z w).sum (o.restrictOpens V)) tubeHeight (.inl a)) =
      Orientation.congr (V := E) (W := E) (diffEquiv hπ (.inr (G.σ a))).toLinearEquiv
        (stripesOrientation ((shellOrientation Z w).sum (o.restrictOpens V)) tubeHeight
          (.inr (G.σ a))) := by
  let oP := (shellOrientation Z w).sum (o.restrictOpens V)
  have ha' := (hU a).1 ha
  let τ : (Σ _ : Z, shell E) ⊕ V → (Σ _ : Z, shell E) ⊕ V := Sum.elim (Sum.inr ∘ G.σ) Sum.inr
  have hτd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) τ (.inl a) := by
    refine (mdifferentiableAt_comp_inl _ a).1 ?_
    exact ((ContMDiff.inr (n := 1)).contMDiffAt.comp a
      ((hG.1 a ha).of_le (by simp))).mdifferentiableAt one_ne_zero
  have hτ : ∀ᶠ z in 𝓝 (Sum.inl a), G.proj (τ z) = G.proj z := by
    rw [nhds_inl, eventually_map]
    exact G.inr_σ_eventuallyEq ha
  have h := preservesAt_gluing hU hσ hG hD ho a ha'
  have hr : ⌊(tubeHeight (.inr (G.σ a) : (Σ _ : Z, shell E) ⊕ V) : ℝ)⌋ = 0 :=
    Int.floor_eq_iff.2 (by show _ ∧ (1 / 2 : ℝ) < _; norm_num [tubeHeight])
  have h1 := a.2.2.1
  have h2 := a.2.2.2
  show _ = Orientation.congr (V := E) (W := E) (diffEquiv hπ (τ (.inl a))).toLinearEquiv _
  rw [stripesOrientation, stripesOrientation, hr, if_pos Even.zero]
  by_cases h3 : 1 < ‖(a.2 : E)‖
  · have hl : ⌊(tubeHeight (.inl a : (Σ _ : Z, shell E) ⊕ V) : ℝ)⌋ = 0 :=
      Int.floor_eq_iff.2 (by
        show _ ≤ (‖(a.2 : E)‖ ^ 2 - 1) / 4 ∧ (‖(a.2 : E)‖ ^ 2 - 1) / 4 < _
        constructor <;> push_cast <;> nlinarith)
    rw [if_pos h3] at h
    rw [hl, if_pos Even.zero]
    exact congr_diffEquiv_eq hπ ((Orientation.preservesAt_comp_inl_iff _ _ oP τ a).1
      ((Orientation.preservesAt_inr_comp_iff _ _ _ G.σ a).2 h)) hτd hτ
  · have hl : ⌊(tubeHeight (.inl a : (Σ _ : Z, shell E) ⊕ V) : ℝ)⌋ = -1 :=
      Int.floor_eq_iff.2 (by
        have h4 := lt_of_le_of_ne (not_lt.1 h3) ha'
        show _ ≤ (‖(a.2 : E)‖ ^ 2 - 1) / 4 ∧ (‖(a.2 : E)‖ ^ 2 - 1) / 4 < _
        constructor <;> push_cast <;> nlinarith)
    rw [if_neg h3] at h
    rw [hl, if_neg (by decide)]
    exact congr_diffEquiv_eq hπ
      ((Orientation.preservesAt_comp_inl_iff _ (o.restrictOpens V) oP τ a).1
        ((Orientation.preservesAt_inr_comp_iff _ _ _ G.σ a).2
          (Orientation.preservesAt_neg_left_iff.2 h))) hτd hτ

variable [IsManifold 𝓘(ℝ, E) ∞ G.Space]

/-- **Disorientations with tubes**: the seams are the unit spheres of the shells, the fringes point
out of them, and the orientation of the manifold is reversed inside. -/
def tubes (hU : ∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1)
    (hσ : ∀ a, ‖(a.2 : E)‖ ≠ 1 → (G.σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2))
    (hG : G.IsSmooth 𝓘(ℝ, E) ∞) (hD : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D k))
    (ho : ∀ k, (Orientation.ofModel 𝓘(ℝ, E) w).Preserves o (D k)) :
    Khovanov.DisorientedManifold 𝓘(ℝ, E) G.Space :=
  descend (stripes ((shellOrientation Z w).sum (o.restrictOpens V)) tubeHeight contMDiff_tubeHeight
      tubeHeight_regular) (OpenGluing.isLocalDiffeomorph_proj hG) G.surjective_proj
    (fun p q h ⟨n, hn⟩ => ⟨n, by rw [← eq_of_proj_eq_of_tubeHeight hU h hn]; exact hn⟩)
    (fun p q h _ _ => eq_of_proj_eq (f := fun p => Orientation.congr (V := E) (W := E)
        (diffEquiv (OpenGluing.isLocalDiffeomorph_proj hG) p).toLinearEquiv
          (stripesOrientation ((shellOrientation Z w).sum (o.restrictOpens V)) tubeHeight p))
      (congr_stripesOrientation_tubeHeight_eq hU hσ hG hD ho _) h)
    (fun p q h ⟨n, hn⟩ _ => by
      obtain rfl := eq_of_proj_eq_of_tubeHeight hU h hn
      rfl)

end gluing

end ClarkMorrisonWalker.SmoothSurface
