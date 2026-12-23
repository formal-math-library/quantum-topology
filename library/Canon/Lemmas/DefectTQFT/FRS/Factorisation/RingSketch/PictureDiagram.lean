/-
The diagram of a picture of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Compare
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# The diagram of a picture of the ring

Curves and upright rectangles which are a picture of the ring, stand vertically at the four feet
and are joined at the legs make a diagram on the graph of the ring column with any framings which
point to the depth at the feet and have a positive depth at the legs.  If across every ribbon the
framing omits a ray with negative real part, the value is the cap with the coupon `h` inside the
ring.

## Main results

* `DefectTQFT.FRS.exists_ringPictureDiagram`: the diagram and its value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open DefectTQFT.FrobeniusNetwork.Standard (up)
open RibbonDiagramB (boundary isCentred_boundary rowEval)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- Curves stay apart at the start of the three stages. -/
theorem StageApart.ne_start {p p' q q' : ℝ × ℝ × ℝ} (h : StageApart p p' q q') : p ≠ q := by
  intro e
  have h0 : IsStage (0, 0, 0) :=
    ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, Or.inl ⟨rfl, rfl⟩⟩
  refine h.ne h0 ?_
  simp only [stagePoint, sub_zero, _root_.one_mul, zero_mul, add_zero]
  exact e

/-- The velocity at the start of the stages and the depth are independent. -/
theorem StageSteep.independent {v v' : ℝ × ℝ × ℝ} (h : StageSteep v v') :
    LinearIndependent ℝ ![v, ((1, 0, 0) : ℝ × ℝ × ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, _root_.mul_one] at e
  obtain ⟨e1, e2, e3⟩ := e
  have ha : a = 0 := by
    rcases h.1 with h | h
    · exact (mul_eq_zero.1 e3).resolve_right h
    · exact (mul_eq_zero.1 e2).resolve_right (left_ne_zero_of_mul h.ne')
  exact ⟨ha, by simpa [ha] using e1⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {V V' : C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The diagram of a picture with framings which point to the depth at the feet and have a
positive depth at the legs. -/
theorem exists_ringPictureShape (h : V ⟶ (V'ᘁ : C)) {γ ν : Fin 8 → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ} {P₀ M z₀ : ℝ}
    (hP : IsRingPicture γ κ Q Z P₀ M z₀) (hγ : ∀ r, ContDiff ℝ ∞ (γ r))
    (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hindep : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ r) s, ν r s])
    (hfeet : γ 0 0 = (1 / 2, 1 / 4, 0) ∧ γ 1 0 = (1 / 2, 3 / 4, 0) ∧
      γ 3 1 = (1 / 2, 1 / 4, 1) ∧ γ 6 1 = (1 / 2, 3 / 4, 1))
    (hstill : ∀ b ∈ ringFreeEnds, ν b.1 (level b.2) = (1, 0, 0) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (γ b.1 s).1 = 1 / 2 ∧
        (γ b.1 s).2.1 = (γ b.1 (level b.2)).2.1 ∧ ν b.1 s = (1, 0, 0))
    (hcube : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, (r, e) ∈ ringFreeEnds → s ≠ level e) →
      γ r s ∈ openCube)
    (hbox : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ openCube)
    (hlegs : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (γ b.1) (fun _ => (1, 0, 0)) (κ c) b.2 top x)
        (ringColumnLegs c top) xs)
    (hdepth : ∀ c top, ∀ b ∈ ringColumnLegs c top, 0 < (ν b.1 (level b.2)).1) :
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      d.shape = ⟨ringColumnGraph, ringColumnColouring A V V' h, γ, ν, κ⟩ := by
  have hfd : ∀ c q v, fderiv ℝ (κ c) q v = (0, v.1 * deriv (Q c) q.1, v.2 * deriv (Z c) q.2) :=
    fun c => (hP.box c).fderiv_apply
  obtain ⟨g0, g1, g3, g6⟩ := hfeet
  refine ⟨{
    graph := ringColumnGraph
    colouring := ringColumnColouring A V V' h
    strand := γ
    framing := ν
    plaque := κ
    boundary_covered := fun top a ha => ?_
    plaque_upward := fun c q hq => ?_
    strand_contDiff := hγ
    framing_contDiff := hν
    plaque_contDiff := fun c => ?_
    framing_independent := hindep
    plaque_immersion := fun c q hq => ?_
    annular_periodic := fun r hr => by simp [ringColumnGraph] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := fun c c' q q' hq hq' e => ?_
    strand_plaque := fun r c s q hs hq e => ?_
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs hf => hcube r s hs fun e he =>
      hf e ((isFree_ringColumn _).2 he)
    plaque_mem_openCube := hbox
    free_end := fun b hb => ?_ }, rfl⟩
  · rw [boundary_ringColumn A top V V'] at ha
    cases top <;> simp at ha <;> rcases ha with rfl | rfl
    · exact ⟨((0 : Fin 8), false), ⟨rfl, by decide⟩, by simpa [level] using g0⟩
    · exact ⟨((1 : Fin 8), false), ⟨rfl, by decide⟩, by simpa [level] using g1⟩
    · exact ⟨((3 : Fin 8), true), ⟨rfl, by decide⟩, by simpa [level] using g3⟩
    · exact ⟨((6 : Fin 8), true), ⟨rfl, by decide⟩, by simpa [level] using g6⟩
  · erw [hfd]
    simpa using (hP.box c).climbing q.2 hq.2
  · rw [funext (hP.box c).eq]
    exact contDiff_const.prodMk (((hP.box c).smooth.1.comp contDiff_fst).prodMk
      ((hP.box c).smooth.2.comp contDiff_snd))
  · intro v w e
    erw [hfd, hfd] at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (mul_right_cancel₀ ((hP.box c).rising q.1 hq.1).ne' e.2.1)
      (mul_right_cancel₀ ((hP.box c).climbing q.2 hq.2).ne' e.2.2)
  · by_cases hrs : (r, s) = (r', s')
    · exact ⟨(Prod.mk.inj hrs).1, Or.inl (Prod.mk.inj hrs).2⟩
    · exact absurd e (hP.apart r r' hs hs' hrs).ne_start
  · by_cases hc : c = c'
    · subst hc
      rw [(hP.box c).eq, (hP.box c).eq] at e
      simp only [Prod.mk.injEq] at e
      exact ⟨rfl, Prod.ext ((hP.box c).strictMonoOn.1.injOn hq.1 hq'.1 e.2.1)
        ((hP.box c).strictMonoOn.2.injOn hq.2 hq'.2 e.2.2)⟩
    · exact absurd e (hP.squares_apart hc hq hq').ne_start
  · rcases hP.avoid r c hs hq with h | h
    · exact h
    · exact absurd e h.ne_start
  · obtain ⟨xs, h1, h2, h3⟩ := hlegs c top
    refine ⟨xs, h1, h2, List.forall₂_iff_get.2 ⟨(List.forall₂_iff_get.1 h3).1, fun i hi hi' => ?_⟩⟩
    obtain ⟨hp, hv, -⟩ := (List.forall₂_iff_get.1 h3).2 i hi hi'
    refine ⟨hp, hv, ?_⟩
    have hν0 := hdepth c top _ (List.get_mem _ ⟨i, hi⟩)
    have hx : xs.get ⟨i, hi'⟩ ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (h2 _ (List.get_mem _ _))
    have ht : (level top : ℝ) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
    erw [hfd, hfd]
    simp only [det3, _root_.one_mul, zero_mul, mul_zero, zero_sub, sub_zero, add_zero, mul_neg]
    have := mul_pos ((hP.box c).rising _ hx) (mul_pos ((hP.box c).climbing _ ht) hν0)
    linarith
  · obtain ⟨r, e⟩ := b
    have hm : (r, e) ∈ ringFreeEnds := (isFree_ringColumn (r, e)).1 hb
    obtain ⟨hνe, hev⟩ := hstill (r, e) hm
    have key : ∀ top Y (X : C), γ r (level e) = (1 / 2, Y, level top) →
        ((1 / 2, Y), (1, 0), X, true) ∈ (if top then boundary (up A ⊗ up A)
          else boundary (up V ⊗ up V')).pts →
        (ringColumnColouring A V V' h).ribbon r = X → ringColumnGraph.upward (r, e) top = true →
        ∃ top, ∃ a ∈ (if top then boundary (up A ⊗ up A) else boundary (up V ⊗ up V')).pts,
          (ringColumnColouring A V V' h).ribbon r = a.2.2.1 ∧
            a.2.2.2 = ringColumnGraph.upward (r, e) top ∧
            IsVerticalEnd (γ r) (ν r) e top a.1 a.2.1 :=
      fun top Y X hp ha hX hu => ⟨top, _, ha, hX, hu.symm, hp, hνe,
        hev.mono fun s hs => ⟨hs.1, hs.2.1.trans (by rw [hp]), hs.2.2.trans hνe.symm⟩⟩
    have hcases : ∀ p : Fin 8 × Bool, p ∈ ringFreeEnds →
        p = (0, false) ∨ p = (1, false) ∨ p = (3, true) ∨ p = (6, true) := fun p hp => by
      simpa [ringFreeEnds] using hp
    rcases hcases (r, e) hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key false (1 / 4) V (by simpa [level] using g0)
        (by rw [boundary_ringColumn]; simp) rfl rfl
    · exact key false (3 / 4) V' (by simpa [level] using g1)
        (by rw [boundary_ringColumn]; simp) rfl rfl
    · exact key true (1 / 4) A (by simpa [level] using g3)
        (by rw [boundary_ringColumn]; simp) rfl rfl
    · exact key true (3 / 4) A (by simpa [level] using g6)
        (by rw [boundary_ringColumn]; simp) rfl rfl

/-- **The diagram of a picture of the ring and its value.** -/
theorem exists_ringPictureDiagram (h : V ⟶ (V'ᘁ : C)) {γ ν : Fin 8 → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ} {P₀ M z₀ : ℝ}
    (hP : IsRingPicture γ κ Q Z P₀ M z₀) (hγ : ∀ r, ContDiff ℝ ∞ (γ r))
    (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hindep : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ r) s, ν r s])
    (hfeet : γ 0 0 = (1 / 2, 1 / 4, 0) ∧ γ 1 0 = (1 / 2, 3 / 4, 0) ∧
      γ 3 1 = (1 / 2, 1 / 4, 1) ∧ γ 6 1 = (1 / 2, 3 / 4, 1))
    (hstill : ∀ b ∈ ringFreeEnds, ν b.1 (level b.2) = (1, 0, 0) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (γ b.1 s).1 = 1 / 2 ∧
        (γ b.1 s).2.1 = (γ b.1 (level b.2)).2.1 ∧ ν b.1 s = (1, 0, 0))
    (hcube : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, (r, e) ∈ ringFreeEnds → s ≠ level e) →
      γ r s ∈ openCube)
    (hbox : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ openCube)
    (hlegs : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (γ b.1) (fun _ => (1, 0, 0)) (κ c) b.2 top x)
        (ringColumnLegs c top) xs)
    (hdepth : ∀ c top, ∀ b ∈ ringColumnLegs c top, 0 < (ν b.1 (level b.2)).1)
    (homit : ∀ r, ∃ k : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      (depthCoord (deriv (γ r) s) (ν r s)).im = k * (depthCoord (deriv (γ r) s) (ν r s)).re →
        0 < (depthCoord (deriv (γ r) s) (ν r s)).re) :
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      d.shape = ⟨ringColumnGraph, ringColumnColouring A V V' h, γ, ν, κ⟩ ∧
        d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval (up V ⊗ up V')).hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫
            (rowEval (up A ⊗ up A)).inv := by
  obtain ⟨d, hd⟩ := exists_ringPictureShape A h hP hγ hν hindep
    ⟨hfeet.1, hfeet.2.1, hfeet.2.2.1, hfeet.2.2.2⟩ hstill hcube hbox hlegs hdepth
  obtain ⟨d', hd'⟩ := exists_ringPictureShape A (ν := fun _ _ => (1, 0, 0)) h hP hγ
    (fun _ => contDiff_const) (fun r s hs => (hP.steep hγ r hs).independent) hfeet
    (fun b hb => ⟨rfl, (hstill b hb).2.mono fun s hs => ⟨hs.1, hs.2.1, rfl⟩⟩)
    hcube hbox hlegs (fun _ _ _ _ => one_pos)
  refine ⟨d, hd, ?_⟩
  rw [← Diagram.ofShape_eq d _ hd,
    presentedVal_eq_of_depthFramed hθ (isCentred_boundary _) (isCentred_boundary _)
      (D := d.ofShape _ hd) (D' := d') hd' (fun _ => rfl)
      (fun c q _ v => by
        change (fderiv ℝ (κ c) q v).1 = 0
        rw [(hP.box c).fderiv_apply])
      homit]
  exact presentedVal_ringPicture A hθ h hP hfeet d' hd'

end DefectTQFT.FRS

end
