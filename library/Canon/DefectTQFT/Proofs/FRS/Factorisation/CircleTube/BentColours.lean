/-
The colours of the new core of a surgery beside the bent arc.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentArc
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeLoop
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeColours

/-!
# The colours of the new core beside the bent arc

A line across the core of a surgery is bent off it.  In the new tube the middle of the bent arc is
the straight strand beside the new core in the coordinates of the loop `Sg.tubeLoop R (π / 4)`,
and the rest of the graph avoids the column and the chart about the rest of the loop.  So the
vector of the old filling is a combination of those of the bent arc beside the new core of each
simple colour.

## Main definitions

* `DefectTQFT.FRS.arcPoints R ρ A`: the bent arc in the coordinates `(u, a, b)`.

## Main results

* `DefectTQFT.FRS.strand_union_arc`: the middle of the arc is the strand.
* `DefectTQFT.FRS.exists_bentColours`: the colours of the new core beside the bent arc.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real
open DGGPR.Spanning (column columnSlab columnAngle slideAngle strandPoints)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The bent arc as a ribbon in the coordinates `(u, a, b)`. -/
def arcPoints {C : Type u} (R ρ : ℝ) (A : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ x ∈ Icc (-ρ) ρ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (arcPlace R x,
    (-a) • deriv (arcPlace R) x, b • arcFraming R x + c • deriv (arcPlace R) x, A)}

variable {R ρ : ℝ}

theorem arcPlace_fst_mem (hR : 0 < R) (x : ℝ) : (arcPlace R x).1 ∈ Icc 0 π :=
  ⟨Complex.arg_nonneg_iff.2 (bendHeight_mem hR x).1, Complex.arg_le_pi _⟩

theorem columnAngle_add_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    |columnAngle t + π / 4 - π / 2| ≤ 3 * π / 32 ∧ columnAngle t + π / 4 ∈ Icc 0 π := by
  have h1 := mul_le_mul_of_nonneg_right ht.1 pi_pos.le
  have h2 := mul_le_mul_of_nonneg_right ht.2 pi_pos.le
  refine ⟨abs_le.2 ?_, ?_⟩ <;> simp only [columnAngle] <;> constructor <;>
    nlinarith [pi_pos]

/-- An angle of the arc is taken once inside its middle. -/
theorem eq_of_arcPlace_fst_eq (hR : 0 < R) {x x' : ℝ} (hx' : |x'| < 3 / 5 * R)
    (h : (arcPlace R x).1 = (arcPlace R x').1) : x = x' := by
  have hmid : ∀ y, |y| ≤ 3 / 5 * R → (arcPlace R y).1 = arccos (y / R) := fun y hy => by
    rw [(arcPlace_middle hR hy).1]
  obtain ⟨h1, h2⟩ := abs_lt.1 hx'
  have hle : ∀ y, |y| ≤ 3 / 5 * R → y / R ∈ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨(le_div_iff₀ hR).2 (by linarith [(abs_le.1 hy).1]),
      (div_le_iff₀ hR).2 (by linarith [(abs_le.1 hy).2])⟩
  rw [hmid x' hx'.le] at h
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · have hm : |max x (-(3 / 5 * R))| ≤ 3 / 5 * R :=
      abs_le.2 ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
    have hm' : max x (-(3 / 5 * R)) < x' := max_lt hlt h1
    have h3 := antitone_arcPlace_fst hR (le_max_left x (-(3 / 5 * R)))
    simp only [hmid _ hm, h] at h3
    exact absurd h3 (not_le.2 (strictAntiOn_arccos (hle _ hm) (hle _ hx'.le)
      (div_lt_div_of_pos_right hm' hR)))
  · exact heq
  · have hm : |min x (3 / 5 * R)| ≤ 3 / 5 * R :=
      abs_le.2 ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
    have hm' : x' < min x (3 / 5 * R) := lt_min hgt h2
    have h3 := antitone_arcPlace_fst hR (min_le_left x (3 / 5 * R))
    simp only [hmid _ hm, h] at h3
    exact absurd h3 (not_le.2 (strictAntiOn_arccos (hle _ hx'.le) (hle _ hm)
      (div_lt_div_of_pos_right hm' hR)))

/-- The place of the arc over an angle of the column. -/
theorem exists_arcPlace_eq_columnAngle (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    ∃ x, |x| < 3 / 5 * R ∧ arcPlace R x = (columnAngle t + π / 4, -R, 0) := by
  obtain ⟨h1, h2⟩ := columnAngle_add_mem ht
  set φ := columnAngle t + π / 4
  have hc : |cos φ| < 3 / 5 := by
    rw [show cos φ = -sin (φ - π / 2) by rw [sin_sub_pi_div_two, neg_neg], abs_neg]
    exact (abs_sin_le_abs.trans h1).trans_lt (by linarith [pi_lt_four])
  have hx : |R * cos φ| < 3 / 5 * R := by
    rw [abs_mul, abs_of_pos hR, mul_comm _ R]
    exact mul_lt_mul_of_pos_left hc hR
  refine ⟨_, hx, ?_⟩
  rw [(arcPlace_middle hR hx.le).1, mul_div_cancel_left₀ _ hR.ne', arccos_cos h2.1 h2.2]

/-- Over the angles of the column the arc is in its middle. -/
theorem arcPlace_eq_of_fst_eq (hR : 0 < R) {t x : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2)
    (h : (arcPlace R x).1 = columnAngle t + π / 4) :
    |x| < 3 / 5 * R ∧ arcPlace R x = (columnAngle t + π / 4, -R, 0) := by
  obtain ⟨x', hx', e⟩ := exists_arcPlace_eq_columnAngle hR ht
  obtain rfl := eq_of_arcPlace_fst_eq hR hx' (h.trans (by rw [e]))
  exact ⟨hx', e⟩

theorem deriv_arcPlace_middle (hR : 0 < R) {x : ℝ} (hx : |x| < 3 / 5 * R) :
    ∃ d < 0, deriv (arcPlace R) x = (d, 0, 0) := by
  have hT : bendCutoff (x / R) ≠ 0 := by
    rw [bendCutoff_of_abs_le (by
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
      exact hx.le)]
    exact one_ne_zero
  refine ⟨_, deriv_arcPlace_fst_neg hR hT, HasDerivAt.deriv ?_⟩
  refine (((contDiff_arcPlace hR).differentiable (by simp) x).fst.hasDerivAt.prodMk
    ((hasDerivAt_const x (-R)).prodMk (hasDerivAt_const x (0 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const hx] with y hy
  refine Prod.ext rfl ?_
  rw [(arcPlace_middle hR hy.le).1]

section Tube

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface} {τ : Circle × ℂ → W.carrier}
  (Sg : RT.TubeSurgery W τ)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mdifferentiable_tubePlace :
    MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) :=
  (Sg.isLocalDiffeomorph_newTube.contMDiff.comp
    ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd).contMDiff)).mdifferentiable
        (by simp)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem loopColumn_tubeLoop (R : ℝ) (q : ℝ × ℝ × ℝ) :
    RT.loopColumn (Sg.tubeLoop R (π / 4)) q = tubePlace Sg
      (columnAngle q.2.2 + π / 4, -(R * (2 * q.2.1 - 1 / 2)), -(R * (q.1 - 1 / 2))) := by
  simp [RT.loopColumn, RT.loopMap, RT.TubeSurgery.tubeLoop, tubePlace]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem loopSlide_tubeLoop (R : ℝ) (q : ℝ × ℝ × ℝ) :
    RT.loopSlide (Sg.tubeLoop R (π / 4)) q = tubePlace Sg
      (slideAngle q.2.2 + π / 4, -(R * (q.2.1 - 1 / 2)), -(R * (q.1 - 1 / 2))) := by
  simp [RT.loopSlide, RT.loopMap, RT.TubeSurgery.tubeLoop, tubePlace]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem tubePlace_eq_iff {p p' : ℝ × ℝ × ℝ} :
    tubePlace Sg p = tubePlace Sg p' ↔ Circle.exp p.1 = Circle.exp p'.1 ∧ p.2 = p'.2 := by
  rw [tubePlace, tubePlace, Sg.isOpenEmbedding_newTube.injective.eq_iff, Prod.mk.injEq,
    Complex.ext_iff, Prod.ext_iff]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The two charts about the loop are within `2 R` of the new core. -/
theorem norm_le_of_mem_column (hR : 0 < R) {y : Sg.manifold.carrier}
    (hy : y ∈ RT.loopColumn (Sg.tubeLoop R (π / 4)) '' column ∨
      y ∈ RT.loopSlide (Sg.tubeLoop R (π / 4)) '' column) :
    ∃ q, Sg.newTube q = y ∧ ‖q.2‖ ≤ 2 * R := by
  rcases hy with ⟨q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩, rfl⟩ | ⟨q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩, rfl⟩
  on_goal 1 => rw [loopColumn_tubeLoop]
  on_goal 2 => rw [loopSlide_tubeLoop]
  all_goals
    refine ⟨_, rfl, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hR, ← mul_add, mul_comm 2 R]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have e1 : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  · have e2 : |2 * q.2.1 - 1 / 2| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have e2 : |q.2.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- What is carried from farther out than `ρ` is farther out than `ρ`. -/
theorem carry_ne_newTube (he : Function.Injective τ) (hρ : 0 < ρ) {y : W.carrier}
    (hy : y ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ ρ) :
    Sg.carry y ≠ Sg.newTube q := by
  intro h
  have hyc : y ∉ Canon.coreCircle τ := by
    rintro ⟨z, rfl⟩
    exact hy ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self hρ.le⟩, rfl⟩
  have hne : Sg.carry y ∉ Canon.coreCircle Sg.newTube := Sg.image_carry.le ⟨y, hyc, rfl⟩
  have h0 : q.2 ≠ 0 := fun e => hne ⟨q.1, by rw [h, ← e]⟩
  have h1 : (Canon.exchangeCircles q).2 ≠ 0 := Canon.exchangeCircles_snd_ne_zero h0
  set z := Canon.exchangeCircles q with hz
  have hzK : z ∈ univ ×ˢ Metric.closedBall (0 : ℂ) ρ :=
    ⟨mem_univ _, mem_closedBall_zero_iff.2 ((Canon.norm_exchangeCircles_snd q).le.trans hq)⟩
  have hzc : τ z ∉ Canon.coreCircle τ := by
    rintro ⟨c, hc⟩
    exact h1 (congrArg Prod.snd (he hc)).symm
  refine hy ⟨z, hzK, Sg.injOn_carry hzc hyc ?_⟩
  rw [← Prod.mk.eta (p := z), Sg.carry_tube _ _ h1, Prod.mk.eta, hz,
    Canon.exchangeCircles_exchangeCircles h0, h]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the strand in the coordinates of the tube. -/
theorem pushPoint_loopColumn_strand (R t a b w : ℝ) (A : C) :
    pushPoint (RT.loopColumn (Sg.tubeLoop R (π / 4)))
        (((1 : ℝ) / 2, (3 : ℝ) / 4, t), ((0 : ℝ), (0 : ℝ), a), (b, (0 : ℝ), w), A) =
      pushPoint (tubePlace Sg) ((columnAngle t + π / 4, -R, 0), (π / 16 * a, 0, 0),
        (π / 16 * w, 0, -(R * b)), A) := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((π / 16) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((-(2 * R)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((-R) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
  let c : ℝ × ℝ × ℝ := (π / 2 - π / 32, R / 2, R / 2)
  have e : RT.loopColumn (Sg.tubeLoop R (π / 4)) = tubePlace Sg ∘ fun q => L q + c :=
    funext fun q => (loopColumn_tubeLoop Sg R q).trans (congrArg (tubePlace Sg) (by
      simp [L, c, columnAngle, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ring))
  have hd : HasFDerivAt (fun q => L q + c) L (((1 : ℝ) / 2, (3 : ℝ) / 4, t) : ℝ × ℝ × ℝ) :=
    L.hasFDerivAt.add_const c
  rw [e, pushPoint_comp _ (mdifferentiable_tubePlace Sg _) hd.differentiableAt, hd.fderiv]
  refine congrArg (pushPoint (tubePlace Sg)) ?_
  simp [L, c, columnAngle, Prod.ext_iff]
  ring_nf
  simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The middle of the arc is the strand beside the new core**, and the rest of the arc avoids
both charts about the loop. -/
theorem strand_union_arc (hR : 0 < R) (hRρ : R ≤ ρ) (A : C) :
    ∃ O : Set (Σ x : Sg.manifold.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
      ((O, ∅) : BordismFigure C Sg.manifold.carrier) ⊔
          RT.loopStrand (Sg.tubeLoop R (π / 4)) (A, true) =
        (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅) ∧
      ∀ z ∈ O, z.1 ∉ RT.loopColumn (Sg.tubeLoop R (π / 4)) '' columnSlab ∧
        z.1 ∉ RT.loopSlide (Sg.tubeLoop R (π / 4)) '' columnSlab := by
  refine ⟨pushPoint (tubePlace Sg) '' {z ∈ arcPoints R ρ A |
    ∀ t ∈ Ioo (-1 : ℝ) 2, z.1.1 ≠ columnAngle t + π / 4}, ?_, ?_⟩
  · refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (empty_union _)
    · rintro (⟨p, ⟨hp, -⟩, rfl⟩ | ⟨_, ⟨t, ht, a, ha, b, hb, w, rfl⟩, rfl⟩)
      · exact mem_image_of_mem _ hp
      · obtain ⟨x, hx, hxe⟩ := exists_arcPlace_eq_columnAngle hR (Ioo_subset_Icc_self ht)
        obtain ⟨d, hd, hde⟩ := deriv_arcPlace_middle hR hx
        obtain ⟨h1, h2⟩ := abs_lt.1 hx
        refine ⟨_, ⟨x, ⟨by linarith, by linarith⟩, π / 16 * a / (-d), by
          have := neg_pos.2 hd; positivity, R * b, by positivity, π / 16 * w / d, rfl⟩, ?_⟩
        simp only [outward, if_true, mul_one]
        rw [pushPoint_loopColumn_strand, hxe, hde, (arcPlace_middle hR hx.le).2]
        refine congrArg (pushPoint (tubePlace Sg)) ?_
        simp [Prod.ext_iff]
        refine ⟨?_, ?_⟩ <;> field_simp [hd.ne]
    · rintro ⟨p, hp, rfl⟩
      by_cases hP : ∀ t ∈ Ioo (-1 : ℝ) 2, p.1.1 ≠ columnAngle t + π / 4
      · exact Or.inl (mem_image_of_mem _ ⟨hp, hP⟩)
      push Not at hP
      obtain ⟨t, ht, hte⟩ := hP
      obtain ⟨x, -, a, ha, b, hb, c, rfl⟩ := hp
      obtain ⟨hx, hxe⟩ := arcPlace_eq_of_fst_eq hR (Ioo_subset_Icc_self ht) hte
      obtain ⟨d, hd, hde⟩ := deriv_arcPlace_middle hR hx
      have hd' := neg_pos.2 hd
      refine Or.inr ⟨_, ⟨t, ht, 16 / π * (a * -d), by positivity, b / R, div_pos hb hR,
        16 / π * (c * d), rfl⟩, ?_⟩
      simp only [outward, if_true, mul_one]
      rw [pushPoint_loopColumn_strand, hxe, hde, (arcPlace_middle hR hx.le).2]
      refine congrArg (pushPoint (tubePlace Sg)) ?_
      simp [Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · rintro _ ⟨p, ⟨⟨x, -, a, -, b, -, c, rfl⟩, hP⟩, rfl⟩
    constructor
    · rintro ⟨q, ⟨-, hq⟩, h⟩
      simp only [loopColumn_tubeLoop, pushPoint, tubePlace_eq_iff] at h
      exact hP _ hq (Circle.exp_injOn_Icc (a := 0) (b := π) (by linarith [pi_pos])
        (arcPlace_fst_mem hR x) (columnAngle_add_mem (Ioo_subset_Icc_self hq)).2 h.1.symm)
    · rintro ⟨q, ⟨⟨-, -, hq⟩, -⟩, h⟩
      simp only [loopSlide_tubeLoop, pushPoint, tubePlace_eq_iff, arcPlace, Prod.mk.injEq] at h
      have hn := le_norm_bendLine hR x
      nlinarith [mul_le_mul_of_nonneg_left hq hR.le]

end Tube

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- **The colours of the new core beside the bent arc.**  The vector of a filling whose graph is
a line across the core is the combination, with the dimensions as weights, of those of the bent
arc beside the new core of each simple colour. -/
theorem exists_bentColours (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {G : C}
    (π' : ∀ a : TensorCat.SimpleClass C, G ⟶ a.out)
    (ι : ∀ a : TensorCat.SimpleClass C, a.out ⟶ G)
    (hιπ : ∀ a, ι a ≫ π' a = 𝟙 _) (r : TensorCat.SimpleClass C → C) (er : ∀ a, a.out ≅ r a)
    {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) (Sg : RT.TubeSurgery W τ)
    (hax : Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) W)
    {ρ : ℝ} (hρ : 0 < ρ) (A : C)
    (hline : {z ∈ T.figure.1 | z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 ρ)} = piLine τ ρ A)
    (hcoupons : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ))
    (hends : Disjoint (τ '' (univ ×ˢ Metric.closedBall 0 ρ))
      (W.inEnd '' univ ∪ W.outEnd '' univ)) :
    ∃ R₀ > 0, ∀ R ∈ Ioc 0 R₀, ∀ n : ℤ, ∃ M : TensorCat.SimpleClass C →
        CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) Sg.manifold,
      (∀ c, (M c).figure = BordismFigure.map Sg.carry ({z ∈ T.figure.1 |
            z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, T.figure.2) ⊔
          (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅) ⊔
          (RT.loopArc (Sg.tubeLoop R (π / 4)) (r c, true) univ, ∅)) ∧
      fillingVector Z.map Z.unit (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        D⁻¹ • ∑ c, TensorCat.ribbonScalarDim k θ c.out • fillingVector Z.map Z.unit
          (⟨Sg.manifold, M c, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  obtain ⟨R₀, hR₀, hbent⟩ := exists_bentGraph he hl hint Sg T hρ A hline hcoupons hends
  refine ⟨min R₀ (ρ / 2), lt_min hR₀ (half_pos hρ), fun R hR n => ?_⟩
  have hR2 : 2 * R ≤ ρ := by linarith [hR.2.trans (min_le_right _ _)]
  have hR0 : 0 < R := hR.1
  obtain ⟨T₀, hdiff, hoff, hfig⟩ := hbent R ⟨hR0, hR.2.trans (min_le_left _ _)⟩ n
  obtain ⟨O, hO, hOavoid⟩ := strand_union_arc Sg hR0 (by linarith : R ≤ ρ) A
  have hv : fillingVector Z.map Z.unit (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
      fillingVector Z.map Z.unit (⟨W, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) :=
    congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k))
      (Z.isGraphTQFT.1.map_congr ⟨W, T, n⟩ ⟨W, T₀, n⟩ hdiff)
  set K := τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ρ)
  have hfar : ∀ y ∉ K,
      Sg.carry y ∉ RT.loopColumn (Sg.tubeLoop R (π / 4)) '' column ∧
      Sg.carry y ∉ RT.loopSlide (Sg.tubeLoop R (π / 4)) '' column := fun y hy => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    on_goal 1 => obtain ⟨q, hq, hn⟩ := norm_le_of_mem_column Sg hR0 (Or.inl h)
    on_goal 2 => obtain ⟨q, hq, hn⟩ := norm_le_of_mem_column Sg hR0 (Or.inr h)
    all_goals exact carry_ne_newTube Sg he.injective hρ hy (hn.trans hR2) hq.symm
  set rest := BordismFigure.map Sg.carry
    (({z ∈ T.figure.1 | z.1 ∉ K}, T.figure.2) : BordismFigure C W.carrier)
  obtain ⟨M, hM, hvec⟩ := Sg.exists_colours hθ hD Z π' ι hιπ r er (p := (A, true)) he hl hint hax
    (Sg.isLoopCoords_tubeLoop hR0 (π / 4)) (fun x => Sg.coreFigure_turnedTube hR0 (π / 4) x) n
    T₀ hoff (R := rest ⊔ (O, ∅)) (by rw [sup_assoc, hO, hfig]; rfl)
    (fun z hz => hz.elim
      (by
        rintro ⟨z₀, ⟨-, h⟩, rfl⟩
        exact ⟨fun hm => (hfar _ h).1 (image_mono Spanning.columnSlab_subset_column hm),
          fun hm => (hfar _ h).2 (image_mono Spanning.columnSlab_subset_column hm)⟩)
      (hOavoid z))
    (fun w hw q => hw.elim (by
      rintro ⟨w₀, h, rfl⟩
      exact hfar _ (hcoupons w₀ h q)) fun h => h.elim)
  refine ⟨M, fun c => ?_, hv.trans hvec⟩
  rw [hM c, sup_assoc rest, hO]

end DefectTQFT.FRS

end
