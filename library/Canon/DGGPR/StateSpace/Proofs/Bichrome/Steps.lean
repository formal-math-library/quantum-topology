import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordBox
import Canon.DGGPR.StateSpace.Proofs.Twists.RimCofilling

/-!
# The boxes of a word in a closing

In a closing the box of a cycle of a word is a chart that shows the graph in this box.

## Main definitions

* `DGGPR.wordFigure`: the figure of a word in a closing.

## Main results

* `DGGPR.exists_rest_wordFigure`: the chart of a box, with one rest for all graphs in it.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace Canon.SpinTQFT
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (cubePlace footColour linkRow)

universe v u

noncomputable section

namespace DGGPR

open Spanning (columnFigure columnSlab)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {L R : FreeMonoidalCategory (C × Bool)}
  (cap : RibbonDiagramB C (guideRow L R) .unit)

/-- The graphs in the box of a cycle, with the colour of the cycle. -/
abbrev WordPiece (L : FreeMonoidalCategory (C × Bool)) : Type _ :=
  Σ X : C, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair X).tensor L)

/-- The figure of a word in a closing. -/
def wordFigure (g : ℕ) (s : Shrink) (δ : ℝ)
    (link : ℕ → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (x : RibbonDiagramB.obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) (p : ℕ → WordPiece L) :
    BordismFigure C (Complement.bordism g).carrier :=
  closingImage g s ((footedFigure (linkedWord i cap (c := fun j => (p j).1) (fun j => (p j).2)
      (g + 1) x)).map (wordPlace g δ) ⊔
    ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ link j ∧ z.2.2.2 = (p j).1}, ∅))

variable {i} {g : ℕ} {s : Shrink} {δ : ℝ}
  {link : ℕ → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

theorem injective_wordPlace (g : ℕ) (hδ : 0 < δ) : Function.Injective (wordPlace g δ) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
  simp only [wordPlace, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  have h2' := (DefectTQFT.HandlebodyModel.strictMono_cubePlace g).injective h2
  have h1' : δ * (x - x') = 0 := by linarith
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linarith [(mul_eq_zero.1 h1').resolve_left hδ.ne']
  · show y = y'
    linarith
  · show z = z'
    linarith

theorem cubePlace_eq (g : ℕ) (q : ℝ) : cubePlace g q = 1 / 2 + (q + 3 / 2) / (2 * (3 * g + 6)) := by
  rw [cubePlace, Handlebody.xinv, add_div, div_div, mul_comm (_ + _) 2]

theorem contDiff_wordPlace (g : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (wordPlace g δ) := by
  unfold wordPlace cubePlace Handlebody.xinv
  fun_prop

theorem fderiv_diagonal (x₀ α y₀ β z₀ γ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (x₀ + α * p.1, y₀ + β * p.2.1, z₀ + γ * p.2.2)) p v =
      (α * v.1, β * v.2.1, γ * v.2.2) := by
  have e : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (x₀ + α * p.1, y₀ + β * p.2.1, z₀ + γ * p.2.2))
      ((α • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((β • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (γ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (((hasFDerivAt_fst (p := p)).const_mul α).const_add x₀).prodMk
      ((((hasFDerivAt_snd (p := p)).fst.const_mul β).const_add y₀).prodMk
        (((hasFDerivAt_snd (p := p)).snd.const_mul γ).const_add z₀))
  rw [e.fderiv]
  rfl

/-- The chart of a box of a word. -/
theorem chart_boxPlace (hδ : 0 < δ) {a b h r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {U : Set (ℝ × ℝ × ℝ)} (hU : U = wordPlace g δ ∘ boxPlace a b h r ⁻¹' cofillingNhd g s) :
    IsOpen U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (cofillingChart g s ∘ wordPlace g δ ∘ boxPlace a b h r) U ∧
      InjOn (cofillingChart g s ∘ wordPlace g δ ∘ boxPlace a b h r) U ∧
      ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Complement.bordism g).orientation
        (cofillingChart g s ∘ wordPlace g δ ∘ boxPlace a b h r) p := by
  subst hU
  set P := wordPlace g δ ∘ boxPlace a b h r with hP
  have hPc : ContDiff ℝ ∞ P :=
    (contDiff_wordPlace g δ).comp ((contDiff_boxPlace a b h r).of_le le_top)
  have hmaps : MapsTo P (P ⁻¹' cofillingNhd g s) (cofillingNhd g s) := fun _ h => h
  refine ⟨(isOpen_cofillingNhd g s).preimage hPc.continuous,
    (contMDiffOn_cofillingChart g s).comp hPc.contMDiff.contMDiffOn hmaps,
    (injOn_cofillingChart g s).comp
      ((injective_wordPlace g hδ).comp (injective_boxPlace hb hr)).injOn hmaps, fun p hp => ?_⟩
  refine (preservesAt_cofillingChart g s hp).comp (preservesAt_space_of_det3_pos ?_)
    (((contMDiffOn_cofillingChart g s).contMDiffAt
      ((isOpen_cofillingNhd g s).mem_nhds hp)).mdifferentiableAt (by simp))
    (hPc.differentiable (by simp) p).mdifferentiableAt
  have hg : (0 : ℝ) < 2 * (3 * g + 6) := by positivity
  have e : P = fun p => (1 / 2 - δ / 2 + δ * p.1,
      (1 / 2 + (16 / 5 * a - 1) / (2 * (3 * (g : ℝ) + 6))) +
        16 / 5 * b / (2 * (3 * (g : ℝ) + 6)) * p.2.1, (9 / 16 + h / 32) + r / 32 * p.2.2) :=
    funext fun p => by
      simp only [hP, Function.comp_apply, wordPlace, boxPlace, cubePlace_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [e]
  simp only [fderiv_diagonal, det3]
  have : 0 < δ * (16 / 5 * b / (2 * (3 * (g : ℝ) + 6)) * (r / 32)) := by positivity
  simpa using this

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] in
/-- The strands of a word start in their block. -/
theorem le_of_mem_boundary_guideRow {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (RibbonDiagramB.boundary ((FreeMonoidalCategory.unit.tensor .unit).tensor
      (guideRow L R))).pts) : a.1.1 ∈ Icc (0 : ℝ) 1 ∧ a.1.2 ∈ Icc (5 / 8 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := Boundary.mem_openSquare _ a ha
  refine ⟨Ioo_subset_Icc_self h1, ?_, h2.2.le⟩
  rcases ha with ⟨a, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ |
    ⟨a, (⟨a, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩
  · exact ha.elim
  · exact ha.elim
  · exact ha.elim
  · have := (Boundary.mem_openSquare _ a ha).2.1
    simp only [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect] at this ⊢
    linarith
  · have := (Boundary.mem_openSquare _ a ha).2.1
    simp only [Boundary.movePt, Block.rHalf, Block.app_rect] at this ⊢
    linarith

theorem exists_rest_wordFigure (hδ : 0 < δ)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    (hfeet : ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g s)
    (hlink : ∀ j, ∀ z ∈ link j, z.1 ∈ cofillingNhd g s ∧ 19 / 32 ≤ z.1.2.2)
    (x : RibbonDiagramB.obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) {m : ℕ} (hm : m < g + 1) :
    ∃ (χ : ℝ × ℝ × ℝ → (Complement.bordism g).carrier) (U : Set (ℝ × ℝ × ℝ)),
      IsOpen U ∧ closure columnSlab ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Complement.bordism g).orientation χ p) ∧
      ∀ q : ℕ → WordPiece L, ∃ H : BordismFigure C (Complement.bordism g).carrier,
        (∀ z ∈ H.1, z.1 ∉ χ '' columnSlab) ∧ (∀ c ∈ H.2, ∀ t, c.1 t ∉ χ '' closure columnSlab) ∧
        ∀ b', wordFigure i cap g s δ link x (Function.update q m ⟨(q m).1, b'⟩) =
          H ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure b') := by
  obtain ⟨a, b, h, r, hbox⟩ := exists_isBox_cycleWord i cap (g + 1) hm
  have hpos : 0 < b ∧ 0 < r := by
    obtain ⟨H, hH⟩ := hbox (fun _ => 𝟙_ C) (fun j => littleArc L (𝟙_ C)) .unit .unit x
    exact ⟨hH.pos_width, hH.pos_height⟩
  obtain ⟨hU, hχ, hinj, hor⟩ := chart_boxPlace (g := g) (s := s) hδ (a := 0 + 1 * a)
    (b := 1 * b) (h := 0 + 1 / 2 * h) (r := 1 / 2 * r) (by linarith [hpos.1])
    (by linarith [hpos.2]) rfl
  have hsub : boxPlace (0 + 1 * a) (1 * b) (0 + 1 / 2 * h) (1 / 2 * r) '' closure columnSlab ⊆
      wordCube := by
    obtain ⟨H, hH⟩ := hbox (fun _ => 𝟙_ C) (fun j => littleArc L (𝟙_ C)) .unit .unit x
    exact (hH.comp_left (RibbonDiagramB.id _)).closure_subset
  refine ⟨_, _, hU, fun p hp => hnhd _ (hsub ⟨p, hp, rfl⟩), hχ, hinj, hor, fun q => ?_⟩
  set c : ℕ → C := fun j => (q j).1 with hc
  set row := (FreeMonoidalCategory.unit.tensor .unit).tensor (guideRow L R) with hrow
  obtain ⟨H₀, hH₀⟩ := hbox c (fun j => (q j).2) .unit .unit x
  replace hH₀ := hH₀.comp_left (.struct
    (linkStruct c (g + 1) .unit ≫ (λ_ (labelRow (footColour c c) (linkRow (g + 1)))).hom))
  set H := H₀.map (boxPlace 0 1 0 (1 / 2)) ⊔ (RibbonDiagramB.struct (linkStruct c (g + 1) .unit ≫
    (λ_ (labelRow (footColour c c) (linkRow (g + 1)))).hom)).figure.map (squeeze true) with hH
  set feet := ((RibbonDiagramB.boundary row).cylinder.map fun p => (p.1, p.2.1, 18 * p.2.2 - 18)).1
  set K : Figure C := ({z | z ∈ feet ∪ H.1 ∧ -18 < z.1.2.2}, H.2) with hK
  have hfig := hH₀.figure_eq (q m).2
  have hKmem : ∀ z ∈ K.1, wordPlace g δ z.1 ∈ cofillingNhd g s ∧
      z.1 ∉ boxPlace (0 + 1 * a) (1 * b) (0 + 1 / 2 * h) (1 / 2 * r) '' columnSlab := by
    rintro z ⟨hz | hz, hz'⟩
    · obtain ⟨_, ⟨y, hy, t, ht, _, _, _, _, _, rfl⟩, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := le_of_mem_boundary_guideRow hy
      refine ⟨hfeet _ ⟨h1, h2, hz', ?_⟩, fun h => ?_⟩
      · show 18 * t - 18 ≤ 1
        linarith [ht.2]
      · have := (hH₀.column_subset h).2.2.1
        simp only at this
        linarith [ht.2]
    · obtain ⟨h1, h2⟩ := mem_cube_of_mem_figure _ (hfig.ge.1 (Or.inl hz))
      exact ⟨hnhd _ ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2, h2⟩,
        hH₀.fst_notMem z hz⟩
  refine ⟨closingImage g s (K.map (wordPlace g δ) ⊔
    ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ link j ∧ z.2.2.2 = c j}, ∅)), ?_, ?_, fun b' => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have hp' := hsub ⟨p, subset_closure hp, rfl⟩
    rcases hz with ⟨z, hz, rfl⟩ | ⟨j, -, hz, -⟩
    · exact (hKmem z hz).2 ⟨p, hp, injective_wordPlace g hδ
        (injOn_cofillingChart g s (hnhd _ hp') (hKmem z hz).1 e)⟩
    · have e' := injOn_cofillingChart g s (hnhd _ hp') (hlink j _ hz).1 e
      have h1 := (hH₀.column_subset ⟨p, hp, rfl⟩).2.2.2
      have h2 := (hlink j _ hz).2
      rw [← show _ = z.1 from e'] at h2
      simp only [wordPlace] at h2
      linarith
  · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ t ⟨p, hp, e⟩
    rcases hw₀ with ⟨w₀, hw₀, rfl⟩ | hw₀
    · have h1 := RibbonDiagramB.mem_openCube_of_mem_figure_snd _ (hfig.ge.2 (Or.inl hw₀)) (ρ t)
      rw [hρ] at e
      have h2 := hnhd (w₀.1 (ρ t))
        ⟨Ioo_subset_Icc_self h1.1.1, Ioo_subset_Icc_self h1.1.2, Ioo_subset_Icc_self h1.2⟩
      exact hH₀.snd_notMem w₀ hw₀ (ρ t) ⟨p, hp, injective_wordPlace g hδ
        (injOn_cofillingChart g s (hnhd _ (hsub ⟨p, hp, rfl⟩)) h2 e)⟩
    · exact hw₀
  · have hupd : Function.update q m ⟨(q m).1, b'⟩ =
        fun j => ⟨c j, Function.update (fun j => (q j).2) m b' j⟩ := funext fun j => by
      by_cases h : j = m
      · subst h
        simp [hc]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have hE := hH₀.figure_eq b'
    rw [hupd]
    show closingImage g s (Figure.map (wordPlace g δ) (footedFigure (linkedWord i cap
      (Function.update (fun j => (q j).2) m b') (g + 1) x)) ⊔ _) = _
    have hfoot : footedFigure (linkedWord i cap
        (Function.update (fun j => (q j).2) m b') (g + 1) x) = K ⊔ (columnFigure b').map
          (boxPlace (0 + 1 * a) (1 * b) (0 + 1 / 2 * h) (1 / 2 * r)) := by
      have e₂ := congrArg Prod.snd hE
      refine Prod.ext ?_ e₂
      have e₁ : (linkedWord i cap (Function.update (fun j => (q j).2) m b') (g + 1) x).figure.1 =
          H.1 ∪ ((columnFigure b').map
            (boxPlace (0 + 1 * a) (1 * b) (0 + 1 / 2 * h) (1 / 2 * r))).1 := congrArg Prod.fst hE
      ext z
      have hz : z ∈ ((columnFigure b').map
          (boxPlace (0 + 1 * a) (1 * b) (0 + 1 / 2 * h) (1 / 2 * r))).1 → -18 < z.1.2.2 := by
        rintro ⟨z, hz, rfl⟩
        have := (hH₀.column_subset ⟨z.1, hz.2, rfl⟩).2.2.1
        exact lt_trans (by norm_num) this
      simp only [footedFigure, e₁, hK, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨h1 | h1 | h1, h2⟩
        exacts [.inl ⟨.inl h1, h2⟩, .inl ⟨.inr h1, h2⟩, .inr h1]
      · rintro (⟨h1 | h1, h2⟩ | h1)
        exacts [⟨.inl h1, h2⟩, ⟨.inr (.inl h1), h2⟩, ⟨.inr (.inr h1), hz h1⟩]
    rw [hfoot, Figure.map_sup, sup_right_comm, closingImage, closingImage, Figure.image_sup]
    refine congrArg _ ?_
    rw [Figure.map_map (differentiable_boxPlace _ _ _ _)
      ((contDiff_wordPlace g δ).differentiable (by simp))]
    refine figureImage_map_of_differentiableAt fun z hz => ⟨?_, ?_⟩
    · exact ((contMDiffOn_cofillingChart g s).contMDiffAt ((isOpen_cofillingNhd g s).mem_nhds
        (hnhd _ (hsub ⟨z.1, subset_closure hz.2, rfl⟩)))).mdifferentiableAt (by simp)
    · exact ((contDiff_wordPlace g δ).differentiable (by simp)).comp
        (differentiable_boxPlace _ _ _ _) _

/-- The figure of a word depends on the pieces of its own cycles only. -/
theorem wordFigure_congr (x : RibbonDiagramB.obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) {c : ℕ → C}
    {b b' : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L)}
    (h : ∀ j < g + 1, b j = b' j) : wordFigure i cap g s δ link x (fun j => ⟨c j, b j⟩) =
      wordFigure i cap g s δ link x fun j => ⟨c j, b' j⟩ :=
  congrArg (fun E => closingImage g s ((footedFigure (RibbonDiagramB.comp E (.struct
      (linkStruct c (g + 1) .unit ≫ (λ_ _).hom)))).map (wordPlace g δ) ⊔ _))
    (cycleWord_congr i cap (g + 1) h .unit .unit x)

end DGGPR

end
