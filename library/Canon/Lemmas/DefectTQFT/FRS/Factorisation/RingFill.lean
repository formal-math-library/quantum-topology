/-
The figure round the circle as a figure inside the band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutClosed
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFill
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandParts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingFaces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingWindow

/-!
# The figure round the circle

The four pieces round the circle in its window, with the segments of the loop between them, are a
figure inside the band of a band layout on the sheet itself: its two exits are the middle rays at
the bottom and at the top of the loop, and its lines are those of the arc.

## Main results

* `DefectTQFT.FRS.BandLayout.exists_ringFill`: the figure.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The site of the exit on the side `b`. -/
def exitSite (b : Bool) : Fin 4 :=
  if b then 1 else 0

/-- The middle ray at that site. -/
def exitRay (b : Bool) : Fin (CapPiece.size true (exitSite b)) :=
  ⟨1, by cases b <;> simp [exitSite, CapPiece.size]⟩

/-- The height of the point at the radius `ρ` on the exit on the side `b`. -/
def exitHeight (l : ℝ) (b : Bool) (ρ : ℝ) : ℝ :=
  ringHeight (l * (2 + side b * ρ))

theorem exitHeight_le_iff {l : ℝ} (hl : 0 < l) (b : Bool) {p q : ℝ} :
    side b * exitHeight l b p ≤ side b * exitHeight l b q ↔ p ≤ q := by
  cases b <;>
    simp [exitHeight, side, strictMono_ringHeight.le_iff_le, mul_le_mul_iff_right₀ hl]
  constructor <;> intro h <;> linarith

theorem continuous_exitHeight (l : ℝ) (b : Bool) : Continuous (exitHeight l b) :=
  contDiff_ringHeight.continuous.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))

/-- Between the loop and a later point of an exit the heights lie on the exit. -/
theorem exists_exitHeight_eq (l : ℝ) (b : Bool) {p q a : ℝ} (hpq : p ≤ q)
    (ha : a ∈ uIcc (exitHeight l b p) (exitHeight l b q)) :
    ∃ ρ ∈ Icc p q, exitHeight l b ρ = a := by
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_uIcc (continuous_exitHeight l b).continuousOn ha
  rw [uIcc_of_le hpq] at hρ
  exact ⟨ρ, hρ, e⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

/-- The figure round the circle at the scale `l`: its places are the sites of the window by `e`,
each with one rectangle, between them run the segments of the loop, and the exits are on the two
lines of the band. -/
structure BandFill.IsRing {B : BandLayout hf D}
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} (F : BandFill B B.outsidePart hc)
    (l : ℝ) (e : F.Inner ≃ Fin 4) : Prop where
  carrier_eq : F.carrier = ringNet f B.width l B.layout.carrier
  line_eq : ∀ b, F.line b = bandLine f B.width (sideAngle b)
  top_eq : ∀ b, F.top b = exitHeight l b (CapPiece.apexHeight (exitSite b))
  exit_eq : ∀ b, e (F.exit b).1 = exitSite b
  marks_eq : ∀ n, F.marks n = ∅
  point_eq : ∀ n, F.point n = ringFrame f B.width l (CapPiece.place (e n))
  twists : ∀ n, (F.piece n).part.HasTwists
  out_eq : ∀ n j, (F.piece n).out j = decide (e n = 0 ∨ e n = 1)
  plaque_eq : ∀ n d, ∀ q ∈ unitSquare, (F.piece n).part.plaque d q =
    ringFrame f B.width l (CapPiece.place (e n) +
      boxSquare (CapPiece.apexWidth (e n)) (CapPiece.apexHeight (e n)) 1 1 q)
  isEmpty_inner : ∀ n, IsEmpty (F.piece n).part.Inner
  nonempty_coupon : ∀ n, Nonempty (F.piece n).part.Coupon
  exists_segments : ∃ g : F.InnerSeg ≃ Fin 4, ∀ σ, F.curve σ =
    ringFrame f B.width l ∘ fun s => CapPiece.loop (CapPiece.segTime true (g σ) s)

omit [RightRigidCategory C] in
/-- **The figure round the circle in the band of a band layout.** -/
theorem BandLayout.exists_ringFill (B : BandLayout hf D) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)
    (hc : range B.collar.map ⊆ B.outsidePart.toPart.source) :
    ∃ (F : BandFill B B.outsidePart hc) (e : F.Inner ≃ Fin 4), F.IsRing l e := by
  set r := B.width with hr_def
  have hr := B.width_pos
  have hr3 := B.width_mul
  set G := B.layout.carrier
  set Ψ := ringFrame f r l
  set W := CapPiece.box \ {(!₂[0, 3] : Plane)}
  have h3 : ∀ {a : ℝ}, |a| ≤ 3 → r * |a| < 2 * ε := fun h => IsCircleCollar.mul_abs_lt hr hr3 h
  have hW : ∀ {z : Plane}, z ∈ W → z ≠ !₂[0, 3] := fun hz h => hz.2 h
  have hinW : InjOn Ψ W := (hf.injOn_ringFrame hr hr3 hl).mono fun z hz => hW hz
  have hnarrow : ∀ z ∈ W, Ψ z ∈ bandSet f r (1 / 4) := fun z hz =>
    IsCircleCollar.ringFrame_mem_bandSet hl hl' hz
  have hwide : bandSet f r (1 / 4) ⊆ bandSet f r (13 / 16) := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ ⟨hq.1, hq.2.trans (by norm_num)⟩
  have hnt : ∀ z ∈ W, Ψ z ∉ B.outsidePart.toPart.target := fun z hz h =>
    (B.target_outsidePart.subset h) (hnarrow z hz)
  have hbound : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, x ∈ ringNet f r l G := fun x hx =>
    Or.inl (Or.inl (Or.inl ⟨B.layout.boundary_subset hx, fun ⟨q, hq, e⟩ =>
      disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (hf.bandMap_mem_interior hr (h3 (le_trans (le_of_lt hq) (by norm_num)))) (e ▸ hx)⟩))
  obtain ⟨disc, θ, P, cur, slot, hdisc, hap, hout, ha, hplaque, hempty, hcurve, htw, hray0, hR0,
    hray1, hR1, hlow,
    hhigh, hslot, hrange, hdir, hsm, hreg, hinj, hpt, hvel, himg, hcov, htail⟩ :=
    CapPiece.exists_ringPieces B.collar (Ψ := Ψ) (G := ringNet f r l G)
      (fun z hz => hf.isLocalDiffeomorphAt_ringFrame hr hr3 hl (hW hz)) hinW
      (fun z hz => hf.isPositivePair_ringFrame hr hr3 hl (hW hz))
      (fun z hz => hf.ringFrame_mem_interior hr hr3 (hW hz))
      (fun z hz => Manifold.collarTwist_of_notMem_range
        (fun h => disjoint_left.1 B.collar_free h (hwide (hnarrow z hz))) _)
      (fun z hz => hf.ringFrame_mem_ringNet_iff hr hr3 hl hl' G hz)
  -- the two exits
  set aE : Bool → ℝ := fun b => (P (exitSite b)).a (exitRay b) with haE
  set R : Bool → ℝ := fun b => (disc (exitSite b)).radius with hR
  have haR : ∀ b, aE b ∈ Ioo 0 (R b) := fun b => (P (exitSite b)).a_mem (exitRay b)
  have hR2 : ∀ b, R b ≤ 2 := fun b => by cases b <;> [exact hR0.le; exact hR1]
  have hR2' : R false < 2 := hR0
  have hpos : ∀ b, ∀ ρ ∈ Icc 0 (R b), 0 < 2 + side b * ρ := fun b ρ hρ => by
    cases b <;> simp [side] <;> linarith [hρ.1, hρ.2, hR2']
  have hline : ∀ b, ∀ ρ ∈ Icc 0 (R b), (disc (exitSite b)).rayCurve (θ _) (exitRay b) ρ =
      bandLine f r (sideAngle b) (exitHeight l b ρ) := by
    intro b ρ hρ
    refine Eq.trans ?_ (ringFrame_vertical f r l b (hpos b ρ hρ))
    cases b
    · refine (hray0 ρ hρ).trans (congrArg Ψ ?_)
      ext i; fin_cases i <;> simp [side]
      ring
    · refine (hray1 ρ hρ).trans (congrArg Ψ ?_)
      ext i; fin_cases i <;> simp [side]
      ring
  set top : Bool → ℝ := fun b => exitHeight l b (aE b) with htop
  set Ln : Bool → ℝ → X.carrier := fun b => bandLine f r (sideAngle b)
  have hh2 : ringHeight (2 * l) ∈ Ioo (0 : ℝ) (1 / 4) := by
    refine ⟨ringHeight_pos (by linarith), ?_⟩
    have h := (le_abs_self _).trans (ringHeight_le_half_abs (2 * l))
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * l)] at h
    linarith
  have hzero : ∀ b, exitHeight l b 0 = ringHeight (2 * l) := fun b => by
    simp [exitHeight, mul_comm]
  have htop0 : ∀ b, side b * ringHeight (2 * l) ≤ side b * top b := fun b =>
    hzero b ▸ (exitHeight_le_iff hl b).2 (haR b).1.le
  have htoplt : ∀ b, side b * top b < 1 / 4 := fun b => by
    have h0 : 0 < top b := ringHeight_pos (mul_pos hl (hpos b _ (Ioo_subset_Icc_self (haR b))))
    cases b <;> simp [side]
    · linarith
    · have h := (le_abs_self _).trans (ringHeight_le_half_abs (l * (2 + side true * aE true)))
      rw [abs_of_pos (mul_pos hl (hpos true _ (Ioo_subset_Icc_self (haR true))))] at h
      simp [htop, exitHeight, side] at h ⊢
      nlinarith [(haR true).2, hR2 true]
  have hspan : ∀ b, ∀ a ∈ bandLineSpan top b, |a| ≤ 1 ∧
      side b * ringHeight (2 * l) ≤ side b * a := fun b a ⟨h1, h2⟩ => by
    have h0 := htop0 b
    refine ⟨?_, h0.trans h1⟩
    cases b <;> simp [side] at h0 h1 h2 <;> rw [abs_le] <;>
      constructor <;> linarith [hh2.1, hh2.2, htoplt false, htoplt true]
  -- a point of the window on a line is on the vertical beyond the slot
  have hmeet : ∀ b, ∀ a ∈ bandLineSpan top b, ∀ z ∈ W, Ψ z = Ln b a →
      ∃ ρ, z = !₂[0, 3 + side b * (2 + side b * ρ)] ∧ aE b ≤ ρ ∧ 0 < 2 + side b * ρ ∧
        a = exitHeight l b ρ := by
    intro b a ha z hz e
    obtain ⟨x, hx, rfl, hax⟩ := (hf.ringFrame_eq_bandLine_iff hr hr3 (hW hz) b
      ((hspan b a ha).1.trans (by norm_num))).1 e
    have hh : side b * side b = 1 := side_mul_self b
    have hx' : 2 + side b * (side b * (x - 2)) = x := by linear_combination (x - 2) * hh
    refine ⟨side b * (x - 2), by rw [hx'], ?_, by rw [hx']; exact hx, by
      rw [exitHeight, hx']; exact hax⟩
    refine (exitHeight_le_iff hl b).1 ?_
    rw [exitHeight, exitHeight, hx', ← hax]
    exact ha.1
  have hoff : ∀ b, ∀ a ∈ bandLineSpan top b, ∀ i, Ψ (CapPiece.place i) ≠ Ln b a := by
    intro b a ha i e
    obtain ⟨ρ, hz, hρ, hp, -⟩ := hmeet b a ha _ (by
      rw [← CapPiece.loop_vertexAngle]; exact CapPiece.loop_mem_window true _) e
    have h0 := congrArg (fun z : Plane => z 0) hz
    have h1 := congrArg (fun z : Plane => z 1) hz
    have := (haR b).1
    fin_cases i <;> cases b <;> simp [CapPiece.place, side] at h0 h1 hp <;> linarith
  let F : BandFill B B.outsidePart hc :=
    { source_eq := B.source_outsidePart
      carrier := ringNet f r l G
      boundary_subset := hbound
      faces := (hf.faces_ringNet hr hr3 hl B.layout.isClosed_carrier B.band B.layout.faces).2
      mem_iff := fun x hx => hf.mem_ringNet_iff_of_notMem hr hr3 hl hl' B.band hx
      Inner := Fin 4
      size := CapPiece.size true
      point := fun i => Ψ (CapPiece.place i)
      disc := disc
      angle := θ
      region := fun i => (disc i).openPart
      marks := fun _ => ∅
      piece := P
      centre := fun i => (hdisc i).1
      injective_point := fun i i' e => by
        have hw : ∀ i, CapPiece.place i ∈ W := fun i => by
          rw [← CapPiece.loop_vertexAngle]; exact CapPiece.loop_mem_window true _
        have h3 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
        have h := hinW (hw i) (hw i') e
        have h0 := congrArg (fun z : Plane => z 0) h
        have h1 := congrArg (fun z : Plane => z 1) h
        fin_cases i <;> fin_cases i' <;> first
          | rfl
          | (exfalso; simp [CapPiece.place] at h0 h1; done)
          | (exfalso; simp [CapPiece.place] at h0 h1; linarith)
      star := fun i => (hdisc i).2.1
      region_apart := fun i i' h => (hap i i' h).mono (disc i).openPart_subset_carrier
        (disc i').openPart_subset_carrier
      region_outside := fun i => disjoint_left.2 fun y hy => by
        obtain ⟨z, hz, rfl⟩ := (hdisc i).2.2 ((disc i).openPart_subset_carrier hy)
        exact hnt z hz
      disc_outside := fun i => disjoint_left.2 fun y hy => by
        obtain ⟨z, hz, rfl⟩ := (hdisc i).2.2 hy
        exact hnt z hz
      bulk_iff := fun b => iff_of_true ⟨b, rfl⟩ fun _ => id
      bulk_unique := fun _ _ _ h => h.elim
      InnerSeg := Fin 4
      curve := cur
      slot := slot
      exit := fun b => ⟨exitSite b, exitRay b⟩
      slot_injective := hslot
      exit_injective := fun b b' h => by
        have := (Sigma.mk.inj_iff.1 h).1
        cases b <;> cases b' <;> simp [exitSite] at this ⊢
      range_slot := hrange.trans (Set.ext fun s => by
        refine ⟨fun ⟨h0, h1⟩ ⟨b, hb⟩ => ?_, fun h => ⟨fun e => h ⟨false, e.symm⟩,
          fun e => h ⟨true, e.symm⟩⟩⟩
        cases b
        exacts [h0 hb.symm, h1 hb.symm])
      smooth := hsm
      regular := hreg
      injective := hinj
      curve_mem := fun σ s hs => by
        obtain ⟨z, ⟨hz, hnet, -, hplace⟩, e⟩ := himg σ (mem_image_of_mem _ hs)
        rw [← e]
        refine ⟨(hf.ringFrame_mem_ringNet_iff hr hr3 hl hl' G hz).2 (Or.inl hnet),
          hf.ringFrame_mem_interior hr hr3 (hW hz), fun ⟨i, hi⟩ => hplace ⟨i, ?_⟩, hnt z hz⟩
        exact hinW (by rw [← CapPiece.loop_vertexAngle]; exact CapPiece.loop_mem_window true _)
          hz hi
      curve_point := hpt
      velocity := hvel
      directed := hdir
      tail := htail
      top := top
      top_lt := htoplt
      line := Ln
      line_smooth := fun b a ha =>
        hf.contMDiffAt_bandLine hr hr3 _ ((hspan b a ha).1.trans (by norm_num))
      line_regular := fun b a ha =>
        hf.regular_bandLine hr hr3 _ ((hspan b a ha).1.trans (by norm_num))
      line_injective := fun b b' a ha a' ha' e => by
        obtain ⟨h1, h2, -⟩ := hf.bandLine_inj hr hr3 ((hspan b a ha).1.trans (by norm_num))
          ((hspan b' a' ha').1.trans (by norm_num)) e
        refine ⟨?_, h1⟩
        cases b <;> cases b' <;> first
          | rfl
          | (exfalso; simp [sideAngle] at h2; linarith)
      line_mem := fun b a ha => by
        obtain ⟨hle, hge⟩ := hspan b a ha
        obtain ⟨hlo, hhi⟩ := abs_le.1 hle
        refine ⟨?_, hf.bandMap_mem_interior hr (h3 (hle.trans (by norm_num))),
          fun ⟨i, hi⟩ => hoff b a ha i hi⟩
        cases b <;> simp [side] at hge
        · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨hlo, hge⟩, rfl⟩))
        · exact Or.inl (Or.inr ⟨a, ⟨hge, hhi⟩, rfl⟩)
      line_ne_curve := fun b a ha σ s hs e => by
        obtain ⟨z, ⟨hz, -, hz0, -⟩, e'⟩ := himg σ (mem_image_of_mem _ hs)
        obtain ⟨ρ, hzρ, -⟩ := hmeet b a ha z hz (e'.trans e.symm)
        exact hz0 (by rw [hzρ]; simp)
      line_outside := fun b a ha hle h => B.target_outsidePart.subset h (bandMap_mem_bandSet f r
        (q := (sideAngle b, a)) (by
          obtain ⟨-, hge⟩ := hspan b a ha
          rw [abs_le]
          cases b <;> simp [side] at hle hge ⊢ <;> constructor <;> linarith [hh2.1, hh2.2]))
      line_old := fun b a ha => by
        show bandMap f r (sideAngle b, a) = id (B.arc a)
        rw [id, BandLayout.arc, arcPoint, crossingAngle_eq_sideAngle (b := b) (by linarith [ha.1])]
      exit_out := fun b => (hout _ _).trans (by cases b <;> simp [exitSite])
      exit_point := fun b => (hline b _ (Ioo_subset_Icc_self (haR b))).symm
      exit_velocity := fun b => by
        have ha := Ioo_subset_Icc_self (haR b)
        obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_ringHeight (l * (2 + side b * aE b))
        have hE : HasDerivAt (exitHeight l b) (d * (l * side b)) (aE b) :=
          hder.comp (aE b) (((((hasDerivAt_id (aE b)).const_mul (side b)).const_add 2).const_mul
            l).congr_deriv (by ring))
        have htopspan : exitHeight l b (aE b) ∈ bandLineSpan top b :=
          ⟨le_rfl, (htoplt b).trans (by norm_num)⟩
        have he : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((disc (exitSite b)).rayCurve (θ _) (exitRay b))
            (Icc 0 (R b)) (aE b) = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ln b ∘ exitHeight l b)
              (Icc 0 (R b)) (aE b) := mfderivWithin_congr (fun x hx => hline b x hx) (hline b _ ha)
        refine ⟨(d * l)⁻¹, inv_pos.2 (mul_pos hd hl), ?_⟩
        show side b • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ln b) (exitHeight l b (aE b)) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)) = (d * l)⁻¹ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
              ((disc (exitSite b)).rayCurve (θ _) (exitRay b)) (Icc 0 (R b)) (aE b) (1 : ℝ) :
                EuclideanSpace ℝ (Fin 2))
        rw [he]
        refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (d * l)⁻¹ • v)
          (Net.mfderivWithin_comp_apply_one (J := univ)
            ((hf.contMDiffAt_bandLine hr hr3 _ ((hspan b _ htopspan).1.trans
              (by norm_num))).mdifferentiableAt (by simp)).mdifferentiableWithinAt
            hE.hasDerivWithinAt univ_mem
            (uniqueDiffOn_Icc ((haR b).1.trans (haR b).2) _ ha))).symm
        rw [mfderivWithin_univ]
        exact ((smul_smul _ _ _).trans (congrArg (· • _) (by field_simp))).symm
      exit_tail := fun i b a ha hmem => by
        obtain ⟨z, hz, e⟩ := (hdisc i).2.2 hmem
        obtain ⟨ρ, hzρ, hρ, hp, haρ⟩ := hmeet b a ha z hz e
        have hm : Ψ z ∈ (disc i).carrier := e.symm ▸ hmem
        rw [hzρ] at hm
        have hρR : i = exitSite b ∧ ρ ≤ R b := by
          have := (haR b).1
          cases b <;> simp [side] at hp hm
          · obtain ⟨rfl, hy⟩ := hlow i (3 - (2 - ρ)) (by linarith) (by linarith)
              (by convert hm using 3; ext k; fin_cases k <;> simp; ring)
            exact ⟨rfl, show ρ ≤ (disc 0).radius by linarith⟩
          · obtain ⟨rfl, hy⟩ := hhigh i (3 + (2 + ρ)) (by linarith)
              (by
                have hzb := hz.1
                rw [hzρ] at hzb
                simpa [side] using hzb)
              (by convert hm using 3)
            exact ⟨rfl, show ρ ≤ (disc 1).radius by linarith⟩
        obtain ⟨rfl, hρR⟩ := hρR
        refine ⟨exitRay b, rfl, ρ, ⟨hρ, hρR⟩, ?_, fun a' ha' => ?_⟩
        · rw [hline b ρ ⟨(haR b).1.le.trans hρ, hρR⟩, ← haρ]
        · rw [haρ] at ha'
          obtain ⟨ρ', hρ', rfl⟩ := exists_exitHeight_eq l b hρ ha'
          exact ⟨ρ', hρ', (hline b ρ' ⟨(haR b).1.le.trans hρ'.1, hρ'.2.trans hρR⟩).symm⟩
      cover := fun y hy hyt => by
        have hyb : y ∈ bandSet f r (1 / 4) := not_not.1 fun h =>
          hyt (B.target_outsidePart.symm.subset h)
        obtain ⟨q, hq, hqy⟩ := hyb
        have hlines : ∀ b a, |a| ≤ 1 → side b * ringHeight (2 * l) ≤ side b * a →
            bandLine f r (sideAngle b) a = y →
            (∃ i, y = Ψ (CapPiece.place i)) ∨
            (∃ i j, ∃ ρ ∈ Ioo 0 ((P i).a j), y = (disc i).rayCurve (θ i) j ρ) ∨
            (∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, cur σ s = y) ∨
            ∃ b, ∃ a ∈ bandLineSpan top b, side b * a ≤ 1 / 4 ∧ Ln b a = y := by
          intro b a ha hge e
          obtain ⟨ha2, -⟩ := (hf.bandMap_eq_iff hr (h3 (ha.trans (by norm_num)))
            (h3 (hq.2.trans (by norm_num)))).1 (e.trans hqy.symm)
          have hle : side b * a ≤ 1 / 4 := by
            obtain ⟨l1, l2⟩ := abs_le.1 (show |a| ≤ 1 / 4 by
              rw [show a = q.2 from ha2]; exact hq.2)
            cases b <;> simp [side] <;> linarith
          rcases le_or_gt (side b * top b) (side b * a) with h | h
          · exact Or.inr (Or.inr (Or.inr ⟨b, a, ⟨h, hle.trans_lt (by norm_num)⟩, hle, e⟩))
          have hu : a ∈ uIcc (exitHeight l b 0) (exitHeight l b (aE b)) := by
            rw [hzero, mem_uIcc]
            cases b <;> simp [side, htop] at h hge
            exacts [Or.inr ⟨h.le, hge⟩, Or.inl ⟨hge, h.le⟩]
          obtain ⟨ρ, hρ, rfl⟩ := exists_exitHeight_eq l b (haR b).1.le hu
          rcases hρ.1.eq_or_lt with rfl | hρ0
          · refine Or.inl ⟨exitSite b, e.symm.trans ?_⟩
            rw [← hline b 0 (left_mem_Icc.2 ((haR b).1.trans (haR b).2).le), ← (hdisc _).1]
            simp [Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]
          · refine Or.inr (Or.inl ⟨exitSite b, exitRay b, ρ, ⟨hρ0, hρ.2.lt_of_ne fun hh => ?_⟩,
              (e.symm.trans (hline b ρ ⟨hρ0.le, hρ.2.trans (haR b).2.le⟩).symm)⟩)
            rw [hh] at h
            exact lt_irrefl _ h
        rcases hy with ((⟨-, hy⟩ | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨w, ⟨t, rfl⟩, rfl⟩
        · exact absurd ⟨q, show |q.2| < 1 from hq.2.trans_lt (by norm_num), hqy⟩ hy
        · exact hlines false a (abs_le.2 ⟨ha.1, by linarith [ha.2, hh2.2]⟩)
            (by simp [side]; exact ha.2) e
        · exact hlines true a (abs_le.2 ⟨by linarith [ha.1, hh2.1], ha.2⟩)
            (by simp [side]; exact ha.1) e
        · by_cases hp : CapPiece.loop t ∈ range CapPiece.place
          · obtain ⟨i, hi⟩ := hp
            exact Or.inl ⟨i, congrArg Ψ hi.symm⟩
          · rcases hcov _ ⟨CapPiece.loop_mem_box t, CapPiece.loop_mem_net t⟩ (fun ⟨h0, h5⟩ => by
                rw [CapPiece.loop_zero_apply, mul_eq_zero, or_iff_right two_ne_zero] at h0
                rw [CapPiece.loop_one_apply, CapPiece.height] at h5
                have hs := Real.sin_sq_add_cos_sq t
                have hsin : Real.sin t = 1 := by
                  rw [h0] at hs
                  nlinarith [Real.sin_le_one t]
                refine hp ⟨1, ?_⟩
                ext i
                fin_cases i <;>
                  (simp [CapPiece.place, CapPiece.loop, h0, hsin]; try norm_num)) hp with
              ⟨i, j, ρ, hρ, e⟩ | h
            exacts [Or.inr (Or.inl ⟨i, j, ρ, hρ, e⟩), Or.inr (Or.inr (Or.inl h))] }
  refine ⟨F, Equiv.refl _, ⟨rfl, fun b => rfl, fun b => ?_, fun b => rfl, fun n => rfl,
    fun n => rfl, htw, hout, hplaque, hempty, fun n =>
      ⟨((P n).part.slot_leg ⟨0, by fin_cases n <;> simp [CapPiece.size]⟩).choose⟩,
      Equiv.refl _, hcurve⟩⟩
  show exitHeight l b ((P (exitSite b)).a (exitRay b)) = _
  rw [ha, (CapPiece.slotRadius_exit true (Or.inl rfl) (i := exitSite b) (j := exitRay b)
    (by cases b <;> simp [CapPiece.IsExit, exitSite, exitRay])).1]

end DefectTQFT.FRS

end
