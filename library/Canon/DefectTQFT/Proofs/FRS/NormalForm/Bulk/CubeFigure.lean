/-
The figure of a clear network in the cube over the columns of a bulk insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.FieldDrawing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.MiddleLine

/-!
# The cube over the columns of a bulk insertion shows the drawing of the field

When the two vertical ribbons of a clear frame are read in the cube as a pair of column curves,
the network shows in the column over the cube the drawing of the field with these columns, the
straight lines over its boundaries continuing it, and nothing else.  Two such networks whose
drawings have one value, and which are alike outside, give one vector.

## Main definitions

* `DefectTQFT.FRS.Network.IsReadInCube`: the reading of the two vertical ribbons.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.strandFigure_cube`,
  `DefectTQFT.FRS.Network.IsPrepared.couponFigure_cube`: the figures in the cube.
* `DefectTQFT.FRS.fillingVector_eq_of_columns`: equal vectors.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (Figure Boundary Diagram unitSquare level outward IsSameCoupon)
open DGGPR.Spanning (column columnSlab shift squash)
open DefectTQFT.RT (drawingColumn)
open DGGPR (DecoratedCobordism DecoratedSurface)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The coloured points over `p` of tangent along `τ` and framing in the class of `n`. -/
def figureClass {C : Type u} (p τ n : ℝ × ℝ × ℝ) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (p, a • τ, b • n + c • τ, X)}

theorem figureClass_smul {C : Type u} (p τ n : ℝ × ℝ × ℝ) (X : C) {l : ℝ} (hl : 0 < l) :
    figureClass p (l • τ) n X = figureClass p τ n X := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨a * l, mul_pos ha hl, b, hb, c * l, by simp only [smul_smul]⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨a / l, div_pos ha hl, b, hb, c / l, by simp only [smul_smul, div_mul_cancel₀ _ hl.ne']⟩

/-- The derivative of the cube inverts that of the coordinates. -/
theorem fderiv_cubeMap_fderiv_cubeCoord (κ : ℝ) (u v : ℝ × ℝ × ℝ) :
    fderiv ℝ (cubeMap κ) (cubeCoord κ u) (fderiv ℝ (cubeCoord κ) u v) = v := by
  have := fderiv_comp u ((contDiff_cubeMap κ).differentiable (by simp) (cubeCoord κ u))
    ((contDiff_cubeCoord κ).differentiable (by simp) u)
  rw [show cubeMap κ ∘ cubeCoord κ = id from funext (cubeMap_cubeCoord κ), fderiv_id] at this
  exact (DFunLike.congr_fun this v).symm

/-- The places on the vertical lines below the cube. -/
theorem cubeCoord_below (κ : ℝ) {above : Bool} {η : ℝ} (hη : 1 / 4 ≤ columnSide above * η) :
    cubeCoord κ (η, 0, 0) = (1 / 2, if above then 3 / 10 else 7 / 10,
      (1 / 4 - columnSide above * η) * (2 / 5)) := by
  cases above <;> simp only [columnSide, Bool.false_eq_true, if_false, if_true] at hη ⊢
  · rw [cubeCoord_vertical κ (by rw [abs_of_neg (by linarith)]; linarith), if_neg (by linarith),
      abs_of_neg (show η < 0 by linarith)]
    ring_nf
  · rw [cubeCoord_vertical κ (by rw [abs_of_pos (by linarith)]; linarith), if_pos (by linarith),
      abs_of_pos (show 0 < η by linarith)]
    ring_nf

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U A V : C} {κ s₁ : ℝ}

/-- **The figure of the drawing of the field in the column**: the two columns, continued downwards
on straight lines, and the middle line outside the field. -/
theorem mem_drawingColumn_fieldDrawing (f : U ⊗ A ⊗ V ⟶ A) (Q : ColumnCurves κ s₁) (h₁ : 0 < s₁)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (drawingColumn (fieldBottom U A V) (fieldTop A) (fieldDrawing f Q h₁).figure).1 ↔
      z.1 ∈ columnSlab ∧
        ((∃ ab : Bool, ∃ u ∈ Icc (0 : ℝ) 1, z ∈ figureClass (Q.curve ab u) (deriv (Q.curve ab) u)
            (Q.curveFraming ab u) (if ab then U else V)) ∨
          (∃ ab : Bool, ∃ x ≤ (0 : ℝ), z ∈ figureClass (1 / 2, if ab then 3 / 10 else 7 / 10, x)
            (0, 0, 1) (1, 0, 0) (if ab then U else V)) ∨
          ∃ x : ℝ, (x ≤ 1 / 2 ∨ 9 / 10 ≤ x) ∧
            z ∈ figureClass (1 / 2, 1 / 2, x) (0, 0, 1) (1, 0, 0) A) := by
  have hshift : ∀ a p, fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p =>
    (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).add_const a)) |>.congr_fderiv
        (by ext <;> simp) : HasFDerivAt (shift a) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p).fderiv
  -- the straight lines over a boundary
  have hcyl : ∀ (B : Boundary C) (a : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      (∀ b ∈ B.pts, b.2.1 = (1, 0) ∧ b.2.2.2 = true) →
      (z ∈ (B.cylinder.map (shift a)).1 ↔ ∃ b ∈ B.pts, ∃ t ∈ Icc (0 : ℝ) 1,
        z ∈ figureClass (b.1.1, b.1.2, t + a) (0, 0, 1) (1, 0, 0) b.2.2.1) := fun B a z hB => by
    constructor
    · rintro ⟨y, ⟨b, hb, t, ht, x, hx, y', hy, w, rfl⟩, rfl⟩
      refine ⟨b, hb, t, ht, x, hx, y', hy, w, ?_⟩
      simp [hshift, (hB b hb).1, (hB b hb).2, outward, shift]
    · rintro ⟨b, hb, t, ht, x, hx, y', hy, w, rfl⟩
      refine ⟨_, ⟨b, hb, t, ht, x, hx, y', hy, w, rfl⟩, ?_⟩
      simp [hshift, (hB b hb).1, (hB b hb).2, outward, shift]
  have hbot : ∀ b ∈ (fieldBottom U A V).pts, b.2.1 = ((1, 0) : ℝ × ℝ) ∧ b.2.2.2 = true := by
    rintro b (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have htop : ∀ b ∈ (fieldTop A).pts, b.2.1 = ((1, 0) : ℝ × ℝ) ∧ b.2.2.2 = true := by
    rintro b rfl
    exact ⟨rfl, rfl⟩
  have hmid : ∀ (a b s : ℝ), deriv (middleLine a b) s = (b - a) • ((0, 0, 1) : ℝ × ℝ × ℝ) :=
    fun a b s => by
      have h : HasDerivAt (middleLine a b) ((b - a) • ((0, 0, 1) : ℝ × ℝ × ℝ)) s := by
        refine ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
          (((hasDerivAt_id s).const_mul (b - a)).const_add a))).congr_deriv ?_
        simp
      exact h.deriv
  have hline : ∀ (a b s : ℝ), a < b →
      figureClass (middleLine a b s) (deriv (middleLine a b) s) (1, 0, 0) A =
        figureClass (1 / 2, 1 / 2, a + (b - a) * s) (0, 0, 1) (1, 0, 0) A := fun a b s hab => by
    rw [hmid, figureClass_smul _ _ _ _ (sub_pos.2 hab)]
    rfl
  have hrib : z ∈ (fieldDrawing f Q h₁).figure.1 ↔
      (∃ ab : Bool, ∃ u ∈ Icc (0 : ℝ) 1, z ∈ figureClass (Q.curve ab u) (deriv (Q.curve ab) u)
        (Q.curveFraming ab u) (if ab then U else V)) ∨
      (∃ s ∈ Icc (0 : ℝ) 1,
        z ∈ figureClass (1 / 2, 1 / 2, 0 + (1 / 2 - 0) * s) (0, 0, 1) (1, 0, 0) A)
      ∨ ∃ s ∈ Icc (0 : ℝ) 1,
        z ∈ figureClass (1 / 2, 1 / 2, 9 / 10 + (1 - 9 / 10) * s) (0, 0, 1) (1, 0, 0) A := by
    have h0 : ∀ r : Fin 4, (∃ s ∈ Icc (0 : ℝ) 1, z ∈ figureClass (fieldStrand Q r s)
        (deriv (fieldStrand Q r) s) (fieldFraming Q r s) ((fieldColouring f).ribbon r)) ↔
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ((fieldDrawing f Q h₁).strand r s,
            (a * outward ((fieldDrawing f Q h₁).graph.dir r)) •
              deriv ((fieldDrawing f Q h₁).strand r) s,
            b • (fieldDrawing f Q h₁).framing r s + c • deriv ((fieldDrawing f Q h₁).strand r) s,
            (fieldDrawing f Q h₁).colouring.ribbon r) := fun r => by
      simp [figureClass, fieldDrawing, fieldGraph, outward]
    show (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, _) ↔ _
    refine (exists_congr fun r => (h0 r).symm).trans ?_
    constructor
    · rintro ⟨r, s, hs, hz⟩
      fin_cases r
      · exact Or.inl ⟨true, s, hs, hz⟩
      · exact Or.inr (Or.inl ⟨s, hs, (hline _ _ s (by norm_num)).subset hz⟩)
      · exact Or.inl ⟨false, s, hs, hz⟩
      · exact Or.inr (Or.inr ⟨s, hs, (hline _ _ s (by norm_num)).subset hz⟩)
    · rintro (⟨ab, s, hs, hz⟩ | ⟨s, hs, hz⟩ | ⟨s, hs, hz⟩)
      · cases ab
        · exact ⟨(2 : Fin 4), s, hs, hz⟩
        · exact ⟨(0 : Fin 4), s, hs, hz⟩
      · exact ⟨(1 : Fin 4), s, hs, (hline _ _ s (by norm_num)).superset hz⟩
      · exact ⟨(3 : Fin 4), s, hs, (hline _ _ s (by norm_num)).superset hz⟩
  show (z ∈ _ ∪ _ ∪ _ ∧ z.1 ∈ columnSlab) ↔ _
  rw [mem_union, mem_union, hcyl _ _ _ hbot, hcyl _ _ _ htop, hrib]
  constructor
  · rintro ⟨(⟨b, hb, t, ht, hz⟩ | hz) | ⟨b, hb, t, ht, hz⟩, hs⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨hs, Or.inr (Or.inl ⟨true, t + -1, by linarith [ht.2], hz⟩)⟩
      · exact ⟨hs, Or.inr (Or.inr ⟨t + -1, Or.inl (by linarith [ht.2]), hz⟩)⟩
      · exact ⟨hs, Or.inr (Or.inl ⟨false, t + -1, by linarith [ht.2], hz⟩)⟩
    · rcases hz with hz | ⟨s, hs', hz⟩ | ⟨s, hs', hz⟩
      · exact ⟨hs, Or.inl hz⟩
      · exact ⟨hs, Or.inr (Or.inr ⟨_, Or.inl (by linarith [hs'.2]), hz⟩)⟩
      · exact ⟨hs, Or.inr (Or.inr ⟨_, Or.inr (by linarith [hs'.1]), hz⟩)⟩
    · obtain rfl := hb
      exact ⟨hs, Or.inr (Or.inr ⟨t + 1, Or.inr (by linarith [ht.1]), hz⟩)⟩
  · rintro ⟨hs, hz | ⟨ab, x, hx, hz⟩ | ⟨x, hx, hz⟩⟩
    · exact ⟨Or.inl (Or.inr (Or.inl hz)), hs⟩
    · have hz1 : z.1.2.2 = x := by
        obtain ⟨a, -, b, -, c, rfl⟩ := hz
        rfl
      refine ⟨Or.inl (Or.inl ?_), hs⟩
      refine ⟨((1 / 2, if ab then 3 / 10 else 7 / 10), (1, 0), (if ab then U else V), true), ?_,
        x + 1, ⟨by linarith [hs.2.1], by linarith⟩, by simpa using hz⟩
      cases ab <;> simp [fieldBottom]
    · have hz1 : z.1.2.2 = x := by
        obtain ⟨a, -, b, -, c, rfl⟩ := hz
        rfl
      refine ⟨?_, hs⟩
      rcases hx with hx | hx
      · rcases le_or_gt x 0 with h0 | h0
        · exact Or.inl (Or.inl ⟨((1 / 2, 1 / 2), (1, 0), A, true), Or.inr (Or.inl rfl), x + 1,
            ⟨by linarith [hs.2.1], by linarith⟩, by simpa using hz⟩)
        · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩, ?_⟩)))
          rwa [show 0 + (1 / 2 - 0) * (2 * x) = x by ring]
      · rcases le_or_gt x 1 with h0 | h0
        · refine Or.inl (Or.inr (Or.inr (Or.inr ⟨10 * x - 9, ⟨by linarith, by linarith⟩, ?_⟩)))
          rwa [show 9 / 10 + (1 - 9 / 10) * (10 * x - 9) = x by ring]
        · exact Or.inr ⟨((1 / 2, 1 / 2), (1, 0), A, true), rfl, x - 1,
            ⟨by linarith, by linarith [hs.2.2]⟩, by simpa using hz⟩

end Drawing

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X} {Λ κ : ℝ}

namespace BulkFrame

variable {F : BulkFrame X b} {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {s : ℝ} {u τ n : ℝ × ℝ × ℝ}

omit [RightRigidCategory C] in
theorem Shows.smul_direction {h : X.carrier → ℝ} (hS : F.Shows h Λ f ν s u τ n) {c : ℝ}
    (hc : 0 < c) : F.Shows h Λ f ν s u (c • τ) n := by
  obtain ⟨hu, ⟨l, hl, hv⟩, β, hβ, γ, hn⟩ := hS
  refine ⟨hu, ⟨l / c, div_pos hl hc, ?_⟩, β, hβ, γ / c, ?_⟩
  · rw [hv, map_smul, smul_smul, div_mul_cancel₀ _ hc.ne']
  · rw [hn, map_smul, smul_smul, div_mul_cancel₀ _ hc.ne']

omit [RightRigidCategory C] in
/-- A point which is shown is in the open region. -/
theorem Shows.sq_lt (hS : F.Shows D.height Λ f ν s u τ n) (hu : u.2 ∈ F.dom) :
    (f s).2 ^ 2 < D.height (f s).1 :=
  hS.1 ▸ F.sq_liftHeight_lt D Λ hu

omit [RightRigidCategory C] in
/-- A point shown with vectors from the cube has the classes of these vectors. -/
theorem Shows.image_figureClass {p t m : ℝ × ℝ × ℝ} (hp : (cubeMap κ p).2 ∈ F.dom)
    (hS : F.Shows D.height Λ f ν s (cubeMap κ p) (fderiv ℝ (cubeMap κ) p t)
      (fderiv ℝ (cubeMap κ) p m)) (Y : C) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (⟨F.cubeChart D.height Λ κ z.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.cubeChart D.height Λ κ) z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.cubeChart D.height Λ κ) z.1 z.2.2.1,
        z.2.2.2⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' figureClass p t m Y =
      {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨f s, a • curveVelocity f s, b • ν s + c • curveVelocity f s, Y⟩} := by
  obtain ⟨hu, ⟨l, hl, hv⟩, β, hβ, γ, hn⟩ := hS
  have hd := fun v => F.mfderiv_cubeChart D Λ κ hp v
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, c', hc, c, rfl⟩, rfl⟩
    refine ⟨a / l, div_pos ha hl, c' / β, div_pos hc hβ, (c - c' / β * γ) / l, ?_⟩
    refine Network.figurePoint_ext hu.symm ((hd _).trans ?_) ((hd _).trans ?_)
    · rw [hv, map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hl.ne']
    · rw [hv, hn, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul,
        smul_smul, smul_smul, div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hl.ne', add_assoc,
        ← add_smul, add_sub_cancel]
  · rintro ⟨a, ha, c', hc, c, rfl⟩
    refine ⟨_, ⟨a * l, mul_pos ha hl, c' * β, mul_pos hc hβ, c' * γ + c * l, rfl⟩,
      Network.figurePoint_ext hu.symm ((hd _).trans ?_) ((hd _).trans ?_)⟩
    · rw [hv, map_smul, map_smul, smul_smul]
    · rw [hv, hn, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul,
        smul_smul, smul_smul, add_assoc, ← add_smul]

omit [RightRigidCategory C] in
/-- The cube over the columns is injective. -/
theorem cubeChart_inj (hΛ : Λ ≠ 0) {p p' : ℝ × ℝ × ℝ} (hp : (cubeMap κ p).2 ∈ F.dom)
    (hp' : (cubeMap κ p').2 ∈ F.dom)
    (e : F.cubeChart D.height Λ κ p = F.cubeChart D.height Λ κ p') : p = p' := by
  rw [← cubeCoord_cubeMap κ p, ← cubeCoord_cubeMap κ p', F.injOn_liftMap D hΛ hp hp' e]

omit [RightRigidCategory C] in
/-- **The cube over the columns is a space map.** -/
theorem isSpaceMap_cubeChart {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {A : C} [FrobeniusObj A]
    {X : WorldSheet k A} {b : X.Bulk} (F : BulkFrame X b) (D : Double X) (hΛ : 0 < Λ) :
    IsSpaceMap D (F.cubeChart D.height Λ κ) {p | (cubeMap κ p).2 ∈ F.dom} where
  isOpen := F.isOpen_dom.preimage (continuous_snd.comp (contDiff_cubeMap κ).continuous)
  column_subset _ hp := F.rect_subset (square_subset_frameRect (cubeMap_mem_frame κ hp))
  contMDiffOn p hp :=
    ((F.contMDiffAt_liftMap D Λ hp).comp p
      (contDiff_cubeMap κ).contMDiff.contMDiffAt).contMDiffWithinAt
  injOn _ hp _ hq e := cubeChart_inj hΛ.ne' hp hq e
  positive p hp :=
    (F.preservesAt_liftMap D hΛ hp).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos RibbonGraphB.spaceOrientation
        (det_fderiv_cubeMap_pos κ p))
      ((F.contMDiffAt_liftMap D Λ hp).mdifferentiableAt (by simp))
      ((contDiff_cubeMap κ).differentiable (by simp) p).mdifferentiableAt
  inside _ hp := ⟨F.mapsTo_interior hp, F.sq_liftHeight_lt D Λ hp⟩

end BulkFrame

namespace Network

variable {s₀ s₁ : ℝ}

/-- The two vertical ribbons at `b` are read in the cube: up to the time `s₀` on the straight
lines below it, afterwards as the column curves `Q`. -/
structure IsReadInCube (N : Network X) (D : Double X) (Λ : ℝ) {b : X.Bulk} (F : BulkFrame X b)
    {κ s₁ : ℝ} (Q : ColumnCurves κ s₁) (s₀ : ℝ) : Prop where
  time : s₀ ∈ Ioo (0 : ℝ) 1
  head : ∀ above r, N.IsVertical b above r → ∀ s ∈ Ioc (0 : ℝ) s₀, ∃ η,
    1 / 4 ≤ columnSide above * η ∧ F.Shows D.height Λ (N.strand r) (N.framing r) s (η, 0, 0)
      (-columnSide above, 0, 0) (viewerVec κ η)
  surj : ∀ above r, N.IsVertical b above r → ∀ η, 1 / 4 ≤ columnSide above * η →
    ∃ s ∈ Ioc (0 : ℝ) s₀, F.Shows D.height Λ (N.strand r) (N.framing r) s (η, 0, 0)
      (-columnSide above, 0, 0) (viewerVec κ η)
  tail : ∀ above r, N.IsVertical b above r → ∀ u ∈ Icc (0 : ℝ) 1,
    F.Shows D.height Λ (N.strand r) (N.framing r) (s₀ + (1 - s₀) * u)
      (columnPath above (Q.height above) (Q.profile above) u)
      (deriv (columnPath above (Q.height above) (Q.profile above)) u) (Q.lift above u)

variable {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {F : ∀ b, BulkFrame X b}
  {N : Network X}

/-- The ribbons and the colours at a bulk field. -/
theorem exists_fieldRibbons {c : Fin N.graph.coupons} (hk : N.kind c = .bulkField b)
    (hsh : N.HasShape c) :
    ∃ u m v t, N.graph.legs c false = [(u, true), (m, true), (v, true)] ∧
      N.graph.legs c true = [(t, false)] ∧ N.colouring.ribbon u = X.bulkLeft b ∧
      N.colouring.ribbon m = A ∧ N.colouring.ribbon v = X.bulkRight b ∧
      N.colouring.ribbon t = A ∧ Arrow.mk (N.colouring.coupon c) =
        Arrow.mk ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) := by
  obtain ⟨bot, top, ⟨h1, h2⟩, hb, ht, hm⟩ := hsh
  rw [hk] at hb ht hm
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at hb ht
  obtain ⟨u, _, rfl, hu, m, _, rfl, hm', v, _, rfl, hv, rfl⟩ := hb
  obtain ⟨t, _, rfl, ht', rfl⟩ := ht
  exact ⟨u, m, v, t, by simp [h1], by simp [h2], hu, hm', hv, ht', hm⟩

/-- The colours of the vertical ribbons. -/
theorem IsVertical.colour (hN : N.IsAssembled) {above : Bool} {r : Fin N.graph.ribbons}
    (hr : N.IsVertical b above r) :
    N.colouring.ribbon r = if above then X.bulkLeft b else X.bulkRight b := by
  obtain ⟨c, hk, hg⟩ := hr
  obtain ⟨u, m, v, t, hl, -, hu, -, hv, -, -⟩ := exists_fieldRibbons hk (hN.1 c)
  cases above <;> simp [hl] at hg <;> subst hg <;> assumption

/-- On the middle line of a clear frame the ribbons show the middle line of the cube. -/
theorem IsPrepared.exists_middle_shows (hN : N.IsPrepared D depth proj F) (hΛ : 0 < Λ) (κ : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) (hx' : x ≤ 1 / 2 ∨ 9 / 10 ≤ x) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, N.IsPlanar r ∧ N.colouring.ribbon r = A ∧
      (F b).Shows D.height Λ (N.strand r) (N.framing r) s (cubeMap κ (1 / 2, 1 / 2, x))
        (fderiv ℝ (cubeMap κ) (1 / 2, 1 / 2, x) (0, 0, 1))
        (fderiv ℝ (cubeMap κ) (1 / 2, 1 / 2, x) (1, 0, 0)) := by
  obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
  obtain ⟨u, m, v, t, hlb, hlt, -, hmA, -, htA, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
  set y := 5 / 2 * x - 1 / 4 with hy
  obtain ⟨e, r, hr, hcol, hspan⟩ : ∃ (e : Bool) (r : Fin N.graph.ribbons),
      (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e) ∧ N.colouring.ribbon r = A ∧
        y ∈ middleSpan e := by
    rcases hx' with h | h
    · exact ⟨true, m, by simp [hlb], hmA,
        by simp only [middleSpan, if_true, mem_Icc]; constructor <;> linarith [hx.1]⟩
    · exact ⟨false, t, by simp [hlt], htA,
        by simp only [middleSpan, Bool.false_eq_true, if_false, mem_Icc]
           constructor <;> linarith [hx.2]⟩
  obtain ⟨hpl, -, hmid⟩ := hN.exists_middle hk e hr
  obtain ⟨s, hs, l, hl, hf, hν, hv⟩ := hmid y hspan (by linarith [hx.1]) (by linarith [hx.2])
  have hd : ((2, y) : ℝ × ℝ) ∈ (F b).dom :=
    (F b).rect_subset ⟨⟨by norm_num, by norm_num⟩, by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨r, s, hs, hpl, hcol, ?_⟩
  rw [cubeMap_middle, (fderiv_cubeMap_middle κ x).1, (fderiv_cubeMap_middle κ x).2]
  refine ⟨?_, ⟨2 * l / 5, by positivity, ?_⟩,
    1 / ((F b).liftDiff D.height Λ (0, 2, y) (1, 0, 0)).2,
    one_div_pos.2 ((F b).liftDiff_vertical_pos D hΛ hd), 0, ?_⟩
  · rw [hf]
    simp [BulkFrame.liftMap, BulkFrame.liftHeight, squash_zero, hy]
  · rw [hv, ← map_smul]
    refine Prod.ext ?_ ?_
    · rw [BulkFrame.liftDiff_fst]
      dsimp only
      congr 1
      ext <;> simp
      ring
    · rw [Prod.smul_mk, smul_zero]
      exact ((F b).liftDiff_slice D Λ hd _).symm
  · rw [hν, zero_smul, add_zero]
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, BulkFrame.liftDiff_fst]
      exact (smul_eq_zero_of_right _ (_root_.map_zero _)).symm
    · rw [Prod.smul_snd, smul_eq_mul, one_div,
        inv_mul_cancel₀ ((F b).liftDiff_vertical_pos D hΛ hd).ne']

/-- A planar point over the frame in the cube is on the middle line outside the field. -/
theorem IsPrepared.planar_coord (hN : N.IsPrepared D depth proj F) (hΛ : 0 < Λ)
    {r : Fin N.graph.ribbons} (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ columnSlab)
    (he : (F b).cubeChart D.height Λ κ p = N.strand r s) :
    ∃ x ∈ Ioo (-1 : ℝ) 2, (x ≤ 1 / 2 ∨ 9 / 10 ≤ x) ∧ p = (1 / 2, 1 / 2, x) := by
  have hcol := DGGPR.Spanning.columnSlab_subset_column hp
  have hq : (cubeMap κ p).2 ∈ frameRect := square_subset_frameRect (cubeMap_mem_frame κ hcol)
  have hh : (F b).liftHeight D.height Λ (cubeMap κ p) = 0 :=
    (congrArg Prod.snd he).trans (hN.slice r hr s hs)
  have h0 : (cubeMap κ p).1 = 0 := by
    have h1 : squash (Λ * (cubeMap κ p).1) = squash 0 := by
      rw [squash_zero]
      exact (mul_eq_zero.1 hh).resolve_left
        (Real.sqrt_pos.2 ((F b).height_pos D ((F b).rect_subset hq))).ne'
    exact (mul_eq_zero.1 (DGGPR.Spanning.strictMono_squash.injective h1)).resolve_left hΛ.ne'
  set q := (cubeMap κ p).2
  have hFq : (N.strand r s).1 = F b q := (congrArg Prod.fst he).symm
  have hpe : p = cubeCoord κ (0, q) := by
    rw [show ((0 : ℝ), q) = cubeMap κ p from Prod.ext h0.symm rfl, cubeCoord_cubeMap]
  -- the place is on the middle line, off the field
  have hy : q.1 = 2 ∧ (q.2 ≤ 1 ∨ 2 ≤ q.2) := by
    obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
    have hclear := hN.clear b
    by_cases hf : q ∈ fieldRect
    · have hq' : ((q.1 / 4, q.2 - 1) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨by linarith [hf.1.1], by linarith [hf.1.2]⟩, by linarith [hf.2.1], by linarith [hf.2.2]⟩
      obtain ⟨e, top, hleg, rfl, htop⟩ := N.strand_plaque r c s hs _ hq' (by
        refine Prod.ext ?_ (hN.slice r hr s hs)
        rw [hFq, hclear.field c hk _ hq']
        congr 1
        ext
        · show q.1 = 4 * (q.1 / 4)
          ring
        · show q.2 = 1 + (q.2 - 1)
          ring)
      obtain ⟨u, m, v, t, hlb, hlt, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
      have hend : ∀ e', (N.graph.legs c !e')[if e' then 1 else 0]? = some (r, e') →
          e' = e → q = (2, if e then 1 else 2) := fun e' hg hee => by
        subst hee
        obtain ⟨-, h, -⟩ := hN.exists_middle hk e' hg
        refine (F b).injOn ((F b).rect_subset hq) ((F b).rect_subset
          ⟨⟨by norm_num, by norm_num⟩, by cases e' <;> norm_num⟩) ?_
        rw [← hFq]
        exact congrArg Prod.fst h
      cases top
      · simp only [hlb, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hleg
        rcases hleg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ⟨c, hk, by simp [hlb]⟩ (hr b true)
        · rw [hend true (by simp [hlb]) rfl]
          simp
        · exact absurd ⟨c, hk, by simp [hlb]⟩ (hr b false)
      · simp only [hlt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hleg
        obtain ⟨rfl, rfl⟩ := hleg
        rw [hend false (by simp [hlt]) rfl]
        simp
    · have hsh : F b q ∈ N.shadow := hFq ▸ Or.inr (mem_iUnion₂.2 ⟨r, hr, s, hs, rfl⟩)
      have h2 := ((hclear.shadow q hq).1 hsh).resolve_left hf
      refine ⟨h2, (le_or_gt q.2 1).imp_right fun h => ?_⟩
      by_contra hlt
      exact hf ⟨by rw [h2]; norm_num, h.le, (not_le.1 hlt).le⟩
  have hp3 : p = (1 / 2, 1 / 2, (q.2 + 1 / 4) * (2 / 5)) := by
    rw [hpe, cubeCoord_slice, hy.1, cubeSide_two, zero_mul, sub_zero]
    norm_num
  refine ⟨_, ?_, ?_, hp3⟩
  · have := hp.2
    rwa [hp3] at this
  · rcases hy.2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The drawing of the field of `b` in the cube. -/
abbrev bulkDrawing (X : WorldSheet k A) (b : X.Bulk) (Q : ColumnCurves κ s₁) (h₁ : 0 < s₁) :
    Diagram (fieldBottom (X.bulkLeft b) A (X.bulkRight b)) (fieldTop A) :=
  fieldDrawing ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) Q h₁

variable {Q : ColumnCurves κ s₁}

/-- **The ribbons in the cube over the columns** are those of the drawing of the field. -/
theorem IsPrepared.strandFigure_cube (hN : N.IsPrepared D depth proj F) (hΛ : 0 < Λ)
    (hQ : N.IsReadInCube D Λ (F b) Q s₀) (h₁ : 0 < s₁) :
    {z ∈ N.strandFigure D.height | z.1 ∈ (F b).cubeChart D.height Λ κ '' columnSlab} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((F b).cubeChart D.height Λ κ)
        (drawingColumn (fieldBottom (X.bulkLeft b) A (X.bulkRight b)) (fieldTop A)
          (bulkDrawing X b Q h₁).figure)).1 := by
  have hrect : ∀ {p}, p ∈ columnSlab → (cubeMap κ p).2 ∈ (F b).dom := fun hp =>
    (F b).rect_subset (square_subset_frameRect
      (cubeMap_mem_frame κ (DGGPR.Spanning.columnSlab_subset_column hp)))
  have htail : ∀ (ab : Bool) (r : Fin N.graph.ribbons), N.IsVertical b ab r →
      ∀ u ∈ Icc (0 : ℝ) 1, (F b).Shows D.height Λ (N.strand r) (N.framing r) (s₀ + (1 - s₀) * u)
        (cubeMap κ (Q.curve ab u)) (fderiv ℝ (cubeMap κ) (Q.curve ab u) (deriv (Q.curve ab) u))
        (fderiv ℝ (cubeMap κ) (Q.curve ab u) (Q.curveFraming ab u)) := fun ab r hr u hu => by
    rw [Q.cubeMap_curve, Q.deriv_curve]
    simp only [ColumnCurves.curve, ColumnCurves.curveFraming, fderiv_cubeMap_fderiv_cubeCoord]
    exact hQ.tail ab r hr u hu
  have hbelow : ∀ (ab : Bool) (η : ℝ), 1 / 4 ≤ columnSide ab * η →
      ∀ (r : Fin N.graph.ribbons) (s : ℝ),
      (F b).Shows D.height Λ (N.strand r) (N.framing r) s (η, 0, 0) (-columnSide ab, 0, 0)
        (viewerVec κ η) →
      (F b).Shows D.height Λ (N.strand r) (N.framing r) s (cubeMap κ (cubeCoord κ (η, 0, 0)))
        (fderiv ℝ (cubeMap κ) (cubeCoord κ (η, 0, 0)) (0, 0, 1))
        (fderiv ℝ (cubeMap κ) (cubeCoord κ (η, 0, 0)) (1, 0, 0)) := fun ab η hη r s h => by
    rw [cubeMap_cubeCoord, fderiv_cubeMap_vertical κ (above := ab) (by linarith)]
    have h' := h.smul_direction (show (0 : ℝ) < 5 / 2 by norm_num)
    rw [Prod.smul_mk, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_zero] at h'
    rw [show -(5 / 2 * columnSide ab) = 5 / 2 * -columnSide ab by ring]
    exact h'
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨r, s, hs, hlt, a, ha, c', hc, c, rfl⟩, p, hp, he⟩
    suffices hplace : ∃ p' t m, (cubeMap κ p').2 ∈ (F b).dom ∧
        (F b).Shows D.height Λ (N.strand r) (N.framing r) s (cubeMap κ p')
          (fderiv ℝ (cubeMap κ) p' t) (fderiv ℝ (cubeMap κ) p' m) ∧
        ∀ z ∈ figureClass p' t m (N.colouring.ribbon r), z.1 ∈ columnSlab →
          z ∈ (drawingColumn (fieldBottom (X.bulkLeft b) A (X.bulkRight b)) (fieldTop A)
            (bulkDrawing X b Q h₁).figure).1 by
      obtain ⟨p', t, m, hp', hS, hmem⟩ := hplace
      have hpp : p' = p := BulkFrame.cubeChart_inj hΛ.ne' hp' (hrect hp) (hS.1.symm.trans he.symm)
      obtain ⟨z₀, hz₀, hze⟩ := (hS.image_figureClass hp' (N.colouring.ribbon r)).superset
        ⟨a, ha, c', hc, c, rfl⟩
      refine ⟨z₀, hmem z₀ hz₀ ?_, hze⟩
      obtain ⟨_, _, _, _, _, rfl⟩ := hz₀
      exact hpp ▸ hp
    by_cases hpl : N.IsPlanar r
    · obtain ⟨x, hx, hx', rfl⟩ := hN.planar_coord hΛ hpl hs hp he
      obtain ⟨r', s', hs', -, hA, hS⟩ := hN.exists_middle_shows (b := b) hΛ κ hx hx'
      obtain ⟨rfl, rfl⟩ := N.strand_injective r r' s hs s' hs' (he.symm.trans hS.1.symm)
      exact ⟨_, _, _, hrect hp, hS, fun z hz hzs =>
        (mem_drawingColumn_fieldDrawing _ Q h₁).2 ⟨hzs, Or.inr (Or.inr ⟨x, hx', hA ▸ hz⟩)⟩⟩
    · simp only [IsPlanar, not_forall, not_not] at hpl
      obtain ⟨b', above, hv⟩ := hpl
      have hmem : (N.strand r s).1 ∈ F b '' frameRect := ⟨_, square_subset_frameRect
        (cubeMap_mem_frame κ (DGGPR.Spanning.columnSlab_subset_column hp)), congrArg Prod.fst he⟩
      obtain rfl := (hN.clear b).vertical b' above r hv s hs hmem
      have hs0 : 0 < s := hs.1.lt_of_ne fun e => hlt.ne (by
        have := ((hN.clear b').column above r hv).start
        rw [← e, this, mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
        cases above <;> simp [columnSide])
      rcases le_or_gt s s₀ with hle | hgt
      · obtain ⟨η, hη, hS⟩ := hQ.head above r hv s ⟨hs0, hle⟩
        refine ⟨_, _, _, ?_, hbelow above η hη r s hS, fun z hz hzs => ?_⟩
        · rw [cubeMap_cubeCoord]
          exact (F b').origin_mem_dom
        · refine (mem_drawingColumn_fieldDrawing _ Q h₁).2 ⟨hzs, Or.inr (Or.inl
            ⟨above, (1 / 4 - columnSide above * η) * (2 / 5), by linarith, ?_⟩)⟩
          rwa [← cubeCoord_below κ hη, ← hv.colour hN.assembled]
      · set u := (s - s₀) / (1 - s₀)
        have h10 : 0 < 1 - s₀ := by linarith [hQ.time.2]
        have hu : u ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h10.le, (div_le_one h10).2 (by linarith [hs.2])⟩
        have hsu : s₀ + (1 - s₀) * u = s := by rw [mul_div_cancel₀ _ h10.ne']; ring
        refine ⟨_, _, _, ?_, hsu ▸ htail above r hv u hu, fun z hz hzs => ?_⟩
        · rw [Q.cubeMap_curve]
          exact (F b').slot_mem_dom above ⟨(Q.isModelColumn above).nonneg h₁.le hu,
            (Q.isModelColumn above).le_one hu⟩
        · refine (mem_drawingColumn_fieldDrawing _ Q h₁).2 ⟨hzs, Or.inl ⟨above, u, hu, ?_⟩⟩
          rwa [← hv.colour hN.assembled]
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨hzs, hz⟩ := (mem_drawingColumn_fieldDrawing _ Q h₁).1 hz₀
    refine ⟨?_, mem_image_of_mem _ hzs⟩
    suffices hplace : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ p t m,
        (F b).Shows D.height Λ (N.strand r) (N.framing r) s (cubeMap κ p)
          (fderiv ℝ (cubeMap κ) p t) (fderiv ℝ (cubeMap κ) p m) ∧
        z₀ ∈ figureClass p t m (N.colouring.ribbon r) by
      obtain ⟨r, s, hs, p, t, m, hS, hz⟩ := hplace
      have hp : (cubeMap κ p).2 ∈ (F b).dom := by
        obtain ⟨_, _, _, _, _, rfl⟩ := hz
        exact hrect hzs
      exact ⟨r, s, hs, hS.sq_lt hp,
        (hS.image_figureClass hp (N.colouring.ribbon r)).subset ⟨z₀, hz, rfl⟩⟩
    obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
    obtain ⟨ru, m, rv, t, hlb, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
    have hvert : ∀ ab : Bool, ∃ r, N.IsVertical b ab r := fun ab =>
      ⟨if ab then ru else rv, c, hk, by cases ab <;> simp [hlb]⟩
    rcases hz with ⟨ab, u, hu, hz⟩ | ⟨ab, x, hx, hz⟩ | ⟨x, hx, hz⟩
    · obtain ⟨r, hr⟩ := hvert ab
      refine ⟨r, _, ⟨?_, ?_⟩, _, _, _, htail ab r hr u hu, hr.colour hN.assembled ▸ hz⟩
      · nlinarith [hQ.time.1, hQ.time.2, hu.1]
      · nlinarith [hQ.time.1, hQ.time.2, hu.2]
    · obtain ⟨r, hr⟩ := hvert ab
      set η := columnSide ab * (1 / 4 - 5 / 2 * x)
      have hση : columnSide ab * η = 1 / 4 - 5 / 2 * x := by
        rw [← mul_assoc, columnSide_mul_self, one_mul]
      have hη : 1 / 4 ≤ columnSide ab * η := by linarith
      obtain ⟨s, hs, hS⟩ := hQ.surj ab r hr η hη
      refine ⟨r, s, ⟨hs.1.le, by linarith [hs.2, hQ.time.2]⟩, _, _, _, hbelow ab η hη r s hS, ?_⟩
      rw [cubeCoord_below κ hη, hση, hr.colour hN.assembled]
      rwa [show (1 / 4 - (1 / 4 - 5 / 2 * x)) * (2 / 5) = x by ring]
    · have hx1 : z₀.1.2.2 = x := by
        obtain ⟨_, _, _, _, _, rfl⟩ := hz
        rfl
      obtain ⟨r, s, hs, -, hA, hS⟩ := hN.exists_middle_shows (b := b) hΛ κ (hx1 ▸ hzs.2) hx
      exact ⟨r, s, hs, _, _, _, hS, hA.symm ▸ hz⟩

/-- **The coupons in the cube over the columns** are the field. -/
theorem IsPrepared.couponFigure_cube (hN : N.IsPrepared D depth proj F) (h₁ : 0 < s₁) :
    {w ∈ N.couponFigure | ∃ q, w.1 q ∈ (F b).cubeChart D.height Λ κ '' column} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((F b).cubeChart D.height Λ κ)
        (drawingColumn (fieldBottom (X.bulkLeft b) A (X.bulkRight b)) (fieldTop A)
          (bulkDrawing X b Q h₁).figure)).2 := by
  obtain ⟨c, hk, huniq⟩ := hN.assembled.2.1 b
  have hmap : (fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))) =
      (F b).cubeChart D.height Λ κ ∘ unitSquare.domRestrict fieldPlaque := funext fun q => by
    show _ = (F b).liftMap D.height Λ (cubeMap κ (fieldPlaque q))
    rw [cubeMap_fieldPlaque κ q.2, (hN.clear b).field c hk _ q.2]
    simp [BulkFrame.liftMap, BulkFrame.liftHeight, squash_zero]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcolour⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
  have harrow : Arrow.mk ((bulkDrawing X b Q h₁).colouring.coupon (0 : Fin 1)) =
      Arrow.mk (N.colouring.coupon c) := by
    rw [hcolour]
    exact arrow_mk_eqToHom_comp _ _ _
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨⟨c', hw, hsame⟩, q, p, hp, hpe⟩
    obtain ⟨ρ, hρ, -⟩ := id hsame
    obtain rfl : c' = c := huniq c' <| by
      by_contra hne
      exact ((hN.clear b).coupon c' hne).notMem_of_mem_left (mem_image_of_mem _ (ρ q).2)
        ⟨_, square_subset_frameRect (cubeMap_mem_frame κ hp),
          congrArg Prod.fst (hpe.trans (hρ q))⟩
    exact ⟨_, ⟨(0 : Fin 1), rfl⟩, hw.trans harrow.symm, hmap ▸ hsame⟩
  · rintro ⟨_, ⟨c₀, rfl⟩, hw, hsame⟩
    obtain rfl : c₀ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨⟨c, hw.trans harrow, hmap ▸ hsame⟩, ?_⟩
    obtain ⟨ρ, hρ, -⟩ := hsame
    let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    refine ⟨q₀, fieldPlaque (ρ q₀), ?_, (hρ q₀).symm⟩
    exact RT.drawingColumn_coupon_mem_column (bulkDrawing X b Q h₁)
      (A := fieldBottom (X.bulkLeft b) A (X.bulkRight b)) (A' := fieldTop A)
      (w := (_, _)) ⟨(0 : Fin 1), rfl⟩ (ρ q₀)

end Network

section Vector

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk} {D : Double X} {Λ κ s₁ s₀ s₀' : ℝ}
  {depth depth' : X.carrier → ℝ} {proj proj' : X.carrier → X.carrier} {F : ∀ b, BulkFrame X b}
  {N N' : Network X} {Q Q' : ColumnCurves κ s₁}

include hθ hd in
/-- **Networks with columns of one value**, alike outside the cube, give one vector. -/
theorem fillingVector_eq_of_columns (hN : N.IsPrepared D depth proj F)
    (hN' : N'.IsPrepared D depth' proj' F) (hΛ : 0 < Λ) (h₁ : 0 < s₁)
    (hQ : N.IsReadInCube D Λ (F b) Q s₀) (hQ' : N'.IsReadInCube D Λ (F b) Q' s₀')
    (hval : (Network.bulkDrawing X b Q h₁).presentedVal hθ.1.2 (isCentred_fieldBottom _ _ _)
        (isCentred_fieldTop A) =
      (Network.bulkDrawing X b Q' h₁).presentedVal hθ.1.2 (isCentred_fieldBottom _ _ _)
        (isCentred_fieldTop A))
    (hout : {z ∈ N.strandFigure D.height | z.1 ∉ (F b).cubeChart D.height Λ κ '' columnSlab} =
      {z ∈ N'.strandFigure D.height | z.1 ∉ (F b).cubeChart D.height Λ κ '' columnSlab})
    (hcpn : N.couponFigure = N'.couponFigure)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  have hplaque : ∀ {Q : ColumnCurves κ s₁} (c : Fin (Network.bulkDrawing X b Q h₁).graph.coupons),
      ∀ q ∈ unitSquare, ((Network.bulkDrawing X b Q h₁).plaque c q).1 = 1 / 2 ∧
        ∃ t : ℝ, 0 < t ∧
          fderiv ℝ ((Network.bulkDrawing X b Q h₁).plaque c) q (0, 1) = (0, 0, t) :=
    fun {Q} c q _ => ⟨rfl, 2 / 5, by norm_num, by
      show fderiv ℝ fieldPlaque q (0, 1) = _
      rw [fderiv_fieldPlaque]
      norm_num⟩
  set Φ := (F b).cubeChart D.height Λ κ
  refine fillingVector_eq_of_spaceMap Z hθ hd ((F b).isSpaceMap_cubeChart D hΛ)
    (isCentred_fieldBottom _ _ _) (isCentred_fieldTop A) hplaque hplaque hval
    (R := ({z ∈ N.strandFigure D.height | z.1 ∉ Φ '' columnSlab},
      {w ∈ N.couponFigure | ∀ q, w.1 q ∉ Φ '' column}))
    (fun z hz => hz.2) (fun w hw => hw.2) ?_ ?_ hM hM'
  · refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← hN.strandFigure_cube hΛ hQ h₁]
      simp only [mem_ofPred_eq]
      tauto
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← hN.couponFigure_cube (Λ := Λ) h₁]
      simp only [mem_ofPred_eq, ← not_exists]
      tauto
  · rw [hout, hcpn]
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← hN'.strandFigure_cube hΛ hQ' h₁]
      simp only [mem_ofPred_eq]
      tauto
    · show _ ↔ _ ∈ _ ∪ _
      rw [mem_union, ← hN'.couponFigure_cube (Λ := Λ) h₁]
      simp only [mem_ofPred_eq, ← not_exists]
      tauto

end Vector

end DefectTQFT.FRS

end
