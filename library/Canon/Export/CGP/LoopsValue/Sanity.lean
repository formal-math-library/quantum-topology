/-
Tests for values of the renormalised invariant on a graph with coloured loops.
-/
import Canon.Export.CGP.LoopsValue
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.Export.CGP.LoopBesideCoupon
import Canon.Lemmas.Export.CGP.LoopsValueUnique
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponPieces
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The unknot added to the empty graph, and graphs without loops

The round unknot coloured `a • V_α` and added to the empty graph has the value `a d(α)`; without
loops the value is that of the graph; scaling one colour scales the value.

There is one value at most, and it is additive in each colour.  The unknot with a Kirby colour has
the value `∑ d(α + k)²`, and a loop coloured `b • V_α` below a coupon coloured by the scalar `a` has
the value `a b d(α)`.
-/

noncomputable section

namespace Export.LoopsValueTest

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 RibbonGraphB Set
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff

variable {r : ℕ} [NeZero r]

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem spaceCoords_ofCoords3 (p : ℝ × ℝ × ℝ) : spaceCoords (ofCoords3 p) = p := by
  rw [ofCoords3_apply]
  simp [spaceCoords]

/-- The round circle of the cube as a curve of period `2π`. -/
def lying (t : ℝ) : Space := ofCoords3 (roundStrand (t / (2 * Real.pi)))

theorem hasDerivAt_lying (t : ℝ) :
    HasDerivAt lying (ofCoords3 ((1 / (2 * Real.pi)) • deriv roundStrand (t / (2 * Real.pi)))) t :=
  (ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_roundStrand.differentiable (by simp) _).hasDerivAt).scomp t
      ((hasDerivAt_id t).div_const _))

theorem deriv_lying_ne (t : ℝ) (w : ℝ × ℝ × ℝ) (hw : w.1 = 0 ∧ w.2.1 = 0) (c : ℝ)
    (h : ofCoords3 w = c • deriv lying t) : c = 0 ∧ w.2.2 = 0 := by
  rw [(hasDerivAt_lying t).deriv, ← map_smul] at h
  have h' := injective_ofCoords3 h
  rw [deriv_roundStrand] at h'
  simp [Prod.ext_iff, hw.1, hw.2, Real.pi_ne_zero] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  refine ⟨?_, h3⟩
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2
    · have := Real.sin_sq_add_cos_sq (2 * Real.pi * (t / (2 * Real.pi)))
      rw [h1, h2] at this
      norm_num at this

/-- The round unknot in the middle of the cube, framed upwards. -/
def lyingKnot : Knot.FramedLink Space 1 where
  toFun _ := lying
  contMDiff' _ := contMDiff_iff_contDiff.2
    ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).contDiff.comp
      (contDiff_roundStrand.comp (contDiff_id.div_const _)))
  periodic' _ t := by
    show ofCoords3 _ = ofCoords3 _
    rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by field_simp,
      periodic_roundStrand]
  mfderiv_ne_zero' _ t h := by
    have h1 : deriv lying t = 0 := by
      have := congrArg (fun D : ℝ →L[ℝ] Space => D 1) h
      have h3 : fderiv ℝ lying t 1 = 0 := by rw [← mfderiv_eq_fderiv]; exact this
      rwa [fderiv_apply_one_eq_deriv] at h3
    exact one_ne_zero (deriv_lying_ne t 0 ⟨rfl, rfl⟩ 1 (by simp [h1])).1
  injective' i j s t h := by
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 (injective_ofCoords3 h)
    refine ⟨Subsingleton.elim i j, k, ?_⟩
    rw [← hk]
    field_simp
  framing _ _ := ofCoords3 (0, 0, 1)
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' _ t c h := one_ne_zero (deriv_lying_ne t _ ⟨rfl, rfl⟩ c h).2

/-- The round annulus is the union of the empty graph with the round unknot. -/
theorem isWithLoops_lying (X : WeightModuleB r)
    {G : Diagram (∅ : Boundary (WeightModuleB r)) ∅} (hG : G.figure = (∅, ∅)) :
    IsWithLoops G lyingKnot (fun _ => X) (Diagram.roundAnnulus X true)
      (fun _ => (⟨0, Nat.one_pos⟩ : Fin 1)) := by
  refine ⟨fun i j _ => Subsingleton.elim i j, fun i => ⟨rfl, rfl, rfl, fun s => ?_⟩, ?_⟩
  · have hs : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
    refine ⟨?_, 1, one_pos, 0, ?_⟩
    · show roundStrand s = spaceCoords (lying (2 * Real.pi * s))
      rw [lying, hs, spaceCoords_ofCoords3]
    · show ((0, 0, 1) : ℝ × ℝ × ℝ) =
        (1 : ℝ) • spaceCoords (ofCoords3 (0, 0, 1)) + (0 : ℝ) • _
      rw [spaceCoords_ofCoords3, one_smul, zero_smul, add_zero]
  · rw [hG]
    refine Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
    · rintro z ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, h⟩
      exact h 0 s rfl
    · rintro w ⟨c, -⟩
      exact c.elim0

/-- The unknot coloured `a • V_α` and added to the empty graph has the value `a d(α)`. -/
theorem value_lyingKnot (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) {a : ℂ} (ha : a ≠ 0) :
    ∃ G : Diagram (∅ : Boundary (WeightModuleB r)) ∅, G.figure = (∅, ∅) ∧
      IsValueWithLoops r G lyingKnot (fun _ => Finsupp.single (typicalModule r α) a)
        (a * CGP.modifiedDim r α) := by
  obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB (WeightModuleB r) _ _)
  have hG' : G.figure = (∅, ∅) := hG.trans ((figure_id_unit _).trans (figure_emptyGraph _))
  refine ⟨G, hG', _, _, _, isWithLoops_lying (typicalModule r α) hG', hr,
    fun _ => CGP.modifiedDim r α, fun V hV => ?_, ?_⟩
  · have hV0 : V = fun _ => typicalModule r α := funext fun i => by
      have h := Fintype.mem_piFinset.1 hV i
      rw [Finsupp.support_single _ ha] at h
      exact Finset.mem_singleton.1 h
    subst hV0
    exact ⟨_, Diagram.isRecolouring_roundAnnulus _ _ true _,
      CGP.isRenormalizedValue_roundAnnulus_typical hr hα⟩
  · rw [show (Fintype.piFinset fun _ : Fin 1 =>
        (Finsupp.single (typicalModule r α) a).support) = {fun _ => typicalModule r α} from ?_]
    · simp
    · ext V
      simp [Finsupp.support_single _ ha, funext_iff]

/-- Without loops the value is that of the graph alone. -/
theorem value_no_loops (hr : 2 ≤ r) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (L : Knot.FramedLink Space 0) (Ω : Fin 0 → WeightModuleB r →₀ ℂ) (x : ℂ) :
    IsValueWithLoops r (Diagram.roundAnnulus (typicalModule r α) true) L Ω x ↔
      x = CGP.modifiedDim r α := by
  constructor
  · rintro ⟨c, Λ, κ, ⟨-, -, hΛ⟩, -, v, hv, rfl⟩
    obtain ⟨Λ', hΛ', hval⟩ := hv default (Fintype.mem_piFinset.2 fun i => i.elim0)
    have hΛfig : Λ.figure = (Diagram.roundAnnulus (typicalModule r α) true).figure := by
      rw [← hΛ]
      exact Prod.ext (Set.ext fun z => ⟨fun hz => ⟨hz, fun i => i.elim0⟩, And.left⟩) rfl
    have := hval.eq_of_isDeformableTo (Diagram.isDeformableTo_of_figure_eq
      ((((Diagram.isRecolouring_zero_iff Λ Λ' κ _).1 hΛ').trans hΛfig)))
      (CGP.isRenormalizedValue_roundAnnulus_typical hr hα)
    simp [this]
  · rintro rfl
    refine ⟨fun i => i.elim0, Diagram.roundAnnulus (typicalModule r α) true, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0,
        Prod.ext (Set.ext fun z => ⟨And.left, fun hz => ⟨hz, fun i => i.elim0⟩⟩) rfl⟩,
      hr, fun _ => CGP.modifiedDim r α, fun V _ => ⟨Diagram.roundAnnulus (typicalModule r α) true,
        (Diagram.isRecolouring_zero_iff _ _ _ V).2 rfl,
        CGP.isRenormalizedValue_roundAnnulus_typical hr hα⟩, ?_⟩
    simp

variable {n : ℕ} {T : Diagram (∅ : Boundary (WeightModuleB r)) ∅} {L : Knot.FramedLink Space n}
  {Ω : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ}

/-- There is no value for `r < 2`. -/
theorem not_value_of_lt_two (hr : r < 2) : ¬ IsValueWithLoops r T L Ω x := by
  rintro ⟨c, Λ, κ, -, h2, -⟩
  exact absurd h2 hr.not_ge

/-- A zero colour gives zero. -/
theorem value_eq_zero_of_zero (h : IsValueWithLoops r T L Ω x) {i : Fin n} (hi : Ω i = 0) :
    x = 0 := by
  obtain ⟨c, Λ, κ, -, -, v, -, rfl⟩ := h
  refine Finset.sum_eq_zero fun V hV => ?_
  have := Fintype.mem_piFinset.1 hV i
  simp [hi] at this

/-- The value is multilinear in the colours: scaling the colour of one component by `a ≠ 0`
scales it by `a`. -/
theorem value_smul (h : IsValueWithLoops r T L Ω x) (i : Fin n) {a : ℂ} (ha : a ≠ 0) :
    IsValueWithLoops r T L (Function.update Ω i (a • Ω i)) (a * x) := by
  classical
  obtain ⟨c, Λ, κ, hW, h2, v, hv, rfl⟩ := h
  have hs : (Fintype.piFinset fun j => (Function.update Ω i (a • Ω i) j).support) =
      Fintype.piFinset fun j => (Ω j).support := by
    refine congrArg Fintype.piFinset (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Finsupp.support_smul_eq ha]
    · rw [Function.update_of_ne hj]
  refine ⟨c, Λ, κ, hW, h2, v, fun V hV => hv V (hs ▸ hV), ?_⟩
  rw [hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
      (fun j => (Function.update Ω i (a • Ω i) j) (V j)),
    Function.update_self, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.1 hj).2)]

/-- A value needs the loops in the open cube. -/
theorem mem_openCube_of_value (h : IsValueWithLoops r T L Ω x) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : spaceCoords (L.toFun i (2 * Real.pi * s)) ∈ openCube := by
  obtain ⟨c, Λ, κ, ⟨-, hκ, -⟩, -⟩ := h
  obtain ⟨hann, -, -, hpt⟩ := hκ i
  rw [← (hpt s).1]
  exact Λ.strand_mem_openCube _ _ hs fun e he => absurd (hann.symm.trans he.1) (by simp)

/-- There is one value at most: it depends on no choice of a union, of the colours before
recolouring or of an edge to cut. -/
theorem value_unique {y : ℂ} (h : IsValueWithLoops r T L Ω x) (h' : IsValueWithLoops r T L Ω y) :
    x = y :=
  h.unique h'

/-- The value is additive in the colour of each component. -/
theorem value_add {y : ℂ} (i : Fin n) {a b : WeightModuleB r →₀ ℂ}
    (ha : IsValueWithLoops r T L (Function.update Ω i a) x)
    (hb : IsValueWithLoops r T L (Function.update Ω i b) y) :
    IsValueWithLoops r T L (Function.update Ω i (a + b)) (x + y) :=
  ha.add i hb

/-- The unknot with the Kirby colour `∑ d(α + k) V_{α + k}` has the value `∑ d(α + k)²` and no
other. -/
theorem value_kirby (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {G : Diagram (∅ : Boundary (WeightModuleB r)) ∅} (hG : G.figure = (∅, ∅)) :
    IsValueWithLoops r G lyingKnot (fun _ => CGP.kirbyColor r α) x ↔
      x = ∑ k ∈ CGP.weightSet r, CGP.modifiedDim r (α + k) ^ 2 := by
  have h : IsValueWithLoops r G lyingKnot (fun _ => CGP.kirbyColor r α)
      (∑ k ∈ CGP.weightSet r, CGP.modifiedDim r (α + k) ^ 2) :=
    ⟨_, _, _, isWithLoops_lying (typicalModule r α) hG,
      CGP.isKirbyColouredValue_roundAnnulus hr hα _ _⟩
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The value depends on the graph: to the graph of one coupon coloured `a` times the identity of
the unit object a loop coloured `b • V_α` adds to the value `a b d(α)` and no other. -/
theorem value_beside_coupon (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (a b : ℂ) :
    ∃ T : Diagram (∅ : Boundary (WeightModuleB r)) ∅,
      T.figure = (∅, {(unitSquare.domRestrict (CGP.UnitValue.squareAt 0),
        Arrow.mk (a • 𝟙 (𝟙_ (WeightModuleB r))))}) ∧
        ∀ x, IsValueWithLoops r T lowCircle (fun _ => Finsupp.single (typicalModule r α) b) x ↔
          x = a * b * CGP.modifiedDim r α := by
  obtain ⟨T, hT⟩ := exists_couponGraph (a • 𝟙 (𝟙_ (WeightModuleB r)))
  have hW := isWithLoops_lowCircle (typicalModule r α) _ hT
  have h : IsValueWithLoops r T lowCircle (fun _ => Finsupp.single (typicalModule r α) b)
      (a * b * CGP.modifiedDim r α) := by
    refine isValueWithLoops_iff.2 ⟨hr, ⟨_, _, _, hW⟩, fun _ => a * CGP.modifiedDim r α,
      fun V hV => ⟨_, ?_, CGP.UnitValue.isRenormalizedValue_loopDiagram_smul hr hα a⟩, ?_⟩
    · rw [hW.figure_eq_union, show V = fun _ => typicalModule r α from funext fun i =>
        Finset.mem_singleton.1 (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [show (Fintype.piFinset fun _ : Fin 1 =>
            (Finsupp.single (typicalModule r α) b).support) = {fun _ => typicalModule r α} from
          Finset.ext fun V => by simp [Finsupp.support_single _ hb, funext_iff]]
        simp
        ring
  exact ⟨T, hT, fun x => ⟨fun h' => h'.unique h, fun e => e ▸ h⟩⟩

end Export.LoopsValueTest

end
