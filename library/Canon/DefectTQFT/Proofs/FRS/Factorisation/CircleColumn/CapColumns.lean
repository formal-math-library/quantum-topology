/-
Columns over the caps of a cut which the fold reads as given curves of the new tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.SplicedNetwork
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Tube
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFillSplice
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandParts
import Canon.Lemmas.DefectTQFT.FRS.FoldedData
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The columns over the caps

Over the coordinates of a field a column is given by a curve in the space of a point of the
coordinates and a relative level: the level `± (1 - s) ^ 2`, the progress `columnReach`.  The
fold reads it as `columnStrand` in the new tube, and its framing as a multiple of
`columnFraming`.  Such columns can be put into a drawing of the figures in the caps.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CircleColumn.isColumnLift_columnLift`: the curves are columns.
* `DefectTQFT.FRS.CircleColumn.foldGlue_levelPlace`: the fold of a point over the coordinates.
* `DefectTQFT.FRS.CircleColumn.exists_columnDrawing`: a drawing with these columns.
* `DefectTQFT.FRS.LocalPart.IsDrawn.exists_replace`: a drawing may be given other columns.
-/

open CategoryTheory MonoidalCategory Set Filter Real DGGPR RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace LocalPart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {n : ℕ}
  {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)} {out : Fin n → Bool}
  {col : Fin n → C} {L : LocalPart X n pt vec out col}

omit [RightRigidCategory C] in
/-- **A drawing may be given other columns.** -/
theorem IsDrawn.exists_replace {D : Double X} {Φ : X.Bulk → ℝ × ℝ → X.carrier}
    {O : X.Bulk → Set (ℝ × ℝ)} {f : L.Inner → ℝ → X.carrier × ℝ}
    {ν : L.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : L.IsDrawn D Φ O f ν)
    (g : X.Bulk → Bool → ℝ → X.carrier × ℝ)
    (m : X.Bulk → Bool → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (hg : ∀ p above r, L.IsVertical p above r →
      L.IsColumnLift D p (Φ p) (O p) above r (g p above) (m p above)) :
    ∃ f' ν', L.IsDrawn D Φ O f' ν' ∧
      ∀ p above r, L.IsVertical p above r → f' r = g p above ∧ ν' r = m p above := by
  classical
  have hch : ∀ r, ∃ (c : ℝ → X.carrier × ℝ) (μ' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ p above, L.IsVertical p above r → c = g p above ∧ μ' = m p above) ∧
      ((∀ p above, ¬ L.IsVertical p above r) → c = f r ∧ μ' = ν r) := fun r => by
    by_cases hv : ∃ p above, L.IsVertical p above r
    · obtain ⟨p, above, hp⟩ := hv
      refine ⟨g p above, m p above, fun p' above' hp' => ?_, fun hn => absurd hp (hn p above)⟩
      obtain ⟨rfl, rfl⟩ := hp.unique hp'
      exact ⟨rfl, rfl⟩
    · exact ⟨f r, ν r, fun p above hp => absurd ⟨p, above, hp⟩ hv, fun _ => ⟨rfl, rfl⟩⟩
  choose f' ν' h1 h2 using hch
  refine ⟨f', ν', ⟨h.field, fun p above r hr => ?_, fun r hn => ?_, fun r hn hp => ?_,
    fun b r hb hneg => ?_⟩, fun p above r hr => h1 r p above hr⟩
  · rw [(h1 r p above hr).1, (h1 r p above hr).2]
    exact hg p above r hr
  · rw [(h2 r hn).1]
    exact h.planar r hn
  · rw [(h2 r hn).2]
    exact h.straight r hn hp
  · rw [(h2 r fun p above => hb.not_isVertical p above).2]
    exact h.twist b r hb hneg

end LocalPart

namespace CircleColumn

/-! ### The curves in the coordinates and the level -/

/-- The place of a column in the coordinates of its field, with the relative level. -/
def columnLevel (above : Bool) (s₀ s : ℝ) : (ℝ × ℝ) × ℝ :=
  (((if above then 1 else 3) * columnReach s₀ s, columnReach s₀ s), side above * (1 - s) ^ 2)

/-- Its framing there. -/
def columnLevelTurn (above : Bool) (l s₀ s : ℝ) : (ℝ × ℝ) × ℝ :=
  ((side above * (32 / l * columnLean s₀ s), 0), 2 / π * (1 - columnLean s₀ s))

theorem columnLean_mem (s₀ s : ℝ) : columnLean s₀ s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩

theorem columnReach_mem {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    columnReach s₀ s ∈ Icc (0 : ℝ) 1 :=
  ⟨columnReach_nonneg hs₀.2 s, columnReach_le_one hs₀.2 hs.2⟩

/-- A column moves after `s₀`. -/
theorem deriv_columnReach_pos {s₀ s : ℝ} (hs₀ : s₀ < 1) (hs : s₀ < s) :
    0 < deriv (columnReach s₀) s := by
  obtain ⟨r, hr, -, r1⟩ := exists_hasDerivAt_columnReach hs₀ s
  rw [hr.deriv]
  exact r1 hs

theorem deriv_columnReach_one {s₀ : ℝ} (hs₀ : s₀ < 1) :
    deriv (columnReach s₀) 1 = 1 / (1 - s₀) := by
  refine ((((hasDerivAt_id (1 : ℝ)).sub_const s₀).div_const (1 - s₀)).congr_of_eventuallyEq
    ?_).deriv
  filter_upwards [eventually_gt_nhds (show (1 + s₀) / 2 < 1 by linarith)] with t ht
  rw [columnReach, smoothTransition.one_of_one_le, mul_one]
  · rfl
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith

/-- The coordinates of a column are in the window. -/
theorem fieldMap_columnLevel_mem_box (above : Bool) {s₀ s : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    CapPiece.fieldMap (columnLevel above s₀ s).1 ∈ CapPiece.box := by
  obtain ⟨h1, h2⟩ := columnReach_mem hs₀ hs
  have h3 := smoothTransition.nonneg (8 * columnReach s₀ s)
  have h4 := smoothTransition.le_one (8 * columnReach s₀ s)
  have h5 := smoothTransition.nonneg (5 / 4 * columnReach s₀ s)
  have h6 := smoothTransition.le_one (5 / 4 * columnReach s₀ s)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases above <;>
    simp [columnLevel, CapPiece.fieldMap, CapPiece.fieldShift] <;> linarith

/-! ### The columns -/

section Lift

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The point of `X × ℝ` over a point of the coordinates at a relative level. -/
def levelPlace (h : X.carrier → ℝ) (Φ : ℝ × ℝ → X.carrier) (x : (ℝ × ℝ) × ℝ) : X.carrier × ℝ :=
  (Φ x.1, x.2 * √(h (Φ x.1)))

/-- A column over the coordinates. -/
def columnLift (h : X.carrier → ℝ) (Φ : ℝ × ℝ → X.carrier) (above : Bool) (s₀ s : ℝ) :
    X.carrier × ℝ :=
  levelPlace h Φ (columnLevel above s₀ s)

/-- The factor that makes the framing the unit vertical at the slot. -/
def liftScale (h : X.carrier → ℝ) (Φ : ℝ × ℝ → X.carrier) (above : Bool) : ℝ :=
  π / (2 * √(h (Φ ((if above then 1 else 3), 1))))

/-- The differential of the coordinates, read in the preferred chart. -/
def fieldDeriv (Φ : ℝ × ℝ → X.carrier) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q

/-- Its framing. -/
def columnLiftFraming (h : X.carrier → ℝ) (Φ : ℝ × ℝ → X.carrier) (l : ℝ) (above : Bool)
    (s₀ s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelPlace h Φ) (columnLevel above s₀ s)
    (liftScale h Φ above • columnLevelTurn above l s₀ s)

variable {D : Double X} {p : X.Bulk} {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)}

omit [RightRigidCategory C] in
theorem contMDiffOn_levelPlace (hΦ : IsFieldChart p Φ O) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (levelPlace D.height Φ)
      (O ×ˢ univ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ 2) ∞ (fun x : (ℝ × ℝ) × ℝ => Φ x.1)
      (O ×ˢ univ) :=
    hΦ.smooth.comp contDiff_fst.contMDiff.contMDiffOn fun x hx => hx.1
  refine h1.prodMk fun x hx => ContMDiffAt.contMDiffWithinAt ?_
  have hpos : 0 < D.height (Φ x.1) := D.height_pos (hΦ.mapsTo hx.1)
  exact contDiff_snd.contMDiff.contMDiffAt.mul (ContDiffAt.comp_contMDiffAt
    (g := fun t : ℝ => √t) (Real.contDiffAt_sqrt hpos.ne')
    ((D.isBoundaryDefining.contMDiff _).comp x
      (h1.contMDiffAt ((hΦ.isOpen.prod isOpen_univ).mem_nhds hx))))

omit [RightRigidCategory C] in
/-- The differential of the map to `X × ℝ`. -/
theorem exists_mfderiv_levelPlace (hΦ : IsFieldChart p Φ O) {x : (ℝ × ℝ) × ℝ} (hx : x.1 ∈ O) :
    ∃ ds : ℝ × ℝ →L[ℝ] ℝ, ∀ w : (ℝ × ℝ) × ℝ,
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelPlace D.height Φ) x w :
          EuclideanSpace ℝ (Fin 2) × ℝ) =
        (fieldDeriv Φ x.1 w.1, x.2 * ds w.1 + √(D.height (Φ x.1)) * w.2) := by
  have hΦx := hΦ.smooth.contMDiffAt (hΦ.isOpen.mem_nhds hx)
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q => √(D.height (Φ q))) x.1 :=
    ContDiffAt.comp_contMDiffAt (g := fun t : ℝ => √t)
      (Real.contDiffAt_sqrt (D.height_pos (hΦ.mapsTo hx)).ne')
      ((D.isBoundaryDefining.contMDiff _).comp x.1 hΦx)
  set ds := fderiv ℝ (fun q => √(D.height (Φ q))) x.1
  have hd : HasFDerivAt (fun q => √(D.height (Φ q))) ds x.1 :=
    (hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  refine ⟨ds, fun w => ?_⟩
  have h1 := (hΦx.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt
  have h2 := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := x)).mul
    (hd.comp x (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt)
  erw [(h1.prodMk h2.hasMFDerivAt).mfderiv]
  refine Prod.ext rfl ?_
  show x.2 • ds w.1 + √(D.height (Φ x.1)) • w.2 = _
  rw [smul_eq_mul, smul_eq_mul]

omit [RightRigidCategory C] in
/-- The differential of the coordinates of a field is injective. -/
theorem injective_mfderiv_fieldChart (hΦ : IsFieldChart p Φ O) {q : ℝ × ℝ} (hq : q ∈ O)
    {v : ℝ × ℝ} (hv : fieldDeriv Φ q v = 0) :
    v = 0 := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (Φ q)
  have h : 0 < σ * area (fieldDeriv Φ q (1, 0)) (fieldDeriv Φ q (0, 1)) :=
    (hσ _ _).1 (hΦ.positive q hq)
  set L := fieldDeriv Φ q
  set a : EuclideanSpace ℝ (Fin 2) := L (1, 0)
  set b : EuclideanSpace ℝ (Fin 2) := L (0, 1)
  have e : v.1 • a + v.2 • b = (0 : EuclideanSpace ℝ (Fin 2)) := by
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    have e : L v = v.1 • L (1, 0) + v.2 • L (0, 1) :=
      (congrArg L hv').trans ((L.map_add _ _).trans
        (congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _)))
    exact e.symm.trans hv
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
  have hA : a 0 * b 1 - a 1 * b 0 ≠ 0 := fun hz => by
    rw [area, hz, MulZeroClass.mul_zero] at h
    exact lt_irrefl _ h
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hA) ((mul_eq_zero.1 ?_).resolve_right hA)
  · linear_combination b 1 * e0 - b 0 * e1
  · linear_combination a 0 * e1 - a 1 * e0

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C}

omit [RightRigidCategory C] in
/-- **The curves are columns.** -/
theorem isColumnLift_columnLift (hΦ : IsFieldChart p Φ O) (L : LocalPart X n pt vec out col)
    {above : Bool} {r₀ : L.Inner}
    (hcore : EqOn (L.core r₀) (fun s => Φ ((if above then 1 else 3) * (9 / 10 + s / 10),
      9 / 10 + s / 10)) (Icc 0 1))
    {l s₀ : ℝ} (hl : 0 < l) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hmark : ∀ m ∈ D.surface.marks,
      D.incl m.pt = (X.bulkPt p, side above * √(D.height (X.bulkPt p))) →
        ∃ β > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) (side above, 0) :
          EuclideanSpace ℝ (Fin 2)) =
            β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
              EuclideanSpace ℝ (Fin 2))) :
    L.IsColumnLift D p Φ O above r₀ (columnLift D.height Φ above s₀)
      (columnLiftFraming D.height Φ l above s₀) := by
  have hπ := Real.pi_pos
  set σ : ℝ := side above with hσdef
  set slot : ℝ := if above then 1 else 3 with hslot
  have hσif : (if above then (1 : ℝ) else -1) = σ := rfl
  have hσ2 : σ * σ = 1 := by cases above <;> simp [hσdef, side]
  set g := columnReach s₀ with hg
  set L' := levelPlace D.height Φ with hL'
  set cl := columnLevel above s₀ with hcl
  set c := liftScale D.height Φ above with hc
  set w : ℝ → (ℝ × ℝ) × ℝ := fun s => c • columnLevelTurn above l s₀ s with hw
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, (cl s).1 ∈ O := fun s hs => by
    obtain ⟨h0, h1⟩ := columnReach_mem hs₀ hs
    refine hΦ.square ⟨?_, h0, by show g s ≤ 2; linarith⟩
    constructor <;> cases above <;> simp [hcl, columnLevel] <;> linarith
  have hs1O : ((slot, 1) : ℝ × ℝ) ∈ O := by
    have h := hO 1 (right_mem_Icc.2 zero_le_one)
    simpa [hcl, columnLevel, columnReach_one hs₀.2, hslot] using h
  have hpos : ∀ {q}, q ∈ O → 0 < D.height (Φ q) := fun hq => D.height_pos (hΦ.mapsTo hq)
  have hc0 : 0 < c := div_pos hπ (mul_pos two_pos (Real.sqrt_pos.2 (hpos hs1O)))
  have hcld : ContDiff ℝ ∞ cl :=
    ((contDiff_const.mul (contDiff_columnReach s₀)).prodMk (contDiff_columnReach s₀)).prodMk
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
  have hwd : ContDiff ℝ ∞ w :=
    (((contDiff_const.mul (contDiff_const.mul (contDiff_columnLean s₀))).prodMk
      contDiff_const).prodMk (contDiff_const.mul
        (contDiff_const.sub (contDiff_columnLean s₀)))).const_smul c
  have hcl' : ∀ s, deriv cl s =
      ((slot * deriv g s, deriv g s), σ * (-2 * (1 - s))) := fun s => by
    have h := ((contDiff_columnReach s₀).differentiable (by simp) s).hasDerivAt
    refine (((h.const_mul slot).prodMk h).prodMk
      ((((hasDerivAt_id s).const_sub 1).pow 2).const_mul σ |>.congr_deriv ?_)).deriv
    simp
  have hLs := contMDiffOn_levelPlace (D := D) hΦ
  have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := hΦ.isOpen.prod isOpen_univ
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocity (columnLift D.height Φ above s₀) s =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L' (cl s) (deriv cl s) := fun s hs => by
    have h := ((hLs.contMDiffAt (hopen.mem_nhds ⟨hO s hs, mem_univ _⟩)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s
      ((hcld.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt)
    unfold curveVelocity
    erw [(h.hasMFDerivWithinAt (s := Icc 0 1)).mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
    show mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L' (cl s)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv cl s) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  have hturn : ∀ s, w s =
      ((σ * (c * (32 / l * columnLean s₀ s)), 0), c * (2 / π * (1 - columnLean s₀ s))) :=
    fun s => by
    simp [hw, columnLevelTurn, hσdef]
    ring
  have hlev : ∀ {s : ℝ}, s ≠ 1 → 0 < (1 - s) ^ 2 := fun hs => by
    have := sub_ne_zero.2 hs.symm
    positivity
  refine ⟨hLs.comp hcld.contMDiff.contMDiffOn fun s hs => ⟨hO s hs, mem_univ _⟩, ⟨?_, ?_⟩,
    fun s hs => ⟨_, hO s hs, rfl⟩, fun s hs => ?_, fun a ha b hb hab => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smooth in the tangent bundle
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ).tangent ∞
        (fun s => (⟨cl s, w s⟩ : TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ))) (Icc 0 1) :=
      Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨hcld.contMDiff.contMDiffOn, hwd.contMDiff.contMDiffOn⟩
    refine ((hLs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn).comp hsec
      fun s hs => ⟨hO s hs, mem_univ _⟩).congr fun s hs => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show columnLiftFraming D.height Φ l above s₀ s =
      mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L' (O ×ˢ univ) (cl s) (w s)
    rw [mfderivWithin_of_isOpen hopen ⟨hO s hs, mem_univ _⟩]
    rfl
  · intro s hs
    rw [LinearIndependent.pair_iff]
    intro a b h0
    obtain ⟨ds, hds⟩ := exists_mfderiv_levelPlace (D := D) hΦ (hO s hs)
    have hsum : a • ((fieldDeriv Φ (cl s).1 (deriv cl s).1,
          (cl s).2 * ds (deriv cl s).1 + √(D.height (Φ (cl s).1)) * (deriv cl s).2) :
            EuclideanSpace ℝ (Fin 2) × ℝ) +
        b • (fieldDeriv Φ (cl s).1 (w s).1,
          (cl s).2 * ds (w s).1 + √(D.height (Φ (cl s).1)) * (w s).2) = 0 :=
      (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 2) × ℝ => a • u + b • v)
        ((hvel s hs).trans (hds (deriv cl s))) (hds (w s))).symm.trans h0
    obtain ⟨hu, hv⟩ := Prod.ext_iff.1 hsum
    set dΦ := fieldDeriv Φ (cl s).1
    have hu' : dΦ (a • (deriv cl s).1 + b • (w s).1) = 0 := by
      rw [map_add, map_smul, map_smul]
      exact hu
    have hz : a • (deriv cl s).1 + b • (w s).1 = 0 := injective_mfderiv_fieldChart hΦ (hO s hs) hu'
    have hv0 : a * (deriv cl s).2 + b * (w s).2 = 0 := by
      have h1 : a * ds (deriv cl s).1 + b * ds (w s).1 = 0 := by
        simpa using congrArg ds hz
      have h2 : √(D.height (Φ (cl s).1)) * (a * (deriv cl s).2 + b * (w s).2) = 0 := by
        simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul] at hv
        linear_combination hv - (cl s).2 * h1
      exact (mul_eq_zero.1 h2).resolve_left (Real.sqrt_pos.2 (hpos (hO s hs))).ne'
    have hv' := hv0
    rw [hcl', hturn] at hz hv'
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hz hv'
    obtain ⟨hz1, hz2⟩ := hz
    rw [mul_zero, add_zero] at hz2
    have hmove : columnLean s₀ s ≠ 1 → a = 0 := fun hne =>
      (mul_eq_zero.1 hz2).resolve_right (deriv_columnReach_pos hs₀.2
        (not_le.1 fun hle => hne (columnLean_of_le hs₀.2 hle))).ne'
    have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
    have hb : b = 0 := by
      by_contra hb
      have hsg : a * (slot * deriv g s) = 0 := by
        rw [mul_left_comm, hz2, mul_zero]
      rw [hsg, zero_add] at hz1
      have hlean : columnLean s₀ s = 0 := by simpa [hb, hσ0, hc0.ne', hl.ne'] using hz1
      rw [hmove (by rw [hlean]; norm_num), hlean] at hv'
      simp [hb, hc0.ne', hπ.ne'] at hv'
    subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    have hs1 : s = 1 := by
      have : a * (σ * (-2 * (1 - s))) = 0 := by simpa using hv'
      simp [ha, hσ0] at this
      linarith
    exact ha (hmove (by rw [hs1, columnLean_one hs₀.2]; norm_num))
  · show 0 < (if above then (1 : ℝ) else -1) * (σ * (1 - s) ^ 2 * √(D.height (Φ (cl s).1)))
    rw [hσif, ← mul_assoc, ← mul_assoc, hσ2, one_mul]
    exact mul_pos (hlev hs.2.ne) (Real.sqrt_pos.2 (hpos (hO s (Ico_subset_Icc_self hs))))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    have hq : (cl a).1 = (cl b).1 := hΦ.injOn (hO a ha) (hO b hb) h1
    replace h2 : σ * (1 - a) ^ 2 * √(D.height (Φ (cl a).1)) =
        σ * (1 - b) ^ 2 * √(D.height (Φ (cl b).1)) := h2
    have h3 : σ * (1 - a) ^ 2 * √(D.height (Φ (cl b).1)) =
        σ * (1 - b) ^ 2 * √(D.height (Φ (cl b).1)) := hq ▸ h2
    have h4 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσ2)
      (mul_right_cancel₀ (Real.sqrt_pos.2 (hpos (hO b hb))).ne' h3)
    linarith [(pow_left_inj₀ (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2) two_ne_zero).1 h4]
  · rw [hcore (right_mem_Icc.2 zero_le_one)]
    refine Prod.ext ?_ ?_
    · simp [columnLift, levelPlace, columnLevel, columnReach_one hs₀.2, hslot]
      norm_num
    · simp [columnLift, levelPlace, columnLevel]
  · refine ⟨10 / (1 - s₀), div_pos (by norm_num) (sub_pos.2 hs₀.2), ?_⟩
    obtain ⟨ds, hds⟩ := exists_mfderiv_levelPlace (D := D) hΦ
      (x := cl 1) (hO 1 (right_mem_Icc.2 zero_le_one))
    have hd1 : deriv cl 1 = ((slot * (1 / (1 - s₀)), 1 / (1 - s₀)), σ * (-2 * (1 - 1))) := by
      rw [hcl', deriv_columnReach_one hs₀.2]
    refine (((hvel 1 (right_mem_Icc.2 zero_le_one)).trans (hds _)).trans (congrArg
      (fun u : (ℝ × ℝ) × ℝ => (fieldDeriv Φ (cl 1).1 u.1,
        (cl 1).2 * ds u.1 + √(D.height (Φ (cl 1).1)) * u.2)) hd1)).trans ?_
    set ψ : ℝ → ℝ × ℝ := fun s => (slot * (9 / 10 + s / 10), 9 / 10 + s / 10) with hψ
    have hψ1 : ψ 1 = (slot, 1) := by norm_num [hψ]
    have hψd : HasDerivAt ψ (slot * (1 / 10), 1 / 10) 1 :=
      ((((hasDerivAt_id (1 : ℝ)).div_const 10).const_add (9 / 10)).const_mul slot).prodMk
        (((hasDerivAt_id (1 : ℝ)).div_const 10).const_add (9 / 10))
    have hcomp := ((hΦ.smooth.contMDiffAt (hΦ.isOpen.mem_nhds hs1O)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [← hψ1] at hcomp
    have hcore' : curveVelocity (fun s => (L.core r₀ s, (0 : ℝ))) 1 =
        (fieldDeriv Φ (ψ 1) (slot * (1 / 10), 1 / 10), (0 : ℝ)) := by
      have h := ((hcomp.comp (1 : ℝ) hψd.hasFDerivAt.hasMFDerivAt).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : ℝ))).hasMFDerivWithinAt
          (s := Icc (0 : ℝ) 1)
      unfold curveVelocity
      erw [(HasMFDerivWithinAt.congr_of_eventuallyEq (f₁ := fun s => (L.core r₀ s, (0 : ℝ))) h
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs => Prod.ext (hcore hs) rfl)
        (Prod.ext (hcore (right_mem_Icc.2 zero_le_one)) rfl)).mfderivWithin
          (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one)).uniqueMDiffWithinAt]
      refine Prod.ext ?_ rfl
      show fieldDeriv Φ (ψ 1) (ContinuousLinearMap.toSpanSingleton ℝ
        ((slot * (1 / 10), 1 / 10) : ℝ × ℝ) (1 : ℝ)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hcl1 : (cl 1).1 = ψ 1 := by
      rw [hψ1]
      simp [hcl, columnLevel, columnReach_one hs₀.2, hslot]
    rw [hcore']
    refine Prod.ext ?_ ?_
    · show fieldDeriv Φ (cl 1).1 (slot * (1 / (1 - s₀)), 1 / (1 - s₀)) =
        (10 / (1 - s₀)) • fieldDeriv Φ (ψ 1) (slot * (1 / 10), 1 / 10)
      rw [hcl1]
      refine (congrArg _ ?_).trans (map_smul _ _ _)
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    · simp [hcl, columnLevel]
  · obtain ⟨ds, hds⟩ := exists_mfderiv_levelPlace (D := D) hΦ
      (x := cl 1) (hO 1 (right_mem_Icc.2 zero_le_one))
    refine (hds (w 1)).trans ?_
    rw [hturn, columnLean_one hs₀.2]
    refine Prod.ext ?_ ?_
    · simp only [mul_zero, Prod.mk_zero_zero, map_zero]
    · have h2 : (cl 1).2 = 0 := by simp [hcl, columnLevel]
      have h1 : (cl 1).1 = (slot, 1) := by simp [hcl, columnLevel, columnReach_one hs₀.2, hslot]
      simp only [h2, h1, zero_mul, zero_add, hc, liftScale, ← hslot]
      have := (Real.sqrt_pos.2 (hpos hs1O)).ne'
      field_simp
      ring
  · refine ⟨g, (monotone_columnReach hs₀.2).monotoneOn _, columnReach_of_le hs₀.2 hs₀.1.le,
      columnReach_one hs₀.2, fun s _ => rfl, ?_, fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
    · show σ * (1 - 0) ^ 2 * √(D.height (Φ (cl 0).1)) = σ * √(D.height (X.bulkPt p))
      simp [hcl, columnLevel, columnReach_of_le hs₀.2 hs₀.1.le, ← hΦ.origin, hσdef]
    · show 0 < σ * (σ * (1 - s) ^ 2 * √(D.height (Φ (cl s).1)))
      rw [← mul_assoc, ← mul_assoc, hσ2, one_mul]
      exact mul_pos (hlev hs.2.ne) (Real.sqrt_pos.2 (hpos (hO s (Ioo_subset_Icc_self hs))))
    · show (σ * (1 - s) ^ 2 * √(D.height (Φ (cl s).1))) ^ 2 < D.height (Φ (cl s).1)
      have h := hpos (hO s (Ioo_subset_Icc_self hs))
      rw [mul_pow, Real.sq_sqrt h.le, mul_pow, sq σ, hσ2, one_mul]
      refine mul_lt_of_lt_one_left h ?_
      rw [← pow_mul]
      exact pow_lt_one₀ (by linarith [hs.2]) (by linarith [hs.1]) (by norm_num)
    · obtain ⟨ds, hds⟩ := exists_mfderiv_levelPlace (D := D) hΦ
        (x := cl s) (hO s (Ioo_subset_Icc_self hs))
      have hν : columnLiftFraming D.height Φ l above s₀ s =
          (fieldDeriv Φ (cl s).1 (σ * (c * (32 / l * columnLean s₀ s)), 0),
            (cl s).2 * ds (σ * (c * (32 / l * columnLean s₀ s)), 0) +
              √(D.height (Φ (cl s).1)) * (c * (2 / π * (1 - columnLean s₀ s)))) := by
        refine (hds (w s)).trans ?_
        rw [hturn]
      refine ⟨0, c * (32 / l * columnLean s₀ s), ?_,
        mul_nonneg hc0.le (mul_nonneg (by positivity) (columnLean_mem s₀ s).1),
        fun h0 => ⟨rfl, ?_⟩, fun _ => rfl⟩
      · refine (congrArg Prod.fst hν).trans ?_
        rw [zero_smul, add_zero]
        show fieldDeriv Φ (cl s).1 _ = (σ * (c * (32 / l * columnLean s₀ s))) •
          fieldDeriv Φ (cl s).1 (1, 0)
        rw [← map_smul]
        simp
      · have hlean : columnLean s₀ s = 0 := by simpa [hc0.ne', hl.ne'] using h0
        refine lt_of_lt_of_eq ?_ (congrArg Prod.snd hν).symm
        simp only [hlean, mul_zero, Prod.mk_zero_zero, map_zero, zero_add, sub_zero]
        exact mul_pos (Real.sqrt_pos.2 (hpos (hO s (Ioo_subset_Icc_self hs)))) (by positivity)
  · intro m hm hm0
    have hcl0 : ∀ {s}, s ≤ s₀ → (cl s).1 = (0, 0) := fun hs => by
      simp [hcl, columnLevel, columnReach_of_le hs₀.2 hs]
    obtain ⟨β, hβ, hv⟩ := hmark m hm (hm0.trans (by
      show (Φ (cl 0).1, σ * (1 - 0) ^ 2 * √(D.height (Φ (cl 0).1))) = _
      simp [hcl0 hs₀.1.le, hΦ.origin, hσdef]))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₀.1), self_mem_nhdsWithin]
      with s hs hs'
    refine ⟨(congrArg Φ (hcl0 (le_of_lt hs))).trans hΦ.origin, c * (32 / l) * β,
      mul_pos (mul_pos hc0 (by positivity)) hβ, ?_⟩
    obtain ⟨ds, hds⟩ := exists_mfderiv_levelPlace (D := D) hΦ (x := cl s) (hO s hs')
    refine (congrArg Prod.fst (hds (w s))).trans ?_
    rw [hturn, columnLean_of_le hs₀.2 (le_of_lt hs), hcl0 (le_of_lt hs), mul_smul]
    refine Eq.trans ?_ (congrArg ((c * (32 / l)) • ·) hv)
    show fieldDeriv Φ (0, 0) _ = (c * (32 / l)) • fieldDeriv Φ (0, 0) (σ, 0)
    rw [← map_smul]
    refine congrArg _ ?_
    simp
    ring

end Lift

/-! ### The fold of the columns -/

/-- The coordinates of the new tube over the coordinates of the field of the cap `b`. -/
def fieldTubeCoord (b : Bool) (l : ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  windowPlace b (l / 16) 0 (CapPiece.fieldMap x.1) + (-side b * (π / 2 * x.2), 0, 0)

theorem fieldTubeCoord_columnLevel (b above : Bool) (l s₀ s : ℝ) :
    fieldTubeCoord b l (columnLevel above s₀ s) = columnStrand b above l s₀ s := by
  simp only [fieldTubeCoord, columnStrand, columnLevel]
  refine congrArg (_ + ·) (Prod.ext ?_ rfl)
  show -side b * (π / 2 * (side above * (1 - s) ^ 2)) = _
  ring

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

omit [RightRigidCategory C] in
/-- **The fold of a point over the coordinates of a field.** -/
theorem foldGlue_levelPlace (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) {b : Bool} {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 32) {x : (ℝ × ℝ) × ℝ} (hx : CapPiece.fieldMap x.1 ∈ CapPiece.box)
    (hu : x.2 ∈ Icc (-1 : ℝ) 1) {z : W'.carrier}
    (hz : eY z = levelPlace D'.height (Y.capFrame l b ∘ CapPiece.fieldMap) x) :
    foldGlue Y D D' eX S eY z = S.newTube (Circle.exp (fieldTubeCoord b l x).1,
      ⟨(fieldTubeCoord b l x).2.1, (fieldTubeCoord b l x).2.2⟩) := by
  set v := CapPiece.fieldMap x.1
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hv : (l • !₂[-side b * v 1, v 0] : Net.Plane) 0 ^ 2 +
      (l • !₂[-side b * v 1, v 0] : Net.Plane) 1 ^ 2 ≤ 3 / 4 := by
    have hs := side_mul_self b
    have e : (l • !₂[-side b * v 1, v 0] : Net.Plane) 0 ^ 2 +
        (l • !₂[-side b * v 1, v 0] : Net.Plane) 1 ^ 2 = l ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      simp
      linear_combination (l ^ 2 * v 1 ^ 2) * hs
    rw [e]
    calc l ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤ (1 / 32) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by gcongr
      _ ≤ 3 / 4 := by nlinarith
  refine (foldGlue_capDisc hf he hτ hv hu hz).trans (congrArg S.newTube (Prod.ext ?_ ?_))
  · refine congrArg Circle.exp ?_
    cases b <;> simp [fieldTubeCoord, windowPlace, capAngle, side] <;> ring
  · refine Complex.ext ?_ ?_ <;>
      simp [fieldTubeCoord, windowPlace, v] <;>
      ring

omit [RightRigidCategory C] in
/-- The differential of the coordinates at the framing of a column. -/
theorem fderiv_fieldTubeCoord_turn (b above : Bool) {l : ℝ} (hl : l ≠ 0) (s₀ s : ℝ) :
    fderiv ℝ (fieldTubeCoord b l) (columnLevel above s₀ s) (columnLevelTurn above l s₀ s) =
      columnFraming b above s₀ s := by
  set x := columnLevel above s₀ s
  set w := columnLevelTurn above l s₀ s with hw
  have hd : HasDerivAt (fun t : ℝ => fieldTubeCoord b l (x + t • w))
      (columnFraming b above s₀ s) 0 := by
    have h1 : ∀ t : ℝ, fieldTubeCoord b l (x + t • w) =
        fieldTubeCoord b l x + t • columnFraming b above s₀ s := fun t => by
      simp only [fieldTubeCoord, windowPlace, CapPiece.fieldMap, columnFraming, hw,
        columnLevelTurn]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp <;> ring
    simp only [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (columnFraming b above s₀ s)).const_add (fieldTubeCoord b l x)
  have hdiff : DifferentiableAt ℝ (fieldTubeCoord b l) x := by
    have hF : DifferentiableAt ℝ CapPiece.fieldMap x.1 := by
      have e : CapPiece.fieldMap = CapPiece.fieldPlane ∘ BulkPiece.toPlane :=
        funext fun q => (CapPiece.fieldPlane_toPlane q).symm
      rw [e]
      exact (CapPiece.contDiff_fieldPlane.differentiable (by simp) _).comp _
        ((contDiff_affineSquare _ _ _).differentiable (by simp) _)
    have hP : ∀ m : Fin 2, DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ =>
        CapPiece.fieldMap q.1 m) x := fun m =>
      ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiable _).comp x (hF.comp x differentiableAt_fst)
    unfold fieldTubeCoord windowPlace
    have h0 := hP 0
    have h1 := hP 1
    fun_prop
  have := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x) (by simp)
  exact (this.unique hd).symm ▸ by simp

/-- The framing of the marks at a new insertion. -/
theorem exists_mark_capFrame {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) (hr : 0 < r) {l : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1 / 32) (c above : Bool) :
    ∀ m ∈ D'.surface.marks, D'.incl m.pt = (Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr c)),
        side above * √(D'.height (Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr c))))) →
      ∃ β > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.capFrame l c ∘ CapPiece.fieldMap) (0, 0)
          (side above, 0) : EuclideanSpace ℝ (Fin 2)) =
        β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m.pt m.vec :
          EuclideanSpace ℝ (Fin 2)) := by
  intro m hm hincl
  obtain ⟨hnum, hcap, -⟩ := hH
  set n : Fin P.num := if above then Fin.cast hnum.symm 0 else Fin.cast hnum.symm 1 with hn
  set σ : ℝ := side above with hσ
  have hincl' : ∀ {p : ℝ × ℝ × ℝ}, p ∈ hemisphere c → (D'.incl (P.cap n c p)).1 =
      Y.cap c (p.1, σ * p.2.1, p.2.2) := fun {p} hp => by
    cases above
    · exact (congrArg Prod.fst (hcap c p hp).2).trans (by simp [hσ, side])
    · exact (congrArg Prod.fst (hcap c p hp).1).trans (by simp [hσ, side])
  have h0 : (0 : Net.Plane) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  have epole : capPoint c (0 : Net.Plane) = pole c := by cases c <;> simp [capPoint, pole, side]
  have hpole : pole c ∈ hemisphere c := epole ▸ (capPoint_mem h0).1
  have hpt : m.pt = P.cap n c (pole c) := by
    refine D'.injective_incl (hincl.trans ?_)
    rw [(Y.bulk_new c).1]
    cases above
    · refine ((hcap c _ hpole).2.trans ?_).symm
      cases c <;> simp [hσ, side, pole]
    · refine ((hcap c _ hpole).1.trans ?_).symm
      simp [hσ, side]
  obtain ⟨m', hm'pt, hm', -, -, a, ha, hvec⟩ := P.mark n c
  obtain rfl : m = m' := D'.surface.injOn_pt hm hm' (hpt.trans hm'pt.symm)
  -- the two readings of the line through the pole
  set incl₁ : D'.surface.surface.carrier → Y.sheet.carrier := fun z => (D'.incl z).1
  set w : ℝ → Net.Plane := fun t => t • EuclideanSpace.single 1 1 with hw
  set wl : ℝ → ℝ × ℝ := fun t => (t * (2 * σ / l), 0) with hwl
  set Φ := Y.capFrame l c ∘ CapPiece.fieldMap with hΦ
  have hw0 : w 0 = 0 := by simp [hw]
  have hwl0 : wl 0 = (0, 0) := by simp [hwl]
  have hwld : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) wl 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((2 * σ / l, 0) : ℝ × ℝ)) := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * σ / l)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [one_mul] at h
    exact h.hasFDerivAt.hasMFDerivAt
  have heq : incl₁ ∘ P.cap n c ∘ capPoint c ∘ w =ᶠ[𝓝 (0 : ℝ)] Φ ∘ wl := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ Metric.ball (0 : Net.Plane) 1 :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by simp))
    filter_upwards [hnear] with t ht
    simp only [incl₁, Function.comp_apply]
    rw [hincl' (capPoint_mem ht).1, hΦ, Function.comp_apply, CircleCut.capFrame,
      CircleCut.capDisc]
    refine congrArg (Y.cap c) ?_
    have hσ2 : σ ^ 2 = 1 := (sq σ).trans (side_mul_self above)
    simp [hw, hwl, capPoint, CapPiece.fieldMap, CapPiece.fieldShift,
      smoothTransition.zero_of_nonpos (le_refl (0 : ℝ)), mul_pow]
    constructor
    · field_simp
    · left
      field_simp
      simp [hσ2]
  obtain ⟨O, hO, hsub, hs⟩ := P.contMDiffOn_cap n c
  have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (wl 0) := by
    rw [hwl0, hΦ]
    have hF0 : CapPiece.fieldMap (0, 0) = 0 := by
      rw [← CapPiece.fieldPlane_toPlane, show BulkPiece.toPlane (0, 0) = 0 by
        simp [BulkPiece.toPlane_apply], CapPiece.fieldPlane_zero]
    have hbox : (0 : Net.Plane) ∈ CapPiece.box :=
      show (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 ∧ (0 : ℝ) ∈ Ioo (-2 : ℝ) 8 from
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hF : ContDiff ℝ ∞ CapPiece.fieldMap := by
      rw [show CapPiece.fieldMap = CapPiece.fieldPlane ∘ BulkPiece.toPlane from
        funext fun q => (CapPiece.fieldPlane_toPlane q).symm]
      exact CapPiece.contDiff_fieldPlane.comp (contDiff_affineSquare _ _ _)
    have hcf : ContMDiffAt 𝓘(ℝ, Net.Plane) (𝓡∂ 2) ∞ (Y.capFrame l c)
        (CapPiece.fieldMap (0, 0)) :=
      hF0.symm ▸ (Y.isLocalDiffeomorphAt_capFrame hr hl hl' c hbox).contMDiffAt
    exact (hcf.comp ((0, 0) : ℝ × ℝ) hF.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hderiv : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (incl₁ ∘ P.cap n c ∘ capPoint c ∘ w) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ wl) 0 (1 : ℝ) :=
    congrArg (fun L => L (1 : ℝ)) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2))
  set I₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) incl₁ (P.cap n c (pole c)) with hI₁
  set K : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap n c) (pole c) with hK
  have hleft : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (incl₁ ∘ P.cap n c ∘ capPoint c ∘ w) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = I₁ (K (0, 1, 0)) := by
    have hwd' : HasDerivAt w (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      rw [one_smul] at h
      exact h
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (capPoint c ∘ w) 0
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, 1, 0) : ℝ × ℝ × ℝ)) := by
      have hd : HasDerivAt (capPoint c ∘ w)
          (fderiv ℝ (capPoint c) 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 :=
        (((contDiffAt_capPoint h0).differentiableAt
          (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
            hwd' hw0.symm
      have he : fderiv ℝ (capPoint c) 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          ((0, 1, 0) : ℝ × ℝ × ℝ) := by
        rw [fderiv_capPoint h0]
        simp
      rw [he] at hd
      exact hd.hasFDerivAt.hasMFDerivAt
    have e0 : (capPoint c ∘ w) 0 = pole c := by rw [Function.comp_apply, hw0, epole]
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap n c) ((capPoint c ∘ w) 0) K := by
      rw [e0]
      exact ((hs.contMDiffAt (hO.mem_nhds (hsub hpole))).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 2) (𝓡∂ 2) incl₁ ((P.cap n c ∘ capPoint c ∘ w) 0) I₁ := by
      rw [show (P.cap n c ∘ capPoint c ∘ w) 0 = P.cap n c (pole c) from congrArg (P.cap n c) e0]
      exact ((D'.contMDiff_incl.fst _).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    erw [(h3.comp (0 : ℝ) (h2.comp (0 : ℝ) h1)).mfderiv]
    show I₁ (K (ContinuousLinearMap.toSpanSingleton ℝ ((0, 1, 0) : ℝ × ℝ × ℝ) (1 : ℝ))) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hright : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ wl) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      fieldDeriv Φ (wl 0) (2 * σ / l, 0) := by
    erw [(hΦd.hasMFDerivAt.comp (0 : ℝ) hwld).mfderiv]
    show fieldDeriv Φ (wl 0) (ContinuousLinearMap.toSpanSingleton ℝ
      ((2 * σ / l, 0) : ℝ × ℝ) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hL : fieldDeriv Φ (0, 0) (2 * σ / l, 0) = I₁ (K (0, 1, 0)) :=
    (congrArg (fun q => fieldDeriv Φ q (2 * σ / l, 0)) hwl0.symm).trans
      (hright.symm.trans (hderiv.symm.trans hleft))
  have key : ∀ (q : D'.surface.surface.carrier) (hq : m.pt = q) (u : TangentSpace (𝓡 2) q),
      (hq ▸ m.vec : TangentSpace (𝓡 2) q) = u →
        (mfderiv (𝓡 2) (𝓡∂ 2) incl₁ m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡 2) (𝓡∂ 2) incl₁ q u := by
    rintro q rfl u rfl
    rfl
  have hmv : (mfderiv (𝓡 2) (𝓡∂ 2) incl₁ m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      a • I₁ (K (0, 1, 0)) := (key _ hm'pt _ hvec).trans (I₁.map_smul a (K (0, 1, 0)))
  refine ⟨l / (2 * a), by positivity, ?_⟩
  refine Eq.trans ?_ (congrArg ((l / (2 * a)) • ·) hmv).symm
  show fieldDeriv Φ (0, 0) (σ, 0) = (l / (2 * a)) • a • I₁ (K (0, 1, 0))
  rw [smul_smul, ← hL, ← map_smul]
  refine congrArg _ (Prod.ext ?_ (by simp))
  simp
  field_simp

section Drawing

variable {ε : ℝ} {hf : IsCircleCollar X f ε} {Z : CircleCut X f ε i j i' j' φ φ'}
  {E : Double Z.sheet} {B : BandLayout hf D}
  {hc : range B.collar.map ⊆ (B.cutPart Z).toPart.source}

/-- **A drawing of the figures in the caps with these columns.** -/
theorem exists_columnDrawing {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
    {P : ArcPairs E.surface} {glue : E.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Z.IsFoldedData θ e₁ e₂ D E P glue) (F : BandFill B (B.cutPart Z) hc)
    (T : F.splice.NewDrawing E) (e : F.Inner ≃ Bool × Fin 4) {l s₀ : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 32) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hchart : ∀ c, T.chart (Z.bulkEquiv (Sum.inr c)) = Z.capFrame l c ∘ CapPiece.fieldMap)
    (hmarks : ∀ n,
      F.marks n = if (e n).2 = 0 then {Z.bulkEquiv (Sum.inr (e n).1)} else ∅)
    (hcore : ∀ n, (e n).2 = 0 → ∀ above r₀,
      (F.piece n).part.IsVertical (Z.bulkEquiv (Sum.inr (e n).1)) above r₀ →
      EqOn ((F.piece n).part.core r₀) (fun s => Z.capFrame l (e n).1 (CapPiece.fieldMap
        ((if above then 1 else 3) * (9 / 10 + s / 10), 9 / 10 + s / 10))) (Icc 0 1)) :
    ∃ T' : F.splice.NewDrawing E, T'.chart = T.chart ∧ T'.domain = T.domain ∧
      ∀ n, (e n).2 = 0 → ∀ above r₀,
        (F.piece n).part.IsVertical (Z.bulkEquiv (Sum.inr (e n).1)) above r₀ →
        T'.curve (some n) r₀ =
            columnLift E.height (Z.capFrame l (e n).1 ∘ CapPiece.fieldMap) above s₀ ∧
          T'.framing (some n) r₀ =
            columnLiftFraming E.height (Z.capFrame l (e n).1 ∘ CapPiece.fieldMap) l above s₀ := by
  have hcol : ∀ n p above r₀, (F.splice.piece n).part.IsVertical p above r₀ →
      (F.splice.piece n).part.IsColumnLift E p (T.chart p) (T.domain p) above r₀
        (columnLift E.height (T.chart p) above s₀)
        (columnLiftFraming E.height (T.chart p) l above s₀) := by
    intro n p above r₀ hr
    obtain ⟨d, hd, -⟩ := id hr
    have hp := (F.splice.piece n).bulk_at p d (Or.inl hd)
    rcases n with _ | n
    · exact absurd hp (by simp [BandFill.splice, BandFill.newMarks])
    have hp' : p ∈ F.marks n := hp
    rw [hmarks n] at hp'
    split_ifs at hp' with h0
    · obtain rfl : p = _ := hp'
      refine isColumnLift_columnLift
        (T.isFieldChart _ (F.splice.notMem_range_bulk hd)) _ ?_ hl hs₀ ?_
      · rw [hchart]
        exact hcore n h0 above r₀ hr
      · rw [hchart]
        exact exists_mark_capFrame hH hf.width.1 hl hl' _ above
    · exact hp'.elim
  choose g m hdr hgm using fun n => (T.drawn n).exists_replace
    (fun p above => columnLift E.height (T.chart p) above s₀)
    (fun p above => columnLiftFraming E.height (T.chart p) l above s₀) (hcol n)
  refine ⟨⟨T.chart, T.domain, T.isFieldChart, T.apart, T.outside, g, m, hdr⟩, rfl, rfl,
    fun n _ above r₀ hr => ?_⟩
  obtain ⟨h1, h2⟩ := hgm (some n) _ above r₀ hr
  rw [hchart] at h1 h2
  exact ⟨h1, h2⟩

end Drawing

end CircleColumn

end DefectTQFT.FRS

end
