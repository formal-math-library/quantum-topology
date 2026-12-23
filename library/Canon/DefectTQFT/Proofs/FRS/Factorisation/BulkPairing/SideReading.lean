/-
The arc of a ball and the columns outside on one side, read in the coordinates of the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterFigures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ShellSides
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideFigure
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball

/-!
# One side in the coordinates of the drawing

The arc of a ball, carried into the three-sphere by a map which sends the axis along the pushed
diameter and the coupon to the square on it, gives the inner ribbons and square of the loop of its
side.  The two columns of the side outside the shell give the outer ones.

## Main results

* `DefectTQFT.FRS.SphereSketch.map_arcInBall_reading`: the inner ribbons and square.
* `DefectTQFT.FRS.SphereSketch.map_part_outer_fst`: the outer ribbons.
* `DefectTQFT.FRS.SphereSketch.map_part_outer_snd`: the outer square.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR BordismB Set Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open DefectTQFT.ArcBall (arcInBall ballPoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

section Points

variable {C : Type u} [Category.{v} C]

/-- A figure of the drawing in the three-sphere. -/
theorem image_drawing_fst (F : Figure C) :
    (Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) F).1 = liftDrawing '' F.1 :=
  image_congr fun _ _ => sigma_tangent_ext rfl
    (Prod.ext (readVec_eq _ _) (Prod.ext (readVec_eq _ _) rfl))

/-- The points of a figure in the three-sphere. -/
theorem points_image (ψ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier) (F : Figure C) :
    Sigma.fst '' (Figure.image (𝓡∂ (2 + 1)) ψ F).1 ∪
        ⋃ w ∈ (Figure.image (𝓡∂ (2 + 1)) ψ F).2, range w.1 =
      ψ '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) := by
  rw [image_union ψ, image_iUnion₂]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · rw [image_image]
    exact (image_image Sigma.fst _ F.1).trans rfl
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨w, ⟨w₀, hw₀, -, hs⟩, hp⟩
      refine ⟨w₀, hw₀, ?_⟩
      rw [← range_comp, ← hs.range_eq]
      exact hp
    · rintro ⟨w₀, hw₀, hp⟩
      exact ⟨(ψ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, (range_comp ψ _).ge hp⟩

/-- The points of a ribbon along a curve. -/
theorem fst_image_curveFigureOn (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    Prod.fst '' (curveFigureOn I γ ν σ X).1 = γ '' I := by
  ext p
  constructor
  · rintro ⟨_, ⟨s, hs, _, _, _, _, _, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The points over one value of a map which is constant on each square. -/
theorem points_inter {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {a : X → Bool} (F : BordismFigure C X)
    (h : ∀ w ∈ F.2, ∀ q q', a (w.1 q) = a (w.1 q')) (b : Bool) :
    (Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) ∩ a ⁻¹' {b} =
      Sigma.fst '' (F.part (a ⁻¹' {b})).1 ∪ ⋃ w ∈ (F.part (a ⁻¹' {b})).2, range w.1 := by
  rw [union_inter_distrib_right]
  refine congrArg₂ (· ∪ ·) (image_inter_preimage _ _ _).symm ?_
  ext p
  simp only [mem_inter_iff, mem_iUnion, BordismFigure.part, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w, hw, q, rfl⟩, hp⟩
    exact ⟨w, ⟨hw, fun q' => (h w hw q' q).trans hp⟩, q, rfl⟩
  · rintro ⟨w, ⟨hw, hb⟩, q, rfl⟩
    exact ⟨⟨w, hw, q, rfl⟩, hb q⟩

end Points

/-! ### The columns outside -/

theorem outerSide_outerPt {p : ℝ × ℝ × ℝ} (above : Bool) (hp : 1 ≤ side above * p.1) :
    outerSide (outerPt p) = above := by
  have habs : 1 ≤ |p.1| := by
    refine hp.trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul]
    cases above <;> simp [side]
  have hn : ‖Skein.ofCoords3 (drawingSpace p) - shellCentre‖ = heightRadius p.1 := by
    rw [drawingSpace_eq, Skein.ofCoords3_coords3, norm_cylinderSpace]
  rw [outerSide_eq_iff, reading_outerPt habs]
  cases above <;>
    simp only [outerRegion, side, if_true, Bool.false_eq_true, if_false, mem_compl_iff,
      mem_nearShells_iff, hn, mem_Iio, mem_Iic, heightRadius] at hp ⊢
  · exact Real.exp_le_one_iff.2 (by linarith)
  · exact not_lt.2 (Real.exp_le_exp.2 (by linarith))

theorem one_le_side_outerCurve (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ side above * (outerCurve b above s).1 := by
  have hg : segment b (outerLevel b above s) ≤ 0 :=
    segment_le_iff.2 (by linarith [(outerLevel_mem b above hs).2])
  refine (one_le_level hg).1.trans_eq ?_
  show level true _ = side above * level above _
  cases above <;> simp [level, side]

theorem one_le_side_capSquare (above : Bool) (q : ℝ × ℝ) :
    1 ≤ side above * (capSquare above q).1 := by
  cases above <;> norm_num [capSquare, side]

theorem outerSide_outerStrand (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    outerSide (outerStrand n s) = (columnOf n).2 :=
  outerSide_outerPt _ (one_le_side_outerCurve _ _ hs)

theorem outerSide_outerPlaque (m : Fin 2) (q : ℝ × ℝ) :
    outerSide (outerPlaque m q) = capOf m :=
  outerSide_outerPt _ (one_le_side_capSquare _ q)

section Outer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l r : Bool → C} (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)
  {G : CobordismGraph (S := doubleSurface l r)
    (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A decorated point of a column read in the three-sphere. -/
theorem outsidePush_strand (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (α β g : ℝ) (X : C) :
    outsidePush (C := C) ⟨outerStrand n s,
        α • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))),
        β • (outerStrandFraming n s : EuclideanSpace ℝ (Fin (2 + 1))) + g •
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ) :
            EuclideanSpace ℝ (Fin (2 + 1))), X⟩ =
      liftDrawing (outerCurve (columnOf n).1 (columnOf n).2 s,
        α • deriv (outerCurve (columnOf n).1 (columnOf n).2) s,
        β • outerFrame (columnOf n).1 (columnOf n).2 s +
          g • deriv (outerCurve (columnOf n).1 (columnOf n).2) s, X) := by
  have habs := (one_le_abs_outerCurve (columnOf n).1 (columnOf n).2 hs).1
  have hv : readingVector (outerStrand n s)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ)) =
      readVec (outerCurve (columnOf n).1 (columnOf n).2 s)
        (deriv (outerCurve (columnOf n).1 (columnOf n).2) s) := by
    rw [velocity_outerStrand n hs]
    exact readingVector_outerVec habs _
  have hf : readingVector (outerStrand n s) (outerStrandFraming n s) =
      readVec (outerCurve (columnOf n).1 (columnOf n).2 s)
        (outerFrame (columnOf n).1 (columnOf n).2 s) := readingVector_outerVec habs _
  refine sigma_tangent_ext (reading_outerPt habs) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact (readingVector_smul _ _ _).trans ((congrArg _ hv).trans (readVec_smul _ _ _).symm)
  · refine (readingVector_add _ _ _).trans ((congrArg₂ (· + ·)
      ((readingVector_smul _ _ _).trans (congrArg _ hf))
      ((readingVector_smul _ _ _).trans (congrArg _ hv))).trans ?_)
    exact ((readVec_add _ _ _).trans
      (congrArg₂ (· + ·) (readVec_smul _ _ _) (readVec_smul _ _ _))).symm

theorem outerNetColouring_ribbon (n : Fin 4) :
    (outerNetColouring a c).ribbon n =
      (if (columnOf n).2 then l else r) (columnOf n).1 := by
  fin_cases n <;> rfl

/-- **The ribbons of a side outside.** -/
theorem map_part_outer_fst (hG : G.figure = (outerBands a c).figure) (above : Bool) :
    ((G.figure.part (outerSide ⁻¹' {above})).map shellReading).1 =
      liftDrawing '' ⋃ b, (curveFigureOn (Ico 0 1) (outerCurve b above) (outerFrame b above)
        (outward true) ((if above then l else r) b)).1 := by
  rw [hG]
  show outsidePush '' {z ∈ (outerBands a c).figure.1 | z.1 ∈ outerSide ⁻¹' {above}} = _
  ext z
  constructor
  · rintro ⟨_, ⟨⟨n, s, hs, α, hα, β, hβ, g, hint, rfl⟩, hside⟩, rfl⟩
    change Fin 4 at n
    obtain rfl : (columnOf n).2 = above := (outerSide_outerStrand n hs).symm.trans hside
    refine ⟨_, mem_iUnion.2 ⟨(columnOf n).1, s,
      ⟨hs.1, (outerStrand_interior_iff n hs).1 hint⟩, α, hα, β, hβ, g, rfl⟩, ?_⟩
    rw [← outerNetColouring_ribbon a c n]
    exact (outsidePush_strand n hs (α * outward true) β g _).symm
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨b, s, hs, α, hα, β, hβ, g, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨n, hn⟩ := exists_columnOf b above
    obtain ⟨rfl, rfl⟩ : b = (columnOf n).1 ∧ above = (columnOf n).2 := by simp [hn]
    have hs' := Ico_subset_Icc_self hs
    refine ⟨_, ⟨⟨n, s, hs', α, hα, β, hβ, g, (outerStrand_interior_iff n hs').2 hs.2, rfl⟩,
      outerSide_outerStrand n hs'⟩, ?_⟩
    rw [← outerNetColouring_ribbon a c n]
    exact outsidePush_strand n hs' (α * outward true) β g _

/-- **The square of a side outside.** -/
theorem map_part_outer_snd (hG : G.figure = (outerBands a c).figure) (above : Bool) :
    ((G.figure.part (outerSide ⁻¹' {above})).map shellReading).2 =
      {w | ∃ m : Fin 2, capOf m = above ∧ w.2 = Arrow.mk ((outerNetColouring a c).coupon m) ∧
        IsSameCoupon ((near ∘ drawingSpace) ∘ unitSquare.domRestrict (capSquare above)) w.1} := by
  have hsq : ∀ m : Fin 2, shellReading ∘ unitSquare.domRestrict (outerPlaque m) =
      (near ∘ drawingSpace) ∘ unitSquare.domRestrict (capSquare (capOf m)) :=
    fun m => funext fun q => reading_outerPt (one_lt_capSquare _ _).le
  rw [hG]
  ext ⟨w, arr⟩
  constructor
  · rintro ⟨⟨u, _⟩, ⟨⟨m, rfl, hu⟩, hside⟩, he⟩
    change Fin 2 at m
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    obtain ⟨ρ, hρ, hb⟩ := hu
    obtain rfl : capOf m = above := by
      rw [← outerSide_outerPlaque m (ρ (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩) :
        ℝ × ℝ)]
      have h := hside ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      rw [mem_preimage, mem_singleton_iff, hρ] at h
      exact h
    exact ⟨m, rfl, rfl, hsq m ▸ IsSameCoupon.comp_left ⟨ρ, hρ, hb⟩ shellReading⟩
  · rintro ⟨m, rfl, rfl, hw⟩
    rw [← hsq m] at hw
    obtain ⟨ρ, hρ, hb⟩ := hw
    exact ⟨(fun q => outerPlaque m (ρ q : ℝ × ℝ), _),
      ⟨⟨m, rfl, ρ, fun _ => rfl, hb⟩, fun q => outerSide_outerPlaque m _⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem capOf_injective : Function.Injective capOf := by
  decide

end Outer

/-! ### The arc of a ball -/

section Inner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CGP.UnitBall.Model) (col : Bool → C) (e : col true ⟶ (col false)ᘁ) {above : Bool}
  {g : ℝ → ℝ} {δ : ℝ} {K : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}

/-- The vectors of a map of the ball into the three-sphere. -/
def axisVec (K : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier) (p v : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) K p v

variable (hK : ∀ z ∈ Icc (-1 : ℝ) 1,
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) K (0, 0, z) ∧
    K (0, 0, z) = near (drawingSpace (innerPoint above (g z))) ∧
    axisVec K (0, 0, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      readVec (innerPoint above (g z)) (deriv g z • deriv (innerPoint above) (g z)) ∧
    ∃ a : ℝ, 0 < a ∧ axisVec K (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
      readVec (innerPoint above (g z)) (a • innerFrame above))

include hK in
theorem axisVec_eq {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) {a : ℝ}
    (ha : axisVec K (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
      readVec (innerPoint above (g z)) (a • innerFrame above)) (d t : ℝ) :
    axisVec K (0, 0, z) ((0 : ℝ), d, t) = readVec (innerPoint above (g z))
      ((d * a) • innerFrame above + (t * deriv g z) • deriv (innerPoint above) (g z)) := by
  have e : ((0 : ℝ), d, t) = d • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [e, readVec_add, readVec_smul, mul_smul t, readVec_smul, ← (hK z hz).2.2.1,
    show (d * a) • readVec (innerPoint above (g z)) (innerFrame above) =
      d • readVec (innerPoint above (g z)) (a • innerFrame above) by
        rw [readVec_smul, smul_smul], ← ha]
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

theorem mem_roundBall_axis {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ((0 : ℝ), (0 : ℝ), z) ∈ roundBall := by
  show (0 : ℝ) ^ 2 + 0 ^ 2 + z ^ 2 ≤ 1
  nlinarith [hz.1, hz.2]

theorem exists_ballPoint_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ roundBall) : ∃ w, ballPoint M w = p := by
  obtain ⟨w, hw⟩ := (ArcBall.range_arcPoint M).ge
    (show ((0 : Fin 1), p) ∈ univ ×ˢ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} from
      ⟨trivial, hp⟩)
  exact ⟨w, congrArg Prod.snd hw⟩

theorem surjective_mfderiv_ballPoint (w : M.W.carrier) :
    Surjective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) w) := by
  obtain ⟨L, hL, -⟩ := ArcBall.preserves_ballPoint M w
  exact fun v => ⟨L.symm v, (hL _).symm.trans (L.apply_symm_apply v)⟩

include hK in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colour, direction and framing of a point of the arc, in the drawing. -/
theorem liftArc_eq {w : M.W.carrier} {τ ν : TangentSpace (𝓡∂ (2 + 1)) w} {z d t x a : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hw : ballPoint M w = (0, 0, z))
    (ha : axisVec K (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
      readVec (innerPoint above (g z)) (a • innerFrame above))
    (hτ : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) w τ = ((0 : ℝ), (0 : ℝ), t))
    (hν : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) w ν = ((0 : ℝ), d, x)) (X : C) :
    (⟨K (ballPoint M w), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (K ∘ ballPoint M) w τ,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (K ∘ ballPoint M) w ν, X⟩ :
      Σ p : (BordismB.sphere 2).carrier,
        TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × C) =
      liftDrawing (innerPoint above (g z), (t * deriv g z) • deriv (innerPoint above) (g z),
        (d * a) • innerFrame above + (x * deriv g z) • deriv (innerPoint above) (g z), X) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) K (ballPoint M w) := hw ▸ (hK z hz).1
  have hb := (ArcBall.contMDiff_ballPoint M).mdifferentiable (by simp) w
  have hc : ∀ v, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (K ∘ ballPoint M) w v :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      axisVec K (0, 0, z) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) w v) := fun v =>
    (mfderiv_comp_apply w hd hb v).trans (congrArg (fun p => axisVec K p _) hw)
  refine sigma_tangent_ext ((congrArg K hw).trans (hK z hz).2.1) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · refine (hc τ).trans ((congrArg _ hτ).trans ((axisVec_eq hK hz ha 0 t).trans ?_))
    show readVec _ _ = readVec _ _
    rw [zero_mul, zero_smul, zero_add]
  · exact (hc ν).trans ((congrArg _ hν).trans (axisVec_eq hK hz ha d x))

include hK in
/-- **The ribbons of the arc.** -/
theorem map_arcInBall_reading (hg : Continuous g) (hg' : ∀ z, 0 < deriv g z)
    (h0 : g (-1) = -1 ∧ g (-(1 / 4)) = 49 / 100) (h1 : g (1 / 4) = 51 / 100 ∧ g 1 = 1) :
    ((arcInBall M ![col true, col false] e).figure.map (K ∘ ballPoint M)).1 =
      liftDrawing '' ((curveFigureOn (Ico (51 / 100) 1) (innerPoint above)
          (fun _ => innerFrame above) (-1) (col true)).1 ∪
        (curveFigureOn (Ioc (-1) (49 / 100)) (innerPoint above) (fun _ => innerFrame above) 1
          (col false)).1) := by
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  simp only [BordismFigure.map, ArcBall.ribbon_figure M col e]
  ext z
  constructor
  · rintro ⟨⟨w, τ, ν, X⟩, ⟨_, b, ρ, hρ, α, hα, d, hd, x, hpos, hX, hτ, hν⟩, rfl⟩
    dsimp only at hpos hX hτ hν ⊢
    subst hX
    have hw : ballPoint M w = (0, 0, DefectTQFT.FRS.side b * ρ) := congrArg Prod.snd hpos
    have hz : DefectTQFT.FRS.side b * ρ ∈ Icc (-1 : ℝ) 1 := by
      cases b <;> constructor <;> simp [DefectTQFT.FRS.side] <;> linarith [hρ.1, hρ.2]
    obtain ⟨c, hc, hca⟩ := (hK _ hz).2.2.2
    have key := liftArc_eq M hK hz hw hca hτ hν (col b)
    refine ⟨_, ?_, key.symm⟩
    cases b <;> simp only [DefectTQFT.FRS.side, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, one_mul, mul_one, mul_neg, neg_neg]
    · refine Or.inr ⟨g (-ρ), ⟨h0.1.symm.trans_lt (hmono (by linarith [hρ.2])),
        (hmono.monotone (by linarith [hρ.1])).trans_eq h0.2⟩, α * deriv g (-ρ),
        mul_pos hα (hg' _), d * c, mul_pos hd hc, x * deriv g (-ρ), ?_⟩
      rw [mul_one]
    · refine Or.inl ⟨g ρ, ⟨h1.1.symm.trans_le (hmono.monotone hρ.1),
        (hmono hρ.2).trans_eq h1.2⟩, α * deriv g ρ,
        mul_pos hα (hg' _), d * c, mul_pos hd hc, x * deriv g ρ, ?_⟩
      rw [mul_neg_one, neg_mul]
  · rintro ⟨p, hp, rfl⟩
    -- a point of the axis with the given height
    obtain ⟨b, ρ, hρ, s, hs, α, hα, β, hβ, t, rfl⟩ : ∃ b, ∃ ρ ∈ Ico (1 / 4 : ℝ) 1, ∃ s,
        g (DefectTQFT.FRS.side b * ρ) = s ∧ ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ t : ℝ,
        p = (innerPoint above s, (α * -DefectTQFT.FRS.side b) • deriv (innerPoint above) s,
            β • innerFrame above + t • deriv (innerPoint above) s, col b) := by
      rcases hp with ⟨s, hs, α, hα, β, hβ, t, rfl⟩ | ⟨s, hs, α, hα, β, hβ, t, rfl⟩
      · obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1)
          hg.continuousOn ⟨h1.1.trans_le hs.1, hs.2.le.trans_eq h1.2.symm⟩
        refine ⟨true, ρ, ⟨hρ.1, lt_of_le_of_ne hρ.2 fun h => hs.2.ne ?_⟩, g ρ, ?_, α, hα, β, hβ,
          t, ?_⟩
        · rw [h, h1.2]
        all_goals simp [DefectTQFT.FRS.side]
      · obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -(1 / 4))
          hg.continuousOn ⟨h0.1.trans_le hs.1.le, hs.2.trans_eq h0.2.symm⟩
        refine ⟨false, -ρ, ⟨by linarith [hρ.2], lt_of_le_of_ne (by linarith [hρ.1]) fun h =>
          hs.1.ne ?_⟩, g ρ, ?_, α, hα, β, hβ, t, ?_⟩
        · rw [show ρ = -1 by linarith, h0.1]
        all_goals simp [DefectTQFT.FRS.side]
    subst hs
    set z := DefectTQFT.FRS.side b * ρ with hzdef
    have hz : z ∈ Icc (-1 : ℝ) 1 := by
      cases b <;> constructor <;> simp [hzdef, DefectTQFT.FRS.side] <;> linarith [hρ.1, hρ.2]
    obtain ⟨c, hc, hca⟩ := (hK _ hz).2.2.2
    obtain ⟨w, hw⟩ := exists_ballPoint_eq M (mem_roundBall_axis hz)
    have hg0 := hg' z
    obtain ⟨τ, hτ⟩ := surjective_mfderiv_ballPoint M w
      ((0 : ℝ), (0 : ℝ), -(α / deriv g z * DefectTQFT.FRS.side b))
    obtain ⟨ν, hν⟩ := surjective_mfderiv_ballPoint M w ((0 : ℝ), β / c, t / deriv g z)
    refine ⟨⟨w, τ, ν, col b⟩, ⟨0, b, ρ, hρ, α / deriv g z, div_pos hα hg0, β / c,
      div_pos hβ hc, t / deriv g z, Prod.ext rfl hw, rfl, hτ, hν⟩, ?_⟩
    refine (liftArc_eq M hK hz hw hca hτ hν (col b)).trans ?_
    rw [div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hg0.ne',
      show -(α / deriv g z * DefectTQFT.FRS.side b) * deriv g z =
        α * -DefectTQFT.FRS.side b by field_simp]

omit K in
/-- **The square of the arc.** -/
theorem map_arcInBall_reading_snd {K : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}
    (hsq : ∀ q ∈ unitSquare, K (1 / 16 * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) =
      near (drawingSpace (innerSquare above δ q))) :
    ((arcInBall M ![col true, col false] e).figure.map (K ∘ ballPoint M)).2 =
      {w | w.2 = Arrow.mk e ∧
        IsSameCoupon ((near ∘ drawingSpace) ∘ unitSquare.domRestrict (innerSquare above δ))
          w.1} := by
  simp only [BordismFigure.map, ArcBall.coupon_figure M ![col true, col false] e]
  ext ⟨w, A⟩
  constructor
  · rintro ⟨⟨u, _⟩, ⟨_, rfl, ρ, hρ, hb⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    exact ⟨rfl, ρ, fun q => (congrArg (fun p => K p.2) (hρ q)).trans (hsq _ (ρ q).2), hb⟩
  · rintro ⟨hA, ρ, hρ, hb⟩
    refine ⟨(fun q => ArcBall.ballChart M (ArcBall.square (ρ q : ℝ × ℝ)), Arrow.mk e),
      ⟨0, rfl, ρ, fun q => Prod.ext rfl (ArcBall.ballPoint_square M (ρ q).2), hb⟩,
      Prod.ext (funext fun q => ?_) hA.symm⟩
    exact (congrArg K (ArcBall.ballPoint_square M (ρ q).2)).trans
      ((hsq _ (ρ q).2).trans (hρ q).symm)

end Inner

end DefectTQFT.FRS.SphereSketch

end
