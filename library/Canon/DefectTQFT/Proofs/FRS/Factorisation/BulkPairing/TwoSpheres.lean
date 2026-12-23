/-
The graph outside the shell against two balls with one arc each.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Unique
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.BallReading
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideDrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideEnds
import Canon.DefectTQFT.Proofs.FRS.SphereParts
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The outside of the shell on two balls

Two balls with one arc each and the graph outside the shell close to two three-spheres, each with
the loop of one side.  So the number of the graph outside on the vector of the balls is the product
of the values of the two loops times the square of the number of the three-sphere.

## Main results

* `DefectTQFT.FRS.SphereSketch.outer_fillingVector_isArcBalls`: the product.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB TensorCat Set
  Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open DGGPR.Spanning (column)
open DefectTQFT.ArcBall (arcInBall ballPoint)
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v

namespace DefectTQFT.FRS.SphereSketch

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
theorem sidePair_image_eq {l r : Bool → C} (M : CGP.UnitBall.Model) (above : Bool) (δ : ℝ)
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false) (col : Bool → C)
    (hcol : col = if above then l else r) (a' : 𝟙_ C ⟶ col true ⊗ col false)
    (e : col true ⟶ (col false)ᘁ)
    (hcap : ∀ m, capOf m = above → Arrow.mk ((outerNetColouring a c).coupon m) = Arrow.mk a')
    (G : CobordismGraph (S := doubleSurface l r)
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell)
    (hG : G.figure = (outerBands a c).figure) {K : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}
    {g : ℝ → ℝ}
    (hK : ∀ z ∈ Icc (-1 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) K (0, 0, z) ∧
      K (0, 0, z) = near (drawingSpace (innerPoint above (g z))) ∧
      axisVec K (0, 0, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
        readVec (innerPoint above (g z)) (deriv g z • deriv (innerPoint above) (g z)) ∧
      ∃ t : ℝ, 0 < t ∧ axisVec K (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
        readVec (innerPoint above (g z)) (t • innerFrame above))
    (hg : Continuous g) (hg' : ∀ z, 0 < deriv g z)
    (h0 : g (-1) = -1 ∧ g (-(1 / 4)) = 49 / 100) (h1 : g (1 / 4) = 51 / 100 ∧ g 1 = 1)
    (hsq : ∀ q ∈ unitSquare, K (1 / 16 * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) =
      near (drawingSpace (innerSquare above δ q))) :
    (arcInBall M ![col true, col false] e).figure.map (K ∘ ballPoint M) ⊔
        (G.figure.part (outerSide ⁻¹' {above})).map shellReading =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) (sideFigure above δ col a' e) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sup, map_arcInBall_reading M col e hK hg hg' h0 h1,
      map_part_outer_fst a c hG above, ← hcol, image_drawing_fst]
    exact (image_union liftDrawing _ _).symm
  · rw [Prod.snd_sup, map_arcInBall_reading_snd M col e hsq, map_part_outer_snd a c hG above]
    ext w
    simp only [sup_eq_union, mem_union, mem_ofPred_eq, Figure.image, sideFigure, mem_insert_iff,
      mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | ⟨m, hm, ha, hw⟩)
      exacts [Or.inr h, Or.inl ⟨ha.trans (hcap m hm), hw⟩]
    · rintro (⟨ha, hw⟩ | h)
      · obtain ⟨m, hm⟩ : ∃ m, capOf m = above := by
          cases above
          exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
        exact Or.inr ⟨m, hm, ha.trans (hcap m hm).symm, hw⟩
      · exact Or.inl h

/-- The graph outside on the two balls with radial collars. -/
theorem outer_fillingVector_sideBalls (hθ : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D) {l r : Bool → C}
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)
    (e : l true ⟶ (l false)ᘁ) (e' : r true ⟶ (r false)ᘁ) (M : CGP.UnitBall.Model)
    (G : CobordismGraph (S := doubleSurface l r)
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell)
    (hG : G.figure = (outerBands a c).figure) :
    Z.unit.inv.hom ((Z.map ⟨outerShell, G, 0⟩).hom
        (fillingVector Z.map Z.unit (sideBalls M e e'))) =
      endScalar k (a ≫ (e ▷ (l false)) ≫ (ε_ (l false) ((l false)ᘁ : C))) *
      endScalar k (c ≫ (e' ▷ (r false)) ≫ (ε_ (r false) ((r false)ᘁ : C))) *
      closedValue Z.map Z.unit (DecoratedCobordism.plain
        (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) ^ 2 := by
  obtain ⟨J, g, N, δ, hδ, ⟨-, hNball⟩, ⟨hgd, hg', hgfix, hgneg, hgpos⟩, hJ, ⟨hJtrue, hJfalse⟩,
    hcollar, haxis, hJsq⟩ := exists_ballReading
  obtain ⟨Φ, hΦo, hΦout, hΦsq, hΦaxis⟩ :=
    ArcBall.exists_resizing (δ := 1 / 16) (δ' := δ) ⟨by norm_num, by norm_num⟩ hδ
  have hΦsph : ∀ p, 1 ≤ sqLength p → Φ p = p := hΦout
  have hball := ArcBall.image_roundBall hΦout
  have hΦN : ∀ p ∈ roundBall, Φ p ∈ N := fun p hp => hNball (hball.le (mem_image_of_mem Φ hp))
  set K : Bool → ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier := fun b => J b ∘ Φ with hKdef
  have hKloc : ∀ b, ∀ p ∈ roundBall,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (K b) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (BordismB.sphere 2).orientation (K b) p := fun b p hp =>
    ⟨(Φ.isLocalDiffeomorph p).comp _ _ ((hJ b).2.1 _ (hΦN p hp)),
      ((hJ b).2.2 _ (hΦN p hp)).comp (hΦo p)
        (((hJ b).2.1 _ (hΦN p hp)).mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) p)⟩
  -- the axis and the square
  have hKaxis : ∀ b, ∀ z ∈ Icc (-1 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (K b) (0, 0, z) ∧
      K b (0, 0, z) = near (drawingSpace (innerPoint b (g z))) ∧
      axisVec (K b) (0, 0, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
        readVec (innerPoint b (g z)) (deriv g z • deriv (innerPoint b) (g z)) ∧
      ∃ t : ℝ, 0 < t ∧ axisVec (K b) (0, 0, z) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
        readVec (innerPoint b (g z)) (t • innerFrame b) := fun b z hz => by
    have hp := mem_roundBall_axis hz
    have hΦz : Φ (0, 0, z) = (0, 0, z) := (hΦaxis z 0).1
    have hvec : ∀ v : ℝ × ℝ, axisVec (K b) (0, 0, z) ((0 : ℝ), v) =
        axisVec (J b) (0, 0, z) ((0 : ℝ), v) := fun v => by
      refine (mfderiv_comp_apply ((0 : ℝ), (0 : ℝ), z)
        (((hJ b).2.1 _ (hΦN _ hp)).mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) _) _).trans ?_
      exact congrArg₂ (axisVec (J b)) hΦz (hΦaxis z v).2
    obtain ⟨h1, h2, t, ht, h3⟩ := haxis b z hz
    exact ⟨(hKloc b _ hp).1.mdifferentiableAt (by simp), (congrArg (J b) hΦz).trans h1,
      (hvec (0, 1)).trans h2, t, ht, (hvec (1, 0)).trans h3⟩
  have hKsq : ∀ b, ∀ q ∈ unitSquare, K b (1 / 16 * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) =
      near (drawingSpace (innerSquare b δ q)) := fun b q hq =>
    (congrArg (J b) (hΦsq ⟨q, hq⟩)).trans (hJsq b q hq)
  -- the balls in the three-sphere
  set k₁ : M.W.carrier ⊕ M.W.carrier → (BordismB.sphere 2).carrier :=
    fun x => K (ballSide M x) (ballSpace M x) with hk₁def
  have hev : ∀ x, k₁ =ᶠ[𝓝 x] K (ballSide M x) ∘ ballSpace M := fun x =>
    Filter.eventually_of_mem (((isOpen_discrete {ballSide M x}).preimage
      (continuous_ballSide M)).mem_nhds rfl) fun y hy => congrArg (fun b => K b (ballSpace M y)) hy
  have hk₁d : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ x := fun x =>
    (((hKloc _ _ (ballSpace_mem M x)).1.mdifferentiableAt (by simp)).comp x
      ((contMDiff_ballSpace M).mdifferentiable (by simp) x)).congr_of_eventuallyEq (hev x)
  have hJend : ∀ b (p : S2),
      K b (spherePos p) = near (Knot.coords3 (sideCollar b (p, 0))) := fun b p => by
    refine (congrArg (J b) (hΦsph _ (sqLength_spherePos p).ge)).trans ?_
    simpa using hcollar b p 0 (by norm_num)
  have hk : ∀ y, k₁ ((sideBalls M e e').toBordismB.outEnd y) =
      shellReading (outerShell.inEnd y) := fun y => by
    obtain ⟨b, p, rfl⟩ := exists_sideIncl_eq y
    exact (congrArg₂ K ((ballSide_outEnd M e e' _).trans (isLeft_sideIncl b p))
      ((ballSpace_outEnd M e e' _).trans (congrArg spherePos (elim_sideIncl b p)))).trans
      ((hJend b p).trans ((shellReading_inEnd _).trans
        (congrArg (near ∘ Knot.coords3) (shellCollar_sideIncl b p 0))).symm)
  have ha : ∀ y, ballSide M ((sideBalls M e e').toBordismB.outEnd y) = 
      outerSide (outerShell.inEnd y) := fun y =>
    (ballSide_outEnd M e e' y).trans (outerSide_inEnd y).symm
  have hk₁ : ∀ w, w ∉ (sideBalls M e e').toBordismB.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₁ w ∧
        (sideBalls M e e').toBordismB.orientation.PreservesAt (BordismB.sphere 2).orientation
          k₁ w :=
      fun w hw => by
    obtain ⟨hl, ho⟩ := hKloc (ballSide M w) _ (ballSpace_mem M w)
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_ballSpace M (sqLength_ballSpace_lt M e e' hw)).comp _ _ hl)
      (hev w).symm,
      (ho.comp (preserves_ballSpace M e e' w) (hl.mdifferentiableAt (by simp))
        ((contMDiff_ballSpace M).mdifferentiable (by simp) w)).congr_of_eventuallyEq (hev w).symm⟩
  have hglue := SpaceDomain.isGluing (S := twoSpheres) shell isOrientationReversing_shellCollar
    zero_mem_shellSet zero_notMem_range_shellCollar
  have hk₂ : ∀ w, w ∉ outerShell.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ shellReading w ∧
        outerShell.orientation.PreservesAt (BordismB.sphere 2).orientation shellReading w :=
    fun w hw => ⟨hglue.isLocalDiffeomorphAt_right w hw, hglue.preservesAt_right w hw⟩
  have hkb : ∀ y : twoSpheres.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (bicollar (sideBalls M e e').toBordismB outerShell k₁ shellReading) (0, y) := fun y => by
    obtain ⟨b, p, rfl⟩ := exists_sideIncl_eq y
    set f : ℝ × S2 → (BordismB.sphere 2).carrier :=
      fun q => bicollar (sideBalls M e e').toBordismB outerShell k₁ shellReading
        (q.1, doublePt b q.2)
    set coll : ℝ × S2 → (BordismB.sphere 2).carrier :=
      fun q => near (Knot.coords3 (sideCollar b (q.2, -q.1)))
    set rad : ℝ × S2 → ℝ × ℝ × ℝ := fun q => (1 + q.1) • spherePos q.2
    have hnear : ∀ᶠ q : ℝ × S2 in 𝓝 (0, p), |q.1| < 1 / 1000 :=
      (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by norm_num)
    have hJrad : ∀ q : ℝ × S2, |q.1| < 1 / 1000 → J b (rad q) = coll q := fun q hq => by
      have h := hcollar b q.2 (-q.1) (by rw [abs_neg]; exact hq.le)
      rwa [sub_neg_eq_add] at h
    have hcoll : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ coll (0, p) :=
      (((((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S2 ∞).trans
        ((Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr
          (ContinuousLinearEquiv.neg ℝ).toDiffeomorph)).isLocalDiffeomorph (0, p)).comp _ _
        (isLocalDiffeomorph_sideCollar b _)).comp _ _
        ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3
          Skein.ofCoords3_coords3 Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)).comp
        _ _ (isLocalDiffeomorph_near _)
    have hp0 : rad (0, p) = spherePos p := by simp [rad]
    have hsp : spherePos p ∈ roundBall := (sqLength_spherePos p).le
    have hrad : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ rad (0, p) := by
      exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (show IsLocalDiffeomorphAt _ _ _ (J b) (rad (0, p)) from
          hp0.symm ▸ (hJ b).2.1 _ (hNball hsp))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hcoll
          (hnear.mono fun q hq => (hJrad q hq).symm))
        ((continuous_const.add continuous_fst).smul
          (contMDiff_spherePos.continuous.comp continuous_snd)).continuousAt
    have hf : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ f (0, p) := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hrad.comp _ _ (g := K b) (hp0.symm ▸ (hKloc b _ hsp).1))
        (hnear.mono fun ⟨s, p'⟩ hs => ?_)
      show K b (rad (s, p')) = f (s, p')
      have hs' := abs_lt.1 (show |s| < 1 / 1000 from hs)
      simp only [f, bicollar]
      split_ifs with h
      · have hu : (Manifold.halfLineMk (-s)).1 0 = -s :=
          Manifold.halfLineCoord_mk_of_nonneg (by linarith)
        refine (congrArg₂ K ((ballSide_outCollar M e e' _ _).trans (isLeft_sideIncl b p'))
          ((ballSpace_outCollar M e e' (by rw [hu]; linarith) _).trans ?_)).symm
        rw [hu, sub_neg_eq_add]
        exact congrArg (fun y => (1 + s) • spherePos y) (elim_sideIncl b p')
      · have hu : (Manifold.halfLineMk s).1 0 = s :=
          Manifold.halfLineCoord_mk_of_nonneg (le_of_not_ge h)
        refine Eq.trans ?_ ((shellReading_inCollar_eq _ _).trans
          ((congrArg (fun t => near (Knot.coords3 (shellCollar (doublePt b p', -t)))) hu).trans
            (congrArg (near ∘ Knot.coords3) (shellCollar_sideIncl b p' (-s))))).symm
        refine (congrArg (J b) (hΦsph _ ?_)).trans (hJrad (s, p') hs)
        show 1 ≤ sqLength ((1 + s) • spherePos p')
        have e1 : sqLength ((1 + s) • spherePos p') = (1 + s) ^ 2 * sqLength (spherePos p') := by
          simp only [sqLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [e1, sqLength_spherePos, mul_one]
        nlinarith [lt_of_not_ge h]
    cases b
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr hf
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl hf
  have hKball : ∀ b, K b '' roundBall = innerRegion b := fun b => by
    rw [hKdef, image_comp, hball]
    cases b
    · exact hJfalse
    · exact hJtrue
  have himg₁ : ∀ b, k₁ '' (ballSide M ⁻¹' {b}) = innerRegion b := fun b => by
    rw [← hKball b, ← image_ballSide M b, ← image_comp]
    exact image_congr fun x hx => congrArg (fun b => K b (ballSpace M x)) hx
  have hi₁ : ∀ b, InjOn k₁ (ballSide M ⁻¹' {b}) := fun b x hx x' hx' h => by
    have hx : ballSide M x = b := hx
    have hx' : ballSide M x' = b := hx'
    simp only [hk₁def, hx, hx'] at h
    exact injective_ballCoord M (hx.trans hx'.symm) (Φ.injective
      ((hJ b).1 (hΦN _ (ballSpace_mem M x)) (hΦN _ (ballSpace_mem M x')) h))
  have hi₂ : Injective shellReading := SpaceDomain.injective_outerReading
  have hcover : ∀ b, k₁ '' (ballSide M ⁻¹' {b}) ∪ shellReading '' (outerSide ⁻¹' {b}) = univ :=
    fun b => by rw [himg₁, image_outerSide, innerRegion_union_outerRegion]
  have hmeet : ∀ x w, ballSide M x = outerSide w → k₁ x = shellReading w →
      ∃ y, x = (sideBalls M e e').toBordismB.outEnd y ∧ w = outerShell.inEnd y := fun x w hs h => by
    obtain ⟨y, hy⟩ := exists_inEnd_eq ((himg₁ (ballSide M x)).le ⟨x, rfl, rfl⟩)
      (h ▸ (outerSide_eq_iff w _).1 hs.symm)
    have hw : w = outerShell.inEnd (doublePt (ballSide M x) y) := hi₂ (h.symm.trans hy.symm)
    refine ⟨_, hi₁ (ballSide M x) rfl ?_ ((hk _).trans hy).symm, hw⟩
    exact (ballSide_outEnd M e e' _).trans (isLeft_sideIncl _ _)
  -- the two loops
  have hg1 : g 1 = 1 := hgfix 1 (by norm_num)
  have hgm1 : g (-1) = -1 := hgfix (-1) (by norm_num)
  set pts := MarkedPoint.pt '' (doubleSurface l r).marks with hpts
  have hends : ∀ b, k₁ '' ((sideBalls M e e').toBordismB.outEnd '' pts ∩ ballSide M ⁻¹' {b}) =
      (near ∘ drawingSpace) '' sideMarks b := fun b => by
    rw [← image_ends_side l r b]
    ext p
    constructor <;> rintro ⟨_, ⟨⟨y, hy, rfl⟩, hs⟩, rfl⟩
    · exact ⟨_, ⟨mem_image_of_mem _ hy, (ha y).symm.trans hs⟩, (hk y).symm⟩
    · exact ⟨_, ⟨mem_image_of_mem _ hy, (ha y).trans hs⟩, hk y⟩
  let Pball : Bool → BordismFigure C (BordismB.sphere 2).carrier := fun b =>
    BordismFigure.map (X := (sideBalls M e e').toBordismB.carrier) k₁
      ((sideBalls M e e').graph.figure.part (ballSide M ⁻¹' {b}))
  have hsupp₁ : ∀ b, k₁ '' ((sideBalls M e e').graph.support ∩ ballSide M ⁻¹' {b}) =
      (Sigma.fst '' (Pball b).1 ∪
        ⋃ w ∈ (Pball b).2, range w.1) ∪
      (near ∘ drawingSpace) '' sideMarks b := fun b => by
    refine (image_support_inter (sideBalls M e e').graph
      (fun w hw => square_ballSide M e e' hw) k₁ b).trans (congrArg₂ (· ∪ ·) rfl ?_)
    refine Eq.trans ?_ (hends b)
    refine congrArg (fun P => k₁ '' (P ∩ ballSide M ⁻¹' {b})) ?_
    show _ '' (MarkedPoint.pt '' ∅) ∪ _ = _
    rw [image_empty, image_empty, empty_union]
    rfl
  have hsupp₂ : ∀ b, shellReading '' (G.support ∩ outerSide ⁻¹' {b}) =
      (Sigma.fst '' ((G.figure.part (outerSide ⁻¹' {b})).map shellReading).1 ∪
        ⋃ w ∈ ((G.figure.part (outerSide ⁻¹' {b})).map shellReading).2, range w.1) ∪
      (near ∘ drawingSpace) '' sideMarks b := fun b => by
    refine (image_support_inter G ?_ shellReading b).trans (congrArg₂ (· ∪ ·) rfl ?_)
    · intro w hw q q'
      rw [hG] at hw
      obtain ⟨m, -, ρ, hρ, -⟩ := hw
      rw [hρ, hρ]
      exact (outerSide_outerPlaque m _).trans (outerSide_outerPlaque m _).symm
    refine Eq.trans ?_ (image_ends_side l r b)
    refine congrArg (fun P => shellReading '' (P ∩ outerSide ⁻¹' {b})) ?_
    show _ ∪ _ '' (MarkedPoint.pt '' ∅) = _
    rw [image_empty, image_empty, union_empty]
    rfl
  have side : ∀ b : Bool, ∃ (X Y : Boundary C) (_hX : X.pts = ∅) (_hY : Y.pts = ∅)
      (hcX : X.IsCentred) (hcY : Y.IsCentred) (d : Diagram X Y) (eX : X.evalObj = Y.evalObj)
      (χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier) (U : Set (ℝ × ℝ × ℝ)),
      IsSpaceChart (BordismB.sphere 2).orientation χ U ∧ column ⊆ U ∧
      (∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
        ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, t)) ∧
      d.presentedVal hθ.1.2 hcX hcY =
        (if b then endScalar k (a ≫ (e ▷ (l false)) ≫ (ε_ (l false) ((l false)ᘁ : C)))
          else endScalar k (c ≫ (e' ▷ (r false)) ≫ (ε_ (r false) ((r false)ᘁ : C)))) •
            eqToHom eX ∧
      {z ∈ (Figure.image (𝓡∂ (2 + 1)) χ d.figure).1 | z.1 ∉
          (k₁ ∘ (sideBalls M e e').toBordismB.outEnd) '' pts} =
        {z ∈ (Pball b).1 ∪
          ((G.figure.part (outerSide ⁻¹' {b})).map shellReading).1 | z.1 ∉
            (k₁ ∘ (sideBalls M e e').toBordismB.outEnd) '' pts} ∧
      (Figure.image (𝓡∂ (2 + 1)) χ d.figure).2 =
        (Pball b).2 ∪
          ((G.figure.part (outerSide ⁻¹' {b})).map shellReading).2 ∧
      Sigma.fst '' (Figure.image (𝓡∂ (2 + 1)) χ d.figure).1 ∪
          ⋃ w ∈ (Figure.image (𝓡∂ (2 + 1)) χ d.figure).2, range w.1 =
        k₁ '' ((sideBalls M e e').graph.support ∩ ballSide M ⁻¹' {b}) ∪
          shellReading '' (G.support ∩ outerSide ⁻¹' {b}) := by
    have key : ∀ (b : Bool) (col : Bool → C) (_ : col = if b then l else r)
        (a' : 𝟙_ C ⟶ col true ⊗ col false) (f : col true ⟶ (col false)ᘁ)
        (_ : ∀ m, capOf m = b → Arrow.mk ((outerNetColouring a c).coupon m) = Arrow.mk a')
        (_ : (sideBalls M e e').graph.figure.part (ballSide M ⁻¹' {b}) =
          (arcInBall M ![col true, col false] f).figure.map (ballIncl M b)),
        Pball b ⊔
            (G.figure.part (outerSide ⁻¹' {b})).map shellReading =
          Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) (sideFigure b δ col a' f) := by
      intro b col hcol a' f hcap hpart
      refine (congrArg₂ (· ⊔ ·) ?_ rfl).trans (sidePair_image_eq M b δ a c col hcol a' f hcap G hG
        (hKaxis b) hgd.continuous hg' ⟨hgm1, hgneg⟩ ⟨hgpos, hg1⟩ (hKsq b))
      refine (congrArg (BordismFigure.map (X := (sideBalls M e e').toBordismB.carrier) k₁)
        hpart).trans
        ((BordismFigure.map_map_of_mem (ballIncl M b) k₁ _ (fun z _ => ?_)
          (fun z _ => hk₁d _)).trans (congrArg (fun j => BordismFigure.map j _) ?_))
      rotate_left
      · funext x
        show K (ballSide M (ballIncl M b x)) (ballSpace M (ballIncl M b x)) = K b (ballPoint M x)
        rw [ballSpace_ballIncl, (preimage_ballSide M b).ge (mem_range_self x)]
      · cases b
        · exact (ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _
        · exact (ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _
    intro b
    obtain ⟨col, a', f, hval, hU⟩ : ∃ (col : Bool → C) (a' : 𝟙_ C ⟶ col true ⊗ col false)
        (f : col true ⟶ (col false)ᘁ),
        endScalar k (a' ≫ (f ▷ (col false)) ≫ (ε_ (col false) ((col false)ᘁ : C))) =
          (if b then endScalar k (a ≫ (e ▷ (l false)) ≫ (ε_ (l false) ((l false)ᘁ : C)))
            else endScalar k (c ≫ (e' ▷ (r false)) ≫ (ε_ (r false) ((r false)ᘁ : C)))) ∧
        Pball b ⊔
            (G.figure.part (outerSide ⁻¹' {b})).map shellReading =
          Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) (sideFigure b δ col a' f) := by
      cases b
      · refine ⟨r, c, e', rfl, key false r rfl c e' ?_ (part_sideBalls M e e').2⟩
        intro m hm
        obtain rfl : m = 1 := capOf_injective hm
        rfl
      · refine ⟨l, a, e, rfl, key true l rfl a e ?_ (part_sideBalls M e e').1⟩
        intro m hm
        obtain rfl : m = 0 := capOf_injective hm
        rfl
    obtain ⟨X, Y, hX, hY, hcX, hcY, d, eX, χ, U, hχ, hcolU, hd, hs, hf₁, hf₂, hp⟩ :=
      exists_sideDrawing hθ col a' f b hδ
    refine ⟨X, Y, hX, hY, hcX, hcY, d, eX, χ, U, hχ, hcolU, hd, hval ▸ hs, ?_, ?_, ?_⟩
    · have hF : (near ∘ drawingSpace) '' sideMarks b ⊆
          (k₁ ∘ (sideBalls M e e').toBordismB.outEnd) '' pts := by
        refine (hends b).ge.trans ?_
        rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      rw [show (Pball b).1 ∪
        ((G.figure.part (outerSide ⁻¹' {b})).map shellReading).1 = _ from congrArg Prod.fst hU,
        ← hf₁]
      ext z
      exact ⟨fun h => ⟨⟨h.1, fun hz => h.2 (hF hz)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · exact hf₂.trans (congrArg Prod.snd hU).symm
    · rw [hsupp₁, hsupp₂, hp, ← points_sideFigure b δ col a' f, image_union, ← points_image,
        ← hU]
      simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
      ext p
      simp only [mem_union]
      tauto
  choose X Y hX hY hcX hcY d eX χ U hχ hcolU hd hs hfig₁ hfig₂ hpoints using side
  have hS : Subsingleton (singularCohomologyB ℝ (doubleSurface l r).surface.carrier ℝ 1) :=
    show Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) from inferInstance
  refine (Z.value_eq_mul_of_spheres hθ hD hS (sideBalls M e e') ⟨outerShell, G, 0⟩ rfl rfl
    (continuous_ballSide M) continuous_outerSide ha hk hk₁ hk₂ hkb hi₁
    (fun _ => hi₂.injOn) hcover hmeet hX hY hcX hcY d hd eX hs hχ hcolU hfig₁ hfig₂
    hpoints).trans ?_
  simp

/-- **The graph outside on two arc balls is the product of two loops over two spheres.** -/
theorem outer_fillingVector_isArcBalls (hθ : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D) {l r : Bool → C}
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)
    (e : l true ⟶ (l false)ᘁ) (e' : r true ⟶ (r false)ᘁ)
    {B : DecoratedCobordism DecoratedSurface.empty (doubleSurface l r)}
    (hB : let colour : Fin 2 → Bool → C := ![l, r]
      let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun
        | 0 => e
        | 1 => e'
      IsArcBalls (Sum.elim (fun q => ((0 : Fin 2), spacePoint q)) fun q => (1, spacePoint q))
        colour coupon B)
    (G : CobordismGraph (S := doubleSurface l r)
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell)
    (hG : G.figure = (outerBands a c).figure) :
    Z.unit.inv.hom ((Z.map ⟨outerShell, G, 0⟩).hom (fillingVector Z.map Z.unit B)) =
      endScalar k (a ≫ (e ▷ (l false)) ≫ (ε_ (l false) ((l false)ᘁ : C))) *
      endScalar k (c ≫ (e' ▷ (r false)) ≫ (ε_ (r false) ((r false)ᘁ : C))) *
      closedValue Z.map Z.unit (DecoratedCobordism.plain
        (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) ^ 2 := by
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  have hsph : ∀ s : S2 ⊕ S2,
      (Sum.elim (fun q => ((0 : Fin 2), spacePoint q)) (fun q => (1, spacePoint q)) s).2 ∈
        roundSphere := by
    rintro (q | q) <;> exact sqLength_spacePoint q
  have hM := isArcBalls_sideBalls M (l := l) (r := r) e e'
  rw [ArcBall.fillingVector_eq_of_isArcBalls Z hsph hB (B' := sideBalls M e e') ?_]
  · exact outer_fillingVector_sideBalls hθ hD Z a c e e' M G hG
  · convert hM using 1
    funext n
    fin_cases n <;> rfl

end Value

end DefectTQFT.FRS.SphereSketch

end
