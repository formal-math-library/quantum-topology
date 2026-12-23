/-
The network of the two-point sphere in the shell, read in the three-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Fitted
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Rules
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SphereFigures
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure

/-!
# The inside of the shell in the coordinates of the drawing

A graph in the shell which has the figures of the network is read in the three-sphere as the
bands of the closed drawing over the levels above the poles where the elevation is less than `1`
in absolute value, and the six squares in the middle slice.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sheetReading`: the sheet times the line in the three-sphere.
* `DefectTQFT.FRS.SphereSketch.innerReading`: the shell in the three-sphere.
* `DefectTQFT.FRS.SphereSketch.innerLevels`: the levels inside.

## Main results

* `DefectTQFT.FRS.SphereSketch.map_inner_fst`: the ribbons inside.
* `DefectTQFT.FRS.SphereSketch.map_inner_snd`: the squares inside.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open DefectTQFT.ArcBall (curveBand)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

/-- The sheet times the line in the three-sphere. -/
def sheetReading (q : Sheet × ℝ) : (BordismB.sphere 2).carrier :=
  near (Knot.coords3 (cylinderSpace (toSheet.symm q.1, q.2)))

theorem contMDiff_sheetReading :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ sheetReading :=
  isLocalDiffeomorph_near.contMDiff.comp ((Knot.coords3.contMDiff).comp
    (contMDiff_cylinderSpace.comp (toSheet.symm.contMDiff.prodMap contMDiff_id)))

theorem sheetReading_world (p : ℝ × ℝ × ℝ) : sheetReading (world p) = near (drawingSpace p) := by
  rw [drawingSpace_eq]
  simp only [sheetReading, world, worldPt, Diffeomorph.symm_apply_apply]

/-- A vector of the sheet times the line in the three-sphere. -/
def sheetVector (q : Sheet × ℝ) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) sheetReading q x

theorem sheetVector_add (q : Sheet × ℝ) (x y : EuclideanSpace ℝ (Fin 2) × ℝ) :
    sheetVector q (x + y) = sheetVector q x + sheetVector q y :=
  map_add _ _ _

theorem sheetVector_smul (q : Sheet × ℝ) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    sheetVector q (a • x) = a • sheetVector q x :=
  map_smul _ _ _

/-- Two equal maps have the same derivative, compared in the model space. -/
theorem mfderiv_congr_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → (BordismB.sphere 2).carrier} (h : f = g) (p : M)
    (v : TangentSpace I p) :
    @Eq (EuclideanSpace ℝ (Fin (2 + 1))) (mfderiv I (𝓡∂ (2 + 1)) f p v)
      (mfderiv I (𝓡∂ (2 + 1)) g p v) := by
  subst h
  rfl

theorem readVec_add (p v w : ℝ × ℝ × ℝ) : readVec p (v + w) = readVec p v + readVec p w := by
  unfold readVec
  rw [map_add]
  exact map_add _ _ _

theorem readVec_smul (p : ℝ × ℝ × ℝ) (a : ℝ) (v : ℝ × ℝ × ℝ) :
    readVec p (a • v) = a • readVec p v := by
  unfold readVec
  rw [map_smul]
  exact map_smul _ _ _

theorem sheetVector_world (p v : ℝ × ℝ × ℝ) :
    sheetVector (world p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world p v) =
      readVec p v := by
  have h := mfderiv_comp_apply p (g := sheetReading) (f := world)
    (contMDiff_sheetReading.mdifferentiableAt (by simp))
    (contMDiff_world.mdifferentiableAt (by simp)) v
  have e : @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (sheetReading ∘ world) p v)
      (sheetVector (world p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world p v)) := h
  exact e.symm.trans ((mfderiv_congr_vec (funext sheetReading_world) p v).trans (readVec_eq p v))

/-- The shell in the three-sphere. -/
def innerReading : shellFilling.carrier → (BordismB.sphere 2).carrier :=
  near ∘ SpaceDomain.toSpace (S := twoSpheres) shell isOrientationReversing_shellCollar

theorem innerReading_eq : innerReading = sheetReading ∘ shellEmbedding := funext fun w => by
  show near _ = near (Knot.coords3 (cylinderSpace _))
  rw [cylinderSpace_shellEmbedding, shellSpace, Skein.coords3_ofCoords3]

/-- A vector of the shell in the three-sphere. -/
def innerVector (w : shellFilling.carrier) (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) innerReading w x

/-- The levels of a ribbon inside the shell. -/
def innerLevels (x : Ribbon) : Set ℝ :=
  {Z ∈ Icc x.origin x.ends.2 | x.elevation Z ^ 2 < 1}

theorem deriv_core_eq (x : Ribbon) (s : ℝ) :
    deriv x.core s = x.reach • deriv (ribbonPoint x) (x.levelAt s) :=
  (((contDiff_ribbonPoint x).differentiable (by simp) _).hasDerivAt.scomp s
    ((((hasDerivAt_id s).const_mul x.reach).const_add x.origin).congr_deriv
      (_root_.mul_one _))).deriv

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

omit [RightRigidCategory C] in
include φ hφ in
theorem innerVector_eq (w : shellFilling.carrier) (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    innerVector w x = sheetVector (shellEmbedding w)
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) shellEmbedding w x) := by
  have h := mfderiv_comp_apply w (g := sheetReading) (f := shellEmbedding)
    (contMDiff_sheetReading.mdifferentiableAt (by simp))
    ((isConnectingManifold_shell φ hφ).contMDiff.mdifferentiableAt (by simp)) x
  exact (mfderiv_congr_vec innerReading_eq w x).trans h

/-- A decorated point of the sheet times the line in the three-sphere. -/
def sheetPoint (z : Σ x : Sheet × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨sheetReading z.1, sheetVector z.1 z.2.1, sheetVector z.1 z.2.2.1, z.2.2.2⟩

theorem sheetPoint_ribbon (n : Fin (network φ hφ a c).graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (α β g : ℝ) :
    sheetPoint (C := C) ⟨(network φ hφ a c).strand n s,
        α • curveVelocity ((network φ hφ a c).strand n) s,
        β • (network φ hφ a c).framing n s + g • curveVelocity ((network φ hφ a c).strand n) s,
        (network φ hφ a c).colouring.ribbon n⟩ =
      liftDrawing (ribbonPoint (ribbonOf φ a c n) ((ribbonOf φ a c n).levelAt s),
        (α * (ribbonOf φ a c n).reach * 1) •
          deriv (ribbonPoint (ribbonOf φ a c n)) ((ribbonOf φ a c n).levelAt s),
        β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (g * (ribbonOf φ a c n).reach) •
          deriv (ribbonPoint (ribbonOf φ a c n)) ((ribbonOf φ a c n).levelAt s),
        (sketch A φ a c).colour (ribbonOf φ a c n)) := by
  set x := ribbonOf φ a c n
  have hv : sheetVector (world (x.core s)) (curveVelocity (fun t => world (x.core t)) s) =
      readVec (x.core s) (x.reach • deriv (ribbonPoint x) (x.levelAt s)) := by
    rw [curveVelocity_world x.contDiff_core hs, ← deriv_core_eq]
    exact sheetVector_world _ _
  have hf : sheetVector (world (x.core s)) (drawFraming x s) = readVec (x.core s) (1, 0, 0) :=
    sheetVector_world _ _
  refine spherePoint_ext (sheetReading_world _) ?_ ?_ rfl
  · show sheetVector (world (x.core s)) (α • curveVelocity (fun t => world (x.core t)) s) =
      readVec (x.core s) ((α * x.reach * 1) • deriv (ribbonPoint x) (x.levelAt s))
    rw [sheetVector_smul, hv, ← readVec_smul, smul_smul, _root_.mul_one]
  · show sheetVector (world (x.core s))
      (β • drawFraming x s + g • curveVelocity (fun t => world (x.core t)) s) =
      readVec (x.core s) (β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (g * x.reach) • deriv (ribbonPoint x) (x.levelAt s))
    rw [sheetVector_add, sheetVector_smul, sheetVector_smul, hv, hf, ← readVec_smul,
      ← readVec_smul, ← readVec_add, smul_smul]

variable {G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
  (S' := (sphereDouble φ hφ).surface) shellFilling}

/-- **The ribbons inside.** -/
theorem map_inner_fst
    (hG : HasFigureOf (⟨shellFilling, G, 0⟩ :
      DecoratedCobordism DecoratedSurface.empty (sphereDouble φ hφ).surface) shellEmbedding
        (network φ hφ a c)) :
    (G.figure.map innerReading).1 = liftDrawing '' drawingBands A φ a c innerLevels := by
  have h1 : (G.figure.map innerReading).1 =
      sheetPoint '' (network φ hφ a c).strandFigure (sphereDouble φ hφ).height := by
    rw [← hG]
    refine Eq.trans ?_ (image_image _ _ _).symm
    refine image_congr fun z _ => spherePoint_ext (congrFun innerReading_eq _) ?_ ?_ rfl
    exacts [innerVector_eq φ hφ z.1 z.2.1, innerVector_eq φ hφ z.1 z.2.2.1]
  rw [h1]
  ext z
  constructor
  · rintro ⟨_, ⟨n, s, hs, hlt, α, hα, β, hβ, g, rfl⟩, rfl⟩
    set x := ribbonOf φ a c n with hx
    refine ⟨_, mem_iUnion.2 ⟨x, x.levelAt s, ⟨⟨?_, ((x.levelAt_mem hs).2)⟩, hlt⟩,
      α * x.reach, mul_pos hα x.reach_pos, β, hβ, g * x.reach, rfl⟩,
      (sheetPoint_ribbon φ hφ a c n hs α β g).symm⟩
    simp only [Ribbon.levelAt]
    nlinarith [hs.1, x.reach_pos]
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨x, Z, ⟨⟨hZ₁, hZ₂⟩, hlt⟩, α, hα, β, hβ, g, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨n, rfl⟩ := ribbonOf_surjective φ a c x
    set x := ribbonOf φ a c n with hx
    have hR := x.reach_pos
    set s := (Z - x.origin) / x.reach with hs'
    have hZs : x.levelAt s = Z := by
      rw [Ribbon.levelAt, hs', mul_div_cancel₀ _ hR.ne']
      ring
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).2 ?_⟩
      simp only [Ribbon.reach]
      linarith
    refine ⟨_, ⟨n, s, hs, ?_, α / x.reach, div_pos hα hR, β, hβ, g / x.reach, rfl⟩, ?_⟩
    · show x.elevation (x.levelAt s) ^ 2 < 1
      rw [hZs]
      exact hlt
    · refine (sheetPoint_ribbon φ hφ a c n hs _ _ _).trans ?_
      rw [← hx, hZs, div_mul_cancel₀ _ hR.ne', div_mul_cancel₀ _ hR.ne']

/-- **The squares inside.** -/
theorem map_inner_snd
    (hG : (fun w => (shellEmbedding ∘ w.1, w.2)) '' G.figure.2 =
      (network φ hφ a c).couponFigure) :
    (G.figure.map innerReading).2 = {w | ∃ R : Rect, (∀ u, R ≠ .cap u) ∧
      w.2 = Arrow.mk ((sketch A φ a c).morph R) ∧
      IsSameCoupon (fun q : unitSquare => near (drawingSpace (squarePoint R (q : ℝ × ℝ)))) w.1} := by
  have h1 : (G.figure.map innerReading).2 =
      (fun w => (sheetReading ∘ w.1, w.2)) '' (network φ hφ a c).couponFigure := by
    rw [← hG]
    refine Eq.trans ?_ (image_image _ _ _).symm
    exact image_congr fun w _ => by rw [innerReading_eq]; rfl
  have hsq : ∀ m, (fun q : unitSquare =>
      sheetReading ((network φ hφ a c).plaque m (q : ℝ × ℝ), (0 : ℝ))) =
      fun q : unitSquare => near (drawingSpace (squarePoint (rectOf φ a c m) (q : ℝ × ℝ))) := by
    intro m
    funext q
    rw [squarePoint_of_ne_cap (rectOf_ne_cap φ a c m) q.2, ← sheetReading_world]
    show sheetReading (worldPt _, (0 : ℝ)) = sheetReading _
    simp only [world, shear_zero, sub_zero]
  have harr : ∀ m, Arrow.mk ((network φ hφ a c).colouring.coupon m) =
      Arrow.mk ((sketch A φ a c).morph (rectOf φ a c m)) := fun m => arrow_mk_eqToHom _ _ _
  rw [h1]
  ext ⟨w, arr⟩
  constructor
  · rintro ⟨⟨u, _⟩, ⟨m, rfl, hu⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    exact ⟨rectOf φ a c m, rectOf_ne_cap φ a c m, harr m, hsq m ▸ hu.comp_left sheetReading⟩
  · rintro ⟨R, hR, rfl, hw⟩
    obtain ⟨m, rfl⟩ := exists_rectOf φ a c hR
    rw [← hsq m] at hw
    obtain ⟨ρ, hρ, hb, hm⟩ := hw
    exact ⟨(fun q => ((network φ hφ a c).plaque m (ρ q : ℝ × ℝ), (0 : ℝ)), _),
      ⟨m, (harr m).symm, ρ, fun _ => rfl, hb, hm⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩

end DefectTQFT.FRS.SphereSketch

end
