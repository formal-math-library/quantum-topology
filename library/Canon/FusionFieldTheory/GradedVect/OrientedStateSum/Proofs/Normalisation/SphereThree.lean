/-
The value of the three-sphere is not zero.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UpperChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthNonzero
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereScalar
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.CGP.UnitBall.Halves

/-!
# The value of the three-sphere

The three-sphere is two balls glued along the two-sphere, and the balls lie in space as the unit
ball.  So their lower and upper cells are, up to isomorphisms, the balls below and above the unit
sphere, which are not annihilated.  As the two-sphere goes to an object isomorphic to the
identity, the two vectors of the balls are non-zero scalars, and so is their composite, the value
of the three-sphere.

## Main results

* `FusionFieldTheory.Normalisation.exists_ball_immersions`: the two balls in space.
* `FusionFieldTheory.Normalisation.map_lowerCell_ball_ne_zero`,
  `FusionFieldTheory.Normalisation.map_upperCell_ball_ne_zero`: the cells of the balls.
* `FusionFieldTheory.Normalisation.value_sphereThree_ne_zero`: **the three-sphere.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace MonoidalCategory TensorCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Normalisation

open Handles.Tower (chainIntervals)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An object isomorphic to one with zero identity has zero identity. -/
theorem id_eq_zero_of_iso {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {a b : C}
    (i : a ≅ b) (h : 𝟙 a = 0) : 𝟙 b = 0 :=
  (Limits.IsZero.iff_id_eq_zero b).1 (((Limits.IsZero.iff_id_eq_zero a).2 h).of_iso i.symm)

/-- An arrow that is, up to an isomorphism at its target, a multiple of an annihilated one is
annihilated. -/
theorem map_eq_zero_of_comp_eq {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms D]
    (F : C ⥤ D) {x y u z : C} {l : x ⟶ y} {p : y ⟶ z} [IsIso p] {q : x ⟶ u} {a : u ⟶ z}
    (h : l ≫ p = q ≫ a) (ha : F.map a = 0) : F.map l = 0 := by
  rw [← cancel_mono (F.map p), ← F.map_comp, h, F.map_comp, ha, Limits.comp_zero,
    Limits.zero_comp]

/-- A scalar that is the composite of two non-zero arrows between objects isomorphic to one with
scalars as endomorphisms is not zero. -/
theorem ne_zero_of_smul_id_eq_comp {k : Type*} [Field k] {D : Type*} [Category D] [Preadditive D]
    [Linear k D] {one a b m : D} (hone : 𝟙 one ≠ 0)
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one)
    (i : a ≅ one) (j : m ≅ one) (l : b ≅ one) {u : a ⟶ m} {v : m ⟶ b} (hu : u ≠ 0) (hv : v ≠ 0)
    {z : k} (h : z • 𝟙 one = (i.inv ≫ u) ≫ v ≫ l.hom) : z ≠ 0 := by
  obtain ⟨c, hc⟩ := hend ((i.inv ≫ u) ≫ j.hom)
  obtain ⟨d, hd⟩ := hend (j.inv ≫ v ≫ l.hom)
  intro h0
  rw [h0, zero_smul] at h
  have hcd : (c * d) • 𝟙 one = 0 := by
    calc _ = (c • 𝟙 one) ≫ (d • 𝟙 one) := by
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      _ = 0 := by rw [← hc, ← hd, Category.assoc, j.hom_inv_id_assoc]; exact h.symm
  rcases mul_eq_zero.1 ((smul_eq_zero.1 hcd).resolve_right hone) with rfl | rfl
  · rw [zero_smul] at hc
    exact hu ((cancel_epi i.inv).1 ((cancel_mono j.hom).1 (hc.trans (by simp))))
  · rw [zero_smul] at hd
    exact hv ((cancel_mono l.hom).1 ((cancel_epi j.inv).1 (hd.trans (by simp))))

/-- **The two balls.** The three-sphere is a bordism out of the empty surface into the two-sphere
followed by one back, each of which lies in space, preserving orientation, onto the unit ball. -/
theorem exists_ball_immersions :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (W' : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2))
      (Φ : W.carrier → E3) (Φ' : W'.carrier → E3),
      CategoryStruct.comp (X := ClosedOrientedManifold.empty 2)
          (Y := ClosedOrientedManifold.sphere 2) (Z := ClosedOrientedManifold.empty 2)
          (Hom.mk W) (Hom.mk W') =
        Hom.mk (ClosedOrientedManifold.sphere 3).toBordism ∧
      (ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ ∧ Function.Injective Φ ∧
        (∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w)) ∧
        (∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w) ∧
        range Φ = {z | ‖z‖ ^ 2 - 1 ≤ 0} ∧ ∀ y, ‖Φ (W.outEnd y)‖ ^ 2 - 1 = 0) ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ' ∧ Function.Injective Φ' ∧
        (∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ' w)) ∧
        (∀ w, W'.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ' w) ∧
        range Φ' = {z | ‖z‖ ^ 2 - 1 ≤ 0} ∧ ∀ y, ‖Φ' (W'.inEnd y)‖ ^ 2 - 1 = 0 := by
  obtain ⟨D, hβ, hg, -, ha⟩ := CGP.UnitBall.exists_ballCut
  obtain ⟨-, j₁, -, -, -, -, hglue, -⟩ := CGP.UnitBall.exists_isGluing_ballCut D hβ hg ha
  let Φ : D.bordism.reverse.carrier → E3 := fun w => Skein.ofCoords3 (CGP.UnitBall.ballMap D w)
  have hsq : ∀ p : ℝ × ℝ × ℝ, ‖Skein.ofCoords3 p‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
    fun p => by rw [← norm_neg]; exact CGP.UnitBall.norm_sq_neg_ofCoords3 p
  have hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ :=
    Skein.ofCoords3.contMDiff.comp (CGP.UnitBall.contMDiff_ballMap hg)
  have hΦo : ∀ w, D.bordism.reverse.orientation.PreservesAt
      (Manifold.Orientation.euclidean 3) Φ w := fun w =>
    (RibbonGraphB.preserves_ofCoords3 _).comp (CGP.UnitBall.preserves_neg_ballMap hβ hg w)
      ((Skein.ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      ((CGP.UnitBall.contMDiff_ballMap hg w).mdifferentiableAt (by simp))
  have hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w) := fun w => by
    obtain ⟨B, hB, -⟩ := hΦo w
    have e : ⇑B = mfderiv (𝓡∂ 3) (𝓡 3) Φ w := funext hB
    exact e ▸ B.bijective
  have hrange : range Φ = {z | ‖z‖ ^ 2 - 1 ≤ 0} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      show _ ≤ (0 : ℝ)
      rw [hsq]
      linarith [CGP.UnitBall.ballMap_mem hg w]
    · intro hz
      obtain ⟨w, hw⟩ : Knot.coords3 z ∈ range (CGP.UnitBall.ballMap D) := by
        rw [CGP.UnitBall.range_ballMap hg]
        have h : ‖Skein.ofCoords3 (Knot.coords3 z)‖ ^ 2 - 1 ≤ 0 := by
          rw [Skein.ofCoords3_coords3]
          exact hz
        rw [hsq] at h
        show _ ≤ (1 : ℝ)
        linarith
      exact ⟨w, (congrArg Skein.ofCoords3 hw).trans (Skein.ofCoords3_coords3 z)⟩
  have hend : ∀ y, ‖Φ (D.bordism.reverse.outEnd y)‖ ^ 2 - 1 = 0 := fun y => by
    show ‖Skein.ofCoords3 (CGP.UnitBall.ballMap D (D.inCollar (Manifold.halfLineMk 0, y)))‖ ^ 2
      - 1 = 0
    rw [CGP.UnitBall.ballMap_inCollar hβ (q := (Manifold.halfLineMk 0, y))
      (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact D.a_pos.le),
      Skein.ofCoords3_coords3, CGP.UnitBall.norm_polarMap_abs]
    show abs (1 - Manifold.halfLineCoord (Manifold.halfLineMk 0)) ^ 2 - 1 = 0
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    norm_num
  have hinj : Function.Injective Φ :=
    RibbonGraphB.injective_ofCoords3.comp (CGP.UnitBall.injective_ballMap hg)
  obtain ⟨Φ', h₁, h₂, h₃, h₄, h₅, h₆, -⟩ :=
    Handles.Tower.exists_reflectedImmersion (T := fun z => ‖z‖ ^ 2 - 1)
      (fun x y z => by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
      hΦ hinj hΦd hΦo hrange hend
  refine ⟨D.bordism.reverse, D.bordism, Φ, Φ', Hom.mk_comp_mk_eq_of_isGluing hglue,
    ⟨hΦ, hinj, hΦd, hΦo, hrange, hend⟩, h₁, h₂, h₃, fun w => ?_, h₅, h₆⟩
  have h := h₄ w
  rw [show D.bordism.reverse.reverse.orientation = D.bordism.orientation from
    Manifold.Orientation.neg_neg _] at h
  exact h

variable {k : Type} [Field k] [PerfectField k] {A₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A₀.obj (0 : ℕ)).Obj}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- The ends of a closed cell are objects. -/
theorem exists_loopedEnds
    (q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q) :
    ∃ x₀ y₀, edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero x₀ ∧
      edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero y₀ :=
  ⟨_, _, loopedCell_end (oriented E) 0 q h, loopedCell_end (oriented E) 1 q h⟩

/-- Points near the unit ball lie in the boxes of the first two directions. -/
theorem mem_outerBox {ts : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε) (hts : Monotone ts) (u : E3)
    (hu : ‖u‖ ^ 2 ≤ 3) (t : ℝ) (i : Fin 3) (hi : i ≠ 2) :
    (chainIntervals ts hts hε i).a 0 (ExtSimplex.vertex 0) < ![u 1, u 0, t] i ∧
      ![u 1, u 0, t] i < (chainIntervals ts hts hε i).b (Fin.last _) (ExtSimplex.vertex 0) := by
  have hn : ‖u‖ ≤ 2 := by nlinarith [norm_nonneg u]
  have h₀ := abs_le.1 ((PiLp.norm_apply_le u 0).trans hn)
  have h₁ := abs_le.1 ((PiLp.norm_apply_le u 1).trans hn)
  fin_cases i
  · exact ⟨show (-4 : ℝ) - ε < u 1 by linarith [h₁.1], show u 1 < (4 : ℝ) + ε by linarith [h₁.2]⟩
  · exact ⟨show (-4 : ℝ) - ε < u 0 by linarith [h₀.1], show u 0 < (4 : ℝ) + ε by linarith [h₀.2]⟩
  · exact absurd rfl hi

/-- The square of the norm less one is smooth. -/
theorem contDiff_ballHeight : ContDiff ℝ ∞ fun u : E3 => ‖u‖ ^ 2 - 1 :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- It is regular away from the origin. -/
theorem fderiv_ballHeight_ne_zero {u : E3} (hu : u ≠ 0) :
    fderiv ℝ (fun v : E3 => ‖v‖ ^ 2 - 1) u ≠ 0 := fun h => by
  have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L u)
    (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.sub_const 1).fderiv.symm.trans h)
  simp at h1
  exact hu h1

/-- Its sublevel sets are compact. -/
theorem isCompact_ballHeight_le (c : ℝ) : IsCompact {u | ‖(u : E3)‖ ^ 2 - 1 ≤ c} :=
  (isCompact_closedBall (0 : E3) (2 + abs c)).of_isClosed_subset
    (isClosed_le contDiff_ballHeight.continuous continuous_const) fun u hu =>
      mem_closedBall_zero_iff.2 (by
        nlinarith [norm_nonneg u, le_abs_self c, abs_nonneg c,
          show ‖u‖ ^ 2 - 1 ≤ c from hu, sq_nonneg (‖u‖ - 1)])

/-- Below one half its points have their coordinates less than two. -/
theorem abs_lt_of_ballHeight_le {u : E3} (hu : ‖u‖ ^ 2 - 1 ≤ 1 / 2) :
    abs (u 0) < 2 ∧ abs (u 1) < 2 := by
  have hn : ‖u‖ < 2 := by nlinarith [norm_nonneg u]
  exact ⟨(PiLp.norm_apply_le u 0).trans_lt hn, (PiLp.norm_apply_le u 1).trans_lt hn⟩

variable (P : TCPresentation k A₀) (hP : P.IsStrictAtUnit e₀)
  (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A₀)
  (Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A₀)) ⥤
    (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
  [Λ.IsEquivalence] {V : hoCat (closedCells 2 (n := 1) (oriented E)) ⥤
    (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k))}
  (hV : V = (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ Λ))
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
  {L : ClosedOrientedManifold 2} {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {x : (closedCells 2 (n := 1) (oriented E)).Obj}

include hP hφ hV in
/-- **The lower cell of the ball.** A bordism out of the empty surface that lies in space onto
the unit ball has a lower cell that is not annihilated, if the identity of its end is not. -/
theorem map_lowerCell_ball_ne_zero
    (hne : 𝟙 (V.obj (hoCat.mk x)) ≠ 0)
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {Φ : W.carrier → E3}
    (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ) (hΦi : Function.Injective Φ)
    (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | ‖z‖ ^ 2 - 1 ≤ 0}) (hend : ∀ y, ‖Φ (W.outEnd y)‖ ^ 2 - 1 = 0)
    {a : hoCat.mk (unitObject (oriented E) (seamUnit E 0)) ⟶ hoCat.mk x}
    (ha : IsLowerCell φ e g A (Hom.mk W) a) :
    V.map a ≠ 0 := by
  subst hV
  obtain ⟨q₀⟩ := hφ.2.1.1
  let ef : C(E3, OrthonormalFrameB 3 E) := ContinuousMap.const _ (φ q₀)
  obtain ⟨ρ, hρ, hcell⟩ := Handles.Tower.exists_loopedHom_comp_lowerCell hφ ha contDiff_ballHeight
    (η := 1 / 2) (by norm_num) (isCompact_ballHeight_le _) (fun u => abs_lt_of_ballHeight_le)
    (fun u hu => fderiv_ballHeight_ne_zero fun h0 => by simp [h0] at hu) hΦ hΦi hΦd hΦo hrange
    hend ef fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩
  obtain ⟨ε, hε, hε4, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ ρ :=
    ⟨min (1 / 4) ρ, lt_min (by norm_num) hρ, min_le_left _ _, min_le_right _ _⟩
  have hts : Monotone ![(-2 : ℝ), 0] := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i; norm_num
  obtain ⟨q, hqI, hq, hqG⟩ := Handles.Tower.exists_bandCell (E := E) contDiff_ballHeight hts hε
    (by linarith) ((isCompact_ballHeight_le ε).of_isClosed_subset
      (isClosed_Icc.preimage contDiff_ballHeight.continuous)
      fun u hu => by simpa using hu.2)
    (fun u hu => abs_lt_of_ballHeight_le (by have := hu.2; simp at this; linarith))
    (fun u i hu => fderiv_ballHeight_ne_zero fun h0 => by
      fin_cases i <;> simp [h0, abs_le] at hu <;> linarith)
    (ef.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨x₀, y₀, hs, ht⟩ := exists_loopedEnds q hq
  obtain ⟨α₀, β, hβ₀, hβ₁, -, -, -, -, -, hiso, heq, -⟩ :=
    hcell hε hερ (by linarith) (fun u _ => by nlinarith [sq_nonneg ‖u‖])
      (ef.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun u => by simp) (fun _ _ => rfl) hqI hqG hq hs ht
  have := isIso_pathHom (X := closedCells 2 (n := 1) (oriented E)) β hβ₀ hβ₁
  have hqG' : q.1.2 0 = heightGraphIn (fun u : E3 => ‖u‖ ^ 2 - 1) q.1.1 ef := by
    rw [hqI]
    refine hqG.trans (heightGraph_eq_heightGraphIn (T₀ := fun u : E3 => ‖u‖ ^ 2 - 1)
      (chainIntervals _ hts hε) (fun u _ hu => mem_outerBox hε hts u ?_ _) ef)
    change ‖u‖ ^ 2 - 1 < ![(-2 : ℝ), 0] 1 + ε at hu
    simp at hu
    linarith
  intro h0
  refine map_sphereBelow_ne_zero P hP α Λ ef hε hε4 (by linarith) q hqI hqG' hq hs ht
    (fun h1 => hne (id_eq_zero_of_iso
      (Functor.mapIso _ (asIso (pathHom β hβ₀ hβ₁))) h1)) ?_
  exact map_eq_zero_of_comp_eq _ heq h0

include hP hφ hV in
/-- **The upper cell of the ball.** The same for a bordism into the empty surface. -/
theorem map_upperCell_ball_ne_zero
    (hne : 𝟙 (V.obj (hoCat.mk x)) ≠ 0)
    {W : BordismB L (ClosedOrientedManifold.empty 2)} {Φ : W.carrier → E3}
    (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ) (hΦi : Function.Injective Φ)
    (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | ‖z‖ ^ 2 - 1 ≤ 0}) (hend : ∀ y, ‖Φ (W.inEnd y)‖ ^ 2 - 1 = 0)
    {b : hoCat.mk x ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2))}
    (hb : IsUpperCell φ e g A (Hom.mk W) b) :
    V.map b ≠ 0 := by
  subst hV
  obtain ⟨q₀⟩ := hφ.2.1.1
  let ef : C(E3, OrthonormalFrameB 3 E) := ContinuousMap.const _ (φ q₀)
  obtain ⟨ρ, hρ, hcell⟩ := Handles.Tower.exists_loopedHom_comp_upperCell hφ hb contDiff_ballHeight
    (η := 1 / 2) (by norm_num) (isCompact_ballHeight_le _) (fun u => abs_lt_of_ballHeight_le)
    (fun u hu => fderiv_ballHeight_ne_zero fun h0 => by simp [h0] at hu) hΦ hΦi hΦd hΦo hrange
    hend ef fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩
  obtain ⟨ε, hε, hε4, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ ρ :=
    ⟨min (1 / 4) ρ, lt_min (by norm_num) hρ, min_le_left _ _, min_le_right _ _⟩
  have hts : Monotone ![(0 : ℝ), 2] := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i; norm_num
  have hneg : (fun u : E3 => 1 - ‖u‖ ^ 2) = fun u => -(‖u‖ ^ 2 - 1) :=
    funext fun u => (neg_sub _ _).symm
  obtain ⟨q, hqI, hq, hqG⟩ := Handles.Tower.exists_bandCell (E := E)
    (T := fun u : E3 => -(‖u‖ ^ 2 - 1)) contDiff_ballHeight.neg hts hε
    (by linarith) ((isCompact_ballHeight_le ε).of_isClosed_subset
      (isClosed_Icc.preimage contDiff_ballHeight.neg.continuous)
      fun u hu => by simp at hu ⊢; linarith [hu.1])
    (fun u hu => abs_lt_of_ballHeight_le (by have := hu.1; simp at this; linarith))
    (fun u i hu => by
      rw [fderiv_fun_neg, neg_ne_zero]
      refine fderiv_ballHeight_ne_zero fun h0 => ?_
      fin_cases i <;> simp [h0, abs_le] at hu <;> linarith)
    (ef.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨x₀, y₀, hs, ht⟩ := exists_loopedEnds q hq
  obtain ⟨α₀, β, hβ₀, hβ₁, -, -, -, -, -, hiso, heq, -⟩ :=
    hcell hε hερ (by linarith) (fun u _ => by nlinarith [sq_nonneg ‖u‖])
      (ef.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun u => by simp) (fun _ _ => rfl) hqI hqG hq hs ht
  have := isIso_pathHom (X := closedCells 2 (n := 1) (oriented E)) β hβ₀ hβ₁
  have hqG' : q.1.2 0 = heightGraphIn (fun u : E3 => 1 - ‖u‖ ^ 2) q.1.1 ef := by
    rw [hqI, hneg]
    refine hqG.trans (heightGraph_eq_heightGraphIn (T₀ := fun u : E3 => -(‖u‖ ^ 2 - 1))
      (chainIntervals _ hts hε) (fun u hu _ => mem_outerBox hε hts u ?_ _) ef)
    change ![(0 : ℝ), 2] 0 - ε < -(‖u‖ ^ 2 - 1) at hu
    simp at hu
    linarith
  intro h0
  refine map_sphereAbove_ne_zero P hP α Λ ef hε hε4 (by linarith) q hqI hqG' hq hs ht
    (fun h1 => hne (id_eq_zero_of_iso
      (Functor.mapIso _ (asIso (pathHom β hβ₀ hβ₁))) h1)) ?_
  exact map_eq_zero_of_comp_eq _ heq.symm h0

include hP hφ hV in
/-- **The three-sphere.** A scalar that is, as an endomorphism of the identity, the composite of
the images of the cells of every pair of bordisms with composite the three-sphere is not zero,
if the two-sphere goes to the identity. -/
theorem value_sphereThree_ne_zero
    (hone : 𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≠ 0)
    {r : ℕ} {e : (ClosedOrientedManifold.sphere 2).carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {g : (ClosedOrientedManifold.sphere 2).carrier → X}
    {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hx : Nonempty (V.obj (hoCat.mk x) ≅ 𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
    (i₀ : V.obj (hoCat.mk (unitObject (oriented E) (seamUnit E 0))) ≅
      𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
    (i₂ : V.obj (hoCat.mk (unitObject (oriented E) (seamUnit E 2))) ≅
      𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
    {a : (ClosedOrientedManifold.empty 2 ⟶ ClosedOrientedManifold.sphere 2) →
      (hoCat.mk (unitObject (oriented E) (seamUnit E 0)) ⟶ hoCat.mk x)}
    (ha : ∀ f, IsLowerCell φ e g A f (a f))
    {b : (ClosedOrientedManifold.sphere 2 ⟶ ClosedOrientedManifold.empty 2) →
      (hoCat.mk x ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2)))}
    (hb : ∀ f, IsUpperCell φ e g A f (b f))
    {z : k} (hz : ∀ (f : ClosedOrientedManifold.empty 2 ⟶ ClosedOrientedManifold.sphere 2)
      (f' : ClosedOrientedManifold.sphere 2 ⟶ ClosedOrientedManifold.empty 2),
      f ≫ f' = Hom.mk (ClosedOrientedManifold.sphere 3).toBordism →
      z • 𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) =
        (i₀.inv ≫ V.map (a f)) ≫ V.map (b f') ≫ i₂.hom) :
    z ≠ 0 := by
  obtain ⟨j⟩ := hx
  have hne : 𝟙 (V.obj (hoCat.mk x)) ≠ 0 := fun h => hone (id_eq_zero_of_iso j h)
  obtain ⟨W, W', Φ, Φ', hcomp, ⟨hΦ, hΦi, hΦd, hΦo, hrange, hend⟩, hΦ', hΦi', hΦd', hΦo', hrange',
    hend'⟩ := exists_ball_immersions
  have hlo := map_lowerCell_ball_ne_zero P hP α Λ hV hφ hne hΦ hΦi hΦd hΦo hrange hend
    (ha (Hom.mk W))
  have hup := map_upperCell_ball_ne_zero P hP α Λ hV hφ hne hΦ' hΦi' hΦd' hΦo' hrange' hend'
    (hb (Hom.mk W'))
  exact ne_zero_of_smul_id_eq_comp hone (fun f => exists_eq_smul_id_regular f) i₀ j i₂ hlo hup
    (hz _ _ hcomp)

end FusionFieldTheory.Normalisation
