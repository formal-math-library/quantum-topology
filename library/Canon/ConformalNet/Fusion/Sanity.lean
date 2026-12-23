/-
Tests for fusion of defects and horizontal fusion of sectors.
-/
import Canon.ConformalNet.Fusion
import Canon.Models.ConformalNet.ConstantFusion
import Canon.Models.ConformalNet.SmallDefects
import Canon.Models.FurtherNotions.ConformalNets.SubsetHorizontal
import Canon.Models.FurtherNotions.ConformalNets.VacuumPresentations
import Canon.Lemmas.Checks.ConformalNet.ComposedDefect
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FurtherNotions.ConformalNets.HorizontalDetermined
import Canon.Lemmas.FurtherNotions.ConformalNets.PointConfigurations
import Canon.Lemmas.FurtherNotions.ConformalNets.VacuumGluing
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionPentagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Tests for fusion

* Any two sectors are glued, in one way up to unitaries, and a sector glued to a vacuum sector is
  that sector. The circles are glued at mirror images, along all that the parts of the upper and
  lower halves leave over: the centre of the middle net acts alike through both sectors, and upper
  ends are glued to upper ends.
* Two defects between conformal nets have a fusion, given by the algebras that they generate on the
  fusion of their vacuum sectors.
* The fusion of two defects is unique up to exactly one isomorphism, the identity defect is a unit,
  and over the constant net `ℂ^ι` the functions on two sets fuse to those on the fibre product.
* Over the trivial net, `ℂ²` fused with the identity defect is `ℂ²`, and the scalars are not a
  fusion of `ℂ²` with the identity defect; the horizontal fusion of their vacuum sectors is the
  vacuum sector of `ℂ²`.
* A character of `ℂ²` does not make the scalars a fusion of it with the identity defect, on
  either side: each defect acts on its space.
* All operators on the plane are no fusion of `ℂ²` with the identity defect: a fusion is generated
  by its two parts.
* A fusion of constant defects is the same on all bicoloured intervals.
* The two defects of a fusion commute with one another on the upper half.
* A fusion of two copies of the identity defect of the trivial net is not zero.
* Every embedding of bicoloured intervals has continuations to both parts.
* Horizontal fusion of intertwiners exists, is unique and respects identities and composition.
* Horizontal fusion of sectors between conformal nets exists, and it is unique over all nets.
* Over the constant net `ℂ^ι` horizontal fusion is the tensor product of the fibres.
* Over the net of functions of sets of points it glues two sets along the gluing interval; the
  vacuum sector of the identity defect fused with itself is no vacuum sector of that defect.
* With the coordinates of `ℂ²` exchanged above or below, on either side, a horizontal fusion is
  none.
* Associators exist between conformal nets, are unique, satisfy the pentagon and match iterated
  horizontal fusions; over the trivial net an automorphism of `ℂ²` that moves one of the three
  defects is none.
-/

noncomputable section

namespace ConformalNet.FusionTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace

open Constant

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

/-- Any two sectors have a gluing. -/
theorem nonempty_gluing {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    (hB : B.IsConformal) (H : Sector D₁ E₁) (K : Sector D₂ E₂) : Nonempty (Sector.Gluing H K) := by
  have := hB.separable gluingInterval
  obtain ⟨S⟩ := nonempty_standardForm (B.alg gluingInterval).alg
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  exact ⟨⟨S, R⟩⟩

/-- Two gluings of the same sectors are unitarily equivalent, whatever standard forms they use. -/
theorem exists_unitary_gluing {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {H : Sector D₁ E₁} {K : Sector D₂ E₂} (G G' : Sector.Gluing H K) :
    ∃ e : G.space ≃ₗᵢ[ℂ] G'.space,
      (∀ a T, G.ActsOnFirst a T → G'.ActsOnFirst a (e.conjStarAlgEquiv T)) ∧
        ∀ b T, G.ActsOnSecond b T → G'.ActsOnSecond b (e.conjStarAlgEquiv T) := by
  obtain ⟨e, h₁, h₂⟩ := G.exists_transport_both G' (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) fun _ _ => rfl
  exact ⟨e, fun a T => h₁ a a T fun _ => rfl, fun b T => h₂ b b T fun _ => rfl⟩

/-- **A sector glued to a vacuum sector is that sector**, on either side: the operators that commute
with the gluing interval act on the fusion as on the sector. -/
theorem exists_unitary_gluing_vacuum (hB : B.IsConformal)
    {V : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)} (hV : V.IsVacuum)
    {D E : BicolouredNet A B} {D' E' : BicolouredNet B C} {H : Sector D E} {K : Sector D' E'}
    (G : Sector.Gluing H V) (G' : Sector.Gluing V K) :
    (∃ U : G.space ≃ₗᵢ[ℂ] H.space, ∀ a T, (∀ y, a ∘L H.black _ isBlack_gluingBlack y =
        H.black _ isBlack_gluingBlack y ∘L a) → G.ActsOnFirst a T → ∀ v, U (T v) = a (U v)) ∧
      ∃ U : G'.space ≃ₗᵢ[ℂ] K.space, ∀ b T, G'.ActsOnSecond b T → ∀ v, U (T v) = b (U v) := by
  obtain ⟨U, hU⟩ := G.exists_unitary_first hB hV
  exact ⟨⟨U, fun a T ha => hU a T fun y => ha (B.map toGluingBlack y)⟩,
    G'.exists_unitary_second hB hV⟩

/-- **The circles are glued at mirror images**: a central observable of the middle net on an
interval of the first circle acts through the first sector as its mirror image does through the
second, if neither part of the first defect reaches the interval or neither part of the second
reaches its mirror image. -/
theorem exists_acts_alike {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {H : Sector D₁ E₁} {K : Sector D₂ E₂} (G : Sector.Gluing H K) {J : Interval} (hJ : J.IsBlack)
    (hJ' : J.reverse.IsWhite)
    (h : BiInterval.standard.leftPart.hi ≤ J.lo ∧
        BiInterval.standard.reverse.leftPart.hi ≤ 2 - J.hi ∨
      J.reverse.hi ≤ BiInterval.standard.rightPart.lo ∧
        -2 - J.reverse.lo ≤ BiInterval.standard.reverse.rightPart.lo)
    {x : (B.alg J).Elements}
    (hx : ∀ {I : Interval} (f : Interval.Emb J I) y, B.map f x * y = y * B.map f x) :
    ∃ T, G.ActsOnFirst (H.black J hJ x) T ∧
      G.ActsOnSecond (K.white J.reverse hJ' (B.map J.flip x)) T := by
  obtain ⟨h₁, h₂⟩ : (1 / 3 : ℝ) ≤ J.lo ∧ J.hi ≤ 5 / 3 := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁, by linarith [show (1 / 3 : ℝ) ≤ 2 - J.hi from h₂]⟩
    · exact ⟨by linarith [show -J.lo ≤ -(1 / 3 : ℝ) from h₁],
        by linarith [show -2 - -J.hi ≤ -(1 / 3 : ℝ) from h₂]⟩
  let f : Interval.Emb J gluingInterval := Interval.Emb.reflect 1
    (show (-2 / 3 : ℝ) ≤ 1 - J.hi by linarith) (show 1 - J.lo ≤ (2 / 3 : ℝ) by linarith)
  have hH : (H.firstBimodule.right (B.map f x)).unop = H.black J hJ x :=
    (congrArg (H.black _ isBlack_gluingBlack)
      (B.map_map_eq _ f _ (fun t => sub_sub_cancel 1 _) x)).trans
        (H.black_incl hJ isBlack_gluingBlack h₁ h₂ x)
  have hK : K.secondBimodule.left (B.map f x) = K.white J.reverse hJ' (B.map J.flip x) := by
    have h₃ : (-5 / 3 : ℝ) ≤ -J.hi := by linarith
    have h₄ : -J.lo ≤ (-1 / 3 : ℝ) := by linarith
    refine Eq.trans (congrArg (K.white _ isWhite_gluingWhite) (B.map_map_eq toGluingWhite f
      ((Interval.Emb.incl h₃ h₄).comp J.flip) (fun t => ?_) x)) ((congrArg _
        (B.map_comp (Interval.Emb.incl h₃ h₄) J.flip x)).trans
          (K.white_incl hJ' isWhite_gluingWhite h₃ h₄ _))
    show 1 - (t : ℝ) + -1 = -t
    ring
  have hc : (B.map f x : (B.alg gluingInterval).Elements).1 ∈
      (B.alg gluingInterval).alg.commutant :=
    mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hx f ⟨g, hg⟩).symm
  refine ⟨G.product.mapSecond G.product (K.secondBimodule.left (B.map f x)) fun n => ?_,
    fun ξ ξ' η h => ?_, fun ξ η => ?_⟩
  · exact ((map_mul K.secondBimodule.left _ _).symm.trans
      (congrArg K.secondBimodule.left (hx f n))).trans (map_mul K.secondBimodule.left _ _)
  · refine (G.product.mapSecond_tmul _ _ _ ξ η).trans
      (G.product.tmul_balanced ξ ξ' (B.map f x) η ?_).symm
    rw [h, ← hH, ← G.std.right_of_mem_center _ hc]
    exact (StandardForm.mem_boundedVectors.1 ξ.2 _).symm
  · exact (G.product.mapSecond_tmul _ _ _ ξ η).trans
      (congrArg (fun b => G.product.tmul ξ (b η)) hK)

section Configurations

open FurtherNotions.Configurations FurtherNotions.ConformalNets GroupVonNeumann

open scoped Classical in
/-- Over the net of functions of sets of points the sectors of two sets are glued to a line if the
gluing interval sees the same points of them, and otherwise to zero. -/
theorem finrank_gluing_sector {S T : Set ℝ} (G : Sector.Gluing (sector S) (sector T)) :
    Module.finrank ℂ G.space = if restrict gluingInterval (1 - ·) S =
      restrict gluingInterval (· + -1) T then 1 else 0 :=
  (finrank_product (LinearIsometryEquiv.refl ℂ _) (fun y v =>
    congrArg (fun A : GroupL2 Unit →L[ℂ] GroupL2 Unit => A v) (multiply_congr fun _ =>
      value_map toGluingBlack (g := id) (fun _ => rfl) S y)) (LinearIsometryEquiv.refl ℂ _)
    (fun y v => congrArg (fun A : GroupL2 Unit →L[ℂ] GroupL2 Unit => A v) (multiply_congr fun _ =>
      value_map toGluingWhite (g := id) (fun _ => rfl) T y)) G.product).trans (by congr)

/-- **The orientation of the gluing**: a point next to the upper defect point is glued to one next
to the upper defect point, not to one next to the lower one. -/
theorem finrank_gluing_point (G : Sector.Gluing (sector {1 / 2}) (sector {-(1 / 2)}))
    (G' : Sector.Gluing (sector {1 / 2}) (sector {-(3 / 2)})) :
    Module.finrank ℂ G.space = 1 ∧ Module.finrank ℂ G'.space = 0 := by
  refine ⟨(finrank_gluing_sector G).trans (if_pos (Set.ext fun x => ?_)),
    (finrank_gluing_sector G').trans (if_neg fun h => ?_)⟩
  · show 1 - (x : ℝ) = 1 / 2 ↔ (x : ℝ) + -1 = -(1 / 2)
    constructor <;> intro h <;> linarith
  · have h' : (1 / 2 : ℝ) + -1 = -(3 / 2) := (Set.ext_iff.1 h ⟨1 / 2, by norm_num [gluingInterval],
      by norm_num [gluingInterval]⟩).1 (show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num)
    norm_num at h'

end Configurations

/-- The glued space of the vacuum sectors of `ℂ²` and of the identity defect is `ℂ²`. -/
def diagGluing : Sector.Gluing diagSector (lineSector ℂ) :=
  ⟨standard, lineRight diagSector.firstBimodule⟩

/-- Over scalars the gluing with the line changes nothing. -/
theorem finrank_diagGluing : Module.finrank ℂ diagGluing.space = 2 :=
  finrank_euclideanSpace_fin

/-- A fusion of defects exists. -/
theorem nonempty_fusion : Nonempty (BicolouredNet.Fusion diag lineDefect diag) := ⟨diagFusion⟩

/-- The identity defect of the trivial net is idempotent. -/
theorem nonempty_fusion_line : Nonempty (BicolouredNet.Fusion lineDefect lineDefect lineDefect) :=
  ⟨lineFusion⟩

/-- A space of operators on which the first factor acts through scalars alone. -/
theorem eq_smul_of_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : scalarAlgebra.Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (z : scalarAlgebra.Elements) : π z = coeff z • 1 := by
  have h : z = coeff z • 1 := eq_smul_one (show scalar.toStarSubalgebra from z)
  conv_lhs => rw [h]
  rw [map_smul, map_one]

/-- On the upper half the two defects of a fusion commute with one another. -/
theorem Fusion.commute {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (x : (D.alg BiInterval.standard.leftPart).Elements)
    (y : (E.alg BiInterval.standard.rightPart).Elements) :
    φ.left BiInterval.standard x * φ.right BiInterval.standard y =
      φ.right BiInterval.standard y * φ.left BiInterval.standard x := by
  obtain ⟨H, K, -, -, G, π, hπ, -, hl, hr⟩ := φ.realised
  refine hπ (G.product.ext_tmul fun ξ η => ?_)
  let a : H.space →L[ℂ] H.space := H.upper _ BiInterval.isUpper_leftPart x
  have ha : a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈
      G.std.boundedVectors H.firstBimodule := by
    refine StandardForm.mem_boundedVectors.2 fun z => ?_
    have h1 := StandardForm.mem_boundedVectors.1 ξ.2 z
    refine (ContinuousLinearMap.comp_assoc _ _ _).trans ?_
    refine (congrArg (fun T => a ∘L T) h1).trans ?_
    refine (ContinuousLinearMap.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun T => T ∘L (ξ.1 : G.std.space →L[ℂ] H.space))
      (H.firstBimodule.left_right_comm x z)).trans ?_
    exact ContinuousLinearMap.comp_assoc _ _ _
  rw [map_mul, map_mul]
  show π (φ.left _ x) (π (φ.right _ y) (G.product.tmul ξ η)) =
    π (φ.right _ y) (π (φ.left _ x) (G.product.tmul ξ η))
  rw [hr y ξ η, hl x ξ ⟨_, ha⟩ η rfl, hl x ξ ⟨_, ha⟩ _ rfl, hr y ⟨_, ha⟩ η]

/-- Over scalars the tensors on a unit vector multiply inner products. -/
theorem inner_tmul_vector {H : Sector diag diag} {K : Sector lineDefect lineDefect}
    (G : Sector.Gluing H K) {v : G.std.space} (hv : ‖v‖ = 1) (u u' : H.space) (η : K.space) :
    ⟪G.product.tmul (isScalar.vector G.std H.firstBimodule v u) η,
      G.product.tmul (isScalar.vector G.std H.firstBimodule v u') η⟫_ℂ =
        ⟪u, u'⟫_ℂ * ⟪η, η⟫_ℂ := by
  refine (isScalar.inner_tmul G.product hv _ _ η η).trans ?_
  show ⟪⟪v, v⟫_ℂ • u, ⟪v, v⟫_ℂ • u'⟫_ℂ * ⟪η, η⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K, hv]
  simp

/-- The scalars are not the fusion of `ℂ²` with the identity defect: `ℂ²` does not act faithfully
through scalars. -/
theorem isEmpty_fusion : IsEmpty (BicolouredNet.Fusion diag lineDefect lineDefect) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨H, K, hH, hK, G, π, -, -, hl, -⟩ := φ.realised
  set c := coeff (φ.left BiInterval.standard firstProjection) with hc
  obtain ⟨S, U, hU, -⟩ := hH
  have : Nontrivial (Net.trivial.alg gluingInterval).space := inferInstanceAs (Nontrivial ℂ)
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ : ∃ v : G.std.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one G.std
  obtain ⟨T, W, -, -⟩ := hK
  obtain ⟨w, hw⟩ : ∃ w : T.space, ‖w‖ = 1 := IsScalar.exists_norm_eq_one T
  have hw' : ⟪W w, W w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖W w‖ = 1 from (W.norm_map w).trans hw]
    simp
  have key : ∀ u : H.space,
      H.upper _ BiInterval.isUpper_leftPart firstProjection u = c • u := fun u => by
    let p : H.space →L[ℂ] H.space := H.upper _ BiInterval.isUpper_leftPart firstProjection
    refine ext_inner_left ℂ fun u' => ?_
    have h := hl firstProjection (isScalar.vector G.std H.firstBimodule v u)
      (isScalar.vector G.std H.firstBimodule v (p u)) (W w)
      (ContinuousLinearMap.ext fun z => (map_smul p _ _).symm)
    have h' := congrArg (fun t => ⟪G.product.tmul
      (isScalar.vector G.std H.firstBimodule v u') (W w), t⟫_ℂ) h
    replace h' := (congrArg (fun T : G.space →L[ℂ] G.space => ⟪G.product.tmul
      (isScalar.vector G.std H.firstBimodule v u') (W w),
        T (G.product.tmul (isScalar.vector G.std H.firstBimodule v u) (W w))⟫_ℂ)
      (eq_smul_of_scalar π (φ.left BiInterval.standard firstProjection))).symm.trans h'
    change ⟪_, c • G.product.tmul (isScalar.vector G.std H.firstBimodule v u) (W w)⟫_ℂ = _ at h'
    rw [inner_smul_right] at h'
    erw [inner_tmul_vector G hv, inner_tmul_vector G hv, hw', mul_one, mul_one] at h'
    rw [inner_smul_right]
    exact h'.symm
  have hstd : ∀ u : H.space,
      H.upper _ BiInterval.isUpper_standard firstProjection u = c • u := fun u => by
    rw [← key u]
    exact congrArg (fun T : H.space →L[ℂ] H.space => T u)
      (H.upper_incl BiInterval.isUpper_leftPart BiInterval.isUpper_standard le_rfl
        (by norm_num [BiInterval.standard, BiInterval.leftPart]) firstProjection)
  have hP : firstProjection = c • 1 := S.rep_injective <| ContinuousLinearMap.ext fun s => by
    refine U.injective ((hU firstProjection s).trans ((hstd (U s)).trans ?_))
    refine (U.map_smul c s).symm.trans (congrArg U ?_)
    have h1 : S.rep (c • (1 : diagAlgebra.Elements)) = c • 1 :=
      (map_smul S.rep c _).trans (congrArg (c • ·) (map_one S.rep))
    exact (congrArg (fun T : S.space →L[ℂ] S.space => T s) h1).symm
  refine swap_firstProjection_ne ?_
  rw [hP, map_smul, map_one]

/-- A fused defect is generated by its two parts: with `ℂ²` and the identity defect it is
commutative on the upper half. -/
theorem commute_of_fusion {F : BicolouredNet Net.trivial Net.trivial}
    (φ : BicolouredNet.Fusion diag lineDefect F) (x y : (F.alg BiInterval.standard).Elements) :
    x * y = y * x := by
  let M := F.alg BiInterval.standard
  let S : Set (M.space →L[ℂ] M.space) :=
    Set.range (fun x => (φ.left BiInterval.standard x).1) ∪
      Set.range fun y => (φ.right BiInterval.standard y).1
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · show ((φ.left BiInterval.standard).toStarAlgHom a *
          (φ.left BiInterval.standard).toStarAlgHom b : M.Elements).1 =
        ((φ.left BiInterval.standard).toStarAlgHom b *
          (φ.left BiInterval.standard).toStarAlgHom a : M.Elements).1
      rw [← map_mul, show a * b = b * a from isCommutative_diag a b, map_mul]
    · exact congrArg Subtype.val (Fusion.commute φ a b)
    · exact congrArg Subtype.val (Fusion.commute φ b a).symm
    · show (φ.right _ a).1 * (φ.right _ b).1 = _
      refine congrArg Subtype.val (?_ : (φ.right BiInterval.standard).toStarAlgHom a *
        (φ.right BiInterval.standard).toStarAlgHom b = _ * _)
      rw [← map_mul]
      exact (congrArg _ (scalarAlgebra_mul_comm a b)).trans (map_mul _ b a)
  have hcl : ∀ a ∈ S, star a ∈ S := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨star a,
        congrArg Subtype.val (map_star (φ.left BiInterval.standard).toStarAlgHom a)⟩
    · exact Or.inr ⟨star a,
        congrArg Subtype.val (map_star (φ.right BiInterval.standard).toStarAlgHom a)⟩
  have h1 : M.alg ≤ (generated S).commutant := (φ.generate _).2 fun a ha =>
    mem_commutant_generated_iff.2 fun b hb => ⟨hS _ hb _ ha, hS _ (hcl b hb) _ ha⟩
  have h2 : M.alg ≤ generated S := (φ.generate _).2 fun a ha => subset_generated S ha
  exact Subtype.ext ((mem_commutant_iff.1 (h1 y.2) x.1 (h2 x.2)) : x.1 * y.1 = y.1 * x.1)

/-- All operators on the plane are no fusion of `ℂ²` with the identity defect: they are not
generated by it. -/
theorem isEmpty_fusion_full : IsEmpty (BicolouredNet.Fusion diag lineDefect full) :=
  ⟨fun φ => Plane.first_mul_lift_ne (congrArg Subtype.val (commute_of_fusion φ
    ⟨Plane.first, mem_allOperators _⟩ ⟨Plane.lift, mem_allOperators _⟩))⟩

/-- A fusion of constant defects is constant along bicoloured intervals. -/
theorem left_eq_standard (φ : BicolouredNet.Fusion diag lineDefect diag) (I : BiInterval)
    (x : diagAlgebra.Elements) : φ.left I x = φ.left BiInterval.standard x := by
  let K : BiInterval := ⟨⟨min I.lo (-1), max I.hi 1,
    (min_le_right _ _).trans_lt ((by norm_num : (-1 : ℝ) < 1).trans_le (le_max_right _ _))⟩,
    (min_le_right _ _).trans_lt (by norm_num), zero_lt_one.trans_le (le_max_right _ _), true⟩
  have key : ∀ (J : BiInterval) (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi),
      φ.left K x = φ.left J x := fun J h₁ h₂ =>
    φ.left_natural (BiInterval.Emb.incl h₁ h₂) (BiInterval.Emb.incl h₁ le_rfl)
      (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x
  exact (key I (min_le_left _ _) (le_max_left _ _)).symm.trans
    (key BiInterval.standard (min_le_right _ _) (le_max_right _ _))

/-- The scalars are not the fusion of the identity defect with `ℂ²` either. -/
theorem isEmpty_fusion_symm : IsEmpty (BicolouredNet.Fusion lineDefect diag lineDefect) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨H, K, hH, ⟨T, W, hW, -⟩, G, π, -, -, -, hr⟩ := φ.realised
  set c := coeff (φ.right BiInterval.standard firstProjection)
  obtain ⟨S, U, -, -⟩ := hH
  have : Nontrivial (Net.trivial.alg gluingInterval).space := inferInstanceAs (Nontrivial ℂ)
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ : ∃ v : G.std.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one G.std
  obtain ⟨w, hw⟩ : ∃ w : S.space, ‖w‖ = 1 := IsScalar.exists_norm_eq_one S
  let ξ := isScalar.vector G.std H.firstBimodule v (U w)
  have key : ∀ η : K.space,
      K.upper _ BiInterval.isUpper_rightPart firstProjection η = c • η := fun η => by
    refine ext_inner_left ℂ fun η' => ?_
    have h := hr firstProjection ξ η
    replace h := (congrArg (fun A : G.space →L[ℂ] G.space => A (G.product.tmul ξ η))
      (eq_smul_of_scalar π (φ.right BiInterval.standard firstProjection))).symm.trans h
    have h' := congrArg (fun t => ⟪G.product.tmul ξ η', t⟫_ℂ) h
    change ⟪_, c • G.product.tmul ξ η⟫_ℂ = _ at h'
    rw [inner_smul_right] at h'
    erw [isScalar.inner_tmul G.product hv, isScalar.inner_tmul G.product hv] at h'
    have hu : ⟪(⟪v, v⟫_ℂ • (U w : H.space)), ⟪v, v⟫_ℂ • U w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, hv]
      simp [inner_self_eq_norm_sq_to_K, show ‖U w‖ = 1 from (U.norm_map w).trans hw]
    change c * (⟪_, _⟫_ℂ * _) = ⟪_, _⟫_ℂ * _ at h'
    erw [hu, one_mul, one_mul] at h'
    rw [inner_smul_right]
    exact h'.symm
  have hP : firstProjection = c • 1 := T.rep_injective <| ContinuousLinearMap.ext fun s => by
    refine W.injective ((hW firstProjection s).trans ?_)
    refine (congrArg (fun A : K.space →L[ℂ] K.space => A (W s))
      (K.upper_incl BiInterval.isUpper_rightPart BiInterval.isUpper_standard
        (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl firstProjection)).trans ?_
    refine (key (W s)).trans ((W.map_smul c s).symm.trans (congrArg W ?_))
    have h1 : T.rep (c • (1 : diagAlgebra.Elements)) = c • 1 :=
      (map_smul T.rep c _).trans (congrArg (c • ·) (map_one T.rep))
    exact (congrArg (fun A : T.space →L[ℂ] T.space => A s) h1).symm
  refine swap_firstProjection_ne ?_
  rw [hP, map_smul, map_one]

/-- A natural pair of maps into all operators on the plane, realised on the gluing of vacuum
sectors, does not make them the fusion of `ℂ²` with the identity defect: they are not generated. -/
theorem exists_realised_isEmpty_fusion :
    ∃ (D F : BicolouredNet Net.trivial Net.trivial)
      (l : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg)
      (r : ∀ I : BiInterval, NormalStarAlgHom ((BicolouredNet.identity Net.trivial).alg
          I.rightPart).alg
        (F.alg I).alg),
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
          ∀ x, l J (D.map f' x) = F.map f (l I x)) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
          ∀ x, r J ((BicolouredNet.identity Net.trivial).map f' x) = F.map f (r I x)) ∧
      (∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
        (g' : BiInterval.WhiteEmb J I.leftPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
          ∀ x, l I (D.white g' x) = F.white g x) ∧
      (∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
        (g' : BiInterval.BlackEmb J I.rightPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
          ∀ x, r I ((BicolouredNet.identity Net.trivial).black g' x) = F.black g x) ∧
      (∃ (H : Sector D D) (K : Sector (BicolouredNet.identity Net.trivial)
          (BicolouredNet.identity Net.trivial)),
        H.IsVacuum ∧ K.IsVacuum ∧ ∃ (G : Sector.Gluing H K)
          (π : (F.alg BiInterval.standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
          Function.Injective π ∧ IsNormalMap (fun x => π x) ∧
            (∀ x, G.ActsOnFirst (H.upper _ BiInterval.isUpper_leftPart x)
              (π (l BiInterval.standard x))) ∧
            ∀ y, G.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y)
              (π (r BiInterval.standard y))) ∧
      IsEmpty (BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) F) := by
  refine ⟨diag, full, fun _ => toFull, fun _ => unitHom SmallNets.planeAlg,
    fun _ _ _ x => Subtype.ext (transposePower_diag _ x).symm, fun f _ _ x => Subtype.ext ?_,
    fun _ _ _ _ => Subtype.ext rfl, fun _ _ _ _ => rfl,
    ⟨diagSector, lineSector ℂ, isVacuum_diagSector, isVacuum_lineSector,
      ⟨standard, lineRight _⟩, (allOperators Plane.Space).toStarSubalgebra.subtype,
      Subtype.val_injective, (NormalStarAlgHom.id SmallNets.planeAlg.alg).isNormal,
      fun x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
      fun y ξ η => (lineRight diagSector.firstBimodule).tmul_right y ξ η⟩,
    isEmpty_fusion_full⟩
  show coeff x • (1 : Plane.Space →L[ℂ] Plane.Space) =
    SmallNets.transposePower _ (coeff x • 1)
  rw [map_smul, SmallNets.transposePower_one]

/-- A natural character of the second defect does not make the scalars a fusion of the identity
defect with it: the second defect has to act on the second space. -/
theorem exists_character_isEmpty_fusion_symm :
    ∃ (D : BicolouredNet Net.trivial Net.trivial)
      (χ : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.rightPart).alg
        ((BicolouredNet.identity Net.trivial).alg I).alg),
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
          ∀ x, χ J (D.map f' x) = (BicolouredNet.identity Net.trivial).map f (χ I x)) ∧
      (∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
        (g' : BiInterval.BlackEmb J I.rightPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
          ∀ x, χ I (D.black g' x) = (BicolouredNet.identity Net.trivial).black g x) ∧
      (∃ (H : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
          (K : Sector D D),
        H.IsVacuum ∧ K.IsVacuum ∧ ∃ G : Sector.Gluing H K, Nontrivial G.space) ∧
      IsEmpty (BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) D
          (BicolouredNet.identity Net.trivial)) := by
  obtain ⟨P⟩ := standard.nonempty_relativeTensorProduct (lineSector ℂ).firstBimodule
    diagSector.secondBimodule
  refine ⟨diag, fun _ => character, fun _ _ _ _ => rfl, fun _ _ _ x => character_unitMap x,
    ⟨lineSector ℂ, diagSector, isVacuum_lineSector, isVacuum_diagSector, ⟨standard, P⟩, ?_⟩,
    isEmpty_fusion_symm⟩
  obtain ⟨v, hv⟩ : ∃ v : standard.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one standard
  let e : StandardForm.C2 := EuclideanSpace.single 0 1
  refine ⟨P.tmul (isScalar.vector standard _ v (1 : ℂ)) e, 0, fun h0 => ?_⟩
  have h1 := (isScalar.inner_tmul P hv (isScalar.vector standard _ v (1 : ℂ))
    (isScalar.vector standard _ v (1 : ℂ)) e e).symm.trans (inner_self_eq_zero.2 h0)
  change ⟪⟪v, v⟫_ℂ • (1 : ℂ), ⟪v, v⟫_ℂ • (1 : ℂ)⟫_ℂ * ⟪e, e⟫_ℂ = 0 at h1
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, hv] at h1
  simp [e] at h1

/-- A fusion is determined on every bicoloured interval by its value on the upper half: the
exchange of coordinates cannot be put in on the reversed one alone. -/
theorem exists_iso_fusion_left_ne :
    ∃ (D F : BicolouredNet Net.trivial Net.trivial)
      (φ : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) F)
          (α : DefectIso D D),
      ∀ φ' : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) F,
        (∀ x, φ'.left BiInterval.standard x = φ.left BiInterval.standard x) →
          ∃ x, φ'.left BiInterval.standard.reverse x ≠
            φ.left BiInterval.standard.reverse (α.hom _ x) :=
  ⟨diag, diag, diagFusion, swapIso.over, fun φ' h => ⟨firstProjection, fun e =>
    swap_firstProjection_ne (show swap.toStarAlgHom firstProjection = firstProjection from
      e.symm.trans ((left_eq_standard φ' BiInterval.standard.reverse firstProjection).trans
        (h firstProjection)))⟩⟩

/-- A natural character of a defect between trivial nets does not make the scalars its fusion with
the identity defect: the first defect has to act on the first space. -/
theorem exists_character_isEmpty_fusion :
    ∃ (D : BicolouredNet Net.trivial Net.trivial)
      (χ : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg
        ((BicolouredNet.identity Net.trivial).alg I).alg),
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
          ∀ x, χ J (D.map f' x) = (BicolouredNet.identity Net.trivial).map f (χ I x)) ∧
      (∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
        (g' : BiInterval.WhiteEmb J I.leftPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
          ∀ x, χ I (D.white g' x) = (BicolouredNet.identity Net.trivial).white g x) ∧
      (∃ (H : Sector D D) (K : Sector (BicolouredNet.identity Net.trivial)
          (BicolouredNet.identity Net.trivial)),
        H.IsVacuum ∧ K.IsVacuum ∧ ∃ G : Sector.Gluing H K, Nontrivial G.space) ∧
      IsEmpty (BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial)
          (BicolouredNet.identity Net.trivial)) :=
  ⟨diag, fun _ => character, fun _ _ _ _ => rfl, fun _ _ _ x => character_unitMap x,
    ⟨diagSector, lineSector ℂ, isVacuum_diagSector, isVacuum_lineSector, diagGluing,
      Module.nontrivial_of_finrank_pos (R := ℂ) (finrank_diagGluing.symm ▸ two_pos)⟩,
    isEmpty_fusion⟩

/-- A fusion of the identity defect of the trivial net with itself is not zero: the vacuum sectors
are lines, and so is their fusion. -/
theorem nontrivial_fusion_line {F : BicolouredNet Net.trivial Net.trivial}
    (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial)
        (BicolouredNet.identity Net.trivial) F) :
    Nontrivial (F.alg BiInterval.standard).Elements := by
  obtain ⟨H, K, hH, hK, G, π, -, -, -, -⟩ := φ.realised
  have : Nontrivial (Net.trivial.alg gluingInterval).space := inferInstanceAs (Nontrivial ℂ)
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ : ∃ v : G.std.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one G.std
  obtain ⟨S, U, -, -⟩ := hH
  obtain ⟨T, W, -, -⟩ := hK
  obtain ⟨u, hu⟩ : ∃ u : S.space, ‖u‖ = 1 := IsScalar.exists_norm_eq_one S
  obtain ⟨w, hw⟩ : ∃ w : T.space, ‖w‖ = 1 := IsScalar.exists_norm_eq_one T
  let t := G.product.tmul (isScalar.vector G.std H.firstBimodule v (U u)) (W w)
  have hu' : ⟪U u, U u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖U u‖ = 1 from (U.norm_map u).trans hu]
    simp
  have hw' : ⟪W w, W w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖W w‖ = 1 from (W.norm_map w).trans hw]
    simp
  have hv' : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have ht : ⟪t, t⟫_ℂ = 1 := by
    refine (isScalar.inner_tmul G.product hv _ _ (W w) (W w)).trans ?_
    show ⟪⟪v, v⟫_ℂ • U u, ⟪v, v⟫_ℂ • U u⟫_ℂ * ⟪W w, W w⟫_ℂ = 1
    rw [hv', one_smul]
    exact (congrArg₂ (· * ·) hu' hw').trans (one_mul 1)
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' : (1 : G.space →L[ℂ] G.space) = 0 :=
    (map_one π).symm.trans ((congrArg π h).trans (map_zero π))
  rw [show t = 0 from congrArg (fun A : G.space →L[ℂ] G.space => A t) h', inner_zero_left] at ht
  exact zero_ne_one ht

/-- The identity reassociates three copies of the identity defect. -/
theorem isAssociator_refl : BicolouredNet.IsAssociator diagFusion diagFusion lineFusion diagFusion
    (DefectIso.refl diag) := fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Where three defects have an associator, not every automorphism of the fused defect is one:
over the trivial net the exchange of the coordinates of `ℂ²` is none. -/
theorem exists_not_isAssociator :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (α β : DefectIso D D)
      (φ : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) D)
      (ψ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial)
          (BicolouredNet.identity Net.trivial)
        (BicolouredNet.identity Net.trivial)),
      BicolouredNet.IsAssociator φ φ ψ φ α ∧ ¬ BicolouredNet.IsAssociator φ φ ψ φ β :=
  ⟨diag, (DefectIso.refl diag), swapIso.over, diagFusion, lineFusion, isAssociator_refl,
    fun h => swap_firstProjection_ne ((h BiInterval.standard).1 firstProjection)⟩

/-- A function that is the identity near `0`, cut off there and continued by the identity on one
side, is smooth and immersive. -/
theorem contDiff_glue {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {δ : ℝ} (hδ : 0 < δ)
    (hid : ∀ t, |t| < δ → F t = t) (side : Bool) :
    let G : ℝ → ℝ := fun t => if (if side then t ≤ 0 else 0 ≤ t) then t else F t
    ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ t, deriv G t = 1 ∨ (¬ (if side then t ≤ 0 else 0 ≤ t)) ∧ deriv G t = deriv F t := by
  intro G
  have hnear : ∀ t : ℝ, G =ᶠ[nhds t] id ∨
      (¬ (if side then t ≤ 0 else 0 ≤ t)) ∧ G =ᶠ[nhds t] F := by
    intro t
    by_cases h : if side then t ≤ 0 else 0 ≤ t
    · refine Or.inl ?_
      filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
      by_cases hu' : if side then u ≤ 0 else 0 ≤ u
      · exact if_pos hu'
      · show G u = u
        refine (if_neg hu').trans (hid u ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        cases side <;> simp only [if_true, Bool.false_eq_true, if_false, not_le] at h hu' <;>
          rw [abs_lt] <;> constructor <;> linarith
    · refine Or.inr ⟨h, ?_⟩
      have ho : IsOpen {u : ℝ | ¬ if side then u ≤ 0 else 0 ≤ u} := by
        cases side
        · simp only [Bool.false_eq_true, if_false, not_le]
          exact isOpen_Iio
        · simp only [if_true, not_le]
          exact isOpen_Ioi
      filter_upwards [ho.mem_nhds h] with u hu using if_neg hu
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_⟩
  · rcases hnear t with h | ⟨-, h⟩
    · exact contDiffAt_id.congr_of_eventuallyEq h
    · exact hF.contDiffAt.congr_of_eventuallyEq h
  · rcases hnear t with h | ⟨h', h⟩
    · exact Or.inl (h.deriv_eq.trans (deriv_id t))
    · exact Or.inr ⟨h', h.deriv_eq⟩

/-- An extension of an embedding that is the identity near `0`. -/
theorem exists_extension_id {I J : BiInterval} (f : BiInterval.Emb I J) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ x : I.toInterval.carrier, F x = f.toFun x ∧
      deriv F x ≠ 0) ∧ ∃ δ > (0 : ℝ), ∀ t, |t| < δ → F t = t := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  obtain ⟨ε, hε, hid⟩ := f.eq_self_near
  refine ⟨F, hF, hf, min ε (min (-I.lo) I.hi),
    lt_min hε (lt_min (neg_pos.2 I.lo_neg) I.hi_pos), fun t ht => ?_⟩
  have h1 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at h1 h2
  have hm : t ∈ I.toInterval.carrier := ⟨by linarith, h2.2.le⟩
  rw [(hf ⟨t, hm⟩).1, hid ⟨t, hm⟩ (ht.trans_le (min_le_left _ _))]

/-- Every embedding of bicoloured intervals has a continuation to the right parts. -/
theorem exists_isRightContinuation {I J : BiInterval} (f : BiInterval.Emb I J) :
    ∃ f', BiInterval.IsRightContinuation f f' := by
  obtain ⟨F, hF, hf, δ, hδ, hid⟩ := exists_extension_id f
  obtain ⟨hG, hd⟩ := contDiff_glue hF hδ hid true
  simp only [if_true] at hG hd
  set G : ℝ → ℝ := fun t => if t ≤ 0 then t else F t with hGdef
  have hin : ∀ x ∈ I.rightPart.toInterval.carrier, 0 < x → x ∈ I.toInterval.carrier :=
    fun x hx h => ⟨I.lo_neg.le.trans h.le, hx.2⟩
  have hmap : ∀ x ∈ I.rightPart.toInterval.carrier, G x ∈ J.rightPart.toInterval.carrier := by
    intro x hx
    by_cases h : x ≤ 0
    · rw [hGdef]
      simp only [if_pos h]
      exact ⟨hx.1, h.trans J.hi_pos.le⟩
    · have hm := hin x hx (not_le.1 h)
      rw [hGdef]
      simp only [if_neg h]
      rw [(hf ⟨x, hm⟩).1]
      have h0 := f.apply_pos (x := ⟨x, hm⟩) (not_le.1 h)
      exact ⟨le_trans (by show -(1 / 3 : ℝ) ≤ 0; norm_num) h0.le, (f.toFun ⟨x, hm⟩).2.2⟩
  refine ⟨⟨Interval.Emb.ofFun G hG (fun x hx => ?_) hmap, δ, hδ, fun x hx => ?_⟩,
    fun x' => ⟨fun h => if_pos h, fun x hxx hx0 => ?_⟩⟩
  · rcases hd x with h | ⟨h', h⟩
    · rw [h]
      exact one_ne_zero
    · rw [h]
      exact (hf ⟨x, hin x hx (not_le.1 h')⟩).2
  · show G x = x
    by_cases h : (x : ℝ) ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (hid _ hx)
  · show G x' = f.toFun x
    rw [← hxx]
    by_cases h : (x : ℝ) ≤ 0
    · have h0 : (x : ℝ) = 0 := le_antisymm h hx0
      show (if (x : ℝ) ≤ 0 then (x : ℝ) else F x) = _
      rw [if_pos h, ← (hf x).1, hid _ (by simpa [h0] using hδ)]
    · show (if (x : ℝ) ≤ 0 then (x : ℝ) else F x) = _
      rw [if_neg h, (hf x).1]

/-- Every embedding of bicoloured intervals has a continuation to the left parts. -/
theorem exists_isLeftContinuation {I J : BiInterval} (f : BiInterval.Emb I J) :
    ∃ f', BiInterval.IsLeftContinuation f f' := by
  obtain ⟨F, hF, hf, δ, hδ, hid⟩ := exists_extension_id f
  obtain ⟨hG, hd⟩ := contDiff_glue hF hδ hid false
  simp only [Bool.false_eq_true, if_false] at hG hd
  set G : ℝ → ℝ := fun t => if 0 ≤ t then t else F t with hGdef
  have hin : ∀ x ∈ I.leftPart.toInterval.carrier, x < 0 → x ∈ I.toInterval.carrier :=
    fun x hx h => ⟨hx.1, h.le.trans I.hi_pos.le⟩
  have hmap : ∀ x ∈ I.leftPart.toInterval.carrier, G x ∈ J.leftPart.toInterval.carrier := by
    intro x hx
    by_cases h : 0 ≤ x
    · rw [hGdef]
      simp only [if_pos h]
      exact ⟨J.lo_neg.le.trans h, hx.2⟩
    · have hm := hin x hx (not_le.1 h)
      rw [hGdef]
      simp only [if_neg h]
      rw [(hf ⟨x, hm⟩).1]
      have h0 := f.apply_neg (x := ⟨x, hm⟩) (not_le.1 h)
      exact ⟨(f.toFun ⟨x, hm⟩).2.1, le_trans h0.le (by show (0 : ℝ) ≤ 1 / 3; norm_num)⟩
  refine ⟨⟨Interval.Emb.ofFun G hG (fun x hx => ?_) hmap, δ, hδ, fun x hx => ?_⟩,
    fun x' => ⟨fun h => if_pos h, fun x hxx hx0 => ?_⟩⟩
  · rcases hd x with h | ⟨h', h⟩
    · rw [h]
      exact one_ne_zero
    · rw [h]
      exact (hf ⟨x, hin x hx (not_le.1 h')⟩).2
  · show G x = x
    by_cases h : 0 ≤ (x : ℝ)
    · exact if_pos h
    · exact (if_neg h).trans (hid _ hx)
  · show G x' = f.toFun x
    rw [← hxx]
    by_cases h : 0 ≤ (x : ℝ)
    · have h0 : (x : ℝ) = 0 := le_antisymm hx0 h
      show (if 0 ≤ (x : ℝ) then (x : ℝ) else F x) = _
      rw [if_pos h, ← (hf x).1, hid _ (by simpa [h0] using hδ)]
    · show (if 0 ≤ (x : ℝ) then (x : ℝ) else F x) = _
      rw [if_neg h, (hf x).1]

/-- Two intertwiners have one fused map between given fusions. -/
theorem existsUnique_fusedMap {D E : BicolouredNet A B} {D' E' : BicolouredNet B C}
    {H H' : Sector D E} {K K' : Sector D' E'} (f : Sector.Hom H H') (g : Sector.Hom K K')
    (G : Sector.Gluing H K)
    (R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule) :
    ∃! T, Sector.Gluing.IsFusedMap f g G R T := by
  obtain ⟨Q⟩ := G.std.nonempty_relativeTensorProduct H'.firstBimodule K.secondBimodule
  have hf : ∀ y, f.toCLM ∘L (H.firstBimodule.right y).unop =
      (H'.firstBimodule.right y).unop ∘L f.toCLM := fun y => f.comm_black _ _ _
  have hg : ∀ n, g.toCLM ∘L K.secondBimodule.left n = K'.secondBimodule.left n ∘L g.toCLM :=
    fun n => g.comm_white _ _ _
  refine ⟨Q.mapSecond R g.toCLM hg ∘L G.product.mapFirst Q f.toCLM hf, fun ξ ξ' η h => ?_,
    fun T hT => G.product.ext_tmul fun ξ η => ?_⟩
  · exact ((congrArg _ (G.product.mapFirst_tmul Q _ hf ξ η)).trans
      (Q.mapSecond_tmul R _ hg _ η)).trans
        (congrArg (fun z => R.tmul z (g.toCLM η)) (Subtype.ext h.symm))
  · exact (hT ξ _ η rfl).trans ((congrArg _ (G.product.mapFirst_tmul Q _ hf ξ η)).trans
      (Q.mapSecond_tmul R _ hg _ η)).symm

/-- Fused identities are the identity. -/
theorem isFusedMap_id {D E : BicolouredNet A B} {D' E' : BicolouredNet B C} {H : Sector D E}
    {K : Sector D' E'} {f : Sector.Hom H H} {g : Sector.Hom K K} (hf : f.toCLM = .id ℂ _)
    (hg : g.toCLM = .id ℂ _) (G : Sector.Gluing H K) :
    Sector.Gluing.IsFusedMap f g G G.product (.id ℂ _) := fun ξ ξ' η h => by
  show G.product.tmul ξ η = _
  rw [hg]
  exact congrArg (fun z => G.product.tmul z η) (Subtype.ext (h.trans
    (congrArg (fun u => u ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) hf)).symm)

/-- Fused maps compose. -/
theorem isFusedMap_comp {D E : BicolouredNet A B} {D' E' : BicolouredNet B C}
    {H H' H'' : Sector D E} {K K' K'' : Sector D' E'} {f : Sector.Hom H H'} {g : Sector.Hom K K'}
    {f' : Sector.Hom H' H''} {g' : Sector.Hom K' K''} {f'' : Sector.Hom H H''}
    {g'' : Sector.Hom K K''} (hf : f''.toCLM = f'.toCLM ∘L f.toCLM)
    (hg : g''.toCLM = g'.toCLM ∘L g.toCLM) {G : Sector.Gluing H K}
    {R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule}
    {R' : RelativeTensorProduct G.std H''.firstBimodule K''.secondBimodule}
    {T : G.space →L[ℂ] R.toBimodule.space} {T' : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (h : Sector.Gluing.IsFusedMap f g G R T)
    (h' : Sector.Gluing.IsFusedMap f' g' ⟨G.std, R⟩ R' T') :
    Sector.Gluing.IsFusedMap f'' g'' G R' (T' ∘L T) := fun ξ ξ'' η hξ => by
  have hc : ∀ y, f.toCLM ∘L (H.firstBimodule.right y).unop =
      (H'.firstBimodule.right y).unop ∘L f.toCLM := fun y => f.comm_black _ _ _
  refine (congrArg T' (h ξ (G.std.boundedVectorsComp f.toCLM hc ξ) η rfl)).trans
    ((h' _ ξ'' _ ((hξ.trans ?_).trans (ContinuousLinearMap.comp_assoc _ _ _))).trans ?_)
  · exact congrArg (fun u => u ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) hf
  · exact congrArg (fun u => R'.tmul ξ'' (u η)) hg.symm

section Horizontal

open FieldTheoryResults.ConformalNets

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁}
  {K : Sector D₂ E₂} {L L' : Sector F₁ F₂}

/-- A horizontal fusion is a sector that some unitary identifies with one. -/
theorem isHorizontalFusion_iff_exists_unitary : Sector.IsHorizontalFusion φ ψ H K L ↔
    ∃ (G : Sector.Gluing H K) (U : G.space ≃ₗᵢ[ℂ] L.space), IsHorizontalFusionUnitary φ ψ L G U :=
  ⟨fun ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩, fun ⟨G, U, h⟩ =>
    ⟨G, U, h.white, h.black, h.upper_first, h.upper_second, h.lower_first, h.lower_second⟩⟩

/-- **Any gluing will do**: a horizontal fusion is realised on every Connes fusion of the two
sectors over the gluing interval. -/
theorem exists_unitary_of_gluing (h : Sector.IsHorizontalFusion φ ψ H K L)
    (G : Sector.Gluing H K) : ∃ U, IsHorizontalFusionUnitary φ ψ L G U := by
  obtain ⟨G', U, h⟩ := isHorizontalFusion_iff_exists_unitary.1 h
  obtain ⟨e, he₁, he₂⟩ := G'.exists_transport_both G (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  exact ⟨e.symm.trans U, fun J hJ x => he₁ _ _ _ (fun _ => rfl) (h.white J hJ x),
    fun J hJ y => he₂ _ _ _ (fun _ => rfl) (h.black J hJ y),
    fun I hI x => he₁ _ _ _ (fun _ => rfl) (h.upper_first I hI x),
    fun I hI y => he₂ _ _ _ (fun _ => rfl) (h.upper_second I hI y),
    fun I hI x => he₁ _ _ _ (fun _ => rfl) (h.lower_first I hI x),
    fun I hI y => he₂ _ _ _ (fun _ => rfl) (h.lower_second I hI y)⟩

/-- **The two sectors determine their horizontal fusion**, over all nets: two of them are isomorphic
by a unitary that commutes with all intervals of the circle. -/
theorem exists_hom_of_isHorizontalFusion (h : Sector.IsHorizontalFusion φ ψ H K L)
    (h' : Sector.IsHorizontalFusion φ ψ H K L') :
    ∃ (f : Sector.Hom L L') (V : L.space ≃ₗᵢ[ℂ] L'.space), ∀ v, f.toCLM v = V v := by
  obtain ⟨G, U, hU⟩ := isHorizontalFusion_iff_exists_unitary.1 h
  obtain ⟨U', hU'⟩ := exists_unitary_of_gluing h' G
  obtain ⟨f, hf⟩ := FurtherNotions.ConformalNets.exists_horizontalComparison hU hU'
  exact ⟨f, U.symm.trans U', fun v =>
    (congrArg f.toCLM (U.apply_symm_apply v)).symm.trans (hf (U.symm v))⟩

/-- The two halves of the circle act alike on two horizontal fusions. -/
theorem exists_unitary_of_isHorizontalFusion (h : Sector.IsHorizontalFusion φ ψ H K L)
    (h' : Sector.IsHorizontalFusion φ ψ H K L') :
    ∃ V : L.space ≃ₗᵢ[ℂ] L'.space,
      (∀ x v, V (L.upper _ BiInterval.isUpper_standard x v) =
        L'.upper _ BiInterval.isUpper_standard x (V v)) ∧
      ∀ y v, V (L.lower _ BiInterval.isLower_standard_reverse y v) =
        L'.lower _ BiInterval.isLower_standard_reverse y (V v) := by
  obtain ⟨f, V, hV⟩ := exists_hom_of_isHorizontalFusion h h'
  have key : ∀ (S : L.space →L[ℂ] L.space) (S' : L'.space →L[ℂ] L'.space),
      f.toCLM ∘L S = S' ∘L f.toCLM → ∀ v, V (S v) = S' (V v) := fun S S' e v =>
    (hV (S v)).symm.trans ((DFunLike.congr_fun e v).trans (congrArg S' (hV v)))
  exact ⟨V, fun x => key _ _ (f.comm_upper _ _ x), fun y => key _ _ (f.comm_lower _ _ y)⟩

end Horizontal

section Defects

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F F' : BicolouredNet A C}

/-- **Two defects between conformal nets have a fusion**: on every interval around the upper defect
point it is the algebra that the two generate on the fusion of their vacuum sectors. -/
theorem exists_fusion_of_vacuum (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hD : D.IsDefect) (hE : E.IsDefect) {H : Sector D D} {K : Sector E E} (hH : H.IsVacuum)
    (hK : K.IsVacuum) (G : Sector.Gluing H K) :
    ∃ (F : BicolouredNet A C) (φ : BicolouredNet.Fusion D E F), ∀ I (hI : I.IsUpper),
      ∃ π : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space), Function.Injective π ∧
        (∀ x, G.ActsOnFirst (H.upper _ hI.leftPart x) (π (φ.left I x))) ∧
        (∀ y, G.ActsOnSecond (K.upper _ hI.rightPart y) (π (φ.right I y))) ∧
        Set.range π = Set.centralizer (Set.centralizer
          (Set.range (fun x => π (φ.left I x)) ∪ Set.range fun y => π (φ.right I y))) :=
  Checks.ComposedDefect.exists_fusion_composedDefect hA hB hC hD hE hH hK G

/-- **The fusion of two defects is unique** up to exactly one isomorphism that matches both. -/
theorem existsUnique_iso_of_fusion (hB : B.IsConformal) (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D E F') :
    ∃! κ : DefectIso F F', ∀ I, (∀ x, κ.hom I (φ.left I x) = φ'.left I x) ∧
      ∀ y, κ.hom I (φ.right I y) = φ'.right I y :=
  FieldTheoryResults.ConformalNets.exists_fusedHom hB φ φ' (DefectIso.refl D)
    (DefectIso.refl E)

/-- **The identity defect is a unit of fusion**: fused with it from the left, a defect becomes
itself, read on intervals with a white segment put in. -/
theorem nonempty_identity_fusion (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ H : Sector D D, H.IsVacuum) :
    Nonempty (BicolouredNet.Fusion (BicolouredNet.identity A) D (D.padded unitGap 0)) :=
  ⟨BicolouredNet.leftUnitFusion hA hD hV⟩

end Defects

section Families

open FurtherNotions.ConformalNets

variable {ι W W' : Type} [DecidableEq ι]

/-- The points of the identity defect of the constant net `ℂ^ι`. -/
def familyPoint (k : ι) : DefectPoint (BicolouredNet.identity (constantNet ι)) :=
  (constantPoint k).identity

/-- A family of Hilbert spaces over `ι` with a basis `W`, as a sector over the constant net
`ℂ^ι`. -/
def familySector (w : W → ι) :
    Sector (BicolouredNet.identity (constantNet ι)) (BicolouredNet.identity (constantNet ι)) :=
  pointSector (fun k => familyPoint (w k)) (fun k => familyPoint (w k)) (fun _ => rfl) fun _ => rfl

variable (ι) in
/-- The identity defect of the constant net `ℂ^ι` is idempotent. -/
def familyFusion : BicolouredNet.Fusion (BicolouredNet.identity (constantNet ι))
    (BicolouredNet.identity (constantNet ι)) (BicolouredNet.identity (constantNet ι)) where
  left _ := NormalStarAlgHom.id _
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  realised := by
    have hid : IsPointDefect (familyPoint : ι → _) := isPointNet_constantPoint.identity
    have hR : IsFibreProduct (id : ι → ι) id id id :=
      ⟨fun _ => rfl, fun w w' h => ⟨w, ⟨rfl, h⟩, fun _ hr => hr.1⟩⟩
    refine ⟨familySector id, familySector id, isVacuum_pointSector hid, isVacuum_pointSector hid,
      pointGluing isPointNet_constantPoint _ _ _ _ (fun _ => rfl) (fun _ => rfl) hR,
      multiply SubsetNet.value, isCoordinates_value.standard.rep_injective,
      isNormalMap_multiply isCoordinates_value.normal, fun x => ?_, fun y => ?_⟩
    · exact actsOnFirst_pointGluing isPointNet_constantPoint _ _ _ _ (fun _ => rfl) (fun _ => rfl)
        hR (fun v w => multiply_apply _ x v w) fun v r => multiply_apply _ _ v r
    · exact actsOnSecond_pointGluing isPointNet_constantPoint _ _ _ _ (fun _ => rfl) (fun _ => rfl)
        hR (fun v w => multiply_apply _ y v w) fun v r => multiply_apply _ _ v r

/-- **Over the constant net `ℂ^ι` horizontal fusion is the tensor product of the fibres.** -/
theorem isHorizontalFusion_familySector (w : W → ι) (w' : W' → ι) :
    Sector.IsHorizontalFusion (familyFusion ι) (familyFusion ι) (familySector w) (familySector w')
      (familySector fun r : {r : W × W' // w r.1 = w' r.2} => w r.1.1) :=
  isHorizontalFusion_pointSector isPointNet_constantPoint _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (isFibreProduct_subtype w w')
    (fun r => ⟨fun _ _ => rfl, fun _ y => congrArg (fun k => SubsetNet.value k y) r.2⟩)
    (fun r => ⟨fun _ _ => rfl, fun _ y => congrArg (fun k => SubsetNet.value k y) r.2⟩) _ _

/-- Its dimension is the sum over `ι` of the products of the dimensions. -/
theorem finrank_of_isHorizontalFusion [Fintype W] [Fintype W'] {w : W → ι} {w' : W' → ι}
    {L : Sector (BicolouredNet.identity (constantNet ι)) (BicolouredNet.identity (constantNet ι))}
    (h : Sector.IsHorizontalFusion (familyFusion ι) (familyFusion ι) (familySector w)
      (familySector w') L) :
    Module.finrank ℂ L.space = Fintype.card {r : W × W' // w r.1 = w' r.2} := by
  obtain ⟨V, -, -⟩ := exists_unitary_of_isHorizontalFusion h (isHorizontalFusion_familySector w w')
  refine (V.toLinearEquiv.trans
    (lpPiLpₗᵢ (fun _ : {r : W × W' // w r.1 = w' r.2} => ℂ) ℂ).toLinearEquiv).finrank_eq.trans ?_
  exact finrank_euclideanSpace

section Functions

variable [DecidableEq W] [DecidableEq W']

/-- The functions on a set over `ι`, as a defect of the constant net `ℂ^ι`. -/
def familyDefect (w : W → ι) : BicolouredNet (constantNet ι) (constantNet ι) :=
  functionDefect (fun k => constantPoint (w k)) fun k => constantPoint (w k)

/-- **Over the constant net `ℂ^ι` the functions on two sets fuse to those on the fibre product.** -/
theorem nonempty_fusion_familyDefect (w : W → ι) (w' : W' → ι) :
    Nonempty (BicolouredNet.Fusion (familyDefect w) (familyDefect w')
      (familyDefect fun r : {r : W × W' // w r.1 = w' r.2} => w r.1.1)) :=
  ⟨functionFusion (isPointDefect_functionPoint _ _) (isPointDefect_functionPoint _ _)
    isPointNet_constantPoint (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype w w')
    (fun _ => rfl) fun r => congrArg constantPoint r.2.symm⟩

/-- The bounded functions on a finite set. -/
theorem finrank_subsetNet_alg [Fintype W] :
    Module.finrank ℂ (SubsetNet.alg W).Elements = Fintype.card W := by
  let f : (SubsetNet.alg W).Elements →ₗ[ℂ] (W → ℂ) :=
    LinearMap.pi fun r => (SubsetNet.value r).toAlgHom.toLinearMap
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => isCoordinates_value.ext fun r => congrFun h r, fun c => ?_⟩
    obtain ⟨x, hx⟩ := isCoordinates_value.exists_eq c (∑ r, ‖c r‖) fun r =>
      Finset.single_le_sum (f := fun r => ‖c r‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ r)
    exact ⟨x, funext hx⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ)

/-- Every fusion of the functions on two finite sets has the dimension of the fibre product, over a
point the product of the two dimensions: `ℂ²` fused with `ℂ²` is `ℂ⁴`. -/
theorem finrank_of_fusion [Countable ι] [Fintype W] [Fintype W'] {w : W → ι} {w' : W' → ι}
    {F : BicolouredNet (constantNet ι) (constantNet ι)}
    (φ : BicolouredNet.Fusion (familyDefect w) (familyDefect w') F) (I : BiInterval) :
    Module.finrank ℂ (F.alg I).Elements = Fintype.card {r : W × W' // w r.1 = w' r.2} := by
  obtain ⟨ψ⟩ := nonempty_fusion_familyDefect w w'
  obtain ⟨κ, -, -⟩ := existsUnique_iso_of_fusion isConformal_constantNet ψ φ
  exact (LinearEquiv.ofBijective (κ.hom I).toStarAlgHom.toAlgHom.toLinearMap
    (κ.bijective I)).finrank_eq.symm.trans finrank_subsetNet_alg

end Functions

/-- Over the constant net `ℂ^ι` the identity reassociates three copies of the identity defect. -/
theorem isAssociator_family : BicolouredNet.IsAssociator (familyFusion ι) (familyFusion ι)
    (familyFusion ι) (familyFusion ι) (DefectIso.refl _) :=
  fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Families

section Twisted

open FurtherNotions.ConformalNets.VacuumPresentations

/-- The vacuum sectors of `ℂ²` and of the identity defect fuse horizontally to the vacuum sector
of `ℂ²`. -/
theorem isHorizontalFusion_diag :
    Sector.IsHorizontalFusion diagFusion diagFusion diagSector (lineSector ℂ) diagSector := by
  have h₁ : ∀ x, diagGluing.ActsOnFirst x x := fun x ξ ξ' η h =>
    (x.map_smul (show ℂ from η) (value ξ)).trans
      (congrArg ((show ℂ from η) • ·) (DFunLike.congr_fun h (1 : ℂ)).symm)
  have h₂ : ∀ y, diagGluing.ActsOnSecond (act ℂ y) (diagRep (unitMap diagAlgebra y)) :=
    fun y ξ η => (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
      T (diagGluing.product.tmul ξ η)) (rep_unitMap diagRep y)).trans
        (diagGluing.product.tmul_right y ξ η)
  exact ⟨diagGluing, LinearIsometryEquiv.refl ℂ _, fun _ _ _ => h₁ _,
    fun _ _ y ξ η => diagGluing.product.tmul_right y ξ η, fun _ _ _ => h₁ _, fun _ _ => h₂,
    fun _ _ _ => h₁ _, fun _ _ => h₂⟩

/-- The vacuum sectors of the identity defect and of `ℂ²` fuse horizontally to the vacuum sector
of `ℂ²`. -/
theorem isHorizontalFusion_line_diag :
    Sector.IsHorizontalFusion fusionDiag fusionDiag (lineSector ℂ) diagSector diagSector := by
  let G : Sector.Gluing (lineSector ℂ) diagSector := ⟨standard, lineLeft _⟩
  have h₁ : ∀ x, G.ActsOnFirst (act ℂ x) (diagRep (unitMap diagAlgebra x)) :=
    fun x ξ ξ' η h => (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
      T (G.product.tmul ξ η)) (rep_unitMap diagRep x)).trans (G.product.left_tmul x ξ ξ' η h)
  have h₂ : ∀ y : StandardForm.C2 →L[ℂ] StandardForm.C2, G.ActsOnSecond y y :=
    fun y ξ η => map_smul y (show ℂ from value ξ) (show StandardForm.C2 from η)
  exact ⟨G, LinearIsometryEquiv.refl ℂ _, fun _ _ x ξ ξ' η h => G.product.left_tmul x ξ ξ' η h,
    fun _ _ _ => h₂ _, fun _ _ => h₁, fun _ _ _ => h₂ _, fun _ _ => h₁, fun _ _ _ => h₂ _⟩

/-- When the vacuum sector of `ℂ²` is a horizontal fusion, it is none with the coordinates
exchanged on one side. -/
theorem not_isHorizontalFusion_swap {D₁ E₁ D₂ E₂ : BicolouredNet Net.trivial Net.trivial}
    {φ : BicolouredNet.Fusion D₁ D₂ diag} {ψ : BicolouredNet.Fusion E₁ E₂ diag} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} (h : Sector.IsHorizontalFusion φ ψ H K diagSector) :
    ¬ Sector.IsHorizontalFusion φ ψ H K (diagSector.congrUpper swapIso.over) ∧
      ¬ Sector.IsHorizontalFusion φ ψ H K (diagSector.congrLower swapIso.over) := by
  have key : ∀ V : StandardForm.C2 ≃ₗᵢ[ℂ] StandardForm.C2, ¬ ∀ v : StandardForm.C2,
      diagRep (swap.toStarAlgHom firstProjection) (V v) = diagRep firstProjection (V v) := by
    refine fun V hV => swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
    obtain ⟨u, rfl⟩ := V.surjective v
    exact hV u
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨V, hu, hl⟩ := exists_unitary_of_isHorizontalFusion h h'
    exact key V fun v => (hu firstProjection v).symm.trans (hl firstProjection v)
  · obtain ⟨V, hu, hl⟩ := exists_unitary_of_isHorizontalFusion h h'
    exact key V fun v => (hl firstProjection v).symm.trans (hu firstProjection v)

/-- A horizontal fusion prescribes the lower action of the first sector. -/
theorem exists_horizontalFusion_not_twisted :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (α : DefectIso D D) (H : Sector D D)
      (K : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
      (φ : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) D),
      Sector.IsHorizontalFusion φ φ H K H ∧
        ¬ Sector.IsHorizontalFusion φ φ H K (H.congrLower α) :=
  ⟨diag, swapIso.over, diagSector, lineSector ℂ, diagFusion, isHorizontalFusion_diag,
    (not_isHorizontalFusion_swap isHorizontalFusion_diag).2⟩

/-- A horizontal fusion prescribes the upper action of the first sector. -/
theorem exists_horizontalFusion_not_twisted_above :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (α : DefectIso D D) (H : Sector D D)
      (K : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
      (φ : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) D),
      Sector.IsHorizontalFusion φ φ H K H ∧
        ¬ Sector.IsHorizontalFusion φ φ H K (H.congrUpper α) :=
  ⟨diag, swapIso.over, diagSector, lineSector ℂ, diagFusion, isHorizontalFusion_diag,
    (not_isHorizontalFusion_swap isHorizontalFusion_diag).1⟩

/-- A horizontal fusion prescribes the upper action of the second sector. -/
theorem exists_horizontalFusion_second_not_twisted_above :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (α : DefectIso D D)
      (H : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
      (K : Sector D D) (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) D D),
      Sector.IsHorizontalFusion φ φ H K K ∧
        ¬ Sector.IsHorizontalFusion φ φ H K (K.congrUpper α) :=
  ⟨diag, swapIso.over, lineSector ℂ, diagSector, fusionDiag, isHorizontalFusion_line_diag,
    (not_isHorizontalFusion_swap isHorizontalFusion_line_diag).1⟩

/-- A horizontal fusion prescribes the lower action of the second sector. -/
theorem exists_horizontalFusion_second_not_twisted_below :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (α : DefectIso D D)
      (H : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
      (K : Sector D D) (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) D D),
      Sector.IsHorizontalFusion φ φ H K K ∧
        ¬ Sector.IsHorizontalFusion φ φ H K (K.congrLower α) :=
  ⟨diag, swapIso.over, lineSector ℂ, diagSector, fusionDiag, isHorizontalFusion_line_diag,
    (not_isHorizontalFusion_swap isHorizontalFusion_line_diag).2⟩

/-- An associator matches the second defect. -/
theorem exists_not_isAssociator_middle :
    ∃ (E : BicolouredNet Net.trivial Net.trivial) (α β : DefectIso E E)
      (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) E E)
      (ψ : BicolouredNet.Fusion E (BicolouredNet.identity Net.trivial) E),
      BicolouredNet.IsAssociator φ ψ ψ φ α ∧ ¬ BicolouredNet.IsAssociator φ ψ ψ φ β :=
  ⟨diag, (DefectIso.refl diag), swapIso.over, fusionDiag, diagFusion,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun h =>
      swap_firstProjection_ne ((h BiInterval.standard).2.1 firstProjection)⟩

/-- An associator matches the third defect. -/
theorem exists_not_isAssociator_last :
    ∃ (G : BicolouredNet Net.trivial Net.trivial) (α β : DefectIso G G)
      (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial)
        (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial))
      (ψ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) G G),
      BicolouredNet.IsAssociator φ ψ ψ ψ α ∧ ¬ BicolouredNet.IsAssociator φ ψ ψ ψ β :=
  ⟨diag, (DefectIso.refl diag), swapIso.over, lineFusion, fusionDiag,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun h =>
      swap_firstProjection_ne ((h BiInterval.standard).2.2 firstProjection)⟩

end Twisted

section Subsets

open FurtherNotions.Subsets

/-- **The vacuum sector of the identity defect of a net, fused with itself, need not be a vacuum
sector of that defect**: over the net of functions of sets of points the two parts of the upper half
circle act on the fusion independently, also where they overlap. -/
theorem not_exists_untwisted {L : Sector fused fused}
    (hL : Sector.IsHorizontalFusion fusion fusion vacuum vacuum L) :
    ¬ ∃ U : L.space ≃ₗᵢ[ℂ] vacuum.space,
      (∀ x v, U (L.upper _ BiInterval.isUpper_standard (fusion.left _ x) v) =
        vacuum.upper _ BiInterval.isUpper_leftPart x (U v)) ∧
      ∀ y v, U (L.upper _ BiInterval.isUpper_standard (fusion.right _ y) v) =
        vacuum.upper _ BiInterval.isUpper_rightPart y (U v) := by
  rintro ⟨U, hl, hr⟩
  obtain ⟨V, hV, -⟩ := exists_unitary_of_isHorizontalFusion hL isHorizontalFusion_doubled
  obtain ⟨x, y, hxy, hne⟩ := exists_upper_ne
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := V.surjective v
  refine (hV _ u).symm.trans ((congrArg V (U.injective ?_)).trans (hV _ u))
  exact (hl x u).trans ((DFunLike.congr_fun hxy (U u)).trans (hr y u).symm)

/-- **The actions of the two halves do not make a horizontal fusion**: a sector with the same halves
as one, on which the point between the two white quarters is read at the upper defect point, is
none. -/
theorem exists_halves_not_isHorizontalFusion :
    ∃ (A B C : Net) (D : BicolouredNet A B) (E : BicolouredNet B C) (F : BicolouredNet A C)
      (φ : BicolouredNet.Fusion D E F) (H : Sector D D) (K : Sector E E) (L L' : Sector F F)
      (V : L.space ≃ₗᵢ[ℂ] L'.space),
      (∀ x v, V (L.upper _ BiInterval.isUpper_standard x v) =
        L'.upper _ BiInterval.isUpper_standard x (V v)) ∧
      (∀ x v, V (L.lower _ BiInterval.isLower_standard_reverse x v) =
        L'.lower _ BiInterval.isLower_standard_reverse x (V v)) ∧
      Sector.IsHorizontalFusion φ φ H K L ∧ ¬ Sector.IsHorizontalFusion φ φ H K L' := by
  obtain ⟨V, h₁, h₂⟩ := exists_unitary_marked
  refine ⟨_, _, _, _, _, _, fusion, vacuum, vacuum, doubled, marked, V, h₁, h₂,
    isHorizontalFusion_doubled, fun h => ?_⟩
  obtain ⟨J, hJ, x, h₀, hne⟩ := exists_white_ne
  obtain ⟨f, W, hf⟩ := exists_hom_of_isHorizontalFusion isHorizontalFusion_doubled h
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := W.surjective v
  rw [← hf u]
  refine (DFunLike.congr_fun (f.comm_white J hJ x) u).symm.trans ?_
  rw [h₀]
  exact map_zero f.toCLM

end Subsets

section General

open FieldTheoryResults.ConformalNets

variable {N M : Net}

/-- **Horizontal fusions exist** between conformal nets and defects. -/
theorem exists_isHorizontalFusion {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {F₁ F₂ : BicolouredNet A C} (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂) (hD₁ : D₁.IsDefect)
    (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hF₁ : F₁.IsDefect)
    (hF₂ : F₂.IsDefect) (H : Sector D₁ E₁) (K : Sector D₂ E₂) :
    ∃ L : Sector F₁ F₂, Sector.IsHorizontalFusion φ ψ H K L :=
  exists_horizontalFusion hA hB hC φ ψ hD₁ hD₂ hE₁ hE₂ hF₁ hF₂ H K

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {G : BicolouredNet C N}
  {F : BicolouredNet A C} {F' : BicolouredNet B N} {P Q : BicolouredNet A N}

/-- **Associators exist** between conformal nets and defects. -/
theorem exists_associator (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hN : N.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect) (hG : G.IsDefect) (hF : F.IsDefect)
    (hF' : F'.IsDefect) (φ : BicolouredNet.Fusion D E F) (a : BicolouredNet.Fusion F G P)
    (ψ : BicolouredNet.Fusion E G F') (b : BicolouredNet.Fusion D F' Q) :
    ∃! α : DefectIso P Q, BicolouredNet.IsAssociator φ a ψ b α := by
  obtain ⟨α, hα⟩ := exists_isAssociator hA hB hC hN hD hE hG hF hF' φ a ψ b
  exact ⟨α, hα, fun _ h => isAssociator_unique h hα⟩

/-- **Associators match the two iterated horizontal fusions of three sectors.** -/
theorem exists_unitary_of_isAssociator {φ : BicolouredNet.Fusion D E F}
    {a : BicolouredNet.Fusion F G P} {ψ : BicolouredNet.Fusion E G F'}
    {b : BicolouredNet.Fusion D F' Q} {α : DefectIso P Q} (hB : B.IsConformal)
    (hC : C.IsConformal) (hα : BicolouredNet.IsAssociator φ a ψ b α) {H : Sector D D}
    {K : Sector E E} {L : Sector G G} {HK : Sector F F} {KL : Sector F' F'} {X : Sector P P}
    {Y : Sector Q Q} (h₁ : Sector.IsHorizontalFusion φ φ H K HK)
    (h₂ : Sector.IsHorizontalFusion a a HK L X) (h₃ : Sector.IsHorizontalFusion ψ ψ K L KL)
    (h₄ : Sector.IsHorizontalFusion b b H KL Y) :
    ∃ W : X.space ≃ₗᵢ[ℂ] Y.space,
      (∀ x v, W (X.upper _ BiInterval.isUpper_standard x v) =
        Y.upper _ BiInterval.isUpper_standard (α.hom _ x) (W v)) ∧
      ∀ x v, W (X.lower _ BiInterval.isLower_standard_reverse x v) =
        Y.lower _ BiInterval.isLower_standard_reverse (α.hom _ x) (W v) :=
  exists_unitary_iterated_fusions hB hC hα hα h₁ h₂ h₃ h₄

/-- **The pentagon of associators**: for four defects the two associators through
`(D₁ ⊛ D₂) ⊛ (D₃ ⊛ D₄)` and the three through `(D₁ ⊛ (D₂ ⊛ D₃)) ⊛ D₄`, of which the first and the
last are fused with an identity, compose to the same isomorphism. -/
theorem isAssociator_pentagon {D₁ : BicolouredNet A B} {D₂ : BicolouredNet B C}
    {D₃ : BicolouredNet C N} {D₄ : BicolouredNet N M} {F₁₂ : BicolouredNet A C}
    {F₂₃ : BicolouredNet B N} {F₃₄ : BicolouredNet C M} {L R : BicolouredNet A N}
    {L' R' : BicolouredNet B M} {P₁ P₂ P₃ P₄ P₅ : BicolouredNet A M}
    {φ₁₂ : BicolouredNet.Fusion D₁ D₂ F₁₂} {φ₂₃ : BicolouredNet.Fusion D₂ D₃ F₂₃}
    {φ₃₄ : BicolouredNet.Fusion D₃ D₄ F₃₄} {fL : BicolouredNet.Fusion F₁₂ D₃ L}
    {fR : BicolouredNet.Fusion D₁ F₂₃ R} {gL : BicolouredNet.Fusion F₂₃ D₄ L'}
    {gR : BicolouredNet.Fusion D₂ F₃₄ R'} {p₁ : BicolouredNet.Fusion L D₄ P₁}
    {p₂ : BicolouredNet.Fusion F₁₂ F₃₄ P₂} {p₃ : BicolouredNet.Fusion D₁ R' P₃}
    {p₄ : BicolouredNet.Fusion R D₄ P₄} {p₅ : BicolouredNet.Fusion D₁ L' P₅}
    {α₁₂₃ : DefectIso L R} {α₂₃₄ : DefectIso L' R'} {α₁ : DefectIso P₁ P₂}
    {α₂ : DefectIso P₂ P₃} {α₄ : DefectIso P₄ P₅} {κ₁ : DefectIso P₁ P₄}
    {κ₅ : DefectIso P₅ P₃} (h₁ : BicolouredNet.IsAssociator fL p₁ φ₃₄ p₂ α₁)
    (h₂ : BicolouredNet.IsAssociator φ₁₂ p₂ gR p₃ α₂)
    (h₁₂₃ : BicolouredNet.IsAssociator φ₁₂ fL φ₂₃ fR α₁₂₃)
    (h₄ : BicolouredNet.IsAssociator fR p₄ gL p₅ α₄)
    (h₂₃₄ : BicolouredNet.IsAssociator φ₂₃ gL φ₃₄ gR α₂₃₄)
    (hκ₁ : ∀ I, (∀ x, κ₁.hom I (p₁.left I x) = p₄.left I (α₁₂₃.hom I.leftPart x)) ∧
      ∀ y, κ₁.hom I (p₁.right I y) = p₄.right I y)
    (hκ₅ : ∀ I, (∀ x, κ₅.hom I (p₅.left I x) = p₃.left I x) ∧
      ∀ y, κ₅.hom I (p₅.right I y) = p₃.right I (α₂₃₄.hom I.rightPart y)) :
    α₁.trans α₂ = (κ₁.trans α₄).trans κ₅ :=
  associator_pentagon h₁ h₂ h₁₂₃ h₄ h₂₃₄ hκ₁ hκ₅

end General

end ConformalNet.FusionTests

end
