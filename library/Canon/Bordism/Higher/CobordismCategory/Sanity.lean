import Canon.Bordism.Higher.CobordismCategory
import Canon.Bordism.Higher.BordStrGamma.Sanity
import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.HigherCat.HomotopyNCategory.Sanity
import Canon.Lemmas.Checks.FrameBundle.ClassifyingPair
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FurtherNotions.OrientedStructure
import Canon.Lemmas.Topology.MilnorClassifyingPair
import Canon.Topology.ClassifyingReduction.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Cob_k(n)`

* Orientations: two points classify the orientations of points, but neither one point nor two points
  that are not discrete do; for `n ≥ 1` a classifying pair of `SO(n)` classifies orientations, in
  dimension one the point with the trivial line bundle, and in every dimension a bundle over
  Milnor's classifying space; neither the empty space does, nor, in dimension two, the point with
  the trivial plane bundle, whose structures are framings. A bundle that classifies orientations is
  oriented: over every point it has frames any two of which differ by a rotation. A closed manifold
  can be oriented exactly when its tangent bundle is pulled back from such a bundle, and over CW
  complexes there is only one up to homotopy.
* Every value of a term is a k-category, its objects up to equivalence are the tuples of oriented
  bordisms, the value at `⟨0⟩` has one object up to equivalence, and two terms are joined by a
  zigzag through the bordisms. For `k = 0` a term exists in every dimension, and it is the set of
  path components of the space of closed oriented n-manifolds, uniquely.
* The dimension of the objects: in `Cob_n(n)` a frame gives a non-empty object, a point, and in
  `Cob_k(n)` with `n < k` every object is empty up to equivalence.
* In `Cob_0(0)` the positive point, the negative point and the empty manifold are three different
  objects. Two points and the bordisms with a direction are no terms.
-/

namespace HigherBord

namespace CobSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle
open HigherBord.BordStrGammaSanity

/-! ### Orientations -/

/-- Two points classify the orientations of points. -/
theorem isOrientationBundle_zero :
    IsOrientationBundle 0 (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) :=
  ⟨fun _ => ⟨inferInstance, by simp⟩, fun h => absurd rfl h⟩

/-- One point does not classify the orientations of points: a point has two. -/
theorem not_isOrientationBundle_punit :
    ¬ IsOrientationBundle 0 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) := fun h => by
  simpa using (h.1 rfl).2

/-- Nor do two points that are not discrete: no path joins the two orientations of a point. -/
theorem not_isOrientationBundle_prop :
    ¬ IsOrientationBundle 0 (Bundle.Trivial Prop (EuclideanSpace ℝ (Fin 0))) := fun h => by
  have := (h.1 rfl).1
  have hs : ({False} : Set Prop) ∈ nhds False := (isOpen_discrete _).mem_nhds rfl
  rw [nhds_false, Filter.mem_top] at hs
  exact hs.ge (Set.mem_univ True) ▸ trivial

/-- In dimension one the point with the trivial line bundle classifies orientations. -/
theorem isOrientationBundle_line :
    IsOrientationBundle 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) :=
  ⟨fun h => absurd h one_ne_zero, fun _ => by
    let : MulAction (Matrix.rotationGroup 1) PUnit :=
      { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    exact ⟨PUnit, inferInstance, this, _, _, ClosedManifoldSanity.isClassifyingReduction_line
      (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ))⟩⟩

variable {n k : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {hE : IsOrientationBundle n E}

/-- A classifying pair of the rotation group classifies orientations in positive dimension. -/
theorem isOrientationBundle_of_isClassifyingReduction (hn : n ≠ 0) {Q : Type} [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q] {pr : Q → X}
    {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    IsOrientationBundle n E :=
  ⟨fun h => absurd h hn, fun _ => ⟨Q, _, _, pr, φ, hφ⟩⟩

/-- The space that classifies orientations is not empty. -/
theorem nonempty_of_isOrientationBundle (h : IsOrientationBundle n E) : Nonempty X := by
  by_cases hn : n = 0
  · obtain ⟨-, hc⟩ := h.1 hn
    exact (Nat.card_ne_zero.1 (by omega)).1
  · obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 hn
    exact hφ.2.1.1.map pr

/-- The rotation of the plane by a point of the circle. -/
noncomputable def circleRotation (z : Circle) : Matrix.rotationGroup 2 :=
  ⟨⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
      rw [Matrix.mem_orthogonalGroup_iff]
      have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Circle.normSq_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩, by
    refine MonoidHom.mem_ker.2 ?_
    change (!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    rw [Matrix.det_fin_two_of]
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    linarith⟩

/-- The rotation depends continuously on the point of the circle. -/
theorem continuous_circleRotation : Continuous circleRotation := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) _
  have h1 : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h2 : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp <;> first | assumption | exact h2.neg

/-- The rotations of the plane are not simply connected: the first column maps them onto the
circle, with the rotations by the points of the circle as a section. -/
theorem not_simplyConnectedSpace_rotationGroup_two :
    ¬ SimplyConnectedSpace (Matrix.rotationGroup 2) := fun h => by
  let f : Matrix.rotationGroup 2 → ℂ := fun g =>
    ⟨(g.1.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (g.1.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩
  have hf : ∀ g, f g ∈ Metric.sphere (0 : ℂ) 1 := fun g => by
    have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 g.1.2) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at h1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    exact h1
  have hc : Continuous fun g : Matrix.rotationGroup 2 => (⟨f g, hf g⟩ : Circle) := by
    have hm : Continuous fun g : Matrix.rotationGroup 2 => (g.1.1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply_apply 0 0).comp hm).prodMk ((continuous_apply_apply 1 0).comp hm))
  let r : C(Matrix.rotationGroup 2, Circle) := ⟨_, hc⟩
  let i : C(Circle, Matrix.rotationGroup 2) := ⟨_, continuous_circleRotation⟩
  have hri : ∀ z, r (i z) = z := fun z => Circle.ext (Complex.ext rfl rfl)
  have : SimplyConnectedSpace Circle := simply_connected_iff_loops_nullhomotopic.2
    ⟨(Function.HasRightInverse.surjective ⟨i, hri⟩).pathConnectedSpace r.continuous,
      fun x γ => ?_⟩
  · have h0 : (0 : ℝ) = 2 * Real.pi :=
      Circle.isCoveringMap_exp.injective_of_simplyConnectedSpace
        (Circle.exp_zero.trans Circle.exp_two_pi.symm)
    linarith [Real.pi_pos]
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic (γ.map i.continuous) (Path.refl (i x))).map r
  exact ⟨(H.pathCast (hri x).symm (hri x).symm).cast
    (by ext t; exact congrArg Subtype.val (hri (γ t)).symm)
    (by ext t; exact congrArg Subtype.val (hri x).symm)⟩

/-- In dimension two the point with the trivial plane bundle does not classify orientations:
its structures are framings, and the rotations of the plane are not contractible. -/
theorem not_isOrientationBundle_plane :
    ¬ IsOrientationBundle 2 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) := fun h => by
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 two_ne_zero
  obtain ⟨e, he, -⟩ := hφ.1 PUnit.unit
  have hs : e.source = Set.univ :=
    Set.eq_univ_of_forall fun q => by rw [e.mem_source]; exact he
  have ht : e.target = Set.univ :=
    Set.eq_univ_of_forall fun a => by rw [e.mem_target]; exact he
  have : SimplyConnectedSpace Q :=
    Bundle.ClassifyingReductionSanity.simplyConnectedSpace_totalSpace hφ
  let k : Q ≃ₜ PUnit × Matrix.rotationGroup 2 :=
    e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  exact not_simplyConnectedSpace_rotationGroup_two
    ((k.trans (Homeomorph.punitProd _)).symm.toHomotopyEquiv.simplyConnectedSpace)

/-- In every positive dimension a bundle over Milnor's classifying space of the rotation group
classifies orientations. -/
theorem exists_isOrientationBundle_milnorBase (hn : n ≠ 0) :
    ∃ (V : MilnorJoin.Base (Matrix.rotationGroup n) → Type) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℝ (V x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) V)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) V)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) V), IsOrientationBundle n V := by
  obtain ⟨V, i₁, i₂, i₃, i₄, i₅, i₆, φ, h⟩ :=
    MilnorJoin.exists_isClassifyingReduction (Matrix.rotationGroup.inclusion n)
  exact ⟨V, i₁, i₂, i₃, i₄, i₅, i₆, fun h0 => absurd h0 hn, fun _ => ⟨_, _, _, _, φ, h⟩⟩

/-- In positive dimension a bundle that classifies orientations is oriented: over every point it
has frames any two of which differ by a rotation. -/
theorem exists_positive_frames (hn : n ≠ 0) (h : IsOrientationBundle n E) :
    ∃ F : Set (orthonormalFrameBundle n E).TotalSpace,
      (∀ x, ∃ f ∈ F, (orthonormalFrameBundle n E).proj f = x) ∧
        ∀ f ∈ F, ∀ f' ∈ F, (orthonormalFrameBundle n E).proj f =
            (orthonormalFrameBundle n E).proj f' →
          ∃ g : Matrix.rotationGroup n, Matrix.rotationGroup.inclusion n g • f = f' := by
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 hn
  refine ⟨Set.range φ, fun x => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := hφ.1.surjective x
    exact ⟨φ q, ⟨q, rfl⟩, hφ.2.2.2.1 q⟩
  · rintro - ⟨q, rfl⟩ - ⟨q', rfl⟩ hqq
    rw [hφ.2.2.2.1, hφ.2.2.2.1] at hqq
    obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq hqq
    exact ⟨g, (hφ.2.2.2.2 g q).symm.trans (congrArg φ hg)⟩

open scoped Manifold in
/-- **The structures for a bundle that classifies orientations are orientations**: a closed manifold
of positive dimension can be oriented exactly when its tangent bundle is pulled back from the
bundle. -/
theorem isOrientableB_iff_exists_structure (hn : n ≠ 0) (h : IsOrientationBundle n E) {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) 1 M] [RiemannianBundle (fun m : M => TangentSpace (𝓡 n) m)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun m : M => TangentSpace (𝓡 n) m)] :
    Manifold.IsOrientableB (𝓡 n) M ↔
      ∃ (f : M → X) (T : ∀ m, TangentSpace (𝓡 n) m ≃ₗᵢ[ℝ] E (f m)),
        Continuous f ∧ Continuous fun v : TangentBundle (𝓡 n) M =>
          (⟨f v.proj, T v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 hn
  exact FurtherNotions.OrientedStructure.isOrientableB_iff hφ

/-- Over CW complexes there is one bundle that classifies orientations in a positive dimension: of
two such bundles one is, up to isometry, the pullback of the other along a homotopy equivalence. -/
theorem exists_homotopyEquiv_isometry (hn : n ≠ 0) [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] (h : IsOrientationBundle n E) {X' : Type}
    [TopologicalSpace X'] [T2Space X'] [Topology.CWComplex (Set.univ : Set X')] {E' : X' → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E'] (h' : IsOrientationBundle n E') :
    ∃ (e : ContinuousMap.HomotopyEquiv X X') (T : ∀ x, E x ≃ₗᵢ[ℝ] E' (e x)),
      Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E =>
        (⟨e v.proj, T v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E') := by
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 hn
  obtain ⟨Q', _, _, pr', φ', hφ'⟩ := h'.2 hn
  obtain ⟨-, e, T, -, -, hT⟩ := Checks.FrameBundle.exists_homotopyEquiv_isometry hφ hφ'
  exact ⟨e, T, hT⟩

/-! ### The values of a term -/

/-- Every value of a term is a k-category. -/
theorem isNCategory_obj (T : Cob hE k) (m : SegalGamma) : IsNCategory (T.obj.obj m) := by
  obtain ⟨P, j, c, -, -, hc⟩ := T.isHomotopyNCategory
  exact (hc m).2.1

/-- With a direction every object of a value is equivalent to the image of a tuple of oriented
bordisms. -/
theorem exists_isEquivalentObj (T : Cob hE (k + 1)) (m : SegalGamma) (y : (T.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n (k + 1)).obj m),
      IsEquivalentObj (T.obj.obj m) (objMap (T.incl.app m) x) y := by
  have hT := (isNCategory_obj T m).isInftyNCategory
  obtain ⟨P, j, c, hjc, hj, hc⟩ := T.isHomotopyNCategory
  obtain ⟨z, hz⟩ := (hc m).2.2.1 y
  obtain ⟨a, ha⟩ := (hj m (op (zeroIndex (k + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).2 ?_⟩
  have h1 : SSet.π₀.mk (objMap (T.incl.app m) x) = SSet.π₀.mk (objMap (c.app m) z) := by
    rw [← hjc]
    exact congrArg (SSet.mapπ₀ ((c.app m).app (op (zeroIndex (k + 1))))) ha
  exact h1.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hz)

/-- With no direction a value is the set of path components of the space of tuples of closed
oriented manifolds. -/
theorem bijective_mapπ₀_incl (T : Cob hE 0) (m : SegalGamma) :
    Function.Bijective (SSet.mapπ₀ ((T.incl.app m).app (op (zeroIndex 0)))) := by
  obtain ⟨P, j, c, hjc, hj, hc⟩ := T.isHomotopyNCategory
  rw [← hjc]
  have h : SSet.mapπ₀ (((j ≫ c).app m).app (op (zeroIndex 0))) =
      SSet.mapπ₀ ((c.app m).app (op (zeroIndex 0))) ∘
        SSet.mapπ₀ ((j.app m).app (op (zeroIndex 0))) := by
    funext a
    induction a with | _ x => rfl
  rw [h]
  exact (hc m).2.2.comp (hj m _).bijective_mapπ₀

/-- Diffeomorphic is all that is identified: with no direction two tuples give the same element
exactly when they lie in one path component of the space of tuples of manifolds. -/
theorem π₀_mk_eq_iff (T : Cob hE 0) (m : SegalGamma)
    (x y : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 0).obj m)) :
    IsEquivalentObj (T.obj.obj m) (objMap (T.incl.app m) x) (objMap (T.incl.app m) y) ↔
      SSet.π₀.mk x = SSet.π₀.mk y :=
  ⟨fun h => (bijective_mapπ₀_incl T m).1
    ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm)),
    fun h => (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))⟩

/-- With no direction two terms are the same set, by one bijection under the bordisms. -/
theorem existsUnique_bijective_zero (T T' : Cob hE 0) (m : SegalGamma) :
    ∃! g : SSet.π₀ ((T.obj.obj m).obj (op (zeroIndex 0))) →
        SSet.π₀ ((T'.obj.obj m).obj (op (zeroIndex 0))),
      Function.Bijective g ∧ g ∘ SSet.mapπ₀ ((T.incl.app m).app (op (zeroIndex 0))) =
        SSet.mapπ₀ ((T'.incl.app m).app (op (zeroIndex 0))) := by
  let e := Equiv.ofBijective _ (bijective_mapπ₀_incl T m)
  let e' := Equiv.ofBijective _ (bijective_mapπ₀_incl T' m)
  refine ⟨e.symm.trans e', ⟨(e.symm.trans e').bijective, funext fun a =>
    congrArg e' (e.symm_apply_apply a)⟩, fun g hg => funext fun b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  exact (congrFun hg.2 a).trans (congrArg e' (e.symm_apply_apply a)).symm

/-- Any two terms are joined, value by value, by a zigzag through the tuples of oriented
bordisms whose outer maps exhibit homotopy k-categories. -/
theorem exists_zigzag (T T' : Cob hE k) (m : SegalGamma) :
    ∃ (Y Y' : NUpleSimplicialSpace.{0} k)
      (j : (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n k).obj m ⟶ Y)
      (j' : (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n k).obj m ⟶ Y')
      (f : Y ⟶ T.obj.obj m) (f' : Y' ⟶ T'.obj.obj m),
      j ≫ f = T.incl.app m ∧ j' ≫ f' = T'.incl.app m ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧
        (∀ K, IsWeakEquivalence (j'.app K)) ∧ IsHomotopyNCategory f ∧ IsHomotopyNCategory f' := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := T
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := T'
  exact ⟨_, _, j.app m, j'.app m, c.app m, c'.app m, rfl, rfl, hj m, hj' m, hc m, hc' m⟩

/-- The unit: the value at `⟨0⟩` has one object up to equivalence, the empty manifold. -/
theorem isEquivalentObj_obj_zero (T : Cob hE k) (a b : (T.obj.obj (0 : ℕ)).Obj) :
    IsEquivalentObj (T.obj.obj (0 : ℕ)) a b := by
  have hT := (isNCategory_obj T (0 : ℕ)).isInftyNCategory
  have h0 := π₀_mk_eq_of_isWeakEquivalence_toUnit (PBordStrGamma.isWeakEquivalence_toUnit_zero
    (EuclideanSpace ℝ (Fin n)) E n k (op (zeroIndex k)))
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := (bijective_mapπ₀_incl T (0 : ℕ)).2 (SSet.π₀.mk a)
    obtain ⟨y, hy⟩ := (bijective_mapπ₀_incl T (0 : ℕ)).2 (SSet.π₀.mk b)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    exact hx.symm.trans ((congrArg _ (h0 x y)).trans hy)
  | succ k =>
    obtain ⟨x, hx⟩ := exists_isEquivalentObj T (0 : ℕ) a
    obtain ⟨y, hy⟩ := exists_isEquivalentObj T (0 : ℕ) b
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hx).symm.trans ?_)
    refine Eq.trans ?_ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hy)
    exact congrArg (SSet.mapπ₀ ((T.incl.app (0 : ℕ)).app (op (zeroIndex (k + 1))))) (h0 x y)

/-! ### The dimension of the objects -/

/-- In `Cob_n(n)` the objects are points: for `n ≥ 1` a frame of `E` gives a point, a non-empty
tuple whose image is an object of every term. -/
theorem exists_nonempty_object (T : Cob hE n) :
    ∃ (x : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)))
      (y : (T.obj.obj (1 : ℕ)).Obj),
      (x.1.2 0).Nonempty ∧ IsEquivalentObj (T.obj.obj (1 : ℕ)) (objMap (T.incl.app (1 : ℕ)) x) y := by
  obtain ⟨x⟩ := nonempty_of_isOrientationBundle hE
  let e := Trivialization.linearEquivAt ℝ (trivializationAt (EuclideanSpace ℝ (Fin n)) E x) x
    (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n)) E x)
  have : FiniteDimensional ℝ (E x) := FiniteDimensional.of_injective e.toLinearMap e.injective
  let b : OrthonormalBasis (Fin n) ℝ (E x) :=
    (stdOrthonormalBasis ℝ (E x)).reindex (finCongr (e.finrank_eq.trans finrank_euclideanSpace_fin))
  refine ⟨PBordStrGamma.point x b, objMap (T.incl.app (1 : ℕ)) (PBordStrGamma.point x b), ?_,
    isEquivalentObj_self _ _⟩
  suffices h : (GraphInf.support (EuclideanSpace ℝ (Fin n)) E
      ((PBordStrGamma.point x b).1.2 0)).Nonempty by
    obtain ⟨-, z, hz, -⟩ := h
    exact ⟨z, hz⟩
  rw [FramedPointSanity.strPoint_support x b]
  exact ⟨(0, fun _ => 1 / 2, ExtSimplex.vertex (0 : Fin 1)), rfl, fun i => by norm_num⟩

/-- In `Cob_k(n)` with `n < k` every object is the empty manifold, up to equivalence. -/
theorem exists_isEquivalentObj_eq_empty (h : n < k + 1) (T : Cob hE (k + 1)) (m : ℕ)
    (y : (T.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n (k + 1)).obj m),
      (∀ β : Fin m, x.1.2 β = ∅) ∧
        IsEquivalentObj (T.obj.obj m) (objMap (T.incl.app m) x) y := by
  obtain ⟨x, hx⟩ := exists_isEquivalentObj T m y
  refine ⟨x, fun β => ?_, hx⟩
  obtain ⟨q, -, hq⟩ := StructuredSanity.exists_entry x β
  rw [← hq]
  exact StructuredSanity.graph_eq_empty_of_lt (l := 0) h q

/-! ### No direction: existence -/

/-- The functor that replaces a space by the discrete space on its path components. -/
def components : NUpleSimplicialSpace.{0} 0 ⥤ NUpleSimplicialSpace.{0} 0 :=
  (evaluation _ _).obj (op (zeroIndex 0)) ⋙ SSet.π₀Functor ⋙ HigherCat.discrete ⋙
    Functor.const _

/-- The map from a space to the discrete space on its path components. -/
def toComponents (Y : NUpleSimplicialSpace.{0} 0) : Y ⟶ components.obj Y where
  app K := Y.map (Quiver.Hom.op (fun i => i.elim0 : zeroIndex 0 ⟶ K.unop)) ≫
    discreteHomEquiv.symm id
  naturality K K' g := by
    dsimp [components]
    rw [Category.comp_id, ← Category.assoc, ← Y.map_comp]
    congr 2
    exact Quiver.Hom.unop_inj (funext fun i => i.elim0)

/-- With no direction `Cob_0(n)` exists for every `n`: the sets of path components of the
spaces of tuples of closed oriented n-manifolds. -/
noncomputable def zeroTerm (hE : IsOrientationBundle n E) : Cob hE 0 where
  obj := PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 0 ⋙ components
  incl :=
    { app := fun m => toComponents _
      naturality := fun m m' f => by
        ext K : 2
        have hK : K = op (zeroIndex 0) := congrArg op (Subsingleton.elim _ _)
        subst hK
        have he : (Quiver.Hom.op (fun i => i.elim0 : zeroIndex 0 ⟶ zeroIndex 0)) =
            𝟙 (op (zeroIndex 0)) := Quiver.Hom.unop_inj (funext fun i => i.elim0)
        simp only [NatTrans.comp_app, toComponents, he, CategoryTheory.Functor.map_id]
        apply discreteHomEquiv.injective
        funext a
        induction a with | _ x => ?_
        exact (congrFun (discreteHomEquiv.right_inv id) (SSet.π₀.mk _)).trans
          ((congrArg (SSet.mapπ₀ (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 0).map f).app
            (op (zeroIndex 0)))) (congrFun (discreteHomEquiv.right_inv id) (SSet.π₀.mk x))).trans
            (SSet.mapπ₀_mk _ _)).symm }
  isHomotopyNCategory := by
    refine ⟨_, 𝟙 _, _, Category.id_comp _, fun _ _ => isWeakEquivalence_id _, fun m => ?_⟩
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, isNCategory_const_zero_discrete _, ?_⟩
    have h := (HomotopyNCategorySanity.isHomotopyNCategory_components
      (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 0).obj m).obj (op (zeroIndex 0)))).2.2
    have he : (Quiver.Hom.op (fun i => i.elim0 : zeroIndex 0 ⟶ zeroIndex 0)) =
        𝟙 (op (zeroIndex 0)) := Quiver.Hom.unop_inj (funext fun i => i.elim0)
    show Function.Bijective (SSet.mapπ₀ (_ ≫ _))
    rw [he, CategoryTheory.Functor.map_id]
    refine Eq.mp (congrArg Function.Bijective ?_) h
    funext a
    induction a with | _ x => rfl

/-- With no direction a term exists in every dimension. -/
theorem nonempty_zero (hE : IsOrientationBundle n E) : Nonempty (Cob hE 0) := ⟨zeroTerm hE⟩

/-! ### What is not a term -/

/-- Two points, in every value, are no term: the unit has one object up to equivalence. -/
theorem not_exists_obj_eq_const_bool :
    ¬ ∃ T : Cob hE k, T.obj = (Functor.const SegalGamma).obj (const k (discrete.obj Bool)) := by
  rintro ⟨T, hT⟩
  have h := isEquivalentObj_obj_zero T
  rw [hT] at h
  exact Bool.false_ne_true (eq_of_isEquivalentObj_const_discrete (h false true))

/-- With a direction the bordisms themselves are no term: they are no k-category. -/
theorem not_exists_obj_eq_pBordStrGamma :
    ¬ ∃ T : Cob hE (k + 1), T.obj = PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n (k + 1) := by
  rintro ⟨T, hT⟩
  have h := (isNCategory_obj T (0 : ℕ)).isInftyNCategory.1
  rw [hT] at h
  exact PBordStrGamma.not_isNFoldSegal _ E n k 0 h

/-! ### `Cob_0(0)` -/

/-- Signed points: in `Cob_0(0)` the positive and the negative point are different, and neither
is the empty manifold. -/
theorem exists_signed_points
    (hB : IsOrientationBundle 0 (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))))
    (T : Cob hB 0) :
    ∃ p q : NUpleSimplicialSpace.Obj
        ((PBordStrGamma (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) 0 0).obj (1 : ℕ)),
      (fun z : GraphInf _ _ 0 0 => z.2.proj) '' p.1.2 0 = {true} ∧
      (fun z : GraphInf _ _ 0 0 => z.2.proj) '' q.1.2 0 = {false} ∧
      ¬ IsEquivalentObj (T.obj.obj (1 : ℕ)) (objMap (T.incl.app (1 : ℕ)) p)
        (objMap (T.incl.app (1 : ℕ)) q) ∧
      ¬ IsEquivalentObj (T.obj.obj (1 : ℕ))
        (objMap (T.incl.app (1 : ℕ)) (PBordStrGamma.empty _ _ 0 0 1))
        (objMap (T.incl.app (1 : ℕ)) p) := by
  obtain ⟨B⟩ := BordStrGammaSanity.nonempty_zero (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) 0
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_not_isEquivalentObj_label_of_ne B
    (show true ≠ false from fun h => Bool.false_ne_true h.symm)
  refine ⟨p, q, hp, hq, fun h => hpq ?_, fun h => ?_⟩
  · exact (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg _ ((π₀_mk_eq_iff T _ _ _).1 h)).trans (SSet.mapπ₀_mk _ _))
  · obtain ⟨z, hz, -⟩ := (Set.ext_iff.1 hp true).2 rfl
    exact PBordStrGamma.mk_ne_mk_of_eq_empty (0 : Fin 1) rfl ⟨z, hz⟩
      ((π₀_mk_eq_iff T _ _ _).1 h)

end CobSanity

end HigherBord
