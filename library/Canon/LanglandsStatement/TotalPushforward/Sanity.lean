import Canon.Lemmas.SatakeTheory.CohomologyNotions.OddCup
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PuncturedLine
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TotalProjectiveLine

/-!
# Tests of the total pushforward to the point and of cup products on it

The cohomology of the functions of the affine line is one line in degree `-1`; without the origin a
line in degree `0` is added, and on the projective line one in degree `1`.  In dimension `d` nothing
lies below degree `-d`, and a quasi-coherent module has nothing above degree `d`.  A class acts by
Yoneda composition, additively and multiplicatively, and the class of the identity acts as the
identity.
-/

namespace LanglandsStatement.TotalPushforwardSanity

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DirectSum TopologicalSpace Opposite

noncomputable section

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The summand `H^e` has degree `e`. -/
theorem lof_mem_part (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    (x : (pointPushforward X e).obj M) :
    DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x ∈
      (totalPointPushforwardGrading X).part M e :=
  ⟨x, rfl⟩

/-- Two different degrees meet in zero. -/
theorem eq_zero_of_mem_part (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {e e' : ℤ}
    (h : e ≠ e') {z : (totalPointPushforward X).obj M}
    (hz : z ∈ (totalPointPushforwardGrading X).part M e)
    (hz' : z ∈ (totalPointPushforwardGrading X).part M e') : z = 0 :=
  Submodule.disjoint_def.1 (((totalPointPushforwardGrading X).independent M).pairwiseDisjoint h)
    z hz hz'

omit [CharZero k] in
/-- The projection to the part of dimension `n` is the identity on it. -/
theorem ι_retraction (n : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫
      structureModuleRetraction X n = 𝟙 _ :=
  SatakeTheory.ι_comp_retraction X n

/-- In dimension `d` nothing lies below degree `-d`. -/
theorem part_eq_bot_of_lt (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {e : ℤ} (he : e < -d) :
    (totalPointPushforwardGrading X).part M e = ⊥ :=
  SatakeTheory.part_eq_bot_of_lt X d M he

/-- The cohomology of the functions of the affine line lies in degree `-1`. -/
theorem part_affineLine (k : Type u) [Field k] [CharZero k] :
    (totalPointPushforwardGrading (affineLineOver k)).part (structureModule (affineLineOver k))
      (-1) = ⊤ :=
  SatakeTheory.part_affineLine k

/-- It is one-dimensional. -/
theorem finrank_affineLine (k : Type u) [Field k] [CharZero k] :
    Module.finrank k ((totalPointPushforward (affineLineOver k)).obj
      (structureModule (affineLineOver k))) = 1 := by
  let f := DirectSum.lof k ℤ (fun e => ((pointPushforward (affineLineOver k) e).obj
    (structureModule (affineLineOver k)) : Type u)) (-1)
  have hf : LinearMap.range f = ⊤ := SatakeTheory.part_affineLine k
  exact (LinearEquiv.ofBijective f
    ⟨DirectSum.of_injective (-1), LinearMap.range_eq_top.1 hf⟩).finrank_eq.symm.trans
      (SatakeTheory.finrank_pointPushforward_affineLine k)

/-- A quasi-coherent module on a separated Noetherian scheme of dimension `d` has nothing above
degree `d`. -/
theorem part_eq_bot_of_gt (d : ℕ) [SmoothOfRelativeDimension d X.hom] [X.left.IsSeparated]
    [IsNoetherian X.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {e : ℤ} (he : d < e) :
    (totalPointPushforwardGrading X).part M e = ⊥ :=
  SatakeTheory.part_eq_bot_of_dimension_lt X d hM he

/-- On an affine scheme it has nothing above degree zero. -/
theorem part_eq_bot_of_pos (d : ℕ) [SmoothOfRelativeDimension d X.hom] [IsAffine X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) {e : ℤ}
    (he : 0 < e) :
    (totalPointPushforwardGrading X).part M e = ⊥ :=
  SatakeTheory.part_eq_bot_of_pos X d hM he

/-- The cohomology of the functions of the affine line without the origin consists of one line in
degree `-1` and one in degree `0`. -/
theorem finrank_part_puncturedLine (k : Type u) [Field k] [CharZero k] (e : ℤ) :
    Module.finrank k ((totalPointPushforwardGrading (SatakeTheory.puncturedSpace k 0)).part
      (structureModule (SatakeTheory.puncturedSpace k 0)) e) = if e = -1 ∨ e = 0 then 1 else 0 :=
  (SatakeTheory.finrank_part _ _ e).trans (SatakeTheory.finrank_pointPushforward_puncturedLine k e)

/-- The cohomology of the functions of the projective line is two-dimensional. -/
theorem finrank_projectiveLine (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    Module.finrank k ((totalPointPushforward (projectiveLine k)).obj
      (structureModule (projectiveLine k))) = 2 :=
  SatakeTheory.finrank_totalPointPushforward_projectiveLine k

/-- It consists of one line in degree `1` and one in degree `-1`. -/
theorem finrank_part_projectiveLine (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (e : ℤ) :
    Module.finrank k ((totalPointPushforwardGrading (projectiveLine k)).part
      (structureModule (projectiveLine k)) e) = if e = 1 ∨ e = -1 then 1 else 0 :=
  (SatakeTheory.finrank_part _ _ e).trans (SatakeTheory.finrank_pointPushforward_projectiveLine k e).2

/-- The cup product on the summand `H^e` lands in `H^{e+a}` and is composition with the class on
each dimension. -/
theorem pointPushforwardCup_lof {a : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    (x : (pointPushforward X e).obj M) :
    ((pointPushforwardCup X c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a)
        (fun n => cupInDegree X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M
          (x n)) :=
  Functor.integerSumShiftApp_lof _ _ M e x

/-- The cup product with the class of the identity is the identity. -/
theorem pointPushforwardCup_id :
    pointPushforwardCup X (Ext.mk₀ (𝟙 (structureModule X))) = 𝟙 (totalPointPushforward X) := by
  ext M : 2
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext fun x => ?_)
  refine (pointPushforwardCup_lof X _ M e x).trans ?_
  have key : ∀ (n : ℕ) (j : ℤ) (hj : (n : ℤ) + e + ((0 : ℕ) : ℤ) = j) (m : {m : ℕ // (m : ℤ) = j}),
      cupInDegree X (classOfDim X (Ext.mk₀ (𝟙 (structureModule X))) n) ((n : ℤ) + e) j hj M
        (x n) m = (x n) ⟨m.1, by have := m.2; omega⟩ := by
    intro n j hj m
    simp only [cupInDegree, dif_pos (Nat.zero_le _), Nat.sub_zero, classOfDim, Ext.mk₀_comp_mk₀,
      Category.id_comp, ι_retraction]
    exact Ext.mk₀_id_comp _
  have e0 : e + ((0 : ℕ) : ℤ) = e := by simp
  have : ∀ (e' : ℤ) (he : e' = e) (y : (pointPushforward X e').obj M),
      (∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = (n : ℤ) + e'}),
        (y n) m = (x n) ⟨m.1, by rw [m.2, he]⟩) →
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e' y =
        DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x := by
    rintro e' rfl y hy
    exact congrArg _ (funext fun n => funext fun m => hy n m)
  exact this _ e0 _ fun n m => key n _ _ m

/-- The cup product with a product of classes is the composite of the cup products. -/
theorem pointPushforwardCup_comp {a b : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (c' : Ext (structureModule X) (structureModule X) b) :
    pointPushforwardCup X (c.comp c' (rfl : a + b = a + b)) =
      pointPushforwardCup X c' ≫ pointPushforwardCup X c :=
  (SatakeTheory.pointPushforwardCup_comp X c c').symm

/-- In dimension `d`, where `H^e(X, M)` is `Ext^{d+e}(O_X, M)`, the cup product with a class is the
Yoneda product with it. -/
theorem pointPushforwardCup_symm_apply (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a) {e : ℤ} {m n : ℕ} (hm : (m : ℤ) = d + e)
    (hn : (n : ℤ) = d + (e + a)) (x : Ext (structureModule X) M m) :
    ((pointPushforwardCup X c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e
          ((SatakeTheory.pointPushforwardEquiv X d M hm).symm x)) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a)
        ((SatakeTheory.pointPushforwardEquiv X d M hn).symm (c.comp x (by omega))) :=
  SatakeTheory.pointPushforwardCup_lof X d M c hm (by omega) x

/-- The cup product with a class takes the class of the identity to it. -/
theorem pointPushforwardCup_symm_id (d : ℕ) [SmoothOfRelativeDimension d X.hom] {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a) {e : ℤ} (h₀ : ((0 : ℕ) : ℤ) = d + e)
    (h : (a : ℤ) = d + (e + a)) :
    ((pointPushforwardCup X c).app (structureModule X)).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj (structureModule X) : Type u)) e
          ((SatakeTheory.pointPushforwardEquiv X d (structureModule X) h₀).symm (Ext.mk₀ (𝟙 _)))) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj (structureModule X) : Type u)) (e + a)
        ((SatakeTheory.pointPushforwardEquiv X d (structureModule X) h).symm c) := by
  rw [pointPushforwardCup_symm_apply X d _ c h₀ h, Ext.comp_mk₀_id]

/-- On the complement of a hyperplane of affine space of dimension at least two, two classes of
degree one have a non-zero cup product. -/
theorem exists_odd_cup_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ (c : Ext (structureModule (SatakeTheory.puncturedSpace k n))
        (structureModule (SatakeTheory.puncturedSpace k n)) 1)
      (M : SheafOfModules.{u} (differentialOperatorSheaf (SatakeTheory.puncturedSpace k n)))
      (x : Ext (structureModule (SatakeTheory.puncturedSpace k n)) M 1),
      ((pointPushforwardCup (SatakeTheory.puncturedSpace k n) c).app M).hom
        (SatakeTheory.pushforwardClass (SatakeTheory.puncturedSpace k n) (n + 1) M 1 x) ≠ 0 :=
  SatakeTheory.exists_odd_cup_ne_zero hn

omit [CharZero k] [Smooth X.hom] in
/-- Composition in one degree is additive in the class. -/
theorem cupInDegree_add {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c c' : Ext O O a) (i j : ℤ) (h : i + a = j)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    cupInDegree X (c + c') i j h M = cupInDegree X c i j h M + cupInDegree X c' i j h M := by
  refine LinearMap.ext fun x => funext fun m => ?_
  by_cases hm : a ≤ m.1
  · simp [cupInDegree, hm, Ext.precompOfLinear]
  · simp [cupInDegree, hm]

/-- The cup product is additive in the class. -/
theorem pointPushforwardCup_add {a : ℕ} (c c' : Ext (structureModule X) (structureModule X) a) :
    pointPushforwardCup X (c + c') = pointPushforwardCup X c + pointPushforwardCup X c' := by
  ext M : 2
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext fun x => ?_)
  refine (pointPushforwardCup_lof X _ M e x).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (pointPushforwardCup_lof X c M e x)
    (pointPushforwardCup_lof X c' M e x)).symm
  refine Eq.trans ?_ (map_add _ _ _)
  refine congrArg _ (funext fun n => funext fun m => ?_)
  have hc : classOfDim X (c + c') n = classOfDim X c n + classOfDim X c' n := by
    simp [classOfDim]
  exact (congrArg (fun d => cupInDegree X d ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M (x n) m)
    hc).trans (congrFun (LinearMap.congr_fun (cupInDegree_add X _ _ _ _ (by omega) M) (x n)) m)

omit [CharZero k] [Smooth X.hom] in
/-- A class in degree zero over the identity is determined by its underlying map. -/
theorem mk₀_ne_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {N} {f : M ⟶ N}
    (hf : f ≠ 0) : Ext.mk₀ f ≠ 0 :=
  fun h => hf (Ext.addEquiv₀.symm.injective (h.trans (map_zero _).symm))

/-- A scheme of dimension zero with a non-zero structure module has a non-zero element of degree
zero. -/
theorem exists_ne_zero_of_dimension_zero [SmoothOfRelativeDimension 0 X.hom]
    (h : 𝟙 (structureModule X) ≠ 0) :
    ∃ z ∈ (totalPointPushforwardGrading X).part (structureModule X) 0, z ≠ 0 := by
  let x : (pointPushforward X 0).obj (structureModule X) := fun n => fun m =>
    if hm : n = 0 then
      (show m.1 = 0 by have := m.2; omega) ▸
        Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))
    else 0
  refine ⟨_, lof_mem_part X _ 0 x, fun h0 => ?_⟩
  have h1 := congrArg
    (DirectSum.component k ℤ (fun e => ((pointPushforward X e).obj (structureModule X) : Type u)) 0)
    h0
  have h2 : x = 0 :=
    (DirectSum.component.lof_self k
      (M := fun e => ((pointPushforward X e).obj (structureModule X) : Type u)) 0 x).symm.trans
      (h1.trans (map_zero _))
  have h3 : (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X 0))) = 0 :=
    congrFun (congrFun h2 0) ⟨0, rfl⟩
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X 0)
  refine mk₀_ne_zero X ?_ h3
  intro h4
  exact h ((IsIso.inv_hom_id (sectionsSupportedInι (structureModule X)
    (dimensionLocus X 0))).symm.trans ((congrArg (inv (sectionsSupportedInι (structureModule X)
      (dimensionLocus X 0)) ≫ ·) h4).trans Limits.comp_zero))

end

end LanglandsStatement.TotalPushforwardSanity
