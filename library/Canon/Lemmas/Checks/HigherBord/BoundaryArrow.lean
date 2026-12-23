import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.ForgetFraming
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismProgram.Fold.Move
import Canon.Lemmas.CobordismSingularities.Structured.RestrictedValues
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.TwoFold.Naturality

/-!
# A boundary arrow runs from the unit to the value at the point

The interval with one coloured end is an arrow of the bordisms with coloured boundary.  Its source
is empty.  Its target is a cube over the interval from `3/4` to `1`, pushed into the half-space
along its first coordinate; growing the interval and turning the cube moves it to the point.  So
every theory takes the interval with one coloured end to an arrow from a unit object to its value
at the point, up to paths.

## Main definitions

* `Checks.BoundaryArrow.target x b`: the target of the interval with one coloured end.
* `Checks.BoundaryArrow.edge x b`: the path from the target to the point.

## Main results

* `Checks.BoundaryArrow.π₀_mk_target`: the target and the point lie in one path component.
* `Checks.BoundaryArrow.π₀_mk_evalAt_corner`: the ends of the value at the interval with one
  coloured end lie in the components of the ends of a boundary arrow.
* `Checks.BoundaryArrow.π₀_mk_evalPoint`: a boundary arrow ends at the value at the point.
* `Checks.BoundaryArrow.exists_π₀_mk_eq_source`: a boundary arrow starts at a unit object.
-/

open scoped ContDiff
open CategoryTheory Opposite Bundle Simplicial MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat NUpleSimplicialSpace

namespace Checks.BoundaryArrow

noncomputable section

/-- The end `v` of an arrow, as a map of multi-indices. -/
def corner (n : ℕ) (v : Fin 2) : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) fun _ => 𝟙 _

/-- The ends of an arrow lie in the components of its source and its target. -/
theorem π₀_mk_corner_fst {n : ℕ} (H : NUpleSimplicialSpace.{0} (n + 1)) {u c : H.Obj}
    (f : (H.homSpace u c).Obj) (v : Fin 2) :
    SSet.π₀.mk ((H.map (corner n v).op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) f)) =
      SSet.π₀.mk (![u, c] v) := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    Fin.cases (𝟙 _) fun _ => 𝟙 _
  have e := π₀_mk_app_fst_eq ((lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
    ((lift (H.objPoint u) (H.objPoint c)).app (op (zeroIndex n))) f
  have hg : corner n v = g ≫ (consFunctor n).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 _) : ((⦋0⦌, zeroIndex n) : SimplexCategory × _) ⟶
        (⦋1⦌, zeroIndex n)) :=
    funext fun i => by cases i using Fin.cases <;> rfl
  have hc : H.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫ H.map g.op = 𝟙 _ := by
    rw [← H.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, H.map_id]
  have hend : ∀ a : H.Obj, (H.map g.op).app (op ⦋0⦌) (((H.objPoint a).app (op (zeroIndex n))).app
      (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌) f)) = a := fun a =>
    (congrArg ((H.map g.op).app (op ⦋0⦌)) (const_app_vertex _ _)).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) a) hc)
  rw [hg, op_comp, H.map_comp]
  fin_cases v
  · exact (congrArg (SSet.mapπ₀ (fst _ _ ≫ H.map g.op)) e).trans (congrArg SSet.π₀.mk (hend u))
  · exact (congrArg (SSet.mapπ₀ (snd _ _ ≫ H.map g.op)) e).trans (congrArg SSet.π₀.mk (hend c))

/-- The values of a homotopy coherent transformation are natural up to paths. -/
theorem π₀_mk_evalAt_map {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (φ : coherentNat F G _⦋0⦌) {d d' : D} (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt (G := G) d' ((F.map g).app _ x)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((G.map g).app _ ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)) := by
  have h₀ := congrArg SSet.yonedaEquiv (coherentNat.const_zero_comp_edge φ g x)
  have h₁ := congrArg SSet.yonedaEquiv (coherentNat.const_one_comp_edge φ g x)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h₀ h₁
  rw [SSet.yonedaEquiv_comp] at h₀
  exact (congrArg SSet.π₀.mk h₁).symm.trans ((congrArg (SSet.mapπ₀ (coherentNat.edge φ g x))
    (π₀_mk_vertex_eq (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) 1 0)).trans
      (congrArg SSet.π₀.mk h₀))

/-- The values of a homotopy coherent functor at cells in one path component lie in one. -/
theorem π₀_mk_evalAt_congr {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun A B).Obj) {k : Fin n → SimplexCategory}
    {p q : ((A.obj (1 : ℕ)).obj (op k)) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B (op k) p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B (op k) q).app (op ⦋0⦌) Z) := by
  let F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
    (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))
  let a : (A.obj (1 : ℕ)).obj (op k) ⟶ F.obj (((1 : ℕ), op k) : SegalGamma × _) :=
    lift (𝟙 _) (SSet.const (ULift.up (Quot.mk _ (toZero k))))
  have e := coherentNat.lift_const_evalAlong_app (G := Functor.uncurry.obj B)
    (((1 : ℕ), op k) : SegalGamma × _) a Z
  exact (congrArg SSet.π₀.mk (e p)).symm.trans
    ((congrArg (SSet.mapπ₀ (lift (SSet.const Z) (𝟙 _) ≫ coherentNat.evalAlong
      (F := F) (G := Functor.uncurry.obj B) (((1 : ℕ), op k) : SegalGamma × _) a)) h).trans
        (congrArg SSet.π₀.mk (e q)))

/-- A smooth function on the extended `1`-simplex that rises from `0` to `1`. -/
def rise (s : Fin 2 → ℝ) : ℝ := Real.smoothTransition (s 1)

/-- The rising function is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)

/-- The rising function has no negative value. -/
theorem rise_nonneg (s : Fin 2 → ℝ) : 0 ≤ rise s := Real.smoothTransition.nonneg _

/-- The rising function is at most `1`. -/
theorem rise_le_one (s : Fin 2 → ℝ) : rise s ≤ 1 := Real.smoothTransition.le_one _

/-- The interval from `3/4` to `1` growing to the unit interval. -/
def growing : IntSimplex 0 1 where
  a _ s := 3 / 4 * (1 - rise s.1)
  b _ _ := 1
  smooth_a _ := ⟨fun s => 3 / 4 * (1 - rise s),
    contDiff_const.mul (contDiff_const.sub contDiff_rise), fun _ => rfl⟩
  smooth_b _ := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
  lt _ s := by linarith [rise_nonneg s.1]
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

variable {n : ℕ}

/-- The growing interval in the direction `0` and the unit interval in the others. -/
def intervals (n : ℕ) : Fin (n + 1) → IntSimplex 0 1 :=
  Fin.cases growing fun _ => IntSimplex.unitFamily 0 1

/-- The function whose graph, turned round, moves from `t_0 - 1/2` to `1`. -/
def height (n : ℕ) (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  -((1 - rise q.2) * (q.1 0 - 1 / 2) + rise q.2)

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ (height n) := by
  have h1 : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ) => rise q.2 :=
    contDiff_rise.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ) => q.1 0 :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst
  exact (((contDiff_const.sub h1).mul (h2.sub contDiff_const)).add h1).neg

/-- The derivative of the height along the cube. -/
theorem fderiv_height (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) (w : Fin (n + 1) → ℝ) :
    fderiv ℝ (height n) q (w, 0) = -((1 - rise q.2) * w 0) := by
  have h1 : HasDerivAt (fun τ : ℝ => (q.1 + τ • w, q.2)) (w, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q.1).prodMk
      (hasDerivAt_const (0 : ℝ) q.2)
  have h2 := ((contDiff_height (n := n)).differentiable
    (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  refine h2.unique ?_
  have h3 := ((((((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (q.1 0)).sub_const
    (1 / 2)).const_mul (1 - rise q.2)).add_const (rise q.2)).neg
  exact h3.congr_deriv (by simp)

/-- The heights are bounded over the boxes. -/
theorem abs_height_le {q : (Fin (n + 1) → ℝ) × ExtSimplex 1} (hq : q ∈ boxFamily (intervals n)) :
    |height n (q.1, q.2.1)| ≤ 2 := by
  obtain ⟨h1, h2⟩ : 3 / 4 * (1 - rise q.2.1) < q.1 0 ∧ q.1 0 < 1 := hq 0
  have h3 := rise_nonneg q.2.1
  have h4 := rise_le_one q.2.1
  rw [height, abs_neg, abs_le]
  constructor <;> nlinarith

/-- The heights are negative over the boxes. -/
theorem height_neg {q : (Fin (n + 1) → ℝ) × ExtSimplex 1} (hq : q ∈ boxFamily (intervals n)) :
    height n (q.1, q.2.1) < 0 := by
  obtain ⟨h1, -⟩ : 3 / 4 * (1 - rise q.2.1) < q.1 0 ∧ q.1 0 < 1 := hq 0
  have h3 := rise_nonneg q.2.1
  have h4 := rise_le_one q.2.1
  rw [height, neg_lt_zero]
  nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 h4), sq_nonneg (rise q.2.1)]

/-- The moving cube with its standard framing. -/
theorem exists_framed (n : ℕ) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1) (fun _ => 0) 1,
      τ.I = intervals n ∧ ∀ z, z ∈ τ.graphInf ↔
        z.1.1.1 = Pi.single 0 (-height n (z.1.1.2.1, z.1.1.2.2.1)) ∧
        z.1.1.2 ∈ boxFamily (intervals n) ∧
        z.1.2.1 = Pi.single 0 ((1 - rise z.1.1.2.2.1) * z.1.2.2 0) ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ := by
  let σ := (StrSimplex.box (intervals n) PUnit.unit (E := Bundle.Trivial PUnit
    (EuclideanSpace ℝ (Fin (n + 1)))) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).shift 0
  obtain ⟨τ, hI, hG⟩ := CobordismProgram.Fold.exists_strSimplex_move σ contDiff_height
    (fun q hq => abs_height_le hq)
  have hρ : ∀ z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 1, z ∈ σ.graphInf ↔
        z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (intervals n) ∧ z.1.2.1 = 0 ∧
          z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ := by
    intro z
    rw [StrSimplex.graphInf_shift]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ y).1 hy
      refine ⟨?_, h2, ?_, h4⟩
      · funext i
        cases i <;> simp [GraphInf.shift, shiftInf, h1]
      · funext i
        cases i <;> simp [GraphInf.shift, shiftInf, h3]
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z, (StrSimplex.mem_graphInf_box _ _ _ z).2 ⟨h1, h2, h3, h4⟩, ?_⟩
      have h5 : shiftInf 0 (0 : ℕ → ℝ) = 0 := funext fun i => by cases i <;> rfl
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · simp [GraphInf.shift, h1, h5]
      · simp [GraphInf.shift, h3, h5]
  refine ⟨τ, hI, fun z => ?_⟩
  rw [hG, Set.mem_preimage, hρ]
  have hsingle : ∀ (v : ℕ → ℝ) (a : ℝ), Function.update v 0 (v 0 + a) = 0 ↔
      v = Pi.single 0 (-a) := by
    intro v a
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      rcases eq_or_ne i 0 with rfl | hi0
      · simpa [add_eq_zero_iff_eq_neg] using hi
      · simpa [hi0] using hi
    · rintro rfl
      funext i
      rcases eq_or_ne i 0 with rfl | hi0 <;> simp_all
  refine and_congr (hsingle _ _) (and_congr_right fun _ => and_congr ?_ Iff.rfl)
  refine (hsingle _ _).trans ?_
  rw [fderiv_height, neg_neg]

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] (x : X) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x))

/-- The graph of the moving cube with the structure of the frame `b`. -/
def movingGraph : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 1) :=
  {z | z.1.1.1 = Pi.single 0 (-height n (z.1.1.2.1, z.1.1.2.2.1)) ∧
    z.1.1.2 ∈ boxFamily (intervals n) ∧
    z.1.2.1 = Pi.single 0 ((1 - rise z.1.1.2.2.1) * z.1.2.2 0) ∧
    z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩}

/-- The moving cube where the rising function has the value `r`. -/
theorem mem_preimage_movingGraph {r : ℝ} {f : Fin 1 → Fin 2}
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0}
    (hr : rise (ExtSimplex.map f z.1.1.2.2).1 = r) :
    z ∈ GraphInf.map f ⁻¹' movingGraph x b ↔
      z.1.1.1 = Pi.single 0 ((1 - r) * (z.1.1.2.1 0 - 1 / 2) + r) ∧
        ((3 / 4 * (1 - r) < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧
          ∀ j : Fin n, 0 < z.1.1.2.1 j.succ ∧ z.1.1.2.1 j.succ < 1) ∧
        z.1.2.1 = Pi.single 0 ((1 - r) * z.1.2.2 0) ∧ z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩ := by
  subst hr
  refine and_congr (iff_of_eq (congrArg _ (congrArg _ (neg_neg _)))) (and_congr ?_ Iff.rfl)
  exact Fin.forall_fin_succ

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- The moving cube is a bordism with empty coloured boundary. -/
theorem exists_stable : ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1) 1
    (fun _ => 0) 1, q.1.1 = intervals n ∧ q.1.2 0 = movingGraph x b := by
  obtain ⟨τ, hI, hG⟩ := exists_framed n
  let p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1 (fun _ => 0) 1 :=
    ⟨(τ.I, fun _ => τ.graphInf), ⟨1, fun _ => ⟨τ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  refine ⟨p.postcomp (fun q => frameMap x b q.2) (isFibrewiseIso_frameMap x b 1), hI, ?_⟩
  have hb : ∀ w : Fin (n + 1) → ℝ, frameMap x b ⟨PUnit.unit, WithLp.toLp 2 w⟩ =
      ⟨x, ∑ i, w i • b i⟩ := fun w =>
    congrArg (TotalSpace.mk x) (b.sum_repr_symm (WithLp.toLp 2 w)).symm
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (hG y).1 hy
    exact ⟨h1, h2, h3, (congrArg (frameMap x b) h4).trans (hb _)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩), (hG _).2 ⟨h1, h2, h3, rfl⟩,
      Prod.ext rfl ((hb _).trans h4.symm)⟩

/-- The moving cube as an edge of the space of objects of the bordisms with coloured boundary. -/
def edge : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
    (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋1⦌ :=
  ⟨(intervals n, fun _ => movingGraph x b), by
    obtain ⟨q, hI, hG⟩ := exists_stable x b
    have hpos : ∀ z ∈ movingGraph x b, 0 < z.1.1.1 0 := by
      rintro z ⟨h1, h2, -⟩
      rw [h1, Pi.single_eq_same, neg_pos]
      exact height_neg h2
    refine ⟨q, hI, fun β => ?_, fun β => ?_⟩
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      rw [hG]
      exact GraphInf.isTransverse_of_disjoint_wall _
        (Set.disjoint_left.2 fun z hz hz0 => (hpos z hz).ne' hz0)
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      rw [hG]
      exact (Set.inter_eq_left.2 fun z hz => (hpos z hz).le).symm⟩

/-- The target of the interval with one coloured end. -/
def target : NUpleSimplicialSpace.Obj
    ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)) :=
  (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)).map
    (corner n 1).op).app (op ⦋0⦌)
      (PBordStrBdryGamma.colouredPoint x b)

/-- The graph of the interval with one coloured end. -/
theorem mem_colouredPoint (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0) :
    z ∈ (PBordStrBdryGamma.colouredPoint x b).1.2 0 ↔
      z.1.1.1 = Pi.single 0 (z.1.1.2.1 0 - 1 / 2) ∧
        (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ 1 / 2 ≤ z.1.1.2.1 0 ∧
        z.1.2.1 = Pi.single 0 (z.1.2.2 0) ∧ z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩ := by
  have hbox : ∀ q : (Fin (n + 1) → ℝ) × ExtSimplex 0,
      q ∈ boxFamily (PBordStrBdryGamma.colouredPoint x b).1.1 ↔ ∀ i, 0 < q.1 i ∧ q.1 i < 1 :=
    fun q => forall_congr' fun i => by cases i using Fin.cases <;> exact Iff.rfl
  have hone : ∀ v : Fin 1 → ℝ, extendZero 1 v = Pi.single 0 (v 0) := fun v => funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [extendZero]
    · simp [extendZero, hi]
  have hb : ∀ w : Fin (n + 1) → ℝ, b.repr.symm (WithLp.toLp 2 w) = ∑ i, w i • b i := fun w =>
    (b.sum_repr_symm (WithLp.toLp 2 w)).symm
  constructor
  · rintro ⟨⟨q, rfl⟩, hhalf⟩
    have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    have hv : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have hpos : 0 ≤ extendZero 1 q.1.1.1 0 := hhalf
    rw [extendZero_one_zero] at hpos
    have ht : 1 / 2 ≤ q.1.1.2.1 0 := by linarith
    exact ⟨(hone _).trans (congrArg _ hv), (hbox _).1 q.2.1.1, ht,
      (hone _).trans (congrArg _ hu), congrArg (TotalSpace.mk x) (hb _)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hM : ((fun _ => z.1.1.2.1 0 - 1 / 2 : Fin 1 → ℝ), z.1.1.2) ∈ (PBordSimplex.graphBox
        (PBordStrBdryGamma.colouredPoint x b).1.1 (ContinuousLinearMap.proj 0) (1 / 2)).M :=
      ⟨(hbox _).2 h2, rfl⟩
    refine ⟨⟨⟨((fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2), (fun _ => z.1.2.2 0, z.1.2.2)), hM,
      (mem_verticalSpace_graphBox _ _ _ hM _).2 rfl⟩, ?_⟩, ?_⟩
    · exact Prod.ext (Prod.ext (Prod.ext ((hone _).trans h1.symm) rfl)
        (Prod.ext ((hone _).trans h4.symm) rfl)) ((congrArg (TotalSpace.mk x) (hb _)).trans h5.symm)
    · show 0 ≤ z.1.1.1 0
      rw [h1, Pi.single_eq_same]
      linarith

/-- The value of the rising function at the ends of the `1`-simplex. -/
theorem rise_map (i : Fin 2) (s : ExtSimplex 0) :
    rise (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 = if i = 0 then 1 else 0 := by
  rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
  fin_cases i <;> simp [rise, SimplexCategory.δ, ExtSimplex.vertex]

/-- The path starts at the target of the interval with one coloured end. -/
theorem edge_δ_one : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E
    (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map (SimplexCategory.δ 1).op
      (edge x b) = target x b := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · cases i using Fin.cases with
      | zero =>
        exact (congrArg (fun r => 3 / 4 * (1 - r)) (rise_map 1 s)).trans
          (by simp : _ = (3 / 4 : ℝ))
      | succ i => rfl
    · cases i using Fin.cases <;> rfl
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    ext z
    refine (mem_preimage_movingGraph x b ((rise_map 1 z.1.1.2.2).trans (if_neg one_ne_zero))).trans
      ⟨?_, ?_⟩
    · rintro ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5, h6⟩
      simp only [sub_zero, one_mul, mul_one, add_zero] at h1 h2 h5
      exact ⟨(mem_colouredPoint x b z).2 ⟨h1, Fin.forall_fin_succ.2 ⟨⟨by linarith, h3⟩, h4⟩,
        by linarith, h5, h6⟩, Fin.forall_fin_succ.2 ⟨⟨h2, h3⟩, h4⟩⟩
    · rintro ⟨hz, hbox⟩
      obtain ⟨h1, h2, -, h4, h5⟩ := (mem_colouredPoint x b z).1 hz
      have h6 : 3 / 4 < z.1.1.2.1 0 := (hbox 0).1
      simp only [sub_zero, one_mul, mul_one, add_zero]
      exact ⟨h1, ⟨⟨h6, (h2 0).2⟩, fun j => h2 j.succ⟩, h4, h5⟩

/-- The path ends at the point. -/
theorem edge_δ_zero : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E
    (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map (SimplexCategory.δ 0).op
      (edge x b) =
      (((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).app
        (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (PBordStrGamma.point x b) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · cases i using Fin.cases with
      | zero =>
        exact (congrArg (fun r => 3 / 4 * (1 - r)) (rise_map 0 s)).trans (by simp : _ = (0 : ℝ))
      | succ i => rfl
    · cases i using Fin.cases <;> rfl
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    ext z
    refine (mem_preimage_movingGraph x b ((rise_map 0 z.1.1.2.2).trans (if_pos rfl))).trans
      ⟨?_, ?_⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h5, h6⟩
      simp only [sub_self, zero_mul, mul_zero, zero_add, Pi.single_zero] at h1 h2 h5
      refine ⟨(((0, z.1.1.2), z.1.2), z.2), (PBordStrGamma.mem_point_graph x b _).2
        ⟨rfl, Fin.forall_fin_succ.2 ⟨h2, h3⟩, h5, h6⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) rfl)
        (Prod.ext (funext fun i => ?_) rfl)) rfl
      · rw [h1]
        cases i <;> simp [GraphInf.shift, shiftInf]
      · rw [h5]
        cases i <;> simp [GraphInf.shift, shiftInf, h5]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (PBordStrGamma.mem_point_graph x b y).1 hy
      simp only [sub_self, zero_mul, mul_zero, zero_add, Pi.single_zero]
      refine ⟨funext fun i => ?_, ⟨h2 0, fun j => h2 j.succ⟩, funext fun i => ?_, h4⟩
      · cases i <;> simp [GraphInf.shift, shiftInf, h1]
      · cases i <;> simp [GraphInf.shift, shiftInf, h3]

/-- The target of the interval with one coloured end and the point lie in one path component. -/
theorem π₀_mk_target : SSet.π₀.mk (target x b) =
    SSet.π₀.mk (objMap ((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1)
      (n + 1)).app (1 : ℕ)) (PBordStrGamma.point x b)) :=
  SSet.π₀.sound (SSet.Edge.mk (edge x b) (edge_δ_one x b) (edge_δ_zero x b))

variable {x b} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {Zb : (symmMonoidalFun
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) B).Obj}
  {u c : (B.obj (1 : ℕ)).Obj} {f : ((B.obj (1 : ℕ)).homSpace u c).Obj}

/-- The ends of the interval with one coloured end have their values in the components of the ends
of a boundary arrow. -/
theorem π₀_mk_evalAt_corner
    (h : symmMonoidalFun.IsArrowValue Zb (PBordStrBdryGamma.colouredPoint x b) f) (v : Fin 2) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B (op (zeroIndex (n + 1)))
      ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)).map
        (corner n v).op).app (op ⦋0⦌) (PBordStrBdryGamma.colouredPoint x b))).app (op ⦋0⦌) Zb) =
      SSet.π₀.mk (![u, c] v) := by
  have h1 := congrArg (fun t => SSet.π₀.mk (((B.obj (1 : ℕ)).map (corner n v).op).app (op ⦋0⦌) t))
    h.1
  have h2 := symmMonoidalFun.π₀_mk_map_evalCell B (corner n v)
    (PBordStrBdryGamma.colouredPoint x b) (toZero _) Zb
  refine Eq.trans ?_ (h2.symm.trans (h1.symm.trans (π₀_mk_corner_fst _ f v)))
  exact congrArg (fun d => SSet.π₀.mk ((symmMonoidalFun.evalCell B _ d).app (op ⦋0⦌) Zb))
    (hom_zeroIndex_ext (toZero _) (corner n v ≫ toZero _))

/-- A boundary arrow of a theory ends in the component of its value at the point. -/
theorem π₀_mk_evalPoint
    (h : symmMonoidalFun.IsArrowValue Zb (PBordStrBdryGamma.colouredPoint x b) f) :
    SSet.π₀.mk ((PBordStrGamma.evalPoint x b B).app (op ⦋0⦌)
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion _ _ _ _) B) Zb)) =
      SSet.π₀.mk c := by
  have h4 : PBordStrGamma.evalPoint x b B =
      symmMonoidalFun.evalAt B (op (zeroIndex (n + 1))) (PBordStrGamma.point x b) :=
    symmMonoidalFun.evalObj_eq B _
  have h5 := symmMonoidalFun.evalAt_precomp_image
    (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1))
    (((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _) (PBordStrGamma.point x b) Zb
  rw [h4]
  exact (congrArg SSet.π₀.mk h5).trans ((π₀_mk_evalAt_congr Zb (π₀_mk_target x b)).symm.trans
    (π₀_mk_evalAt_corner h 1))

/-- A boundary arrow of a theory starts in the component of a unit object, the image of an object of
`B⟨0⟩`. -/
theorem exists_π₀_mk_eq_source
    (h : symmMonoidalFun.IsArrowValue Zb (PBordStrBdryGamma.colouredPoint x b) f) :
    ∃ e : (B.obj (0 : ℕ)).Obj,
      SSet.π₀.mk (objMap (B.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk u := by
  let A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1) :=
    PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)
  let s : NUpleSimplicialSpace.Obj (A.obj (1 : ℕ)) :=
    ((A.obj (1 : ℕ)).map (corner n 0).op).app (op ⦋0⦌) (PBordStrBdryGamma.colouredPoint x b)
  let a : NUpleSimplicialSpace.Obj (A.obj (0 : ℕ)) := objMap (A.map (InducedCategory.homMk
    { toFun := fun _ : Fin 2 => (0 : Fin 1), map_point := rfl } :
      @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ))) s
  have hs : objMap (A.map (SegalGamma.unitHom (1 : ℕ))) a = s := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    refine Eq.trans (Set.eq_empty_of_forall_notMem fun z hz => ?_) ?_
    · exact (Set.mem_iUnion.1 hz).choose.elim0
    · refine (Set.eq_empty_of_forall_notMem fun z hz => ?_).symm
      obtain ⟨-, -, h3, -⟩ := (mem_colouredPoint x b z).1 hz.1
      have h4 : z.1.1.2.1 0 < 1 / 4 := (hz.2 0).2
      linarith
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op (zeroIndex (n + 1))
  have key : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), (Functor.uncurry.obj C).map
      ((Prod.sectL SegalGamma k).map (SegalGamma.unitHom (1 : ℕ))) =
        (C.map (SegalGamma.unitHom (1 : ℕ))).app k := fun C =>
    (congrArg (fun t => (C.map (SegalGamma.unitHom (1 : ℕ))).app k ≫ t)
      ((C.obj (1 : ℕ)).map_id k)).trans (Category.comp_id _)
  let F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
    (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} (n + 1)).obj
      (zeroIndex (n + 1)))
  let g := (Prod.sectL SegalGamma k).map (SegalGamma.unitHom (1 : ℕ))
  let y : (F.obj ((Prod.sectL SegalGamma k).obj (0 : ℕ))) _⦋0⦌ := ⟨a, ULift.up (Quot.mk _ (𝟙 _))⟩
  have hy : (F.map g).app (op ⦋0⦌) y = ⟨s, ULift.up (Quot.mk _ (toZero _))⟩ :=
    Prod.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) a) (key A)).trans hs)
      (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
  let w := (coherentNat.evalAt (F := F) (G := Functor.uncurry.obj B) _ y).app (op ⦋0⦌) Zb
  refine ⟨w, (congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) w)) (key B)).symm.trans
    ((π₀_mk_evalAt_map (F := F) (G := Functor.uncurry.obj B) Zb g y).symm.trans ?_)⟩
  rw [hy]
  exact π₀_mk_evalAt_corner h 0

end

end Checks.BoundaryArrow
