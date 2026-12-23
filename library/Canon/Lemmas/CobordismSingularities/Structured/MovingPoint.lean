import Canon.CobordismSingularities.Structured.SmoothedFibres
import Canon.Lemmas.CobordismSingularities.Structured.SimpleData
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# A point as link that moves with the label

A datum of length one in dimension one over the line: the link at the label `x` is one point, at
the place `|x|` on the first coordinate, which is continuous and not smooth in `x`.

## Main definitions

* `CobordismSingularities.MovingPoint.movingDatum`: this datum.
* `CobordismSingularities.MovingPoint.movingFrames`: the frames over the first coordinate of the
  parameters of an edge, a line.
* `CobordismSingularities.MovingPoint.originGraph`: the moves of all these points to the origin.
-/

namespace CobordismSingularities.MovingPoint

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

open SimpleData

/-- The place of the point over `x`. -/
noncomputable def place (x : ℝ) : ℕ → ℝ :=
  shiftInf |x| 0

/-- The place, in one coordinate. -/
theorem place_eq (x : ℝ) : place x = extendZero 1 fun _ => |x| :=
  funext fun p => by cases p <;> simp [place, shiftInf, extendZero]

/-- The place varies continuously. -/
theorem continuous_place : Continuous place :=
  continuous_pi fun p => by
    cases p
    · exact continuous_abs
    · exact continuous_const

/-- Trivial bundles over the line with the moving point, valued in the radial component, as
link. -/
noncomputable def movingShape : StructuredShape 1 1 :=
  ⟨fun j => { Base := ℝ, Fiber := Trivial ℝ (EuclideanSpace ℝ (Fin (1 - (j : ℕ)))) },
    fun _ _ => {q | q.1.1 = (place q.1.2.2.proj, 0) ∧
      q.2 = ⟨(0 : ℝ), WithLp.toLp 2 fun _ => q.1.2.1⟩},
    fun _ _ _ => ∅⟩

/-- The points and vectors of the link: the place at rest. -/
theorem linkVectors_movingShape (x : ℝ) (q : PointVector) :
    (x, q) ∈ movingShape.linkVectors 0 0 ↔ q = (place x, 0) := by
  constructor
  · rintro ⟨z, ⟨h1, -⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h1
  · rintro rfl
    exact ⟨((((place x, 0) : PointVector), ((0 : ℝ), (⟨x, (0 : EuclideanSpace ℝ (Fin 0))⟩ :
        (movingShape.bundle (Fin.succ 0)).Total))),
      (⟨(0 : ℝ), WithLp.toLp 2 fun _ => (0 : ℝ)⟩ : (movingShape.bundle 0).Total)),
      ⟨rfl, rfl⟩, rfl⟩

/-- The coordinates of the line of the box are a radial component. -/
theorem eq_linkDirection (u : Fin 1 → ℝ) : u = linkDirection 1 0 (u 0) 0 :=
  funext fun d => by simp [linkDirection, Fin.fin_one_eq_zero d]

/-- The moving point is a fibre. -/
theorem isLinkFibre_movingShape
    (α : OrthonormalFrameB (1 - (((0 : Fin 1) : ℕ) + 1)) (movingShape.bundle (Fin.succ 0)).Fiber) :
    movingShape.IsLinkFibre 0 α := by
  let τ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial ℝ (EuclideanSpace ℝ (Fin 1))) (0 + 1) 1 1
      (fun d => (morphismIndex 1 0 d).len) 0 :=
    (StrSimplex.box (linkIntervals 1 0) (0 : ℝ)
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm).shift |(show ℝ from α.proj)|
  refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
  have h : IsBundleStratum (j := 0) 0 (linkIntervals 1 0) fun _ : Fin 1 => τ.graphInf :=
    (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0 + 1, fun _ => ⟨τ, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  have hz : shiftInf (0 : ℝ) (0 : ℕ → ℝ) = 0 := funext fun p => by cases p <;> rfl
  have e : τ.graphInf = movingShape.frameCylinder 0 α 0 := by
    ext z
    simp only [τ, StrSimplex.graphInf_shift, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ u).1 hu
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), u.1.2.2 0, 0,
        eq_linkDirection _, Prod.ext (congrArg (shiftInf _) h1)
          ((congrArg (shiftInf 0) h3).trans hz), h4.trans ?_⟩
      exact congrArg (fun v => (⟨(0 : ℝ), WithLp.toLp 2 v⟩ : (movingShape.bundle 0).Total))
        (funext fun d => congrArg u.1.2.2 (Fin.fin_one_eq_zero d))
    · rintro ⟨h2, -, b, v, hv, h1, h4⟩
      refine ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, h4.trans ?_⟩, ?_⟩
      · exact congrArg (fun u => (⟨(0 : ℝ), WithLp.toLp 2 u⟩ : (movingShape.bundle 0).Total))
          (funext fun d => by
            show b = z.1.2.2 d
            rw [hv]
            simp [linkDirection, Fin.fin_one_eq_zero d])
      · exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst h1 :).symm rfl)
          (Prod.ext (hz.trans (congrArg Prod.snd h1 :).symm) rfl)) rfl
  exact e ▸ h

/-- A continuously varying constant is a continuous family of smooth maps. -/
theorem isSmoothFamily_const {A : Type} [TopologicalSpace A] (U : Set A) {r r' : ℕ}
    {c : A → Fin r' → ℝ} (hc : Continuous c) :
    IsSmoothFamily U fun (a : A) (_ : Fin r → ℝ) => c a :=
  ⟨fun _ _ => contDiff_const, fun q => by
    rcases q with _ | q
    · refine ((continuousMultilinearCurryFin0 ℝ (Fin r → ℝ)
        (Fin r' → ℝ)).symm.continuous.comp (hc.comp continuous_fst)).continuousOn.congr
          fun p _ => ?_
      exact congrFun iteratedFDeriv_zero_eq_comp p.2
    · refine (continuousOn_const (c := 0)).congr fun p _ => ?_
      beta_reduce
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q)]
      rfl⟩

/-- The moving point is a bundle of links. -/
theorem isLinkBundle_movingShape : movingShape.IsLinkBundle 0 := by
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
    fun x₀ => ⟨Set.univ, 1, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ =>
      ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun q => ⟨(0 : ℝ), WithLp.toLp 2 fun _ => q.1.2.1⟩, ?_, ?_⟩
    · refine (Bundle.Trivial.isInducing_toProd ℝ _).continuous_iff.2
        (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
    · ext z
      constructor
      · intro hz
        exact ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl hz.2.symm⟩
      · rintro ⟨⟨q, w, hw, rfl⟩, rfl⟩
        exact ⟨hw.1, rfl⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    let P : ℝ → PointVector := fun x => (place x, 0)
    have hP : Continuous P := continuous_place.prodMk continuous_const
    have h0 : (0 : ℕ → ℝ) = extendZero 1 (0 : Fin 1 → ℝ) := funext fun i => by simp [extendZero]
    refine ⟨fun p => P (show ℝ from p.1), fun _ => P (show ℝ from x₀),
      (hP.comp continuous_fst).continuousOn, continuousOn_const, fun x _ => ⟨fun q hq => ?_,
        fun q hq => ?_⟩, fun (x : ℝ) _ _ => |x|,
      isSmoothFamily_const (A := ℝ) Set.univ (continuous_pi fun _ => continuous_abs),
      fun x _ q hq => ⟨fun _ => |(show ℝ from x₀)|, 0, ?_, ?_⟩⟩
    · exact ⟨(linkVectors_movingShape x _).2 rfl, ((linkVectors_movingShape _ q).1 hq).symm⟩
    · exact ⟨(linkVectors_movingShape _ _).2 rfl, ((linkVectors_movingShape x q).1 hq).symm⟩
    · exact ((linkVectors_movingShape _ q).1 hq).trans (Prod.ext (place_eq _) h0)
    · exact Prod.ext (place_eq _) (h0.trans (by simp))

/-- The datum of a point moving along with its label over the line. -/
noncomputable def movingDatum : StructuredSingularityDatum 1 1 where
  length_le := le_rfl
  bundle := movingShape.1
  link := movingShape.2.1
  linkWall := movingShape.2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkFibre_movingShape α
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkBundle_movingShape

/-- The frames over the first coordinates of the parameters of an edge. -/
noncomputable def movingFrames : C(ExtSimplex 1, movingDatum.TopFrame) :=
  ⟨fun s => (⟨s.1 0, EuclideanSpace.basisFun (Fin 0) ℝ⟩ :
      OrthonormalFrameB 0 (Trivial ℝ (EuclideanSpace ℝ (Fin 0)))),
    OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      (((continuous_apply 0).comp continuous_subtype_val).prodMk
        (continuous_pi fun a => a.elim0))⟩

/-- Every point moved to the origin. -/
def originGraph : SmoothingGraph 0 1 :=
  fun _ => {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = 0}

end CobordismSingularities.MovingPoint
