import Canon.HigherFusion.Ribbon.Proofs.FixedIntervals
import Canon.HigherFusion.Ribbon.Proofs.OrientedLabels
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace

/-!
# Framed tangles with any intervals

A tangle labelled by frames of its normal planes is framed by a family of rotations over its
parameters with, along its curves, paths of matrices of positive determinant from its
trivialisation to them.  The framed tangles with their selection of intervals form a triple
simplicial space over the tangles, and the operations on the intervals carry the paths along: a cut
restricts them and a move of the coordinates multiplies them by the straight path from its
derivative to the unit.

## Main definitions

* `HigherFusion.FramedLabelled`: framed tangles with any intervals.
* `HigherFusion.FramedTang`: their space, and `HigherFusion.framedToLabelled` forgetting frames.
* `HigherFusion.FramedLabelled.within`, `HigherFusion.FramedLabelled.toIntervals`: cuts and moves.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set
open TangleGeneral.Generation TangleGeneral.Labels

open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The points of space of a labelled tangle. -/
def curvesOf (ρ : LabelledSimplex (normalPlane 2 1) k l) : Set (SpacePoint l) :=
  {x | ((0, x) : Total 0 3 l) ∈ ρ.M}

/-- The trivialisation at a point of space of a labelled tangle. -/
def normalAt (ρ : LabelledSimplex (normalPlane 2 1) k l) (x : SpacePoint l) :
    (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  (OrientedTangSimplex.ofLabelled ρ).normal (0, x)

/-- On the curves the trivialisation is that of the label. -/
theorem normalAt_of_mem (ρ : LabelledSimplex (normalPlane 2 1) k l) {x : SpacePoint l}
    (hx : x ∈ curvesOf ρ) :
    normalAt ρ x = normalOfFrame (ρ.label ⟨fibrePoint (0, x), hx⟩).1 :=
  dif_pos hx

/-- A framed tangle with any intervals. -/
structure FramedLabelled (k : Fin 3 → ℕ) (l : ℕ) where
  /-- The tangle. -/
  tangle : LabelledSimplex (normalPlane 2 1) k l
  /-- The rotations. -/
  rot : C(ExtSimplex l, Matrix.rotationGroup 3)
  /-- The paths of matrices. -/
  frame : SpacePoint l → I → Matrix (Fin 3) (Fin 3) ℝ
  isFrame : IsFrameOn (curvesOf tangle) rot frame (normalAt tangle)

namespace FramedLabelled

/-- Framed tangles with the same data are equal. -/
@[ext]
theorem ext' {a b : FramedLabelled k l} (h₀ : a.tangle = b.tangle) (h₁ : a.rot = b.rot)
    (h₂ : a.frame = b.frame) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- The pullback along a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (a : FramedLabelled k l) : FramedLabelled k m where
  tangle := a.tangle.spatial f
  rot := rotOver f a.rot
  frame x := a.frame (overParam f x)
  isFrame := a.isFrame.restrict f fun x hx => by
    rw [normalAt_of_mem _ (show x ∈ curvesOf (a.tangle.spatial f) from hx),
      normalAt_of_mem _ (show overParam f x ∈ curvesOf a.tangle from hx)]
    rfl

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (a : FramedLabelled k l) : a.spatial id = a :=
  ext' a.tangle.spatial_id (rotOver_id a.rot) (funext fun x => congrArg a.frame (overParam_id x))

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (a : FramedLabelled k l') : a.spatial (g ∘ f) = (a.spatial g).spatial f :=
  ext' (LabelledSimplex.spatial_comp f g a.tangle) (rotOver_comp g f a.rot)
    (funext fun x => congrArg a.frame (overParam_comp g f x))

/-- Frames restricted to a part of the curves with the same trivialisation. -/
theorem isFrameOn_indicator (a : FramedLabelled k l) {ρ : LabelledSimplex (normalPlane 2 1) k' l}
    (h : curvesOf ρ ⊆ curvesOf a.tangle)
    (hn : ∀ x ∈ curvesOf ρ, normalAt ρ x = normalAt a.tangle x) :
    IsFrameOn (curvesOf ρ) a.rot ((curvesOf ρ).indicator a.frame) (normalAt ρ) where
  eq_zero x hx t := congrFun (indicator_of_notMem hx _) t
  continuousOn := (a.isFrame.continuousOn.mono (prod_mono_left h)).congr fun z hz =>
    congrFun (indicator_of_mem hz.1 _) z.2
  det_pos x hx t := by
    rw [indicator_of_mem hx]
    exact a.isFrame.det_pos x (h hx) t
  frame_one x hx := by
    rw [indicator_of_mem hx]
    exact a.isFrame.frame_one x (h hx)
  rows x hx := by
    rw [indicator_of_mem hx, hn x hx]
    exact a.isFrame.rows x (h hx)

/-- A framed tangle cut down to intervals inside its own. -/
def within (a : FramedLabelled k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i)) : FramedLabelled k l where
  tangle := labelledWithin a.tangle J hJ
  rot := a.rot
  frame := (curvesOf (labelledWithin a.tangle J hJ)).indicator a.frame
  isFrame := a.isFrameOn_indicator (fun _ hx => hx.1) fun x hx => by
    rw [normalAt_of_mem _ hx, normalAt_of_mem a.tangle (x := x) hx.1]
    rfl

/-- The selection of intervals. -/
def reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (a : FramedLabelled k l) :
    FramedLabelled k' l where
  tangle := a.tangle.reindex g
  rot := a.rot
  frame := (curvesOf (a.tangle.reindex g)).indicator a.frame
  isFrame := a.isFrameOn_indicator (fun _ hx => hx.1) fun x hx => by
    rw [normalAt_of_mem _ hx, normalAt_of_mem a.tangle (x := x) hx.1]
    rfl

/-- A framed tangle moved along the box coordinates. -/
def move (φ : BoxMove 3 l) (a : FramedLabelled k l) : FramedLabelled k l where
  tangle := moveLabelled (k := 2) (n := 1) φ a.tangle
  rot := a.rot
  frame x t := a.frame (fun i => φ.toFun i x.2 (x.1 i), x.2) t *
    Matrix.diagonal fun i => (1 - (t : ℝ)) * deriv (φ.toFun i x.2) (x.1 i) + t
  isFrame := by
    have hc : Continuous fun x : SpacePoint l =>
        ((fun i => φ.toFun i x.2 (x.1 i), x.2) : SpacePoint l) :=
      (continuous_pi fun i => (φ.continuous_toFun i).comp
        (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))).prodMk continuous_snd
    refine ⟨fun x hx t => ?_, ?_, fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [a.isFrame.eq_zero _ (fun h => hx h) t, Matrix.zero_mul]
    · refine ContinuousOn.mul (a.isFrame.continuousOn.comp
        (hc.prodMap continuous_id).continuousOn fun z hz => ⟨hz.1, trivial⟩) ?_
      refine (continuous_pi fun i => ?_ : Continuous fun z : SpacePoint l × I => fun i =>
        (1 - (z.2 : ℝ)) * deriv (φ.toFun i z.1.2) (z.1.1 i) + z.2).matrix_diagonal.continuousOn
      have ht : Continuous fun z : SpacePoint l × I => (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub ht).mul ((φ.continuous_deriv i).comp
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst))))).add ht
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      refine mul_pos (a.isFrame.det_pos _ hx t) (Finset.prod_pos fun i _ => ?_)
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [h]
        norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (φ.deriv_pos i _ _)) t.2.1
    · rw [a.isFrame.frame_one _ hx]
      simp
    · refine ContinuousLinearMap.ext fun v => ?_
      have h := congrArg (fun L => L (fun i => deriv (φ.toFun i x.2) (x.1 i) * v i))
        (a.isFrame.rows _ hx)
      rw [normalAt_of_mem _ hx]
      refine Eq.trans ?_ (h.trans ?_)
      · funext i
        simp only [planeRows_apply]
        rw [← Matrix.mulVec_mulVec]
        congr 2
        funext j
        simp [Matrix.mulVec_diagonal]
      · rw [normalAt_of_mem a.tangle hx]
        change EuclideanSpace.equiv (Fin 2) ℝ ((a.tangle.label _).1 (spaceVector _)) =
          EuclideanSpace.equiv (Fin 2) ℝ ((a.tangle.label _).1 (stretchMap φ _ _ (spaceVector v)))
        refine congrArg (EuclideanSpace.equiv (Fin 2) ℝ) ?_
        refine congrArg₂ (fun L u => L u) (congrArg Subtype.val (a.tangle.label_congr
          (Prod.ext ?_ rfl))) ?_
        · ext (i | i)
          · exact i.elim0
          · rfl
        · ext (i | i)
          · exact i.elim0
          · rfl

/-- Moves commute with restriction of the parameter. -/
theorem move_spatial (φ : BoxMove 3 l) (f : Fin (m + 1) → Fin (l + 1))
    (a : FramedLabelled k l) : (a.move φ).spatial f = (a.spatial f).move (φ.spatial f) :=
  ext' (moveLabelled_spatial (k := 2) (n := 1) φ f a.tangle) rfl rfl

/-- A move that changes no coordinate changes no framed tangle. -/
theorem move_of_forall_eq (φ : BoxMove 3 l) (h : ∀ i s t, φ.toFun i s t = t)
    (a : FramedLabelled k l) : a.move φ = a := by
  refine ext' (moveLabelled_of_forall_eq (k := 2) (n := 1) φ h a.tangle) rfl
    (funext fun x => funext fun t => ?_)
  have hfun : ∀ i, φ.toFun i x.2 = fun t => t := fun i => funext (h i x.2)
  have hx : ((fun i => φ.toFun i x.2 (x.1 i), x.2) : SpacePoint l) = x :=
    Prod.ext (funext fun i => h i _ _) rfl
  change a.frame _ t * _ = _
  rw [hx]
  simp [hfun]

/-- Cuts commute with restriction of the parameter. -/
theorem within_compat (f : Fin (m + 1) → Fin (l + 1)) {a : FramedLabelled k l}
    {a' : FramedLabelled k m} (e : a.spatial f = a') {J : ∀ i, IntSimplex (k i) l}
    {J' : ∀ i, IntSimplex (k i) m} (eJ : ∀ i, (J i).spatial f = J' i)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i))
    (hJ' : ∀ i, IntervalsWithin (a'.tangle.I i) (J' i)) :
    (a.within J hJ).spatial f = a'.within J' hJ' := by
  subst e
  obtain rfl : (fun i => (J i).spatial f) = J' := funext eJ
  refine ext' (labelledWithin_spatial f a.tangle J hJ _ hJ' rfl) rfl (funext fun x => ?_)
  change (curvesOf (labelledWithin a.tangle J hJ)).indicator a.frame (overParam f x) =
    (curvesOf (labelledWithin (a.tangle.spatial f) (fun i => (J i).spatial f) hJ')).indicator
      (fun y => a.frame (overParam f y)) x
  by_cases hx : x ∈ curvesOf (labelledWithin (a.tangle.spatial f) (fun i => (J i).spatial f) hJ')
  · rw [indicator_of_mem hx, indicator_of_mem
      (show overParam f x ∈ curvesOf (labelledWithin a.tangle J hJ) from hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem
      (show overParam f x ∉ curvesOf (labelledWithin a.tangle J hJ) from hx)]

/-- Cutting to its own intervals changes nothing. -/
theorem within_of_eq (a : FramedLabelled k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i)) (h : J = a.tangle.I) :
    a.within J hJ = a := by
  have e := labelledWithin_of_eq a.tangle J hJ h
  refine ext' e rfl (funext fun x => funext fun t => ?_)
  change (curvesOf (labelledWithin a.tangle J hJ)).indicator a.frame x t = a.frame x t
  rw [e]
  by_cases hx : x ∈ curvesOf a.tangle
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact (a.isFrame.eq_zero x hx t).symm

/-- Cutting depends on the intervals alone. -/
theorem within_congr (a : FramedLabelled k l) {J J' : ∀ i, IntSimplex (k i) l} (h : J = J')
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i))
    (hJ' : ∀ i, IntervalsWithin (a.tangle.I i) (J' i)) : a.within J hJ = a.within J' hJ' := by
  subst h
  rfl

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (a : FramedLabelled k l) : a.reindex (fun _ => OrderHom.id) = a := by
  have e := LabelledSimplex.reindex_id a.tangle
  refine ext' e rfl (funext fun x => funext fun t => ?_)
  change (curvesOf (a.tangle.reindex fun _ => OrderHom.id)).indicator a.frame x t = a.frame x t
  rw [e]
  by_cases hx : x ∈ curvesOf a.tangle
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact (a.isFrame.eq_zero x hx t).symm

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (a : FramedLabelled k l) :
    (a.reindex g).reindex h = a.reindex fun i => (g i).comp (h i) := by
  have e := LabelledSimplex.reindex_comp g h a.tangle
  refine ext' e rfl (funext fun x => ?_)
  change (curvesOf ((a.tangle.reindex g).reindex h)).indicator
      ((curvesOf (a.tangle.reindex g)).indicator a.frame) x =
    (curvesOf (a.tangle.reindex fun i => (g i).comp (h i))).indicator a.frame x
  rw [← e, indicator_indicator, inter_eq_left.2 (fun y hy => hy.1)]

/-- Pulling back commutes with selecting intervals. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (a : FramedLabelled k l) :
    (a.reindex g).spatial f = (a.spatial f).reindex g := by
  refine ext' (LabelledSimplex.spatial_reindex f g a.tangle :) rfl (funext fun x => ?_)
  change (curvesOf (a.tangle.reindex g)).indicator a.frame (overParam f x) =
    (curvesOf ((a.tangle.spatial f).reindex g)).indicator (fun y => a.frame (overParam f y)) x
  by_cases hx : x ∈ curvesOf ((a.tangle.spatial f).reindex g)
  · rw [indicator_of_mem hx,
      indicator_of_mem (show overParam f x ∈ curvesOf (a.tangle.reindex g) from hx)]
  · rw [indicator_of_notMem hx,
      indicator_of_notMem (show overParam f x ∉ curvesOf (a.tangle.reindex g) from hx)]

/-- A framed tangle cut down to small separated intervals and moved to intervals `J`. -/
def toIntervals (a : FramedLabelled k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (a.tangle.I i) (S i)) (hS' : ∀ i, IsSeparatedFamily (S i))
    (J : ∀ i, IntSimplex (k i) l) (hJ : ∀ i, IsSeparatedFamily (J i)) : FramedLabelled k l :=
  (a.within S hS).move (transportMove J S hJ hS')

/-- The intervals of the result. -/
theorem toIntervals_I (a : FramedLabelled k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (a.tangle.I i) (S i)) (hS' : ∀ i, IsSeparatedFamily (S i))
    (J : ∀ i, IntSimplex (k i) l) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    (a.toIntervals S hS hS' J hJ).tangle.I = J :=
  intervals_transportMove J S hJ hS'

/-- The passage depends on the intervals alone. -/
theorem toIntervals_congr (a : FramedLabelled k l) {S S' : ∀ i, IntSimplex (k i) l} (h : S = S')
    {J J' : ∀ i, IntSimplex (k i) l} (h' : J = J')
    (hS : ∀ i, IntervalsWithin (a.tangle.I i) (S i)) (hS₁ : ∀ i, IsSeparatedFamily (S i))
    (hJ : ∀ i, IsSeparatedFamily (J i))
    (hS' : ∀ i, IntervalsWithin (a.tangle.I i) (S' i)) (hS₁' : ∀ i, IsSeparatedFamily (S' i))
    (hJ' : ∀ i, IsSeparatedFamily (J' i)) :
    a.toIntervals S hS hS₁ J hJ = a.toIntervals S' hS' hS₁' J' hJ' := by
  subst h h'
  rfl

/-- Towards the intervals themselves nothing is moved. -/
theorem toIntervals_self (a : FramedLabelled k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (a.tangle.I i) (S i)) (hS' : ∀ i, IsSeparatedFamily (S i))
    (J : ∀ i, IntSimplex (k i) l) (h : J = S) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    a.toIntervals S hS hS' J hJ = a.within S hS :=
  move_of_forall_eq _ (transportMove_self J S h hJ hS') _

/-- The passage commutes with restriction of the parameter. -/
theorem toIntervals_compat (f : Fin (m + 1) → Fin (l + 1)) {a : FramedLabelled k l}
    {a' : FramedLabelled k m} (e : a.spatial f = a') {S T : ∀ i, IntSimplex (k i) l}
    {S' T' : ∀ i, IntSimplex (k i) m} (eS : ∀ i, (S i).spatial f = S' i)
    (eT : ∀ i, (T i).spatial f = T' i) (hS : ∀ i, IntervalsWithin (a.tangle.I i) (S i))
    (hs : ∀ i, IsSeparatedFamily (S i)) (hT : ∀ i, IsSeparatedFamily (T i))
    (hS' : ∀ i, IntervalsWithin (a'.tangle.I i) (S' i)) (hs' : ∀ i, IsSeparatedFamily (S' i))
    (hT' : ∀ i, IsSeparatedFamily (T' i)) :
    (a.toIntervals S hS hs T hT).spatial f = a'.toIntervals S' hS' hs' T' hT' := by
  obtain rfl : (fun i => (S i).spatial f) = S' := funext eS
  obtain rfl : (fun i => (T i).spatial f) = T' := funext eT
  refine (move_spatial _ f _).trans ?_
  rw [transportMove_spatial, within_compat f e (fun _ => rfl) hS hS']
  rfl

end FramedLabelled

/-- The space of framed tangles. -/
def FramedTang : HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj := fun L => FramedLabelled (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (FramedLabelled.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext a : 3
        exact a.spatial_id
      map_comp := fun f g => by
        ext a : 3
        exact FramedLabelled.spatial_comp g.unop.toOrderHom f.unop.toOrderHom a }
  map g :=
    { app := fun L => TypeCat.ofHom (FramedLabelled.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext a : 3
        exact (FramedLabelled.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) a).symm }
  map_id K := by
    ext L a : 4
    exact a.reindex_id
  map_comp g h := by
    ext L a : 4
    exact (FramedLabelled.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) a).symm

/-- Forgetting the frames. -/
def framedToLabelled : FramedTang ⟶ Labelled (normalPlane 2 1) where
  app _ := { app := fun _ => TypeCat.ofHom FramedLabelled.tangle, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion

end
