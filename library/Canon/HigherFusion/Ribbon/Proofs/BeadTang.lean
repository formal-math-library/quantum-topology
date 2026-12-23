import Canon.HigherFusion.Ribbon.Proofs.BeadHeight
import Canon.HigherFusion.Ribbon.Proofs.FramedLabels

/-!
# Framed tangles with colours and beads, with any intervals

A framed tangle with the rotation `1`, a colour and a height with beads on its curves, the beads
in no interval of any direction.  The colours and heights are carried along by restrictions of
the parameters, selections and cuts of intervals, and moves of the coordinates, so these tangles
form a space indexed by numbers of intervals.

## Main definitions

* `HigherFusion.InIntervals`: a point has a coordinate in an interval.
* `HigherFusion.BeadLabelled`: the tangles.
* `HigherFusion.BeadLabelled.within`, `HigherFusion.BeadLabelled.toIntervals`: cuts and moves.
* `HigherFusion.BeadTang S c`: their space.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open TangleGeneral.Generation TangleGeneral.Labels

open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

variable {S : Type} {c : ℕ} {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- Some coordinate of the point lies in an interval of its direction. -/
def InIntervals (I : ∀ i, IntSimplex (k i) l) (x : SpacePoint l) : Prop :=
  ∃ i j, (I i).a j x.2 ≤ x.1 i ∧ x.1 i ≤ (I i).b j x.2

/-- Intervals inside others are inside them. -/
theorem InIntervals.of_within {I J : ∀ i, IntSimplex (k i) l}
    (h : ∀ i, IntervalsWithin (I i) (J i)) {x : SpacePoint l} (hx : InIntervals J x) :
    InIntervals I x :=
  let ⟨i, j, h₁, h₂⟩ := hx
  ⟨i, j, (h i j x.2).1.trans h₁, h₂.trans (h i j x.2).2⟩

/-- A framed tangle with the rotation `1`, a colour and a height with beads. -/
structure BeadLabelled (S : Type) (c : ℕ) (k : Fin 3 → ℕ) (l : ℕ) extends FramedLabelled k l where
  rot_eq : rot = ContinuousMap.const _ 1
  /-- The colour. -/
  colour : SpacePoint l → Option S
  /-- The height. -/
  height : SpacePoint l → ℝ
  isBead : IsBeadHeight c (curvesOf tangle) (normalAt tangle) (InIntervals tangle.I) colour height

namespace BeadLabelled

/-- Tangles with beads with the same data are equal. -/
@[ext]
theorem ext' {a b : BeadLabelled S c k l} (h₀ : a.toFramedLabelled = b.toFramedLabelled)
    (h₁ : a.colour = b.colour) (h₂ : a.height = b.height) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- The pullback along a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (a : BeadLabelled S c k l) : BeadLabelled S c k m where
  toFramedLabelled := a.toFramedLabelled.spatial f
  rot_eq := (congrArg (rotOver f) a.rot_eq).trans rfl
  colour x := a.colour (overParam f x)
  height x := a.height (overParam f x)
  isBead := by
    refine a.isBead.comap (g := overParam f) (τ := ExtSimplex.map f) (fun _ => rfl) ?_
      (A := fun _ => ContinuousLinearMap.id ℝ _) (fun x => hasFDerivAt_id x.1) (fun _ => by simp)
      (fun x hx => ?_) fun x _ hc => hc
    · exact contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp
        ((contDiff_retractToSimplex _).comp contDiff_snd))
    · refine Eq.trans ?_ (ContinuousLinearMap.comp_id _).symm
      exact ((normalAt_of_mem (a.tangle.spatial f) (x := x) hx).trans rfl).trans
        (normalAt_of_mem a.tangle (x := overParam f x) hx).symm

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (a : BeadLabelled S c k l) : a.spatial id = a :=
  ext' a.toFramedLabelled.spatial_id (funext fun x => congrArg a.colour (overParam_id x))
    (funext fun x => congrArg a.height (overParam_id x))

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (a : BeadLabelled S c k l') : a.spatial (g ∘ f) = (a.spatial g).spatial f :=
  ext' (FramedLabelled.spatial_comp f g a.toFramedLabelled)
    (funext fun x => congrArg a.colour (overParam_comp g f x))
    (funext fun x => congrArg a.height (overParam_comp g f x))

/-- The part of a tangle with beads on a framed tangle on a part of its curves. -/
def onPart (a : BeadLabelled S c k l) (b : FramedLabelled k' l) (hrot : b.rot = a.rot)
    (hM : curvesOf b.tangle ⊆ curvesOf a.tangle)
    (hν : ∀ x ∈ curvesOf b.tangle, normalAt b.tangle x = normalAt a.tangle x)
    (hI : ∀ x, InIntervals b.tangle.I x → InIntervals a.tangle.I x) :
    BeadLabelled S c k' l where
  toFramedLabelled := b
  rot_eq := hrot.trans a.rot_eq
  colour := colourOn (curvesOf b.tangle) a.colour
  height := (curvesOf b.tangle).indicator a.height
  isBead := a.isBead.mono hM hν fun x _ => hI x

/-- A tangle with beads cut down to intervals inside its own. -/
def within (a : BeadLabelled S c k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i)) : BeadLabelled S c k l :=
  a.onPart (a.toFramedLabelled.within J hJ) rfl (fun _ hx => hx.1)
    (fun x hx => by
      rw [normalAt_of_mem _ hx, normalAt_of_mem a.tangle (x := x) hx.1]
      rfl)
    fun _ hx => InIntervals.of_within hJ hx

/-- The selection of intervals. -/
def reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (a : BeadLabelled S c k l) :
    BeadLabelled S c k' l :=
  a.onPart (a.toFramedLabelled.reindex g) rfl (fun _ hx => hx.1)
    (fun x hx => by
      rw [normalAt_of_mem _ hx, normalAt_of_mem a.tangle (x := x) hx.1]
      rfl)
    fun _ ⟨i, j, h⟩ => ⟨i, g i j, h⟩

/-- A tangle with beads moved along the box coordinates. -/
def move (φ : BoxMove 3 l) (a : BeadLabelled S c k l) : BeadLabelled S c k l where
  toFramedLabelled := a.toFramedLabelled.move φ
  rot_eq := a.rot_eq
  colour x := a.colour (fun i => φ.toFun i x.2 (x.1 i), x.2)
  height x := a.height (fun i => φ.toFun i x.2 (x.1 i), x.2)
  isBead := by
    let A : SpacePoint l → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := fun x =>
      ContinuousLinearMap.pi fun i =>
        deriv (φ.toFun i x.2) (x.1 i) • ContinuousLinearMap.proj i
    refine a.isBead.comap (g := fun x => (fun i => φ.toFun i x.2 (x.1 i), x.2)) (τ := id)
      (fun _ => rfl) ?_ (A := A) (fun x => ?_) (fun x => ?_) (fun x hx => ?_) fun x _ hc => ?_
    · refine (contDiff_pi.2 fun i => ?_).prodMk ((contDiff_retractToSimplex l).comp contDiff_snd)
      obtain ⟨G, hG, hGφ⟩ := φ.smooth i
      have h : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) =>
          G ((retractToSimplex v.2).1, v.1 i) :=
        hG.comp (((contDiff_retractToSimplex l).comp contDiff_snd).prodMk
          ((contDiff_apply ℝ ℝ i).comp contDiff_fst))
      simp only [hGφ] at h
      exact h
    · refine hasFDerivAt_pi.2 fun i => ?_
      have h := (φ.hasDerivAt i x.2 (x.1 i)).comp_hasFDerivAt x.1
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i x.1)
      exact h
    · have h : LinearMap.toMatrix' (A x).toLinearMap =
          Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) := by
        ext i j
        simp [A, LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]
      rw [h, Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ => φ.deriv_pos i _ _
    · rw [normalAt_of_mem _ (show x ∈ curvesOf (a.toFramedLabelled.move φ).tangle from hx),
        normalAt_of_mem a.tangle hx]
      refine ContinuousLinearMap.ext fun v => ?_
      change EuclideanSpace.equiv (Fin 2) ℝ
        ((a.tangle.label _).1 (stretchMap φ _ _ (spaceVector v)))
        = EuclideanSpace.equiv (Fin 2) ℝ ((a.tangle.label _).1 (spaceVector _))
      refine congrArg (EuclideanSpace.equiv (Fin 2) ℝ) ?_
      refine congrArg₂ (fun L u => L u) (congrArg Subtype.val (a.tangle.label_congr
        (Prod.ext ?_ rfl))) ?_
      · ext (i | i)
        · exact i.elim0
        · rfl
      · ext (i | i)
        · exact i.elim0
        · rfl
    · obtain ⟨i, j, h₁, h₂⟩ := hc
      refine ⟨i, j, ?_, ?_⟩
      · rw [← φ.toFun_inv i x.2 ((a.tangle.I i).a j x.2)]
        exact (φ.strictMono i x.2).monotone h₁
      · rw [← φ.toFun_inv i x.2 ((a.tangle.I i).b j x.2)]
        exact (φ.strictMono i x.2).monotone h₂

/-- Moves commute with restriction of the parameter. -/
theorem move_spatial (φ : BoxMove 3 l) (f : Fin (m + 1) → Fin (l + 1))
    (a : BeadLabelled S c k l) : (a.move φ).spatial f = (a.spatial f).move (φ.spatial f) :=
  ext' (FramedLabelled.move_spatial φ f a.toFramedLabelled) rfl rfl

/-- A move that changes no coordinate changes no tangle with beads. -/
theorem move_of_forall_eq (φ : BoxMove 3 l) (h : ∀ i s t, φ.toFun i s t = t)
    (a : BeadLabelled S c k l) : a.move φ = a := by
  have hx : ∀ x : SpacePoint l, ((fun i => φ.toFun i x.2 (x.1 i), x.2) : SpacePoint l) = x :=
    fun x => Prod.ext (funext fun i => h i _ _) rfl
  exact ext' (FramedLabelled.move_of_forall_eq φ h a.toFramedLabelled)
    (funext fun x => congrArg a.colour (hx x)) (funext fun x => congrArg a.height (hx x))

/-- Parts pull back along maps of vertices. -/
theorem onPart_colour_spatial (f : Fin (m + 1) → Fin (l + 1)) {a : BeadLabelled S c k l}
    {M : Set (SpacePoint l)} {M' : Set (SpacePoint m)} (h : M' = overParam f ⁻¹' M) :
    colourOn M a.colour ∘ overParam f = colourOn M' (a.spatial f).colour ∧
      M.indicator a.height ∘ overParam f = M'.indicator (a.spatial f).height := by
  subst h
  refine ⟨(colourOn_comp _ _ _).symm, funext fun x => ?_⟩
  exact (indicator_comp_right (s := M) (overParam f) (g := a.height)).symm

/-- Cuts commute with restriction of the parameter. -/
theorem within_compat (f : Fin (m + 1) → Fin (l + 1)) {a : BeadLabelled S c k l}
    {a' : BeadLabelled S c k m} (e : a.spatial f = a') {J : ∀ i, IntSimplex (k i) l}
    {J' : ∀ i, IntSimplex (k i) m} (eJ : ∀ i, (J i).spatial f = J' i)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i))
    (hJ' : ∀ i, IntervalsWithin (a'.tangle.I i) (J' i)) :
    (a.within J hJ).spatial f = a'.within J' hJ' := by
  subst e
  have hf := FramedLabelled.within_compat f (a := a.toFramedLabelled) rfl eJ hJ hJ'
  obtain ⟨h₁, h₂⟩ := onPart_colour_spatial f (a := a) (M := curvesOf (a.within J hJ).tangle)
    (M' := curvesOf ((a.spatial f).within J' hJ').tangle)
    (congrArg (fun b => curvesOf b.tangle) hf).symm
  exact ext' hf h₁ h₂

/-- Cutting to its own intervals changes nothing. -/
theorem within_of_eq (a : BeadLabelled S c k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i)) (h : J = a.tangle.I) :
    a.within J hJ = a := by
  have e := FramedLabelled.within_of_eq a.toFramedLabelled J hJ h
  have hM : curvesOf (a.within J hJ).tangle = curvesOf a.tangle :=
    congrArg (fun b => curvesOf b.tangle) e
  refine ext' e ?_ ?_
  · change colourOn (curvesOf (a.within J hJ).tangle) a.colour = _
    rw [hM, a.isBead.colourOn_self]
  · change (curvesOf (a.within J hJ).tangle).indicator a.height = _
    rw [hM, a.isBead.indicator_height]

/-- Cutting depends on the intervals alone. -/
theorem within_congr (a : BeadLabelled S c k l) {J J' : ∀ i, IntSimplex (k i) l} (h : J = J')
    (hJ : ∀ i, IntervalsWithin (a.tangle.I i) (J i))
    (hJ' : ∀ i, IntervalsWithin (a.tangle.I i) (J' i)) : a.within J hJ = a.within J' hJ' := by
  subst h
  rfl

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (a : BeadLabelled S c k l) : a.reindex (fun _ => OrderHom.id) = a := by
  have e := a.toFramedLabelled.reindex_id
  have hM : curvesOf (a.reindex fun _ => OrderHom.id).tangle = curvesOf a.tangle :=
    congrArg (fun b => curvesOf b.tangle) e
  refine ext' e ?_ ?_
  · change colourOn (curvesOf (a.reindex fun _ => OrderHom.id).tangle) a.colour = _
    rw [hM, a.isBead.colourOn_self]
  · change (curvesOf (a.reindex fun _ => OrderHom.id).tangle).indicator a.height = _
    rw [hM, a.isBead.indicator_height]

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (a : BeadLabelled S c k l) :
    (a.reindex g).reindex h = a.reindex fun i => (g i).comp (h i) := by
  have e := FramedLabelled.reindex_comp g h a.toFramedLabelled
  have hsub : curvesOf ((a.reindex g).reindex h).tangle ⊆ curvesOf (a.reindex g).tangle :=
    fun _ hx => hx.1
  refine ext' e ?_ ?_
  · change colourOn (curvesOf ((a.reindex g).reindex h).tangle)
      (colourOn (curvesOf (a.reindex g).tangle) a.colour) = _
    rw [colourOn_colourOn hsub]
    exact congrArg (fun b : FramedLabelled k'' l => colourOn (curvesOf b.tangle) a.colour) e
  · change (curvesOf ((a.reindex g).reindex h).tangle).indicator
      ((curvesOf (a.reindex g).tangle).indicator a.height) = _
    rw [indicator_indicator, inter_eq_left.2 hsub]
    exact congrArg (fun b : FramedLabelled k'' l => (curvesOf b.tangle).indicator a.height) e

/-- Pulling back commutes with selecting intervals. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (a : BeadLabelled S c k l) :
    (a.reindex g).spatial f = (a.spatial f).reindex g := by
  have hf := FramedLabelled.spatial_reindex f g a.toFramedLabelled
  obtain ⟨h₁, h₂⟩ := onPart_colour_spatial f (a := a) (M := curvesOf (a.reindex g).tangle)
    (M' := curvesOf ((a.spatial f).reindex g).tangle)
    (congrArg (fun b => curvesOf b.tangle) hf).symm
  exact ext' hf h₁ h₂

/-- A tangle with beads cut down to small separated intervals and moved to intervals `J`. -/
def toIntervals (a : BeadLabelled S c k l) (T : ∀ i, IntSimplex (k i) l)
    (hT : ∀ i, IntervalsWithin (a.tangle.I i) (T i)) (hT' : ∀ i, IsSeparatedFamily (T i))
    (J : ∀ i, IntSimplex (k i) l) (hJ : ∀ i, IsSeparatedFamily (J i)) : BeadLabelled S c k l :=
  (a.within T hT).move (transportMove J T hJ hT')

/-- The intervals of the result. -/
theorem toIntervals_I (a : BeadLabelled S c k l) (T : ∀ i, IntSimplex (k i) l)
    (hT : ∀ i, IntervalsWithin (a.tangle.I i) (T i)) (hT' : ∀ i, IsSeparatedFamily (T i))
    (J : ∀ i, IntSimplex (k i) l) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    (a.toIntervals T hT hT' J hJ).tangle.I = J :=
  intervals_transportMove J T hJ hT'

/-- The passage depends on the intervals alone. -/
theorem toIntervals_congr (a : BeadLabelled S c k l) {T T' : ∀ i, IntSimplex (k i) l}
    (h : T = T') {J J' : ∀ i, IntSimplex (k i) l} (h' : J = J')
    (hT : ∀ i, IntervalsWithin (a.tangle.I i) (T i)) (hT₁ : ∀ i, IsSeparatedFamily (T i))
    (hJ : ∀ i, IsSeparatedFamily (J i))
    (hT' : ∀ i, IntervalsWithin (a.tangle.I i) (T' i)) (hT₁' : ∀ i, IsSeparatedFamily (T' i))
    (hJ' : ∀ i, IsSeparatedFamily (J' i)) :
    a.toIntervals T hT hT₁ J hJ = a.toIntervals T' hT' hT₁' J' hJ' := by
  subst h h'
  rfl

/-- Towards the intervals themselves nothing is moved. -/
theorem toIntervals_self (a : BeadLabelled S c k l) (T : ∀ i, IntSimplex (k i) l)
    (hT : ∀ i, IntervalsWithin (a.tangle.I i) (T i)) (hT' : ∀ i, IsSeparatedFamily (T i))
    (J : ∀ i, IntSimplex (k i) l) (h : J = T) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    a.toIntervals T hT hT' J hJ = a.within T hT :=
  move_of_forall_eq _ (transportMove_self J T h hJ hT') _

/-- The passage commutes with restriction of the parameter. -/
theorem toIntervals_compat (f : Fin (m + 1) → Fin (l + 1)) {a : BeadLabelled S c k l}
    {a' : BeadLabelled S c k m} (e : a.spatial f = a') {T J : ∀ i, IntSimplex (k i) l}
    {T' J' : ∀ i, IntSimplex (k i) m} (eT : ∀ i, (T i).spatial f = T' i)
    (eJ : ∀ i, (J i).spatial f = J' i) (hT : ∀ i, IntervalsWithin (a.tangle.I i) (T i))
    (ht : ∀ i, IsSeparatedFamily (T i)) (hJ : ∀ i, IsSeparatedFamily (J i))
    (hT' : ∀ i, IntervalsWithin (a'.tangle.I i) (T' i)) (ht' : ∀ i, IsSeparatedFamily (T' i))
    (hJ' : ∀ i, IsSeparatedFamily (J' i)) :
    (a.toIntervals T hT ht J hJ).spatial f = a'.toIntervals T' hT' ht' J' hJ' := by
  obtain rfl : (fun i => (T i).spatial f) = T' := funext eT
  obtain rfl : (fun i => (J i).spatial f) = J' := funext eJ
  refine (move_spatial _ f _).trans ?_
  rw [transportMove_spatial, within_compat f e (fun _ => rfl) hT hT']
  rfl

end BeadLabelled

/-- **The space of framed tangles with colours in `S` and beads at `c` middles.** -/
def BeadTang (S : Type) (c : ℕ) : HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj := fun L => BeadLabelled S c (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (BeadLabelled.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext a : 3
        exact a.spatial_id
      map_comp := fun f g => by
        ext a : 3
        exact BeadLabelled.spatial_comp g.unop.toOrderHom f.unop.toOrderHom a }
  map g :=
    { app := fun L => TypeCat.ofHom (BeadLabelled.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext a : 3
        exact (BeadLabelled.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) a).symm }
  map_id K := by
    ext L a : 4
    exact a.reindex_id
  map_comp g h := by
    ext L a : 4
    exact (BeadLabelled.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) a).symm

end HigherFusion

end
