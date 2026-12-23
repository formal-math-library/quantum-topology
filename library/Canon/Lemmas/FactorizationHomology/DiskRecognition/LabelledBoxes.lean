/-
Families of boxes of two kinds in the plane.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# Families of boxes of two kinds in the plane

Some of several planes are embedded in the plane as open boxes, each of them low or high. Boxes of
one kind stand side by side in their order, and a low box is beside a high one or below it. When the
high boxes are moved up and the low ones down, no other condition remains than the order of each
kind. So the space of such families is contractible, and two paths of them with the same ends are
homotopic.

The kinds are given by a label for every plane: `none` if it is discarded, `some false` for a low
and `some true` for a high box.

## Main definitions

* `FactorizationHomology.Disk2Op.IsBoxes`: morphisms from several planes to the plane that are such
  boxes.

## Main results

* `FactorizationHomology.Disk2Op.homotopic_of_isBoxes`
-/

universe u

open CategoryTheory Topology ContinuousMap
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Disk2Op

open InfinityCat.OperadicNerve IncreasingMap

/-- The sides `a i` and `b i` of boxes with labels: those of one kind stand side by side in their
order, and a low one is beside a high one or below it. -/
def AreLayered {ι : Type} [LT ι] (l : ι → Option Bool) (a b : ι → ℝ → ℝ) : Prop :=
  (∀ i j k, i < j → l i = some k → l j = some k → ∀ x y, a i x < a j y) ∧
    ∀ i j, l i = some false → l j = some true →
      (∀ x y, a i x ≠ a j y) ∨ ∀ x y, b i x < b j y

/-- The sides of boxes with labels. -/
def Sides {ι : Type} [LT ι] (l : ι → Option Bool) : Type :=
  {c : ι → C(ℝ, ℝ) × C(ℝ, ℝ) //
    (∀ i, (ContDiff ℝ ∞ (c i).1 ∧ ∀ x, 0 < deriv (c i).1 x) ∧
      ContDiff ℝ ∞ (c i).2 ∧ ∀ x, 0 < deriv (c i).2 x) ∧
      AreLayered l (fun i => (c i).1) fun i => (c i).2}

namespace Sides

variable {ι : Type} [LT ι] {l : ι → Option Bool}

instance : TopologicalSpace (Sides l) := instTopologicalSpaceSubtype

/-- The first sides. -/
def fst (c : Sides l) (i : ι) : IncreasingMap := ⟨(c.1 i).1, (c.2.1 i).1⟩

/-- The second sides. -/
def snd (c : Sides l) (i : ι) : IncreasingMap := ⟨(c.1 i).2, (c.2.1 i).2⟩

theorem continuous_apply (i : ι) : Continuous fun c : Sides l => c.1 i :=
  (_root_.continuous_apply i).comp continuous_subtype_val

theorem continuous_fst (i : ι) : Continuous fun q : Sides l × ℝ => q.1.fst i q.2 :=
  ((continuous_apply i).fst.comp _root_.continuous_fst).eval _root_.continuous_snd

theorem continuous_snd (i : ι) : Continuous fun q : Sides l × ℝ => q.1.snd i q.2 :=
  ((continuous_apply i).snd.comp _root_.continuous_fst).eval _root_.continuous_snd

/-- The sides given by increasing maps. -/
def mk (a b : ι → IncreasingMap) (h : AreLayered l (fun i => a i) fun i => b i) : Sides l :=
  ⟨fun i => (⟨a i, (a i).contDiff.continuous⟩, ⟨b i, (b i).contDiff.continuous⟩),
    fun i => ⟨(a i).2, (b i).2⟩, h⟩

theorem continuous_mk {T : Type*} [TopologicalSpace T] {a b : T → ι → IncreasingMap}
    (h : ∀ t, AreLayered l (fun i => a t i) fun i => b t i)
    (ha : ∀ i, Continuous fun q : T × ℝ => a q.1 i q.2)
    (hb : ∀ i, Continuous fun q : T × ℝ => b q.1 i q.2) : Continuous fun t => mk _ _ (h t) :=
  (continuous_pi fun i => (continuous_of_continuous_uncurry _ (ha i)).prodMk
    (continuous_of_continuous_uncurry _ (hb i))).subtype_mk _

/-- The high boxes moved up and the low ones moved down. -/
def push (s : I) (c : Sides l) : Sides l :=
  mk c.fst (fun i => (c.snd i).comp (mix s .id (if l i = some true then exp else negExp)))
    ⟨c.2.2.1, fun i j hi hj => (c.2.2.2 i j hi hj).imp_right fun h x y => by
      have h1 : c.snd i x < c.snd j y := h x y
      have h2 := Real.exp_pos (c.snd j y)
      have h3 := Real.exp_pos (-c.snd i x)
      simp only [hi, hj, reduceCtorEq, Option.some.injEq, if_true, if_false, comp_apply, mix_apply,
        id_apply, exp_apply, negExp_apply]
      rcases s.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using h1
      · nlinarith [mul_pos h0 h2, mul_pos h0 h3, s.2.2]⟩

theorem push_zero (c : Sides l) : push 0 c = c :=
  Subtype.ext <| funext fun i => Prod.ext rfl <| ContinuousMap.ext fun x => by
    change mix 0 .id _ (c.snd i x) = c.snd i x
    rw [mix_zero]
    rfl

theorem continuous_push : Continuous fun q : I × Sides l => push q.1 q.2 :=
  continuous_mk _ (fun i => (continuous_fst i).comp (_root_.continuous_snd.prodMap continuous_id))
    fun i => (continuous_mix _ _).comp ((_root_.continuous_fst.comp _root_.continuous_fst).prodMk
      ((continuous_snd i).comp (_root_.continuous_snd.prodMap continuous_id)))

theorem push_one_lt (c : Sides l) {i j : ι} (hi : l i = some false) (hj : l j = some true)
    (x y : ℝ) : (push 1 c).snd i x < 0 ∧ 0 < (push 1 c).snd j y := by
  change mix 1 .id (if l i = some true then exp else negExp) (c.snd i x) < 0 ∧
    0 < mix 1 .id (if l j = some true then exp else negExp) (c.snd j y)
  simp only [hi, hj, mix_one, reduceCtorEq, Option.some.injEq, if_true, if_false]
  exact ⟨negExp_neg _, exp_pos _⟩

/-- The straight path between families whose boxes have been moved up and down. -/
def line (s : I) (c c' : Sides l) : Sides l :=
  mk (fun i => mix s ((push 1 c).fst i) ((push 1 c').fst i))
    (fun i => mix s ((push 1 c).snd i) ((push 1 c').snd i))
    ⟨fun i j k hij hi hj x y => mix_lt ((push 1 c).2.2.1 i j k hij hi hj x y)
      ((push 1 c').2.2.1 i j k hij hi hj x y), fun _ _ hi hj => .inr fun x y =>
        (mix_lt (push_one_lt c hi hj x y).1 (push_one_lt c' hi hj x y).1).trans
          (lt_mix (push_one_lt c hi hj x y).2 (push_one_lt c' hi hj x y).2)⟩

theorem continuous_line (c' : Sides l) : Continuous fun q : I × Sides l => line q.1 q.2 c' := by
  have h : Continuous fun q : (I × Sides l) × ℝ => (push 1 q.1.2, q.2) :=
    (continuous_push.comp (continuous_const.prodMk _root_.continuous_fst.snd)).prodMk
      _root_.continuous_snd
  have ht : Continuous fun q : (I × Sides l) × ℝ => ((q.1.1 : I) : ℝ) :=
    continuous_subtype_val.comp _root_.continuous_fst.fst
  exact continuous_mk _ (fun i => ((continuous_const.sub ht).mul ((continuous_fst i).comp h)).add
      (ht.mul (((push 1 c').fst i).contDiff.continuous.comp _root_.continuous_snd)))
    fun i => ((continuous_const.sub ht).mul ((continuous_snd i).comp h)).add
      (ht.mul (((push 1 c').snd i).contDiff.continuous.comp _root_.continuous_snd))

/-- The space of families of boxes with given labels is contractible. -/
theorem contractibleSpace (c' : Sides l) : ContractibleSpace (Sides l) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨push 1 c', ?_⟩
  let f : C(Sides l, Sides l) :=
    ⟨push 1, continuous_push.comp (continuous_const.prodMk continuous_id)⟩
  refine (show (ContinuousMap.id _).Homotopic f from ⟨{
    toFun := fun q => push q.1 q.2
    continuous_toFun := continuous_push
    map_zero_left := push_zero
    map_one_left := fun _ => rfl }⟩).trans ⟨{
      toFun := fun q => line q.1 q.2 c'
      continuous_toFun := continuous_line c'
      map_zero_left := fun c => Subtype.ext <| funext fun i => Prod.ext
        (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_)
      map_one_left := fun c => Subtype.ext <| funext fun i => Prod.ext
        (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_) }⟩
  · exact congrArg (· x) (congrArg Subtype.val (mix_zero _ _))
  · exact congrArg (· x) (congrArg Subtype.val (mix_zero _ _))
  · exact congrArg (· x) (congrArg Subtype.val (mix_one _ _))
  · exact congrArg (· x) (congrArg Subtype.val (mix_one _ _))

end Sides

variable {n : ℕ} {l : Fin n → Option Bool}

/-- The planes with a label are the boxes with sides `a i` and `b i`; the others are discarded. -/
def HasSides (l : Fin n → Option Bool) (a b : Fin n → IncreasingMap)
    (f : planes.{u} n ⟶ planes.{u} 1) : Prop :=
  ∀ i, f.1 i = (l i).elim (Sum.inl PUnit.unit) fun _ => Sum.inr ⟨0, Surface.planeProd (a i) (b i)⟩

/-- The morphisms from several planes to the plane that are boxes with given labels: those of one
kind stand side by side in their order, and a low one is beside a high one or below it. -/
def IsBoxes (l : Fin n → Option Bool) (f : planes.{u} n ⟶ planes.{u} 1) : Prop :=
  ∃ a b : Fin n → IncreasingMap, AreLayered l (fun i => a i) (fun i => b i) ∧ HasSides l a b f

/-- Boxes with labels are apart. -/
theorem AreLayered.disjoint {ι : Type} [LinearOrder ι] {l : ι → Option Bool}
    {a b : ι → IncreasingMap} (h : AreLayered l (fun i => a i) fun i => b i) {i j : ι}
    (hij : i ≠ j) (hi : l i ≠ none) (hj : l j ≠ none) :
    Disjoint (Set.range ((Surface.forget false).map (Surface.planeProd.{u} (a i) (b i))))
      (Set.range ((Surface.forget false).map (Surface.planeProd.{u} (a j) (b j)))) := by
  have H {i j : ι} (hi : l i = some false) (hj : l j = some true) :
      Disjoint (Set.range ((Surface.forget false).map (Surface.planeProd.{u} (a i) (b i))))
        (Set.range ((Surface.forget false).map (Surface.planeProd.{u} (a j) (b j)))) :=
    (h.2 i j hi hj).elim Surface.disjoint_range_planeProd_of_fst fun h =>
      Surface.disjoint_range_planeProd_of_snd fun x y => (h x y).ne
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.1 hj
  by_cases e : k = k'
  · subst e
    rcases hij.lt_or_gt with hlt | hlt
    · exact Surface.disjoint_range_planeProd_of_fst fun x y => (h.1 i j k hlt hk hk' x y).ne
    · exact Surface.disjoint_range_planeProd_of_fst fun x y => (h.1 j i k hlt hk' hk y x).ne'
  · cases k <;> cases k' <;> first | exact absurd rfl e | exact H hk hk' | exact (H hk' hk).symm

namespace Sides

/-- What the morphism of boxes with given sides does with a plane. -/
def component (c : Sides fun i : {i // l i ≠ none} => l i) (i : Fin n) :
    Fam.Component (planes.{u} n) (planes.{u} 1) i :=
  if h : l i ≠ none then Sum.inr ⟨0, Surface.planeProd (c.fst ⟨i, h⟩) (c.snd ⟨i, h⟩)⟩
  else Sum.inl PUnit.unit

theorem exists_of_component_eq {c : Sides fun i : {i // l i ≠ none} => l i} {i : Fin n} {j : Fin 1}
    {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false} (h : c.component i = Sum.inr ⟨j, f⟩) :
    ∃ hi : l i ≠ none, Surface.planeProd (c.fst ⟨i, hi⟩) (c.snd ⟨i, hi⟩) = f := by
  unfold component at h
  split_ifs at h with hi
  exact ⟨hi, eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩

/-- The morphism of boxes with given sides. -/
def toHom (c : Sides fun i : {i // l i ≠ none} => l i) : planes.{u} n ⟶ planes.{u} 1 :=
  ⟨c.component, fun i j f h => by
    obtain ⟨hi, rfl⟩ := exists_of_component_eq h
    exact Surface.injective_forget_map_planeProd _ _, fun i i' j f f' hii' h h' => by
    obtain ⟨hi, rfl⟩ := exists_of_component_eq h
    obtain ⟨hi', rfl⟩ := exists_of_component_eq h'
    exact AreLayered.disjoint (a := c.fst) (b := c.snd) c.2.2 (i := ⟨i, hi⟩) (j := ⟨i', hi'⟩)
      (fun e => hii' (congrArg Subtype.val e)) hi hi'⟩

theorem continuous_toHom :
    Continuous (toHom.{u} : (Sides fun i : {i // l i ≠ none} => l i) → _) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  unfold component
  split_ifs with h
  · exact continuous_inr.comp (continuous_sigmaMk.comp
      (Surface.continuous_planeProd _ _ (continuous_fst _) (continuous_snd _)))
  · exact continuous_const

/-- Families of sides that give a continuous family of morphisms are continuous. -/
theorem continuous_of_toHom {T : Type*} [TopologicalSpace T]
    {c : T → Sides fun i : {i // l i ≠ none} => l i} (h : Continuous fun t => (c t).toHom.{u}) :
    Continuous c := by
  have h1 (i : {i // l i ≠ none}) : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) =>
      PlaneMap.prod ((c q.1).fst i) ((c q.1).snd i) q.2 := by
    have h2 : Continuous fun t => (c t).component.{u} i.1 :=
      (_root_.continuous_apply i.1).comp (continuous_subtype_val.comp h)
    simp only [component, dif_pos i.2] at h2
    have h3 := continuous_subtype_val.comp
      ((IsEmbedding.inr.comp IsEmbedding.sigmaMk).continuous_iff.2 h2)
    exact ModelDisk.continuous_toPlane.comp ((h3.comp _root_.continuous_fst).eval
      (ModelDisk.continuous_ofPlane.comp _root_.continuous_snd))
  have h4 : Continuous fun q : T × ℝ => (q.1, (WithLp.toLp 2 fun _ => q.2 :
      EuclideanSpace ℝ (Fin 2))) :=
    _root_.continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => _root_.continuous_snd))
  exact continuous_mk (a := fun t => (c t).fst) (b := fun t => (c t).snd) (fun t => (c t).2.2)
    (fun i => (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      ((h1 i).comp h4))
    fun i => (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      ((h1 i).comp h4)

/-- A morphism of boxes has one family of sides. -/
theorem toHom_injective :
    Function.Injective (toHom.{u} : (Sides fun i : {i // l i ≠ none} => l i) → _) := by
  intro c d h
  have h1 (i : {i // l i ≠ none}) (v : EuclideanSpace ℝ (Fin 2)) :
      PlaneMap.prod (c.fst i) (c.snd i) v = PlaneMap.prod (d.fst i) (d.snd i) v := by
    have e : c.component.{u} i.1 = d.component i.1 := congrFun (congrArg Subtype.val h) i.1
    rw [component, component, dif_pos i.2, dif_pos i.2] at e
    exact congrArg (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      ModelDisk.toPlane (Surface.Hom.toContinuousMap g (ModelDisk.ofPlane v)))
        (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)
  exact Subtype.ext <| funext fun i => Prod.ext
    (ContinuousMap.ext fun x => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (h1 i (WithLp.toLp 2 fun _ => x)))
    (ContinuousMap.ext fun x => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
      (h1 i (WithLp.toLp 2 fun _ => x)))

end Sides

/-- Boxes with labels come from their sides. -/
theorem IsBoxes.exists_toHom_eq {f : planes.{u} n ⟶ planes.{u} 1} (h : IsBoxes l f) :
    ∃ c : Sides fun i : {i // l i ≠ none} => l i, c.toHom = f := by
  obtain ⟨a, b, h, hf⟩ := h
  refine ⟨Sides.mk (fun i => a i) (fun i => b i)
    ⟨fun i j k hij => h.1 i j k hij, fun i j => h.2 i j⟩, Subtype.ext (funext fun i => ?_)⟩
  rw [hf i]
  change Sides.component _ i = _
  unfold Sides.component
  split_ifs with hi
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hi
    rw [hk]
    rfl
  · rw [not_not.1 hi]
    rfl

/-- **Paths of boxes with the same labels** and the same ends are homotopic. -/
theorem homotopic_of_isBoxes {f g : planes.{u} n ⟶ planes.{u} 1} {p q : Path f g}
    (hp : ∀ t, IsBoxes l (p t)) (hq : ∀ t, IsBoxes l (q t)) : p.Homotopic q := by
  have lift {r : Path f g} (hr : ∀ t, IsBoxes l (r t)) :
      ∃ c : C(I, Sides fun i : {i // l i ≠ none} => l i), ∀ t, (c t).toHom = r t := by
    choose c h using fun t => (hr t).exists_toHom_eq
    exact ⟨⟨c, Sides.continuous_of_toHom.{u} (by simpa only [h] using r.continuous)⟩, h⟩
  obtain ⟨c, hc⟩ := lift hp
  obtain ⟨d, hd⟩ := lift hq
  have h0 : d 0 = c 0 := Sides.toHom_injective.{u} (by rw [hc, hd, p.source, q.source])
  have h1 : d 1 = c 1 := Sides.toHom_injective.{u} (by rw [hc, hd, p.target, q.target])
  have := Sides.contractibleSpace (c 0)
  let P : Path (c 0) (c 1) := ⟨c, rfl, rfl⟩
  let Q : Path (c 0) (c 1) := ⟨d, h0, h1⟩
  let k : C(Sides fun i : {i // l i ≠ none} => l i, planes.{u} n ⟶ planes 1) :=
    ⟨Sides.toHom, Sides.continuous_toHom⟩
  have e0 := ((hc 0).trans p.source).symm
  have e1 := ((hc 1).trans p.target).symm
  have hP : (P.map k.continuous).cast e0 e1 = p := Path.ext (funext hc)
  have hQ : (Q.map k.continuous).cast e0 e1 = q := Path.ext (funext hd)
  exact hP ▸ hQ ▸ ((SimplyConnectedSpace.paths_homotopic P Q).map k).pathCast e0 e1

end FactorizationHomology.Disk2Op

end
