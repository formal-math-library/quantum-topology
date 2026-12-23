import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Deformation
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Flags of a forest split at the roots

A point of the space of flags of a forest with bounds only at the roots amounts to a point of the
space of its roots and, independently of the bounds, the positions of all other boxes relative to
their parents.  So enlarging the bounds of the roots is a weak equivalence of spaces of flags as
soon as it is one for the roots alone.

## Main definitions

* `FactorizationHomology.BoxForest.rootShape`, `FactorizationHomology.BoxForest.shapeAt`: the
  shapes of the roots and of the forest with bounds and further separations at the roots.
* `FactorizationHomology.BoxForest.fibre`: the relative positions.
* `FactorizationHomology.BoxForest.splitHomeomorph`: the splitting.

## Main results

* `FactorizationHomology.BoxForest.isWeakEquivalence_singularMap_shapeAt`
* `FactorizationHomology.BoxForest.isWeakEquivalence_singularMap_shape`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology
open CartesianMonoidalCategory (fst snd lift)
open Canon (IsWeakEquivalence)

noncomputable section

namespace FactorizationHomology

/-- Singular simplices of a product of spaces are pairs of singular simplices. -/
def singularProdIso (X Y : TopCat.{0}) :
    TopCat.toSSet.obj (TopCat.of (X × Y)) ≅ TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y where
  hom := lift (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
    (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩))
  inv :=
    { app := fun L => ↾fun p => ((TopCat.of (X × Y)).toSSetObjEquiv L).symm
        ((X.toSSetObjEquiv L p.1).prodMk (Y.toSSetObjEquiv L p.2))
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    refine SSet.hom_ext fun L => ?_
    ext σ
    exact ((TopCat.of (X × Y)).toSSetObjEquiv L).injective (ContinuousMap.ext fun _ => rfl)
  inv_hom_id := by
    refine SSet.hom_ext fun L => ?_
    ext p
    exact Prod.ext ((X.toSSetObjEquiv L).injective (ContinuousMap.ext fun _ => rfl))
      ((Y.toSSetObjEquiv L).injective (ContinuousMap.ext fun _ => rfl))

/-- The product with a space keeps weak equivalences of singular simplicial sets. -/
theorem isWeakEquivalence_toSSet_prodMap (A : TopCat.{0}) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : IsWeakEquivalence (TopCat.toSSet.map f)) :
    IsWeakEquivalence (TopCat.toSSet.map (X := TopCat.of (A × X)) (Y := TopCat.of (A × Y))
      (TopCat.ofHom ⟨Prod.map id f, continuous_id.prodMap f.hom.continuous⟩)) := by
  refine (IsWeakEquivalence.of_isIso (singularProdIso A Y).hom).comp_iff_left.1 ?_
  have e : TopCat.toSSet.map (X := TopCat.of (A × X)) (Y := TopCat.of (A × Y))
      (TopCat.ofHom ⟨Prod.map id f, continuous_id.prodMap f.hom.continuous⟩) ≫
        (singularProdIso A Y).hom =
      (singularProdIso A X).hom ≫ TopCat.toSSet.obj A ◁ TopCat.toSSet.map f :=
    by
      refine SSet.hom_ext fun L => ?_
      ext σ
      exact Prod.ext rfl rfl
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp (hf.whiskerLeft _)

variable {n : ℕ} {ι : Type}

theorem BoxMap.cubeEnds_eq :
    BoxMap.cubeEnds n = ((fun _ => -1 : Fin n → ℝ), (fun _ => 1 : Fin n → ℝ)) :=
  Prod.ext BoxMap.lo_cube BoxMap.hi_cube

theorem cubeEnds_lt (i : Fin n) : (BoxMap.cubeEnds n).1 i < (BoxMap.cubeEnds n).2 i := by
  simp [BoxMap.cubeEnds_eq]

theorem BoxMap.onEnds_lt (g : BoxMap n) {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : ∀ i, e.1 i < e.2 i) (i : Fin n) : (g.onEnds e).1 i < (g.onEnds e).2 i :=
  (g.toFun_lt_iff i).2 (h i)

theorem BoxMap.ofEndsMap_of_onEnds_cube (g : BoxMap n) {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (he : g.onEnds (BoxMap.cubeEnds n) = e) (h : ∀ i, e.1 i < e.2 i) :
    BoxMap.ofEndsMap e.1 e.2 h = g := by
  subst he
  refine BoxMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · simp only [BoxMap.onEnds, BoxMap.toFun, BoxMap.ofEndsMap, BoxMap.cubeEnds_eq, BoxMap.scale_mk,
      BoxMap.shift_mk]
    ring

theorem BoxMap.disjoint_closedSet_iff (g : BoxMap n) {e e' : (Fin n → ℝ) × (Fin n → ℝ)} :
    Disjoint (RnBox.closedSet (g.onEnds e)) (RnBox.closedSet (g.onEnds e')) ↔
      Disjoint (RnBox.closedSet e) (RnBox.closedSet e') := by
  refine ⟨fun h => Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h
    (g.mem_closedSet_onEnds.2 hx) (g.mem_closedSet_onEnds.2 hx'), g.disjoint_closedSet_onEnds⟩

theorem continuous_ofEndsMap {X : Type*} [TopologicalSpace X]
    {e : X → (Fin n → ℝ) × (Fin n → ℝ)} (he : Continuous e) (h : ∀ x i, (e x).1 i < (e x).2 i) :
    Continuous fun x => BoxMap.ofEndsMap (e x).1 (e x).2 (h x) :=
  BoxMap.continuous_of_coeff
    (continuous_pi fun i => (((continuous_apply i).comp he.snd).sub
      ((continuous_apply i).comp he.fst)).div_const _)
    (continuous_pi fun i => (((continuous_apply i).comp he.fst).add
      ((continuous_apply i).comp he.snd)).div_const _)

namespace BoxForest

variable (T : BoxForest ι)

/-- The roots of a forest. -/
abbrev Root : Type :=
  {a : ι // T.parent a = none}

variable (U : T.Root → Set (Fin n → ℝ)) (R : T.Root → T.Root → Prop)

/-- The shape of the roots alone. -/
def rootShape : FlagShape n T.Root :=
  ⟨fun _ _ => False, R, U⟩

/-- The bounds of a forest given at the roots. -/
def rootBound (a : ι) : Set (Fin n → ℝ) :=
  {x | ∀ h : T.parent a = none, x ∈ U ⟨a, h⟩}

theorem rootBound_of_root (r : T.Root) : T.rootBound U r.1 = U r := by
  ext x
  exact ⟨fun h => h r.2, fun h _ => h⟩

/-- The shape of a forest with bounds and further separations at the roots. -/
def shapeAt : FlagShape n ι :=
  ⟨fun a b => T.parent a = some b,
    fun a a' => T.Sibling a a' ∨ ∃ h h', R ⟨a, h⟩ ⟨a', h'⟩, T.rootBound U⟩

theorem shapeAt_false : T.shapeAt U (fun _ _ => False) = T.shape (T.rootBound U) := by
  simp [shapeAt, shape]

/-- The positions of the boxes relative to their parents. -/
def fibreSet : Set (ι → BoxMap n) :=
  {A | (∀ a, T.parent a = none → A a = 1) ∧
    (∀ a b, T.parent a = some b → ∀ i, -1 ≤ ((A a).onEnds (BoxMap.cubeEnds n)).1 i ∧
      ((A a).onEnds (BoxMap.cubeEnds n)).2 i ≤ 1) ∧
    ∀ a a', T.Sibling a a' → a ≠ a' →
      Disjoint (RnBox.closedSet ((A a).onEnds (BoxMap.cubeEnds n)))
        (RnBox.closedSet ((A a').onEnds (BoxMap.cubeEnds n)))}

variable (n) in
/-- The space of relative positions. -/
abbrev fibre : TopCat.{0} :=
  TopCat.of (T.fibreSet (n := n))

variable {T U R}

/-- The absolute maps given by maps at the roots and relative ones. -/
def absMap (r : T.Root → BoxMap n) (A : ι → BoxMap n) (a : ι) : BoxMap n :=
  match h : T.parent a with
  | none => r ⟨a, h⟩
  | some b =>
    have := T.depth_lt h
    absMap r A b * A a
termination_by T.depth a

theorem absMap_root (r : T.Root → BoxMap n) (A : ι → BoxMap n) {a : ι} (h : T.parent a = none) :
    absMap r A a = r ⟨a, h⟩ := by
  rw [absMap]
  split
  · rfl
  · rename_i b' h'
    exact absurd (h.symm.trans h') (by simp)

theorem absMap_child (r : T.Root → BoxMap n) (A : ι → BoxMap n) {a b : ι}
    (h : T.parent a = some b) : absMap r A a = absMap r A b * A a := by
  rw [absMap]
  split
  · simp_all
  · rename_i b' h'
    rw [Option.some_injective _ (h.symm.trans h')]

theorem continuous_absMap {X : Type*} [TopologicalSpace X] {r : X → T.Root → BoxMap n}
    {A : X → ι → BoxMap n} (hr : Continuous r) (hA : Continuous A) (a : ι) :
    Continuous fun x => absMap (r x) (A x) a := by
  induction hd : T.depth a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    cases h : T.parent a with
    | none =>
      simp only [absMap_root _ _ h]
      exact (continuous_apply (⟨a, h⟩ : T.Root)).comp hr
    | some b =>
      simp only [absMap_child _ _ h]
      exact BoxMap.continuous_mul.comp
        ((ih _ (hd ▸ T.depth_lt h) b rfl).prodMk ((continuous_apply a).comp hA))

/-- The map of a box of a point of a space of flags. -/
def frameMap (e : (T.shapeAt U R).top) (a : ι) : BoxMap n :=
  BoxMap.ofEndsMap (e.1 a).1 (e.1 a).2 (e.2.1 a)

theorem frameMap_onEnds (e : (T.shapeAt U R).top) (a : ι) :
    (frameMap e a).onEnds (BoxMap.cubeEnds n) = e.1 a :=
  BoxMap.ofEndsMap_onEnds_cubeEnds _ _ _

/-- The relative maps of a point of a space of flags. -/
def relPosition (e : (T.shapeAt U R).top) (a : ι) : BoxMap n :=
  (T.parent a).elim 1 fun b => (frameMap e b)⁻¹ * frameMap e a

theorem relPosition_child (e : (T.shapeAt U R).top) {a b : ι} (h : T.parent a = some b) :
    relPosition e a = (frameMap e b)⁻¹ * frameMap e a := by
  rw [relPosition, h, Option.elim_some]

theorem relPosition_mem (e : (T.shapeAt U R).top) : relPosition e ∈ T.fibreSet := by
  refine ⟨fun a h => by rw [relPosition, h, Option.elim_none], fun a b h i => ?_,
    fun a a' hs hne => ?_⟩
  · have key : (frameMap e b).onEnds ((relPosition e a).onEnds (BoxMap.cubeEnds n)) = e.1 a := by
      rw [← BoxMap.onEnds_mul, relPosition_child e h, mul_inv_cancel_left, frameMap_onEnds]
    have hb := frameMap_onEnds e b
    obtain ⟨h₁, h₂⟩ := e.2.2.1 a b h i
    rw [← key, ← hb] at h₁ h₂
    have h₁' := ((frameMap e b).toFun_le_iff i).1 h₁
    have h₂' := ((frameMap e b).toFun_le_iff i).1 h₂
    simp only [BoxMap.cubeEnds_eq] at h₁' h₂' ⊢
    exact ⟨h₁', h₂'⟩
  · obtain ⟨b, h, h'⟩ := hs
    rw [relPosition_child e h, relPosition_child e h', ← (frameMap e b).disjoint_closedSet_iff,
      ← BoxMap.onEnds_mul, ← BoxMap.onEnds_mul, mul_inv_cancel_left, mul_inv_cancel_left,
      frameMap_onEnds, frameMap_onEnds]
    exact e.2.2.2.1 a a' (.inl ⟨b, h, h'⟩) hne

/-- The maps of the roots of a point of the space of roots. -/
def rootMap (r : (T.rootShape U R).top) (a : T.Root) : BoxMap n :=
  BoxMap.ofEndsMap (r.1 a).1 (r.1 a).2 (r.2.1 a)

/-- The point with given roots and relative positions. -/
def absEnds (p : T.fibre n × (T.rootShape U R).top) (a : ι) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (absMap (rootMap p.2) p.1.1 a).onEnds (BoxMap.cubeEnds n)

theorem absEnds_root (p : T.fibre n × (T.rootShape U R).top) (r : T.Root) :
    absEnds p r.1 = p.2.1 r := by
  rw [absEnds, absMap_root _ _ r.2]
  exact BoxMap.ofEndsMap_onEnds_cubeEnds _ _ _

theorem absEnds_mem (p : T.fibre n × (T.rootShape U R).top) :
    absEnds p ∈ (T.shapeAt U R).space := by
  refine ⟨fun a i => BoxMap.onEnds_lt _ cubeEnds_lt i, fun a b h i => ?_, fun a a' hs hne => ?_,
    fun a x hx h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := p.1.2.2.1 a b h i
    replace h₁ : (BoxMap.cubeEnds n).1 i ≤ _ := (congrFun BoxMap.lo_cube i).trans_le h₁
    replace h₂ : _ ≤ (BoxMap.cubeEnds n).2 i := h₂.trans_eq (congrFun BoxMap.hi_cube i).symm
    have e : absEnds p a =
        (absMap (rootMap p.2) p.1.1 b).onEnds ((p.1.1 a).onEnds (BoxMap.cubeEnds n)) := by
      rw [absEnds, absMap_child _ _ h, BoxMap.onEnds_mul]
    rw [e]
    exact ⟨((absMap (rootMap p.2) p.1.1 b).toFun_le_iff i).2 h₁,
      ((absMap (rootMap p.2) p.1.1 b).toFun_le_iff i).2 h₂⟩
  · rcases hs with ⟨b, h, h'⟩ | ⟨h, h', hR⟩
    · simp only [absEnds, absMap_child _ _ h, absMap_child _ _ h', BoxMap.onEnds_mul,
        BoxMap.disjoint_closedSet_iff]
      exact p.1.2.2.2 a a' ⟨b, h, h'⟩ hne
    · rw [absEnds_root p ⟨a, h⟩, absEnds_root p ⟨a', h'⟩]
      exact p.2.2.2.2.1 _ _ hR fun h => hne (congrArg Subtype.val h)
  · rw [absEnds_root p ⟨a, h⟩] at hx
    exact p.2.2.2.2.2 ⟨a, h⟩ hx

/-- The roots of a point of a space of flags. -/
def rootPart (e : (T.shapeAt U R).top) : (T.rootShape U R).top :=
  ⟨fun r => e.1 r.1, fun r i => e.2.1 r.1 i, fun _ _ h => h.elim,
    fun r r' h hne => e.2.2.2.1 r.1 r'.1 (.inr ⟨r.2, r'.2, h⟩)
      fun hh => hne (Subtype.ext hh),
    fun r => (e.2.2.2.2 r.1).trans (T.rootBound_of_root U r).subset⟩

theorem absMap_relPosition (e : (T.shapeAt U R).top) (a : ι) :
    absMap (rootMap (rootPart e)) (relPosition e) a = frameMap e a := by
  induction hd : T.depth a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    cases h : T.parent a with
    | none =>
      rw [absMap_root _ _ h]
      rfl
    | some b =>
      rw [absMap_child _ _ h, ih _ (hd ▸ T.depth_lt h) b rfl, relPosition_child e h,
        mul_inv_cancel_left]

theorem relPosition_absEnds (p : T.fibre n × (T.rootShape U R).top) (a : ι) :
    relPosition ⟨absEnds p, absEnds_mem p⟩ a = p.1.1 a := by
  have key : ∀ c, frameMap (⟨absEnds p, absEnds_mem p⟩ : (T.shapeAt U R).top) c =
      absMap (rootMap p.2) p.1.1 c := fun c =>
    BoxMap.ofEndsMap_of_onEnds_cube _ rfl _
  cases h : T.parent a with
  | none => rw [relPosition, h, Option.elim_none, p.1.2.1 a h]
  | some b => rw [relPosition_child _ h, key, key, absMap_child _ _ h, inv_mul_cancel_left]

variable (T U R) in
/-- **Flags split at the roots.** -/
def splitHomeomorph : (T.shapeAt U R).top ≃ₜ T.fibre n × (T.rootShape U R).top where
  toFun e := (⟨relPosition e, relPosition_mem e⟩, rootPart e)
  invFun p := ⟨absEnds p, absEnds_mem p⟩
  left_inv e := Subtype.ext (funext fun a => by
    show (absMap (rootMap (rootPart e)) (relPosition e) a).onEnds (BoxMap.cubeEnds n) = e.1 a
    rw [absMap_relPosition, frameMap_onEnds])
  right_inv p := Prod.ext (Subtype.ext (funext fun a => relPosition_absEnds p a))
    (Subtype.ext (funext fun r => absEnds_root p r))
  continuous_toFun := by
    have hm : ∀ c, Continuous fun e : (T.shapeAt U R).top => frameMap e c := fun c =>
      continuous_ofEndsMap ((continuous_apply c).comp continuous_subtype_val) fun e => e.2.1 c
    refine (Continuous.subtype_mk (continuous_pi fun a => ?_) _).prodMk
      (Continuous.subtype_mk (continuous_pi fun r =>
        (continuous_apply r.1).comp continuous_subtype_val) _)
    unfold relPosition
    cases T.parent a with
    | none => exact continuous_const
    | some b =>
      exact BoxMap.continuous_mul.comp ((BoxMap.continuous_inv.comp (hm b)).prodMk (hm a))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have hr : Continuous fun p : T.fibre n × (T.rootShape U R).top => rootMap p.2 :=
      continuous_pi fun r => continuous_ofEndsMap
        (e := fun p : T.fibre n × (T.rootShape U R).top => p.2.1 r)
        ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))
        fun p => p.2.2.1 r
    exact BoxMap.continuous_onEnds.comp
      ((continuous_absMap hr (continuous_subtype_val.comp continuous_fst) a).prodMk
        continuous_const)

variable {V : T.Root → Set (Fin n → ℝ)}

theorem le_rootShape (hUV : ∀ r, U r ⊆ V r) : (T.rootShape U R).LE (T.rootShape V R) :=
  ⟨fun _ _ h => h, fun _ _ h => h, hUV⟩

theorem le_shapeAt (hUV : ∀ r, U r ⊆ V r) : (T.shapeAt U R).LE (T.shapeAt V R) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun a _ hx h => hUV ⟨a, h⟩ (hx h)⟩

/-- Enlarging the bounds of the roots is a weak equivalence of spaces of flags when it is one for
the roots alone. -/
theorem isWeakEquivalence_singularMap_shapeAt (hUV : ∀ r, U r ⊆ V r)
    (h : IsWeakEquivalence (FlagShape.singularMap (le_rootShape (R := R) hUV))) :
    IsWeakEquivalence (FlagShape.singularMap (le_shapeAt (R := R) hUV)) := by
  let i := TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := (T.shapeAt U R).top)
    (Y := TopCat.of (T.fibre n × (T.rootShape U R).top)) (T.splitHomeomorph U R))
  let j := TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := (T.shapeAt V R).top)
    (Y := TopCat.of (T.fibre n × (T.rootShape V R).top)) (T.splitHomeomorph V R))
  refine (IsWeakEquivalence.of_isIso j.hom).comp_iff_left.1 ?_
  let f : (T.rootShape U R).top ⟶ (T.rootShape V R).top := TopCat.ofHom
    ⟨Set.inclusion (le_rootShape (R := R) hUV).space_subset, continuous_inclusion _⟩
  have key : FlagShape.singularMap (le_shapeAt (R := R) hUV) ≫ j.hom = i.hom ≫
      TopCat.toSSet.map (X := TopCat.of (T.fibre n × (T.rootShape U R).top))
        (Y := TopCat.of (T.fibre n × (T.rootShape V R).top))
        (TopCat.ofHom ⟨Prod.map id f, continuous_id.prodMap f.hom.continuous⟩) := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, FlagShape.singularMap, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  rw [key]
  exact (IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_toSSet_prodMap _ f h)

/-- The same for a forest without separations at the roots. -/
theorem isWeakEquivalence_singularMap_shape (hUV : ∀ r, U r ⊆ V r)
    (hle : (T.shape (T.rootBound U)).LE (T.shape (T.rootBound V)))
    (h : IsWeakEquivalence (FlagShape.singularMap
      (le_rootShape (R := fun _ _ => False) hUV))) :
    IsWeakEquivalence (FlagShape.singularMap hle) := by
  have key : ∀ {F G F' G' : FlagShape n ι}, F = F' → G = G' → ∀ (hFG : F.LE G) (hFG' : F'.LE G'),
      IsWeakEquivalence (FlagShape.singularMap hFG) →
        IsWeakEquivalence (FlagShape.singularMap hFG') := by
    rintro F G _ _ rfl rfl hFG hFG' h
    exact h
  exact key (T.shapeAt_false U) (T.shapeAt_false V) _ hle
    (isWeakEquivalence_singularMap_shapeAt hUV h)

end BoxForest

end FactorizationHomology
