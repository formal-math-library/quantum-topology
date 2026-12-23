import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.FreeWithDuals
import Canon.HigherCat.FreeWithDuals.Witnesses.NatLine
import Canon.HigherCat.Hybrid.Sanity
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.PointedEvaluation.Sanity
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.FurtherNotions.FreeTangles.EquivalentLoops

/-!
# Tests for free k-monoidal higher categories with duals on one object

A monoidal functor out of a free category is given by its value on the generator, an arbitrary
object of the target.

* For `k = 0` there is no product, and the free category consists of its base and its generator.
  A set with a base is free on an element exactly when it has no third element and the two differ.
  The point with an empty base is not free.
* For `k = 1` and `n = 0` the natural numbers under addition are free on the number one. Freeness on
  an endomorphism in a category is invariant under equivalences of categories, so the natural
  numbers stay free when their object has isomorphic copies. The walking loop is not free, because
  it is no category.
* For `k = n = 1` the natural numbers, with identities only, are not free, because the number one
  has no dual.
-/

namespace HigherCat

namespace FreeWithDualsSanity

universe u

open CategoryTheory Simplicial Opposite

open EmptyBase FreeMonoidNerve PointedSanity FurtherNotions.FreeTangles

variable {N : ℕ}

/-- Restriction to a cell, followed by its inclusion, is evaluation at the cell. -/
theorem map_desc_toCell {k : ℕ} {A₀ A : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A}
    (a : A.obj (op (cellIndex N k)) _⦋0⦌) (b : representableBoundary.{u} (cellIndex N k) ⟶ A₀)
    (hb : representableBoundaryι _ ≫ representable.desc a = b ≫ j)
    (X : NUpleSimplicialSpace.{u} N) (x : X.Obj) :
    pointedMapSpace.map b (representable.desc a) hb X x ≫ kEnd.toCell k X x =
      pointedMapSpace.evalAt j X x (op (cellIndex N k)) a := by
  refine (PointedEvaluationSanity.map_evalAt b (representable.desc a) hb X x
    (op (cellIndex N k)) (ULift.up (𝟙 (cellIndex N k)))).trans (congrArg _ ?_)
  exact (desc_app_vertex a (op (cellIndex N k)) (ULift.up (𝟙 _))).trans (by simp)

/-- A `0`-fold endomorphism is an object, and restriction to an object is evaluation at it. -/
theorem isWeakEquivalence_map_desc_zero_iff {A₀ A : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A}
    (a : A.obj (op (cellIndex N 0)) _⦋0⦌) (b : representableBoundary.{u} (cellIndex N 0) ⟶ A₀)
    (hb : representableBoundaryι _ ≫ representable.desc a = b ≫ j)
    (X : NUpleSimplicialSpace.{u} N) (x : X.Obj) :
    IsWeakEquivalence (Y := kEnd 0 X x) (pointedMapSpace.map b (representable.desc a) hb X x) ↔
      IsWeakEquivalence (pointedMapSpace.evalAt j X x (op (cellIndex N 0)) a) := by
  rw [← map_desc_toCell a b hb]
  exact ⟨fun h => IsWeakEquivalence.comp (Y := kEnd 0 X x) h (isWeakEquivalence_toCell_zero X x),
    fun h => IsWeakEquivalence.of_comp_right (Y := kEnd 0 X x)
      (isWeakEquivalence_toCell_zero X x) h⟩

section

variable {n k : ℕ} {A₀ A : NUpleSimplicialSpace.{0} (k + n)} {j : A₀ ⟶ A}
  {a : A.obj (op (cellIndex (k + n) k)) _⦋0⦌} {X : NUpleSimplicialSpace.{u} (k + n)}

/-- A monoidal functor out of the free category is its value at the generator. -/
theorem exists_isWeakEquivalence_comp_toCell (h : IsFreeKMonoidalWithDualsOn.{u} j a)
    (hX : IsCompleteNFoldSegal X) (hA : HasAdjoints X) (x : X.Obj) :
    ∃ e : pointedMapSpace (Functor.whiskerRight j SSet.uliftFunctor.{u, 0}) X x ⟶ kEnd k X x,
      IsWeakEquivalence e ∧ e ≫ kEnd.toCell k X x = pointedMapSpace.evalAt
        (Functor.whiskerRight j SSet.uliftFunctor.{u, 0}) X x (op (cellIndex (k + n) k))
          (ULift.up a) := by
  obtain ⟨-, -, b, hb, h⟩ := h
  exact ⟨_, h X hX hA x, map_desc_toCell _ b hb X x⟩

/-- The boundary of the generator lies in a base that is a subspace in only one way, and so the
classification does not depend on a choice. -/
theorem isWeakEquivalence_map_of_mono [Mono j] (h : IsFreeKMonoidalWithDualsOn.{u} j a)
    (b : representableBoundary.{u} (cellIndex (k + n) k) ⟶ A₀ ⋙ SSet.uliftFunctor.{u, 0})
    (hb : representableBoundaryι _ ≫
        representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) =
      b ≫ Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
    (hX : IsCompleteNFoldSegal X) (hA : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (Y := kEnd k X x) (pointedMapSpace.map b _ hb X x) := by
  obtain ⟨-, -, b', hb', h⟩ := h
  have : Mono (Functor.whiskerRight j SSet.uliftFunctor.{u, 0}) :=
    (NatTrans.mono_iff_mono_app _).2 fun K => (NatTrans.mono_iff_mono_app _).2 fun m =>
      (mono_iff_injective _).2 fun y z e => ULift.ext _ _
        ((mono_iff_injective ((j.app K).app m)).1 inferInstance (congrArg ULift.down e))
  obtain rfl : b = b' := (cancel_mono _).1 (hb.symm.trans hb')
  exact h X hX hA x

end

/-- A set, as a higher category with identities only. -/
abbrev setSpace (N : ℕ) (S : Type) : NUpleSimplicialSpace.{0} N :=
  NUpleSimplicialSpace.const N (discrete.obj S)

/-- An element of a set as its base. -/
def setBase (N : ℕ) {S : Type} (s : S) : pointSpace N ⟶ setSpace N S :=
  (Functor.const _).map (discrete.map (↾fun _ => s))

/-- The point and its lift are weakly contractible. -/
theorem isWeakEquivalence_toUnit_pointSpace (N : ℕ) (K : (Fin N → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((pointSpace N).obj K)) :=
  (isWeakEquivalence_toUnit_discrete_iff PUnit.{1}).2 ⟨inferInstance⟩

/-- The free `0`-monoidal category on one object. A `0`-monoidal category has a base and no
product, so the free one has the base and one more object: a set `S` with the base `s` is free on
`t`, as an `n`-category with identities only, exactly when it consists of `s` and `t` and these
differ. If `t` is the base, or if there is a third element, then functors are not classified by
their value at `t`. -/
theorem isFreeKMonoidalWithDualsOn_set_iff (n : ℕ) {S : Type} (s t : S) :
    IsFreeKMonoidalWithDualsOn.{u} (n := n) (k := 0) (setBase (0 + n) s) t ↔
      s ≠ t ∧ ∀ q : S, q = s ∨ q = t := by
  constructor
  · rintro ⟨-, -, b, hb, h⟩
    have := discrete_kanComplex (ULift.{u} Prop)
    let X : NUpleSimplicialSpace.{u} (0 + n) :=
      NUpleSimplicialSpace.const (0 + n) (discrete.obj (ULift.{u} Prop))
    have hX : IsHybrid 0 X := (isHybrid_zero_const_iff _ _).2 inferInstance
    let j := Functor.whiskerRight (setBase (0 + n) s) SSet.uliftFunctor.{u, 0}
    let x : X.Obj := ULift.up True
    have hw := (isWeakEquivalence_map_desc_zero_iff _ b hb X x).1
      (h X ((isHybrid_zero_iff _).1 hX) (hasAdjoints_const _) x)
    -- every predicate on `S` that holds for the base is a functor
    have key (g : S → Prop) (hg : g s) : ∃ v : pointedMapSpace j X x _⦋0⦌, ∀ q : S,
        (pointedMapSpace.evalAt j X x (op (cellIndex (0 + n) 0)) (ULift.up q)).app (op ⦋0⦌) v =
          ULift.up (g q) := by
      let f : setSpace (0 + n) S ⋙ SSet.uliftFunctor.{u, 0} ⟶ X :=
        (Functor.const _).map (discrete.map (↾fun i : ULift.{u} S => ULift.up (g i.down)))
      obtain ⟨v, hv⟩ := exists_point_of_strict j (C := X) x f
        (by ext K q y; exact congrArg ULift.up (eq_true hg))
      exact ⟨SSet.yonedaEquiv v, fun i => (SSet.yonedaEquiv_comp v _).symm.trans
        ((congrArg SSet.yonedaEquiv (PointedEvaluationSanity.evalAt_of_forget_eq j X x f v hv
          (op (cellIndex (0 + n) 0)) (ULift.up i))).trans (SSet.yonedaEquiv_const _))⟩
    refine ⟨?_, fun q => ?_⟩
    · rintro rfl
      obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (X := X.obj _) (ULift.up False))
      obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
      have e := congrArg (fun z => z.app (op ⦋0⦌) v)
        (PointedEvaluationSanity.evalAt_base_of_hasConstantPaths j X x (op (cellIndex (0 + n) 0))
          (hasConstantPaths_discrete _) (ULift.up PUnit.unit))
      exact (congrArg ULift.down (((π₀DiscreteEquiv _).symm.injective hc).symm.trans e)).mpr trivial
    · obtain ⟨v, hv⟩ := key (fun _ => True) trivial
      obtain ⟨w, hw'⟩ := key (fun r => r = s ∨ r = t) (Or.inl rfl)
      have e := hw.bijective_mapπ₀.1 (a₁ := SSet.π₀.mk v) (a₂ := SSet.π₀.mk w)
        (congrArg SSet.π₀.mk ((hv t).trans ((congrArg ULift.up (by simp)).trans (hw' t).symm)))
      have e' := congrArg (SSet.mapπ₀ (pointedMapSpace.evalAt j X x (op (cellIndex (0 + n) 0))
        (ULift.up q))) e
      exact (congrArg ULift.down ((hv q).symm.trans (((π₀DiscreteEquiv _).symm.injective
        e').trans (hw' q)))).mp trivial
  · rintro ⟨hst, hS⟩
    have := discrete_kanComplex S
    have hX : IsHybrid 0 (setSpace (0 + n) S) := (isHybrid_zero_const_iff _ _).2 inferInstance
    have hc := isCompletion_id_hom ((isHybrid_zero_iff _).1 hX)
    refine ⟨isWeakEquivalence_toUnit_pointSpace _, ⟨_, _, _, 𝟙 _, 𝟙 _, 𝟙 _,
        fun _ => isWeakEquivalence_id _, hc, hc, (isKMonoidal_zero_iff _).2 hX,
          hasAdjoints_const _⟩,
      NUpleSimplicialSpace.constAt _ (ULift.up PUnit.unit), cellBoundary_zero_hom_ext _ _,
      fun X hX _ x => (isWeakEquivalence_map_desc_zero_iff _ _ _ X x).2 ?_⟩
    let w : UniversalElement (PointPair.one.{u} (Fin (0 + n) → SimplexCategory)ᵒᵖ)
        (op (cellIndex (0 + n) 0)) :=
      { elt := ULift.up PUnit.unit
        arrow := fun {d} _ => (show d.unop ⟶ cellIndex (0 + n) 0 from fun i =>
          (SimplexCategory.const (d.unop i) ⦋0⦌ 0 : d.unop i ⟶ cellIndex (0 + n) 0 i)).op
        map_arrow := fun _ => rfl
        arrow_map := fun f => congrArg Quiver.Hom.op (funext fun i =>
          (SimplexCategory.eq_const_to_zero (f.unop i : _ ⟶ ⦋0⦌)).symm) }
    have hp : IsWeakEquivalence (pointedMapSpace.evalAt
        (Functor.whiskerRight (setBase (0 + n) false) SSet.uliftFunctor.{u, 0}) X x
        (op (cellIndex (0 + n) 0)) (ULift.up true)) :=
      PointPair.isWeakEquivalence_fst_evalAt w X (fun d => hX.2.1 d.unop) false _
    -- the set consists of its base and its generator, like the two truth values
    let φ : Bool ⟶ S := ↾fun c => bif c then t else s
    have : IsIso φ := (isIso_iff_bijective φ).2 ⟨by
      rintro (_ | _) (_ | _) h
      exacts [rfl, (hst h).elim, (hst h.symm).elim, rfl], fun q =>
        (hS q).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩⟩
    let ψ : setSpace (0 + n) Bool ⋙ SSet.uliftFunctor.{u, 0} ⟶
        setSpace (0 + n) S ⋙ SSet.uliftFunctor.{u, 0} :=
      Functor.whiskerRight ((Functor.const _).map (discrete.map φ)) _
    have hψ : Functor.whiskerRight (setBase (0 + n) false) SSet.uliftFunctor.{u, 0} ≫ ψ =
      𝟙 _ ≫ Functor.whiskerRight (setBase (0 + n) s) SSet.uliftFunctor.{u, 0} := rfl
    have : IsIso (coherentNat.precomp ψ X) :=
      ⟨coherentNat.precomp (inv ψ) X, by simp [← coherentNat.precomp_comp, coherentNat.precomp_id],
        by simp [← coherentNat.precomp_comp, coherentNat.precomp_id]⟩
    have hi : IsWeakEquivalence (pointedMapSpace.map (𝟙 _) ψ hψ X x) :=
      isWeakEquivalence_map_of_isWeakEquivalence hψ (fun d => hX.2.1 d.unop)
        (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _)
          (isWeakEquivalence_of_isIso _) x
    exact PointedEvaluationSanity.map_evalAt (𝟙 _) ψ hψ X x (op (cellIndex (0 + n) 0))
      (ULift.up true) ▸ hi.comp hp

/-- The point with an empty base is not free on its object: the base is no distinguished object. -/
theorem not_isFreeKMonoidalWithDualsOn_emptyBase (n : ℕ) :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := n) (k := 0) (fromNoBase (pointSpace (0 + n)))
      PUnit.unit :=
  fun h => ((isWeakEquivalence_toUnit_discrete_iff PEmpty.{1}).1
    (h.1 (op (zeroIndex _)))).some.default.elim

/-- An endomorphism in a category, as an edge of its nerve. -/
def loopEdge {C : Type} [SmallCategory C] {x : C} (f : x ⟶ x) :
    (nerveIn (0 : Fin (1 + 0)) C).obj (op (cellIndex (1 + 0) 1)) _⦋0⦌ :=
  (ComposableArrows.mk₁ f : nerve C _⦋1⦌)

/-- Equivalent categories are free on an endomorphism together. -/
theorem isFreeKMonoidalWithDualsOn_nerve_iff {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.IsEquivalence] {x : C} (f : x ⟶ x) :
    IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := 1) (objectBase 0 (F.obj x)) (loopEdge (F.map f)) ↔
      IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := 1) (objectBase 0 x) (loopEdge f) := by
  have key {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) [F.IsEquivalence] :
      (∃ (A' T Y : NUpleSimplicialSpace.{0} (1 + 0)) (i : nerveIn (0 : Fin (1 + 0)) D ⟶ A')
        (c : A' ⟶ Y) (d : T ⟶ Y), (∀ K, IsWeakEquivalence (i.app K)) ∧ IsCompletion c ∧
          IsCompletion d ∧ IsKMonoidal 1 0 T ∧ HasAdjoints T) →
      ∃ (A' T Y : NUpleSimplicialSpace.{0} (1 + 0)) (i : nerveIn (0 : Fin (1 + 0)) C ⟶ A')
        (c : A' ⟶ Y) (d : T ⟶ Y), (∀ K, IsWeakEquivalence (i.app K)) ∧ IsCompletion c ∧
          IsCompletion d ∧ IsKMonoidal 1 0 T ∧ HasAdjoints T := by
    rintro ⟨A', T, Y, i, c, d, hi, hc, h⟩
    have hC := isNFoldSegal_discreteSpace_nerve C
    have hD := isNFoldSegal_discreteSpace_nerve D
    have h₁ := (isDwyerKanEquivalence_nerveMap_iff F).2 ‹_›
    have h₂ := isDwyerKanEquivalence_of_forall_isWeakEquivalence i hD.kanComplex_level
      hc.1.kanComplex_level hi
    exact ⟨_, T, Y, 𝟙 _, nerveInMap 0 F ≫ i ≫ c, d, fun _ => isWeakEquivalence_id _,
      ⟨hC, hc.2.1, h₁.comp_of_isNFoldSegal (h₂.comp_of_isNFoldSegal hc.2.2 hc.2.1.1) hc.2.1.1⟩, h⟩
  unfold loopEdge
  rw [← nerveMap_app_mk₁]
  exact and_congr Iff.rfl (and_congr ⟨key F, key F.inv⟩
    (exists_isWeakEquivalence_map_nerve_iff F (funext fun i => by
      obtain rfl : i = (0 : Fin (1 + 0)) := Fin.fin_one_eq_zero i
      rfl) fun v => by fin_cases v <;> rfl))

/-- The natural numbers, with one object, are the free `1`-monoidal `0`-category with duals on one
object: a monoidal functor out of them is its value at the number one. -/
theorem isFreeKMonoidalWithDualsOn_nat :
    IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := 1)
      (objectBase 0 (SingleObj.star (Multiplicative ℕ)))
      (loopEdge (x := SingleObj.star (Multiplicative ℕ)) (Multiplicative.ofAdd 1)) := by
  have hC : IsCompletion (𝟙 (nerveIn (0 : Fin (1 + 0)) (SingleObj (Multiplicative ℕ)))) :=
    (isCompletion_nerveMap_iff (𝟭 (SingleObj (Multiplicative ℕ)))).2
      ⟨inferInstance, fun _ _ f hf => ⟨rfl, (Nat.add_eq_zero_iff.1 (IsIso.hom_inv_id f :)).2⟩⟩
  refine ⟨isWeakEquivalence_toUnit_pointSpace _, ⟨_, _, _, 𝟙 _, _, _,
    fun _ => isWeakEquivalence_id _, hC, hC, isKMonoidal_nerve_singleObj (Multiplicative ℕ),
      hasAdjoints_of_le_one _ le_rfl⟩, ?_⟩
  obtain ⟨b, hb, h⟩ := exists_isWeakEquivalence_map_chains.{u} (r := 0)
    (c := cellIndex (1 + 0) 1) (funext fun i => by
      obtain rfl : i = (0 : Fin (1 + 0)) := Fin.fin_one_eq_zero i
      rfl)
    (Functor.whiskerRight (objectBase 0 (SingleObj.star (Multiplicative ℕ)))
      SSet.uliftFunctor.{u, 0})
    (a := ULift.up (loopEdge (x := SingleObj.star (Multiplicative ℕ)) (Multiplicative.ofAdd 1)))
    fun i => by fin_cases i <;> rfl
  exact ⟨b, hb, fun X hX _ x => h X (fun K => hX.2.1 K.unop)
    (isSegalSpace_line hX.1.1) x⟩

/-- The natural numbers remain free when their object is replaced by several isomorphic ones. -/
theorem isFreeKMonoidalWithDualsOn_nat_inducedCategory {S : Type} (s : S) :
    IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := 1)
      (objectBase 0 (C := InducedCategory _ fun _ : S => SingleObj.star (Multiplicative ℕ)) s)
      (loopEdge (x := s) (InducedCategory.homMk (Multiplicative.ofAdd 1))) := by
  have : (inducedFunctor fun _ : S => SingleObj.star (Multiplicative ℕ)).IsEquivalence :=
    { essSurj := ⟨fun _ => ⟨s, ⟨Iso.refl _⟩⟩⟩ }
  exact (isFreeKMonoidalWithDualsOn_nerve_iff (inducedFunctor _) _).1 isFreeKMonoidalWithDualsOn_nat

/-- The walking loop, an object with one endomorphism and none of its powers: the chains of natural
numbers that rise by at most one. -/
abbrev loopSpace : NUpleSimplicialSpace.{0} (1 + 0) :=
  (risingAtMost.{0} (r := 0) 1).toFunctor ⋙ discrete

/-- The object of the walking loop, as a base. -/
def loopBase : pointSpace (1 + 0) ⟶ loopSpace :=
  Functor.whiskerRight ((Functor.const _).map (↾ULift.up) ≫ constantChain.{0} (r := 0) 1) discrete

/-- The endomorphism of the walking loop. -/
def loopGenerator : loopSpace.obj (op (cellIndex (1 + 0) 1)) _⦋0⦌ :=
  ⟨ofSeq ⟨fun i => (i : ℕ), fun _ _ h => h⟩, Nat.le_refl 1⟩

/-- The walking loop is not free on its endomorphism: it is no category, because the square of its
endomorphism is missing. -/
theorem not_isFreeKMonoidalWithDualsOn_loop :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := 1) loopBase loopGenerator := by
  rintro ⟨-, ⟨A', T, Y, i, c, d, hi, hc, -⟩, -⟩
  have hA := isSegalSpace_line (r := 0) hc.1.1
  have hS : IsSegalSpace (line.op ⋙ loopSpace) := (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (line (r := 0)).op i) (fun m => hi _) (fun m => discrete_kanComplex _)
      hA.1).2 hA
  have h := (isHomotopyPullback_discrete_iff _ _ _ _).1 (hS.2 1 1)
  obtain ⟨t, h₁, h₂⟩ := Limits.Types.exists_of_isPullback h loopGenerator loopGenerator
    (Subtype.ext (chains_ext fun i => by
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      exact (height_zero _).trans (height_zero _).symm))
  have e₁ : height t.1 (0 : Fin 3) + 1 = height t.1 (1 : Fin 3) :=
    (congrArg (_ + height (r := 0) (d := op (line.obj ⦋1⦌)) ·.1 1) h₁).symm.trans
      (height_map (line.op.map (SimplexCategory.subinterval (n := 2) 0 1 (by omega)).op) t.1 1)
  have e₂ : height t.1 (1 : Fin 3) + 1 = height t.1 (2 : Fin 3) :=
    (congrArg (_ + height (r := 0) (d := op (line.obj ⦋1⦌)) ·.1 1) h₂).symm.trans
      (height_map (line.op.map (SimplexCategory.subinterval (n := 2) 1 1 (by omega)).op) t.1 1)
  have e₀ : height t.1 (2 : Fin 3) ≤ 1 := t.2
  omega

/-- Duals are part of freeness: for `k = n = 1` the natural numbers under addition, with identity
morphisms only, are not free on the number one, because it has no dual. -/
theorem not_isFreeKMonoidalWithDualsOn_natLine :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := 1) (k := 1) NatLine.base NatLine.generator :=
  fun ⟨_, ⟨_, _, _, i, _, _, hi, hc, hd, _, hT⟩, _⟩ =>
    NatLine.not_hasAdjoints_of_isCompletion i hi hc hd hT

end FreeWithDualsSanity

end HigherCat
