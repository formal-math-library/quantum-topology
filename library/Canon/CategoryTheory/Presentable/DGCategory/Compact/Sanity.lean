import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.Lemmas.InfinityCat.Stable.SuspensionCocones
import Canon.Lemmas.Quasicategory.ExactCube
import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.Quasicategory.ShapeIso
import Canon.Lemmas.Quasicategory.SquareShape
import Canon.Lemmas.Quasicategory.ThinSuspension
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Models.NervePushoutConverse
import Canon.Models.NervePushoutIff
import Mathlib.Logic.Small.Set

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace CompactSanity

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => by
  simpa only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] using x.2⟩

/-- The vertex `i` of `Δ[1]`. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hX.from T) (hY.from T) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
noncomputable def isTerminalIhom (A : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

/-- The opposite of a terminal simplicial set is terminal. -/
noncomputable def isTerminalOp {X : SSet.{u}} (hX : IsTerminal X) : IsTerminal X.op :=
  hX.isTerminalObj opEquivalence.functor X

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- Cocone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalCoconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))

/-- Cone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalConeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))

/-- The map from a terminal simplicial set to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Two vertices of a terminal simplicial set are equal. -/
theorem eq_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (a b : X _⦋0⦌) : a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- Every vertex of a terminal simplicial set is a zero object. -/
theorem isZeroObject_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (z : X _⦋0⦌) :
    IsZeroObject X z :=
  ⟨fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX z w),
    fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX w z)⟩

/-- Every cocone in a terminal simplicial set is a colimit cocone. -/
theorem isColimitCocone_of_isTerminal {K X : SSet.{u}} (hX : IsTerminal X) {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) : IsColimitCocone c := fun w =>
  trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace (isTerminalCoconeSpace hX p) c w)

/-- Every cone in a terminal simplicial set is a limit cone. -/
theorem isLimitCone_of_isTerminal {K X : SSet.{u}} (hX : IsTerminal X) {p : K ⟶ X}
    (c : (coneSpace p) _⦋0⦌) : IsLimitCone c := fun w =>
  trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace (isTerminalConeSpace hX p) w c)

/-- Every square in a terminal simplicial set is a pushout square. -/
theorem isStronglyCocartesianCube_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {k : ℕ}
    (q : cube k ⟶ X) : IsStronglyCocartesianCube q := fun _ =>
  ⟨yonedaEquiv ((isTerminalCoconeSpace hX _).from Δ[0]), eq_of_isTerminal hX _ _,
    hX.hom_ext _ _, isColimitCocone_of_isTerminal hX _⟩

/-- Every square in a terminal simplicial set is a pullback square. -/
theorem isCartesianCube_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {k : ℕ}
    (q : cube k ⟶ X) : IsCartesianCube q :=
  ⟨yonedaEquiv ((isTerminalConeSpace hX _).from Δ[0]), eq_of_isTerminal hX _ _,
    hX.hom_ext _ _, isLimitCone_of_isTerminal hX _⟩

/-- `Δ[0]` is a quasi-category. -/
instance : (Δ[0] : SSet.{u}).Quasicategory where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Degenerate: the point `Δ[0]` is stable (the zero category). -/
theorem isStable_stdSimplex_zero : IsStable (Δ[0] : SSet.{u}) :=
  ⟨inferInstance,
    ⟨stdSimplex.obj₀Equiv.symm 0,
      fun w => trivialFibrations_toUnit_of_isTerminal
        (isTerminalHomSpace stdSimplex.isTerminalObj₀ _ w),
      fun w => trivialFibrations_toUnit_of_isTerminal
        (isTerminalHomSpace stdSimplex.isTerminalObj₀ w _)⟩,
    fun _ _ p => ⟨yonedaEquiv ((isTerminalCoconeSpace stdSimplex.isTerminalObj₀ p).from Δ[0]),
      isColimitCocone_of_isTerminal stdSimplex.isTerminalObj₀ _⟩,
    fun _ _ p => ⟨yonedaEquiv ((isTerminalCoconeSpace (isTerminalOp stdSimplex.isTerminalObj₀)
      p).from Δ[0]), isColimitCocone_of_isTerminal (isTerminalOp stdSimplex.isTerminalObj₀) _⟩,
    fun q => ⟨fun _ => isStronglyCocartesianCube_of_isTerminal stdSimplex.isTerminalObj₀ q,
      fun _ => isCartesianCube_of_isTerminal stdSimplex.isTerminalObj₀ q⟩⟩

instance (T : SSet.{u}) (n : SimplexCategoryᵒᵖ) : IsEmpty ((emptySSet.{u} ⊗ T).obj n) :=
  ⟨fun x => isEmptyElim x.1⟩

/-- `∅ ⊗ T` is initial. -/
def isInitialEmptyTensor (T : SSet.{u}) : IsInitial (emptySSet.{u} ⊗ T) :=
  IsInitial.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun x => isEmptyElim x
                naturality := fun _ _ _ => by ext x; exact isEmptyElim x })
    (fun _ _ => by ext _ x; exact isEmptyElim x)

/-- The functor category `Z^∅` is terminal. -/
noncomputable def isTerminalIhomEmpty (Z : SSet.{u}) : IsTerminal ((ihom emptySSet.{u}).obj Z) :=
  IsTerminal.ofUniqueHom (fun T => curry ((isInitialEmptyTensor T).to Z))
    (fun _ _ => uncurry_injective ((isInitialEmptyTensor _).hom_ext _ _))

/-- Every vertex `y` is the apex of a cocone on the empty diagram. -/
theorem exists_cocone_empty {Y : SSet.{u}} (p : emptySSet.{u} ⟶ Y) (y : Y _⦋0⦌) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = y :=
  ⟨yonedaEquiv (pullback.lift ((isTerminalIhomEmpty _).from Δ[0]) (yonedaEquiv.symm y)
    ((isTerminalTensor (isTerminalIhomEmpty _) (isTerminalIhomEmpty _)).hom_ext _ _)), by
      rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩

/-- A trivial fibration to the point has a vertex (lift against `∅ ⟶ Δ[0]`). -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- A map of cocones `a → b` gives an edge between the apexes. -/
theorem exists_edge_coconeApex {K X : SSet.{u}} {p : K ⟶ X} {a b : (coconeSpace p) _⦋0⦌}
    (h : (homSpace (coconeSpace p) a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = coconeApex a ∧ X.δ 0 e = coconeApex b := by
  obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace h
  refine ⟨(pullback.snd _ _ : coconeSpace p ⟶ X).app _ e, ?_, ?_⟩
  · rw [coconeApex, ← h1, δ_naturality_apply]
  · rw [coconeApex, ← h0, δ_naturality_apply]

/-- A zero object has an edge from and an edge to every vertex. -/
theorem IsZeroObject.edges {X : SSet.{u}} {z : X _⦋0⦌} (h : IsZeroObject X z) (w : X _⦋0⦌) :
    (∃ e : X _⦋1⦌, X.δ 1 e = w ∧ X.δ 0 e = z) ∧ ∃ e : X _⦋1⦌, X.δ 1 e = z ∧ X.δ 0 e = w :=
  ⟨exists_edge_of_homSpace (nonempty_of_trivialFibrations (h.2 w)).some,
    exists_edge_of_homSpace (nonempty_of_trivialFibrations (h.1 w)).some⟩

/-- An edge `a → b` of `X.op` is an edge `b → a` of `X`. -/
theorem exists_edge_of_op {X : SSet.{u}} {a b : X.op _⦋0⦌} {e : X.op _⦋1⦌}
    (h1 : X.op.δ 1 e = a) (h0 : X.op.δ 0 e = b) :
    ∃ e' : X _⦋1⦌, X.δ 1 e' = opObjEquiv b ∧ X.δ 0 e' = opObjEquiv a := by
  refine ⟨opObjEquiv e, ?_, ?_⟩
  · rw [← h0, op_δ, Equiv.apply_symm_apply]
    rfl
  · rw [← h1, op_δ, Equiv.apply_symm_apply]
    rfl

/-- `Δ[1]` has no edge from `1` to `0`. -/
theorem not_edge_one_zero (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h1 : (Δ[1] : SSet.{u}).δ 1 e = v 1) (h0 : (Δ[1] : SSet.{u}).δ 0 e = v 0) : False := by
  have a : e 0 = 1 := congrArg stdSimplex.obj₀Equiv h1
  have b : e 1 = 0 := congrArg stdSimplex.obj₀Equiv h0
  have h := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at h
  exact absurd h (by decide)

/-- No vertex `z` of `Δ[1]` has edges to and from every vertex. -/
theorem not_edges_stdSimplex_one (z : (Δ[1] : SSet.{u}) _⦋0⦌)
    (h : ∀ w, (∃ e : (Δ[1] : SSet.{u}) _⦋1⦌, Δ[1].δ 1 e = w ∧ Δ[1].δ 0 e = z) ∧
      ∃ e : (Δ[1] : SSet.{u}) _⦋1⦌, Δ[1].δ 1 e = z ∧ Δ[1].δ 0 e = w) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, z = v i := ⟨stdSimplex.obj₀Equiv z, (Equiv.symm_apply_apply _ _).symm⟩
  fin_cases i
  · obtain ⟨e, h1, h0⟩ := (h (v 1)).1
    exact not_edge_one_zero e h1 h0
  · obtain ⟨e, h1, h0⟩ := (h (v 0)).2
    exact not_edge_one_zero e h1 h0

/-- Degenerate: the vertex of the point `Δ[0]` is a zero object. -/
theorem isZeroObject_stdSimplex_zero (z : (Δ[0] : SSet.{u}) _⦋0⦌) : IsZeroObject Δ[0] z :=
  isZeroObject_of_isTerminal stdSimplex.isTerminalObj₀ z

/-- Non-instance: `Δ[1]` has no zero object (`0` is initial only, `1` terminal only). -/
theorem not_isZeroObject_stdSimplex_one (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ¬ IsZeroObject Δ[1] z := fun h =>
  not_edges_stdSimplex_one z fun w => IsZeroObject.edges h w

/-- Non-instance: `Δ[1].op` has no zero object. -/
theorem not_isZeroObject_stdSimplex_one_op (z : (Δ[1] : SSet.{u}).op _⦋0⦌) :
    ¬ IsZeroObject Δ[1].op z := fun h =>
  not_edges_stdSimplex_one (opObjEquiv z) fun w => by
    obtain ⟨⟨e, h1, h0⟩, ⟨e', h1', h0'⟩⟩ := IsZeroObject.edges h (opObjEquiv.symm w)
    obtain ⟨f, hf1, hf0⟩ := exists_edge_of_op h1' h0'
    obtain ⟨f', hf1', hf0'⟩ := exists_edge_of_op h1 h0
    rw [Equiv.apply_symm_apply] at hf1 hf0'
    exact ⟨⟨f, hf1, hf0⟩, ⟨f', hf1', hf0'⟩⟩

/-- Degenerate (the zero category): in a terminal ∞-category every object is a suspension of
every object. -/
theorem isSuspension_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsSuspension X x y :=
  ⟨hX.from _, yonedaEquiv ((isTerminalCoconeSpace hX _).from Δ[0]), eq_of_isTerminal hX _ _,
    isZeroObject_of_isTerminal hX _, isZeroObject_of_isTerminal hX _,
    isColimitCocone_of_isTerminal hX _, eq_of_isTerminal hX _ _⟩

/-- **One notion of suspension:** the apex of a colimit cocone on `0 ← x → 0` is the last corner of
a pushout square `x → 0`, `x → 0`, which is `InfinityCat.IsSuspension`. -/
theorem isSuspension_iff_square {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    IsSuspension X x y ↔ InfinityCat.IsSuspension X x y :=
  InfinityCat.isSuspension_iff_sset.symm

/-- Degenerate: in the point, `Σ 0 = 0`. -/
theorem isSuspension_stdSimplex_zero (x : (Δ[0] : SSet.{u}) _⦋0⦌) : IsSuspension Δ[0] x x :=
  isSuspension_of_isTerminal stdSimplex.isTerminalObj₀ x x

/-- Degenerate: in the point, `Ω 0 = 0`. -/
theorem isLoop_stdSimplex_zero (x : (Δ[0] : SSet.{u}) _⦋0⦌) : IsLoop Δ[0] x x :=
  isSuspension_of_isTerminal (isTerminalOp stdSimplex.isTerminalObj₀) _ _

/-- Non-instance: no object of `Δ[1]` has a suspension (a pushout of `0 ← x → 0` needs zero
objects; with initial objects in their place, `0 ⊔_0 0 = 0` would be one). -/
theorem not_isSuspension_stdSimplex_one (x y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ¬ IsSuspension Δ[1] x y := fun ⟨_, _, _, h1, _⟩ =>
  not_isZeroObject_stdSimplex_one _ h1

/-- Non-instance: in the nerve of the category of abelian groups the vertex `ℤ` is not a zero
object. -/
theorem not_isZeroObject_nerve_ab :
    ¬ IsZeroObject (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ))) := fun h =>
  one_ne_zero (α := ℤ) (congrArg
    (fun k : (AsSmall.up.obj (ModuleCat.of ℤ ℤ) : AsSmall.{1} (ModuleCat.{0} ℤ)) ⟶
        AsSmall.up.obj (ModuleCat.of ℤ ℤ) => (AsSmall.down.map k).hom (1 : ℤ))
    (((isZeroVertex_nerve_iff_isZero _).1 h).eq_of_src (𝟙 _) (AsSmall.up.map 0)))

/-- Agreement: the zero objects of this module are the zero vertices of
`Canon.AlgebraicTopology.Quasicategory.Stable`, the vertices that are initial and terminal. -/
theorem isZeroObject_iff_isZeroVertex (X : SSet.{u}) (z : X _⦋0⦌) :
    IsZeroObject X z ↔ IsZeroVertex X z :=
  Iff.rfl

/-- Characterisation: in the nerve of a category the zero objects are the vertices of the zero
objects of the category. -/
theorem isZeroObject_nerve_iff_isZero.{v', u'} {D : Type u'} [Category.{v'} D] (x : D) :
    IsZeroObject (nerve D) (nerveEquiv.symm x) ↔ IsZero x :=
  isZeroVertex_nerve_iff_isZero x

/-- Example: the zero group is a zero object of the nerve of the category of abelian groups, a
simplicial set with vertices that are not zero objects (`not_isZeroObject_nerve_ab`). -/
theorem isZeroObject_nerve_ab :
    IsZeroObject (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit))) :=
  (isZeroObject_nerve_iff_isZero _).2 NervePushout.isZero_ab

/-- A suspension of an object that is not zero: in the nerve of the category of abelian groups
the suspension of `ℤ` is `0`, the pushout of `0 ← ℤ → 0`.  Only the two feet of the span are
zero objects; its source `ℤ` is not (`not_isZeroObject_nerve_ab`). -/
theorem isSuspension_nerve_ab :
    IsSuspension (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit))) := by
  have hz0 : IsZero (AsSmall.up.obj (ModuleCat.of ℤ PUnit) : AsSmall.{1} (ModuleCat.{0} ℤ)) :=
    NervePushout.isZero_ab
  have : Epi (AsSmall.up.map (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ PUnit)) := hz0.epi _
  have hs := PushoutCocone.isColimitMkIdId
    (AsSmall.up.map (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ PUnit))
  have hz : IsZeroObject (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit))) :=
    (isZeroVertex_nerve_iff_isZero _).2 hz0
  have e₀ : horn.const 0 0 0 (Opposite.op ⦋0⦌) = NervePushout.hv₀.{1} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₁ : horn.const 0 0 1 (Opposite.op ⦋0⦌) = NervePushout.hv₁.{1} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₂ : horn.const 0 0 2 (Opposite.op ⦋0⦌) = NervePushout.hv₂.{1} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  refine ⟨hornSpan (NervePushout.edgeOf (AsSmall.up.map 0))
    (NervePushout.edgeOf (AsSmall.up.map 0)), NervePushout.coconeVertex _, ?_, ?_, ?_,
    NervePushout.isColimitCocone_coconeVertex _ hs, NervePushout.coconeApex_coconeVertex _⟩
  · rw [e₀, ← NervePushout.δ_app, NervePushout.hornSpan_app_ι₀₁]
    exact (NervePushout.edgeOf _).src_eq
  · rw [e₁, NervePushout.hornSpan_app_hv₁]
    exact hz
  · rw [e₂, NervePushout.hornSpan_app_hv₂]
    exact hz

/-- Non-instance: no object of `Δ[1]` has a loop object (a pullback of `0 → x ← 0` needs zero
objects; with terminal objects in their place, `1 ×_1 1 = 1` would be one). -/
theorem not_isLoop_stdSimplex_one (x y : (Δ[1] : SSet.{u}) _⦋0⦌) : ¬ IsLoop Δ[1] x y :=
  fun ⟨_, _, _, h1, _⟩ => not_isZeroObject_stdSimplex_one_op _ h1

/-- Taking the opposite twice gives the simplicial set back. -/
theorem op_op_eq (X : SSet.{u}) : X.op.op = X := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun n m f => heq_of_eq ?_)
  have h : SimplexCategory.rev.map (SimplexCategory.rev.map f.unop) = f.unop :=
    SimplexCategory.rev_map_rev_map f.unop
  exact congrArg (fun g : m.unop ⟶ n.unop => X.map g.op) h

/-- Initial vertices do not depend on the name of the simplicial set. -/
theorem isHomInitial_cast {X Y : SSet.{u}} (h : Y = X) (x : X _⦋0⦌) :
    IsHomInitial Y (cast (by rw [h]) x) ↔ IsHomInitial X x := by
  subst h
  rfl

/-- Suspensions do not depend on the name of the simplicial set. -/
theorem isSuspension_cast {X Y : SSet.{u}} (h : Y = X) (x y : X _⦋0⦌) :
    IsSuspension Y (cast (by rw [h]) x) (cast (by rw [h]) y) ↔ IsSuspension X x y := by
  subst h
  rfl

/-- Zero objects are self-dual: a vertex is a zero object of `Xᵒᵖ` exactly when it is one of
`X`. -/
theorem isZeroObject_op_iff (X : SSet.{u}) (z : X _⦋0⦌) :
    IsZeroObject X.op (opObjEquiv.symm z) ↔ IsZeroObject X z := by
  have h1 : IsHomTerminal X z ↔ IsHomInitial X.op (opObjEquiv.symm z) :=
    isHomTerminal_iff_isHomInitial_op X z
  have h2 : IsHomTerminal X.op (opObjEquiv.symm z) ↔ IsHomInitial X z :=
    (isHomTerminal_iff_isHomInitial_op X.op (opObjEquiv.symm z)).trans
      (isHomInitial_cast (op_op_eq X) z)
  exact ⟨fun h => ⟨h2.1 h.2, h1.2 h.1⟩, fun h => ⟨h1.1 h.2, h2.2 h.1⟩⟩

/-- Loop objects are dual to suspensions: `y` is a loop object of `x` in `Xᵒᵖ` exactly when `y`
is a suspension of `x` in `X`. -/
theorem isLoop_op_iff_isSuspension (X : SSet.{u}) (x y : X _⦋0⦌) :
    IsLoop X.op (opObjEquiv.symm x) (opObjEquiv.symm y) ↔ IsSuspension X x y :=
  isSuspension_cast (op_op_eq X) x y

/-- Non-instance: the vertex `ℤ` of the opposite of the nerve of abelian groups is not a zero
object. -/
theorem not_isZeroObject_op_nerve_ab :
    ¬ IsZeroObject (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))).op
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ)))) := fun h =>
  not_isZeroObject_nerve_ab ((isZeroObject_op_iff _ _).1 h)

/-- A loop object of an object that is not zero: in the opposite of the nerve of abelian groups
`Ω ℤ = 0`, the pullback of `0 → ℤ ← 0` there; `ℤ` is not a zero object
(`not_isZeroObject_op_nerve_ab`). -/
theorem isLoop_op_nerve_ab :
    IsLoop (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))).op
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ))))
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit)))) :=
  (isLoop_op_iff_isSuspension _ _ _).2 isSuspension_nerve_ab

/-- Value: in the nerve of a category every suspension is a zero object. The pushout of
`0 ← x → 0` in a category is `0`: a colimit cocone has exactly one morphism from its apex to
each object, because every such morphism is a morphism of cocones. -/
theorem isZero_of_isSuspension_nerve {C : Type u} [SmallCategory C] {x y : (nerve C) _⦋0⦌}
    (h : IsSuspension (nerve C) x y) : IsZero (nerveEquiv y) := by
  obtain ⟨p, c, -, h₁, h₂, hc, rfl⟩ := h
  have e₁ : horn.const 0 0 1 (Opposite.op ⦋0⦌) = NervePushout.hv₁.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₂ : horn.const 0 0 2 (Opposite.op ⦋0⦌) = NervePushout.hv₂.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact NervePushout.isZero_coconeApex_of_isColimitCocone p c h₁ h₂ hc

/-- Characterisation: in the nerve of a category, `y` is a suspension of `x` exactly when `y` is
a zero object, whatever `x` is. -/
theorem isSuspension_nerve_iff_isZero {C : Type u} [SmallCategory C] (x y : C) :
    IsSuspension (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔ IsZero y := by
  refine ⟨fun h => by simpa using isZero_of_isSuspension_nerve h, fun hy => ?_⟩
  have : Epi (hy.from_ x) := hy.epi _
  have hs := PushoutCocone.isColimitMkIdId (hy.from_ x)
  have hz : IsZeroObject (nerve C) (nerveEquiv.symm y) := (isZeroVertex_nerve_iff_isZero _).2 hy
  have e₀ : horn.const 0 0 0 (Opposite.op ⦋0⦌) = NervePushout.hv₀.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₁ : horn.const 0 0 1 (Opposite.op ⦋0⦌) = NervePushout.hv₁.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₂ : horn.const 0 0 2 (Opposite.op ⦋0⦌) = NervePushout.hv₂.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  refine ⟨hornSpan (NervePushout.edgeOf (hy.from_ x)) (NervePushout.edgeOf (hy.from_ x)),
    NervePushout.coconeVertex _, ?_, ?_, ?_, NervePushout.isColimitCocone_coconeVertex _ hs,
    NervePushout.coconeApex_coconeVertex _⟩
  · rw [e₀, ← NervePushout.δ_app, NervePushout.hornSpan_app_ι₀₁]
    exact (NervePushout.edgeOf _).src_eq
  · rw [e₁, NervePushout.hornSpan_app_hv₁]
    exact hz
  · rw [e₂, NervePushout.hornSpan_app_hv₂]
    exact hz

/-- Non-instance: in the nerve of the category of abelian groups `ℤ` is not a suspension of `ℤ`.
There is a cocone with apex `ℤ` under the span `0 ← ℤ → 0` (both legs zero), but it is not a
colimit cocone. -/
theorem not_isSuspension_nerve_ab_self :
    ¬ IsSuspension (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ))) := fun h =>
  one_ne_zero (α := ℤ) (congrArg
    (fun k : (AsSmall.up.obj (ModuleCat.of ℤ ℤ) : AsSmall.{1} (ModuleCat.{0} ℤ)) ⟶
        AsSmall.up.obj (ModuleCat.of ℤ ℤ) => (AsSmall.down.map k).hom (1 : ℤ))
    (((isSuspension_nerve_iff_isZero _ _).1 h).eq_of_src (𝟙 _) (AsSmall.up.map 0)))

/-- Characterisation: in the opposite of the nerve of a category, `y` is a loop object of `x`
exactly when `y` is a zero object. -/
theorem isLoop_op_nerve_iff_isZero {C : Type u} [SmallCategory C] (x y : C) :
    IsLoop (nerve C).op (opObjEquiv.symm (nerveEquiv.symm x))
      (opObjEquiv.symm (nerveEquiv.symm y)) ↔ IsZero y :=
  (isLoop_op_iff_isSuspension _ _ _).trans (isSuspension_nerve_iff_isZero x y)

/-- Non-instance: in the opposite of the nerve of the category of abelian groups `ℤ` is not a
loop object of `ℤ`. -/
theorem not_isLoop_op_nerve_ab_self :
    ¬ IsLoop (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))).op
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ))))
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ)))) := fun h =>
  not_isSuspension_nerve_ab_self ((isLoop_op_iff_isSuspension _ _ _).1 h)

/-- Uniqueness on nerves: in the nerve of a category two suspensions of an object are isomorphic
(both are zero objects). -/
theorem nonempty_iso_of_isSuspension_nerve {C : Type u} [SmallCategory C] {x y y' : (nerve C) _⦋0⦌}
    (h : IsSuspension (nerve C) x y) (h' : IsSuspension (nerve C) x y') :
    Nonempty (nerveEquiv y ≅ nerveEquiv y') :=
  ⟨(isZero_of_isSuspension_nerve h).iso (isZero_of_isSuspension_nerve h')⟩

/-- The first edge of the span of two edges with the same source. -/
theorem hornSpan_app_ι₀₁ {X : SSet.{u}} {a b c : X _⦋0⦌} (g : Edge a b) (f : Edge a c) :
    (hornSpan g f).app _ (yonedaEquiv horn₂₀.ι₀₁) = g.edge := by
  show yonedaEquiv (horn₂₀.ι₀₁ ≫ hornSpan g f) = _
  rw [show horn₂₀.ι₀₁ ≫ hornSpan g f = yonedaEquiv.symm g.edge from
    horn₂₀.isPushout.inl_desc _ _ _, Equiv.apply_symm_apply]

/-- The second edge of the span of two edges with the same source. -/
theorem hornSpan_app_ι₀₂ {X : SSet.{u}} {a b c : X _⦋0⦌} (g : Edge a b) (f : Edge a c) :
    (hornSpan g f).app _ (yonedaEquiv horn₂₀.ι₀₂) = f.edge := by
  show yonedaEquiv (horn₂₀.ι₀₂ ≫ hornSpan g f) = _
  rw [show horn₂₀.ι₀₂ ≫ hornSpan g f = yonedaEquiv.symm f.edge from
    horn₂₀.isPushout.inr_desc _ _ _, Equiv.apply_symm_apply]

/-- Existence: if `X` has finite colimits and a zero object `0`, then every object `x` has a
suspension, the apex of a colimit cocone of the span `0 ⟵ x ⟶ 0`. -/
theorem exists_isSuspension_of_hasFiniteColimits {X : SSet.{u}} (hX : HasFiniteColimits X)
    {z : X _⦋0⦌} (hz : IsZeroObject X z) (x : X _⦋0⦌) : ∃ y, IsSuspension X x y := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hz.2 x)
  obtain ⟨g⟩ := nonempty_edge_of_homSpace _ _ _ v
  obtain ⟨c, hc⟩ := hX Λ[2, 0] (hornSpan g g)
  have e₀ : horn.const 0 0 0 (Opposite.op ⦋0⦌) = NervePushout.hv₀.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₁ : horn.const 0 0 1 (Opposite.op ⦋0⦌) = NervePushout.hv₁.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have e₂ : horn.const 0 0 2 (Opposite.op ⦋0⦌) = NervePushout.hv₂.{u} :=
    Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  refine ⟨coconeApex c, hornSpan g g, c, ?_, ?_, ?_, hc, rfl⟩
  · rw [e₀, ← NervePushout.δ_app, hornSpan_app_ι₀₁]
    exact g.src_eq
  · rw [e₁, ← NervePushout.δ_app, hornSpan_app_ι₀₁, g.tgt_eq]
    exact hz
  · rw [e₂, ← NervePushout.δ_app, hornSpan_app_ι₀₂, g.tgt_eq]
    exact hz

/-- The source's setting: in a stable ∞-category every object has a suspension. -/
theorem exists_isSuspension_of_isStable {X : SSet.{u}} (hX : IsStable X) (x : X _⦋0⦌) :
    ∃ y, IsSuspension X x y := by
  obtain ⟨-, ⟨z, hz⟩, hc, -, -⟩ := hX
  exact exists_isSuspension_of_hasFiniteColimits hc hz x

/-- The source's setting: in a stable ∞-category every object has a loop object. -/
theorem exists_isLoop_of_isStable {X : SSet.{u}} (hX : IsStable X) (x : X _⦋0⦌) :
    ∃ y, IsLoop X x y := by
  obtain ⟨-, ⟨z, hz⟩, -, hc, -⟩ := hX
  obtain ⟨y, hy⟩ := exists_isSuspension_of_hasFiniteColimits hc
    ((isZeroObject_op_iff X z).2 hz) (opObjEquiv.symm x)
  exact ⟨opObjEquiv y, hy⟩

/-- A constant map takes the value `y` on every vertex. -/
theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (Opposite.op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp
  exact key _

/-- Evaluating a vertex `F` of `D^C` at `k` is applying `homOfVertex F` to `k`. -/
theorem evalAt_app_vertex {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (k : C _⦋0⦌) :
    (evalAt D k).app (Opposite.op ⦋0⦌) F = (homOfVertex F).app (Opposite.op ⦋0⦌) k := by
  have h : homOfVertex F = lift (𝟙 C) (const F) ≫ (ihom.ev C).app D := by
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev C).app D).app _ ((const k).app _ F, F) =
    ((ihom.ev C).app D).app _ (k, (const F).app _ k)
  rw [const_app_vertex, const_app_vertex]

/-- The identity functor is exact. -/
theorem isExact_id (X : SSet.{u}) : IsExact (𝟙 X) := by
  intro K _ p c hc
  have key : ∀ G : X.op ⟶ X.op, G = 𝟙 _ → MapsToColimit G c := by
    rintro G rfl
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
  exact key _ (opFunctor.map_id X)

/-- Exact functors compose, so `1-Cat^St` is a subcategory. -/
theorem IsExact.comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsExact F)
    (hG : IsExact G) : IsExact (F ≫ G) := by
  intro K _ p c hc
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K _ c₁ h₁
  rw [opFunctor.map_comp, MapsToColimit, ← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl,
    by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` is not exact: it preserves the initial object
but not the terminal object (the limit of the empty diagram): the point is terminal, `0` is
not terminal in `Δ[1]`. -/
theorem not_isExact_vertex_zero : ¬ IsExact (const (X := Δ[0]) (v.{u} 0)) := fun h => by
  have hT := isTerminalOp (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))
  obtain ⟨c', ha, -, hc'⟩ := h emptySSet (Subcomplex.isInitialBot.to _)
    (yonedaEquiv ((isTerminalCoconeSpace hT _).from Δ[0])) (isColimitCocone_of_isTerminal hT _)
  obtain ⟨w, hw⟩ := exists_cocone_empty (Subcomplex.isInitialBot.to _ ≫ _)
    (opObjEquiv.symm (v.{u} 1))
  obtain ⟨e, h1, h0⟩ := exists_edge_coconeApex (nonempty_of_trivialFibrations (hc' w)).some
  obtain ⟨f, hf1, hf0⟩ := exists_edge_of_op h1 h0
  rw [hw, Equiv.apply_symm_apply] at hf1
  have hv (y : (Δ[0] : SSet.{u}) _⦋0⦌) : (const (X := Δ[0]) (v.{u} 0)).app _ y = v 0 := by
    change Δ[1].map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op (v 0) = v 0
    rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]
  rw [ha, opFunctor_map, Equiv.apply_symm_apply, hv] at hf0
  exact not_edge_one_zero f hf1 hf0

/-- A `κ'`-filtered simplicial set is `κ`-filtered for `κ ≤ κ'`. -/
theorem isCardinalFiltered_mono {κ κ' : Cardinal.{w}} (hκ : κ ≤ κ') {K : SSet.{u}}
    (h : IsCardinalFiltered.{w} κ' K) : IsCardinalFiltered.{w} κ K :=
  ⟨h.1, fun A p hA => h.2 A p (hA.trans_le (Cardinal.lift_le.2 hκ))⟩

/-- Characterisation: a compact object is `κ`-compact for every `κ ≥ ℵ₀` (fails if compact meant
`ℵ₁`-compact). -/
theorem isCardinalCompact_of_isCompactObject {X : SSet.{u}} {x : X _⦋0⦌} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) (h : IsCompactObject.{w} x) : IsCardinalCompact.{w} κ x :=
  fun K hK p c hf hc => h K hK p c (isCardinalFiltered_mono hκ hf) hc

/-- Characterisation: a `κ`-compact object with `κ ≤ ℵ₀` is compact (fails if compact meant
preserving all small colimits, i.e. `0`-compact). -/
theorem isCompactObject_of_isCardinalCompact {X : SSet.{u}} {x : X _⦋0⦌} {κ : Cardinal.{w}}
    (hκ : κ ≤ Cardinal.aleph0) (h : IsCardinalCompact.{w} κ x) : IsCompactObject.{w} x :=
  fun K hK p c hf hc => h K hK p c (isCardinalFiltered_mono hκ hf) hc

/-- Degenerate: the vertex of the point `Δ[0]` is compact. -/
theorem isCompactObject_stdSimplex_zero (z : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCompactObject.{w} z :=
  FoundationsSanity.isCardinalCompact_stdSimplex_zero _ z

/-- Degenerate: `X^c` of the point `Δ[0]` is all of `Δ[0]`. -/
theorem compactObjects_stdSimplex_zero : compactObjects.{w} (Δ[0] : SSet.{u}) = ⊤ := by
  ext n σ
  simp only [compactObjects, fullSubcomplex, Subfunctor.top_obj, Set.top_eq_univ,
    Set.mem_univ, iff_true]
  exact fun _ => FoundationsSanity.isCardinalCompact_stdSimplex_zero _ _

/-- Characterisation: for `κ ≤ ℵ₀`, the full sub-simplicial set on the `κ`-compact objects lies
in `X^c` (fails if `X^c` were spanned by `0`-compact objects, i.e. objects whose `Map(x, -)`
preserves all small colimits). -/
theorem fullSubcomplex_isCardinalCompact_le_compactObjects (X : SSet.{u}) {κ : Cardinal.{w}}
    (hκ : κ ≤ Cardinal.aleph0) :
    fullSubcomplex X (IsCardinalCompact.{w} κ) ≤ compactObjects.{w} X :=
  fun _ _ hσ f => isCompactObject_of_isCardinalCompact hκ (hσ f)

/-- Degenerate: the point `Δ[0]` is compactly generated, by the empty set (its one object is
zero). -/
theorem isCompactlyGenerated_stdSimplex_zero : IsCompactlyGenerated.{w} (Δ[0] : SSet.{u}) :=
  ⟨isStable_stdSimplex_zero,
    fun _ _ p => ⟨yonedaEquiv ((isTerminalCoconeSpace stdSimplex.isTerminalObj₀ p).from Δ[0]),
      isColimitCocone_of_isTerminal stdSimplex.isTerminalObj₀ _⟩,
    ∅, small_empty, fun _ hs => hs.elim, fun c _ => isZeroObject_stdSimplex_zero c⟩

/-- Non-instance: the empty ∞-category is not compactly generated, since it is not cocomplete
(the empty diagram has no colimit), though the generation clause holds vacuously. -/
theorem not_isCompactlyGenerated_empty : ¬ IsCompactlyGenerated.{w} emptySSet.{u} := fun h => by
  obtain ⟨c, -⟩ := h.2.1 emptySSet (fun _ => inferInstance) (𝟙 _)
  exact isEmptyElim (coconeApex c)

/-- An exact functor preserves pullbacks: a limit cone on a cospan in `X` is a colimit cocone on
a span `Λ[2, 0] ⟶ X.op`, and `F` carries it to a colimit cocone in `Y.op`. This is the
print's pullback clause read off the finite-limit body.
Catalogue: rt-def-exact-functor-2. -/
theorem IsExact.mapsToColimit_horn {X Y : SSet.{u}} (F : X ⟶ Y) : IsExact F →
    ∀ (p : (Λ[2, 0] : SSet.{u}) ⟶ X.op) (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c →
      MapsToColimit (opFunctor.map F) c :=
  fun hF p c hc => hF _ p c hc

/-- An exact functor preserves the limit of the empty diagram, the terminal object (the zero
object on a stable ∞-category): a colimit cocone on the empty diagram in `X.op` goes to one in
`Y.op`. This is the print's empty-diagram clause read off the
finite-limit body.
Catalogue: rt-def-exact-functor-2. -/
theorem IsExact.mapsToColimit_empty {X Y : SSet.{u}} (F : X ⟶ Y) : IsExact F →
    ∀ (p : emptySSet.{u} ⟶ X.op) (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c →
      MapsToColimit (opFunctor.map F) c :=
  fun hF p c hc => hF _ p c hc

/-- Exactness in the direct form of the source: a functor is exact exactly when it sends every
limit cone over a diagram indexed by a finite simplicial set to a limit cone (the body says this
through opposites and colimit cocones). -/
theorem isExact_iff_forall_mapsToLimit {X Y : SSet.{u}} (F : X ⟶ Y) :
    IsExact F ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌),
      IsLimitCone c → MapsToLimit F c :=
  isLeftExact_iff_forall_mapsToLimit F

/-- An exact functor preserves the limit of the empty diagram: it sends a terminal object to a
terminal object. -/
theorem IsExact.isHomTerminal {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsExact F) {z : X _⦋0⦌}
    (hz : IsHomTerminal X z) : IsHomTerminal Y (F.app _ z) := by
  have hK : IsInitial emptySSet.{u} := Subcomplex.isInitialBot
  obtain ⟨c, rfl⟩ := exists_coneApex_eq_of_isInitial hK (hK.to X) z
  obtain ⟨c', ha, -, hc'⟩ := (isExact_iff_forall_mapsToLimit F).1 hF emptySSet (hK.to X) c
    ((isHomTerminal_coneSpace_iff_of_isInitial hK _ c).2 hz)
  rw [← ha]
  exact (isHomTerminal_coneSpace_iff_of_isInitial hK _ c').1 hc'

/-- An exact functor preserves pullback squares: a limit cone over a cospan `Λ[2, 2] ⟶ X` goes
to a limit cone over the image cospan. -/
theorem IsExact.mapsToLimit_cospan {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsExact F)
    (p : (Λ[2, 2] : SSet.{u}) ⟶ X) (c : (coneSpace p) _⦋0⦌) (hc : IsLimitCone c) :
    MapsToLimit F c :=
  (isExact_iff_forall_mapsToLimit F).1 hF _ p c hc

/-- Example: every functor to the point, the zero stable ∞-category
(`isStable_stdSimplex_zero`), is exact: every cone in the point is a limit cone. -/
theorem isExact_toPoint {X : SSet.{u}} (F : X ⟶ Δ[0]) : IsExact F :=
  (isExact_iff_forall_mapsToLimit F).2 fun _ _ _ c _ =>
    (mapsToLimit_iff_isLimitCone_coneSpaceMap F c).2
      (isLimitCone_of_isTerminal stdSimplex.isTerminalObj₀ _)

/-- The map of nerves induced by a monotone map of preorders. -/
abbrev orderMap {P Q : Type u} [Preorder P] [Preorder Q] (f : P →o Q) : nerve P ⟶ nerve Q :=
  nerveMap f.monotone.functor

/-- Between nerves of preorders, the nerve of a monotone map is exact exactly when the map sends
every greatest lower bound of a finite set to a greatest lower bound of the image: limits in the
nerve of a preorder are greatest lower bounds. -/
theorem isExact_orderMap_iff_forall_isGLB {P Q : Type u} [Preorder P] [Preorder Q] (f : P →o Q) :
    IsExact (orderMap f) ↔
      ∀ S : Set P, S.Finite → ∀ a : P, IsGLB S a → IsGLB (f '' S) (f a) :=
  isLeftExact_nerve_iff _

/-- The source's form, for nerves of meet-semilattices with a greatest element: the nerve of a
monotone map is exact exactly when the map preserves the greatest element (the terminal object,
the limit of the empty diagram) and binary meets (the pullbacks). -/
theorem isExact_orderMap_iff {P Q : Type u} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q]
    [OrderTop Q] (f : P →o Q) :
    IsExact (orderMap f) ↔ f ⊤ = ⊤ ∧ ∀ a b : P, f (a ⊓ b) = f a ⊓ f b := by
  rw [isExact_orderMap_iff_forall_isGLB]
  constructor
  · intro H
    refine ⟨?_, fun a b => ?_⟩
    · have h := H ∅ Set.finite_empty ⊤ isGLB_empty
      rw [Set.image_empty, isGLB_empty_iff] at h
      exact h.eq_top
    · have h := H {a, b} (Set.toFinite _) (a ⊓ b) isGLB_pair
      rw [Set.image_pair] at h
      exact h.unique isGLB_pair
  · rintro ⟨ht, hi⟩ S hS a ha
    have h1 : a = hS.toFinset.inf id := ha.unique (by
      simpa using (Finset.isGLB_inf_id (s := hS.toFinset)))
    have h2 : IsGLB (f '' S) (hS.toFinset.inf f) := by
      simpa using (Finset.isGLB_inf (s := hS.toFinset) (f := f))
    rw [h1, Finset.apply_inf_eq_inf_comp f hi ht]
    exact h2

/-- Example: inverse image functors are exact: for a map `g : α → β` the inverse image
`Set β → Set α` preserves the whole set and intersections. -/
theorem isExact_orderMap_preimage {α β : Type u} (g : α → β) :
    IsExact (orderMap ⟨Set.preimage g, Set.monotone_preimage⟩) :=
  (isExact_orderMap_iff _).2 ⟨rfl, fun _ _ => rfl⟩

/-- The direct image functor `Set α → Set β` of a map `g` is exact exactly when `g` is
bijective: it preserves the terminal object when `g` is surjective, and pullbacks when `g` is
injective. -/
theorem isExact_orderMap_image_iff {α β : Type u} (g : α → β) :
    IsExact (orderMap ⟨Set.image g, Set.monotone_image⟩) ↔ Function.Bijective g := by
  rw [isExact_orderMap_iff]
  constructor
  · rintro ⟨ht, hi⟩
    refine ⟨fun x y hxy => ?_, Set.range_eq_univ.1 (Set.image_univ.symm.trans ht)⟩
    by_contra hne
    have h : g '' ({x} ⊓ {y}) = g '' {x} ⊓ g '' {y} := hi {x} {y}
    rw [show ({x} ⊓ {y} : Set α) = ∅ from Set.singleton_inter_eq_empty.2 (by simpa using hne),
      Set.image_empty, Set.image_singleton, Set.image_singleton, hxy] at h
    exact Set.singleton_ne_empty (g y) (by simpa using h.symm)
  · intro hg
    exact ⟨Set.image_univ_of_surjective hg.2, fun a b => Set.image_inter hg.1⟩

/-- Example: the constant functor at a greatest element (a terminal object) is exact. -/
theorem isExact_orderMap_const_top (P Q : Type u) [SemilatticeInf P] [OrderTop P]
    [SemilatticeInf Q] [OrderTop Q] : IsExact (orderMap (OrderHom.const P (⊤ : Q))) :=
  (isExact_orderMap_iff _).2 ⟨rfl, fun _ _ => (inf_idem _).symm⟩

/-- Example: on a linear order every monotone map that preserves the greatest element is exact
(its pullbacks are minima, which every monotone map preserves). -/
theorem isExact_orderMap_of_linearOrder {P Q : Type u} [LinearOrder P] [OrderTop P]
    [SemilatticeInf Q] [OrderTop Q] (f : P →o Q) (h : f ⊤ = ⊤) : IsExact (orderMap f) :=
  (isExact_orderMap_iff f).2 ⟨h, f.monotone.map_inf⟩

/-- Example: the inclusion of the chain `0 < 1` into the chain `0 < 1 < 2` as its last two
elements is exact; it is not surjective and does not preserve the least element. -/
theorem isExact_orderMap_succ : IsExact (orderMap (Fin.succOrderEmb 2).toOrderHom) :=
  isExact_orderMap_of_linearOrder _ rfl

/-- Non-instance: a functor that preserves pullbacks but not the terminal object is not exact:
a constant functor at an element that is not the greatest. -/
theorem not_isExact_orderMap_const (P : Type u) {Q : Type u} [SemilatticeInf P] [OrderTop P]
    [SemilatticeInf Q] [OrderTop Q] {c : Q} (hc : c ≠ ⊤) :
    ¬ IsExact (orderMap (OrderHom.const P c)) :=
  fun h => hc ((isExact_orderMap_iff _).1 h).1

/-- Non-instance: the constant functor `Bool → Bool` at `false` preserves every pullback
(`false ⊓ false = false`) but not the terminal object `true`. -/
theorem not_isExact_orderMap_const_false : ¬ IsExact (orderMap (OrderHom.const Bool false)) :=
  not_isExact_orderMap_const Bool (by decide)

/-- Non-instance: a functor that preserves the terminal object but not pullbacks is not exact:
the direct image `Set Bool → Set Unit` sends the whole set to the whole set, and the empty
intersection `{true} ∩ {false}` to the empty set, not to the intersection of the images. -/
theorem not_isExact_orderMap_image_bool :
    ¬ IsExact (orderMap ⟨Set.image fun _ : Bool => (), Set.monotone_image⟩) :=
  fun h => Bool.false_ne_true
    (((isExact_orderMap_image_iff _).1 h).1 (a₁ := false) (a₂ := true) rfl)

/-- The source's notion given back on nerves: in the nerve of a category `D`, the vertex `y` is a
suspension of `x` exactly when `y` is a pushout in `D` of a span `0 ← x → 0` whose two feet are
zero objects. -/
theorem isSuspension_nerve_iff {D : Type u} [SmallCategory D] (x y : D) :
    IsSuspension (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      ∃ (z₁ z₂ : D) (g : x ⟶ z₁) (f : x ⟶ z₂) (inl : z₁ ⟶ y) (inr : z₂ ⟶ y),
        IsZero z₁ ∧ IsZero z₂ ∧ IsPushout g f inl inr := by
  refine (NervePushout.exists_colimitCocone_hornSpan_iff (IsZeroObject (nerve D)) x y).trans ?_
  simp only [isZeroObject_nerve_iff_isZero]

/-- Non-instance: the order of the two objects matters. In the nerve of the category of abelian
groups the zero group is a suspension of `ℤ` (`isSuspension_nerve_ab`), but `ℤ` is not a
suspension of the zero group. -/
theorem not_isSuspension_nerve_ab_zero :
    ¬ IsSuspension (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ))) := fun h =>
  not_isZeroObject_nerve_ab ((isZeroObject_nerve_iff_isZero _).2
    ((isSuspension_nerve_iff_isZero _ _).1 h))

/-- Non-instance: the order of the two objects matters. In the opposite of the nerve of abelian
groups `0` is a loop object of `ℤ` (`isLoop_op_nerve_ab`), but `ℤ` is not a loop object of
`0`. -/
theorem not_isLoop_op_nerve_ab_zero :
    ¬ IsLoop (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))).op
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ PUnit))))
      (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ ℤ)))) := fun h =>
  not_isSuspension_nerve_ab_zero ((isLoop_op_iff_isSuspension _ _ _).1 h)

/-- The source's notion given back: `y` is a loop object of `x` exactly when `y` is the apex of
a limit cone over a cospan `0 → x ← 0` whose two feet are zero objects. The cospan is a diagram
on the opposite `Λ[2, 0]ᵒᵖ` of the span shape, with `x` at the vertex where its two edges
meet. -/
theorem isLoop_iff_exists_isLimitCone (X : SSet.{u}) (x y : X _⦋0⦌) :
    IsLoop X x y ↔ ∃ (p : (Λ[2, 0] : SSet.{u}).op ⟶ X) (c : (coneSpace p) _⦋0⦌),
      p.app _ (opObjEquiv.symm (horn.const 0 0 0 _)) = x ∧
        IsZeroObject X (p.app _ (opObjEquiv.symm (horn.const 0 0 1 _))) ∧
        IsZeroObject X (p.app _ (opObjEquiv.symm (horn.const 0 0 2 _))) ∧
        IsLimitCone c ∧ coneApex c = y := by
  constructor
  · rintro ⟨p', c', hx, h1, h2, hc, hy⟩
    obtain ⟨c, ha, hi⟩ := LeftExactCone.exists_cone_unopMap p' c'
    have hz : ∀ k : (Λ[2, 0] : SSet.{u}) _⦋0⦌, IsZeroObject X.op (p'.app _ k) →
        IsZeroObject X ((LeftExactCone.unopMap p').app _ (opObjEquiv.symm k)) := fun k hk => by
      refine (LeftExactCone.unopMap_app p' k).symm ▸ (isZeroObject_op_iff X _).1 ?_
      rwa [Equiv.symm_apply_apply]
    exact ⟨LeftExactCone.unopMap p', c,
      (LeftExactCone.unopMap_app p' _).trans ((congrArg opObjEquiv hx).trans
        (Equiv.apply_symm_apply _ _)), hz _ h1, hz _ h2, hi.2 hc,
      ha.trans ((congrArg opObjEquiv hy).trans (Equiv.apply_symm_apply _ _))⟩
  · rintro ⟨p, c, hx, h1, h2, hc, hy⟩
    obtain ⟨c', ha, hi⟩ := LeftExactCone.exists_cocone_opMap p c
    have hz : ∀ k : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
        IsZeroObject X (p.app _ (opObjEquiv.symm k)) →
          IsZeroObject X.op ((LeftExactCone.opMap p).app _ k) := fun k hk =>
      (LeftExactCone.opMap_app p k).symm ▸ (isZeroObject_op_iff X _).2 hk
    exact ⟨LeftExactCone.opMap p, c',
      (LeftExactCone.opMap_app p _).trans (congrArg opObjEquiv.symm hx), hz _ h1, hz _ h2,
      hi.2 hc, ha.trans (congrArg opObjEquiv.symm hy)⟩

/-- The source's zero-object clause, in the pointed regime: an exact functor into the nerve of a
category with a zero object sends every zero object to a zero object. Exactness gives a terminal
image (`IsExact.isHomTerminal`), and in a category with a zero object the terminal objects are
the zero objects. -/
theorem IsExact.isZeroObject_nerve {X : SSet.{u}} {E : Type u} [SmallCategory E]
    {F : X ⟶ nerve E} (hF : IsExact F) {z' : E} (hz' : IsZero z') {z : X _⦋0⦌}
    (hz : IsZeroObject X z) : IsZeroObject (nerve E) (F.app _ z) := by
  obtain ⟨e, he⟩ := nerveEquiv.symm.surjective (F.app _ z)
  have ht : IsHomTerminal (nerve E) (F.app _ z) := IsExact.isHomTerminal hF hz.2
  rw [← he] at ht ⊢
  obtain ⟨ht⟩ := (isHomTerminal_nerve_iff_isTerminal e).1 ht
  exact (isZeroObject_nerve_iff_isZero e).2
    (hz'.of_iso (ht.uniqueUpToIso hz'.isTerminal))

/-- The regime of the definition. The source speaks of stable ∞-categories, where the terminal
objects are the zero objects; the body is stated for all simplicial sets, and outside the
pointed case it asks for the terminal object only. The inclusion of the point as the greatest
element of the chain `0 < 1` is exact and the vertex of the point is a zero object, but its
image is not a zero object: the chain has a terminal object and no zero object. -/
theorem isExact_orderMap_const_top_not_isZeroObject :
    IsExact (orderMap (OrderHom.const PUnit.{1} (⊤ : Fin 2))) ∧
      IsZeroObject (nerve PUnit.{1}) (nerveEquiv.symm PUnit.unit) ∧
      ¬ IsZeroObject (nerve (Fin 2))
        ((orderMap (OrderHom.const PUnit.{1} (⊤ : Fin 2))).app _
          (nerveEquiv.symm PUnit.unit)) := by
  refine ⟨(isExact_orderMap_iff _).2 ⟨rfl, fun _ _ => (inf_idem _).symm⟩,
    (isZeroObject_nerve_iff_isZero _).2
      ⟨fun _ => ⟨⟨⟨homOfLE le_rfl⟩, fun _ => Subsingleton.elim _ _⟩⟩,
        fun _ => ⟨⟨⟨homOfLE le_rfl⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩, fun h => ?_⟩
  have h0 : IsZero (⊤ : Fin 2) := (isZeroObject_nerve_iff_isZero (⊤ : Fin 2)).1 h
  exact absurd (leOfHom (h0.to_ (0 : Fin 2))) (by decide)

/-- The source's pullback form in the terms of this library: an exact functor preserves terminal
objects (`SSet.PreservesTerminalVertices`) and pullback squares, the cartesian squares of
`SSet.PreservesCartesianSquares`. -/
theorem IsExact.preservesCartesianSquares {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsExact F) :
    PreservesTerminalVertices F ∧ PreservesCartesianSquares F :=
  ⟨fun _ hz => IsExact.isHomTerminal hF hz, fun _ hq => ExactCube.isCartesianCube_comp hF hq⟩

/-- The source's pushout form, in the source's regime: an exact functor between stable
∞-categories sends pushout squares (the strongly cocartesian squares) to pushout squares. In a
stable ∞-category the pushout squares are the pullback squares, and an exact functor preserves
pullback squares. -/
theorem IsExact.isStronglyCocartesianCube_of_isStable {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : IsExact F) (hX : IsStable X) (hY : IsStable Y) {q : cube 2 ⟶ X}
    (hq : IsStronglyCocartesianCube q) : IsStronglyCocartesianCube (q ≫ F) :=
  (hY.2.2.2.2 _).1 (ExactCube.isCartesianCube_comp hF ((hX.2.2.2.2 q).2 hq))

/-- The source's form given back on nerves of lattices with a greatest element: the nerve of a
monotone map is exact exactly when it preserves terminal objects and pullback squares. -/
theorem isExact_orderMap_iff_preserves {P Q : Type u} [Lattice P] [OrderTop P] [Lattice Q]
    [OrderTop Q] (f : P →o Q) :
    IsExact (orderMap f) ↔
      PreservesTerminalVertices (orderMap f) ∧ PreservesCartesianSquares (orderMap f) := by
  refine ⟨IsExact.preservesCartesianSquares, fun h => (isExact_orderMap_iff f).2 ⟨?_, ?_⟩⟩
  · exact top_le_iff.1 ((NerveCube.isHomTerminal_app_iff (orderMap f) ⊤).1
      (h.1 _ ((NerveLimit.isHomTerminal_nerve_iff ⊤).2 fun _ => le_top)) ⊤)
  · exact (NerveCube.preservesCartesianSquares_iff (orderMap f)).1 h.2

/-- The suspension as a pushout square. If a square `q` in `X` exhibits its final vertex as the
colimit of its span (the clause of `SSet.IsStronglyCocartesianCube` at the final vertex), and
the two vertices off the diagonal are zero objects, then the final vertex is a suspension of the
initial one. Nothing is asked of `X`. -/
theorem isSuspension_of_isColimitOver {X : SSet.{u}} (q : cube 2 ⟶ X)
    (hq : IsColimitOver q {U | U ≤ ⟨Finset.univ⟩ ∧ U.down.card ≤ 1} ⟨Finset.univ⟩
      fun _ h => h.1)
    (h₁ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{0}⟩)))
    (h₂ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{1}⟩))) :
    IsSuspension X (q.app _ (nerveEquiv.symm ⟨∅⟩)) (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) := by
  obtain ⟨c, ha, -, hc⟩ := hq
  obtain ⟨c', ha', hc'⟩ := ShapeIso.exists_cocone_iso_comp SquareShape.hornIsoSpan
    (nerveIncl _ ≫ q) c
  have hv : ∀ k : Fin 3, (SquareShape.hornIsoSpan.hom ≫ nerveIncl _ ≫ q).app _
      (horn.const 0 0 k _) = q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm
        (⟨SquareShape.spanInv k⟩ : ULift.{u} (Finset (Fin 2)))) := fun k =>
    (congrArg (fun v => q.app _ ((nerveIncl _).app _ v))
      (SquareShape.hornIsoSpan_hom_app_const k)).trans
        (congrArg (q.app _) (NerveCube.nerveIncl_app _ _))
  exact ⟨SquareShape.hornIsoSpan.hom ≫ nerveIncl _ ≫ q, c', hv 0, (hv 1).symm ▸ h₁,
    (hv 2).symm ▸ h₂, hc'.2 hc, ha'.trans ha⟩

/-- The loop object as a pullback square. If a square `q` in `X` is cartesian (its initial
vertex is the limit of its cospan) and the two vertices off the diagonal are zero objects, then
the initial vertex is a loop object of the final one. Nothing is asked of `X`. -/
theorem isLoop_of_isCartesianCube {X : SSet.{u}} (q : cube 2 ⟶ X) (hq : IsCartesianCube q)
    (h₁ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{0}⟩)))
    (h₂ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{1}⟩))) :
    IsLoop X (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) (q.app _ (nerveEquiv.symm ⟨∅⟩)) := by
  obtain ⟨c, ha, -, hc⟩ := hq
  have hd := (isLimitCone_iff_isColimitCocone_coneOpIso _ (nerveIncl _ ≫ q) c).1 hc
  have hda : coconeApex ((coneOpIso _ (nerveIncl _ ≫ q)).hom.app _ (opObjEquiv.symm c)) =
      opObjEquiv.symm (coneApex c) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c))
      (coneOpIso_hom_snd _ (nerveIncl _ ≫ q))
  obtain ⟨c', ha', hc'⟩ := ShapeIso.exists_cocone_iso_comp SquareShape.hornIsoCospanOp
    (opFunctor.map (nerveIncl _ ≫ q)) _
  have hv : ∀ k : Fin 3, (SquareShape.hornIsoCospanOp.hom ≫
      opFunctor.map (nerveIncl _ ≫ q)).app _ (horn.const 0 0 k _) =
        opObjEquiv.symm (q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm
          (⟨SquareShape.cospanInv k⟩ : ULift.{u} (Finset (Fin 2))))) := fun k =>
    (congrArg (fun v => (opFunctor.map (nerveIncl _ ≫ q)).app _ v)
      (SquareShape.hornIsoCospanOp_hom_app_const k)).trans
        (congrArg (fun v => opObjEquiv.symm (q.app _ v)) (NerveCube.nerveIncl_app _ _))
  exact ⟨SquareShape.hornIsoCospanOp.hom ≫ opFunctor.map (nerveIncl _ ≫ q), c', hv 0,
    (hv 1).symm ▸ (isZeroObject_op_iff X _).2 h₁, (hv 2).symm ▸ (isZeroObject_op_iff X _).2 h₂,
    hc'.2 hd, ha'.trans (hda.trans (congrArg opObjEquiv.symm ha))⟩

/-- In a stable ∞-category a suspension square is a loop square: if a pushout square of a stable
∞-category has zero objects off the diagonal, then its final vertex is a suspension of the
initial vertex and the initial vertex is a loop object of the final one. The square is also a
pullback square, by stability. -/
theorem isSuspension_and_isLoop_of_isStable {X : SSet.{u}} (hX : IsStable X) (q : cube 2 ⟶ X)
    (hq : IsStronglyCocartesianCube q)
    (h₁ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{0}⟩)))
    (h₂ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{1}⟩))) :
    IsSuspension X (q.app _ (nerveEquiv.symm ⟨∅⟩)) (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) ∧
      IsLoop X (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) (q.app _ (nerveEquiv.symm ⟨∅⟩)) :=
  ⟨isSuspension_of_isColimitOver q (hq ⟨Finset.univ⟩) h₁ h₂,
    isLoop_of_isCartesianCube q ((hX.2.2.2.2 q).2 hq) h₁ h₂⟩

/-- In a stable ∞-category a loop square is a suspension square: if a pullback square of a
stable ∞-category has zero objects off the diagonal, then its initial vertex is a loop object of
the final vertex and the final vertex is a suspension of the initial one. -/
theorem isLoop_and_isSuspension_of_isStable {X : SSet.{u}} (hX : IsStable X) (q : cube 2 ⟶ X)
    (hq : IsCartesianCube q)
    (h₁ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{0}⟩)))
    (h₂ : IsZeroObject X (q.app _ (nerveEquiv.symm ⟨{1}⟩))) :
    IsLoop X (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) (q.app _ (nerveEquiv.symm ⟨∅⟩)) ∧
      IsSuspension X (q.app _ (nerveEquiv.symm ⟨∅⟩))
        (q.app _ (nerveEquiv.symm ⟨Finset.univ⟩)) :=
  ⟨isLoop_of_isCartesianCube q hq h₁ h₂,
    isSuspension_of_isColimitOver q ((hX.2.2.2.2 q).1 hq ⟨Finset.univ⟩) h₁ h₂⟩

section ThinSuspension

open ThinSuspension

/-- In the simplicial set `ThinSuspension.sset` the zero objects are the vertices at the point
`0`: the vertices at the points `1` and `2` are not zero objects, for it has no edge from `2`
to `1`. -/
theorem isZeroObject_thinSuspension_iff (v : sset _⦋0⦌) :
    IsZeroObject sset v ↔ val v = 0 :=
  isHomInitial_and_forall_trivialFibrations_iff v

/-- Non-instance: the vertex of `ThinSuspension.sset` at the point `2` is not a zero object. -/
theorem not_isZeroObject_thinSuspension_two : ¬ IsZeroObject sset (vtx 2) := fun h =>
  absurd ((isZeroObject_thinSuspension_iff _).1 h) (by decide)

/-- Non-instance: the vertex of `ThinSuspension.sset` at the point `1` is not a zero object. -/
theorem not_isZeroObject_thinSuspension_one : ¬ IsZeroObject sset (vtx 1) := fun h =>
  absurd ((isZeroObject_thinSuspension_iff _).1 h) (by decide)

/-- A suspension that is not a zero object, in a simplicial set that is not the nerve of a
category: in `ThinSuspension.sset` the vertex at the point `2` is a suspension of the vertex at the
point `1`, by the colimit cocone with apex `2` under the span `0 ⟵ 1 ⟶ 0`, and neither vertex is
a zero object (`not_isZeroObject_thinSuspension_one`, `not_isZeroObject_thinSuspension_two`). In
the nerve of a category the only suspensions are zero objects (`isSuspension_nerve_iff_isZero`).
This simplicial set is not an ∞-category, and its span `0 ⟵ 1 ⟶ 0` has a second colimit
cocone, with apex the zero object. -/
theorem isSuspension_thinSuspension : IsSuspension sset (vtx 1) (vtx 2) := by
  obtain ⟨c, hc, ha⟩ := (exists_isColimitCocone_span_iff 1 2).2 (Or.inr ⟨rfl, rfl⟩)
  exact ⟨span 1, c, val_injective rfl, (isZeroObject_thinSuspension_iff _).2 rfl,
    (isZeroObject_thinSuspension_iff _).2 rfl, hc, ha⟩

/-- All suspensions in `ThinSuspension.sset`: the vertex at the point `0`, the zero object, is a
suspension of every vertex, and the only other suspension is the vertex at the point `2`, a
suspension of the vertex at the point `1`. A span `0 ⟵ x ⟶ 0` is determined by `x`, and its
colimit cocones are the one with apex `0` and, for `x` at the point `1`, the one with apex
`2`. In an ∞-category the suspensions of a vertex are all equivalent; this simplicial set is
not an ∞-category. -/
theorem isSuspension_thinSuspension_iff (v w : sset _⦋0⦌) :
    IsSuspension sset v w ↔ val w = 0 ∨ (val v = 1 ∧ val w = 2) := by
  constructor
  · rintro ⟨p, c, hx, h1, h2, hc, hy⟩
    have hp := eq_span p ((isZeroObject_thinSuspension_iff _).1 h1)
      ((isZeroObject_thinSuspension_iff _).1 h2)
    rw [hx] at hp
    subst hp
    rw [← hy]
    exact (isColimitCocone_span_iff _ c).1 hc
  · intro h
    obtain ⟨c, hc, ha⟩ := (exists_isColimitCocone_span_iff (val v) (val w)).2 h
    exact ⟨span (val v), c, val_injective rfl, (isZeroObject_thinSuspension_iff _).2 rfl,
      (isZeroObject_thinSuspension_iff _).2 rfl, hc, ha.trans (vtx_val w)⟩

/-- A cocone that is not a colimit cocone gives no suspension: in `ThinSuspension.sset` the span
`0 ⟵ 0 ⟶ 0` has a cocone with apex at the point `1`, and the vertex at `1` is not a suspension
of the zero object. -/
theorem not_isSuspension_thinSuspension_zero_one :
    (∃ d : (coconeSpace (span 0)) _⦋0⦌, coconeApex d = vtx 1) ∧
      ¬ IsSuspension sset (vtx 0) (vtx 1) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨d, hd⟩ := (exists_coconeApex_span_iff 0 1).2 (by decide)
    exact ⟨d, val_injective hd⟩
  · rcases (isSuspension_thinSuspension_iff _ _).1 h with h | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- Loop objects are not suspensions: in `ThinSuspension.sset` the vertex at the point `2` is a
suspension of the vertex at `1` (`isSuspension_thinSuspension`) but not a loop object of it. A
cone over a cospan `0 ⟶ 1 ⟵ 0` with apex `2` would have a leg from `2` to `1`, and there is no
such edge. -/
theorem not_isLoop_thinSuspension : ¬ IsLoop sset (vtx 1) (vtx 2) := by
  rintro ⟨p, c, hx, -, -, -, hy⟩
  exact not_exists_cocone_op p c _ (congrArg (fun v => val (opObjEquiv v)) hx)
    (congrArg (fun v => val (opObjEquiv v)) hy)

/-- A loop object that is not a zero object: in the opposite of `ThinSuspension.sset` the vertex at
the point `2` is a loop object of the vertex at the point `1`. -/
theorem isLoop_op_thinSuspension :
    IsLoop sset.op (opObjEquiv.symm (vtx 1)) (opObjEquiv.symm (vtx 2)) :=
  (isLoop_op_iff_isSuspension _ _ _).2 isSuspension_thinSuspension

/-- All loop objects in the opposite of `ThinSuspension.sset`: the vertex at the point `0`, the
zero object, is a loop object of every vertex, and the only other loop object is the vertex at
the point `2`, a loop object of the vertex at the point `1`. -/
theorem isLoop_op_thinSuspension_iff (v w : sset _⦋0⦌) :
    IsLoop sset.op (opObjEquiv.symm v) (opObjEquiv.symm w) ↔
      val w = 0 ∨ (val v = 1 ∧ val w = 2) :=
  (isLoop_op_iff_isSuspension _ _ _).trans (isSuspension_thinSuspension_iff v w)

/-- Non-instance: the vertex at the point `2` of the opposite of `ThinSuspension.sset`, a loop
object of the vertex at `1` (`isLoop_op_thinSuspension`), is not a zero object. -/
theorem not_isZeroObject_op_thinSuspension_two :
    ¬ IsZeroObject sset.op (opObjEquiv.symm (vtx 2)) := fun h =>
  not_isZeroObject_thinSuspension_two ((isZeroObject_op_iff _ _).1 h)

/-- Suspensions are not loop objects: in the opposite of `ThinSuspension.sset` the vertex at the
point `2` is a loop object of the vertex at `1` (`isLoop_op_thinSuspension`) but not a
suspension of it. -/
theorem not_isSuspension_op_thinSuspension :
    ¬ IsSuspension sset.op (opObjEquiv.symm (vtx 1)) (opObjEquiv.symm (vtx 2)) :=
  not_isLoop_thinSuspension

end ThinSuspension

end CompactSanity

end SSet
